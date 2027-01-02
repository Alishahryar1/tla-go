package translate

import (
	"fmt"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A channel is a pointer to a cell that holds its capacity, the values in its
// buffer, and whether it is closed.
//
// A goroutine at a send, receive or select may or may not have started to wait
// yet, and no Go program can tell. So whether a non-blocking operation finds
// it waiting is open, but two non-blocking operations never meet.
//
// An unbuffered send hands its value to the receiver in one step of the sender.
// The receiver goes on, in a step of its own, from a point after the receive.

const channelOperators = `CanReceive(ch) == ch # 0 /\ (Len(At(mem, ch).buf) > 0 \/ At(mem, ch).closed)
CanSend(ch) == ch # 0 /\ (At(mem, ch).closed \/ Len(At(mem, ch).buf) < At(mem, ch).cap)

`

// comm is one case of a select, or a send or receive on its own.
type comm struct {
	send bool
	ch   ssa.Value
	val  ssa.Value // what is sent
}

// commsOf returns the cases of a send, receive or select, and whether it waits
// for one of them.
func commsOf(instr ssa.Instruction) ([]comm, bool) {
	switch inst := instr.(type) {
	case *ssa.Send:
		return []comm{{true, inst.Chan, inst.X}}, true
	case *ssa.UnOp:
		return []comm{{false, inst.X, nil}}, true
	case *ssa.Select:
		cases := make([]comm, len(inst.States))
		for i, state := range inst.States {
			cases[i] = comm{state.Dir == types.SendOnly, state.Chan, state.Send}
		}

		return cases, inst.Blocking
	}

	panic(fmt.Sprintf("translate: %T does not communicate", instr))
}

func (p *Package) describeComm(k comm) string {
	if k.send {
		return "send " + p.describeValue(k.ch)
	}

	return "receive from " + p.describeValue(k.ch)
}

// commResult returns the value of instr after case k went ahead, or after none
// did if k is -1. val and ok are what was received.
func (c *compiler) commResult(instr ssa.Instruction, index int, val, found string) string {
	switch inst := instr.(type) {
	case *ssa.UnOp:
		if inst.CommaOk {
			return tuple([]string{val, found})
		}

		return val
	case *ssa.Select:
		vals := []string{c.fromInt(fmt.Sprintf("(%d)", index)), found}

		for i, state := range inst.States {
			switch {
			case state.Dir == types.SendOnly:
			case i == index:
				vals = append(vals, val)
			default:
				vals = append(vals, zeroValue(chanElem(state.Chan)))
			}
		}

		return tuple(vals)
	}

	return "0" // a send has no value
}

// usesReceived reports whether the code uses the value that instr receives, in the
// case that comes after the given ones.
func usesReceived(instr ssa.Instruction, before []comm) bool {
	val, _ := instr.(ssa.Value)
	offset := 0 // of what is received in the value of instr

	if inst, ok := instr.(*ssa.UnOp); ok && !inst.CommaOk {
		return isUsed(val)
	}

	if _, ok := instr.(*ssa.Select); ok {
		offset = len([...]string{"the case", "whether it got something"})

		for _, comm := range before {
			if !comm.send {
				offset++
			}
		}
	}

	return slices.ContainsFunc(*val.Referrers(), func(use ssa.Instruction) bool {
		part, ok := use.(*ssa.Extract)
		if !ok {
			return !isDebug(use)
		}

		return part.Index == offset && isUsed(part)
	})
}

func isDebug(instr ssa.Instruction) bool {
	_, ok := instr.(*ssa.DebugRef)

	return ok
}

func isUsed(val ssa.Value) bool {
	return slices.ContainsFunc(*val.Referrers(), func(use ssa.Instruction) bool { return !isDebug(use) })
}

func notNil(addr string) string { return addr + " # 0" }

func nextState(result, mem string) string { return fmt.Sprintf("next(%s, %s)", result, mem) }

// offer adds a way to go ahead with case which that involves no other goroutine.
func (t *transition) offer(which int, state string, guards ...string) {
	t.alts = append(t.alts, alternative{which: which, guards: guards, state: state, to: "", sent: "", wait: false})
}

// communicate translates the step of a goroutine at a send, receive or select.
func (t *transition) communicate() {
	cases, blocking := commsOf(t.instr)
	recv := receiver{place: t.point, offers: nil, taken: nil}
	idle := make([]string, len(cases)) // when each case cannot go ahead

	for num, comm := range cases {
		channel := t.operand(comm.ch)

		if comm.send {
			idle[num] = "~CanSend(" + channel + ")"
			t.send(num, comm, channel, blocking)

			continue
		}

		if hasTime(chanElem(comm.ch)) && usesReceived(t.instr, cases[:num]) {
			t.c.uses.clock.ticks = true
		}

		idle[num] = "~CanReceive(" + channel + ")"
		t.receive(num, comm, channel)
		recv.offers = append(recv.offers, fmt.Sprintf("[chan |-> %s, case |-> %d, waits |-> %s]",
			channel, num, boolean(blocking)))

		after := t.c.point(t.spot.key(resume))
		recv.taken = append(recv.taken, fmt.Sprintf("k = %d -> %s",
			num, t.c.record(after, t.cur.top(), t.c.commResult(t.instr, num, "val", tlaTrue))))
	}

	if !blocking {
		t.offer(-1, nextState(t.c.commResult(t.instr, -1, "0", tlaFalse), "mem"), idle...)
	}

	if len(recv.offers) > 0 {
		t.c.receivers = append(t.c.receivers, recv)
	}

	if val, ok := t.instr.(ssa.Value); ok {
		t.cur.top().env[val] = "val"
	}

	t.cur.mem = "m"
	t.next = t.c.walk(t.cur, t.spot.next())
}

// send adds the ways in which case number num can send.
func (t *transition) send(num int, comm comm, channel string, blocking bool) {
	cell := at("mem", channel)
	open := "~" + cell + ".closed"
	val, sent := t.operand(comm.val), t.c.commResult(t.instr, num, "0", tlaFalse)

	t.offer(num, t.c.crash(t.cur, t.spot, "send on closed channel"), notNil(channel), cell+".closed")
	t.offer(num, nextState(sent, fmt.Sprintf("[mem EXCEPT !%s.buf = Append(@, %s)]", place(channel), val)),
		notNil(channel), open, fmt.Sprintf("Len(%s.buf) < %s.cap", cell, cell))
	t.alts = append(t.alts, alternative{
		which: num, guards: []string{notNil(channel), open, cell + ".cap = 0"}, state: nextState(sent, "mem"),
		to: channel, sent: val, wait: !blocking,
	})
}

// receive adds the ways in which case number num can receive on its own.
func (t *transition) receive(num int, comm comm, channel string) {
	buf := at("mem", channel) + ".buf"
	first := t.c.commResult(t.instr, num, "Head("+buf+")", tlaTrue)
	none := t.c.commResult(t.instr, num, zeroValue(chanElem(comm.ch)), tlaFalse)

	t.offer(num, nextState(first, fmt.Sprintf("[mem EXCEPT !%s.buf = Tail(@)]", place(channel))),
		notNil(channel), "Len("+buf+") > 0")
	t.offer(num, nextState(none, "mem"),
		notNil(channel), "Len("+buf+") = 0", at("mem", channel)+".closed")
}

// alternative is one way for a send, receive or select to go ahead.
type alternative struct {
	which  int // the case, or -1 for default
	guards []string
	state  string // the new state of the goroutine and of memory
	to     string // for a handoff, the channel; the state is then the sender's
	sent   string // and the value
	wait   bool   // and whether only a receiver that waits will do
}

// receiver says what a goroutine that is at a receive offers to senders.
type receiver struct {
	place  *point
	offers []string // for each case, a record with its channel
	taken  []string // for each case, the frame after it received val
}

// makeChan allocates a channel.
func (c *compiler) makeChan(cur *run, here spot, inst *ssa.MakeChan) string {
	c.checkType(chanElem(inst), c.pos(inst))
	num := c.count(cur, inst.Size, c.pos(inst))

	var check string
	if !isBetween(inst.Size, 0, maxTLCInt) {
		check = c.crashIf(cur, here, num+" < 0", "makechan: size out of range")
	}

	text := c.bind(cur, inst, cur.free("1"))
	text += cur.extend(fmt.Sprintf("<<[cap |-> %s, buf |-> <<>>, closed |-> FALSE]>>", num))

	clock := &c.uses.clock
	if elem := clock.valueKind(chanElem(inst)); elem != 0 {
		text += c.trackKinds(cur, cur.top().env[inst], []int{clock.kind("chan", elem)}, "1")
	}

	return check + text
}

func (s *step) writeAlternatives(out *strings.Builder) {
	fmt.Fprintf(out, "      next(val, m) ==\n        %s\n  IN\n  /\\ f.pc = %q\n", indentBy(stepMargin, s.next), s.pc)

	if len(s.alts) == 0 { // select {}
		out.WriteString("  /\\ FALSE\n\n")

		return
	}

	for i, alt := range s.alts {
		op := "/\\ \\/"
		if i > 0 {
			op = "   \\/"
		}

		fmt.Fprintf(out, "  %s /\\ %s\n", op, strings.Join(alt.guards, "\n        /\\ "))

		pad, partner, others := "        ", "0", ""

		if alt.to != "" {
			fmt.Fprintf(out, "        /\\ \\E h \\in Goroutines \\ {g} : \\E o \\in Offers(h) :\n")

			pad, partner = "             ", "h"
			others = fmt.Sprintf(", ![h] = Append(Front(@), Take(Last(@), o.case, %s))", alt.sent)
			fmt.Fprintf(out, "%s/\\ o.chan = %s\n", pad, alt.to)

			if alt.wait {
				fmt.Fprintf(out, "%s/\\ o.waits\n", pad)
			}
		}

		fmt.Fprintf(out, "%s/\\ LET new == %s IN\n", pad, alt.state)
		fmt.Fprintf(out, "%s   /\\ mem' = new.mem\n%s   /\\ stacks' = [stacks EXCEPT ![g] = new.stack%s]\n", pad, pad, others)
		fmt.Fprintf(out, "%s   /\\ touched' = %s\n", pad, s.touch(strings.TrimPrefix(partner, "0")))
		fmt.Fprintf(out, "%s   /\\ rounds' = %s\n", pad, s.round(strings.TrimPrefix(partner, "0")))
		fmt.Fprintf(out, "%s   /\\ action' = <<g, %q, %d, %s>>\n", pad, s.pc, alt.which, partner)
	}

	out.WriteString("\n")
}

// writeChannelRules writes how a receiver at any point takes a value that a
// sender hands to it.
func writeChannelRules(out *strings.Builder, receivers []receiver) {
	if len(receivers) == 0 {
		out.WriteString("Offers(h) == {}\n\nTake(f, k, val) == f\n\n")

		return
	}

	var offers, taken []numbered

	for _, r := range receivers {
		offers = append(offers, numbered{r.place, "{" + strings.Join(r.offers, ", ") + "}"})
		taken = append(taken, numbered{r.place, "CASE " + strings.Join(r.taken, " [] ")})
	}

	fmt.Fprintf(out, `\* The receives that goroutine h is at.
Offers(h) ==
  IF ~Running(h) THEN {} ELSE
  LET f == Last(stacks[h]) IN
  %s

\* Frame f after its receive number k got val.
Take(f, k, val) ==
  %s

`, search("f.pc", offers, "{}"), search("f.pc", taken, "f"))
}
