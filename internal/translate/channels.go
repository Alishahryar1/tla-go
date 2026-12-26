package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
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

const channelOperators = `CanReceive(ch) == ch # 0 /\ (Len(mem[ch].buf) > 0 \/ mem[ch].closed)
CanSend(ch) == ch # 0 /\ (mem[ch].closed \/ Len(mem[ch].buf) < mem[ch].cap)

`

// comm is one case of a select, or a send or receive on its own.
type comm struct {
	send bool
	ch   ssa.Value
	val  ssa.Value // what is sent
}

// commsOf returns the cases of a send, receive or select, and whether it waits
// for one of them.
func commsOf(instr ssa.Instruction) (cases []comm, blocking bool) {
	switch in := instr.(type) {
	case *ssa.Send:
		return []comm{{true, in.Chan, in.X}}, true
	case *ssa.UnOp:
		return []comm{{false, in.X, nil}}, true
	case *ssa.Select:
		for _, s := range in.States {
			cases = append(cases, comm{s.Dir == types.SendOnly, s.Chan, s.Send})
		}
		return cases, in.Blocking
	}
	panic(fmt.Sprintf("translate: %T does not communicate", instr))
}

func (k comm) String() string {
	if k.send {
		return "send " + describeChan(k.ch)
	}
	return "receive from " + describeChan(k.ch)
}

func chanElem(ch ssa.Value) types.Type { return ch.Type().Underlying().(*types.Chan).Elem() }

// commResult returns the value of instr after case k went ahead, or after none
// did if k is -1. val and ok are what was received.
func commResult(instr ssa.Instruction, k int, val, ok string) string {
	switch in := instr.(type) {
	case *ssa.UnOp:
		if in.CommaOk {
			return tuple([]string{val, ok})
		}
		return val
	case *ssa.Select:
		vals := []string{fmt.Sprintf("(%d)", k), ok}
		for i, s := range in.States {
			switch {
			case s.Dir == types.SendOnly:
			case i == k:
				vals = append(vals, val)
			default:
				vals = append(vals, zeroValue(chanElem(s.Chan)))
			}
		}
		return tuple(vals)
	}
	return "0" // a send has no value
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
	pc     string
	offers []string // for each case, a record with its channel
	taken  []string // for each case, the frame after it received val
}

// communicate translates the step of a goroutine at a send, receive or select.
func (c *compiler) communicate(s *step, r *run, b *ssa.BasicBlock, i int) {
	instr, f := b.Instrs[i], r.top()
	cases, blocking := commsOf(instr)
	add := func(k int, state string, guards ...string) {
		s.alts = append(s.alts, alternative{which: k, guards: guards, state: state})
	}
	next := func(result, mem string) string { return fmt.Sprintf("next(%s, %s)", result, mem) }

	recv := receiver{pc: s.pc}
	var idle []string
	for k, cs := range cases {
		ch := c.operand(r, cs.ch, c.pos(instr))
		cell := "mem[" + ch + "]"
		if cs.send {
			idle = append(idle, "~CanSend("+ch+")")
			val, sent := c.operand(r, cs.val, c.pos(instr)), commResult(instr, k, "0", "FALSE")
			add(k, c.crash(r, b, i, nil, "send on closed channel"), ch+" # 0", cell+".closed")
			add(k, next(sent, fmt.Sprintf("[mem EXCEPT ![%s].buf = Append(@, %s)]", ch, val)),
				ch+" # 0", "~"+cell+".closed", fmt.Sprintf("Len(%s.buf) < %s.cap", cell, cell))
			s.alts = append(s.alts, alternative{which: k, state: next(sent, "mem"), to: ch, sent: val, wait: !blocking,
				guards: []string{ch + " # 0", "~" + cell + ".closed", cell + ".cap = 0"}})
			continue
		}
		idle = append(idle, "~CanReceive("+ch+")")
		add(k, next(commResult(instr, k, "Head("+cell+".buf)", "TRUE"), fmt.Sprintf("[mem EXCEPT ![%s].buf = Tail(@)]", ch)),
			ch+" # 0", "Len("+cell+".buf) > 0")
		add(k, next(commResult(instr, k, zeroValue(chanElem(cs.ch)), "FALSE"), "mem"),
			ch+" # 0", "Len("+cell+".buf) = 0", cell+".closed")
		recv.offers = append(recv.offers, fmt.Sprintf("[chan |-> %s, case |-> %d, waits |-> %s]",
			ch, k, strings.ToUpper(fmt.Sprint(blocking))))
		after := c.point(pointKey{kind: resume, block: b, index: i})
		recv.taken = append(recv.taken, fmt.Sprintf("f.pc = %q /\\ k = %d -> %s",
			s.pc, k, c.record(after, f, commResult(instr, k, "val", "TRUE"))))
	}
	if !blocking {
		add(-1, next(commResult(instr, -1, "0", "FALSE"), "mem"), idle...)
	}
	if len(recv.offers) > 0 {
		c.receivers = append(c.receivers, recv)
	}

	if v, ok := instr.(ssa.Value); ok {
		f.env[v] = "val"
	}
	r.mem = "m"
	s.next = c.walk(r, b, i+1)
}

// makeChan allocates a channel.
func (c *compiler) makeChan(r *run, b *ssa.BasicBlock, i int, in *ssa.MakeChan) string {
	c.checkType(in.Type().Underlying().(*types.Chan).Elem(), c.pos(in))
	n := c.operand(r, in.Size, c.pos(in))
	var check string
	if _, ok := in.Size.(*ssa.Const); !ok {
		check = fmt.Sprintf("IF %s < 0\nTHEN %s\nELSE ", n, c.crash(r, b, i, nil, "makechan: size out of range"))
	}
	text := c.bind(r, r.top(), in, fmt.Sprintf("Len(%s) + 1", r.mem))
	return check + text + r.setMem(fmt.Sprintf("Append(%s, [cap |-> %s, buf |-> <<>>, closed |-> FALSE])", r.mem, n))
}

// writeChannelRules writes how a receiver at any point takes a value that a
// sender hands to it.
func writeChannelRules(b *strings.Builder, receivers []receiver) {
	if len(receivers) == 0 {
		b.WriteString("Offers(h) == {}\n\nTake(f, k, val) == f\n\n")
		return
	}
	var offers, taken []string
	for _, r := range receivers {
		offers = append(offers, fmt.Sprintf("f.pc = %q -> {%s}", r.pc, strings.Join(r.offers, ", ")))
		taken = append(taken, r.taken...)
	}
	fmt.Fprintf(b, `\* The receives that goroutine h is at.
Offers(h) ==
  IF ~Running(h) THEN {} ELSE
  LET f == Last(stacks[h]) IN
  CASE %s
    [] OTHER -> {}

\* Frame f after its receive number k got val.
Take(f, k, val) ==
  CASE %s

`, strings.Join(offers, "\n    [] "), strings.Join(taken, "\n    [] "))
}

func writeAlternatives(b *strings.Builder, s step) {
	fmt.Fprintf(b, "      next(val, m) ==\n        %s\n  IN\n  /\\ f.pc = %q\n", indentBy(8, s.next), s.pc)
	if len(s.alts) == 0 { // select {}
		b.WriteString("  /\\ FALSE\n\n")
		return
	}
	for i, a := range s.alts {
		op := "/\\ \\/"
		if i > 0 {
			op = "   \\/"
		}
		fmt.Fprintf(b, "  %s /\\ %s\n", op, strings.Join(a.guards, "\n        /\\ "))
		pad, partner, others := "        ", "0", ""
		if a.to != "" {
			fmt.Fprintf(b, "        /\\ \\E h \\in Goroutines \\ {g} : \\E o \\in Offers(h) :\n")
			pad, partner = "             ", "h"
			others = fmt.Sprintf(", ![h] = Append(Front(@), Take(Last(@), o.case, %s))", a.sent)
			fmt.Fprintf(b, "%s/\\ o.chan = %s\n", pad, a.to)
			if a.wait {
				fmt.Fprintf(b, "%s/\\ o.waits\n", pad)
			}
		}
		fmt.Fprintf(b, "%s/\\ LET new == %s IN\n", pad, a.state)
		fmt.Fprintf(b, "%s   /\\ mem' = new.mem\n%s   /\\ stacks' = [stacks EXCEPT ![g] = new.stack%s]\n", pad, pad, others)
		fmt.Fprintf(b, "%s   /\\ action' = <<g, %q, %d, %s>>\n", pad, s.pc, a.which, partner)
	}
	b.WriteString("\n")
}

// describeChan names a channel as the source would.
func describeChan(v ssa.Value) string {
	switch v := v.(type) {
	case *ssa.ChangeType:
		return describeChan(v.X)
	case *ssa.UnOp:
		if v.Op == token.MUL {
			return describeAddr(v.X)
		}
	case *ssa.Parameter:
		return v.Name()
	case *ssa.Const:
		return "a nil channel"
	}
	if refs := v.Referrers(); refs != nil {
		for _, use := range *refs {
			if d, ok := use.(*ssa.DebugRef); ok {
				if id, ok := d.Expr.(*ast.Ident); ok {
					return id.Name
				}
			}
		}
	}
	return "a channel"
}

// formatChan shows the channel in cell.
func formatChan(cell map[string]any, t types.Type) string {
	state := "open"
	if cell["closed"] == true {
		state = "closed"
	}
	if cell["cap"].(float64) == 0 {
		return state
	}
	var vals []string
	for _, v := range cell["buf"].([]any) {
		if isInt(t) || isBool(t) {
			vals = append(vals, fmt.Sprint(v))
		} else {
			vals = append(vals, "_")
		}
	}
	return "[" + strings.Join(vals, " ") + "] " + state
}
