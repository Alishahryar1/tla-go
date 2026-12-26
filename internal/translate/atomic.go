package translate

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The operations of package sync/atomic each run in one step. Go orders them as
// if they ran one at a time, and what a goroutine did before an operation is
// visible to the others that see its effect. So they are like the operations on
// a mutex: they cannot race with each other, but the functions, such as
// AddInt32, can race with ordinary reads and writes of the same variable.

var atomicOps = map[string]Op{"Load": AtomicLoad, "Store": AtomicStore, "Swap": AtomicSwap,
	"CompareAndSwap": AtomicCompareAndSwap, "Add": AtomicAdd, "And": AtomicAnd, "Or": AtomicOr}

// atomicOp returns the operation that fn is, if it is supported.
func atomicOp(fn *types.Func) Op {
	if fn.Pkg() == nil || fn.Pkg().Path() != "sync/atomic" {
		return None
	}
	name := fn.Name()
	if recv := fn.Signature().Recv(); recv != nil {
		if t := atomicElem(elem(recv.Type())); types.IsInterface(t) && name == "CompareAndSwap" {
			return None // it panics for types that cannot be compared
		}
		return atomicOps[name]
	}
	for _, t := range []string{"Int32", "Int64", "Uint32", "Uint64", "Uintptr"} {
		if op, ok := strings.CutSuffix(name, t); ok {
			return atomicOps[op]
		}
	}
	return None
}

// atomicElem returns the type of the value in t, a type of package sync/atomic,
// or nil if t is another type. The value has the only cell of t.
func atomicElem(t types.Type) types.Type {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != "sync/atomic" {
		return nil
	}
	switch n.Obj().Name() {
	case "Bool":
		return types.Typ[types.Bool]
	case "Int32":
		return types.Typ[types.Int32]
	case "Int64":
		return types.Typ[types.Int64]
	case "Uint32":
		return types.Typ[types.Uint32]
	case "Uint64":
		return types.Typ[types.Uint64]
	case "Uintptr":
		return types.Typ[types.Uintptr]
	case "Pointer":
		return types.NewPointer(n.TypeArgs().At(0))
	case "Value":
		return types.NewInterfaceType(nil, nil)
	}
	return nil
}

// atomic translates the operation at s, given its arguments after the first. It
// returns its result, if it has one, and the new value.
func (c *compiler) atomic(s *step, call *ssa.CallCommon, args []string, crashIf func(cond, why string) string) (checks, result, val string) {
	old := fmt.Sprintf("mem[%s]", s.addr)
	t := elem(call.Args[0].Type())
	if e := atomicElem(t); e != nil {
		t = e
	} else {
		s.accesses = []string{access(s.addr, "1", s.Op != AtomicLoad, true)}
	}
	if types.IsInterface(t) && (s.Op == AtomicStore || s.Op == AtomicSwap) {
		what := map[Op]string{AtomicStore: "store", AtomicSwap: "swap"}[s.Op]
		checks = crashIf(args[0]+"[1] = 0", "sync/atomic: "+what+" of nil value into Value") +
			crashIf(fmt.Sprintf("%s[1] \\notin {0, %s[1]}", old, args[0]), "sync/atomic: "+what+" of inconsistently typed value into Value")
	}
	switch s.Op {
	case AtomicLoad:
		return checks, old, ""
	case AtomicStore:
		return checks, "", args[0]
	case AtomicSwap:
		return checks, old, args[0]
	case AtomicCompareAndSwap:
		return checks, fmt.Sprintf("(%s = %s)", old, args[0]), fmt.Sprintf("IF @ = %s THEN %s ELSE @", args[0], args[1])
	case AtomicAnd, AtomicOr:
		val, _ := c.bitOp(map[Op]token.Token{AtomicAnd: token.AND, AtomicOr: token.OR}[s.Op], t, "@", args[0])
		return checks, old, val
	}
	if c.wide(t) {
		return checks, wrapWide(t, fmt.Sprintf("WideAdd(%s, %s)", old, args[0])), wrapWide(t, "WideAdd(@, "+args[0]+")")
	}
	return checks, wrap(t, fmt.Sprintf("(%s + %s)", old, args[0])), wrap(t, "(@ + "+args[0]+")")
}

// delta returns v, what is added to an integer, as TLA+. Go code subtracts n
// from an unsigned integer by adding ^(n-1), which is too large for TLC.
func (c *compiler) delta(r *run, v ssa.Value, pos token.Pos) string {
	k, ok := v.(*ssa.Const)
	if !ok || k.Value == nil || c.uses.wide {
		return c.operand(r, v, pos)
	}
	var bits uint
	switch k.Type().Underlying().(*types.Basic).Kind() {
	case types.Uint32:
		bits = 32
	case types.Uint64, types.Uintptr:
		bits = 64
	default:
		return c.operand(r, v, pos)
	}
	size := constant.Shift(constant.MakeInt64(1), token.SHL, bits)
	n, _ := constant.Int64Val(constant.BinaryOp(size, token.SUB, k.Value))
	if n <= 0 || n > maxTLCInt {
		return c.operand(r, v, pos)
	}
	return fmt.Sprintf("(-%d)", n)
}
