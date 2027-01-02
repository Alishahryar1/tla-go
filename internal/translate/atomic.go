package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"math/big"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The operations of package sync/atomic each run in one step. Go orders them as
// if they ran one at a time, and what a goroutine did before an operation is
// visible to the others that see its effect. So they are like the operations on
// a mutex: they cannot race with each other, but the functions, such as
// AddInt32, can race with ordinary reads and writes of the same variable.

// atomicOp returns the operation that function is, if it is supported.
func atomicOp(function *types.Func) Op {
	if function.Pkg() == nil || function.Pkg().Path() != pathAtomic {
		return None
	}

	name := function.Name()
	if recv := function.Signature().Recv(); recv != nil {
		if types.IsInterface(atomicElem(elem(recv.Type()))) && name == "CompareAndSwap" {
			return None // it panics for types that cannot be compared
		}

		return atomicOpCalled(name)
	}

	for _, typ := range []string{"Int32", "Int64", "Uint32", "Uint64", "Uintptr", "Pointer"} {
		if op, ok := strings.CutSuffix(name, typ); ok {
			return atomicOpCalled(op)
		}
	}

	return None
}

func atomicOpCalled(name string) Op {
	switch name {
	case "Load":
		return AtomicLoad
	case "Store":
		return AtomicStore
	case "Swap":
		return AtomicSwap
	case "CompareAndSwap":
		return AtomicCompareAndSwap
	case "Add":
		return AtomicAdd
	case "And":
		return AtomicAnd
	case "Or":
		return AtomicOr
	default:
		return None
	}
}

// atomicElem returns the type of the value in typ, a type of package sync/atomic,
// or nil if typ is another type. The value has the only cell of typ.
func atomicElem(typ types.Type) types.Type {
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || !isIn(named, pathAtomic) {
		return nil
	}

	switch name := named.Obj().Name(); name {
	case "Bool":
		return types.Typ[types.Bool]
	case "Pointer":
		return types.NewPointer(named.TypeArgs().At(0))
	case "Value":
		return types.NewInterfaceType(nil, nil)
	default: // Int32 and the like, or a type that is not exported
		basic, ok := types.Universe.Lookup(strings.ToLower(name)).(*types.TypeName)
		if !ok {
			return nil
		}

		return basic.Type()
	}
}

// atomicUse is what an operation of package sync/atomic does.
type atomicUse struct {
	checks string // text that crashes if it panics
	result string // empty if it has none
	val    string // the new value, empty if it only reads
}

// atomic translates the operation of a step, given its arguments after the first.
func (t *transition) atomic(call *ssa.CallCommon, args []string) atomicUse {
	typ := elem(call.Args[0].Type())
	if inner := atomicElem(typ); inner != nil {
		typ = inner
	} else {
		t.accesses = []string{access(t.addr, "1", t.Op != AtomicLoad, true)}
	}

	use := atomicUse{checks: "", result: t.cell(), val: t.newValue(typ, args)}

	if t.Op == AtomicStore {
		use.checks, use.result = t.checkStored(typ, args[0], "store"), ""
	}

	if t.Op == AtomicSwap {
		use.checks = t.checkStored(typ, args[0], "swap")
	}

	if t.Op == AtomicCompareAndSwap {
		use.result = t.c.uses.equal(typ, t.cell(), args[0])
	}

	if t.Op == AtomicAdd {
		use.result = t.c.add(typ, t.cell(), args[0])
	}

	return use
}

// newValue returns what the operation makes of a value @ of type typ, or nothing if
// it only reads it.
func (t *transition) newValue(typ types.Type, args []string) string {
	switch {
	case t.Op == AtomicLoad:
		return ""
	case t.Op.isOneOf(AtomicStore, AtomicSwap):
		return args[0]
	case t.Op == AtomicCompareAndSwap:
		return fmt.Sprintf("IF %s THEN %s ELSE @", t.c.uses.equal(typ, "@", args[0]), args[1])
	case t.Op == AtomicAdd:
		return t.c.add(typ, "@", args[0])
	}

	oper := token.AND
	if t.Op == AtomicOr {
		oper = token.OR
	}

	return t.c.bitOp(oper, typ, "@", args[0])
}

// checkStored returns text that crashes if an atomic.Value cannot hold val.
func (t *transition) checkStored(typ types.Type, val, what string) string {
	if !types.IsInterface(typ) {
		return ""
	}

	return t.crashIf(val+"[1] = 0", "sync/atomic: "+what+" of nil value into Value") +
		t.crashIf(fmt.Sprintf("%s[1] \\notin {0, %s[1]}", t.cell(), val),
			"sync/atomic: "+what+" of inconsistently typed value into Value")
}

func (c *compiler) add(typ types.Type, expr, delta string) string {
	if c.wide(typ) {
		return wrapWide(typ, fmt.Sprintf("WideAdd(%s, %s)", expr, delta))
	}

	return wrap(typ, fmt.Sprintf("(%s + %s)", expr, delta))
}

// delta returns val, what is added to an integer, as TLA+. Go code subtracts n
// from an unsigned integer by adding ^(n-1), which is too large for TLC.
func (c *compiler) delta(cur *run, val ssa.Value, pos token.Pos) string {
	known, ok := val.(*ssa.Const)
	if !ok || known.Value == nil || c.uses.wide || !isUnsigned(known.Type()) {
		return c.operand(cur, val, pos)
	}

	bits := wideBits
	if basicType(known.Type()).Kind() == types.Uint32 {
		bits /= 2
	}

	negated := new(big.Int).Lsh(big.NewInt(1), uint(bits))
	negated.Sub(negated, bigInt(known.Value))

	if !negated.IsInt64() || negated.Int64() <= 0 || negated.Int64() > maxTLCInt {
		return c.operand(cur, val, pos)
	}

	return "(-" + negated.String() + ")"
}
