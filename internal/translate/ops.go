package translate

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Op is what a goroutine does at a point.
type Op int

// All operations.
const (
	None Op = iota // local code only
	Read
	Write
	Lock
	Unlock
	WriteLock // of an RWMutex
	WriteUnlock
	ReadLock
	ReadUnlock
	TryLock
	TryWriteLock
	TryReadLock
	Spawn
	Send
	Receive
	Select
	Close
	Add  // to a WaitGroup
	Done // which is Add(-1)
	Wait
	SpawnDone // WaitGroup.Go
	Atomic    // a call of a function that isAtomic
	AtomicLoad
	AtomicStore
	AtomicSwap
	AtomicCompareAndSwap
	AtomicAdd
	AtomicAnd
	AtomicOr
	OnceBegin
	OnceEnd
	PoolTake
	PoolGive
	CondJoin
	CondWait
	CondSignal
	CondBroadcast
	Append
	Copy
	Clear
	MapGet
	MapSet
	MapLen
	MapDelete
	MapClear
	MapClone
	MapNext
	SyncMapNext
	ChanLen
	ReadText // or the elements of any slice
	Crash
	Exit // of the program
)

// verb is how reports call an operation, if they name what it works on.
func (o Op) verb() string {
	return [...]string{
		Read: verbRead, Write: "write", Lock: "lock", Unlock: "unlock",
		WriteLock: "lock", WriteUnlock: "unlock", ReadLock: "read-lock", ReadUnlock: "read-unlock",
		TryLock: "try to lock", TryWriteLock: "try to lock", TryReadLock: "try to read-lock",
		Send: "send", Receive: "receive from", Close: builtinClose, Add: "add to", Done: "done", Wait: "wait for",
		AtomicLoad: "load", AtomicStore: "store to", AtomicSwap: "swap",
		AtomicCompareAndSwap: "compare-and-swap", AtomicAdd: "add to", AtomicAnd: "clear bits of",
		AtomicOr: "set bits of",
		Append:   "append to", Copy: "copy to", Clear: builtinClear,
		MapGet: verbRead, MapSet: "write", MapLen: verbRead, MapDelete: builtinDelete, MapClear: builtinClear,
		MapClone: "copy",
		MapNext:  verbRange, SyncMapNext: verbRange, ChanLen: verbRead, ReadText: verbRead, Crash: "", Exit: "exit",
	}[o]
}

const (
	verbRead  = "read"
	verbRange = "range over"
)

func (o Op) isOneOf(ops ...Op) bool {
	return slices.Contains(ops, o)
}

func (p *Package) describeOp(oper Op, args []ssa.Value) string {
	switch {
	case oper.isOneOf(Send, Receive, Close, Atomic, Append, Copy, Clear, MapClear, MapNext, SyncMapNext, ReadText):
		return oper.verb() + " " + p.describeValue(args[0])
	case oper == MapClone:
		return oper.verb() + " " + p.describeValue(as[ssa.MakeInterface](args[0]).X)
	case oper.isOneOf(MapGet, MapSet, MapDelete):
		return oper.verb() + " " + p.describeValue(args[0]) + "[" + p.describeIndex(args[1]) + "]"
	case oper.isOneOf(MapLen, ChanLen):
		return oper.verb() + " len(" + p.describeValue(args[0]) + ")"
	default:
		return oper.verb() + " " + p.describeAddr(args[0])
	}
}

// sharedOp classifies an instruction that other goroutines may observe. The
// first argument is what it works on.
func sharedOp(instr ssa.Instruction) (Op, []ssa.Value) {
	switch inst := instr.(type) {
	case *ssa.UnOp:
		return sharedUnOp(inst)
	case *ssa.Store:
		if !returnsItself(inst) {
			return Write, []ssa.Value{inst.Addr}
		}
	case *ssa.Send:
		return Send, []ssa.Value{inst.Chan}
	case *ssa.Select:
		return Select, nil
	case *ssa.Go:
		return Spawn, nil
	case *ssa.Convert:
		if isTextOfSlice(inst) {
			return ReadText, []ssa.Value{inst.X}
		}
	case *ssa.Call:
		return sharedCall(&inst.Call)
	}

	return sharedMapOp(instr)
}

// returnsItself reports whether store is where a statement such as "return err" sets
// the result err to itself. Go never does that, as others may be reading it: see issue
// 4014 of Go.
func returnsItself(store *ssa.Store) bool {
	load, isUnary := store.Val.(*ssa.UnOp)
	if !isUnary || load.Op != token.MUL || load.X != store.Addr {
		return false
	}

	instrs := store.Block().Instrs
	ret, returns := instrs[len(instrs)-1].(*ssa.Return)

	return returns && ret.Pos() == store.Pos()
}

func sharedUnOp(inst *ssa.UnOp) (Op, []ssa.Value) {
	if inst.Op == token.MUL {
		return Read, []ssa.Value{inst.X}
	}

	if inst.Op == token.ARROW {
		return Receive, []ssa.Value{inst.X}
	}

	return None, nil
}

func sharedMapOp(instr ssa.Instruction) (Op, []ssa.Value) {
	switch inst := instr.(type) {
	case *ssa.Lookup:
		if isMap(inst.X.Type()) {
			return MapGet, []ssa.Value{inst.X, inst.Index}
		}
	case *ssa.MapUpdate:
		return MapSet, []ssa.Value{inst.Map, inst.Key}
	case *ssa.Next:
		if !inst.IsString {
			ranged := rangeOf(inst).X
			if isItems(ranged.Type()) {
				return SyncMapNext, []ssa.Value{ranged}
			}

			return MapNext, []ssa.Value{ranged}
		}
	}

	return None, nil
}

// rangeOf returns the start of the loop that next belongs to.
func rangeOf(next *ssa.Next) *ssa.Range { return as[ssa.Range](next.Iter) }

func sharedCall(call *ssa.CallCommon) (Op, []ssa.Value) {
	if op := builtinOp(call); op != None {
		return op, call.Args
	}

	function := call.StaticCallee()
	if function == nil || function.Object() == nil || len(call.Args) == 0 { // without arguments, it is a bound method
		return None, nil
	}

	if isAtomic(function) {
		return Atomic, call.Args
	}

	if isLook(function) {
		return ReadText, call.Args
	}

	if isReflectCall(function, writeCellsCall) {
		return Copy, call.Args[:1]
	}

	oper := knownOp(function)
	if oper == None {
		return None, nil
	}

	return oper, call.Args
}

// knownOp returns the operation that a function without code is, or a method of package sync.
func knownOp(function *ssa.Function) Op {
	switch {
	case function.String() == "maps.clone":
		return MapClone
	case isShim(function) && function.Name() == "quit":
		return Exit
	}

	if oper := syncOp(function); oper != None {
		return oper
	}

	return atomicOp(as[types.Func](function.Object()))
}

func builtinOp(call *ssa.CallCommon) Op {
	builtin, ok := call.Value.(*ssa.Builtin)
	if !ok {
		return None
	}

	if op := bulkOp(call); op != None {
		return op
	}

	if op := builtinMapOp(call); op != None {
		return op
	}

	switch {
	case builtin.Name() == builtinClose:
		return Close
	case builtin.Name() == "len" && isChan(call.Args[0].Type()):
		return ChanLen
	default:
		return None
	}
}

// isSyncMethod reports whether call is of a method that is an operation itself.
func isSyncMethod(call *ssa.CallCommon) bool {
	function := call.StaticCallee()

	return function != nil && function.Signature.Recv() != nil && function.Object() != nil && syncOp(function) != None
}

// syncOp returns the operation that function is, if it is a method of package
// sync or a function without a body in its replacement.
func syncOp(function *ssa.Function) Op {
	// Not the signature of function itself, which can stand for the method.
	declared := as[types.Func](function.Object())

	recv := declared.Signature().Recv()
	if recv == nil {
		if declared.Pkg() != nil && declared.Pkg().Path() == shimPath+pathSync {
			return syncShimOp(function.Name())
		}

		return None
	}

	if !isPointer(recv.Type()) {
		return None
	}

	switch typ := elem(recv.Type()); {
	case isMutex(typ):
		return mutexOp(function.Name())
	case isRWMutex(typ):
		return rwMutexOp(function.Name())
	case isWaitGroup(typ):
		return waitGroupOp(function.Name())
	default:
		return None
	}
}

func mutexOp(method string) Op {
	switch method {
	case "Lock":
		return Lock
	case "Unlock":
		return Unlock
	case "TryLock":
		return TryLock
	default:
		return None
	}
}

func rwMutexOp(method string) Op {
	switch method {
	case "Lock":
		return WriteLock
	case "Unlock":
		return WriteUnlock
	case "RLock":
		return ReadLock
	case "RUnlock":
		return ReadUnlock
	case "TryLock":
		return TryWriteLock
	case "TryRLock":
		return TryReadLock
	default:
		return None
	}
}

func waitGroupOp(method string) Op {
	switch method {
	case "Add":
		return Add
	case "Done":
		return Done
	case "Wait":
		return Wait
	case "Go":
		return SpawnDone
	default:
		return None
	}
}

func syncShimOp(function string) Op {
	switch function {
	case "begin":
		return OnceBegin
	case "end":
		return OnceEnd
	case "take":
		return PoolTake
	case "give":
		return PoolGive
	case "join":
		return CondJoin
	case "wait":
		return CondWait
	case "signal":
		return CondSignal
	case "wakeAll":
		return CondBroadcast
	default:
		return None
	}
}

// chanElem returns the type of the values of a channel.
func chanElem(channel ssa.Value) types.Type { return chanType(channel.Type()).Elem() }
