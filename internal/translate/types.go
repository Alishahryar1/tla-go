package translate

import (
	"fmt"
	"go/types"
)

// as returns node as a *T. It is for what go/ssa and go/types promise, so if node
// is something else, that is a mistake in this package.
func as[T any](node any) *T {
	typed, ok := node.(*T)
	if !ok {
		panic(fmt.Sprintf("translate: %v is a %T instead of a %T", node, node, typed))
	}

	return typed
}

// These return the underlying type of typ, which must be of that kind.

func basicType(typ types.Type) *types.Basic         { return as[types.Basic](typ.Underlying()) }
func chanType(typ types.Type) *types.Chan           { return as[types.Chan](typ.Underlying()) }
func interfaceType(typ types.Type) *types.Interface { return as[types.Interface](typ.Underlying()) }
func mapType(typ types.Type) *types.Map             { return as[types.Map](typ.Underlying()) }
func sliceType(typ types.Type) *types.Slice         { return as[types.Slice](typ.Underlying()) }
func structType(typ types.Type) *types.Struct       { return as[types.Struct](typ.Underlying()) }

// elem returns the type of what a pointer refers to.
func elem(pointer types.Type) types.Type { return as[types.Pointer](pointer.Underlying()).Elem() }

// Import paths of packages with a meaning of their own in models.
const (
	pathAtomic  = "sync/atomic"
	pathErrors  = "errors"
	pathSync    = "sync"
	pathLog     = "log"
	pathSlog    = "log/slog"
	pathJSON    = "encoding/json"
	pathUnsafe  = "unsafe"
	pathOS      = "os"
	pathStrings = "strings"
	pathSort    = "sort"
	pathBytes   = "bytes"
	pathBinary  = "encoding/binary"
	pathMath    = "math"
	pathBits    = "math/bits"
	pathGodebug = "internal/godebug"
	pathByteAlg = "internal/bytealg"
	pathLite    = "internal/stringslite"
	pathNumbers = "internal/strconv"
	pathReflLit = "internal/reflectlite"
	pathRand    = "math/rand"
	pathRandV2  = "math/rand/v2"
	pathCrypto  = "crypto/rand"
	pathSyscall = "syscall"
	pathCPU     = "internal/cpu"
	pathFIPS    = "crypto/fips140"
	pathInFIPS  = "crypto/internal/fips140"
	pathSig     = "crypto/internal/boring/sig"
	pathConst   = "crypto/internal/constanttime"
	pathTime    = "time"
	pathRuntime = "runtime"
	pathDebug   = "runtime/debug"
	pathSignal  = "os/signal"
	pathIO      = "io"
	pathOSError = "internal/oserror"
	pathUnique  = "unique"
	pathEmbed   = "embed"
	pathNet     = "net"
	pathPoll    = "internal/poll"
	pathWindows = "internal/syscall/windows"
	pathContext = "context"
)

// The booleans of TLA+.
const (
	tlaTrue  = "TRUE"
	tlaFalse = "FALSE"
)

// emptyTuple is a sequence, or a function, without elements in TLA+.
const emptyTuple = "<<>>"

// Names of builtin functions.
const (
	builtinAppend = "append"
	builtinCap    = "cap"
	builtinClear  = "clear"
	builtinClose  = "close"
	builtinCopy   = "copy"
	builtinDelete = "delete"
	builtinLen    = "len"
	builtinPanic  = "panic"
)

// stringMethod is the method that says how a value is printed.
const stringMethod = "String"

// Names of functions of package unsafe.
const (
	unsafeSlice      = "Slice"
	unsafeSliceData  = "SliceData"
	unsafeString     = "String"
	unsafeStringData = "StringData"
)

// boolean returns is in TLA+.
func boolean(is bool) string {
	if is {
		return tlaTrue
	}

	return tlaFalse
}

// isNamed reports whether typ is the type called name in the package at path.
func isNamed(typ types.Type, path, name string) bool {
	named, ok := types.Unalias(typ).(*types.Named)

	return ok && named.Obj().Name() == name && isIn(named, path)
}

// isIn reports whether named is from the package at path.
func isIn(named *types.Named, path string) bool {
	return named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == path
}
