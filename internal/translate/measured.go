package translate

import (
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// measured is what in the source can hold a number that was worked out from the time between two
// moments. Each limit lets the clock get to more moments, so limits that are made from such
// numbers would never come to an end.
//
// A parameter is one only if all calls pass one, since a limit that is not made
// from such a number has to count. This does not follow all ways that a value can take, as a
// place can only add a few limits in any case.
type measured struct {
	vars    map[types.Object]bool // fields and package variables
	results map[string]bool       // functions by their names, for methods without the receiver
	params  map[parameter]bool
	others  map[parameter]bool // that get another value, as far as is known
	seen    map[ssa.Value]bool // what is being looked at
	grown   bool
}

// measured returns what is so in the code that the model can get to.
func (c *compiler) measured() *measured {
	known := c.pkg.facts.measured
	if known[c.model] == nil {
		known[c.model] = findMeasured(c.pkg.reachable(c.model))
	}

	return known[c.model]
}

// reachable returns the functions that model and the initialization of packages can get to, apart
// from those of the standard library.
func (p *Package) reachable(model *ssa.Function) []*ssa.Function {
	found := &reach{pkg: p, seen: map[*ssa.Function]bool{}, types: map[types.Type]bool{}, functions: nil}
	found.add(model)
	found.add(p.ssa.Func("init"))

	for _, path := range slices.Sorted(maps.Keys(p.followed)) {
		found.add(p.followed[path].Func("init"))
	}

	for index := 0; index < len(found.functions); { // it grows
		function := found.functions[index]
		index++

		for _, block := range function.Blocks {
			for _, instr := range block.Instrs {
				found.follow(instr)
			}
		}
	}

	return found.functions
}

// reach is a search for the functions that a program can get to.
type reach struct {
	pkg       *Package
	seen      map[*ssa.Function]bool
	types     map[types.Type]bool // in interfaces
	functions []*ssa.Function
}

func (r *reach) add(function *ssa.Function) {
	if function == nil || r.seen[function] {
		return
	}

	r.seen[function] = true

	if pkg := function.Package(); pkg == nil || !r.pkg.graph.standard(pkg.Pkg.Path()) {
		r.functions = append(r.functions, function)
	}
}

// follow adds the functions that instr mentions, and the methods of what it puts in an interface.
func (r *reach) follow(instr ssa.Instruction) {
	for _, operand := range instr.Operands(nil) {
		if function, ok := (*operand).(*ssa.Function); ok {
			r.add(function)
		}
	}

	boxed, ok := instr.(*ssa.MakeInterface)
	if !ok || r.types[boxed.X.Type()] {
		return
	}

	r.types[boxed.X.Type()] = true

	prog := instr.Parent().Prog
	for method := range prog.MethodSets.MethodSet(boxed.X.Type()).Methods() {
		r.add(prog.MethodValue(method))
	}
}

// parameter is one of a function, by the name of that.
type parameter struct {
	function string
	index    int
}

// findMeasured looks through functions until there is nothing more to find.
func findMeasured(functions []*ssa.Function) *measured {
	found := &measured{vars: map[types.Object]bool{}, results: map[string]bool{},
		params: map[parameter]bool{}, others: nil, seen: nil, grown: true}

	for found.grown {
		found.grown = false
		passed := map[parameter]bool{}
		found.others = map[parameter]bool{}

		for _, function := range functions {
			for _, block := range function.Blocks {
				for _, instr := range block.Instrs {
					found.follow(function, instr)

					if call, ok := instr.(ssa.CallInstruction); ok {
						found.pass(call.Common(), passed)
					}
				}
			}
		}

		for param := range passed {
			if !found.others[param] && !found.params[param] {
				found.params[param], found.grown = true, true
			}
		}
	}

	return found
}

// follow notes where instr puts such a number.
func (m *measured) follow(function *ssa.Function, instr ssa.Instruction) {
	switch instr := instr.(type) {
	case *ssa.Store:
		if obj := variable(instr.Addr); obj != nil && !m.vars[obj] && m.has(instr.Val) {
			m.vars[obj], m.grown = true, true
		}
	case *ssa.Return:
		if name := resultName(function); !m.results[name] && m.hasAny(instr.Results) {
			m.results[name], m.grown = true, true
		}
	}
}

// pass notes which parameters call passes such numbers for, and which it does not.
func (m *measured) pass(call *ssa.CallCommon, passed map[parameter]bool) {
	function := call.StaticCallee()
	if function == nil {
		return
	}

	name := fullName(function)

	for index, arg := range call.Args {
		if !isReal(arg.Type()) {
			continue
		}

		if m.has(arg) {
			passed[parameter{name, index}] = true
		} else {
			m.others[parameter{name, index}] = true
		}
	}
}

// variable returns the field or package variable at addr, or nil.
func variable(addr ssa.Value) types.Object {
	switch addr := addr.(type) {
	case *ssa.FieldAddr:
		structure := as[types.Struct](elem(addr.X.Type()).Underlying())

		return structure.Field(addr.Field).Origin()
	case *ssa.Global:
		return addr.Object()
	default:
		return nil
	}
}

// resultName is the same for all methods that a call through an interface can get to.
func resultName(function *ssa.Function) string {
	if function.Signature.Recv() != nil {
		return "." + function.Name()
	}

	return fullName(function)
}

// fullName is the same for all instances of a generic function.
func fullName(function *ssa.Function) string {
	if origin := function.Origin(); origin != nil {
		function = origin
	}

	return function.String()
}

// has reports whether val is such a number, or has one among other results of a call.
func (m *measured) has(val ssa.Value) bool {
	m.seen = map[ssa.Value]bool{}

	return m.from(val)
}

func (m *measured) hasAny(vals []ssa.Value) bool {
	m.seen = map[ssa.Value]bool{}

	return m.from(vals...)
}

func (m *measured) from(vals ...ssa.Value) bool {
	for _, val := range vals {
		if m.seen[val] {
			continue
		}

		m.seen[val] = true
		if m.isMeasured(val) {
			return true
		}
	}

	return false
}

func (m *measured) isMeasured(val ssa.Value) bool {
	if _, several := val.Type().(*types.Tuple); !several && !isReal(val.Type()) {
		return false
	}

	switch node := val.(type) {
	case *ssa.Call:
		return isGap(node) || m.returnsOne(&node.Call) || m.from(node.Call.Args...)
	case *ssa.UnOp:
		if node.Op == token.MUL {
			return m.vars[variable(node.X)]
		}

		return m.from(node.X)
	case *ssa.Parameter:
		index := slices.Index(node.Parent().Params, node)

		return m.params[parameter{fullName(node.Parent()), index}]
	default:
		return m.from(madeOf(val)...)
	}
}

// madeOf returns the values that val is calculated from, or one of which it is.
func madeOf(val ssa.Value) []ssa.Value {
	switch node := val.(type) {
	case *ssa.BinOp:
		return []ssa.Value{node.X, node.Y}
	case *ssa.Phi:
		return node.Edges
	case *ssa.Convert:
		return []ssa.Value{node.X}
	case *ssa.ChangeType:
		return []ssa.Value{node.X}
	case *ssa.Extract:
		return []ssa.Value{node.Tuple}
	default:
		return nil
	}
}

// returnsOne reports whether what call gets to returns such a number.
func (m *measured) returnsOne(call *ssa.CallCommon) bool {
	if call.IsInvoke() {
		return m.results["."+call.Method.Name()]
	}

	function := call.StaticCallee()

	return function != nil && m.results[resultName(function)]
}
