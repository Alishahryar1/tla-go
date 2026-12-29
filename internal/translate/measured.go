package translate

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// measured is what in the source can hold a number that was worked out from the time between two
// moments. Each limit lets the clock get to more moments, so limits that are made from such
// numbers would never come to an end.
//
// This does not follow all ways that a value can take, such as through parameters, as a place
// can only add a few limits in any case.
type measured struct {
	vars    map[types.Object]bool // fields and package variables
	results map[string]bool       // functions by their names, for methods without the receiver
	seen    map[ssa.Value]bool    // what is being looked at
	grown   bool
}

// measured returns what is so in the code of the model and of the libraries that it uses.
func (p *Package) measured() *measured {
	if p.facts.measured == nil {
		functions := p.functionsOf(p.ssa)

		for path, pkg := range p.followed {
			if !p.graph.standard(path) {
				functions = append(functions, p.functionsOf(pkg)...)
			}
		}

		p.facts.measured = findMeasured(functions)
	}

	return p.facts.measured
}

// functionsOf returns all functions in the source of pkg.
func (p *Package) functionsOf(pkg *ssa.Package) []*ssa.Function {
	var functions []*ssa.Function

	add := func(function *ssa.Function) {
		if function != nil {
			functions = append(functions, function)
		}
	}

	for _, member := range pkg.Members {
		switch member := member.(type) {
		case *ssa.Function:
			add(member)
		case *ssa.Type:
			if named, ok := types.Unalias(member.Type()).(*types.Named); ok {
				for method := range named.Methods() {
					add(pkg.Prog.FuncValue(method))
				}
			}
		}
	}

	for index := 0; index < len(functions); index++ { // it grows
		functions = append(functions, functions[index].AnonFuncs...)
	}

	return functions
}

// findMeasured looks through functions until there is nothing more to find.
func findMeasured(functions []*ssa.Function) *measured {
	found := &measured{vars: map[types.Object]bool{}, results: map[string]bool{}, seen: nil, grown: true}

	for found.grown {
		found.grown = false

		for _, function := range functions {
			for _, block := range function.Blocks {
				for _, instr := range block.Instrs {
					found.follow(function, instr)
				}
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
	if _, several := val.Type().(*types.Tuple); !several && !isNumber(val.Type()) {
		return false
	}

	switch node := val.(type) {
	case *ssa.Call:
		return isGap(node) || m.returnsOne(&node.Call) || m.from(node.Call.Args...)
	case *ssa.UnOp:
		if node.Op == token.MUL {
			obj := variable(node.X)

			return obj != nil && m.vars[obj]
		}

		return m.from(node.X)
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
