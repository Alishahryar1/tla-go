package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/types"
	"strings"
)

// The names of signals and the texts of errors are different on each system. Package syscall
// has tables of them that nobody else can use, so its replacement gets them from the source.

// describeSystem adds functions for them to the generated files.
func (p *Package) describeSystem(gen *generator) {
	if p.graph[pathSyscall] == nil {
		return
	}

	out := new(strings.Builder)
	gen.src[pathSyscall] = out

	out.WriteString("func itoa(n int) string\n\n")

	if p.graph[pathSignal] == nil {
		out.WriteString("func noModel(what string)\n\n" +
			"func signalText(num int) string {\n" +
			"\tnoModel(\"the name of a signal without package os/signal\")\n\treturn \"\"\n}\n")
	} else {
		p.writeTable(out, "signals", "signalText", `"signal " + itoa(num)`)
	}

	p.writeTable(out, "errors", "errnoText", "systemText(num)")
	fmt.Fprintf(out, "const windowsOnly = %s\n", p.systemNumber("EWINDOWS"))
}

// writeTable writes a function called name that returns the text in table for a number, or else
// what the expression other says.
func (p *Package) writeTable(out *strings.Builder, table, name, other string) {
	fmt.Fprintf(out, "func %s(num int) string {\n\tswitch num {\n", name)

	for _, entry := range p.systemTable(table) {
		named, ok := entry.(*ast.KeyValueExpr)
		if !ok {
			continue
		}

		if text, isText := named.Value.(*ast.BasicLit); isText {
			fmt.Fprintf(out, "\tcase %s:\n\t\treturn %s\n", p.numberOf(named.Key), text.Value)
		}
	}

	fmt.Fprintf(out, "\t}\n\treturn %s\n}\n\n", other)
}

// numberOf returns the number that key, an index of a table, stands for. On Windows, that is
// the name of an error minus where the table starts.
func (p *Package) numberOf(key ast.Expr) string {
	switch key := key.(type) {
	case *ast.BasicLit:
		return key.Value
	case *ast.BinaryExpr:
		return p.systemNumber(as[ast.Ident](key.X).Name)
	default:
		return p.systemNumber(as[ast.Ident](key).Name)
	}
}

// systemNumber returns the value of a constant of package syscall, or 0 if this system does not
// have that.
func (p *Package) systemNumber(name string) string {
	number, ok := p.graph[pathSyscall].Types.Scope().Lookup(name).(*types.Const)
	if !ok {
		return "0"
	}

	return constant.ToInt(number.Val()).ExactString()
}

// systemTable returns the entries of the table called name.
func (p *Package) systemTable(name string) []ast.Expr {
	for _, file := range p.graph[pathSyscall].GoFiles {
		for _, decl := range parsed(file, parser.SkipObjectResolution).Decls {
			group, ok := decl.(*ast.GenDecl)
			if !ok {
				continue
			}

			for _, spec := range group.Specs {
				table, ok := spec.(*ast.ValueSpec)
				if ok && table.Names[0].Name == name && len(table.Values) == 1 {
					return as[ast.CompositeLit](table.Values[0]).Elts
				}
			}
		}
	}

	return nil
}
