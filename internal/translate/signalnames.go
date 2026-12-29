package translate

import (
	"fmt"
	"go/ast"
	"go/parser"
	"strings"
)

// The names of signals are different on each system. Package syscall has a table of them that
// nobody else can use, so its replacement gets the names from the source.

// describeSignals adds a function for them to the generated files.
func (p *Package) describeSignals(gen *generator) {
	out := new(strings.Builder)
	gen.src[pathSyscall] = out

	if p.graph[pathSignal] == nil {
		out.WriteString("func noModel(what string)\n\n" +
			"func signalText(num int) string {\n" +
			"\tnoModel(\"the name of a signal without package os/signal\")\n\treturn \"\"\n}\n")

		return
	}

	out.WriteString("func signalText(num int) string {\n\tswitch num {\n")

	for _, entry := range p.signals() {
		named, ok := entry.(*ast.KeyValueExpr)
		if !ok {
			continue
		}

		num, isNum := named.Key.(*ast.BasicLit)
		name, isName := named.Value.(*ast.BasicLit)

		if isNum && isName {
			fmt.Fprintf(out, "\tcase %s:\n\t\treturn %s\n", num.Value, name.Value)
		}
	}

	out.WriteString("\t}\n\treturn \"signal \" + itoa(num)\n}\n\nfunc itoa(n int) string\n")
}

// signals returns the entries of the table with the names of signals.
func (p *Package) signals() []ast.Expr {
	for _, file := range p.graph[pathSyscall].GoFiles {
		for _, decl := range parsed(file, parser.SkipObjectResolution).Decls {
			group, ok := decl.(*ast.GenDecl)
			if !ok {
				continue
			}

			for _, spec := range group.Specs {
				table, ok := spec.(*ast.ValueSpec)
				if ok && table.Names[0].Name == "signals" && len(table.Values) == 1 {
					return as[ast.CompositeLit](table.Values[0]).Elts
				}
			}
		}
	}

	return nil
}
