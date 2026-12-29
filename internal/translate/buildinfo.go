package translate

import (
	"fmt"
	"maps"
	"slices"
	"strings"
)

// The go command writes into each program how it was built. The replacements of packages runtime
// and runtime/debug get that as constants.

// describeBuild adds these to the generated files.
func (p *Package) describeBuild(gen *generator) {
	const version = "const goVersion = %q\n"

	gen.src[pathRuntime], gen.src[pathDebug] = new(strings.Builder), new(strings.Builder)
	fmt.Fprintf(gen.src[pathRuntime], version, p.settings.version)

	main := ""
	if mod := p.graph[p.path].Module; mod != nil {
		main = mod.Path
	}

	out := gen.src[pathDebug]
	fmt.Fprintf(out, version+"\nconst packagePath, modulePath = %q, %q\n", p.settings.version, p.path, main)

	// The path and version of each module that packages of the program are in, and of the one that
	// replaces it.
	out.WriteString("\nvar dependencies = [][4]string{\n")

	used := map[string][4]string{}

	for _, pkg := range p.graph {
		if mod := pkg.Module; mod != nil && !mod.Main {
			used[mod.Path] = [4]string{mod.Path, mod.Version, "", ""}
			if by := mod.Replace; by != nil {
				used[mod.Path] = [4]string{mod.Path, mod.Version, by.Path, by.Version}
			}
		}
	}

	for _, path := range slices.Sorted(maps.Keys(used)) {
		mod := used[path]
		fmt.Fprintf(out, "\t{%q, %q, %q, %q},\n", mod[0], mod[1], mod[2], mod[3])
	}

	out.WriteString("}\n")
}
