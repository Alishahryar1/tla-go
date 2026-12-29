package translate

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/types"
	"maps"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/packages"
)

// The compiler gives variables with a //go:embed directive the contents of files. In models,
// variables of the replacement of package embed stand for them, which have the same value.

// embedded is a variable with files.
type embedded struct {
	name     string // of the one that stands for it
	typ      types.Type
	pkg      *packages.Package
	patterns []string
}

// addEmbedded notes the patterns, which are the text of a directive, for the variable after it.
func (p *Package) addEmbedded(pkg *packages.Package, names []*ast.Ident, text string) {
	if len(names) != 1 {
		return // the compiler does not allow that
	}

	variable := pkg.TypesInfo.Defs[names[0]]

	files := p.embedded[variable]
	if files == nil {
		files = &embedded{name: fmt.Sprintf("files%d", len(p.embedded)+1), typ: variable.Type(), pkg: pkg, patterns: nil}
		p.embedded[variable] = files
	}

	files.patterns = append(files.patterns, patternsIn(text)...)
}

// patternsIn returns the patterns in the text of a directive, which can be in quotes.
func patternsIn(text string) []string {
	var found []string

	for text = strings.TrimSpace(text); text != ""; text = strings.TrimSpace(text) {
		quoted, err := strconv.QuotedPrefix(text)
		if err == nil {
			pattern, _ := strconv.Unquote(quoted)
			found, text = append(found, pattern), text[len(quoted):]

			continue
		}

		end := strings.IndexAny(text, " \t")
		if end < 0 {
			end = len(text)
		}

		found, text = append(found, text[:end]), text[end:]
	}

	return found
}

// describeEmbedded adds the variables that stand for these to the generated files.
func (p *Package) describeEmbedded(gen *generator) error {
	out := new(strings.Builder)
	gen.src[pathEmbed] = out

	all := make([]*embedded, len(p.embedded))
	for _, files := range p.embedded {
		index, _ := strconv.Atoi(strings.TrimPrefix(files.name, "files"))
		all[index-1] = files
	}

	for _, files := range all {
		texts, err := files.read()
		if err != nil {
			return err
		}

		named, ok := types.Unalias(files.typ).(*types.Named)
		if ok && isIn(named, pathEmbed) {
			fmt.Fprintf(out, "var %s = FS{&[]file{%s}}\n\n", files.name, tree(texts))

			continue
		}

		for _, text := range texts { // there is one
			fmt.Fprintf(out, "var %s = %s(%s)\n\n", files.name, gen.alias(files.typ), strconv.Quote(text))
		}
	}

	return nil
}

// read returns the files that the patterns match, by their paths from the directory of the package.
func (e *embedded) read() (map[string]string, error) {
	texts := map[string]string{}

	for _, file := range e.pkg.EmbedFiles {
		name, err := filepath.Rel(filepath.Dir(e.pkg.GoFiles[0]), file)
		if err != nil {
			return nil, fmt.Errorf("finding an embedded file: %w", err)
		}

		name = filepath.ToSlash(name)

		if !slices.ContainsFunc(e.patterns, func(pattern string) bool { return embeds(pattern, name) }) {
			continue
		}

		data, err := os.ReadFile(filepath.Clean(file))
		if err != nil {
			return nil, fmt.Errorf("reading an embedded file: %w", err)
		}

		texts[name] = string(data)
	}

	return texts, nil
}

// embeds reports whether pattern stands for the file called name, or for a directory that it is
// in. Of those, it leaves out what starts with a dot or an underscore unless the pattern starts
// with all.
func embeds(pattern, name string) bool {
	pattern, all := strings.CutPrefix(pattern, "all:")

	for dir := name; dir != "."; dir = path.Dir(dir) {
		if matches, _ := path.Match(pattern, dir); matches {
			return true
		}

		if first := path.Base(dir)[0]; !all && (first == '.' || first == '_') {
			return false
		}
	}

	return false
}

// tree returns the files and their directories, in the order that package embed needs: by
// directory first.
func tree(texts map[string]string) string {
	for _, name := range slices.Collect(maps.Keys(texts)) {
		for dir := path.Dir(name); dir != "."; dir = path.Dir(dir) {
			texts[dir+"/"] = ""
		}
	}

	names := slices.Collect(maps.Keys(texts))

	slices.SortFunc(names, func(one, other string) int {
		one, other = strings.TrimSuffix(one, "/"), strings.TrimSuffix(other, "/")

		return cmp.Or(strings.Compare(path.Dir(one), path.Dir(other)), strings.Compare(path.Base(one), path.Base(other)))
	})

	files := make([]string, len(names))
	for index, name := range names {
		files[index] = fmt.Sprintf("{name: %s, data: %s}", strconv.Quote(name), strconv.Quote(texts[name]))
	}

	return strings.Join(files, ", ")
}
