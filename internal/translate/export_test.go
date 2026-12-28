package translate

// Missing returns the packages that one attempt to translate the first model finds missing.
func (p *Package) Missing() []string {
	const steps = 1000

	return p.attempt(p.Models[0], Options{Wide: false, Steps: steps, Around: nil, Unset: nil}).more
}
