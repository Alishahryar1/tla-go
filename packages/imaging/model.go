// Package imaging models github.com/disintegration/imaging.
package imaging

import (
	"image/color"

	"github.com/disintegration/imaging"
)

// Model inverts an image, which imaging does with several goroutines.
//
// want 507 states
//
//tla:model
func Model() {
	const size, most = 2, 255

	src := imaging.New(size, size, color.NRGBA{R: 0, G: most, B: 0, A: most})
	want := color.NRGBA{R: most, G: 0, B: most, A: most}
	inverted := imaging.Invert(src)

	for x := range size {
		for y := range size {
			if inverted.NRGBAAt(x, y) != want {
				panic("another color")
			}
		}
	}
}
