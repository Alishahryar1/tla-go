// Package dnspack models github.com/miekg/dns.
package dnspack

import (
	"sync"

	"github.com/miekg/dns"
)

// Model packs the same message in two goroutines, and reads it back.
//
// want 3686 states
//
//tla:model
func Model() {
	const number = 7

	question := new(dns.Msg)
	question.SetQuestion("a.org.", dns.TypeA)
	question.Id = number

	var both sync.WaitGroup

	for range 2 {
		both.Go(func() {
			packed, err := question.Pack()
			if err != nil {
				panic(err)
			}

			got := new(dns.Msg)

			err = got.Unpack(packed)
			if err != nil || got.Id != number || got.Question[0].Name != "a.org." {
				panic("got another message")
			}
		})
	}

	both.Wait()
}
