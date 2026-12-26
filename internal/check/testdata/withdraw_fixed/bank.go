// Package bank checks the balance and takes the money under one lock.
package bank

import "sync"

var (
	mu      sync.Mutex
	balance = 100
)

func Withdraw(n int) bool {
	mu.Lock()
	if balance < n {
		mu.Unlock()
		return false
	}
	balance -= n
	mu.Unlock()
	return true
}

//tla:model
func twoWithdrawals() {
	go Withdraw(100)
	go Withdraw(100)
}

//tla:invariant
func nonNegative() bool { return balance >= 0 }
