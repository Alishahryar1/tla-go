// Package bank checks the balance and takes the money under two separate
// locks, so another goroutine can get in between.
package bank

import "sync"

var (
	mu      sync.Mutex
	balance = 100
)

func Withdraw(n int) bool {
	mu.Lock()
	ok := balance >= n
	mu.Unlock()
	if !ok {
		return false
	}
	mu.Lock()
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
