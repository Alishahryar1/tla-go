// Package squirrelcache models github.com/Masterminds/squirrel.
package squirrelcache

import (
	"context"
	"database/sql"
	"sync"

	"github.com/Masterminds/squirrel"
)

// database counts the statements that it prepares.
type database struct{ prepared int }

func (d *database) Prepare(string) (*sql.Stmt, error) {
	d.prepared++

	return new(sql.Stmt), nil
}

func (d *database) PrepareContext(_ context.Context, query string) (*sql.Stmt, error) {
	return d.Prepare(query)
}

// prepare leaves it to the cache to close the statement.
func prepare(cache squirrel.Preparer, query string) *sql.Stmt {
	statement, err := cache.Prepare(query)
	if err != nil {
		panic(err)
	}

	return statement
}

// Model prepares the same statement in two goroutines. The cache does it once.
//
// want 662 states
//
//tla:model
func Model() {
	query, args, err := squirrel.Select("name").From("users").Where(squirrel.Eq{"id": 1}).ToSql()
	if err != nil || query != "SELECT name FROM users WHERE id = ?" || len(args) != 1 {
		panic(query)
	}

	users := &database{prepared: 0}
	cache := squirrel.NewStmtCache(users)

	var (
		got  [2]*sql.Stmt
		both sync.WaitGroup
	)

	for i := range got {
		both.Go(func() { got[i] = prepare(cache, query) })
	}

	both.Wait()

	if users.prepared != 1 || got[0] != got[1] {
		panic("prepared it again")
	}
}
