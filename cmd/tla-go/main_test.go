package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

func TestRun(t *testing.T) {
	jar := os.Getenv("TLA2TOOLS_JAR")
	if jar == "" {
		jar = filepath.Join("..", "..", ".tools", "tla2tools.jar")
	}
	const testdata = "../../internal/check/testdata/"
	endless := t.TempDir()
	for name, text := range map[string]string{
		"go.mod": "module p\n\ngo 1.26\n",
		"p.go":   "package p\n\nvar x int\n\n//tla:model\nfunc model() { for { x++ } }\n",
	} {
		if err := os.WriteFile(filepath.Join(endless, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	tests := []struct {
		name   string
		args   []string
		status int
		want   string
	}{
		{"broken", []string{"check", "-tlc", jar, testdata + "withdraw_broken"}, 1, "balance=-100 mu=locked"},
		{"fixed", []string{"check", "-tlc", jar, testdata + "withdraw_fixed"}, 0, "ok    twoWithdrawals"},
		{"endless", []string{"check", "-tlc", jar, "-timeout", "5s", endless}, 2, "did not finish"},
		{"no TLC", []string{"check", "-tlc", ""}, 2, "TLC not found"},
		{"no command", nil, 2, "usage:"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			shard.Parallel(t)
			var out strings.Builder
			if status := run(tt.args, &out, &out); status != tt.status {
				t.Errorf("status = %d, want %d", status, tt.status)
			}
			if !strings.Contains(out.String(), tt.want) {
				t.Errorf("output does not contain %q:\n%s", tt.want, out.String())
			}
		})
	}
}
