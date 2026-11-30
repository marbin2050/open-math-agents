// Deterministic census of OeisA233566.conjecture_2; standard library only.
// go build -o <temporary binary> .oma/TotientCensus.go
// <temporary binary> 1000000
package main

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"os"
	"runtime"
	"strconv"
	"time"
)

type Witness struct {
	N   uint32 `json:"n"`
	P   uint32 `json:"p"`
	M   uint32 `json:"n_minus_p"`
	Phi uint32 `json:"phi_n_minus_p"`
	Q   uint64 `json:"q"`
}

func main() {
	runtime.GOMAXPROCS(1)
	started := time.Now()
	limit := 1000000
	if len(os.Args) > 1 {
		parsed, err := strconv.Atoi(os.Args[1])
		if err != nil {
			panic(err)
		}
		limit = parsed
	}
	if limit < 3 || limit > 1000000 {
		panic("supported input: 3..1000000")
	}
	const searchLimit = 10000
	root := 0
	for (root+1)*(root+1) <= limit {
		root++
	}
	// Greater than searchLimit*sqrt(limit), proved using integer arithmetic.
	trialLimit := searchLimit * (root + 1)
	composite := make([]bool, trialLimit+1)
	primes := make([]uint32, 0)
	for p := 2; p <= trialLimit; p++ {
		if !composite[p] {
			primes = append(primes, uint32(p))
			if p <= trialLimit/p {
				for m := p * p; m <= trialLimit; m += p {
					composite[m] = true
				}
			}
		}
	}
	phi := make([]uint32, limit+1)
	for n := 1; n <= limit; n++ {
		phi[n] = uint32(n)
	}
	for _, p := range primes {
		if int(p) > limit {
			break
		}
		for m := int(p); m <= limit; m += int(p) {
			phi[m] -= phi[m] / p
		}
	}
	var trialDivisions, primalityTests uint64
	isPrime := func(q uint64) bool {
		primalityTests++
		if q < 2 {
			return false
		}
		for _, r32 := range primes {
			r := uint64(r32)
			if r > q/r {
				return true
			}
			trialDivisions++
			if q%r == 0 {
				return false
			}
		}
		// All primes <= trialLimit were tested. This guard makes exhaustion safe.
		b := uint64(trialLimit) + 1
		if b > q/b {
			return true
		}
		panic("primality sieve too short")
	}
	checksum := sha256.New()
	var row [16]byte
	var records []Witness
	var worst []Witness
	var maxP uint32
	var maxQ Witness
	histogram := make(map[uint32]uint64)
	var checked, candidates uint64
	fmt.Printf("PARAMETERS n_first=3 n_last=%d search_p_max=%d trial_prime_limit=%d primes=%d software=%s one_go_cpu=true\n", limit, searchLimit, trialLimit, len(primes), runtime.Version())
	for n := 3; n <= limit; n++ {
		found := false
		for _, p := range primes {
			if p >= uint32(n) || p > searchLimit {
				break
			}
			candidates++
			m := uint32(n) - p
			// p<=10000 and phi(m)<=m<=1000000 imply p*p*phi(m)<2^64.
			q := uint64(p)*uint64(p)*uint64(phi[m]) - 1
			if !isPrime(q) {
				continue
			}
			found = true
			checked++
			w := Witness{uint32(n), p, m, phi[m], q}
			histogram[p]++
			if p > maxP {
				maxP = p
				records = append(records, w)
				worst = []Witness{w}
				fmt.Printf("RECORD n=%d p=%d m=%d phi=%d q=%d\n", n, p, m, phi[m], q)
			} else if p == maxP {
				worst = append(worst, w)
			}
			if q > maxQ.Q {
				maxQ = w
			}
			binary.LittleEndian.PutUint32(row[0:4], uint32(n))
			binary.LittleEndian.PutUint32(row[4:8], p)
			binary.LittleEndian.PutUint64(row[8:16], q)
			checksum.Write(row[:])
			break
		}
		if !found {
			panic(fmt.Sprintf("no witness found: n=%d; search exhausted, not a counterexample", n))
		}
		if n%100000 == 0 {
			fmt.Printf("PROGRESS n=%d max_minimal_p=%d seconds=%.3f\n", n, maxP, time.Since(started).Seconds())
		}
	}
	summary := map[string]interface{}{
		"n_first": 3, "n_last": limit, "checked": checked, "failures": 0,
		"minimal_p_search_limit": searchLimit, "trial_prime_limit": trialLimit,
		"records": records, "max_minimal_p": maxP, "max_minimal_p_cases": worst,
		"largest_q_among_smallest_witnesses": maxQ, "minimal_p_histogram": histogram,
		"candidate_tests": candidates, "primality_tests": primalityTests, "trial_divisions": trialDivisions,
		"witness_sha256_le_u32_n_u32_p_u64_q": fmt.Sprintf("%x", checksum.Sum(nil)),
		"runtime_seconds":                     time.Since(started).Seconds(), "software": runtime.Version(),
		"primality_method": "exact trial division by complete sieved primes through sqrt(q)",
	}
	encoded, err := json.Marshal(summary)
	if err != nil {
		panic(err)
	}
	fmt.Printf("SUMMARY %s\n", encoded)
}
