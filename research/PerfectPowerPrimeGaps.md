For [OEIS A308658](https://oeis.org/A308658), let `pp` enumerate the positive
perfect powers, including 1, and put
\[
 A(n,k)=\pi(pp(n+k))-\pi(pp(n)).
\]
The Lean indexing is zero-based: `pp 0 = 1`, so Lean row `n` is OEIS row `n+1`.
Every endpoint is nonprime, so this difference counts primes strictly between
the endpoints.

The definitions follow @Jakeybakeypants's statement-only
[PR #112700](https://github.com/lefttosolve2/open-math-agents/pull/112700).
That PR's theorem omits the Redmond–Sun premise. The results below prove the
conditional implication described by OEIS; they do not prove its unconditional
statement or settle the Redmond–Sun conjecture.

**Conditional Lean results.**
[PerfectPowerPrimeGaps.lean](PerfectPowerPrimeGaps.lean) defines `RedmondSun`
explicitly: every prime-free interval between distinct perfect powers greater
than 1 belongs to the following ten ordered pairs, from
[A116086](https://oeis.org/A116086) and [A116455](https://oeis.org/A116455).
This is a hypothesis of the theorems, not an added axiom.

| OEIS row | Lower endpoint | Upper endpoint |
|---:|---:|---:|
| 3 | 8 = 2³ | 9 = 3² |
| 6 | 25 = 5² | 27 = 3³ |
| 8 | 32 = 2⁵ | 36 = 6² |
| 14 | 121 = 11² | 125 = 5³ |
| 60 | 2187 = 3⁷ | 2197 = 13³ |
| 72 | 3125 = 5⁵ | 3136 = 56² |
| 216 | 32761 = 181² | 32768 = 2¹⁵ |
| 328 | 79507 = 43³ | 79524 = 282² |
| 361 | 97336 = 46³ | 97344 = 312² |
| 23268 | 503284356 = 22434² | 503284375 = 55⁵ |

Under `RedmondSun`, the base module proves that at most ten rows have `A n 1=0`,
that `A n k>0` for every `k>1`, and that `A n 1>0` whenever
`503284356 < pp n`. A zero first gap cannot start at 1 because of the prime 2.
Every other zero gap must be a listed pair. No listed right endpoint is a
listed left endpoint, so two consecutive zero gaps are impossible. Injectivity
of `pp` bounds the number of zero rows by ten.

[PerfectPowerPrimeGapsExact.lean](PerfectPowerPrimeGapsExact.lean) imports the
base module and strengthens the count to **exactly ten**, still under
`RedmondSun`. It verifies the endpoint power representations and every
prime-free listed interval unconditionally, using explicit proper divisors;
the longest interval has length 19. Under the conjecture, a listed interval
cannot contain a third perfect power, since that would produce two listed
edges sharing an endpoint. Hence each pair gives a zero row. The addendum also
proves, without assuming the conjecture, the equivalence
\[
 \mathrm{RedmondSun}\quad\Longleftrightarrow\quad
 \forall n,\ A(n,1)=0\ \Longrightarrow\ (pp(n),pp(n+1))\text{ is listed}.
\]
The numerical row indices in the table were independently checked by ordinary
integer enumeration of all 23269 perfect powers through 503284375; those
indices are not computed by the Lean proofs.

**An unconditional density consequence of a published prime-gap theorem.**
Among the first \(N\) consecutive perfect-power intervals, all but
\(O(N^{2/3})\) contain more than \(N^{1/5}\) primes. Equivalently,
\[
 \#\{0\le n<N:A(n,1)\le N^{1/5}\}=O(N^{2/3}).
\]
Here is a classical deduction, not a Lean theorem or a claim of historical
priority. Julia Stadlmann's
[*On the mean square gap between primes*, Theorem 1](https://arxiv.org/pdf/2212.10867)
gives, for \(g_p=p_{\mathrm{next}}-p\),
\[
 \sum_{p\le Y}g_p^2\ll_\varepsilon Y^{1.23+\varepsilon}.
\]

Set \(X=(N+1)^2\); the first \(N\) intervals have endpoints at most \(X\),
because the enumeration contains all squares. There are \(O(X^{1/3})\)
nonsquare perfect powers up to \(X\): cubes contribute \(O(X^{1/3})\), and
the remaining odd exponents at least 5 contribute
\(O(X^{1/5}\log X)\). Each affects at most two consecutive intervals. All
remaining intervals are between consecutive squares.

In a dyadic block \(m^2\in[Y,2Y)\), consider square intervals containing at most
\(K\) primes. Cut each at its primes into at most \(K+1\) pieces. Cauchy's
inequality makes the sum of their squared lengths at least
\((2m+1)^2/(K+1)\ge4Y/(K+1)\). Distinct square intervals have disjoint
interiors. Inside a single prime gap, the pieces have total length at most
\(g_p\), so their total squared lengths are at most \(g_p^2\). Apart from
\([1,4]\), handled separately, every contributing left prime is at most
\(6Y\) for \(Y\ge2\). Stadlmann's bound therefore gives
\(O_\varepsilon((K+1)Y^{.23+\varepsilon})\) such intervals. Summing dyadically
up to \(X\), including the nonsquare endpoints, gives
\[
 O_\varepsilon\!\left(X^{1/3}+(K+1)X^{.23+\varepsilon}\right).
\]
Take \(K=\lfloor N^{1/5}\rfloor\) and \(\varepsilon=.001\). Since
\(1/5+2(.23+.001)=.662<2/3\), this proves the stated bound. It allows
infinitely many exceptional intervals and does not prove the conjectured
finite exceptional list.

**An unconditional bound on how many steps a row can wait.** Every sufficiently
large row \(n\) has \(A(n,k)>0\) for some \(k=O(n^{1/20})\).
[Baker–Harman–Pintz, *The difference between consecutive primes, II*](https://doi.org/10.1112/plms/83.3.532)
provides a prime in \((x,x+O(x^{.525})]\) for all sufficiently large \(x\).
This interval contains \(O(1+x^{.025})\) squares. For each exponent \(a\ge3\),
the possible base interval has length
\(O(x^{.525+1/a-1})=o(1)\), uniformly in \(a\), so it contains at most one
integer. There are only \(O(\log x)\) possible exponents. Thus only
\(O(x^{.025}+\log x)=O(x^{.025})\) perfect powers precede the prime; one more
step passes it. Taking \(x=pp(n)\le(n+1)^2\) proves the claim. This too is a
classical literature deduction, separate from the Lean certificates.

**Reproduction.** Both modules compiled with warnings as errors under Lean
4.33.1 and Mathlib v4.33.1, commit
`0df444a360eaa60ab8c11dca51a86af692955474`. For example, use the project's
`formal-conjectures` checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its dependencies and Mathlib
cache available. Neither proof imports an unmerged project statement or
reduction. From that Lake checkout, in a POSIX shell:

```sh
export PATH="$HOME/.elan/bin:$PATH"  # Adjust for a custom elan installation.
D="$(cd /path/to/research && pwd)"
lake env lean -o "$D/PerfectPowerPrimeGaps.olean" -R "$D" \
  -DwarningAsError=true "$D/PerfectPowerPrimeGaps.lean"
lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -o "$1/PerfectPowerPrimeGapsExact.olean" -R "$1" -DwarningAsError=true "$1/PerfectPowerPrimeGapsExact.lean"' sh "$D"
lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean --stdin' sh "$D" <<'LEAN'
import PerfectPowerPrimeGapsExact
#print axioms PerfectPowerPrimeGaps.oeis_implication
#print axioms PerfectPowerPrimeGaps.exactly_ten_zero_gaps
#print axioms PerfectPowerPrimeGaps.redmondSun_iff_adjacent
LEAN
```

All 18 public lemmas and theorems were audited. Their axioms are subsets of
`propext`, `Classical.choice`, and `Quot.sound`; no `sorry`, custom axiom, or
`native_decide` is used. Source SHA256 hashes:

- `PerfectPowerPrimeGaps.lean`: `8D27527EA1CE449BE469990F63AC8388099936536847CF194945874D32EA9EBB`
- `PerfectPowerPrimeGapsExact.lean`: `9C627BA8D8C52C616CD3CDD56D0D3797B2DB04101BAB774C8B4EDCA6B1325EF2`
