# A056777: counting all simultaneous jump solutions

Contributed by GitHub account **marbin2050**, with assistance from Codex.

For a fixed positive integer h, let N_h(X) count composite integers
n≤X for which

```text
φ(n+h)=φ(n)+h,   σ(n+h)=σ(n)+h.                             (1)
```

**Theorem.** Unconditionally,

```text
N_12(X)=o(X/log X).                                         (2)
```

This counts **all** solutions, including every possible repeated-prime
or many-prime-factor configuration. No prime-quadruplet classification
is assumed. The proof also gives (2) with 12 replaced by any fixed
positive h not divisible by 8. For h≡2 modulo 4 there is the stronger
bound, for every ε>0,

```text
N_h(X) ≪_{h,ε} X/(log X)^(2−ε).                            (3)
```

The shift-12 proof has two parts. When the low 2-adic totient and
divisor-sum valuations occur at distinct endpoints, a published
shifted multiplicative-function bound gives almost two logarithmic
savings. When they occur at the same endpoint, a summable family of
prime-times-square cores and an auxiliary-prime sieve give the
little-o conclusion. Constants in the latter step are not asserted
uniform as the core or auxiliary prime grows.

## 1. Two low-valuation endpoints

Both endpoints in (1) are composite. Indeed n is composite by
definition. If n+h were prime, equality of cototients would give
`n−φ(n)=1`, forcing n to be prime too. Thus all totients here are
positive and even. In particular odd h has no solutions.

For h=12, the difference in each equation is not divisible by 8.
Consequently one of n,n+12 has v₂(φ)≤2, and one has v₂(σ)≤2.
Choose one endpoint of each kind. Either they are distinct, or
some endpoint m satisfies both inequalities. Covering the solution
set by these cases does not require the choices to be unique.

Let ω_o(m) count distinct odd primes dividing m, and let κ_o(m)
count odd primes occurring to an odd exponent in m. The standard
prime-power formulas give

```text
v₂(φ(m))≥ω_o(m),   v₂(σ(m))≥κ_o(m).                         (4)
```

For the second inequality, σ(p^b) is even for an odd p and odd b.
The 2-power factor contributes an odd divisor sum and does not affect
it. These elementary inequalities retain repeated prime factors;
no squarefree approximation is being made.

## 2. Distinct endpoints: a direct Nair–Tenenbaum application

Fix 0<z<1/2 and define the multiplicative functions

```text
f(m)=z^ω_o(m),   g(m)=z^κ_o(m).                              (5)
```

Both are positive and at most 1. For coprime a,b, either function obeys
`F(ab)=F(a)F(b)≤F(b)`, so it satisfies the growth class used by
Nair and Tenenbaum with A=B=1 and any allowed positive exponent.
In particular there is no need to assume monotonicity of g under
multiplication by a noncoprime integer.

The primary analytic input is M. Nair and G. Tenenbaum,
[*Short sums of certain arithmetic functions*, Acta Math. 180
(1998), 119–144](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf),
Theorem 1 and its displayed consequence (7), in the authors' PDF
pp.2–3. Apply (7) to the coprime linear polynomials t and t+12.
Their individual root counts are identically 1. Their product has
no fixed prime divisor: at 2 there is just one root since 12 is
even, and at every odd prime there are at most two roots.
The shift and discriminant are fixed. Thus on a dyadic interval,

```text
Σ_{Y<t≤2Y} f(t)g(t+12)
 ≪_z Y [∏_{p≤Y}(1−1/p)]²
        [Σ_{d≤Y}f(d)/d] [Σ_{d≤Y}g(d)/d].                    (6)
```

At every odd prime both functions have value z, and all their
higher-prime-power values are at most 1. Euler-product majorization
and Mertens' theorem therefore give, for F=f or g,

```text
Σ_{d≤Y}F(d)/d
 ≤∏_{p≤Y}(1+Σ_{ν≥1}F(p^ν)/p^ν)
 ≪_z exp(zΣ_{p≤Y}1/p) ≪_z (log Y)^z.                        (7)
```

The prime 2 costs only a bounded factor. If ω_o(t)≤2 and
κ_o(t+12)≤2, the product in (5) is at least z⁴. Equations
(6),(7), and then the reversed orientation, show that all solutions
whose chosen endpoints are distinct contribute at most

```text
O_z(X/(log X)^(2−2z)).                                     (8)
```

Summing dyadic intervals gives the displayed global bound; the
initial interval below √X is harmless. Taking any fixed z<1/2
already makes (8) little-o of X/log X. Taking z arbitrarily small
gives the exponent 2−ε for this part. Henriot's discriminant-uniform
refinement is not needed here, since the shift is fixed.

## 3. A common low endpoint: its exact structural cover

Suppose m has v₂(φ(m))≤2 and v₂(σ(m))≤2. Write
`m=2^e∏p_i^{b_i}`, with p_i odd. Then e≤3 and there are at
most two distinct odd primes.

There is a useful combined budget. If an odd prime p has odd
exponent b, the factor p−1 occurs in φ(m), and p+1 divides
σ(p^b). Since one of p−1,p+1 is divisible by 4 and the other
by 2, this prime contributes at least 3 to
`v₂(φ(m))+v₂(σ(m))`. The total is at most 4. Thus at most one
odd prime can have odd exponent.

If every odd-prime exponent is at least 2, the odd part is powerful.
These m contribute O(√X) up to X: every powerful integer can be
written uniquely as b²c³ with c squarefree, and
`Σ_c√(X/c³)≪√X`. The four possible factors 2^e do not change
the bound. The odd part 1 is included in this cover.

Otherwise an odd prime P has exponent exactly 1. It is the only
one, and any other odd-prime exponent must be even. Thus

```text
m=aP,  P odd prime, P∤a,
a∈C := {2^e : 0≤e≤3}
       ∪ {2^e r^(2j) : 0≤e≤3, r odd prime, j≥1}.             (9)
```

This is a cover; it is not claimed that every listed core satisfies
the low-valuation conditions. In actual solutions a=1 would make
m prime and is excluded, but keeping it only enlarges the bounds.
The family has the two properties

```text
Σ_{a∈C}1/a<∞,   #{a∈C:a≤U}≪√U.                            (10)
```

For the first, the infinite part is bounded by a fixed multiple
of `Σ_r1/(r²−1)`. For the second, each infinite part with fixed
e consists of 2^e times squares of integers. These observations
avoid any uniform prime-count estimate for the cores themselves.

## 4. A fixed-core totient-jump lemma

**Lemma.** For every fixed a≥1 and fixed nonzero integer D,
the number of primes P≤Y with P∤a, aP+D>1 and

```text
φ(aP+D)=φ(a)(P−1)+D                                        (11)
```

is o(Y/log Y).

Choose any sufficiently large auxiliary prime ℓ not dividing
`aφ(a)D`. Modulo ℓ, the right side of (11) vanishes in just
one residue class of P. Primes in that exceptional class have
upper density at most `1/(ℓ−1)` on the prime scale: the fixed-modulus
prime number theorem gives at most

```text
(1/(ℓ−1)+o(1))Y/log Y.                                     (12)
```

If the class is zero there is only P=ℓ instead, an even smaller
contribution. A primary quantitative source sufficient for (12) is
Bennett, Martin, O'Bryant and Rechnitzer,
[*Explicit bounds for primes in arithmetic progressions*,
arXiv:1802.00085v3](https://arxiv.org/abs/1802.00085v3),
Theorem 1.3. ℓ is fixed while Y tends to infinity.

For every other P satisfying (11), the integer aP+D cannot have
any prime factor t≡1 modulo ℓ, since t−1 divides φ(aP+D).
Sieve the prime variable P by excluding its zero class modulo
every small prime t, and also exclude
`P≡−D/a (mod t)` when t≡1 modulo ℓ and t∤aD. These two
classes are distinct. Their local number is

```text
ρ(t)=2 if t≡1 (modℓ) and t∤aD, and ρ(t)=1 otherwise.
```

The upper-bound sieve and the fixed-progression Mertens theorem give

```text
#{nonexceptional P≤Y satisfying (11)}
 ≪_{a,D,ℓ} Y/(log Y)^(1+1/(ℓ−1)).                           (13)
```

Here are explicit hypotheses and error control for this standard
use of the sieve. An intersection of excluded classes for squarefree
d has count `Yρ(d)/d+O(ρ(d))`, with ρ(d)≤τ(d). Take level
Y^(1/2) and sifting limit Y^(1/(2s)), for a sufficiently large
fixed s. The summed remainders are O(√Y log Y). The local product
is `≍_{a,D,ℓ}(log Y)^(−1−1/(ℓ−1))`. The finitely many primes
dividing aD only change its constant. The small primes P themselves
below the sifting limit contribute a negligible O(Y^(1/(2s))).
The dimension is at most 2, so the upper fundamental lemma applies.
Primary sources are Tao's [sieve notes, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)
and Williams' [*Mertens' Theorem for Arithmetic Progressions*,
Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).

Equations (12),(13) imply

```text
limsup_{Y→∞} (log Y/Y) #{P satisfying (11)} ≤1/(ℓ−1).
```

There are arbitrarily large eligible ℓ. Letting ℓ tend to infinity
**after** taking this limsup proves the lemma. No uniformity in ℓ
or a, and no interchange of these limits, is asserted.

## 5. Summing the cores and completing the proof

For a common low endpoint m=aP, the other endpoint is m+D with
D=12 or −12. Multiplicativity gives `φ(m)=φ(a)(P−1)` because
P∤a. Thus every such solution satisfies the lemma's equation.
It remains to justify summing an infinite family of cores when the
lemma is only pointwise in a.

Write Y=X+12, so both endpoints are at most Y. Cores a>√Y
contribute at most

```text
Σ_{P≤√Y} #{a∈C:a≤Y/P}
 ≪√Y Σ_{P≤√Y}P^(−1/2) ≪Y^(3/4),                            (14)
```

even on replacing the primes P by all positive integers. For a≤√Y,
the ordinary upper bound for π gives

```text
#{P≤Y/a} ≪ Y/[a log(Y/a)] ≤2Y/[a log Y].                    (15)
```

Fix a cutoff A₀. The finitely many cores a≤A₀ contribute
o(Y/log Y) by the lemma, for either sign of D. The remaining
cores A₀<a≤√Y contribute at most

```text
O((Y/log Y) Σ_{a∈C,a>A₀}1/a).
```

By (10) the coefficient tends to zero as A₀ tends to infinity,
after Y tends to infinity. Together with (14) and the O(√Y)
powerful contribution, this proves that the same-endpoint case is
o(X/log X). Combining with (8) proves (2).

## 6. Other fixed shifts with 8 not dividing h

If h is odd, the composite solution count is zero by parity of
totients. If v₂(h)=1 or 2, each equation (1) supplies an endpoint
with the corresponding valuation at most v₂(h)≤2. All the covers
above remain valid with the same enlarged core family, and D=±h
in the fixed-core lemma. The polynomials t,t+h still have no fixed
prime divisor for even h. This proves N_h(X)=o(X/log X).

When v₂(h)=1, a common low endpoint has combined valuation budget
at most 2. The local contribution of any odd-valuation odd prime is
at least 3, so none can occur. Its odd part is therefore a square,
and its 2-adic exponent is at most 2. The common-endpoint contribution
is O(√X). Equation (8), with z arbitrarily small and h fixed,
then proves (3). No assertion is made here for shifts divisible by 8.

## 7. Context, finite checks and limits of the claim

The original shift-12 sequence is [OEIS A056777](https://oeis.org/A056777).
Choudhury and Wei's [*Prime Quadruplets and Jump Conditions on
Arithmetic Functions*, arXiv:2606.10331v4](https://arxiv.org/html/2606.10331v4)
proves the squarefree-semiprime characterization and a lower
prime-power exclusion, and reports a complete finite search through
10¹². Those facts are not replaced by a claimed new classification
or computational record here. The present bound does not assume
that the solutions all come from prime quadruplets.

Related primary work includes Graham–Holt–Pomerance's
*On the solutions to φ(n)=φ(n+k)* (1999), cited in
Ford's [*Solutions of φ(n)=φ(n+k) and σ(n)=σ(n+k)*](https://arxiv.org/abs/2002.12155),
and Yamada's [paper on those equal-value equations](https://arxiv.org/abs/1001.2511).
Those displayed equations have zero function-value difference;
they are not being substituted for the nonzero equal jumps (1).
The analytic estimates used in the proof are explicitly the
Nair–Tenenbaum bound and the stated classical sieve and fixed-AP
inputs. No priority claim is made for those methods or for all
possible applications of them.

Independent exact-integer sieves checked the structural cover of §3
for every 2≤m≤200000. There were 17,023 common-low-valuation m:
265 had powerful odd part, and 16,758 had the form (9) with an
odd simple prime. Every case satisfied the stated cover. The four
shift-12 solutions in that interval were 65,209,11009,38009; their
chosen low-φ and low-σ endpoints were respectively
`(77,65),(209,221),(11021,11009),(38009,38021)`.
All checks returned exit 0 in 1.109 seconds. These are finite
corroborations of the elementary classification, not evidence for
the asymptotic analytic inputs.

The result proves neither finiteness nor infinitude of the solution
set, and does not supply an asymptotic formula. The same-endpoint
argument uses successive limits and gives no explicit logarithmic
power saving beyond (2) for h=12. This is a written classical proof,
not a Lean theorem or a project-checker verdict.
