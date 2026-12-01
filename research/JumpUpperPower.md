# Simultaneous totient and divisor-sum jumps: an effective bound for upper prime powers

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let φ be Euler's totient and σ the sum of all positive divisors.
For integers h≥1 and n>1 consider the simultaneous jumps

```text
φ(n+h)=φ(n)+h,   σ(n+h)=σ(n)+h.                             (1)
```

**Theorem.** Suppose n+h=q^k with q prime and k≥2. Then

```text
n≤(h+1)³,   (q−1)²<2h.                                     (2)
```

Moreover q≥5, k≥3 and h is even. Thus **no upper power of 2 or
3, and no upper prime square, occurs for any positive shift**.
If q|h, writing a=v_q(h), there is the stronger bound

```text
n ≤ h²/[q^a(q−1)²] ≤ h²/2.                                 (3)
```

In particular every fixed shift has an effective finite test for
all upper proper prime powers. The shift h=12 has no such pair,
by the short argument in §5. The supplied exact checker also closes
all shifts 1≤h≤100. We do **not** prove that upper proper prime
powers never occur for arbitrary positive shifts.

## 1. Antecedents and the precise added scope

The original shift-12 question is [OEIS A056777](https://oeis.org/A056777),
whose prime-quadruplet characterization is conjectured. Choudhury
and Wei, [*Prime Quadruplets and Jump Conditions on Arithmetic
Functions*, arXiv:2606.10331v4](https://arxiv.org/html/2606.10331v4),
Theorem 3.1, exclude a proper prime power at the **lower** endpoint
for shift 12. Their auxiliary quantity `m²−φ(m)σ(m)` and its
prime-factor argument are explicitly credited and reused below.
Their theorem's statement does not itself exclude a prime power
at the upper endpoint.

There are also pending official formal proofs by **eruannaarte**:

- [PR #164119](https://github.com/lefttosolve2/open-math-agents/pull/164119),
  head `45d9bf3ef77d9739d8fa38ba8b5bc3714f4f9c37`, addresses
  `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H3`.
  Its description excludes the prescribed odd shift-12 branch
  with upper p^e, p≡5 modulo 8, e≡3 modulo 8, under a
  three-prime-factor hypothesis. Its exact submitted source was
  inspected: `two_primes` proves `σ(n)φ(n)+n≤n²`, and
  `no_shift_prime_power` uses only two distinct factors of n.
  The residue assumptions are used there to obtain p≥5 and e≥3.
  Thus its argument already covers the q≥5,k≥3 part of the
  shift-12 reasoning below. It uses the same deficit and a
  factorwise bound on φσ.
- [PR #164338](https://github.com/lefttosolve2/open-math-agents/pull/164338),
  head `f7edfbf5a2b5765fc2616038ad776741cd03fcaf`, addresses
  the sibling H1. Its description has upper u+6=p^e, but
  **different** jumps `φ(u+6)−φ(u)=12`, `σ(u+6)−σ(u)=4`.
  Its three-factor argument again uses `u²−φ(u)σ(u)`.

Both PR descriptions were read directly, and the first PR's exact
source was subsequently obtained from a cached upstream git object.
Only the second PR's description, not its full Lean source, was
available. Neither Lean proof was recompiled here. The h=12
corollary is not presented as the first proof of that pending child.
The scope developed here is arbitrary **equal** positive
shifts, the explicit finite cutoff, the unrestricted base exclusions,
and the complete finite set of shifts in §6. No priority claim is
made for the shared invariant or its prime-factor estimate.

For arithmetic-function context, the pair of invariants in §2 was
already tabulated as a filter by Antti Karttunen in
[OEIS A295885](https://oeis.org/A295885) (2017) and
[A305895](https://oeis.org/A305895) (2018). Equality of that pair,
rather than an equality of φ and σ themselves, is what is needed.

## 2. Invariants and a bound on the base

For m>1 write

```text
C(m)=m−φ(m),   B(m)=σ(m)−m,   T(m)=B(m)−C(m),
D(m)=m²−φ(m)σ(m)=C(m)B(m)−mT(m).                            (4)
```

Both C and B, and hence T, have the same values at the two endpoints
of (1). Put A=q^(k−1). At the upper endpoint,

```text
C(q^k)=A,
B(q^k)=(q^k−1)/(q−1),
T(q^k)=(A−1)/(q−1),   D(q^k)=A.
```

Consequently

```text
D(n)=A+h(A−1)/(q−1).                                       (5)
```

The integer n is neither a prime nor a prime power. A prime has
cototient 1, unlike A>1. If n=r^e with e≥2, equality of cototients
gives `r^(e−1)=q^(k−1)`, forcing r=q and e=k by unique
factorization. That would give n=n+h. Therefore n has at least two
distinct prime factors.

We recall Choudhury–Wei's factorization argument, now without a
restriction on the shift. If `m=∏r_i^{e_i}`, then

```text
D(m)=m²[1−∏(1−r_i^(−e_i−1))].                              (6)
```

In particular `D(m)≥m²/r_i^(e_i+1)` for every factor. If m has
at least two prime species, take its least prime r with full
exponent e. The other cofactor exceeds r, so `m>r^(e+1)`.
The product in (6) also has another nontrivial factor. Thus

```text
D(m)>m.                                                     (7)
```

Combining (5),(7) with n=qA−h gives

```text
(q−1)²A < h(A+q−2).                                        (8)
```

Since A≥q and A+q−2<2A, this proves `(q−1)²<2h`.

Two further elementary observations will be useful. For every m,
T(m)≥0, and if m has at least two prime species then T(m)≥2.
For a prime power this follows directly from its displayed formula
(with T(prime)=0). For coprime a,b>1, multiplicativity gives

```text
T(ab)=aT(b)+bT(a)+C(a)C(b)+B(a)B(b).                         (9)
```

Each of C(a),C(b),B(a),B(b) is at least 1, and induction over
prime powers proves the assertion. If k=2, however, T(q²)=1,
contradicting T(n)≥2. This excludes every upper prime square.

Finally, n>2 since it is not a prime power. Both totients in (1)
are therefore even, so h is even.

## 3. The cubic cutoff when q does not divide h

A repeated prime r²|n divides φ(n), and thus divides C(n)=A.
It must be r=q. If q∤h then q∤n=q^k−h, so no repeated prime
is possible: n is squarefree.

Suppose, for a contradiction, that n>(h+1)³. In particular n≥h,
so `A=(n+h)/q≤n`. Equation (5) now gives

```text
D(n)≤(h+1)n.
```

For each prime r|n, the squarefree form of (6) therefore gives

```text
r² ≥ n²/D(n) ≥ n/(h+1).                                    (10)
```

Three such prime factors would have product at least
`[n/(h+1)]^(3/2)>n`. There are consequently at most two.
There are at least two by §2, so n is a squarefree semiprime.
For two distinct primes r,s, direct multiplication gives T(rs)=2.
But

```text
T(q^k)=1                  if k=2,
T(q^k)≥q+1≥3             if k≥3,
```

which cannot equal 2. This contradiction proves the cubic bound
in this branch.

## 4. The divisible branch and the uniform exclusions q=2,3

Suppose q|h, and let a=v_q(h). Since 0<h<q^k, one has
`1≤a<k` and `n=q^a v`, with q∤v. The repeated-prime observation
in §3 shows that **v is squarefree**. Put b=k−a≥1.
Multiplicativity of the totient gives

```text
qv−(q−1)φ(v)=q^b,
h=q^a(q−1)[v−φ(v)].                                        (11)
```

In particular v>1. Reducing the first identity modulo q and using
equal aliquot sums modulo q gives respectively

```text
φ(v)≡0 (mod q),   σ(v)≡1 (mod q).                           (12)
```

For the second congruence, `σ(q^a)≡1 (mod q)` and n≡0,
whereas B(q^k)≡1. If v were prime, `σ(v)=φ(v)+2` would
contradict (12). Thus v is composite. Its least prime ℓ satisfies
ℓ≤√v, and counting the multiples of ℓ among nonunits gives

```text
v−φ(v) ≥ v/ℓ ≥ √v.
```

Inserting this into (11) proves (3). Since h²/2<(h+1)³, this
also proves the theorem's cubic bound in the divisible branch.

There is a useful sharper structure in (12). Since v is squarefree,
q|φ(v) implies that a prime factor p of v is 1 modulo q, hence
v>q. Also `q^b=v+(q−1)[v−φ(v)]>v`, so b≥2. Reducing (11)
modulo q² now gives

```text
φ(v)/q≡−v (mod q),   v_q(φ(v))=1.                           (13)
```

Consequently exactly one prime factor p of v is 1 modulo q,
and that factor is not 1 modulo q². No prime factor is −1
modulo q, because σ(v)=∏_{p|v}(p+1) is 1 modulo q.

**No upper power of 2.** Its cototient A is even. Since φ(n) is
even, n is even, so q=2 belongs to this divisible branch. But
v>1 is squarefree and odd, making σ(v) even, contrary to (12).

**No upper power of 3.** In the divisible branch, no prime factor
of v is −1 modulo 3, so all are 1 modulo 3. Equation (13) permits
exactly one such factor, which would make v prime, already excluded.
In the other branch n is squarefree and 3∤n. From C(n)=3^(k−1)
one has `φ(n)≡n≠0 (mod3)`. Thus no prime factor is 1 modulo 3;
all are 2 modulo 3. Their product formula gives φ(n)≡1 and
hence n≡1 modulo 3, while σ(n)≡0. However equal aliquot sums
require `σ(n)≡n+B(3^k)≡2 (mod3)`, a contradiction.

These are complete base exclusions for arbitrary positive h, not
just bounded computations or statements about odd inputs.

## 5. The shift 12 and a symmetric lower-endpoint observation

For h=12, (8) leaves q=2,3,5. The first two bases have just been
excluded for every shift. For q=5 and k≥3, A≥25, but (8) reads
`16A<12(A+3)`, or A<9. This is impossible. The remaining k=2
case is excluded by (9). Thus no n>1 satisfying the two shift-12
conditions has n+12 a proper prime power, without additional parity
or prime-factor-count assumptions. The pending PR overlap is recorded
in §1; this corollary is not offered as a competing proof submission.

For completeness, the **lower** prime-power exclusion in
Choudhury–Wei's proof extends immediately to every h>0. If n=p^e
with e≥2, cototient equality forces n+h to have at least two prime
species. But their same invariant gives
`D(n+h)=D(n)−hT(n)<n+h`, contrary to (7). This is an attributed
one-line extension of their argument, rather than a separate claimed
method.

## 6. Exact finite completeness for the first 100 shifts

The standalone [JumpUpperPower.py](JumpUpperPower.py) uses only
Python's standard library. Run

```text
python JumpUpperPower.py
```

It first sieves exact φ(n) and σ(n) for every n≤101³=1,030,301.
For each n, if its cototient is a prime power
`q^(k−1)>1`, unique factorization determines the **only** possible
upper proper-prime-power partner q^k. The program compares aliquot
sums exactly and requires that partner to exceed n. It does not
bound the partner artificially; it may be as large as order n².
Thus all possible positive shifts for each n in the bounded interval
are checked. With (2), this proves complete exclusion for
**every** shift 1≤h≤100, not just for the tested n at shift 12.

The φ and σ arrays were independently checked by trial factorization
through 10000 and by literal gcd/divisor enumeration through 300.
The deficit classification, factorwise bound and T inequalities were
also checked against those independent factorizations. A successful
default run returned

```text
INDEPENDENT_TRIAL_AND_INVARIANT_CHECKS 10000 PASSED
INCLUSIVE_N_BOUND 1030301
ALL_SHIFT_UPPER_POWER_CANDIDATES 65230
ALL_SHIFT_UPPER_POWER_HITS []
FIXED_SHIFT_HITS []
COMPLETE_FIXED_SHIFT_RANGE 1:100 NO_UPPER_POWER_PAIRS
```

The source rejects larger requested shift ranges rather than
silently exceeding its documented resource scope. All arithmetic,
primality information and comparisons are deterministic and exact;
no probable-prime test is used.

The absence of any hit in this interval suggests investigating a
global upper-power exclusion. Neither the finite run nor the cubic
bound proves that unrestricted assertion. The present results are
written arithmetic proofs and exact computation, not a Lean theorem
or a project-checker verdict, and do not resolve A056777's general
prime-quadruplet characterization.
