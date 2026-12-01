# A287616: the distribution of primitive proportions and the rare nonsquarefree exceptions

Contributed by GitHub account **marbin2050**, with assistance from Codex.

For `M=120n+23`, let R(n) count the positive integral triples

```text
15u²+5v²+3w²=M,
u odd,   v≡1 (mod6),   w≡1 (mod10),                          (1)
```

and let R*(n) count those with `gcd(u,v,w)=1`. These are the
original nonnegative polygonal representations under
`(u,v,w)=(2x+1,6y+1,10z+1)`. Write P(n)=R*(n)/R(n) whenever
R(n)>0; the cited representation asymptotic ensures this for all
sufficiently large n. Any definition at the finitely many remaining
parameters gives the same limiting law.

**Theorem.** The proportions P(n), with n sampled uniformly from
`0≤n≤X`, converge in distribution to a purely atomic law on (0,1].
Its atoms are dense in [0,1]. The largest atom is at 1, with mass

```text
σ=∏_{p∤30}(1−p⁻²)=75/(8π²)=0.9498860966… .                  (2)
```

The actual set of parameters with R(n)>0 and R*(n)=R(n) also has
natural density σ. More precisely, if E(X) counts such n≤X for
which M is **not** squarefree, then there is a positive, finite,
possibly ineffective constant κ such that

```text
E(X) ~ κ √X/log X.                                         (3)
```

An exact finite-sum definition of κ is given in (17). In particular
all-primitive representations are not equivalent to squarefreeness
of M, even after deleting finitely many parameters. These are
classical deductions from the published representation asymptotics
and elementary local calculations, not a Lean formalization or a
resolution of the full polygonal descent for every n.

## 1. Analytic inputs and the eight positive residue cosets

For a unit s modulo 30 define R_s(m) to count positive integral
triples of norm m with

```text
u odd,   v≡s (mod6),   w≡s (mod10).                          (4)
```

Its admissible targets satisfy `m≡23s² (mod120)`. The square s²
modulo 120 depends only on the unit class s modulo 30. There are
eight such cosets, and every admissible m is coprime to 30 and
congruent to 7 modulo 8.

We use the checked-hypothesis classical formulas in
[Primitive positive representations](PolygonPrimitiveAsymptotic.md),
§§2–5, and the ratio formula in
[The primitive proportion](PolygonPrimitiveProportion.md), §1.
Their primary analytic inputs are W. Duke and R. Schulze-Pillot,
[*Representation of integers by positive ternary quadratic forms
and equidistribution of lattice points on ellipsoids*, Invent. Math.
99 (1990), 49–57](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf),
Theorem 3(ii), Lemmas 4 and 5(i), together with the unary-support
description in Kane and Kim, [§2.2, formula (2.3)](https://arxiv.org/html/2211.03987v2#S2.SS2).

The earlier note checks the common level 3600, the positive angular
sector, every bad-prime density, and vanishing unary coefficients
for all eight cosets. Consequently the following two facts hold:

1. There is a constant C≥2 such that R_s(m)>0 for **every**
   admissible m>C and every one of the eight s. The genus lower
   bound and angular error imply this separately for each coset;
   taking the maximum over eight thresholds gives one C.
2. With δ=1/175, uniformly for M=120n+23,

```text
P(n)=Π(M)+O_ε(M^(−δ+ε)),
Π(M)=∏_{p²|M}(1−p⁻²)/α_p(M).                               (5)
```

All primes in (5) are at least 7. The local densities satisfy

```text
α_p(m)=1+χ_p(−m)/p                    if p∤m;
α_p(m)=1−p⁻²                         if v_p(m)=1;
α_p(m)=1−p⁻²+p⁻¹α_p(m/p²)           if p²|m.                (6)
```

Here χ_p is the Legendre symbol on units. Every factor in (5) lies
in `[1−1/p,1)`; in particular a prime square always makes that
local factor strictly smaller than 1. Neither this approximation
alone nor convergence in distribution will be used to infer the
exact condition P(n)=1. That requires the separate argument in §4.

## 2. The random local factors

For each prime p∤30 choose independently a random nonnegative
integer V_p with

```text
Pr(V_p=e)=(1−1/p)p^(−e),   e=0,1,2,… ,                      (7)
```

and, independently, a sign χ_p equally likely to be 1 or −1.
For an actual parameter this is the local law of
`(v_p(M), Legendre(−M/p^{v_p(M)},p))`.
CRT proves joint independence at any fixed finite list of primes:
120 is invertible at these primes and n ranges uniformly modulo
the required prime powers.

Let F_p=1 for V_p=0 or 1. For V_p=e≥2 put

```text
F_p=(1−p⁻²)/A_p(e,χ_p),
A_p(2r,χ)=1+1/p−(1−χ)/p^(r+1),           r≥1;
A_p(2r+1,χ)=(1+1/p)(1−p^(−r−1)),         r≥1.              (8)
```

These are simply the solved recurrence (6). The sign has no effect
at odd valuations, but retaining an independent sign causes no
problem. For example,

```text
e=2, χ=1: F_p=(p−1)/p;
e=2, χ=−1: F_p=(p+1)/(p+2);
e=3:       F_p=p/(p+1).                                    (9)
```

Since `Pr(V_p≥2)=p⁻²` and `Σ_p p⁻²<∞`, almost surely only
finitely many F_p differ from 1. Define the almost surely finite
product

```text
Z=∏_{p∤30} F_p.                                            (10)
```

The limiting law in the theorem is exactly the law of Z.

To justify passage from finitely many primes to (10), for fixed z
the proportion of n≤X with any square prime divisor p>z of
120n+23 is at most

```text
Σ_{p>z}p⁻² + O(X^(−1/2)).                                  (11)
```

Indeed only p≤√(120X+23) can occur, and each p excludes one
class of n modulo p², giving at most `(⌊X⌋+1)/p²+1` such n.
The sum of the +1 errors is O(√X). At each fixed finite set of
primes, truncating valuations above a bound costs at most the sum
of the corresponding p-adic tail probabilities; CRT then proves
the local convergence using a finite modulus. Formula (11) and
the analogous bound `Pr(∃p>z:V_p≥2)≤Σ_{p>z}p⁻²` let z tend
to infinity. This proves weak convergence for Π(M). The uniform
vanishing error in (5), followed by uniform continuity of continuous
test functions on [0,1], transfers it to P(n).

## 3. Atomicity, dense atoms and the mass at 1

There are only countably many finite prime/valuation/sign
configurations. Each has positive probability if one requires all
other V_p≤1: the remaining product `∏(1−p⁻²)` is positive.
Thus (10) has a purely atomic law. It is positive almost surely,
so 0 is not an atom.

Every nontrivial factor in (8) is strictly below 1. Therefore Z=1
if and only if all V_p≤1, giving exactly the mass σ in (2).
The identity in (2) follows from the Euler product for ζ(2) after
removing 2,3,5. Since σ>1/2, no other atom can have as much mass.

For every finite set S of primes at least 7, the event
`V_p=2,χ_p=1` for p∈S and `V_p≤1` for every other prime has
positive probability. On that event

```text
Z=∏_{p∈S}(1−1/p).                                         (12)
```

These finite products are dense in [0,1]. To see this without an
equidistribution assertion, the increments `−log(1−1/p)` tend
to zero and their sum diverges, even after discarding finitely
many primes. Given a target in (0,1), take a far enough prime
tail and add increments until their sum first reaches the negative
logarithm of the target. The overshoot tends to zero as the tail
recedes. Taking longer products gives a limit of zero; the empty
product gives 1. The needed divergence is the classical Mertens
theorem, recalled as (1.1) in Williams,
[*Mertens' Theorem for Arithmetic Progressions*](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).

Thus the atoms, although countable, are dense, and the topological
support of the limiting probability measure is [0,1]. This statement
concerns a distribution under uniform sampling, in addition to the
subsequential-limit result in the earlier proportion note.

## 4. Exact all-primitive parameters beyond squarefreeness

An imprimitive triple in (1) has a common prime divisor p with
p²|M. Dividing by p gives exactly a positive representation

```text
R_{p⁻¹ mod30}(M/p²)>0.                                     (13)
```

Conversely multiplying any triple counted in (13) by p gives an
imprimitive triple in (1). This is an exact equivalence in the
original integral coordinates, with no asymptotic approximation.

Suppose M is nonsquarefree but every representation in (1) is
primitive. For every p²|M, (13) must fail. By the uniform threshold
C of §1 this forces

```text
M/p²≤C for every p²|M.                                     (14)
```

For M>C³ there can be only one such prime p. Otherwise two
distinct squared primes would each satisfy p²≥M/C and their
product divides M, implying M≤C². Write M=m p² with m≤C.
If p|m then p≤C and M=m p²≤C³, another contradiction.
Thus, for all sufficiently large M, m is squarefree and p∤m.
In particular p is the only possible common prime of an imprimitive
triple.

Define the set B of pairs (m,r) by

```text
m≥1 squarefree,   r∈(Z/120Z)^×,
m r²≡23 (mod120),   R_{r⁻¹ mod30}(m)=0.                     (15)
```

This is an intrinsic definition, not an enumeration up to a guessed
threshold. It is finite: the target in (15) is admissible for its
inverse coset, so absence of a representation forces m≤C.
For every sufficiently large n, (13),(14) prove the exact equivalence

```text
M nonsquarefree and R*(n)=R(n)>0
 ⇔ M=m p² for some (m,r)∈B and prime p≡r (mod120), p∤m.       (16)
```

The forward representation in (16) is unique, because p is the
unique squared prime divisor. Conversely squarefreeness of m and
p∤m make p the only possible common prime; (15) excludes that
possibility. Positivity of R(n) for large n is supplied by §1.

For any one pair (m,r)∈B, the primes in (16) are bounded by
`√((120X+23)/m)`. The prime number theorem in the fixed class r
modulo 120, followed by `log√X~(1/2)log X`, gives

```text
#{p≡r (mod120): m p²≤120X+23}
  ~ [2√120/(32√m)] √X/log X.
```

Here one can use Bennett, Martin, O'Bryant and Rechnitzer,
[*Explicit bounds for primes in arithmetic progressions*,
arXiv:1802.00085v3](https://arxiv.org/abs/1802.00085v3),
Theorem 1.3. Summing over the finite set B, discarding finitely
many p|m and the finite initial parameters, proves (3) with

```text
κ=(2√120/32) Σ_{(m,r)∈B} 1/√m.                             (17)
```

The constant is strictly positive. For m=23, the only positive
odd-coordinate norm-23 triple is (1,1,1). The admissible prime
classes have `r mod30∈{1,11,19,29}`. Only r≡1 modulo 30 has
the positive inverse-coset representation (1,1,1). Thus all twelve
unit classes modulo 120 whose reduction modulo 30 is 11,19 or 29
belong to B at m=23. In particular

```text
κ ≥ (3/4)√(120/23)>0.                                      (18)
```

This includes the simple infinite example `M=23p²` for primes
p≡−1 modulo 30: all its representations are primitive for large
p, although M is nonsquarefree.

## 5. The actual density of all-primitive parameters

If M is squarefree, every representation is primitive. Elementary
Möbius inversion in the progression gives

```text
#{0≤n≤X:120n+23 squarefree}=σX+O(√X).                        (19)
```

Indeed for squarefree d coprime to 30 the condition d²|120n+23
is one residue class modulo d². Truncate the exact inversion at
`d≤√(120X+23)`; the summed O(1) errors and the tail of
`XΣ_d μ(d)/d²` are both O(√X).
All sufficiently large n are represented. Equations (3),(19)
therefore prove the asserted density σ of actual all-primitive
parameters. The difference between their count and the squarefree
count is asymptotic to (3). We do **not** claim a second term of
that size after replacing the squarefree count by σX, since the
elementary error in (19) is larger.

## 6. Finite corroboration and limitations

A separate exact-integer enumeration through n=20,000 counted
every positive triple and its original-coordinate gcd. Of the
20,001 parameters, 18,994 had squarefree M and 19,064 had all
representations primitive; hence E(20000)=70. The exact divided-coset
equivalence (13) was independently tested for every squared prime
divisor of every M in this range. All tests passed. The first
nonsquarefree all-primitive n were
`23,66,69,113,161,207,322,386,430,667,724,736`.
The 53 different bad pairs observed in this finite range had maximum
m=4607; this is **not** asserted to enumerate B.

The closed forms (8) were checked against (6) for p≤97, valuations
0 through 9 and both signs. The twelve m=23 residue classes in
(18) were checked by literal positive norm enumeration. The complete
check returned exit 0 in 0.876 seconds using exact Python integers
and rational arithmetic. These checks corroborate the formulas;
they do not supply the ineffective threshold C or prove the
asymptotic inputs.

The original conjecture and its source are [OEIS A287616](https://oeis.org/A287616)
and Sun's [*Universal sums of three quadratic polynomials*](https://arxiv.org/abs/1502.03056v8).
The analytic representation formulas and their hypotheses belong
to the cited classical work and the linked companion notes. The
new deductions here describe their probabilistic and exact
all-primitive consequences. No priority claim, effective finite
classification of B, Lean proof, or all-input descent solution is
asserted.
