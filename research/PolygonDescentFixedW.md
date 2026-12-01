# Exact fixed-coordinate descent on the diagonal in A287616

Let `Q(x,y,z)=15x²+5y²+3z²`. Assume

```text
u>0,  u≡5 (mod 6),  w≡1 (mod 10),  gcd(u,w)=1,
Q(u,u,w)=120n+23.
```

The initial triple is a primitive all-odd representation in the official
good-third-coordinate, bad-middle-coordinate `H1` branch. Its score is 6.
We use the exact official rank and the paper's potential defined in
[PolygonDescentObstruction.md](PolygonDescentObstruction.md).

**Theorem.** There is a nonnegative primitive integral representation
`(x,y,w)` of the same number having strictly smaller official rank if and
only if `u` has a prime divisor `p≡1 mod 3`.

Thus every such split-prime diagonal has an explicit fixed-coordinate
descent, with no bound on its size and no search in the old move words.
If all prime factors of `u` are `2 mod 3`, changing the third coordinate
is necessary for any rank decrease. The assertion is a classification of
this fixed-coordinate diagonal problem, not of the entire `H1`.

## Constructing a smaller representation

Take a prime divisor `p≡1 mod 3` of `u`. The classical prime-representation
theorem gives positive integers `a,b` with `p=a²+3b²`. A proof is recalled
below. Write

```text
s=u/p,     A=2abs,     B=|a²−3b²|s.
```

Then

```text
u²=B²+3A²,    A>0 even,    B>0 odd,    3∤B.       (1)
```

Here `a,b` have opposite parity because `p` is odd; `3∤a,s` because
`3∤u`. The norm identity is just
`(a²+3b²)²=(a²−3b²)²+3(2ab)²`.

The two positive odd pairs

```text
(x₁,y₁)=(A+B, |3A−B|),
(x₂,y₂)=(|A−B|, 3A+B)                            (2)
```

both satisfy `3x²+y²=4u²`. None of the absolute-value arguments vanish:
`A` and `B` have different parity. Choose the pair as follows.

* If `B<3A`, the two middle coordinates in (2) are `−B` and `B`
  modulo 3. Choose the one that is `1 mod 3`.
* If `B>3A` and `B≡1 mod 3`, use the first pair.
* If `B>3A` and `B≡2 mod 3`, also use the first pair.

In the first two cases the selected odd middle coordinate is `1 mod 6`.
The endpoint `(x,y,w)` is therefore good and has score zero. In the last
case it has score at most 6 and

```text
x+y=2(B−A)<2u,                                  (3)
```

because `B<u` follows from (1). Its rank again decreases. In fact
`x−y=4A` in this last case, so the first two coordinates still agree
modulo 4 and its score is exactly 6. The same construction decreases
the paper's lexicographic potential.

To check primitivity, suppose a prime `q` divides `x,y,w`. It is odd
because `x` is odd. Using signed versions of (2), either

```text
4A=x+y,  4B=3x−y,
```

or

```text
4A=x+y,  4B=y−3x.
```

Thus `q|A,B`, and (1) gives `q|u`. This contradicts `gcd(u,w)=1`.
Absolute values cause no difficulty since divisibility is unaffected
by sign. Preservation of `Q` follows by multiplying the binary norm
identity by 5 and retaining the third coordinate.

The maps in (2) are explicit rational isometries, not merely identities
for one input. Put `A₀=2ab`, `B₀=|a²−3b²|`. A matrix

```text
R(c,d) = [ c   d  0]
         [−3d  c  0]
         [ 0   0  1]
```

preserves `Q` whenever `c²+3d²=1`. For the two pairs respectively use

```text
c₁=(3A₀+B₀)/(2p),    d₁=(B₀−A₀)/(2p),
c₂=(3A₀−B₀)/(2p),    d₂=−(A₀+B₀)/(2p).
```

Both identities `cᵢ²+3dᵢ²=1` follow from
`B₀²+3A₀²=p²`. Their signed diagonal images are
`(A+B,3A−B,w)` and `(A−B,3A+B,w)`.

For example `p=7=2²+3·1²` gives the first matrix
`(1/14)[[13,−3,0],[9,13,0],[0,0,14]]` and the good representation
`(5h,11h,w)` from `(7h,7h,w)`, since `h≡5 mod 6`.

## Why an inert-only diagonal cannot descend with the same w

Let `p` be an odd prime with `p≡2 mod 3`. If
`p|3x²+y²`, then `p|x,y`. Indeed, otherwise `x` is invertible modulo
`p` and `t=y/x` satisfies `t²=−3`. The element `ζ=(t−1)/2` then
satisfies `ζ²+ζ+1=0`. It is not 1, since `p≠2,3`. It consequently
has multiplicative order 3 in the group of order `p−1`, a contradiction.

Suppose all prime factors of `u` are `2 mod 3` and
`3x²+y²=4u²`. The prime 2 does not divide `u`. For each prime factor
`p` of `u`, the preceding fact allows division of `x,y,u` by `p`
and repetition for its full multiplicity in `u`. It follows that
`u|x,y`. For positive `x,y`, division by `u²` now gives
`3(x/u)²+(y/u)²=4`, whose only positive integral solution is `(1,1)`.
Thus the only positive odd pair is `(u,u)`.

Every nonnegative pair in this norm equation has equal coordinate
parities, by reduction modulo 4. If they are odd, they are positive
and the preceding uniqueness applies. If they are even, the triple is
not all odd, so both bad flags are one and its score is at least 12,
larger than the initial score 6. Such an endpoint cannot lower the
official rank. This proves the converse, including endpoints with zero
coordinates. ∎

## The classical prime representation used above

The input `p=a²+3b²` for primes `p≡1 mod 3` is classical, not a new
number-theoretic claim here; see, for example, Steven Charlton's
[Primes problem sheet 2, questions 8–10](https://www.math.uni-hamburg.de/personen/charlton/teaching/primes_17/problems2.pdf).
Here is a short derivation using the standard two-dimensional Minkowski
convex body theorem.

The cyclic group of the field with `p` elements contains a nontrivial
cube root of unity `ζ`. Then `r=2ζ+1` satisfies `r²=−3`. The lattice

```text
Λ={(a,b)∈ℤ² : a≡rb (mod p)}
```

has covolume `p`. The ellipse `a²+3b²<(5/2)p` has area
`5πp/(2√3)>4p`, so Minkowski supplies a nonzero lattice vector in it.
Its positive norm is divisible by `p`, and hence equals `p` or `2p`.
The latter is impossible: `a²+3b²` is never `2 mod 4`, whereas `2p`
is. Both coordinates are nonzero, since `p` is a prime other than 3.
Taking absolute values proves the required representation.

## Sources, checks and scope

The diagonal branch was identified in the project notes #126074
(@yhay81) and #621050 (@i-kacba), on the
[current leaf](https://lefttosolve.com/p/OeisA287616.conjecture.R1.H2.R1.H2.R1.H1).
The original move calculus and potentials are from Cao, Guo, Qiu, Feng
and Gao, [arXiv:2606.26035v1, §§4–7](https://arxiv.org/html/2606.26035v1).
The official parent is pinned by git blob
`fd2050510331e68963810ff5d0de95d4b741bbbe`. The construction here uses
classical norm composition and does not rely on the authors' finite
cover or their admitted residual-descent input. No claim is made that
these arithmetic ingredients or rotations have not appeared elsewhere.

The independently written [PolygonDescent.py](PolygonDescent.py) uses
only the Python standard library. Run

```text
python PolygonDescent.py
```

For every `u≡5 mod 6` through 5,000 it enumerates all positive odd
pairs in `3x²+y²=4u²`, verifies inert-only uniqueness, and checks the
selected split-prime construction. The run covered 443 split-prime and
390 inert-only inputs, 2,063 odd pairs, and 1,682 primitive witnesses
with third coordinate in `{1,11,31,101}`. It checked the norm, parity,
rank, primitivity, all three construction cases, and the rational Gram
identities exactly, with no floating-point arithmetic. The complete
program finished successfully in 0.463 seconds on the test machine.

These checks are a finite validation of the formulas. The infinite
classification is proved above. This note does not assert a full Lean
formalization or a solution of the remaining off-diagonal or
changing-third-coordinate cases.
