# A287616: all three indices must sometimes be logarithmically large

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Write

```text
T(x)=x(x+1)/2,  P(y)=y(3y+1)/2,  H(z)=z(5z+1)/2.
```

**Theorem.** There is an absolute constant c>0 and infinitely many
nonnegative integers n having a primitive representation
`n=T(x)+P(y)+H(z)` such that **every** representation of n by
nonnegative integers satisfies

```text
min(x,y,z)>c log n.                                           (1)
```

Here primitive means `gcd(2x+1,6y+1,10z+1)=1`, and log is natural.
The universal quantifier in (1) includes imprimitive representations.
The existence of a primitive representation in this theorem is proved
elementarily below, rather than supplied by an almost-universality
theorem. In particular (1) is not a vacuous assertion about exceptions
to the original existence conjecture.

There are also the following density statements. For every fixed
integer K≥0, a positive-density arithmetic progression of n has no
representation with any coordinate at most K. Every sufficiently
large member of that progression has a primitive representation by
the classical sufficiently-large-n theorem in the companion
[primitive asymptotic note](PolygonPrimitiveAsymptotic.md).
Independently, uniformly for integers K≥0 and real X≥3,

```text
#{0≤n≤X : some representation has min(x,y,z)≤K}
       ≪ (K+1) X/√log X.                                    (2)
```

Thus if K(X)=o(√log X), almost every n≤X has no representation with
any coordinate at most K(X). These results explain why the finite
`z≤55` certificate in the [billion-range computation](PolygonUniqueRange.md)
cannot hold for all n. They neither classify the uniquely represented
parameters nor settle the full descent leaf for every n.

## 1. The local obstruction

Completing the squares gives the exact equivalence

```text
M=120n+23=15u²+5v²+3w²,
u=2x+1, v=6y+1, w=10z+1.                                   (3)
```

For a fixed coordinate index j the associated contribution is a f²,
where the three types `(a,c,f)` are

```text
(15,2,2j+1),  (5,6,6j+1),  (3,10,10j+1).                    (4)
```

Let p be a prime not dividing 30 and suppose its Legendre symbol
`(−a/p)` is −1. The binary form remaining after deleting a f² is
anisotropic modulo p. Indeed, if its coefficients are b and d,
then `abd=225` is a square, so `(−bd/p)=(−a/p)=−1`.
Consequently p dividing `bV²+dW²` forces p to divide both V and W,
and then p² divides that value. It follows that

```text
v_p(M−a f²)=1                                               (5)
```

excludes every representation with that fixed coordinate, including
when the other two coordinates are unrestricted integers. Only the
congruence modulo p² in (5) is needed; no factorization of M is needed.

## 2. Simultaneously eliminate most of the small coordinates

Fix a large integer K and put W=√K. At every prime p≤W with
p∤30 choose independently and uniformly a residue R_p modulo p²
subject to

```text
(−R_p/p)=−1.                                                (6)
```

There are p(p−1)/2 choices. For a type with `(−a/p)=−1` and
p∤f, the residue a f² modulo p satisfies (6). Exactly p−1 of
its p lifts satisfy (5); the remaining lift gives divisibility by
p². Thus the probability that p eliminates this coordinate is
**exactly 2/p**. If p|f, the probability is zero, since every
permitted R_p is a unit. At primes with `(−a/p)=1` this particular
test gives no elimination.

For a∈{3,5,15}, let I_a be the primes p∤30 with `(−a/p)=−1`.
The character is nonprincipal and quadratic with conductor dividing
120. Exactly 16 of the 32 unit classes modulo 120 have value −1.
The fixed-progression Mertens theorem therefore gives

```text
A_a(W):=∏_{p≤W, p∈I_a}(1−2/p) ≪ 1/log W.                   (7)
```

For clarity, the cited primary result is K. S. Williams,
[*Mertens' Theorem for Arithmetic Progressions*, J. Number Theory 6
(1974), 353–359](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf),
Theorem 1. Taking logarithms gives
`Σ_{p≤W,p∈I_a}1/p=(1/2)log log W+O(1)`; the sum of p⁻²
converges, proving (7). Only the fixed modulus 120 is involved.

For f=cj+1, independence bounds the probability of survival by

```text
A_a(W) G_a(f),
G_a(f)=∏_{p≤W, p∈I_a, p|f}(1+2/(p−2)).                     (8)
```

The factors lost when p|f are harmless **on average**. Expand
G_a(f) over squarefree divisors d of f supported on the indicated
primes, with weight `g(d)=∏_{p|d}2/(p−2)`. All such primes are
coprime to c∈{2,6,10}. For 0≤j≤K the count of d|cj+1 is at
most `(K+1)/d+1`. A divisor that occurs satisfies d≤cK+1, so
this bound is at most `(c+1)(K+1)/d`. This includes d=1.
Therefore

```text
Σ_{j=0}^K G_a(cj+1)
 ≤ (c+1)(K+1) Σ_d g(d)/d
 ≤ (c+1)(K+1) ∏_{p≥7}(1+2/[p(p−2)])
 ≪ K+1.                                                     (9)
```

The last Euler product converges absolutely. By (7)–(9), the expected
total number of surviving type/index pairs among all three types,
0≤j≤K, is at most

```text
C₀ K/log K                                                  (10)
```

for some absolute C₀ and all sufficiently large K. Hence a deterministic
choice of all R_p exists with at most this many survivors. No
independence between different coordinate indices is asserted or used.

## 3. Repair the survivors without an oversized modulus

Every prime p≡119 modulo 120 has

```text
(3/p)=(5/p)=(15/p)=1,  (−1/p)=−1.                           (11)
```

This follows from quadratic reciprocity using p≡−1 modulo 12 and
5. In particular p∈I_a for each of the three types.
Choose a fixed constant C>1 large enough that, for all sufficiently
large K, there are at least C₀K/log K primes of this class in
`K<p≤CK`. The fixed-modulus prime number theorem gives
`#{K<p≤CK:p≡119 (mod120)}~(C−1)K/(32 log K)`.
A primary quantitative source sufficient for this use is M. A. Bennett,
G. Martin, K. O'Bryant and A. Rechnitzer,
[*Explicit bounds for primes in arithmetic progressions*,
arXiv:1802.00085v3](https://arxiv.org/abs/1802.00085v3),
Theorem 1.3, applied with q=120 and a=119.

Assign a different such prime to each surviving type/index pair,
whose fixed contribution is a f², and prescribe

```text
M≡a f²+p (mod p²).                                         (12)
```

This gives (5) exactly. It works even if p|f; no coprimality with f
is needed at the repair stage. The repair primes exceed K and are
therefore distinct from the primes used in §2. Let

```text
L=120 · ∏_{p≤√K, p∤30}p² · ∏_{repair p}p².                   (13)
```

The Chinese remainder theorem supplies a single residue R modulo L
satisfying all these prescriptions and R≡23 modulo 120. Every
integer M≡R modulo L excludes all 3(K+1) fixed coordinates.
By the elementary bound `Σ_{p≤W}log p≪W` and (10),

```text
log L ≪ √K + (K/log K)log(CK) ≪ K.                          (14)
```

One may take the first bound here from the elementary Chebyshev
estimate; no growing-modulus distribution theorem is used. It is
essential that there are only O(K/log K) repair primes. Assigning a
fresh prime to every index directly would instead lose a log K factor.

For any fixed K the same construction, using fresh primes for all
survivors if necessary, works without an asymptotic lower bound on K.
Since R≡23 modulo 120, the corresponding n form one residue class
modulo L/120, of positive natural density 120/L. This proves the
fixed-K progression assertion independently of representation existence.

## 4. A small primitive positive witness in the CRT class

We now prove directly that the constructed congruences have an actual
primitive positive representation of controlled size. This also avoids
any possible vacuity in (1).

For each good prime p|L, prescribe the target R modulo p². Over
the field F_p, the two sets of scaled squares `5v²` and
`R−15−3w²` each have (p+1)/2 elements, so they intersect.
There exist v,w modulo p with

```text
15+5v²+3w²≡R (mod p).
```

Fix representatives v,w and replace u=1 by u=1+pδ. Because
30 is invertible modulo p, a unique δ modulo p makes
`15u²+5v²+3w²≡R (mod p²)`. In particular u is a unit modulo p.
At the factor 120 prescribe u≡v≡w≡1; the target is indeed 23.

CRT applied to the three coordinates now gives integers
`1≤u,v₀,w≤L`, each congruent to 1 modulo 120, with

```text
15u²+5v₀²+3w²≡R (mod L),   gcd(u,L)=1.
```

Choose v in the simultaneous classes
`v≡v₀ (mod L)` and `v≡1 (mod u)`, with `1≤v≤uL≤L²`.
For u=1 the second congruence imposes no restriction.
Then `gcd(u,v)=1`, so the triple is primitive regardless of w.
It is positive and has the required original-coordinate residues.
Its actual norm M'=15u²+5v²+3w² satisfies

```text
M'≡R (mod L),   M'≡23 (mod120),   M'≤23L⁴.                  (15)
```

Thus `n=(M'−23)/120` is a represented nonnegative integer. Every
representation of this n has all indices >K by the obstruction
congruences. In particular n→∞ as K→∞. Equations (14),(15) give
`log n≤C₁K` for an absolute constant C₁ and all large K. Taking,
for example, c=1/(2C₁) proves (1), with an actual primitive positive
witness for each constructed n. This proof uses neither the polygonal
universality conjecture nor the sufficiently-large-n asymptotic.

## 5. The uniform density upper bound

Fix one type and one index j. At every prime p∈I_a exclude n for
which `v_p(120n+23−a(cj+1)²)=1`. There are p−1 excluded classes
modulo p², giving local density `g(p)=(p−1)/p²`. A represented
n must avoid all of them. For squarefree d supported on I_a,
CRT gives, uniformly in j,

```text
#{0≤n≤X : n is excluded at every p|d}
  = (⌊X⌋+1)g(d)+O(∏_{p|d}(p−1))
  = (⌊X⌋+1)g(d)+O(d).                                      (16)
```

Use the upper fundamental lemma of sieve with level D=X^(1/4)
and sifting limit z=D^(1/s), where s is a sufficiently large fixed
constant. A primary exposition with the needed arbitrary exclusion
sets is T. Tao, [*254A, Notes 4: Some sieve theory*, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
The Mertens product is

```text
V(z)=∏_{p≤z,p∈I_a}(1−(p−1)/p²) ≍ 1/√log z.
```

Williams' theorem also bounds its ratio on every subinterval of
primes, verifying Tao's condition (22), even with κ=1.
The summed remainder in (16) is O(D²)=O(√X). Thus the number of
represented n for this fixed coordinate is `≪X/√log X`, with a
constant independent of j. Summing over the three types and 0≤j≤K
proves (2). The proof remains valid for arbitrary K; when the bound
is larger than X it is simply uninformative. It counts parameters,
not representations, and a union bound suffices.

## 6. Scope, sources and finite validation

The original problem and provenance are in [OEIS A287616](https://oeis.org/A287616)
and Zhi-Wei Sun's [*Universal sums of three quadratic polynomials*,
arXiv:1502.03056v8](https://arxiv.org/abs/1502.03056v8).
Cao, Guo, Qiu, Feng and Gao [report a proof of the whole existence
conjecture in arXiv:2606.26035v1](https://arxiv.org/abs/2606.26035v1).
The present coordinate-obstruction argument does not use a bounded
cover by rational isometries, does not refute polygonal universality,
and makes no priority claim for the classical CRT/sieve method.

The progression's sufficiently-large primitive representations cited
in the introduction use the companion note's application of
Duke–Schulze-Pillot (1990), Theorem 3 and the genus estimates, with
all residue cosets and local densities checked there. This is separate
from the elementary primitive construction in §4. In either use,
the obstruction excludes small coordinates in **every** representation.

Independent exact-integer checks made during preparation verified:

- The probability calculation and binary anisotropy for all primes
  7≤p≤97 and indices 0≤j≤30 whenever applicable: 1,116
  probability cases. Each character has exactly 16 inert unit classes
  modulo 120; all primes ≡119 modulo 120 below 10000 satisfy (11).
- Primitive local surjectivity in §4 for all 65,758 target classes
  modulo p² at those primes, followed by CRT construction of actual
  primitive positive witnesses for K=1,20,100,500. Each of the
  3(K+1) fixed coordinates was checked to have a recorded prime
  obstruction, and the original polynomial identity and gcd were checked.

For the four actual constructed witnesses, the respective bit lengths
of L were `115,1580,8294,31152`, and of n were
`452,6305,33163,124595`. The complete local-surjectivity and actual-witness
check returned exit 0 in 0.77 seconds using Python's exact integers.
The earlier probability/anisotropy checks separately returned exit 0.

These are finite checks of the arithmetic mechanism, not the proof
of its asymptotic estimates. The latter are the explicitly cited
classical inputs; §§1–4 provide the deterministic implications.
This manuscript makes no Lean-formalization or project-checker claim
and gives no explicit numerical value of c.
