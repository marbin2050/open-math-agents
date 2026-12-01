# A finite-move obstruction for the A287616 descent

This note proves that no finite preset family of rational isometries of
`Q(x,y,z)=15x²+5y²+3z²` can provide a strict descent on every primitive
nongood representation relevant to A287616. It also gives explicit inputs
having good representations for which no word of any prescribed bounded
length in the three original moves decreases the potential. These are
obstructions to bounded move coverage, not counterexamples to the
polygonal-number conjecture or to the existence of an unbounded descent
word.

## The two potentials

All triples below are normalized by taking coordinatewise absolute values.
For a nonnegative integral triple let `odd` mean that all three coordinates
are odd, and put

```text
bv = 0 if odd and y ≡ 1 (mod 6), otherwise 1;
bw = 0 if odd and z ≡ 1 (mod 10), otherwise 1;
rv = 0 if odd and x ≢ y (mod 4), otherwise bv;
rw = 0 if x+z ≡ 0 (mod 3), otherwise bw;
E  = 0 if odd, otherwise 2.
```

The paper's potential is the lexicographically ordered triple
`Φ=(bv+bw,rv+rw+E,x+y+z)`. The official reduction encodes the same order,
on the representations of a fixed `m=120n+23`, as

```text
score = 5(bv+bw)+rv+rw+E,
rank  = score(3m+1)+x+y+z.
```

Indeed `0≤rv+rw+E≤4`, and every nonnegative integral representation of
`m` has coordinate sum less than `3m+1`. The official source used here is
`reductions/OeisA287616.conjecture.R1.H2.R1.H2.R1.lean`, git blob
`fd2050510331e68963810ff5d0de95d4b741bbbe`. Its `H1` asks for a smaller
rank when the third coordinate is already good and the middle coordinate
is bad, outside the two stated middle-coordinate repairs.

## The finite-family theorem

Let `F` be a finite family of rational linear maps preserving `Q`, and let
`D≥1` be an integer such that every matrix `DU`, for `U∈F`, has integer
entries. For every integer `h≥1` set

```text
s=120Dh,    u=s−1,    X=(u,u,1).
```

**Theorem.** For every `U∈F` with `UX` integral, the normalized endpoint
`Y=|UX|` is either exactly `X`, or has `bv(Y)=bw(Y)=1`. Consequently no
such endpoint has smaller `Φ` or smaller official rank than `X`.

**Proof.** Write

```text
v=(1,1,0),   a=(−1,−1,1),   e₃=(0,0,1),
X=sv+a,     R=Uv,           C=Ua,           E=Ue₃=R+C.
```

Every coordinate of `sR` is an integer multiple of 120. Hence integrality
of `UX` implies that `C=UX−sR` is integral. Isometry gives `Q(C)=23`.
The integral solutions of this last equation are precisely

```text
C=(±1,±1,±1)  or  C=(0,±2,±1).                 (1)
```

For completeness, `|C₁|≤1`. When `|C₁|=1`, the remaining equation is
`5C₂²+3C₃²=8`, forcing `|C₂|=|C₃|=1`. When `C₁=0`, checking
`|C₂|≤2` leaves only `|C₂|=2, |C₃|=1`.

In the second case of (1), the first two coordinates of `UX` are even,
so both bad flags of its normalization are one. Consider the first case.
Since `Q(E)=3`,

```text
|E₁|<1,    |E₂|<1,    |E₃|≤1.
```

It follows from `R=E−C` that `R₁,R₂` are nonzero and have signs opposite
to `C₁,C₂`. Also `R₃` is either zero or has sign opposite to `C₃`.
Every nonzero `sRᵢ`, being a multiple of 120, dominates `|Cᵢ|=1`.
The first two normalized endpoint coordinates are therefore `−1 mod 120`.
If `R₃≠0`, the third one is too: the middle coordinate is `5 mod 6`
and the third is `9 mod 10`, so both flags are one.

If `R₃=0`, then `E₃=C₃=±1`. The equation `Q(E)=3` forces
`E₁=E₂=0`. Thus `R₁=−C₁`, `R₂=−C₂`, and normalization gives
exactly `(s−1,s−1,1)=X`.

Finally, `Φ(X)=(1,1,2u+1)` and `score(X)=6`. An endpoint with both bad
flags has first potential component 2 and score at least 10. The mixed
radix bounds above prove the asserted comparison of ranks. ∎

The inputs themselves satisfy all the official `H1` hypotheses:
they are primitive because their third coordinate is 1, all coordinates
are odd, `u≡5 mod 6`, the first two coordinates agree, and

```text
Q(X)=20u²+3=120n+23,    n=(u²−1)/6 ∈ ℕ.
```

The theorem does not require the endpoint to be primitive, so it remains
true after any additional restrictions on legal moves.

## All bounded words in the original moves

The original three isometries are `Puv/2`, `Puw/3`, and `Pvw/4`, where

```text
Puv = [−1 −1  0]    Puw = [−2  0 −1]    Pvw = [−4  0  0]
      [−3  1  0]          [ 0 −3  0]          [ 0 −1 −3]
      [ 0  0  2]          [ 5  0 −2]          [ 0  5 −1].
```

Coordinate sign changes are integral isometries. Therefore every product
of at most `d` of these moves, with any intervening signs, has matrix
denominator dividing `12^d`. Taking absolute values at intermediate
states also just inserts sign matrices. An endpoint obtained by a
stepwise-integral normalized word is consequently covered by the theorem
with `D=12^d`. In particular no word of length at most `d` decreases
either potential at any input `(u,u,1)` with
`u=120·12^d·h−1`, `h≥1`.

This argument includes all signed words, rather than one particular
choice of signed lift. It allows arbitrary integral endpoints; checking
stepwise integrality or primitivity cannot create an escape.

## Explicit inputs that nevertheless have good representations

Let `j_d` be the representative of `3^d mod 7` in `{1,…,6}`, and set

```text
u_d=120·12^d·j_d−1,    h_d=u_d/7.
```

Since `120≡1 mod 7` and `12·3≡1 mod 7`, `h_d` is an integer. Also
`h_d≡5 mod 6`. There is an explicit good representation

```text
(5h_d,11h_d,1),
```

because `3·5²+11²=4·7²`, all coordinates are odd, and
`11h_d≡1 mod 6`. It is primitive and its score is zero. The rational
isometry

```text
U₇ = (1/14) [13 −3  0]
             [ 9 13  0]
             [ 0  0 14]
```

sends `(7h_d,7h_d,1)` to this good representation. Thus the official
existential `H1` conclusion holds on every member of this family, even
though no word of length at most `d` in the old three moves lowers the
rank. The same holds for infinitely many inputs at each fixed `d`, by
replacing `j_d` with `j_d+7r`, `r≥0`.

Since `u_d≤720·12^d`, the shortest rank-decreasing word in the old moves,
**if such a word exists**, has length greater than
`(log u_d−log 720)/log 12`. This gives a logarithmic lower bound along
an explicit sequence of soluble inputs. It does not assert that a
successful old-move word exists.

Failure of an arbitrary finite menu also persists on explicitly soluble
inputs, even when its denominators include 7. No prime-existence result
is needed. Set `M=120D`, `q=1+3M²`, and, for any integer `k≥1`, put

```text
h=Mk−1,    u=qh,    A=2M,    B=3M²−1.
```

Here `u≡−1 mod M`, so the finite-family theorem applies, while
`q²=B²+3A²`. Moreover `B>3A` and

```text
(x,y,z)=(h(A+B),h(B−3A),1)
```

is a positive primitive representation with `3x²+y²=4u²`. Its first
two coordinates are odd and `y≡1 mod 6`, since `M≡0 mod 6` and
`h≡−1 mod 6`. Its score is zero. Thus every finite rational-isometry
menu misses infinitely many inputs with an explicit good endpoint.
The [fixed-third-coordinate classification](PolygonDescentFixedW.md)
gives the more general arithmetic criterion for diagonal descent.

## Relation to the published argument and earlier checks

The move calculus is due to Cao, Guo, Qiu, Feng and Gao,
[arXiv:2606.26035v1](https://arxiv.org/html/2606.26035v1).
As checked on 2026-12-01, the arXiv history lists only v1. Its §§6.2/6.5
bound escape on admissible deep states in the particular cone `K`;
our diagonal good-third-coordinate inputs are outside that cone.
Thus they do not contradict Theorem 15 on `K`. Theorem 16 states
unbounded-word existence, while its proof invokes a one-step-or-at-most-five
exhaustive alternative. The theorem above rules out that bounded
alternative on all primitive nongood states, without disproving the
unbounded statement or polygonal universality.

The authors' [Common.lean at commit
f8eaa035525b761f91fa6616522a74dc52e4c33b](https://github.com/MechMath/integer-sum/blob/f8eaa035525b761f91fa6616522a74dc52e4c33b/formalization/A287616/Common.lean#L218-L254)
has a `fin_cell_residual` axiom whose conclusion asks for some smaller
representation, without a numerical word bound. This note does not refute
that axiom. We did not replay the authors' large cover computation.

Prior project notes [#126074](https://lefttosolve.com/p/OeisA287616.conjecture.R1.H2.R1.H2.R1.H1)
by @yhay81 and #621050 by @i-kacba identified the uncovered diagonal
branch and individual depth-six/seven examples. The present proof replaces
an inference from finite searches with an obstruction for every finite
family of rational isometries. No priority claim is made beyond this
explicit comparison.

## Reproducible finite checks and formal scope

Run the independently written, standard-library Python program with

```text
python PolygonDescent.py
```

It checks the 12 norm-23 integral vectors and exact rational Gram
identities. It then enumerates all signed integral move endpoints through
depth `d` for the above new input at each `d=0,…,6`. The largest input
in that check is `(358318079,358318079,1)`. It also performs the exhaustive
fixed-coordinate checks documented in the companion note. The observed
run ended `SUCCESS` in 0.463 seconds; timings are machine-dependent.
These finite checks support, but do not replace, the proofs above.
This manuscript makes no claim that its full text has been formalized in
Lean; any companion formal theorem should be read with its own exact
statement and audit.
