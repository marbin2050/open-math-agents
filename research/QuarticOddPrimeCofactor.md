# A uniform odd-prime-power cofactor theorem for A235334

Let `P(n)` mean that `a+b` is a square for every pair of positive integers with `ab=n`, as in [OEIS A235334](https://oeis.org/A235334). Put

```text
p an odd prime,   e≥1,   u≥1,   p∤u,
S=p^e,   t=uS,   A=2t²−1,   B=2t²+1,   n=AB=4t⁴−1.
```

**Uniform theorem.** If `P(n)` and

```text
t > 2³¹u³²,                                               (1)
```

then `A` is prime, for **every odd prime p**. If additionally `p≡3 (mod 4)`, then `B` is prime too. Thus, for those primes and under (1),

```text
P(4u⁴p^(4e)−1)  ⇔  2u²p^(2e)−1 and 2u²p^(2e)+1 are prime. (2)
```

In particular this covers the requested classes `p≡3 (mod 8)` for both factors and `p≡5 (mod 8)` for the lower factor. The constant and exponent in (1) are independent of `p` and `e`. For each fixed `u`, every possible exception to the lower-factor conclusion lies in the single finite range `p^e≤2³¹u³¹`, simultaneously over all odd primes.

This extends the [fixed-cofactor proof for p=3](QuarticThreeCofactor.md). The approximation and small-norm estimates below are its estimates with the same conservative constants. The additions are the branch `p∤d²−1`, the prime-square equality case, and a resonance obstruction that removes any quadratic-character restriction on the odd prime. The upper-factor argument is the existing [inert-divisor result](QuarticInertUpper.lean). This is a written theorem with elementary verification, not a Lean formalization of this uniform extension. No priority claim or resolution of unrestricted A235334 is asserted. The case `p=2` and exponent zero are outside the statement.

There is an important prior restriction on the scope: the existing R2.H1 reduction and Ljunggren's theorem on `t⁴+2=3w²` already exclude `P(4t⁴−1)` for `t≥2` with `3∤t` ([original theorem and translation](https://arxiv.org/abs/2209.09637), Satz II). Thus, when `p≠3`, the transverse cases of interest here have `3|u`, such as `t=3p`. The case `u=1,e=1` is an elementary recovery of an already excluded branch, not a new surviving prime-parameter family.

## 1. Least factors and the equality case

Condition (1) implies `S>4u`. Suppose `A` is composite, take its least prime divisor `d`, and write `A=dq`, where `q≥d`. Both factors are odd and are units modulo `p`. We first exclude `q=d` without any assumption about whether −1 is a square modulo `p`.

If `q=d`, then `A=d²`. The factor pair `(d,dB)` gives a square `z²=d(1+B)=2d(t²+1)`. Since `d` is an odd prime, `d|z` and hence `d|t²+1`. But `d²=2t²−1` also gives `2t²≡1 (mod d)`, so `d|3`. Thus `d=3` and `t²=5`, impossible. Consequently `q>d`. This handles the only problematic equality for the least-prime-factor argument; no general assertion that `A` is nonsquare is needed.

The factor pairs `(d,Bq)` and `(q,Bd)` now give positive even integers `x>y` satisfying

```text
x²=d+Bq,   y²=q+Bd,   dq=2t²−1,   d²≤2t²−1.             (3)
```

In particular

```text
dx²=d²−1+4t⁴,
dy²=d²−1+2t²(d²+1),
(x−y)(x+y)=2t²(q−d).                                     (4)
```

Evenness follows because the two square sums in (3) are even. Also `d<2t=2uS<S²/2`.

## 2. Two p-adic branches and one exact relation

If `p∤d²−1`, the first two identities in (4) show `p∤x,y`. At least one of `x−y,x+y` is a unit modulo `p`, because their sum is `2x`. Their product is divisible by `S²`, so the other is divisible by `S²`. It is even and positive. In this branch put `g=1`.

If `p|d²−1`, choose `σ∈{1,−1}` with `d≡σ (mod p)`, and put `h=νₚ(d−σ)`. Since `S>4u` and `S≥5`, we have `0<d−σ<S²`, whence `1≤h<2e`. The first identity in (4) has valuation `h`: `d+σ` is a unit modulo the odd prime, whereas `νₚ(4t⁴)=4e`. Thus

```text
h=2a,   1≤a<e,   g=p^a,   d=cg²+σ,
c>0 even,   p∤c,   νₚ(x)=a.                              (5)
```

The second identity in (4) similarly gives `νₚ(y)=a`. Write `X=x/g`, `Y=y/g`; dividing the first identity by `g²` and reducing modulo `p` gives

```text
X²≡2c (mod p).                                          (6)
```

Both `x−y` and `x+y` are divisible by `g`, and they cannot both be divisible by `pg`, because `p∤2X`. Their product is divisible by `S²`. Hence one has valuation at least `2e−a`.

In either branch there is therefore a choice `C∈{x−y,x+y}` and a positive integer `m` with

```text
C = (2S²/g)m,       g(x+y)≥2S².                          (7)
```

The factor 2 uses evenness and the oddness of `p`. No assumption that `q−d` is a unit is needed for this step.

## 3. Estimates independent of the prime

From (3),

```text
(x+y)² ≤ 2(x²+y²)=4(t²+1)(d+q)
        ≤8(t²+1)q <16t²(t²+1)/d.
```

Combining with (7) yields

```text
d < 4u⁴g²(1+t⁻²).                                       (8)
```

In the unit branch `g=1`, this gives `d≤6u⁴`. In the root branch (5), since `g≥3`, it gives

```text
2≤c≤6u⁴,       g²<d≤7u⁴g².                             (9)
```

For example `c<(40/9)u⁴+1/9<6u⁴`, and positivity and evenness give `c≥2`. Thus in both branches `g²<d`. Set `K=u²g/√d≤u²`. Equations (7)–(8) give `m<3u²`.

There is a useful exact normalization

```text
x=(2t²/√d)(1+δ),       0≤δ≤1/(4t²),
y/x≤(d+1)/t.                                             (10)
```

The first follows from `dx²=4t⁴+d²−1` and `d²≤2t²−1`, using `√(1+z)≤1+z/2`. For the second, the identity

```text
d[(d²+1)x²−Ay²]=d⁴+d²+2A>0
```

gives `y²/x²<(d²+1)/A≤(d+1)²/t²`. Substituting (10) in (7) yields

```text
|m−K|≤K[δ+(1+δ)y/x]≤4u²d/t.
```

Since `m+K<4u²`, the nonzero integer

```text
N=m²d−u⁴g²
```

satisfies

```text
1≤|N|≤16u⁴d²/t,       hence t≤16u⁴d².                    (11)
```

It is nonzero because otherwise the prime `d` would occur to an odd exponent in the square `(u²g)²=m²d`.

Already (11) closes the unit branch:

```text
g=1 ⇒ t≤16u⁴(6u⁴)²=576u¹²<2³¹u³².                      (12)
```

For `e=1`, the root branch is impossible because it would require an even `h` with `2≤h<2`. Therefore the sharper threshold `t>576u¹²` already suffices for the lower-factor conclusion at exponent one, uniformly in the odd prime.

## 4. A resonance obstruction for every odd prime

Remain in the root branch (5). We claim

```text
M=m²c−u⁴ ≠ 0.                                          (13)
```

This does not require `c` to be a quadratic nonresidue. Suppose to the contrary that `m²c=u⁴`. Let `L` be the other factor among `x−y,x+y`, so `CL=x²−y²`, and put `L′=L/g`. Since `C/g=2p^(2e−2a)m` is divisible by `p`, its congruence is `X+Y≡0` or `X−Y≡0`. In both cases `L′≡2X (mod p)`, so (6) gives

```text
(L′)²≡8c (mod p).                                       (14)
```

On the other hand, substitute (7) into the product identity (4) and cancel `2S²`. This gives the exact integer relation

```text
mL′=u²(q−d).
```

As `dq≡−1` and `d≡σ (mod p)`, we have `q−d≡−2σ`, whose square is 4. Squaring the last relation and using the proposed resonance therefore gives

```text
4u⁴ ≡ m²(L′)² ≡ 8m²c = 8u⁴ (mod p).
```

This would imply `p|4u⁴`, contrary to `p` odd and `p∤u`. This proves (13), for both choices of `σ` and all odd primes, including those for which 2 is a quadratic residue.

## 5. Closing the root branch with uniform constants

Write `G=g²=p^h`. By (9), (11), and `m<3u²`, equation `GM=N−σm²` gives

```text
1≤|M|≤112u⁸d/t+9u⁴/G.                                  (15)
```

If `G≤18u⁴`, then `d≤126u⁸` and

```text
t≤16·126²u²⁰=254016u²⁰<2³¹u³².                          (16)
```

If `G>18u⁴`, (15) implies `d>t/(224u⁸)`. Define

```text
v=p^max(e−h,0),       w=p^max(h−e,0).
```

Then `min(v,w)=1`, `Sw=vG`, and `tw=uvG`. Combining the lower bound for `d` with (9), and also using `G<d<2t`, gives

```text
v<1568u¹¹w,       w<2uv,
v≤1568u¹¹,        w≤2u.                                  (17)
```

There is a small nonzero integer norm. Indeed `d|2u²S²−1`; multiplying that congruence by `c²w²`, substituting `S²w²=v²G²`, and using `(cG)²=(d−σ)²≡1 (mod d)` gives

```text
d | 2u²v²−c²w².
```

The right side cannot vanish, because `2(uv)²=(cw)²` has odd 2-adic valuation on the left and even valuation on the right. Consequently (9) and (17) give

```text
d≤|2u²v²−c²w²|≤max(2u²v²,c²w²)
 ≤max(2·1568²u²⁴,144u¹⁰)=2·1568²u²⁴.
```

It follows that

```text
t<224u⁸d≤224·2·1568²u³²
 =1101463552u³²<2³¹u³².                                  (18)
```

Equations (12), (16), and (18) contradict (1). Thus `A` is prime uniformly over all odd primes `p`.

## 6. The upper factor for p≡3 modulo 4

Here is the existing inert-divisor argument, included to make its hypotheses explicit. Let `D|B` and `E=B/D`. The factor pairs `(D,AE)` and `(AD,E)` give squares `r²=D+AE`, `s²=AD+E`. Thus

```text
r²+s²=(A+1)(D+E)=2t²(D+E),
```

which is divisible by `4S²`, because `D,E` are odd. Squares modulo 4 force `r,s` even. Since `p≡3 (mod 4)`, divisibility of a sum of two squares by `p^(2e)` forces each root to be divisible by `p^e`: remove their common power of `p`, and use that −1 is a nonresidue to exclude a smaller common valuation. Hence `2S|r,s`. The identity

```text
Dr²=D²+AB=D²+4t⁴−1
```

now gives `D²≡1 (mod 4S²)`. For a prime divisor `ℓ|B`, the odd-prime power `S²` must divide one of `ℓ−1,ℓ+1`; oddness gives `ℓ≡±1 (mod 2S²)`. Therefore `ℓ≥2S²−1`. Whenever `(2S²−1)²>B`, a least prime divisor at most `√B` rules out composite `B`. The condition `S>4u` used above is sufficient for this inequality.

The converse in (2) is elementary and needs no threshold: for two distinct prime factors `A,B`, the only unordered positive factor pairs of `AB` are `(1,AB)` and `(A,B)`. Their sums are `(2t²)²` and `(2t)²`.

## Verification and limits

The arithmetic constants were checked exactly: `16·126²=254016` and `224·2·1568²=1101463552<2147483648=2³¹`. The resonance congruences were independently tested over all 24 odd primes through 97: enumerating units `u,m`, setting `c=u⁴/m²`, then testing every nonzero root `X²=2c` and both values `q−d=±2` produced 154,080 nonvacuous cases. None satisfied `m(2X)=u²(q−d)`. The nonvacuous cases include primes in both classes 1 and 7 modulo 8, where the nonsquare-of-2 shortcut is unavailable. The written congruence proof above, not that finite test, establishes (13) for all odd primes.

No numerical prime testing is an input to the uniform theorem, and no certified finite-range extension or new Lean result is claimed here. The proof does not assume squarefreeness, `q−d` being a unit in the unit branch, or that `A` is nonsquare when `p≡1 (mod 4)`. It gives the lower-factor conclusion for those primes; the asserted upper-factor conclusion uses precisely `p≡3 (mod 4)`. It leaves the bounded prime-power range for each fixed cofactor, unrestricted factorizations of `t`, and the whole catalog conjecture open.
