# The complete pure-power-of-three subcase of A235334

**Theorem.** Let `e≥1`, `t=3^e`, `A=2t²−1`, `B=2t²+1`, and `n=AB=4t⁴−1`. Then the following are equivalent:

1. For all positive integers `a,b` with `ab=n`, the sum `a+b` is a square.
2. Both `A` and `B` are prime.

This settles the entire pure-power-of-three subcase of the [A235334 conjecture](https://oeis.org/A235334), conditional only on the stated factor-pair hypothesis. It does not characterize which exponents give the two primes, assert infinitely many such exponents, or settle the remaining general branch `oeis-a235334.R2.H3`. The complete equivalence is now Lean checked in [QuarticPureThreeComplete.lean](QuarticPureThreeComplete.lean). The [earlier ternary note](QuarticTernaryDivisors.md) develops related product restrictions. The individual divisor residues modulo 81 were already recorded by **@cogitoergo-sum**, root-board note #546550; no priority claim is made for those residues or for the present subcase.

## The local square rule

Assume condition 1. For every divisor `d|n`, let `σ∈{1,−1}` satisfy `d≡σ (mod 3)`. If `h=ν₃(d−σ)<4e`, then

```text
h is even,       (d−σ)/3^h ≡ −1 (mod 3).                  (3)
```

Indeed `n≡−1 (mod 3^(4e))`, so the square `d+n/d` is congruent to `d−d⁻¹`. The identity

```text
d−d⁻¹ = (d−σ)(d+σ)/d
```

gives valuation `h` and first coefficient `2(d−σ)/3^h` modulo 3. A square has even valuation and first coefficient 1. This also shows that if two divisors of different depths have a product dividing `n`, its higher-depth factor must have positive sign: a negative higher-depth factor reverses the required first coefficient.

## The upper factor is prime

The divisor `A` has negative sign and depth exactly `2e`. If a prime `p|B` had depth less than `2e`, the divisor `Ap` would violate the last observation. Thus every prime factor of `B` is `±1 (mod t²)`. It is odd, so it is in fact `±1 (mod 2t²)`. In the interval `1<p≤B=2t²+1`, this leaves only `p=A` or `p=B`. But `gcd(A,B)=1` because they are odd and differ by 2, so `p=B` and `B` is prime.

## A least prime factor of the lower factor

Suppose `A` is composite. Take its least prime divisor `d≤√A`, and put `q=A/d≥d`. The factor pairs `(d,Bq)` and `(q,Bd)` give positive even integers `x,y` with

```text
x² = d+Bq,       y² = q+Bd.                               (4)
```

Because `dq=A≡−1 (mod 3)`, the numbers `d,q` have opposite signs modulo 3, so `q>d`, `x>y`, and `3∤(q−d)`. Write `σ=±1` for the sign of `d`, and `h=ν₃(d−σ)`. The inequalities

```text
1<d≤√A<t²−1
```

show `0<d−σ<t²=3^(2e)`, so `h<2e`. By (3), `h≥2` is even. Set

```text
g=3^(h/2),       d=σ+u g²,       u>0,  u≡2 (mod 3).       (5)
```

Here `g≥3`; also `u` is even, though the sharper estimate below will not need that fact.

The square in (4) corresponding to divisor `d` has valuation exactly `h`, so `ν₃(x)=h/2`. Moreover

```text
x²−y² = 2t²(q−d),       ν₃(x²−y²)=2e.                   (6)
```

Since `h<2e`, this forces `ν₃(y)=h/2`. The smaller of `ν₃(x−y),ν₃(x+y)` is `h/2`: otherwise their sum `2x` would have greater valuation. Their sum of valuations is `2e` by (6), so one has valuation `2e−h/2`. Both `x−y` and `x+y` are positive even integers. The larger `x+y` is therefore at least `2·3^(2e−h/2)=2t²/g`, giving

```text
g(x+y) ≥ 2t².                                            (7)
```

On the other hand, Cauchy's elementary two-term inequality and `d≤q` give

```text
(x+y)² ≤ 2(x²+y²) = 4(t²+1)(d+q)
        ≤ 8(t²+1)q < 16(t²+1)t²/d.
```

Combining this with (7) yields `dt²<4g²(t²+1)`. Consequently

```text
u < 4+4/t²+1/g² ≤ 41/9 < 5.
```

The positive integer `u≡2 (mod 3)` in (5) must therefore be 2, and

```text
d = 2g²−1 or 2g²+1.                                      (8)
```

If `h≥e`, then `g²≥t`, so `d≥2t−1>√A`, since `(2t−1)²−A=2(t−1)²>0`. Thus `ℓ=e−h≥1`.

## Excluding both remaining scales

If `ℓ=1`, then `t=3g²`. Relation (8) gives `(2g²)²≡1 (mod d)`, so

```text
2A = 4t²−2 ≡ 9−2 = 7 (mod d).
```

But `d|A` and `d≥2·9−1=17`, a contradiction.

If `ℓ≥2`, then `t≥9g²≥81`. We show that (4) now contradicts (7), using only elementary inequalities. First,

```text
4(d+1) ≤ 8g²+8 < 9g² ≤ t.                               (9)
```

Multiplying the equations (4) by `d` gives

```text
dx²=d²+AB,       dy²=A+Bd².
```

The exact identity

```text
d[(d²+1)x²−Ay²] = d⁴+d²+2A > 0
```

shows `Ay²<(d²+1)x²`. From (9), `16(d²+1)<t²<A`, so `16y²<x²`, hence

```text
4y<x.                                                    (10)
```

Next `d²≤A` gives `dx²=d²+AB≤A+AB<B²`. Since `g²≥9` and `d≥2g²−1`, we have `17g²≤9d`. Also

```text
4B²<17t⁴,
```

because the difference `17t⁴−4(2t²+1)²=t⁴−16t²−4` is positive for `t≥9`. It follows that

```text
17g²x² ≤ 9dx² < 9B² < (153/4)t⁴,
so  2gx<3t².                                             (11)
```

Finally (10) and (11) imply `g(x+y)<(5/4)gx<(15/8)t²<2t²`, contradicting (7). This excludes composite `A` and completes the forward implication.

For the converse, if `A,B` are distinct primes, the only unordered positive factor pairs of `AB` are `(1,AB)` and `(A,B)`. Their sums are `(2t²)²` and `(2t)²`, respectively. This proves the equivalence.

## Validation and precise formal scope

The standalone [QuarticPureThree.py](QuarticPureThree.py) uses exact integer trial division, reconstructs the factorizations, and checks every unordered factor pair for `e=1,…,12`, including repeated prime factors. All 110 pairs were checked; only `e=1` passes in that finite range. It also checks the specific two-pair obstructions used above, and performs 980 exact integer tests of the closing inequalities, without floating-point square roots. The run exited 0 in 0.037 seconds. These samples do not substitute for the proof for arbitrary `e`.

[QuarticPureThreeComplete.lean](QuarticPureThreeComplete.lean) proves the full equivalence above for every `e≥1`. Its theorem `pure_three_fourth_power_iff` uses the original predicate on all positive factor pairs of `4·(3^e)^4−1`, with no additional valuation or size assumptions. It derives the least prime divisor and the two positive even square roots from that predicate, then connects the following independently checked modules:

* [QuarticThreeValuation.lean](QuarticThreeValuation.lean) supplies the actual 3-adic data and the bound `g(x+y)≥2t²`.
* [QuarticPureThree.lean](QuarticPureThree.lean) checks the coefficient restriction `u=2` and all three scale contradictions used for the lower factor.
* [QuarticInertUpper.lean](QuarticInertUpper.lean) supplies the upper-factor prime theorem, specialized in the complete module to `t=3^e`.

The converse from two prime factors is also formalized. The complete source compiled with warnings treated as errors (exit 0, 30.781 seconds); a separate rooted expected-type guard and axiom audit exited 0 (18.002 seconds). Reports for all eleven public declarations use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. The dependency chain ultimately imports only Mathlib and uses no admitted conjecture. This is a local Lean check, not an upstream project-checker verdict, and the general H3 leaf remains open.

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From that pinned Mathlib checkout, with its `lean` on `PATH`, set `D` to the absolute source directory and `B` to a fresh absolute build directory. This rebuilds all four companions in dependency order:

```sh
D=/absolute/path/to/research
B=/absolute/path/to/private-build
mkdir -p "$B"
export LEAN_PATH="$B:$(lake env printenv LEAN_PATH)"
for name in QuarticInertUpper QuarticThreeValuation \
            QuarticPureThree QuarticPureThreeComplete
do
  lean -DwarningAsError=true -R "$D" -o "$B/$name.olean" "$D/$name.lean"
done
python "$D/QuarticPureThree.py"
```

On Windows, use `;` instead of `:` to separate `LEAN_PATH` entries. To independently check the final proposition, save the following as `PureThreeAudit.lean` in the private directory `B`, then run `lean -DwarningAsError=true -R "$B" "$B/PureThreeAudit.lean"` in the same environment:

```lean
import QuarticPureThreeComplete

example : ∀ e : ℕ, 1≤e →
    ((∀ a b : ℕ, 0<a → 0<b →
      a*b=4*(3^e)^4-1 → IsSquare (a+b)) ↔
      (2*(3^e)^2-1).Prime ∧ (2*(3^e)^2+1).Prime) :=
  @_root_.QuarticPureThreeComplete.pure_three_fourth_power_iff

#print axioms QuarticPureThreeComplete.pure_three_fourth_power_iff
```
