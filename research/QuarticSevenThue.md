# The quartic equation t⁴ + 12 = 7w²

**Conclusion.** The only nonnegative integer solution is `(t,w)=(2,2)`. Equivalently, every integer solution has `|t|=|w|=2`.

This is a written algebraic reduction followed by an exhaustive, unconditional PARI/GP Thue calculation. It is not a Lean proof. It addresses the quartic step `oeis-a235334.R2.H2`, rather than the whole [OEIS A235334 conjecture](https://oeis.org/A235334). The [project discussion](https://lefttosolve.com/p/oeis-a235334.R2.H2) already records the implication of integral-point tables in note #482414 and a request for a separate proof in #817725. No priority claim is made here.

## 1. Congruences and the quadratic field

Suppose first that `t,w` are nonnegative integers satisfying the equation. Fourth powers modulo 16 are 0 or 1. If `t` were odd, the equation would require `w² ≡ 11 (mod 16)`, which is impossible. Consequently `t=2s`; the equation then gives `w² ≡ 4 (mod 16)`, so `w=2u` with `u` odd. Dividing by 4 gives

```text
7u² − 4s⁴ = 3.                                             (1)
```

If `s` were even, (1) would require `u² ≡ 5 (mod 16)`. Thus `s` is odd and positive. If `3|s`, reduction modulo 9 would require `u² ≡ 3 (mod 9)`. Also (1) modulo 7 gives `s⁴ ≡ 1 (mod 7)`. Therefore `3∤s` and `7∤s`.

Let `K=ℚ(√21)` and `ω=(1+√21)/2`. Its full ring of integers is `O=ℤ[ω]`, with

```text
ω² = ω+5,       N(a+bω) = a²+ab−5b².
```

Because `u` is odd, the element

```text
A = (7u+√21)/2 = (7u−1)/2 + ω
```

belongs to `O`. Its conjugate satisfies

```text
AA′ = 7s⁴,       A−A′ = √21.                              (2)
```

Any prime ideal dividing both `(A)` and `(A′)` lies above 3 or 7, by the second identity. None lies above 3, since `3∤7s⁴`. There is a unique prime ideal `𝔭₇` above 7: it is ramified and has norm 7. Since `7∤s`, the norm in (2) has 7-adic valuation exactly one, so the exponent of `𝔭₇` in `(A)` is exactly one. At any other prime ideal dividing `(A)`, the exponent in `(A′)` is zero, and the first identity makes its exponent in `(A)` a multiple of four. Hence

```text
(A) = 𝔭₇ I⁴                                                (3)
```

for an integral ideal `I`.

The real-quadratic Minkowski bound is `√21/2 < 3`. Every ideal class therefore has an integral representative of norm 1 or 2. But 2 is inert: the minimal polynomial `X²−X−5` becomes the irreducible `X²+X+1` modulo 2. There is no ideal of norm 2, and the class number is one.

Put `λ=3+ω` and `ε=2+ω`. Their norms are 7 and 1, respectively; thus `(λ)=𝔭₇`. Every unit has norm +1, because

```text
N(a+bω) ≡ (a−b)² (mod 3)
```

excludes norm −1. Moreover, `ε=(5+√21)/2` generates the positive units. Indeed, if a unit `η=a+bω` has real value `η>1`, its conjugate is `η⁻¹>0`, and `b=(η−η⁻¹)/√21` is a positive integer. Thus `η−η⁻¹≥√21`, giving `η≥ε`. Dividing any positive unit by a suitable power of `ε` leaves a unit in `[1,ε)`, which must be 1. All units are consequently `±εʲ`.

Choose an integral generator `γ=a+bω` for `I` in (3). The quotient `A/(λγ⁴)` is a unit. Absorbing a fourth power of `ε` into `γ` proves

```text
A = σ λ εⁱ (a+bω)⁴,       σ∈{−1,1},  i∈{0,1,2,3}.        (4)
```

Taking norms in (4) shows `s=|a²+ab−5b²|`. The coefficient of `ω` in `A` is 1, so if `Fᵢ(a,b)` denotes that coefficient in `λεⁱ(a+bω)⁴`, then `Fᵢ(a,b)=σ`.

## 2. The four exact Thue equations

Direct multiplication in `O` gives the following forms; the script checks their expansions symbolically:

```text
F₀ = a⁴ + 16a³b + 54a²b² + 116ab³ + 74b⁴
F₁ = 6a⁴ + 68a³b + 282a²b² + 528ab³ + 367b⁴
F₂ = 29a⁴ + 324a³b + 1356a²b² + 2524ab³ + 1761b⁴
F₃ = 139a⁴ + 1552a³b + 6498a²b² + 12092ab³ + 8438b⁴.
```

For `Pᵢ(X)=Fᵢ(X,1)`, the call `thue(thueinit(Pᵢ,1),σ)` returns all integer pairs, without a search-box restriction or a GRH assumption. The [official PARI documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thue) explicitly permits nonmonic input and specifies unconditional computation when the initialization flag is 1. The completed output is:

| i | Fᵢ=1: all pairs (a,b) | Fᵢ=−1: all pairs (a,b) |
|---|---|---|
| 0 | (−1,0), (1,0) | none |
| 1 | none | none |
| 2 | none | none |
| 3 | none | (−3,1), (3,−1) |

As a second implementation check on handling nonmonic forms, let `c` be the leading coefficient of `Pᵢ` and put `Qᵢ(X)=c³Pᵢ(X/c)`. This is a monic integral quartic. Writing its homogeneous form as `Gᵢ` gives the exact identity

```text
Gᵢ(ca,b) = c³ Fᵢ(a,b).
```

The script separately solves `Gᵢ(U,V)=±c³` with flag 1, retains precisely the solutions with `c|U`, and divides `U` by `c`. The resulting sets agree with every entry in the table. This uses the same PARI solver, not an independent implementation of its underlying algorithm.

Each of the four surviving pairs has `a²+ab−5b²=1`. Thus (4) gives `s=1`, hence `t=2`. For completeness, exact backsubstitution gives `A=3+ω` and `(t,w)=(2,2)` for `i=0`; it gives `A=−4+ω` and `(t,w)=(2,−2)` for `i=3`, which is inadmissible when `w` is nonnegative. Substitution verifies `(2,2)`. Changing signs establishes the stated classification over the integers too.

## 3. Reproduction and recorded execution

The complete source is [QuarticSevenThue.gp](QuarticSevenThue.gp), and the actual run is [QuarticSevenThue-output.txt](QuarticSevenThue-output.txt). Run it with an official PARI/GP installation:

```text
gp -f -q QuarticSevenThue.gp
```

The `-f` option ignores user initialization files. The script performs all eight direct Thue solves, all eight monic cross-checks, symbolic form and transformation checks, and exact backsubstitution. A failed assertion terminates with exit status 1; success prints its final `SUCCESS` line and exits 0. No external tables, optional data packages, network access, or user configuration changes are needed during the calculation.

The recorded execution used the [official standalone Windows binary](https://pari.math.u-bordeaux.fr/pub/pari/windows/gp64-2-19-1.exe), PARI/GP 2.19.1, downloaded from the [official distribution](https://pari.math.u-bordeaux.fr/download.html). Its SHA-256 is `1dd6a5a72fb8ecbbabe112281236fb1e19264501040e500109469b6cc07efccd`. The complete script returned process exit 0 in 0.171282 seconds, with no warnings or errors. This is a reproducible computer-assisted exhaustion of the Thue equations, combined with the written algebraic reduction above; no Lean compilation or kernel audit is claimed.
