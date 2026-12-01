# Exact short-period uniformity for prime moduli in A231725

Contributed by GitHub account **marbin2050**, with assistance from Codex.

For $d_j=2^j+j$, the accompanying
[Lean source](PrimeShiftPeriod.lean) proves the following complete
prime-modulus family, using `import Mathlib` only.

**Theorem.** Let $p>2$ be prime, let
$\ell=\operatorname{ord}_p(2)$, and put $T=\operatorname{lcm}(p,\ell)$.
Then

$$T=p\ell\le p^2,$$

$d_{j+T}\equiv d_j\pmod p$ for every $j\ge0$, and for every starting
index $s\ge0$ and every residue $r\pmod p$,

$$\#\{0\le j<T:2^{s+j}+s+j\equiv r\pmod p\}=T/p=\ell.$$

The source also proves that $p(p-1)$ is a period and that each residue
occurs exactly $p-1$ times in every block of that length. Neither period
is asserted to be the least possible period.

## Proof

Fermat's theorem gives $\ell\mid p-1$, so $0<\ell<p$ and
$\gcd(p,\ell)=1$. This proves $T=p\ell\le p^2$.
The exponential and linear terms are both periodic modulo $p$ with
period $T$.

Every $0\le j<p\ell$ has a unique representation
$j=b+\ell a$ with $0\le b<\ell$ and $0\le a<p$. For fixed $b$,

$$2^{s+j}+s+j\equiv
  \ell a+\bigl(2^{s+b}+s+b\bigr)\pmod p.$$

Multiplication by $\ell$ and addition of the parenthesized constant
are permutations of $\mathbb Z/p\mathbb Z$. Consequently there is
exactly one $a$ for each $b$ and target $r$. There are $\ell$ choices
of $b$, proving the exact count. The same argument with $\ell=p-1$
gives the stated full-period version. The Lean proof constructs this
permutation and an explicit equivalence between each fiber and
`Fin ℓ`; it does not enumerate primes or residue tables.

For example $p=7$ has $\ell=3$ and $T=21$, so every residue occurs
three times in each such block. For $p=31$, $\ell=5$ and $T=155$.

## Scope and attribution

The root [A231725 project board](https://lefttosolve.com/p/oeis-a231725)
already contains **@perturbedmuffin**'s single-prime frequency
observation, dated 2026-12-01 03:43 UTC. The present contribution is a
kernel-checked formalization of this family; no priority is claimed.

Earlier classical results provide broader context. Zhi-Wei Sun's
[Theorem 1.1, *On $a^n+bn$ modulo $m$](https://arxiv.org/abs/1312.1166)
proves residue surjectivity among the first $m^2$ indices when the
linear coefficient is coprime to $m$. Yair Lavi's
[Lemma 3.1, *Composite Fibonacci Shifts and Integer Parts of Pisot Powers
at Sparse Exponents*, v1, §3](https://hexagonmath.org/pdf/2611.01289v1#page=5)
proves uniform distribution of $j+2^j$ modulo every positive integer
using a larger auxiliary period.

The odd squarefree extension with
$T=\operatorname{lcm}(d,\operatorname{ord}_d(2))\le d^2$ in
[PrimeShiftFirstIndex.md](PrimeShiftFirstIndex.md) remains a written
triangular CRT argument here. This source formalizes **prime moduli**.
The elementary affine proof above does not directly extend to all
squarefree $d$: for example $d=21$ has order $6$, which is not coprime
to $21$. No analytic density theorem or all-input prime-existence
conjecture is asserted to be formalized by this file.

## Lean API and reproduction

All public declarations are in namespace `PrimeShiftPeriod`:

- `prime_period`, `prime_uniform`: period $p(p-1)$ and count $p-1$.
- `prime_short_period_eq`: $T=p\ell$.
- `prime_short_period`: periodicity at $T$.
- `prime_short_bound`: $T\le p^2$.
- `prime_short_uniform`: exact count $T/p$, with arbitrary `start` and
  `r : ZMod p`.

Use Lean **4.33.1**, with Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.
Let `D` be the absolute directory containing the source. From its
pinned Mathlib environment, run:

```sh
D=/absolute/path/to/research
lake env lean -R "$D" -DwarningAsError=true -o "$D/PrimeShiftPeriod.olean" "$D/PrimeShiftPeriod.lean"
```

Save the following separate check as `D/AuditPrimeShiftPeriod.lean`:

```lean
import PrimeShiftPeriod

example (p : ℕ) (hp : p.Prime) (hodd : 2 < p) (start : ℕ) (r : ZMod p) :
    Fintype.card {j : Fin (Nat.lcm p (orderOf (2 : ZMod p))) //
      (2 : ZMod p) ^ (start + j.val) + ((start + j.val : ℕ) : ZMod p) = r} =
        Nat.lcm p (orderOf (2 : ZMod p)) / p :=
  PrimeShiftPeriod.prime_short_uniform p hp hodd start r

#print axioms PrimeShiftPeriod.prime_period
#print axioms PrimeShiftPeriod.prime_uniform
#print axioms PrimeShiftPeriod.prime_short_period_eq
#print axioms PrimeShiftPeriod.prime_short_period
#print axioms PrimeShiftPeriod.prime_short_bound
#print axioms PrimeShiftPeriod.prime_short_uniform
```

```sh
lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -R "$1" -DwarningAsError=true "$1/AuditPrimeShiftPeriod.lean"' _ "$D"
```

The actual strict source compilation returned exit code **0**.
A separate check with four exact-type guards (short periodicity,
short bound, short uniformity, and full-period uniformity) and the
six axiom audits also returned exit code **0**. Each public result
depends only on `propext`, `Classical.choice`, and `Quot.sound`.
There is no `sorry`, `sorryAx`, new axiom, or `native_decide`.
