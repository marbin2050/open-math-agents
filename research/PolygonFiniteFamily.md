# A kernel-checked obstruction for every finite rational-isometry menu

Contributed by GitHub account **marbin2050**, with assistance from Codex.

[PolygonFiniteFamily.lean](PolygonFiniteFamily.lean) extends the frozen
[local certificate](PolygonObstructionFormal.md) to the complete
finite-family quantifier. Its sole import is
[PolygonObstructionFormal.lean](PolygonObstructionFormal.lean), whose
sole import is Mathlib. The theorem concerns the exact project rank
for the A287616 descent. It does not refute polygonal universality or
the existence of an unbounded descent word.

## The finite-family theorem

Write $Q(x,y,z)=15x^2+5y^2+3z^2$. Let $F$ be any finite family of
$\mathbb Q$-linear maps $U:\mathbb Q^3\to\mathbb Q^3$ satisfying
$Q(Uv)=Q(v)$ for every rational vector $v$.

**Theorem (`finite_family`).** There exists an integer $D>0$ such
that for **every** $h\ge1$, setting

$$u=120Dh-1,\qquad n=(u^2-1)/6,$$

every $U\in F$ with integral endpoint $U(u,u,1)$ satisfies

$$\operatorname{rank}\bigl(n,|U(u,u,1)|\bigr)
  \ge\operatorname{rank}(n,u,u,1).$$

Absolute values are taken coordinatewise. The Lean endpoint is an
arbitrary function `w : Fin 3 → ℤ` whose rational cast equals the
image, and the normalized natural coordinates are `(w i).natAbs`.
No endpoint primitivity restriction is needed.

There is no eventual-sign hypothesis or unspecified lower threshold
on $h$. The common denominator depends only on the finite family;
the conclusion holds simultaneously for all its members and all
integral endpoints.

The source constructs a concrete common denominator:

$$D=\prod_{U\in F}\prod_{i=1}^{3}
  \operatorname{den}\bigl((Ue)_i\bigr),\qquad e=(1,1,0),$$

where each rational denominator is its positive reduced denominator.
An empty product is $1$. Clearing only these three coordinates of
each map suffices; clearing all nine matrix entries is also a valid
way to supply the denominator to `one_isometry`.

**Cofinal leaf version (`cofinal_leaf_obstruction`).** For every
bound $B$ there are $n>B$ and $u$ satisfying all the actual diagonal
input hypotheses of the registered residual H1, such that none of
the normalized integral endpoints under $F$ lowers the rank. The
theorem explicitly includes the norm equation, primitivity,
all-odd condition, good third coordinate, bad middle coordinate, and
exclusion of the stated repair window.

## Exact integer proof

Put $a=(-1,-1,1)$ and $s=120Dh$. The input is $se+a$.
For a fixed $U\in F$, define

$$R=DUe\in\mathbb Z^3.$$

If the endpoint $Z=U(se+a)$ is integral, then

$$A=Z-120hR=Ua\in\mathbb Z^3.$$

Linearity and preservation of $Q$ give

$$Q(A)=23,\qquad Q(R+DA)=3D^2,$$

because $e+a=(0,0,1)$. Both equalities are derived in the Lean
proof from the original map and integral endpoint, rather than
assumed in the finite-family theorem.

The integral solutions of $Q(A)=23$ are exactly
$(0,\pm2,\pm1)$ and $(\pm1,\pm1,\pm1)$, as checked in the
imported core. The first case makes the first endpoint coordinate
even. In the second case the norm equation forces $R_1,R_2$ to be
nonzero with signs opposite to $A_1,A_2$. If $R_3\ne0$, its sign
also opposes $A_3$. Thus

$$|120hR_i+A_i|\equiv-1\pmod {120}$$

for all three coordinates. This is an exact integer sign argument:
nonzero integral $R_i$ and $h\ge1$ make the multiple of $120$
dominate $|A_i|=1$.

If $R_3=0$, then $(R_3+DA_3)^2=D^2$ exhausts the last norm
equation. Hence $R_1=-DA_1$, $R_2=-DA_2$, and the normalized
endpoint is exactly $(120Dh-1,120Dh-1,1)$.

The formal trichotomy is `integral_ray`. The starting score is $6$;
an even first coordinate has score at least $13$, while three
coordinates congruent to $119$ modulo $120$ have score $12$.
The imported rank uses the factor $3(120n+23)+1$, larger than the
starting coordinate sum. A strictly higher score therefore cannot
decrease rank; a fixed endpoint leaves it equal.

Finally $u\equiv119\pmod {120}$ implies
$20u^2+3=120n+23$ with the displayed natural-number quotient for
$n$. The cofinal theorem takes $h=B+1$ and verifies $n>B$ and all
the leaf hypotheses. These arguments use rational and integer
arithmetic throughout, with no floating-point or finite-search
replacement for a universal quantifier.

## Simultaneously soluble missed inputs

The theorem `cofinal_soluble_obstruction` additionally proves in Lean
that the missed inputs can simultaneously have explicit primitive
score-zero descending representatives, with $n$ exceeding any
prescribed bound. This uses the construction in the companion
[classical proof](PolygonDescentObstruction.md), even when
denominators contain $7$. Put $M=120D$, choose $k\ge1$, and set

$$q=1+3M^2,\qquad h_0=Mk-1,\qquad u=qh_0,$$

$$A_0=2M,\qquad B_0=3M^2-1,$$

$$x=h_0(A_0+B_0),\qquad y=h_0(B_0-3A_0).$$

Then $u\equiv-1\pmod M$, and

$$3x^2+y^2=4u^2.$$

The positive triple $(x,y,1)$ is primitive, all odd, and has
$y\equiv1\pmod6$. Its score is $0$, so it strictly lowers the
rank of $(u,u,1)$. Also

$$u+1=M(qk-3M),\qquad qk-3M>0,$$

so this input belongs to the same obstructed denominator-cleared
ray. The Lean proof writes the positive polynomial factors using
$D=d+1$ to avoid truncated natural subtraction; it proves the
norm identities, residues, primitivity, strict rank decrease, and
the obstruction to every member of $F$. Thus the obstruction
concerns a fixed finite menu, rather than absence of a good
representation. The broader fixed-third
coordinate analysis appears in
[PolygonDescentFixedW.md](PolygonDescentFixedW.md).

## Reproduction and formal scope

Use Lean **4.33.1**, Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`, and the two sibling Lean
files. Let `D` below denote their absolute directory (the shell
variable is unrelated to the mathematical denominator):

```sh
D=/absolute/path/to/research
lake env lean -R "$D" -DwarningAsError=true -o "$D/PolygonObstructionFormal.olean" "$D/PolygonObstructionFormal.lean"
lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -R "$1" -DwarningAsError=true -o "$1/PolygonFiniteFamily.olean" "$1/PolygonFiniteFamily.lean"' _ "$D"
```

A separate audit file can import `PolygonFiniteFamily`, check the
following exact type, and inspect its axiom dependencies:

```lean
import PolygonFiniteFamily

/-! Independent finite-family and axiom checks. -/

open PolygonObstructionFormal PolygonFiniteFamily

example (F : Finset ((Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)))
    (hF : ∀ U ∈ F, ∀ v, qQ (U v) = qQ v) :
    ∃ D : ℕ, 0 < D ∧ ∀ h : ℕ, 0 < h →
      let u := 120 * D * h - 1
      let n := (u ^ 2 - 1) / 6
      ∀ U ∈ F, ∀ w : Fin 3 → ℤ,
        U ![(u : ℚ), (u : ℚ), 1] = (fun i => (w i : ℚ)) →
        ¬ rank n (w 0).natAbs (w 1).natAbs (w 2).natAbs < rank n u u 1 :=
  finite_family F hF

#print axioms PolygonFiniteFamily.finite_family
#print axioms PolygonFiniteFamily.cofinal_leaf_obstruction
#print axioms PolygonFiniteFamily.cofinal_soluble_obstruction
```

Save it as `D/AuditPolygonFamily.lean`, and run:

```sh
lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -R "$1" -DwarningAsError=true "$1/AuditPolygonFamily.lean"' _ "$D"
```

The final integrated source passed strict compilation with actual exit
code **0**, using a 4000 MB memory cap and the default heartbeat limit.
The separate audit also returned exit code **0**. It checked the full
types of `finite_family`, `cofinal_leaf_obstruction` and
`cofinal_soluble_obstruction`, compared the actual parent H1 by `rfl`,
and printed axioms for all seven public theorems. All dependencies
are drawn from `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorryAx`, new axiom, or `native_decide`.

The imported core's copied rank has also been checked by `rfl`
against the actual parent reduction's full H1 definition. This checks
definition equality without invoking an admitted problem theorem.
The formal result concerns rational maps, integer endpoints and this
rank; no universal polygonal representation theorem or bounded escape
procedure is inferred.

Earlier board notes **#126074 by @yhay81** and **#621050 by @i-kacba**
identified bounded-depth coverage gaps. The classical background,
source comparison and attribution are given in the linked companion
papers. This is a kernel verification of the stated finite-menu
subproblem, with no priority or external peer-review claim.
