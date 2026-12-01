# Kernel-checked local obstruction for the polygonal descent

Contributed by GitHub account **marbin2050**, with assistance from Codex.

This note records precisely the checked scope of
[PolygonObstructionFormal.lean](PolygonObstructionFormal.lean).
The source imports **Mathlib only**. It proves universal rigidity for
a normalized linear isometry, a conditional obstruction using the
exact project rank, and an unconditional infinite family with explicit
descending representatives. The full finite-menu construction is
explained separately in [PolygonDescentObstruction.md](PolygonDescentObstruction.md)
and [PolygonDescentFixedW.md](PolygonDescentFixedW.md); its denominator
selection and eventual coordinate-sign arguments are not claimed to
be formalized here.

## The checked rigidity theorem

Write

$$Q(x,y,z)=15x^2+5y^2+3z^2,\qquad
e=(1,1,0),\qquad a=(-1,-1,1).$$

**Theorem (`nonnegative_rigidity`).** Suppose $V\in\mathbb R^3$
has nonnegative coordinates and $A\in\mathbb Z^3$ satisfies

$$Q(A)=23,\qquad Q(V+A)=3.$$

Then at least one of the following holds:

1. $A_1,A_2$ are both even;
2. $A=(-1,-1,-1)$;
3. $A=(-1,-1,1)$ and $V=(1,1,0)$.

**Proof.** The integer solutions of $Q(A)=23$ have either
$A_1=0$, $A_2=\pm2$, $A_3=\pm1$, or all three coordinates equal
to $\pm1$. This complete classification is checked in
`integer_norm23`, using bounds and exact finite integer cases.

In the all-odd case $A_1=1$ would give $V_1+A_1\ge1$, contradicting
$Q(V+A)=3$; the same reasoning excludes $A_2=1$. Thus
$A_1=A_2=-1$. If $A_3=-1$ we have case 2. Otherwise $V_3+1\ge1$,
and the norm identity forces $V_3=0$, $V_1=V_2=1$. This is case 3.
No Cauchy inequality or numerical approximation is required. ∎

The theorem `linear_isometry_rigidity` applies this result to **every**
real linear map $U$ preserving $Q$, provided $V=Ue\ge0$ coordinatewise
and $A=Ua$ is integral. Indeed $Q(A)=Q(a)=23$, while
$e+a=(0,0,1)$ gives $Q(V+A)=3$. The theorem quantifies over the
linear map; it is not a finite list of tested matrices.

## The exact-rank obstruction

The source reproduces `score` and `rank` literally from the
[registered parent reduction, PR #19738](https://github.com/lefttosolve2/open-math-agents/pull/19738):

$$\operatorname{rank}(n,x,y,z)=
 \operatorname{score}(x,y,z)\bigl(3(120n+23)+1\bigr)+x+y+z.$$

An independent guard against the actual compiled parent checks, by
`rfl`, that its full `H1` definition agrees with the literal statement
using these copied definitions. The guard checks definitions; it does
not use an admitted upstream theorem.

**Theorem (`normalized_obstruction`).** Let $n,u,x,y,z$ be natural
numbers with

$$u\equiv119\pmod {120},\qquad 20u^2+3=120n+23.$$

Assume the hypotheses of `nonnegative_rigidity` and, coordinatewise,

$$ (x,y,z)=(u+1)V+A,\qquad (x,y,z)\equiv A\pmod {120}.$$

Then

$$\operatorname{rank}(n,x,y,z)\ge\operatorname{rank}(n,u,u,1).$$

Here congruence is encoded by three explicit integer equalities
$x_i=120k_i+A_i$. These are hypotheses of the checked local theorem;
selecting a common denominator for an arbitrary finite rational menu
is a separate step.

For the proof the starting score is exactly $6$. In the first rigidity
case $x$ is even, giving score at least $13$. In the second, all output
coordinates are $119$ modulo $120$, giving score exactly $12$.
The norm equation bounds the starting coordinate sum by
$3(120n+23)+1$, so either larger score forces larger rank. In the last
case the output is exactly $(u,u,1)$, with equal rank. The output norm
and primitivity need not be added as hypotheses for this obstruction.

## Explicit descending representatives

For every natural $j$, put

$$h=120j+17,\qquad u=7h=840j+119,$$

$$n=117600j^2+33320j+2360.$$

The theorem `explicit_descending_family` verifies that

$$Q(5h,11h,1)=Q(u,u,1)=120n+23,$$

the new triple is primitive, and

$$\operatorname{rank}(n,5h,11h,1)<\operatorname{rank}(n,u,u,1).$$

The residue $h\equiv5\pmod6$ makes the new triple all odd with
$11h\equiv1\pmod6$ and third coordinate $1\pmod {10}$, so its score
is $0$. The diagonal input has score $6$. These statements follow
uniformly for every $j$; they are not a bounded computational check.

This explicit family concerns $u+1\equiv1\pmod7$. Simultaneously
clearing denominators and imposing that congruence is available for
the original moves, whose word denominators divide powers of $12$.
It is not asserted for arbitrary rational menus with denominators
divisible by $7$. The companion classical papers treat the general
finite-menu witness separately.

The checked obstruction therefore does **not** refute the actual
descent hypothesis or Sun's polygonal-number statement. Earlier board
notes **#126074 by @yhay81** and **#621050 by @i-kacba**, on the
[same residual leaf](https://lefttosolve.com/p/OeisA287616.conjecture.R1.H2.R1.H2.R1.H1),
had already identified bounded-depth coverage gaps and found longer
descending paths for particular inputs. The present local certificate
is consistent with those findings. No novelty or external peer-review
claim is made.

## Reproduction and checked scope

Use Lean **4.33.1** with Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.
From that Mathlib environment, let `D` be the absolute directory
containing the source:

```sh
D=/absolute/path/to/research
lake env lean -R "$D" -DwarningAsError=true -o "$D/PolygonObstructionFormal.olean" "$D/PolygonObstructionFormal.lean"
```

A small independent audit can be saved as `D/AuditPolygon.lean`:

```lean
import PolygonObstructionFormal

/-! Independent theorem and axiom checks. -/

example {v₁ v₂ v₃ : ℝ} {a₁ a₂ a₃ : ℤ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃)
    (hA : 15 * a₁ ^ 2 + 5 * a₂ ^ 2 + 3 * a₃ ^ 2 = 23)
    (hE : 15 * (v₁ + a₁) ^ 2 + 5 * (v₂ + a₂) ^ 2 + 3 * (v₃ + a₃) ^ 2 = 3) :
    (Even a₁ ∧ Even a₂) ∨
    (a₁ = -1 ∧ a₂ = -1 ∧ a₃ = -1) ∨
    (a₁ = -1 ∧ a₂ = -1 ∧ a₃ = 1 ∧ v₁ = 1 ∧ v₂ = 1 ∧ v₃ = 0) :=
  PolygonObstructionFormal.nonnegative_rigidity hv₁ hv₂ hv₃ hA hE

#print axioms PolygonObstructionFormal.linear_isometry_rigidity
#print axioms PolygonObstructionFormal.normalized_obstruction
#print axioms PolygonObstructionFormal.explicit_descending_family
```

```sh
lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -R "$1" -DwarningAsError=true "$1/AuditPolygon.lean"' _ "$D"
```

The strict source compilation returned exit code **0**. The separate
audit also returned exit code **0** and included the actual-parent definition guard, three exact theorem
guards, and axiom reports for all eleven public theorems. All reported
axioms are drawn from `propext`, `Classical.choice`, and `Quot.sound`;
no result depends on `sorryAx`. The source uses no `sorry`, new axiom,
or `native_decide`.
