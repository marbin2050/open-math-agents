# A sharp 3-adic obstruction for the A056777 quartic-prime branch

Contributed by GitHub account **marbin2050**, with assistance from Codex.

This note concerns the specific remaining configuration in
`OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.H2`.
It does **not** close that child or the prime-quadruplet conjecture.
It proves a uniform congruence obstruction, determines its exact
local density, and explains why this 3-adic test cannot by itself
exclude every configuration.

## The existing cubic and what is already known

The parent reduction gives $m=p^4q$ and $n=m+12=abc$, where
$a,b,c$ are distinct odd primes and $p,q$ are distinct odd primes.
The simultaneous totient and divisor-sum jumps give

$$\begin{aligned}
2(a+b+c)&=L(p,q):=q(p^2+p+1)+2p^3+p^2+p+1,\\
2(ab+ac+bc)&=E(p,q):=q(2p^3+p^2+p+1)+2p^4+p^2+p-1,\\
abc&=Z(p,q):=p^4q+12.
\end{aligned} \tag{1}$$

Thus $a,b,c$ are the roots of

$$F_{p,q}(X)=X^3-\frac L2X^2+\frac E2X-Z. \tag{2}$$

This cubic is already in the project's reductions. The additional
inequalities and congruences there include $p>2q$, $p^2<q^3$,
$p\equiv3\pmod4$, $q\equiv3\pmod8$, and opposite nonzero
residues for $p,q$ modulo $3$.

PanPapag's [desk note 32693](https://lefttosolve.com/api/desk/board?problem=OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.H2&since=32692)
already shows from all three roots that
$p\equiv7\pmod9$ and hence $q\equiv2\pmod3$.
MBimrose's note 93754 and mjsechrest2's note 473090 on the same
board explain why discriminant positivity, a single root divisor,
and the local tests then available do not finish the problem.
Those observations are antecedents, not results newly claimed here.
The original arithmetic-function question and the semiprime and
prime-power results are in Choudhury and Wei,
[*Prime Quadruplets and Jump Conditions on Arithmetic Functions*](https://arxiv.org/html/2606.10331v4),
especially §§2--3. We use only (1) for the new obstruction.

## 1. A discriminant identity with a short reduction modulo 27

Write $\Delta(p,q)$ for the discriminant of (2) and set

$$\begin{aligned}
D(p,q):=16\Delta(p,q)
&=L^2E^2-8E^3-8L^3Z-432Z^2+72LEZ.
\end{aligned} \tag{3}$$

For three integral roots, the Vandermonde identity gives

$$D(p,q)=\bigl(4(a-b)(a-c)(b-c)\bigr)^2. \tag{4}$$

Now substitute

$$p=7+9P,\qquad q=2+3Q.$$

Coefficient expansion of (3) gives an integer polynomial
$H(P,Q)=D(7+9P,2+3Q)/9$ and the simple identity

$$H(P,Q)\equiv2P+Q^2+Q+1\pmod3. \tag{5}$$

The divisibility by $9$ here is coefficientwise in $\mathbb Z[P,Q]$,
not an inference from polynomial values over a finite field.
Equivalently the coefficientwise reduction of $D$ modulo $27$ is
$9(2P+Q^2+Q+1)$.
[JumpQuartic.py](JumpQuartic.py) independently verifies this using
ordinary polynomial addition and multiplication modulo $27$.
The functional identity over `ZMod 27` is also checked in
[JumpQuartic.lean](JumpQuartic.lean).

Since a square divisible by $9$ divided by $9$ is again a square,
(4),(5) give the following necessary condition for **every**
integer configuration (1), with no size bound:

$$\boxed{\begin{aligned}
p\equiv16\pmod{27}&\quad\Longrightarrow\quad q\not\equiv5\pmod9,\\
p\equiv25\pmod{27}&\quad\Longrightarrow\quad q\equiv5\pmod9.
\end{aligned}} \tag{6}$$

Indeed $Q^2+Q+1$ is $1,0,1$ for $Q=0,1,2$ modulo $3$;
a square modulo $3$ is $0$ or $1$. When $P=1$ the middle case
is forbidden; when $P=2$ only the middle case survives. The class
$P=0$, or $p\equiv7\pmod{27}$, imposes no extra restriction
on $q\equiv2\pmod3$ at this precision.

## 2. Exact counts at every 3-power modulus

**Theorem.** For $k\ge2$, consider parameter pairs modulo $3^k$
with $p\equiv7\pmod9$ and $q\equiv2\pmod3$.
The number for which (2) splits as a product of three monic linear
factors over $\mathbb Z/3^k\mathbb Z$ is

$$3^{k-1}s_{k-2},\qquad
s_r=\#\{x^2\bmod3^r:x\in\mathbb Z\}
=\begin{cases}
(3^{r+1}+5)/8,&r\text{ even},\\
(3^{r+1}+7)/8,&r\text{ odd}.
\end{cases} \tag{7}$$

Repeated roots are allowed in this local assertion, as they must be:
distinct integral primes can have equal residues modulo $3^k$.
The roots here are automatically units.

**Proof.** Modulo $3$, (2) is

$$F_{p,q}(X)=(X-1)^2(X-2).$$

The simple root $2$ lifts uniquely modulo each $3^k$ by the
elementary Hensel step: its derivative is a unit. Dividing by this
linear factor leaves a monic quadratic $g$. If $c$ is the lifted
root, then $g(c)$ is a unit, because modulo $3$ it is
$(2-1)^2=1$. The discriminant product identity is

$$\operatorname{disc}(F)=\operatorname{disc}(g)g(c)^2.$$

As $2$ and $g(c)$ are invertible, the quadratic formula shows
that $F$ splits modulo $3^k$ if and only if $D=16\operatorname{disc}(F)$
is a square modulo $3^k$. Both quadratic roots are then $1$ modulo
$3$, so all three roots are units. Since $D=9H$, this is equivalent
to $H$ being a square modulo $3^{k-2}$.

For fixed $Q$, (5) gives $\partial H/\partial P\equiv2\pmod3$,
and $H(P,Q)$ is a bijection modulo $3$. It is a bijection modulo
every $3^r$: once a solution to $H(P,Q)=v$ modulo $3^r$ is fixed,
the three lifts $P+3^rj$ change the next digit by
$jH_P(P,Q)$, so exactly one lift gives any prescribed next digit.

There are $3^{k-1}$ choices of $q$, and for each such choice there
are $s_{k-2}$ choices of $P$ modulo $3^{k-2}$ making $H$ a square.
These $P$ are exactly the allowed $p$ modulo $3^k$.
Finally, a nonzero square modulo $3^r$ has even valuation $2j<r$;
its remaining unit part occupies half of the unit residue classes
modulo $3^{r-2j}$. Hence

$$s_r=1+\sum_{j=0}^{\lfloor(r-1)/2\rfloor}3^{r-2j-1},$$

which gives (7), including $s_0=1$. ∎

The total number of parameter pairs before the splitting test is
$3^{2k-3}$. Its surviving proportion therefore tends to

$$\boxed{\displaystyle\lim_{k\to\infty}
\frac{3^{k-1}s_{k-2}}{3^{2k-3}}=\frac38.} \tag{8}$$

Thus the growing 3-adic test eliminates $5/8$ of the pairs that
already pass the known modulo-nine obstruction. Conversely its
positive limiting local measure proves that this test alone cannot
eliminate all candidate parameter classes. This is a local statement
about residue classes, not a density assertion for actual solutions
or a proof that any global integral-root configuration exists.

## 3. Exact reproduction and formal scope

Run the sibling program using Python's standard library:

```sh
python JumpQuartic.py
```

It checks the coefficient identity and independently enumerates
all complete root triples, after eliminating the third root by its
sum. The exact results are:

| $k$ | modulus | split parameter pairs | all parameter pairs |
|---:|---:|---:|---:|
| 2 | 9 | 3 | 3 |
| 3 | 27 | 18 | 27 |
| 4 | 81 | 108 | 243 |
| 5 | 243 | 891 | 2,187 |
| 6 | 729 | 7,533 | 19,683 |

At the first three precisions it additionally compares direct
splitting with an independent discriminant-square test. Every
count is checked against (7); explicit exceptions terminate the
program if a check fails, including when Python assertions are
disabled. The all-$k$ theorem follows from the proof in §2,
not extrapolation from this table.

The Lean file imports only `Mathlib`. Its public lemmas are the
universal discriminant identity, its modulo-27 specialization,
and (6) from the exact integer moment equations. The last theorem
requires neither primality nor positivity of $a,b,c$. It therefore
applies in particular to the registered branch once its existing
moment equations and modulo-nine restriction have been supplied.
The general Hensel bijection, all-$k$ count and limiting fraction
are proved in this manuscript, not asserted to be formalized.

The pinned environment is Lean 4.33.1 with Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib
checkout, check the source using

```sh
lake env lean -DwarningAsError=true /absolute/path/JumpQuartic.lean
```

Strict source compilation and a separate audit containing an exact copy
of the source both finished with exit code $0$. The audit also checked
the fully unfolded integer-moment signature. The three public lemmas
depend only on the standard axioms `propext`, `Classical.choice`,
`Quot.sound` (the first uses only `propext`, `Quot.sound`);
none depends on `sorryAx` or a native-evaluation axiom.

No proof or counterexample for the full child is claimed. In
particular the local roots in §2 need not be distinct rational
integers, prime, positive, or compatible with the archimedean
inequalities. No novelty or priority claim is made for discriminants,
Hensel lifting, or the pre-existing cubic and modulo-nine results.
