# Counting distinct products of two triangular numbers

Let \(T_i=i(i+1)/2\), and, for real \(x\ge1\), put
\[
D(x)=\#\{T_iT_j\le x: i,j\ge1\},
\]
where each **value** is counted once. All logarithms below are natural unless a base is displayed. We prove
\[
\boxed{D(x)=\tfrac12\sqrt{x}\log x
          +O\!\left(\sqrt{x}\log\log x\right)}
\qquad(x\longrightarrow\infty).
\tag{1}
\]
Including \(T_0=0\) adds exactly one to this count.

The [OEIS A085780 entry](https://oeis.org/A085780/internal) records Charles R. Greathouse IV's July 11, 2024 conjecture: “There are about sqrt(x)*log(x) terms up to x.” The earlier [project board note #462911, by @ThomasMWWalker](https://lefttosolve.com/api/desk/board?problem=oeis-a085780&since=462910), already observed the unordered-pair upper bound with leading factor at most \(1/2\). [Candidate statement PR #120380](https://github.com/lefttosolve2/open-math-agents/pull/120380) counts distinct natural-number values, includes zero, and asks for eventual lower and upper positive constant multiples of \(\sqrt{x}\log x\). Formula (1) implies that precise statement. This note makes no priority or upstream acceptance claim.

## 1. Counting representations

Choose one orientation, \(1\le i\le j\). Define
\[
I=I(x)=\left\lfloor
       \frac{\sqrt{1+8\sqrt{x}}-1}{2}
       \right\rfloor,
\qquad
J_i=\left\lfloor\frac{\sqrt{1+8x/T_i}-1}{2}\right\rfloor.
\]
Thus \(I\) is the largest integer with \(T_I\le\sqrt{x}\), and every admissible pair has \(i\le I\). For an integer \(1\le H\le I\), let \(P_H(x)\) be the number of pairs with \(i\le H\). Every such row is nonempty, and
\[
P_H(x)=\sum_{i=1}^H(J_i-i+1)
      =\sum_{i=1}^H
        \left(\sqrt{\frac{2x}{T_i}}-i+O(1)\right).
\tag{2}
\]
The error is uniform: for \(s_i=\sqrt{2x/T_i}\),
\[
s_i-\tfrac32\le J_i\le s_i.
\]
Indeed the unfloored inverse is
\(\sqrt{s_i^2+1/4}-1/2\), between \(s_i-1/2\) and \(s_i\).

Since
\[
\sqrt{\frac{2x}{T_i}}=\frac{2\sqrt{x}}{\sqrt{i(i+1)}},
\qquad
\frac1{i+1}\le\frac1{\sqrt{i(i+1)}}\le\frac1i,
\]
the harmonic-sum bounds give the useful explicit estimates
\[
2\sqrt{x}\bigl(\log(H+2)-1\bigr)-\frac{H(H+2)}2
\ \le P_H(x)\le\
2\sqrt{x}(1+\log H).
\tag{3}
\]
Also \(\sum_{i\le H}1/\sqrt{i(i+1)}=\log H+O(1)\), so (2) gives
\[
P_H(x)=2\sqrt{x}\log H+O(\sqrt{x}+H^2).
\tag{4}
\]

For the unrestricted representation count use \(H=I\). Since
\(I\le\sqrt2\,x^{1/4}\), every distinct value has a representation counted here and
\[
D(x)\le P_I(x)
\le \tfrac12\sqrt{x}\log x+(2+\log2)\sqrt{x}.
\tag{5}
\]
It remains to bound repetitions among sufficiently small rows.

## 2. An elementary conic spacing bound

Fix distinct rows \(1\le i<k\le H\), and set \(A=T_i<B=T_k\). A collision
\[
T_iT_j=T_kT_\ell
\]
gives positive integers \(U=2j+1,\ V=2\ell+1\) satisfying
\[
AU^2-BV^2=A-B.
\tag{6}
\]
We may discard the parity and row restrictions when bounding their number.

For any real \(Y\ge1\), restrict to \(Y\le V<2Y\). Write
\(s=\sqrt{B/A}\) and \(r=U/V\). Equation (6) implies
\[
0<s-r
=\frac{B-A}{AV^2(s+r)}
\le\frac{B-A}{\sqrt{AB}\,Y^2}.
\tag{7}
\]
Thus all slopes lie in an interval of that length. Distinct positive solutions have distinct slopes: if \(U/V=U'/V'=r\), then
\((Ar^2-B)V^2=A-B\ne0\) forces \(V=V'\), and then \(U=U'\).
Moreover, distinct slopes satisfy
\[
\left|\frac UV-\frac{U'}{V'}\right|
=\frac{|UV'-U'V|}{VV'}
>\frac1{4Y^2},
\tag{8}
\]
because the nonzero numerator is an integer and \(V,V'<2Y\). Ordering these slopes and comparing total span with successive gaps proves that the number of solutions in the block is at most
\[
1+\frac{4(B-A)}{\sqrt{AB}}
\le1+4\sqrt{\frac BA}
\le1+\frac{8k}{i}.
\tag{9}
\]
The last step uses
\(\sqrt{k(k+1)/(i(i+1))}\le(k+1)/i\le2k/i\).
No Pell-equation parametrization or irrationality assumption is needed.

For a collision whose product is at most \(x\),
\[
V=2\ell+1\le2\sqrt{2x/B}+1\le4\sqrt{x}.
\]
Consequently the dyadic blocks \([2^r,2^{r+1})\) needed to cover \(V\) number at most
\[
L(x)=1+\left\lfloor\log_2(4\sqrt{x})\right\rfloor.
\]
For each pair of rows the number of collisions is therefore at most
\(L(x)(1+8k/i)\).

## 3. Removing multiplicities

Within one row all products are distinct. Let \(C_H(x)\) count unordered pairs of distinct representations in the first \(H\) rows having the same value. Summing (9) gives
\[
\begin{aligned}
C_H(x)
&\le L(x)\sum_{1\le i<k\le H}(1+8k/i)\\
&\le9L(x)H^2(1+\log H)\\
&=O\!\left(H^2\log(2H)\log(2x)\right).
\end{aligned}
\tag{10}
\]
For the middle inequality use
\(\sum_{i=1}^{k-1}1/i\le1+\log H\) and
\(\sum_{k=2}^H k\le H(H+1)/2\).

If a value has \(r\ge1\) representations, its excess multiplicity is
\(r-1\le\binom r2\). Summing over values, the number of distinct values represented in these rows is at least \(P_H(x)-C_H(x)\). In particular, (3) and (10) give the fully explicit lower bound
\[
\begin{aligned}
D(x)\ge{}&
2\sqrt{x}\bigl(\log(H+2)-1\bigr)-\frac{H(H+2)}2\\
&-9L(x)H^2(1+\log H),
\qquad 1\le H\le I(x).
\end{aligned}
\tag{11}
\]
This inequality and (5) are valid before making any asymptotic choice.

For sufficiently large \(x\), choose
\[
H=\left\lfloor\frac{x^{1/4}}{(\log x)^2}\right\rfloor.
\]
Then \(1\le H\le I(x)\),
\[
\log H=\tfrac14\log x-2\log\log x+O(1),
\qquad
C_H(x)=O\!\left(\frac{\sqrt{x}}{(\log x)^2}\right).
\]
Equations (4) and (10) now yield
\[
D(x)\ge
\tfrac12\sqrt{x}\log x
-4\sqrt{x}\log\log x-O(\sqrt{x}).
\tag{12}
\]
Together with (5), this proves (1). In particular,
\[
\frac{D(x)}{\sqrt{x}\log x}\longrightarrow\frac12,
\]
and the zero-inclusive count in PR #120380 has the same limit and the requested positive constant-factor bounds.

## Formalization scope

The [companion Lean proof](../proofs/oeis-a085780.lean) proves the **constant-factor growth claim in the pending project statement**. Specifically, for every natural `x ≥ 2^36`, it establishes

`sqrt(x) * log(x) / 100000 ≤ D(x) + 1 ≤ 5 * sqrt(x) * log(x)`.

Here `D(x) + 1` is the zero-inclusive count in the pending project statement. The proof counts dyadic rectangles, bounds collisions by conic spacing, deletes repeated representations, and interpolates between sample points. Formula (1), with its sharp leading constant and error term, remains the classical mathematical result proved above; that sharper formula is not asserted by the Lean theorem.

The proof's sole import is `OMAStatements.S_oeis_a085780`, using the unchanged pending project statement from [PR #120380](https://github.com/lefttosolve2/open-math-agents/pull/120380): head `b2f02bc1575d412abd5b3cfa71f507499fbf09f6`, statement blob `6015f2aa238ac6d0fc97009c3700526ce061d928`. Reproduction requires this exact pending project statement staged as `OMAStatements/S_oeis_a085780.lean` and built on the Lake search path; it is a prerequisite to upstream integration.

With pinned **Lean 4.33.1** and that prerequisite available, run:

```text
lake env lean -DwarningAsError=true proofs/oeis-a085780.lean
```

The local direct compilation exited zero with warnings treated as errors. A separate audit-only copy also exited zero with an independently written expected type using fully rooted references to the pending project statement's count, followed by `#print axioms OMA.solution`. The reported dependencies were exactly `propext`, `Classical.choice`, and `Quot.sound`; the admitted pending project statement `main` is used only to obtain the target type, never as a proof term. Diagnostics are excluded from the distributed proof. The project's unchanged checker returned `accepted` locally with that exact pending project statement installed. The pending project statement remains under upstream review.

Related literature includes [Victor Y. Wang and Max Wenqiang Xu, *Paucity phenomena for polynomial products*, Bull. Lond. Math. Soc. 56 (2024), 2718--2726](https://arxiv.org/abs/2211.02908). Their theorem counts equal products of polynomial values in equal-sided boxes `[N]^(2k)`, and applies to `P(u) = u(u+1)`. The present argument treats the unequal ranges arising from a product-height cutoff and supplies its own uniform collision bound. No priority claim is made.
