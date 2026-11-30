# Finite-scale sieves and the distribution of OEIS A228518

Contribution by GitHub account **marbin2050**, with assistance from Codex.

This note gives a classical fixed-scale upper bound, a consequence for the first empty scale, a small independently checked Lean family, and a reproducible finite search. It does **not** settle the proposed list of all zero terms. The analytic sieve argument and the full finite search are not formalized in Lean. No claim of novelty or external peer review is made.

## Definition, indexing and prior contributions

Let

$$
\mathcal F=\{p^{2^k}:p\text{ prime},\ k\in\mathbb Z_{\ge0}\}.
$$

For a positive integer $n$, define $a(n)$ as the least integer $r\ge2$ such that the **open** interval $(rn,r(n+1))$ contains no element of $\mathcal F$, and put $a(n)=0$ when there is no such $r$. Exponent $k=0$ includes the ordinary primes. This is [OEIS A228518](https://oeis.org/A228518), introduced by Vladimir Shevelev and Peter J. C. Moses in 2013, using [A050376](https://oeis.org/A050376). Its conjectured zero set is

$$
\mathcal Z=\{1,2,3,4,5,6,9,12,14,24,56\}.
$$

OEIS already states that the positive direction, $n\in\mathcal Z\Rightarrow a(n)=0$, is proved. The project reduction [PR #56810](https://github.com/lefttosolve2/open-math-agents/pull/56810) by **ellisjr** proves the case $n=1$ and extracts the necessary conditions at scales $2,3,4$. The present fixed-$R$ argument extends that finite-scale viewpoint using a standard classical sieve. Earlier project computation [note #461822](https://lefttosolve.com/api/desk/board?problem=oeis-a228518.R1.H2&since=461821) tested through one million. These existing contributions are not attributed to this note.

## Fixed-scale theorem

For fixed $R\ge2$ and integer $X\ge2$, write

$$
S_R(X)=\#\{1\le n\le X:\mathcal F\cap(rn,r(n+1))\ne\varnothing
                  \text{ for every }2\le r\le R\}.
$$

**Theorem.** For each fixed $R\ge2$,

$$
S_R(X)\ll_R\frac{X}{(\log X)^{R-1}}.
$$

Consequently, for every fixed real $A>0$,

$$
\#\{1\le n\le X:a(n)=0\}\ll_A\frac{X}{(\log X)^A}.
$$

Also,

$$
\begin{aligned}
\#\{1\le n\le X:a(n)=3\}
   &=\pi(2X+1)-1+O\!\left(\frac{X}{\log^2 X}\right)
     \sim\frac{2X}{\log X},\\
\#\{1\le n\le X:a(n)=2\}
   &=X-\frac{2X}{\log X}+o\!\left(\frac{X}{\log X}\right).
\end{aligned}
$$

In particular, $a(n)=2$ has natural density one, and $a(n)=3$ occurs infinitely often.

**Proof.** Every member $p^{2^k}$ with $k\ge1$ is a square. For a fixed scale $r$, the intervals $(rn,r(n+1))$ have disjoint interiors as $n$ varies. A square in such an interval with $n\le X$ is at most $R(X+1)$ and belongs to at most one of these intervals. Thus the number of integers $n\le X$ for which **any** tested interval contains a nonlinear Fermi term is at most

$$
(R-1)\lfloor\sqrt{R(X+1)}\rfloor=O_R(\sqrt X).
$$

For every remaining survivor, every required witness is an ordinary prime. Choose one witness at each scale. This gives one of finitely many tuples

$$
L_r(n)=rn+j_r,\qquad 1\le j_r\le r-1,\qquad 2\le r\le R.
$$

If $\gcd(r,j_r)>1$, its value divides $L_r(n)$ properly for every $n\ge1$, so that tuple gives no prime-valued solution. We may therefore assume all the forms are primitive.

Distinct forms are non-proportional: equality $rj_s=sj_r$, together with the two coprimality conditions, would imply both $r\mid s$ and $s\mid r$, hence $r=s$. In particular the integer

$$
D=\left(\prod_{r=2}^R r\right)
  \prod_{2\le r<s\le R}(rj_s-sj_r)
$$

is nonzero. Put $k=R-1$ and let $\nu(p)$ count the residues $u\pmod p$ for which $\prod_r L_r(u)=0\pmod p$. Then $\nu(p)\le k$ for every prime $p$, and $\nu(p)=k$ when $p\nmid D$.

If $\nu(p)=p$ for some prime, any simultaneous prime-valued solution must have $L_r(n)=p$ for at least one $r$. Each such equation has at most one solution, so this tuple contributes only finitely many $n$. Otherwise $\nu(p)<p$ for every prime. The excluded residue classes then satisfy the hypotheses of the Selberg interval upper bound, [Tao, *254A, Notes 4: Some sieve theory*, Theorem 32](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/): the number of excluded classes is $k$ outside a fixed finite set of primes, and is always smaller than $p$. Its singular series is finite, since the factors outside that finite set are $1+O_k(p^{-2})$.

Apply that theorem with sieve primes $p\le\sqrt X$. A prime-valued tuple with $n>\sqrt X$ avoids every excluded residue: indeed $L_r(n)>\sqrt X$, so it cannot equal such a prime divisor. The smaller $n$ cost $O(\sqrt X)$. This proves $O_R(X/\log^{R-1}X)$ for each tuple. Sum over the finitely many tuples and restore the square exception. Because $\sqrt X=O_R(X/\log^{R-1}X)$ for each **fixed** $R$, the asserted bound follows.

Every zero survives every fixed $R$; choosing an integer $R-1\ge A$ gives the zero-count estimate. No uniformity in growing $R$ is asserted.

At scale two the only possible integer is $2n+1$. Its prime instances number exactly $\pi(2X+1)-1$; the subtraction removes the prime $2$. Additional instances from nonlinear Fermi terms number $O(\sqrt X)$. Hence

$$
S_2(X)=\pi(2X+1)-1+O(\sqrt X).
$$

The scale-three survivors satisfy $S_3(X)=O(X/\log^2X)$. The identities

$$
\#\{n\le X:a(n)=3\}=S_2(X)-S_3(X),\qquad
\#\{n\le X:a(n)=2\}=X-S_2(X)
$$

finish the proof using the prime number theorem. For example, the explicit two-sided estimates in [Dusart's 1998 thesis, Theorem 1.10](https://www.unilim.fr/pages_perso/pierre.dusart/Documents/T1998_01.pdf#page=37) imply $\pi(x)\sim x/\log x$. $\square$

This theorem gives arbitrarily strong **fixed logarithmic** bounds for possible zero terms, not their finiteness. It supplies no cutoff beyond which the eleven-value conjecture is proved. No prime-tuple lower-bound conjecture is used.

## A checked infinite family at scale three

Suppose $t\ge0$ and $200t+103$ is prime. Set $n=100t+51$. The scale-two interval contains its middle integer $2n+1=200t+103$.

At scale three the only two interior integers are

$$
3n+1=300t+154,\qquad 3n+2=300t+155.
$$

The first is composite, being divisible by $2$ and greater than $2$, and is $2\pmod4$, so it is not a square. The second is composite, being divisible by $5$ and greater than $5$, and is $5\pmod{25}$, again impossible for a square. Every Fermi term is either prime or square. Therefore $a(100t+51)=3$.

Since $\gcd(103,200)=1$, Dirichlet's theorem gives arbitrarily large primes $200t+103$. This proves an explicit unbounded subfamily with $n\equiv51\pmod{100}$, independently of the sieve argument.

The self-contained [FermiScaleCertificate.lean](FermiScaleCertificate.lean), importing only `Mathlib`, proves:

- `fermi_prime_or_square`;
- `progression_firstEmpty_three`;
- `arbitrarily_large_firstEmpty_three`: for every $N$ there is $n>N$, $n\bmod100=51$, with `firstEmpty n = 3`;
- exact examples $n=51,251,551,651$.

The file defines `firstEmpty` with the same least-scale/zero convention as above. It is a standalone certificate, not an assertion of definitional equality with an imported project sequence. The pinned Lean run with warnings as errors exited **0**. All seven requested `#print axioms` audits use only subsets of `propext`, `Classical.choice`, `Quot.sound`; none contains `sorryAx` or `native_decide`. The infinitude theorem uses Mathlib's proved Dirichlet theorem, `Nat.forall_exists_prime_gt_and_modEq`. The analytic theorem above is not claimed to be Lean-verified.

## Reproducing the already-known positive direction

For $n\in\mathcal Z$ and $x=nr>3275$, [Dusart's thesis, Theorem 1.9, pp. 35–36](https://www.unilim.fr/pages_perso/pierre.dusart/Documents/T1998_01.pdf#page=36) supplies a prime $x<p\le x+x/(2\log^2x)$. Here $2\log^2x>56\ge n$, so $p<x+r$. Thus this prime is strictly inside the required interval. One may check the inequality without rounded logarithms: $e<3$ gives $e^7<2187<3275$, so $\log3275>7$.

The scanner below checks all **9070** pairs with $n\in\mathcal Z$, $r\ge2$, $nr<3275$, by independent trial division. Its only prime-free intervals are

$$
(n,r,q)=(4,2,9),(6,4,25),(12,2,25),(12,4,49),
(24,2,49),(24,5,121),(56,3,169),
$$

where the displayed $q$ is a prime square strictly in the interval. At the boundary $nr=3275$, the prime $3299$ is inside both relevant intervals ($n=1,5$). This avoids any dependency on reading the theorem's threshold as strict or inclusive. Together these facts reproduce the positive implication already recorded by OEIS. They do not prove its difficult converse.

## Reproducible finite search

Run the sibling file [FermiScaleScan.py](FermiScaleScan.py), for example from this directory:

```sh
python -m pip install numpy sympy
python FermiScaleScan.py 100000000 --max-scale 48 --oeis
python FermiScaleScan.py 1000000000 --max-scale 48 --chunk 250000 --oeis
```

The program sieves odd primes through approximately $4N$, enumerates every nonlinear Fermi power through $R(N+1)$ by repeated squaring, and eliminates an integer only after finding an empty interval. At later scales it examines every primitive prime-candidate offset and all nonlinear powers, without floating-point arithmetic. Larger prime candidates use SymPy's `isprime`. The program enforces candidates $<2^{63}$, within its [documented deterministic range $<2^{64}$](https://docs.sympy.org/latest/modules/ntheory.html#sympy.ntheory.primetest.isprime).

The first 10,000 cases are independently recomputed by trial division and exact repeated square roots; with `--oeis` they are also compared with the [OEIS b-file](https://oeis.org/A228518/b228518.txt). A zero in this comparison means survival through the **tested** scales, not a computational proof about every scale. It also reproduces the 9070-pair classical finite table above.

Completed runs used Python 3.13.9, NumPy 2.2.6 and SymPy 1.14.0. For $N=500000$, $R=48$, only $\mathcal Z$ survives, and the maximum first-empty scale is 16. A separate $N=10000000$, $R=24$ run agrees exactly with an independently implemented all-Fermi-successor sieve supplied by the project team.

At $N=100000000$, $R=48$, the run exited **0**, took about 7.5 seconds on the local machine, and again left exactly $\mathcal Z$. The exact counts of first-empty scales are:

| $r$ | $\#\{n\le10^8:a(n)=r\}$ | Largest such $n$ |
|---:|---:|---:|
| 2 | 88,919,369 | 100,000,000 |
| 3 | 9,487,925 | 99,999,995 |
| 4 | 1,360,911 | 99,999,974 |
| 5 | 174,689 | 99,999,395 |
| 6 | 44,541 | 99,999,494 |
| 7 | 9,395 | 99,989,589 |
| 8 | 2,144 | 99,988,994 |
| 9 | 648 | 99,597,960 |
| 10 | 262 | 99,959,585 |
| 11 | 49 | 93,647,195 |
| 12 | 33 | 99,400,070 |
| 13 | 7 | 89,240,975 |
| 14 | 8 | 97,948,760 |
| 15 | 3 | 24,635,415 |
| 16 | 5 | 13,078,899 |

There were no first-empty scales from 17 through 48. Every integer outside $\mathcal Z$ up to $10^8$ therefore has an empty interval already at a scale at most 16. The run made 120,465 late deterministic primality calls; its trial-division and 10,000-row OEIS checks passed. This is an executable finite result, not a kernel-checked enumeration.

The larger run at $N=1000000000$, $R=48$, also completed with actual exit **0**, in about 67.2 seconds. It left exactly the same eleven survivors. Its full nonzero first-empty counts, including the new worst scale, are:

| $r$ | $\#\{n\le10^9:a(n)=r\}$ | Largest such $n$ |
|---:|---:|---:|
| 2 | 901,773,015 | 1,000,000,000 |
| 3 | 85,701,220 | 999,999,986 |
| 4 | 10,904,994 | 999,999,824 |
| 5 | 1,263,804 | 999,996,333 |
| 6 | 286,915 | 999,997,634 |
| 7 | 54,507 | 999,908,499 |
| 8 | 11,077 | 999,977,979 |
| 9 | 3,000 | 999,329,546 |
| 10 | 1,092 | 996,172,095 |
| 11 | 209 | 999,319,959 |
| 12 | 96 | 979,955,019 |
| 13 | 27 | 955,117,233 |
| 14 | 19 | 928,759,623 |
| 15 | 5 | 990,632,096 |
| 16 | 7 | 340,656,965 |
| 17 | 1 | 565,746,819 |
| 20 | 1 | 729,359,894 |

There were no first-empty scales 18, 19 or 21 through 48. These counts sum to $10^9-11$. Thus every positive integer $n\le10^9$ outside $\mathcal Z$ has an empty interval at some scale $r\le20$. There were 818,435 late deterministic primality calls; again the first 10,000 cases matched both the independent trial-division algorithm and the OEIS b-file. The two extreme values $a(565746819)=17$ and $a(729359894)=20$ were additionally rechecked across every earlier scale using only trial division and exact square roots, with no SymPy or sieve lookup in that cross-check.

The only source change made after the billion run began was the additional explicit $nr=3275$ boundary assertion in the tiny known-positive check; that final check was separately executed successfully. The search algorithm and its reported counts were unchanged.

## Remaining question

The unproved direction remains: for **every** positive integer outside $\mathcal Z$, must some scale be empty? The density estimate, explicit infinite family and bounded computation provide different partial results and do not imply that universal statement.
