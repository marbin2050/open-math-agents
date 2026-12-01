# A354516: an exact exclusion through one trillion

Contributed by GitHub account **marbin2050**, with assistance from Codex.

**Finite result.** For every integer $1\le k\le10^{12}$, the equation

$$m-\operatorname{gpf}(m)=k,\qquad m\ge2,$$

has at most four solutions. In particular, **if the fifth first-occurrence
term exists**, then $a(5)>10^{12}$. With the OEIS convention, this says
$a(5)=-1$ or $a(5)>10^{12}$; it does not establish existence, determine
$a(5)$, or prove unboundedness of the solution counts.

The result is an exact exhaustive integer computation, not a Lean theorem.
It is reproducible with the standard-library C++17 program
[GreatestFactorFive.cpp](GreatestFactorFive.cpp). The independent
standard-library Python check is [GreatestFactorFive.py](GreatestFactorFive.py).
No probable-prime test or external factorization database is used.

## Sources and prior work

[OEIS A354516](https://oeis.org/A354516)
([primary repository record](https://github.com/oeis/oeisdata/blob/main/seq/A354/A354516.seq)),
introduced by **Jianing Song** in August 2022, defines the least positive
$k$ with exactly $n$ solutions, or $-1$ if none exists. The record checked
for this work lists only

$$a(0),\ldots,a(4)=1,2,6,483,1660577.$$

The related [A354512](https://oeis.org/A354512)
([primary record](https://github.com/oeis/oeisdata/blob/main/seq/A354/A354512.seq))
asks whether the counts are unbounded. Both records give the useful
prime-divisor formulation. The project's merged
[R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a354516.R1.lean)
by **@dogaozden** uses that formulation; it is credited as prior work,
not a discovery of this computation. No priority claim or external
peer-review claim is made here.

## 1. Exact prime-divisor formulation

If $k>0$ and $p=\operatorname{gpf}(m)$, then $m=k+p$ and $p\mid k$.
Conversely, a prime $p\mid k$ gives a solution $m=k+p$ exactly when

$$\operatorname{gpf}(k+p)=p
\quad\Longleftrightarrow\quad k/p+1\text{ has no prime factor exceeding }p.
\tag{1}$$

Indeed $k+p=p(k/p+1)$, so the factor $p$ itself guarantees that the greatest
prime factor is exactly $p$ when all factors of the quotient are at most
$p$. Distinct primes give distinct $m$. Call such a prime **acceptable**.
The number of solutions is therefore the number of acceptable prime
divisors of $k$.

Suppose $k\le X$ has at least five acceptable primes, and let $p$ be the
least one. There are four distinct acceptable primes larger than $p$,
all dividing $k/p$. Consequently

$$p^5<k\le X.\tag{2}$$

Put $s=k/p+1$. Then $s$ is $p$-smooth and
$s\le\lfloor X/p\rfloor+1$. Thus it is enough to enumerate, for every
possible $p$, all these smooth numbers and test the prime factors of
$s-1$ larger than $p$.

The enumeration does not assume that $k$ is squarefree, that $p$ is its
least prime factor, or that its other prime factors are acceptable.
Small ineligible prime factors and arbitrary prime powers are retained.
This is necessary because squarefreeness of first occurrences is itself
one of the conjectures in A354516.

## 2. Enumeration and safe exclusions

For a fixed $p$, write $2=q_1<\cdots<q_r=p$ for all primes at most $p$.
The recursive enumerator chooses the exponent of each $q_i$ exactly once.
It therefore visits every number

$$s=\prod_{i=1}^r q_i^{b_i}\le\lfloor X/p\rfloor+1,\qquad b_i\ge0,$$

with no repetitions. Products are bounded by division before multiplication,
so the supported 64-bit range does not overflow.

Let $p_1,p_2,p_3,p_4$ be the next four primes after $p$.
If $s-1<p_1p_2p_3p_4$, then it cannot have four distinct prime factors
larger than $p$. This also discards $p$ entirely when
$pp_1p_2p_3p_4>X$.

Otherwise strip from $s-1$ all prime powers with prime at most $p$.
Trial-factor the remainder. If $b$ distinct larger primes have been found
and every remaining prime factor is at least $q$, then the existence of
$4-b$ further distinct factors requires

$$q^{4-b}\le\text{remaining quotient}.\tag{3}$$

Failing this inequality is a safe early rejection. It does not declare
the remaining quotient prime. All retained factorizations use trial
division and the usual exact square-root stopping condition.

For each retained prime factor $q>p$, test (1) by trial division of
$k/q+1$ by primes at most $q$. If four or more pass, the program prints
a `WITNESS` line and independently recounts **all** acceptable prime
divisors of $k$. The trillion-bound run printed no such line.

The program can update its best exact-five candidate to reduce later
search bounds. No such update occurred in the reported run. A printed
`minimum=0` is a sentinel for no exact-target witness, not a value of
the OEIS sequence; absence of **any** `WITNESS` line additionally verifies
that no larger solution count was encountered.

For $X=10^{12}$, (2) permits only primes $p\le251$, since

$$251^5=996250626251<10^{12}<1121154893057=257^5.$$

The last two possibilities 241 and 251 are excluded before enumeration:

$$\begin{aligned}
241\cdot251\cdot257\cdot263\cdot269&=1099846091689>10^{12},\\
251\cdot257\cdot263\cdot269\cdot271&=1236756393559>10^{12}.
\end{aligned}$$

Thus the 52 enumerated prime cases are precisely $2\le p\le239$.

## 3. Recorded exhaustive runs

Both runs below completed with process exit code **0**, printed `SUCCESS`,
and printed no `WITNESS` line:

| Inclusive bound $X$ | Largest enumerated $p$ | Result | Elapsed seconds |
|---:|---:|:---|---:|
|$10^{10}$|89|No $k$ with at least five solutions|0.79832|
|$10^{12}$|239|No $k$ with at least five solutions|128.184|

Selected deterministic counters from the trillion-bound run are below.
The executable prints a corresponding row for every enumerated $p$.
“Four-factor candidates” counts $s-1$ with at least four distinct prime
factors exceeding $p$, before the acceptability tests.

| $p$ | Smooth numbers enumerated | Four-factor candidates | Individual acceptability tests |
|---:|---:|---:|---:|
|2|39|12|60|
|17|135,589|5,168|20,937|
|53|2,855,981|13,931|55,751|
|97|8,925,043|6,447|25,788|
|149|17,093,685|1,064|4,256|
|191|23,483,270|97|388|
|239|30,063,852|0|0|

The sieve covers primes up to $\sqrt X$, with a few extra primes for
endpoint checks. At $X=10^{12}$ its bitset has about one million bits,
and its prime vector has 78,503 entries including the extra primes.
Smooth numbers are streamed by depth-first recursion, with no stored
smooth-number table. The calculation does not allocate memory
proportional to $X$.

## 4. Independent check from the original definition

The Python checker does not use (1) for its small-range enumeration.
It directly computes $\operatorname{gpf}(m)$ by an Eratosthenes-style
sieve and counts the gaps $m-\operatorname{gpf}(m)$.
For a positive gap $k$, $m$ is composite and
$\operatorname{gpf}(m)\le m/2$, so $m\le2k$. Hence enumeration through
$m=2N$ completely checks every positive gap $k\le N$.

At $N=1660577$, this independently recovers exactly the five first
occurrences $1,2,6,483,1660577$. It also invokes the C++ program on both
sides of each relevant endpoint:

| Target count | No occurrence through | First occurrence |
|---:|---:|---:|
|2|5|6|
|3|482|483|
|4|1660576|1660577|

All six tests passed. The independent Python check completed with exit
code 0 in 1.883 seconds on the author's machine. Timings vary.

The published four-solution example contains a factorization typo:

$$1660577=17\cdot23\cdot31\cdot137,$$

with **137**, rather than 127. The checker verifies this and the four
solution factorizations directly by trial division:

$$\begin{aligned}
1660577+17&=2\cdot13^2\cdot17^3,\\
1660577+23&=2^3\cdot5^2\cdot19^2\cdot23,\\
1660577+31&=2^6\cdot3^3\cdot31^2,\\
1660577+137&=2\cdot11\cdot19\cdot29\cdot137.
\end{aligned}$$

## 5. Portable reproduction

With a C++17 compiler and Python 3, from a directory containing the files:

```console
c++ -O3 -std=c++17 GreatestFactorFive.cpp -o GreatestFactorFive
python GreatestFactorFive.py --exe ./GreatestFactorFive
./GreatestFactorFive 10000000000
./GreatestFactorFive 1000000000000
```

On Windows, a Visual Studio Developer Command Prompt can instead build it
with `cl /O2 /std:c++17 /EHsc GreatestFactorFive.cpp` and use
`GreatestFactorFive.exe` as the executable name.

For a single checked command that performs the original-definition tests,
runs the trillion search, and requires both `minimum=0` and no `WITNESS`
line, use:

```console
python GreatestFactorFive.py --exe ./GreatestFactorFive --bound 1000000000000
```

The optional second executable argument changes the target count to 2,
3, or 4 for validation. The default target is 5. The documented maximum
supported limit is $10^{15}$, with arithmetic guards; support for that
input range does not mean that it has been searched exhaustively.
Explicit runtime checks are used instead of `assert`, so Python's
optimization flag does not disable the checks.

Only the completed full runs in the table establish bounds here.
The computation supplies neither a five-solution example nor an
unrestricted existence or unboundedness result. It does not settle any
of the three general first-occurrence conjectures of A354516.
