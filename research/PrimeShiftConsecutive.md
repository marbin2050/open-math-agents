# First successful indices that give consecutive ordinary primes

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Put $d_j=2^j+j$ for $j\ge1$. For an input $n$, call an index
$1\le j<n$ successful when $n+d_j$ is prime. The first such index is
[OEIS A231725](https://oeis.org/A231725), with value zero when there is
no successful index.

The following is a classical application of Sun's residue theorem and
the Banks–Freiberg–Turnage-Butterbaugh theorem. It does not assert that
every input has a successful index, and it makes no density claim.

## Theorem and quantifier order

**Theorem.** For every $m\ge2$ and $q\ge1$ there is a positive integer
$C=C(m,q)$ with the following property. For every integer residue $a$
modulo $q$ and every $J\ge1$, there are fixed indices

$$J\le j_1<\cdots<j_m<J+C$$

such that, for infinitely many positive integers $n\equiv a\pmod q$,
the first $m$ ordinary primes strictly greater than $n$ are exactly

$$n+d_{j_1},\ldots,n+d_{j_m}.$$

These $j_1,\ldots,j_m$ are also the first $m$ successful indices for
that input, with $j_m<n$.

Thus $C$ is independent of both $J$ and $a$. The indices can depend
on $m,q,J,a$, but are fixed before the infinite set of inputs is
selected. The residue $a$ need not be coprime to $q$.

One possible constant is

$$L=\operatorname{rad}(q\,k!),\qquad
P=L\varphi(L),\qquad C=kP,$$

where $\operatorname{rad}$ is the product of the distinct prime
divisors and $k\ge\max\{m,2,k_m\}$. Here $k_m$ is any threshold in
the published theorem recalled below. No numerical optimization of
this constant is intended.

## Published input

Sun's [Theorem 1.1, *On $a^n+bn$ modulo $m$](https://arxiv.org/pdf/1312.1166#page=1)
implies that $j+2^j$, for $1\le j\le L^2$, attains every residue
modulo $L$.

Banks, Freiberg and Turnage-Butterbaugh,
[*Consecutive primes in tuples*, Theorem 1, p. 262](https://www.impan.pl/shop/publication/transaction/download/product/83188#page=2),
prove the following consequence of Maynard–Tao: for $k\ge k_m$,
an admissible tuple of distinct integer shifts $b_1,\ldots,b_k$ and
an integer $g>0$ coprime to their product have an $m$-element subset
for which the values $gN+b_i$ are consecutive primes for infinitely
many positive $N$.

A tuple of shifts is admissible if no prime divides the product
$\prod_i(X+b_i)$ for every integer $X$. All hypotheses will be
verified explicitly below. The CRT suppression of unwanted offsets
is already carried out on the entire positive prefix
$\{1,\ldots,b_k\}\setminus\{b_1,\ldots,b_k\}$ in §2 of the same
paper, p. 263. We apply that existing full-prefix mechanism here.

## Proof

### A block of compatible candidate indices

Fix $m,q$, choose $k,L,P,C$ as above, and then fix $a,J$.
Since $k\ge2$, the squarefree integer $L$ is even. For every prime
$p\mid L$, both $p\mid P$ and, for odd $p$, $p-1\mid P$:
indeed $\varphi(L)=\prod_{p\mid L}(p-1)$.

For odd $p\mid L$, Fermat's theorem therefore gives
$d_{j+P}\equiv d_j\pmod p$. Modulo $2$ the same assertion holds
for every $j\ge1$, because $2^j$ is even and $P$ is even. By CRT,

$$d_{j+P}\equiv d_j\pmod L\qquad(j\ge1).$$

Sun's theorem supplies an index with
$d_j\equiv1-a\pmod L$. Periodicity supplies a full positive index
class modulo $P$ with that property. Every interval of $P$
consecutive positive indices contains one member of this class.
Consequently one can choose

$$J\le t_1<t_2<\cdots<t_k<J+kP$$

in this single class, with successive differences exactly $P$.
Write $D_i=d_{t_i}$. These are distinct increasing positive integers,
and

$$D_i\equiv1-a\pmod L.$$

In particular $\gcd(a+D_i,q)=1$. Also the monic tuple
$\{X+D_i:1\le i\le k\}$ is admissible. For a prime $p\le k$,
all the $D_i$ have the same residue modulo $p$, so only one residue
of $X$ is forbidden. For $p>k$ there are at most $k<p$ forbidden
residues. Translation of every shift by the same integer preserves
this admissibility.

### Suppress every other positive offset

Put $H=D_k$ and

$$\mathcal S=\{1,2,\ldots,H\}\setminus\{D_1,\ldots,D_k\}.$$

For each $t\in\mathcal S$, choose a different prime
$\rho_t>q+2H$. The finite CRT system

$$n\equiv a\pmod q,\qquad
n\equiv-t\pmod{\rho_t}\quad(t\in\mathcal S)$$

has a solution $r$ modulo

$$G=q\prod_{t\in\mathcal S}\rho_t.$$

Take $0\le r<G$ and write $n=GN+r$. Each $n+t$ with
$t\in\mathcal S$ is composite once $N$ is sufficiently large:
it is divisible by $\rho_t$ and eventually exceeds that prime.
This forces compositeness even for offsets preceding $D_1$.

For every candidate $D_i$, we have
$\gcd(G,r+D_i)=1$. If $p\mid q$, then
$r+D_i\equiv a+D_i\equiv1\pmod p$. For a newly introduced
$\rho_t$,

$$r+D_i\equiv D_i-t\not\equiv0\pmod{\rho_t},$$

because $D_i\ne t$ and $|D_i-t|<\rho_t$.

Now use the published theorem with

$$g=G,\qquad b_i=r+D_i.$$

The $b_i$ are distinct integers, their monic tuple is admissible by
translation of the tuple above, and $G$ is positive and coprime to
their product. Thus infinitely many $N$ give at least $m$ primes among
$GN+r+D_1,\ldots,GN+r+D_k$. Equivalently, one could use the
fixed-linear-form Maynard–Tao statement on p. 261 of that paper:
the forms $GX+r+D_i$ are primitive and admissible, have positive
common slope, and their pairwise determinants are the nonzero
integers $G(D_j-D_i)$.

### Select the first primes, not an interior string

For these sufficiently large inputs, every prime in $(n,n+H]$ is
among the candidates, and there are at least $m$ of them. Therefore
the first $m$ ordinary primes greater than $n$ occur at an
$m$-element subset of the fixed candidate indices.

There are only finitely many such subsets. One subset
$j_1<\cdots<j_m$ is the subset of first primes for infinitely many
inputs. This pigeonhole step is necessary: the subset directly
provided by the published theorem could otherwise be an interior
string of the available primes.

Finally $d_{j+1}-d_j=2^j+1>0$. Hence ordinary-prime order agrees
with successful-index order up to $j_m$. All candidate indices are
fixed, so we may discard finitely many inputs to ensure $n>t_k$.
The official restriction $j<n$ then holds, and no earlier successful
index is missed, including indices below $J$. All these inputs
satisfy $n\equiv a\pmod q$. This proves the theorem. ∎

## Consecutive prime gaps in the resulting strings

The construction also permits the first-prime strings to have
successive gaps $g_1,\ldots,g_{m-1}$ satisfying

$$g_i>g_1+\cdots+g_{i-1}\qquad(2\le i\le m-1).$$

Indeed $P\ge2$, so the selected indices are at least two apart.
For $j\ge1$,

$$d_{j+2}-2d_j=2^{j+1}+2-j>0.$$

Writing $E_i=d_{j_i}$, we get $E_{i+1}>2E_i$. Thus
$g_i=E_{i+1}-E_i>E_i$, whereas the sum of the preceding gaps is
$E_i-E_1<E_i$. The assertion is vacuous for $m=2$.
The same superincreasing-gap inequality is stated explicitly after
Corollary 2 in the Banks–Freiberg–Turnage-Butterbaugh paper, p. 263.
This is its specialization to the first successful A231725 indices,
not a new general prime-gap result.

The bound $C$ concerns **index width**. The prime offsets can be as
large as $2^{J+C}+J+C$, and no prime-interval bound independent of
$J$ is asserted.

## Relation to the existing project work

The focused public-board check on 2026-12-01 found the root note
[#842926 by @perturbedmuffin](https://lefttosolve.com/api/desk/board?problem=oeis-a231725&since=842925),
which discusses a heuristic and single-prime residue frequencies.
The child board already records our separate first-index density,
cofinal occurrence, multiple-hit, and prime-period results:

- [PrimeShiftFirstIndex.md](PrimeShiftFirstIndex.md): first-index
  asymptotics and positive lower densities on the logarithmic scale.
- [PrimeShiftOccurrences.md](PrimeShiftOccurrences.md): a
  kernel-checked Dirichlet construction for each exact positive
  first index, arbitrarily far out.
- [PrimeShiftMultipleHits.md](PrimeShiftMultipleHits.md): three
  separated first hits on a positive proportion of inputs.
- [PrimeShiftPeriod.md](PrimeShiftPeriod.md): kernel-checked exact
  short-period counts for every odd prime modulus.

The theorem here is an application of the cited published analytic
results. The specific conclusion concerns the shifts $d_j$, their
first-ordinary-prime and fixed-index conditions, every prescribed
starting index and progression, and an index width independent of
$J,a$. Neither full-prefix suppression nor the superincreasing-gap
phenomenon originates here. No claim of priority over the literature is made. It is a
written classical proof, **not a Lean formalization**, and supplies
neither a positive density for these consecutive-prime patterns nor a
solution of the universal-in-$n$ residual `oeis-a231725.R1.H2`.
