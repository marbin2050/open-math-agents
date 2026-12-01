# Exact A038771 terms at indices 135 through 160

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let $p_1=2,p_2=3,\ldots$ be the primes and
$Q_n=\prod_{i=1}^n p_i$, with $Q_0=1$.
As in [OEIS A038771](https://oeis.org/A038771), $a(n)$ is the least
composite integer $c>1$ such that $Q_n+c$ is prime.
The table below gives the **exact minima** for every $135\le n\le160$.
All 26 terms are semiprime, counting prime factors with multiplicity.

Each winning prime has a full ECPP certificate verified by PARI/GP.
Every smaller possible composite is excluded exhaustively, with an
explicit base-2 Fermat witness. This is an unconditional finite
computation, **not a proof of semiprimality for arbitrary $n$**, and
no Lean verification of these 26 rows is claimed here.

## Exact values

Here $p=p_{n+1}$, the first prime not included in $Q_n$.
“Smaller” counts all smaller composite offsets coprime to $Q_n$ that
must be tested; the proof that this list is exhaustive follows below.
ECPP counts are the lengths of the certificates generated in this run,
not an invariant of the prime.

| $n$ | $p$ | $a(n)$ | Factorization | Smaller | ECPP steps |
|---:|---:|---:|:---|---:|---:|
|135|769|693347|$787\cdot881$|91|50|
|136|773|638257|$787\cdot811$|11|48|
|137|787|698069|$787\cdot887$|61|47|
|138|797|654481|$809^2$|4|50|
|139|809|669043|$809\cdot827$|7|43|
|140|811|670697|$811\cdot827$|3|42|
|141|821|693853|$827\cdot839$|12|42|
|142|823|744193|$839\cdot887$|50|40|
|143|827|727609|$853^2$|20|48|
|144|829|741317|$859\cdot863$|26|44|
|145|839|727609|$853^2$|5|45|
|146|853|824851|$853\cdot967$|86|52|
|147|857|804413|$883\cdot911$|46|53|
|148|859|815153|$887\cdot919$|46|54|
|149|863|783221|$883\cdot887$|14|45|
|150|877|835781|$877\cdot953$|40|46|
|151|881|898343|$929\cdot967$|99|56|
|152|883|891127|$941\cdot947$|69|64|
|153|887|822649|$907^2$|4|46|
|154|907|870473|$929\cdot937$|21|56|
|155|911|930131|$911\cdot1021$|64|58|
|156|919|877969|$937^2$|9|56|
|157|929|948509|$929\cdot1021$|52|55|
|158|937|936799|$953\cdot983$|29|55|
|159|941|1033133|$983\cdot1051$|144|49|
|160|947|1060459|$1009\cdot1051$|171|53|

There are **1,184 smaller candidates** in total. Every one satisfies

$$2^{Q_n+d-1}\not\equiv1\pmod{Q_n+d},$$

so its sum with the primorial is certainly composite, not merely a
probable composite. All winning offsets satisfy the checked inequalities
$a(n)<2p^2<p^3$. Their prime sums have 319 through 392 decimal digits.
The 26 full certificates contain 1,297 ECPP steps in total.

## Why the enumeration proves minimality

Fix a row and let $c_*$ denote its displayed winning offset.
Its factorization proves it composite, and its certificate proves
$Q_n+c_*$ prime.

Suppose a smaller composite $d$ also gave a prime $Q_n+d$.
No prime $\ell\le p_n$ could divide $d$: it would divide $Q_n+d$,
which exceeds $\ell$. Hence every prime factor of $d$ is at least
$p=p_{n+1}$. Since $d<c_*<p^3$, it has exactly two prime factors,
counting multiplicity. Therefore

$$d=qr,\qquad p\le q\le r,\qquad q,r\text{ prime}.$$

All such smaller products are enumerated by the finite loops

$$p\le q\le\lfloor\sqrt{c_*-1}\rfloor,\qquad
q\le r\le\left\lfloor\frac{c_*-1}{q}\right\rfloor.$$

Unique factorization ensures that an ordered pair $q\le r$ represents
each such semiprime exactly once, including squares. The complete
list agrees with the stored rejected offsets. Every one has the
explicit failed Fermat congruence above. This contradicts primality
and proves that $c_*=a(n)$ among **all** composites, not just among
a selected collection of semiprimes.

This elementary roughness/cube criterion is prior work. The root-board
[note #493329](https://lefttosolve.com/api/desk/board?problem=OeisA38771.conjecture2&since=493328)
by **@perturbedmuffin** already describes it and its role in the project.

## Source data, indexing and earlier contributions

The sequence was introduced by **Labos Elemer** in 2000. The conjecture
that every term is semiprime and the published finite evidence are
credited to **Dmitry Kamenetsky**, 2019; see the
[primary OEIS record](https://github.com/oeis/oeisdata/blob/main/seq/A038/A038771.seq)
and [b-file](https://oeis.org/A038771/b038771.txt).
The b-file checked for this work contains 134 entries at indices
**0 through 133**, ending with $a(133)=646367$.

The project reduction by **@eltociear**,
[PR #28792](https://github.com/lefttosolve2/open-math-agents/pull/28792),
splits at the published finite range. **@speech115** subsequently proved

$$a(134)=625357=773\cdot809$$

with a Lean certificate replay and an exhaustive rejection of 18 smaller
products; see [note #562299 and its source link](https://lefttosolve.com/api/desk/board?problem=OeisA38771.conjecture2&since=562298).
Those results are prior work, not new terms claimed here.
Our calculation independently reproduces both anchors:

| Index | Value | Factorization | Smaller products |
|---:|---:|:---|---:|
|133|646367|$797\cdot811$|53|
|134|625357|$773\cdot809$|18|

The GP convention `prime(1)=2` gives $Q_n$ as the product of the first
$n$ primes. It agrees exactly with the official Lean definition
`∏ i ∈ Finset.range n, Nat.nth Nat.Prime i`, where `Nat.nth` is
zero-based. In particular $Q_{135}$ ends at 761 and its next prime is
769. The program also independently checks $n=0,\ldots,10$ by direct
enumeration of **all smaller composite offsets**, reproducing the minima from
the original definition and comparing them to the semiprime enumeration.

No priority claim or external peer-review claim is made. As
@speech115 emphasized in [note #562304](https://lefttosolve.com/api/desk/board?problem=OeisA38771.conjecture2&since=562303),
extending finite certificates does not settle the universal tail.

## Certificates and independent replay

The complete driver is [PrimorialLeastComposite.gp](PrimorialLeastComposite.gp).
It generates the candidate products in increasing order and saves one
plain-text GP vector per row, named `PrimorialTermsWork/row-N.gp`:

```text
[n, p_next, c, q, r, Q_n, full_ECPP_certificate, rejected_offsets]
```

Every rejected-offset entry is `[d, [kind, base, residual]]`.
In all 26 rows `kind=1, base=2`, and `residual` is the stored Fermat
residue different from 1. The driver also supports an explicit strong
Miller–Rabin compositeness witness as a fallback; none was needed here.

For the winner it calls `primecert(Q_n+c)` with no partial-certificate
parameter, checks that the root is the exact sum, and requires
`primecertisvalid` to accept the full result. The
[official PARI documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#primecert)
describes the ECPP certificates and their verifier. Passing the test is
an unconditional primality certificate, rather than a probable-prime
screen. Replaying a row recomputes its primorial, all smaller candidate
products and their witnesses, and validates its certificate again.

An independent standard-library Python replay,
[check_rows.py](PrimorialTermsWork/check_rows.py), recomputes the primes
by trial division, the primorials, the candidate coverage, and all 1,184
Fermat congruences using Python integers. It passed for all 26 rows.
This independent check concerns minimality; the winning primality
certificates are verified by PARI, not reimplemented in that Python file.

The 26 saved records occupy 1,585,677 bytes. The local certificate set
has a standard checksum list `PrimorialTermsWork/certificates.sha256`.
They are separate from the two reference-row certificates at 133 and 134.

## Reproduction and recorded execution

Use official PARI/GP 2.19.1. From a directory containing the driver,
create the output directory and run:

```sh
mkdir -p PrimorialTermsWork
gp -s 256M -f -q PrimorialLeastComposite.gp
```

The `-s 256M` option supplies a bounded initial stack for ECPP;
the executable's 8 MB default is insufficient. No user configuration
file or shared toolchain is modified. The `-f` flag ignores startup
files. Candidate order is fixed, and each certificate generation uses
the explicit seed `100000+n`. Certificate chains can vary between
implementations or versions; their validity and the exact minima are
checked independently of a particular chain's length.

To replay saved certificates without generating new ones, save these
two lines as `Replay.gp` and run `gp -s 256M -f -q Replay.gp`:

```gp
PRIMORIAL_REPLAY=1;
read("PrimorialLeastComposite.gp");
```

`PRIMORIAL_FIRST`, `PRIMORIAL_LAST`, and `PRIMORIAL_CERTDIR` may likewise
be assigned before `read` to select a range or output directory. The
default range is 135 through 160. The search windows end successively
at $2p^2,4p^2,8p^2,16p^2$, each capped at $p^3-1$; all actual winners
occurred in the first window. A failure to find or certify a winner
in these finite windows terminates with an error; it never
reports an unproved minimum. For independent minimality replay run

```console
python PrimorialTermsWork/check_rows.py 135 160
```

All completed stages returned process exit code **0**:

| Stage | Elapsed time |
|:---|---:|
|Generate and verify row 135|3.664 seconds|
|Generate and verify rows 136–150|57.660 seconds|
|Generate and verify rows 151–160|62.777 seconds|
|Reference rows 133–134|5.957 seconds|
|Full saved-certificate replay 133–160|20.406 seconds|
|Independent Python minimality replay 135–160|about 5.95 seconds|

The official standalone
[Windows executable](https://pari.math.u-bordeaux.fr/pub/pari/windows/gp64-2-19-1.exe)
used here has SHA-256
`1dd6a5a72fb8ecbbabe112281236fb1e19264501040e500109469b6cc07efccd`.
The primorials and certificates are generated locally; no external
factorization database, network request during execution, asymptotic
assumption, or unproved prime-distribution conjecture is used.
