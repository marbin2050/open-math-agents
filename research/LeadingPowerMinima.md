# Certified minima for matching leading digits of powers of two and five

For $n\ge1$, let $a(n)$ be the least positive exponent $k$ for which
$2^k$ and $5^k$ both have at least $n$ decimal digits and their first $n$
digits agree. This is [OEIS A088995](https://oeis.org/A088995).

The companion [LeadingPowerMinima.py](LeadingPowerMinima.py) certifies
minimality, rather than only testing proposed exponents as matching hits.
It uses Python 3.8+ and the standard library only. Its inputs are the
published [b-file](https://oeis.org/A088995/b088995.txt), attributed by
OEIS to Zhao Hui Du. The retrieved snapshot has exactly **1000 rows**,
indexed $1,\ldots,1000$, and 505,959 bytes, with SHA256

```text
fc9075f7930bc4588417b8edaa6e5b4130d64da8c939f121801f6e5c236107e8
```

The [OEIS source record](https://github.com/oeis/oeisdata/blob/main/seq/A088/A088995.seq)
also identifies the table's extent. Prior project work by **@speech115**
gave the exact decimal-cell bridge and existence, and
[note #545999](https://lefttosolve.com/api/desk/board?problem=oeis-a088995&since=545998)
reported hit checks at $n=1,\ldots,20,50,100,500,1000$, with exhaustive
minimality checks only for $n=1,\ldots,4$. The present certificate extends
minimality checking to the whole retrieved table. See also
[LeadingPowerPrefixes.md](LeadingPowerPrefixes.md) for the prior bridge
and separate analytic deductions.

These are reproducible numerical certificates, not Lean formalizations
or a proof of the conjecture
$\log(a(n)/10^n)=O(\log\log n)$. No priority or external peer-review claim
is made. The independent computation here was prepared for @marbin2050
with Codex assistance; the published table remains credited to its authors.

## The exact target interval

Put $\alpha=\log_{10}2$ and $f=\{k\alpha\}$. This fractional part is
nonzero: $2^k=10^m$ is impossible for positive $k$, by the prime factor 5.
The fractional logarithm of $5^k$ is therefore $1-f$.
The exact smallest admissible exponent for the digit-length condition is

$$k_0=\max\bigl(1,\operatorname{bitlength}(10^{n-1}-1)\bigr).$$

Indeed this is the least positive $k$ with $2^k\ge10^{n-1}$, and
$5^k\ge2^k$ supplies the other length condition.

For $k\ge k_0$ the two normalized $n$-digit blocks are the integer parts of

$$X=10^{n-1+f},\qquad Y=10^{n-f},\qquad XY=N=10^{2n-1}.$$

If the integer parts agree at $d$, then $d^2\le N<(d+1)^2$, hence
$d=\lfloor\sqrt N\rfloor$. The program computes this integer with `isqrt`
and checks the exact inequalities $d^2<N<(d+1)^2$.
With $r=\sqrt N$ and $\varepsilon=f-1/2$, the two conditions are exactly

$$
|\varepsilon|\le A=\log_{10}(r/d),\qquad
|\varepsilon|<B=\log_{10}((d+1)/r).
$$

Writing $w=\min(A,B)>0$, distance strictly less than $w$ suffices for a
hit, and distance at most $w$ is necessary. We retain this distinction
between closed lower and open upper decimal faces throughout.

## Rigorous rational enclosures

At precision $p$, Python specifies that
[`Decimal.ln`](https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln)
is correctly rounded with `ROUND_HALF_EVEN`. The predecessor and successor
of its result at that precision enclose the exact logarithm. All subsequent
divisions and subtractions round outward, using `ROUND_FLOOR` for lower
bounds and `ROUND_CEILING` for upper bounds. Positive denominators preserve
the required inequalities.

The program encloses $\alpha$ once, at precision
$2\max(n)+160$. For each length it constructs integers $S,a,E$ such that

$$S=10^{2n+120},\qquad a/S\le\alpha\le(a+E)/S.$$

It separately obtains rational $0<w_-\le w\le w_+$ using

$$
A=n-\tfrac12-\frac{\log d}{\log10},\qquad
B=\frac{\log(d+1)}{\log10}-n+\tfrac12.
$$

Initial width precision is $n+80$ significant decimal digits; if the
positive lower bound is unresolved it increases to $2n+200$, and fails
explicitly if that is still insufficient. Every finite decimal bound is
converted to its exact integer numerator and denominator. Thus all
subsequent counting and acceptance inequalities use integers only.

For a proposed upper exponent $K$, let

$$R=\lceil S w_+\rceil+KE,\qquad L=S/2-R,\quad U=S/2+R.$$

The program checks $0<R<S/2$. For every $k\le K$, the circle distance
between $\{k\alpha\}$ and $(ak\bmod S)/S$ is at most $KE/S$.
Consequently every actual hit with $k_0\le k<K$ must satisfy

$$L\le ak\bmod S\le U.\tag{1}$$

Conversely, the strict integer test

$$|aK\bmod S-S/2|+KE<S w_-\tag{2}$$

proves that $K$ really is a matching exponent. The rational denominator
of $w_-$ is multiplied across in the implementation.

## Counting every earlier candidate

Define the finite floor sum

$$F(t,m,c,b)=\sum_{i=0}^{t-1}\left\lfloor\frac{ci+b}{m}\right\rfloor.$$

For $0\le L\le U<S$, the indicator of $L\le ak\bmod S\le U$ is

$$
\left\lfloor\frac{ak+S-L}{S}\right\rfloor-
\left\lfloor\frac{ak+S-U-1}{S}\right\rfloor.
$$

Hence the **exact** number of earlier outer-window residues in
$k_0\le k<K$ is the difference of two Euclidean floor sums:

$$
F(K-k_0,S,a,ak_0+S-L)
-F(K-k_0,S,a,ak_0+S-U-1).\tag{3}
$$

No exponent in this interval is enumerated by (3). To evaluate $F$, first
remove the quotients of $c$ and $b$ by $m$, adding respectively
$\lfloor c/m\rfloor t(t-1)/2$ and $\lfloor b/m\rfloor t$.
With $0\le c,b<m$, return zero if $ct+b<m$; otherwise, lattice-point
counting gives the reciprocal identity

$$
F(t,m,c,b)=F\bigl(\lfloor(ct+b)/m\rfloor,c,m,(ct+b)\bmod m\bigr).
$$

The new modulus is $c<m$, so the process terminates. The case $c=0$
returns before any division by zero. These transformations prove the
floor-sum routine and therefore (3).

There is a genuine boundary exception: at $n=2,k=5$, $2^5=32$ and
$5^5=3125$ have prefixes 32 and 31. This exponent lies exactly on the
excluded upper face, so no increase of precision can make the closed
outer interval discard it. If (3) is nonzero, the program enumerates only
its short candidates $k_0\le k<\min(K,4n)$, checks them literally with
integer powers, and requires their number to equal (3). Thus every
earlier outer candidate is either absent or individually excluded.
An unresolved long candidate causes failure, rather than a minimality
claim. In the complete table run the only such short candidate is
$n=2,k=5$; all other raw earlier outer counts are zero.

Together (2), (3), and these literal exclusions prove minimality of each
accepted $K$, including all digit-length and endpoint conventions.

## Computing an additional minimum

The program does not need a proposed exponent for lengths beyond the table.
Convergents of the rational grid $a/S$, and mediants of adjacent convergents,
supply a candidate upper exponent satisfying (2). They are used only to
find an upper bound: OEIS explicitly warns that taking half a convergent
denominator as the minimum fails already at $n=6$.

Within the resulting fixed outer window, an elementary Euclidean descent
finds the first modular hit. Its basic reduction is as follows. To seek
the least $x\ge0$ with
$L\le(cx+b)\bmod m\le U$, first test $x=0$. Reflection replaces a slope
$c>m/2$ by $m-c$, reflecting the residue interval too; if the reflected
interval includes the isolated residue zero, its linear congruence is
solved separately by a gcd and modular inverse.

For $0<c\le m/2$ and $x=0$ outside the interval, let $j_0=0$ if $b<L$
and $j_0=1$ otherwise, and $B=mj_0+L-b>0$. At level $j=j_0+t$ the first
possible integer is $x=\lceil(mj+L-b)/c\rceil$. It is acceptable exactly
when

$$(-mt-B)\bmod c\le U-L.$$

This is the same problem with modulus $c\le m/2$. The map back to $x$
is increasing, so the first successful level gives the first hit. An
explicit stack records these transformations, avoiding recursion limits.
Finally, the candidate is certified afresh by (2) and the separate
floor-sum count (3).

## Reproduction and checks

From the directory containing the script:

```sh
python LeadingPowerMinima.py
```

The default verifies all 1000 published entries and computes lengths
1001 and 2000 independently. To use an already downloaded unchanged b-file:

```sh
python LeadingPowerMinima.py --bfile b088995.txt
```

The snapshot SHA256 is checked before use. For a short run:

```sh
python -O LeadingPowerMinima.py --limit 20 --extra 21 50
```

Before certification the script compares 1500 floor sums and interval
counts with direct loops, compares 5000 modular first hits with direct
searches over a full period, and literally reproduces the minima for
$n=1,2,3,4$: $5,98,1068,1068$. The random seed is fixed. Every check uses
an explicit exception, so Python optimization cannot disable it.

The complete default run returned **exit code 0 in 75.263 seconds**,
including all self-checks, the 1000 published minima, and both additional
lengths. All earlier raw outer counts were zero except the explicitly
excluded n=2,k=5 boundary. A repeat calculation of both additional lengths
also succeeded, and their hashes agreed with an independently implemented
2D lattice algorithm.

| Length | Result | Decimal digits | Euclidean descent steps | Earlier outer count |
|---:|---|---:|---:|---:|
| 1..1000 | Every published table entry certified minimal | Varies | Not needed | 0, except n=2 as explained |
| 1001 | a(1001)=a(1000) | 1001 | 2146 | 0 |
| 2000 | Value below | 2001 | 4213 | 0 |

SHA256 of the ASCII decimal digits, without a newline:

```text
n=1001 01c897e1f8299e935ada384a524a5676db2d72a1761167d8203efaba476d1465
n=2000 340e810cfff9d922ebb8db2c4b1e5da1308d72c426b40592c6c245ecdde9eaaa
```

The independently computed value beyond the retrieved table is

```text
a(2000)=142299358359338266363097754771763221843121512372833899948433127302615351765823557649148587118267011741396644740950818694236627521328422169845342608816336820401082154646279530223617608002192184739373561726873299466251000546164476075207112238980105745912477666566283835209067042847857877070493826912778472213898883059783859249894391978448118453674240381108095451001511972208899253087367919046385826222801435739621601863912035190590265347084257090558344558796385883049977344889497561776471483800403151254773180952011735417196375437999008811323644744105550153072194939140551037614949562319737886851942663438169370011220407708315928805956869775343451485337849720924111322818500547884926568451567592625073699695289542744914335779438120933288739830333686295973648401288121953271173964080014939618282446167946096988529750346064212163838139586813712042386738632914084039781676973844552454587572157087550467319103743320710515969610884320743937048624551246949019001967879571440671112606636229142569586242562907215449790988792223434279193068433313536741263223403110347193822948801534115081114572035044978976707316065158212478140203851305758125282997355605254790593917792783673560465419051977904804105862125715818677396531055048207794864372876206765201022757203091615751453353848342754653885426402539416737763845453022319673517979740668715017891870284090990020499834668837947329550208578676080423439155403553634524892547828592228106211453469489854427404133619635305809681738937220077276266098374101990797704162266063230296762687452293124671906453828880234395976758209113377016264197735041808882601548079661197337239182604871280953084920728461058206710930145887421673609003481484325174928275817704565601381351600991059254430364866203604055963062973506872558485397619821449046743806679263757403000095948291294640247163373694946104840717061610694746129010411681272815096455947545753770082193056327345273164542983340292543458220792545661890331832268927017443001760651968834779616571433861197641677233565872687823339502
```

The length 1001 adds a certified index even though its value repeats the
last published term. The length 2000 gives a distinct additional value.
These descriptions concern the retrieved table; no claim is made that
these values have never previously been computed elsewhere.

The short optimized command above also returned exit code 0. As a
negative check, supplying the nonminimal matching exponent k=1068 for
n=2 was rejected because earlier outer candidates remained unresolved.
There are no disabled-assert dependencies and no claim that this finite
verification settles the asymptotic conjecture. Timings depend on the machine.

