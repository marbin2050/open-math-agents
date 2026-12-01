# A contiguous certified extension of A088995 through length 2000

This follow-up supplies [LeadingPowerExtension.txt](LeadingPowerExtension.txt):
1000 consecutive pairs $n,a(n)$ for $1001\le n\le2000$.
Here $a(n)$ is the least positive exponent $k$ for which $2^k$ and $5^k$
both have at least $n$ decimal digits and their first $n$ digits agree.

The retrieved official [OEIS A088995 b-file](https://oeis.org/A088995/b088995.txt)
contains lengths **1 through 1000**. Its table is credited by
[the OEIS source record](https://github.com/oeis/oeisdata/blob/main/seq/A088/A088995.seq)
to **Zhao Hui Du**. The first 1000 entries are existing OEIS data, whose
minimality was checked in the preceding
[certificate report](LeadingPowerMinima.md). Rows 1001 through 2000 here
are a separate project extension, not a claim that the official b-file
already contains them. Repeated values are retained: in particular,
$a(1001)=a(1000)$, so new indices need not give distinct new values.

This extension was prepared for @marbin2050 with Codex assistance. No
priority claim is made for computing these values. The previous report
credits @speech115 for the earlier decimal-cell bridge and existence work.

## Independent generation and verification

A separate exact two-dimensional lattice algorithm generated the candidate
table. Every entry is then checked independently by the unchanged
[LeadingPowerMinima.py](LeadingPowerMinima.py), using rigorous logarithm
enclosures and two Euclidean floor sums to count **all** earlier possible
exponents. The candidate generator is not needed to reproduce this
verification.

The frozen checker's SHA256 is

```text
87a8eb22936e42d7392172489ddd862079b800f069630be80f5273b211866f1a
```

For each supplied $n,K$, the checker uses the exact integer
$d=\lfloor\sqrt{10^{2n-1}}\rfloor$. It bounds the symmetric logarithmic
window around fractional part $1/2$, and proves that $K$ lies strictly
inside an inner window. With

$$k_0=\max\bigl(1,\operatorname{bitlength}(10^{n-1}-1)\bigr),$$

it also counts the residues of a rigorously enclosed rational grid over
the whole interval $k_0\le k<K$ in an expanded closed outer window.
The grid expansion accounts for logarithm error at every such $k$.
A zero count excludes every earlier exponent meeting the digit-length
condition. The inner-window test proves that $K$ itself is an actual hit.
The [preceding report](LeadingPowerMinima.md) proves the counting formula
and records the endpoint conventions and correctly rounded `Decimal.ln`
bounds. Its short boundary exception at $n=2,k=5$ lies outside this
extension's range.

**Complete verification passed:** all 1000 rows have a strict inner hit
and **zero earlier outer-window residues**. The full row pass, including
construction of the logarithm enclosure, took **811.732 seconds** (about
13.5 minutes) on the test machine and returned **exit code 0**. The frozen
checker's direct floor-sum, residue-count, modular-minimum, and literal
small-case self-checks also passed before the row pass. Runtime depends
on the machine; the larger lengths dominate the cost.

Only after the last row passed was the validated table written. Its bytes
and SHA256 agree exactly with the independently generated input table.
Thus the lattice-generated minima and the separate floor-sum certificates
agree for every index in this extension.

## Exact input and reproduction

The extension file preserves the generated candidate bytes unchanged.
It has 1000 nonempty rows, exactly the indices 1001 through 2000, and
1,507,018 bytes. Its SHA256 is

```text
b01c70bf0e92daea4516bb109df3922b7eb2b9967bae078b081e7df07483bd61
```

Put the frozen checker and extension table in the same directory. With
Python 3.8+ and no third-party packages, run this script from that directory:

```python
from pathlib import Path
import hashlib, runpy

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

source = Path("LeadingPowerMinima.py").read_bytes()
raw = Path("LeadingPowerExtension.txt").read_bytes()
require(hashlib.sha256(source).hexdigest() ==
        "87a8eb22936e42d7392172489ddd862079b800f069630be80f5273b211866f1a", "Checker changed")
require(hashlib.sha256(raw).hexdigest() ==
        "b01c70bf0e92daea4516bb109df3922b7eb2b9967bae078b081e7df07483bd61", "Table changed")
rows = [tuple(map(int, line.split())) for line in raw.decode("ascii").splitlines() if line.strip()]
require([n for n, k in rows] == list(range(1001, 2001)) and
        all(k > 0 for n, k in rows), "Incorrect range")
checker = runpy.run_path("LeadingPowerMinima.py")
checker["self_check"]({1: 5, 2: 98, 3: 1068, 4: 1068})
alpha = checker["alpha_bounds"](4160)
for n, k in rows:
    early = checker["certify"](n, k, checker["grid"](n, alpha))
    require(not early, "Unexpected short outer candidate")
    if n % 100 == 0:
        print("Certified through n=", n, flush=True)
print("All 1000 entries certified minimal; every earlier outer count is zero.")
```

The import does not invoke the checker's command-line interface, download
the old b-file, or search for new candidates. It calls its frozen arithmetic
functions directly. Explicit exceptions remain active under `python -O`.
The checks are project computations, not an external peer review or a Lean
formalization. The asymptotic conjecture
$\log(a(n)/10^n)=O(\log\log n)$ remains unresolved by this finite extension.
