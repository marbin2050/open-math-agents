# A287616: the seven unique representations through one billion

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let a(n) count the ordered triples of nonnegative integers `(x,y,z)`
such that

```text
n=T(x)+P(y)+H(z),
T(x)=x(x+1)/2,  P(y)=y(3y+1)/2,  H(z)=z(5z+1)/2.
```

Also let a*(n) count those triples for which

```text
gcd(2x+1,6y+1,10z+1)=1.                                      (1)
```

**Verified finite result.** For every integer `0≤n≤1,000,000,000`,
both counts are positive, and

```text
a(n)=1  ⇔  a*(n)=1  ⇔  n∈{0,1,2,4,7,9,22}.                  (2)
```

Every other n in this inclusive range has at least two primitive
representations, hence at least two representations in the original
OEIS sense. More specifically, every `10001≤n≤1,000,000,000` has
two primitive representations with **different** heptagonal indices,
both in `0≤z≤55`. Distinct z are not required for the exact smaller
range.

This is finite computational evidence, not the infinite uniqueness
classification. It supplies primitive good triples for the actual
A287616 descent at every parameter in the stated range, but is not
a Lean or project-kernel certificate. The ineffective asymptotic
existence theorem does not provide a cutoff with which to combine
this check into an all-input proof.

## Prior coverage and attribution

[OEIS A287616](https://oeis.org/A287616) states the positivity and
seven-exception uniqueness conjectures. Its official
[b-file](https://oeis.org/A287616/b287616.txt), retrieved on
2026-12-01, gives the exact counts from n=0 through 10,000, with
`a(10000)=56`. We matched every one of its 10,001 rows.

Sun's [*Universal sums of three quadratic polynomials*,
arXiv:1502.03056v8, Appendix](https://arxiv.org/html/1502.03056v8)
reports positivity experiments through 10^6 for the listed universal
tuples. That is not a stated verification of the second, uniqueness
conjecture. The linked OEIS a-file lists tuples, rather than a larger
uniqueness census. Cao, Guo, Qiu, Feng and Gao
[report a proof of the whole positivity assertion](https://arxiv.org/abs/2606.26035v1).
No higher uniqueness verification was identified in these inspected
primary sources; this is not a claim that no one has computed one,
or that the present finite bound has global priority.

## Algorithm and why the conclusion follows

The companion [PolygonUniqueRange.cpp](PolygonUniqueRange.cpp) is
single-threaded C++17 using exact integer arithmetic. It has three
main stages.

1. **Complete small counts.** Enumerate all triples with sum at most
   10,000. Accumulate both a(n) and a*(n), using the gcd in (1), and
   verify no zeros and precisely the seven ones. Each polynomial is
   nonnegative and strictly increasing, so no omitted larger index
   can contribute to one of these small n. Independently compare all
   a(n) with the official b-file. Self-tests also perform exact
   primitive enumeration through 20,000.
2. **Binary existence.** For the full bound N, enumerate every pair
   `(x,y)` with `T(x)+P(y)≤N` and set bit `B[T(x)+P(y)]`. Multiple
   pairs may set the same bit. Only existence is needed; no binary
   multiplicity is inferred from this bitmap.
3. **Blocked primitive saturation.** For each output block, process
   z in increasing order and read the shifted bits `B[n−H(z)]`.
   Apply the primitive-safety mask below. A first surviving z sets
   the one-hit bit, and a later surviving z sets the two-hit bit.
   Fully certified words are removed from the active list. Each
   output word stops only after all relevant n in it are certified;
   this monotone early stopping is exact.

For bit words `one,two` and the incoming safe bits at one new z,
the saturation update, in this order, is

```text
two |= one & incoming;
one |= incoming.
```

It therefore certifies two different z, rather than counting a
single binary witness twice. All n≤10,000 are exempted from this
large-range saturation only after the complete small counts pass.
Unused bits in the last partial word are masked separately. The
last integer N itself is included.

The final run required no z beyond 55, for which H(55)=7590.
The program nevertheless has a complete finite stopping bound:
if needed it continues until H(z) exceeds the block's last n.
A failure to obtain two safe indices would return nonzero exit
without asserting a classification; the sufficient primitive mask
can discard valid representations, so such a failure would not
itself be a counterexample.

## The primitive-safety mask

Every representation satisfies the exact identity

```text
120n+23=15(2x+1)²+5(6y+1)²+3(10z+1)².                       (3)
```

If the three original integral coordinates have a common prime
divisor p, then `p|10z+1` and `p²|120n+23`. The prime cannot be
2,3 or 5. For each distinct prime `p≥7` dividing `10z+1`, the
program therefore discards the single residue class

```text
120n+23≡0 (mod p²).                                         (4)
```

Every binary witness at an undiscarded n is primitive. This is a
sufficient condition, and does not assume that divisibility of the
target alone would force an imprimitive representation.

The class is computed without approximation: p² is 1 or 49 modulo
120. Set k=23 in the first case and k=47 in the second. Then

```text
n≡(k p²−23)/120 (mod p²),
```

an integral residue in `[0,p²)`. Factorization of `10z+1` is exact
trial division. After masking, the same binary existence bitset
suffices; explicit binary witnesses need not be stored.

## Small exceptions and the finite descent consequence

The seven unique triples are

| n | (x,y,z) |
|---:|:---|
| 0 | (0,0,0) |
| 1 | (1,0,0) |
| 2 | (0,1,0) |
| 4 | (1,0,1) |
| 7 | (0,2,0) |
| 9 | (3,0,1) |
| 22 | (5,2,0) |

Their original odd-coordinate triples are all primitive. Completeness
of this list in the finite range follows from the complete small
counts and the two-witness certificates above 10,000, not just from
checking these seven displayed examples.

The transformed coordinates `(u,v,w)=(2x+1,6y+1,10z+1)` are positive
and good, with official score zero. Every input to the actual
good-third-coordinate H1 leaf has score at least five. At norm
`M=120n+23`, the rank is `score·(3M+1)+u+v+w`, and every nonnegative
representing triple has coordinate sum less than `3M+1`. A certified
primitive good triple hence supplies the required strict rank drop
for every input at each `n≤10^9`. This is a finite computational
consequence, separate from a kernel-checked theorem.

## Reproduction and validation actually performed

From a Visual Studio x64 developer prompt, with the source in the
current directory:

```text
cl /nologo /O2 /W4 /WX /std:c++17 /EHsc PolygonUniqueRange.cpp
curl -L https://oeis.org/A287616/b287616.txt -o b287616.txt
PolygonUniqueRange.exe --bound 1000000000 --bfile b287616.txt
```

A standard C++17 compiler on a non-Windows platform can instead use
`c++ -O3 -std=c++17 PolygonUniqueRange.cpp -o PolygonUniqueRange`.
Windows peak-working-set reporting is optional platform code;
the arithmetic algorithm uses the standard library only. On other
platforms the resource field for that unavailable measurement is zero.
The b-file is optional for arithmetic execution, but its comparison
was enabled in the reported run.

The actual compiler was Microsoft C/C++ **19.28.29335.0**, x64,
with `/O2 /W4 /WX /std:c++17 /EHsc`; compilation returned exit 0
with no warnings. The final native run returned **exit 0** and ended:

```text
BASE_EXACT inclusive=10000 zeros=0 unique=0,1,2,4,7,9,22, endpoint_count=56
BASE_PRIMITIVE_EXACT inclusive=10000 zeros=0 unique=0,1,2,4,7,9,22, endpoint_count=56
OEIS_MATCH rows=10001 official_last_index=10000
TWO_DISTINCT_PRIMITIVE_Z_CERTIFIED from=10001 through=1000000000 max_z=55 word_updates=233074521 scan_seconds=1.827
RANGE_CERTIFIED inclusive=0:1000000000 zeros=0 exactly_one=0,1,2,4,7,9,22,
PRIMITIVE_RANGE_CERTIFIED inclusive=0:1000000000 zeros=0 exactly_one=0,1,2,4,7,9,22,
RESOURCE single_thread=1 wall_seconds=20.567 cpu_seconds=20.567 peak_working_set_bytes=128397312
SUCCESS
```

The run visited 906,914,613 binary pairs and used 239 output blocks.
The binary bitmap occupies exactly 125,000,008 bytes; the default
block is 4,194,304 positions, with two bitmaps and an active-word
list occupying about 1.31 MB. The measured peak working set was
128,397,312 bytes, approximately **122.45 MiB**, below the 200 MB
budget. One CPU thread was used; no service, daemon or large output
table was created. Timings are machine-dependent.

The self-tests compare literal triple counts with an independently
accumulated binary convolution, test all shifted 64-bit windows
around negative and upper endpoints, and compare the blocked masks
with scalar distinct-z counts at block widths 1,63,64,65,127,256.
They also check actual gcds against every admitted primitive mask
through 20,000. Additional native runs at N=0, and at N=100,003
with an unaligned 100,003-position block and a one-bit final block,
both returned exit 0. No floating-point arithmetic enters the
enumeration, polynomial bounds, masks or comparisons. The source
explicitly limits N to 10^9, within its checked 64-bit arithmetic
bounds.

Source SHA256:
`0da1d0f26416d897ceb447e3a004e44d61ee22684b996be990d4ac8e2ea4ba6e`.
The retrieved 78,597-byte official b-file has SHA256
`679e3aab6e7e099ed2de113a8fa7d30de6ab622d37531b477e4cea0374bce3ad`.
The original unmasked billion run was also retained independently:
it passed in 18.023 seconds before the primitive refinement.

Nothing in this finite computation proves (2) for n>10^9 or that a
fixed bound z≤55 works indefinitely. No global numerical priority,
infinite uniqueness theorem, Lean acceptance or upstream publication
is claimed.
