# Bounded displacement and repeating strips in A286297

In [OEIS A286297](https://oeis.org/A286297), row `r≥0` consists of
`(r,c)` with `−r≤c≤r`. Fill rows in increasing order and each row from
left to right. At each cell choose the least nonnegative integer absent
from all earlier cells in its row, column, and two queen diagonals.
This agrees with flattened index `r²+r+c` in the formal statement.
The sequence was introduced by N. J. A. Sloane, with extended data by
Alois P. Heinz.

For nonnegative integers `s` and `t`, put

```text
h_s = ⌈s/2⌉,
W_s(t) = V(h_s+t, s−h_s−t)                    (t≥0),
B_s = 2s+⌊s/2⌋.
```

Thus `W_s` reads the diagonal `r+c=s` downwards from its first cell.
We prove:

1. `W_s` is a permutation of the nonnegative integers and
   `|W_s(t)−t|≤B_s` for every `t≥0`.
2. There are integers `N_s≥0` and `P_s>0` such that
   `W_s(t+P_s)=W_s(t)+P_s` for every `t≥N_s`.

The displacement bound and repeating-strip assertion strengthen the
permutation property. The diagonal-permutation work in
[PR #153839](https://github.com/lefttosolve2/open-math-agents/pull/153839)
is credited separately. No priority claim is intended here.

The strips in this note are the finite left-boundary regions
`0≤r+c≤S`. No assertion of periodicity for the other diagonal family is
made. Surjectivity of the unrestricted vertical columns remains open.

## The exact predecessor channels

Fix `(r,c)=(h_s+t,s−h_s−t)`. Earlier predecessors on `r+c=s` are
exactly the previous entries `W_s(0),...,W_s(t−1)`. Every other attacking
predecessor is one of:

| Kind | Cell | Lower strip | Range |
|---|---|---|---|
| Same row, to the left | `(r,c−d)` | `s−d` | `1≤d≤s` |
| Same column, above | `(r−d,c)` | `s−d` | `1≤d≤s` |
| Other diagonal, above-left | `(r−d,c−d)` | `s−2d` | `1≤d≤⌊s/2⌋` |

Retain only cells inside the triangle. More precisely, a channel has the
form `W_q(t+δ)`, present exactly when `t+δ≥0`, with

```text
(q,δ) = (s−d, h_s−h_(s−d))              [same row],
        (s−d, h_s−d−h_(s−d))            [same column],
        (s−2d, 0)                       [other diagonal].
```

The last equality uses `h_(s−2d)=h_s−d`. For either of the first two
channels, the lower-strip first-row condition is exactly `t+δ≥0`.
Thus the boundary omissions introduce no extra predecessors.
There are `2s+⌊s/2⌋=B_s` channels in total, counted with their labels.
Let `F_s(t)` be their set of values at time `t`. Then

```text
W_s(t) = mex({W_s(u):0≤u<t} ∪ F_s(t)).                      (1)
```

Every strip is injective immediately from the queen rule. In a fixed
channel the lower-strip argument `t+δ` is injective in `t`, so a specified
value `v` occurs in that channel at most once. Consequently, both bounds
hold without assuming surjectivity of any strip:

```text
|F_s(t)|≤B_s,       #{t≥0 : v∈F_s(t)}≤B_s.                 (2)
```

## Counting gives the displacement bound

Write `B=B_s`. At time `t`, the past strip contains `t` distinct values,
and the off-line set has at most `B` values. At least one number in
`{0,...,t+B}` is therefore available, proving `W_s(t)≤t+B`.

For the other direction, fix `v≥0`. Suppose it has not appeared at any
time `0,...,v+B`. At every one of these `v+B+1` times when `v` is not
blocked by an off-line predecessor, (1) chooses a number below `v`.
Injectivity permits at most `v` such choices. The remaining times number
at most `B`, by the second bound in (2). This is a contradiction.
Hence `v` appears by time `v+B`, proving surjectivity. Applied to
`v=W_s(t)`, injectivity gives `t≤W_s(t)+B`. This proves assertion 1.

Two consequences will be used below. Before time `t`, every value less
than `t−B` has already appeared. Also no earlier value can equal or
exceed `t+B`, because `W_s(u)≤u+B≤t−1+B` for `u<t`.

## Eventual additive periodicity

Proceed by induction on `s`. For `s=0` there are no off-line channels,
and (1) gives `W_0(t)=t`.

Suppose all lower strips have periods `P_q` from times `N_q`. Let `Q`
be a common positive multiple of their periods. Choose `T≥B_s` so large
that `t+δ≥N_q` for every channel `(q,δ)` whenever `t≥T`. For example,

```text
Q = lcm{P_q : 0≤q<s},
T = max(B_s, max{N_q−δ : (q,δ) is a channel}).
```

Use `Q=1,T=0` when `s=0`. Repeated application of a lower-strip period
gives `W_q(t+δ+Q)=W_q(t+δ)+Q`. It follows that the forbidden *offset*
set

```text
E_t = {v−t : v∈F_s(t)}
```

is `Q`-periodic for `t≥T`.

At such a time, all values below `t−B_s` have occurred and all values
above `t+B_s−1` are unused. The only history needed for the next mex is
therefore the used/unused status of the values in
`[t−B_s,t+B_s]`, together with the phase `t mod Q`. The rightmost slot
is always unused. The next offset is the least available offset in this
window; it is determined by the state and `E_t`. Mark the chosen slot,
shift the window by one, and append an unused rightmost slot. This is a
deterministic transition on at most `Q·2^(2B_s)` states.

Some state repeats. If its two times are `a<b`, the equal phases and
equal windows force every later offset to repeat with period `b−a`.
Thus `W_s(t+b−a)=W_s(t)+b−a` for every `t≥a`, proving assertion 2.
In particular one may take `N_s≤T+Q·2^(2B_s)−1` and
`P_s≤Q·2^(2B_s)`; these bounds are not intended to be sharp.

For any fixed `S`, take a common multiple `P` of `P_0,...,P_S` and put
`R=max{h_s+N_s:0≤s≤S}`. Then every cell in `0≤r+c≤S` with `r≥R`
satisfies

```text
V(r+P,c−P) = V(r,c)+P.                                    (3)
```

A fixed vertical column has `r+c` growing without bound, so (3) does
not establish the remaining vertical-column surjectivity assertion.

## Exact finite-state certificates

[QueenTriangleStrips.py](QueenTriangleStrips.py) constructs these cycles
in increasing strip order. Lower strips are evaluated from their finite
prefix and already closed translated cycle. The program generates the
current strip by its exact channel mex, recording the full used set and
the smallest unused value. At `t≥T`, it records the phase and the window
mask. A repeated state yields the certificate `(N_s,P_s)`.

The checker then replays one entire cycle using only the finite window.
It checks each mex, checks that the discarded leftmost value has been
used, and checks return to the same mask and phase. These conditions,
together with the lower-strip certificates, establish closure for all
future cycles. Periodicity is not inferred just from agreement on a
long finite prefix.

The following are certified periods and starting times. Their minimality
is **not** claimed. The last column is the exact maximum displacement
in the finite prefix plus cycle, hence globally for that certified strip.

| s | B_s | N_s | P_s | Maximum displacement |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 1 | 0 |
| 1 | 2 | 2 | 3 | 2 |
| 2 | 5 | 5 | 6 | 3 |
| 3 | 7 | 7 | 18 | 5 |
| 4 | 10 | 10 | 18 | 5 |
| 5 | 12 | 38 | 18 | 7 |
| 6 | 15 | 46 | 18 | 8 |
| 7 | 17 | 104 | 18 | 9 |
| 8 | 20 | 138 | 54 | 11 |
| 9 | 22 | 138 | 54 | 11 |
| 10 | 25 | 187 | 162 | 11 |
| 11 | 27 | 231 | 162 | 13 |
| 12 | 30 | 272 | 162 | 14 |

For reproducible state data, bit `j` of the mask records whether
`t−B_s+j` is already used, for `0≤j<2B_s`. Selected repeated states are:

| s | T | Q | Repetition times | Phase | Mask (hexadecimal) |
|---:|---:|---:|---|---:|---|
| 1 | 2 | 1 | 2, 5 | 0 | `0x5` |
| 2 | 5 | 3 | 5, 11 | 2 | `0x3b` |
| 8 | 105 | 18 | 138, 192 | 12 | `0x9b7fff` |
| 12 | 232 | 162 | 272, 434 | 110 | `0x190e4bfffff` |

Run with Python 3.9 or later and the standard library only:

```sh
python QueenTriangleStrips.py --strips 12 --rows 450
```

This run closed all 13 cycles and independently generated the original
queen board through row 450, a total of 203401 cells. It compared all
5821 cells lying in the 13 strips, covering every stored certificate
prefix and cycle, and checked the first six published OEIS rows.
All comparisons and closure checks passed. The Python certificates are
not claimed as Lean-verified computations.

## Formal scope and earlier work

The frozen companion [QueenTriangleMex.lean](QueenTriangleMex.lean),
SHA256 `24F238ABE90C757AA8B2B9D705C45A8DA67B769F2E18E40031D59F08FEB82147`,
kernel-checks the abstract counting arguments:

- `choice_le_time_add` proves the upper bound from the least-choice rule
  and `|F(t)|≤B`.
- `value_occurs_by` proves the deadline under injectivity and the bound
  that any value is blocked at at most `B` times in each finite prefix.
- `bounded_displacement` combines surjectivity and the two bounds.

Its axioms are within `propext`, `Classical.choice`, and `Quot.sound`.
It does not formalize the triangular predecessor analysis, the
identification with the actual `V`, or the eventual-periodicity theorem.
Those parts are mathematical proofs in this note.

The finite-window approach has substantial prior history. Howard A.
Landman's [2002 FSM proof for Wythoff's game](https://library.slmath.org/books/Book42/files/landman.pdf),
pp. 383–386, derives bounded displacement and uses moving bit windows to
prove additive periodicity. Abrams and Cowen-Morton's
[2010 paper on Nim-like arrays](https://doi.org/10.37236/375) proves
arithmetic periodicity in another mex-array family; their
[2025 stabilization paper](https://library.slmath.org/books/Book71/files/GONC6-13.pdf),
Theorem 8, recalls that result and its use of Landman's method.

For related queen-board constructions, see Dekking, Shallit and Sloane,
[“Queens in exile”](https://doi.org/10.37236/8905), *Electronic Journal
of Combinatorics* 27(1) (2020), P1.52. The present argument specializes
the established finite-state method to the exact A286297 scan and the
channel bound `2s+⌊s/2⌋`; it makes no claim to originate the method.
