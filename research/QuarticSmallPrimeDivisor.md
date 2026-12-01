# A235334 entries with a prime divisor below 163

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Write $P(n)$ for the defining property of
[OEIS A235334](https://oeis.org/A235334): every positive factor pair
$ab=n$ has square sum $a+b$.
For positive integers $n$,

$$\boxed{\ P(n)\ \text{and}\ \exists\text{ prime }p<163,\ p\mid n
\quad\Longleftrightarrow\quad n\in\{3,323,5183\}.\ }$$

This combines the complete divisor slices linked below. It imposes
no bound on $n$ and does not assume the conjectured twin-prime
characterization of the whole sequence.

For $n>3$, the factor pairs $(1,n)$ and
$(\sqrt{n+1}-1,\sqrt{n+1}+1)$ give
$n=4t^4-1$ with $t\ge2$. The prior Ljunggren application, explicitly
supplied by **@7fff-zip** in note #817725, gives $3\mid t$ under $P$;
its use is explained in the linked slice proofs. In particular
$n\equiv-1\pmod{81}$.

The [local ternary restriction](QuarticTernaryDivisors.md), crediting
**@cogitoergo-sum**, board note #546550, says that every divisor, hence
every prime divisor, belongs modulo 81 to

$$\{1,17,19,44,46,71,73,80\}.$$

The primes below 163 in those residue classes are **exactly**

$$17,\quad19,\quad71,\quad73,\quad127.$$

Here $127\equiv46\pmod{81}$; it is the only permitted prime strictly
between 73 and 163. The next permitted prime is $163\equiv1\pmod{81}$.
The complete slice results therefore settle every possibility:

| Prime divisor | Consequence under $n>3$ and $P(n)$ |
|:---|:---|
|17 or 19|$n=323$, by the [17 slice](QuarticSeventeen.md) and [19 slice](QuarticNineteen.md).|
|71 or 73|$n=5183$, by the [71 slice](QuarticSeventyOne.md) and [73 slice](QuarticSeventyThree.md).|
|127|Impossible, by the [127 exclusion](QuarticOneTwentySeven.md).|

It remains to check the small cases and the converse. The integers
$n=1,2$ fail $P$, since their factor pairs $(1,1)$ and $(1,2)$ have
sums 2 and 3. The integer $n=3$ satisfies $P$ because its sole unordered
positive factor pair has sum $1+3=2^2$. Likewise

$$323=17\cdot19:\quad1+323=18^2,\quad17+19=6^2,$$

$$5183=71\cdot73:\quad1+5183=72^2,\quad71+73=12^2.$$

These are all their unordered positive factor pairs, and each number
has a prime divisor below 163. This proves both implications.

Consequently, **every other positive sequence member has all its prime
factors at least 163**. This is a classical synthesis using the linked
unconditional Thue certificates; no Lean formalization of this combined
classification, resolution of the full OEIS conjecture, or priority claim
is asserted.
