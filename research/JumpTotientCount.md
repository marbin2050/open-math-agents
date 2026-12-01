# Fixed nonzero totient jumps: an almost two-logarithm upper bound

Contributed by GitHub account **marbin2050**, with assistance from Codex.

For a fixed positive integer h, put

```text
T_h(X)=#{1≤n≤X : φ(n+h)=φ(n)+h}.
```

**Theorem.** There is a finite constant C_h such that

```text
T_h(X) ≪_h X(log log X)^(C_h)/(log X)².                      (1)
```

In particular, for every ε>0,

```text
T_h(X) ≪_{h,ε} X/(log X)^(2−ε).                            (2)
```

This includes prime and composite inputs. Consequently the same
upper bounds hold for **all** composite simultaneous shift-12
totient/divisor-sum solutions in [OEIS A056777](https://oeis.org/A056777),
without assuming the prime-quadruplet characterization. The divisor-sum
condition is not needed for this stronger bound.

All logarithms below are natural. Constants and thresholds depend
on fixed parameters where indicated; no numerical value of C_h is
claimed. The proof uses two elementary upper-bound sieves and ordinary
all-prime Mertens estimates. It does not use a distribution theorem
for primes in growing progressions or a uniformity claim about the
fixed-core lemma in the [earlier global-count proof](JumpGlobalCount.md).

## 1. The uniform upper sieve used twice

We use the following standard consequence of the upper fundamental
lemma. There are absolute constants c₀>0 and C such that, for an
interval I of length H tending to infinity and arbitrary forbidden
sets of residue classes modulo the primes p≤H^c₀, with

```text
0≤ρ(p)≤2,  ρ(p)<p,  ρ(2)≤1,
```

the number avoiding all these sets is at most

```text
C H ∏_{p≤H^c₀}(1−ρ(p)/p) + O(√H log H).                    (3)
```

The constants are uniform in the chosen classes and in their number
of possible configurations. To check this form directly, use level
D=H^(1/2) and sifting limit D^(1/s), with one sufficiently large
fixed s; take c₀=1/(2s). CRT gives remainder O(ρ(d)) for squarefree
d, and ρ(d)≤τ(d), so their total is O(√H log H).
The dimension condition is uniformly at most 2: the product ratios
are bounded by a fixed multiple of `(log z/log w)²`, using Mertens
and the convergent sum of p⁻². The condition ρ(2)≤1 handles the
only possible small-prime obstruction.

A primary exposition with arbitrary exclusion sets and this precise
remainder mechanism is T. Tao,
[*254A, Notes 4: Some sieve theory*, Corollary 19 and condition (22)](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
The all-prime Mertens product and harmonic-prime estimates used below
are recalled, for example, in K. S. Williams,
[*Mertens' Theorem for Arithmetic Progressions*, equation (1.1)](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).
Only the ordinary all-prime estimates, not the progression theorem,
are required in this proof.

## 2. A uniform lemma for prime variables and arbitrary cores

We first prove the following statement. Fix c>0 and a nonzero
integer D. For X sufficiently large, uniformly in integers
`1≤a≤X²` and real `X^c≤Y≤X`, the number of primes P∈[Y,2Y]
such that aP+D>1 and

```text
φ(aP+D)=φ(a)(P−1)+D                                        (4)
```

is at most

```text
O_{c,D}(Y(log log X)^C/(log X)²)                            (5)
```

for some absolute finite exponent C. Enlarging C would also be
harmless. We do not require P∤a for this counting lemma; that
condition will arise when (4) is applied to an actual factorization.

Put

```text
L=log log X,   Z=(log X)^(1/4),
A={auxiliary primes ℓ : L<ℓ≤Z},   W=∏_{ℓ∈A}ℓ.               (6)
```

Assume X is large enough that L>max(3,|D|). Chebyshev's bound gives
`log W=O(Z)=o(log X)`, so W=X^o(1). In particular Y/W≥X^(c/2)
for all sufficiently large X, uniformly in Y.

Write R(P)=φ(a)(P−1)+D. If ℓ divides φ(a), then ℓ does not
divide R(P), because ℓ>|D|. Otherwise ℓ|R(P) imposes just one
residue class on P modulo ℓ. For each P call an auxiliary prime
bad when it divides R(P), and define its bad reciprocal mass by

```text
B(P)=Σ_{ℓ∈A, ℓ|R(P)}1/ℓ.
```

### 2.1 Exceptional prime variables have negligible total count

If B(P)>1, at least k=⌊L⌋ distinct auxiliary primes divide R(P).
For any chosen k-subset, either its congruences are impossible or
CRT gives one class modulo their product d. Thus, even counting
all integers P rather than just primes,

```text
#{Y≤P≤2Y:B(P)>1}
 ≪ Y/k! · (Σ_{ℓ∈A}1/ℓ)^k + Z^k.                            (7)
```

By Mertens, the harmonic sum here is O(log L). Stirling's bound
makes the first factor after Y at most
`exp(−(1+o(1))L log L)`. Also
`Z^k=exp(O(L²))=X^o(1)`. It follows that for every fixed B>0,

```text
#{Y≤P≤2Y:B(P)>1} ≪_{c,D,B} Y/(log X)^B,                    (8)
```

uniformly in a,Y. The X^o(1) error is absorbed because Y≥X^c.
This step does not treat the conditions at different auxiliary
primes as probabilistically independent; it uses exact CRT counts.

### 2.2 The missing primes for one good auxiliary pattern

For P in a fixed class b modulo W, the bad set depends only on b.
Consider a class with B(b)≤1, and let G be its complementary
set of good auxiliary primes. Define a prime t to be **missing**
if no ℓ∈G divides t−1. We claim, uniformly over every such G,

```text
Σ_{t≤X, t missing}1/t ≪ log L.                              (9)
```

For U large, count missing primes t∈[U,2U]. Apply (3) in the
variable t: forbid its zero class at every prime p≤U^c₀, and
also its class 1 at each ℓ∈G with ℓ≤min(Z,U^c₀).
The two classes at a good ℓ are distinct; all these ℓ exceed L.
The local product is bounded by

```text
(C/log U) · exp(−Σ_{ℓ∈G, ℓ≤min(Z,U^c₀)}1/ℓ).
```

For L≤w≤Z, the removed bad primes have reciprocal mass at
most 1, so ordinary Mertens estimates give

```text
Σ_{ℓ∈G, ℓ≤w}1/ℓ ≥ log log w−log log L−O(1).
```

Consequently, uniformly in U and G, the inner sieve gives

```text
#{U≤t≤2U:t prime and missing}
 ≪ (U/log U) min(1,C log(2L)/min(log Z,c₀log U))
       + O(√U log U).                                      (10)
```

When min(Z,U^c₀)<L the first alternative 1 gives the assertion
directly; the ratio estimate is only needed above L.

To prove (9), choose a sufficiently large fixed C₀ with
C₀c₀>2 and sum (10) dyadically, dividing each bound by U.
Primes up to L^C₀ have total reciprocal mass O(log log L).
Between L^C₀ and Z^(1/c₀), the main terms are bounded by

```text
O(log L) ∫_{C₀log L}^{(log Z)/c₀} dv/v² = O(1).
```

Above Z^(1/c₀) and up to X, their bound is

```text
O(log L/log Z) ∫_{(log Z)/c₀}^{log X} dv/v
 ≪ (log L/L)·L ≪log L,
```

since log Z=L/4. The summed error terms in (10) are O(1),
being a convergent dyadic sum of U^(−1/2)log U above L^C₀.
This proves (9). All these estimates are uniform in the pattern G.

### 2.3 The outer sieve on each class modulo W

For a P satisfying (4) and an ℓ∈G, one has ℓ∤φ(aP+D).
Thus aP+D has no prime divisor t≡1 modulo ℓ: every such
divisor would contribute t−1 to its totient. In other words,
every nonmissing prime t is forbidden as a divisor of aP+D.

Only classes b coprime to W need be considered, since P≥Y>Z
is prime. Write P=b+Wj. The j-interval has length H=Y/W.
At primes t∤aDW, forbid P≡0 modulo t, and, for every
nonmissing t, also forbid aP+D≡0 modulo t. These give distinct
classes of j, because D≢0 modulo t and aW is invertible there.
At primes t|aDW drop all conditions, which only enlarges the
set being counted. The outer sieve therefore has at most two
forbidden classes, with at most one at t=2. Indeed a nonmissing
t has t−1 divisible by an auxiliary ℓ>L>3, so cannot be 2.

The primes dropped in this way have reciprocal mass O_D(log L),
uniformly in a. To see the required elementary bound, put
`B₀=a|D|W≤X³` for all large X. Primes dividing B₀ and at most
log X have reciprocal mass at most log log log X+O(1)=log L+O(1).
There are at most `log B₀/log log X` larger prime factors, so
their reciprocal mass is O(1/L).

Let z=H^c₀. Since H≥X^(c/2), Mertens gives
`Σ_{t≤z}1/t=L+O_c(1)`. Equation (9), and the bound on dropped
primes, now imply

```text
Σ_{t≤z}ρ(t)/t ≥2L−O_{c,D}(log L),
∏_{t≤z}(1−ρ(t)/t) ≪_{c,D} L^C/(log X)².                    (11)
```

Applying (3) on this one residue class gives at most

```text
O_{c,D}((Y/W)L^C/(log X)²) + O(√(Y/W)log Y).
```

There are at most W classes. Their summed remainder is
`O(√(YW)log Y)`, which is smaller than Y/(log X)^B for every
fixed B, since W=X^o(1) and Y≥X^c. Summing the main terms
and adding (8) proves the uniform prime-variable lemma (5).

This argument never estimates primes in a class modulo W by a
prime number theorem. It applies the upper sieve to the integer
parameter j and uses its exact residue-class counts. Nor does it
assume independent primality or independent shifted divisibility.

## 3. Extracting a large simple prime from a low-totient endpoint

Return to a fixed even h, and put K=v₂(h). Every solution has
an endpoint m with v₂(φ(m))≤K, since otherwise the difference
would be divisible by 2^(K+1). For m>2 the prime-power formula
gives

```text
v₂(φ(m))=max(v₂(m)−1,0)+Σ_{p|m, p odd}v₂(p−1).
```

Thus v₂(m)≤K+1, the number of distinct odd prime factors is
at most K, and the total number of distinct prime factors is at
most K+1. Consider such m in a dyadic interval [X,2X].

Let d be the product of the full prime powers p^e exactly dividing
m with e≥2. This d is powerful. The elementary representation
of a powerful number as b²c³ with c squarefree gives

```text
#{d≤U:d powerful}≪√U,
Σ_{d>T,d powerful}1/d≪T^(−1/2).                             (12)
```

Therefore all integers m≤2X with d>X^(1/4) contribute at most

```text
Σ_{X^(1/4)<d≤2X, d powerful} ⌊2X/d⌋ ≪X^(7/8).              (13)
```

For the remaining m, the product m/d of its simple prime factors
is at least X^(3/4). It has at most K+1 factors. Hence there is
a prime P of exponent **exactly one** such that

```text
P≥X^(3/[4(K+1)]).
```

Choose a fixed c>0 smaller than 1/[4(K+1)], and write m=aP.
Then P∤a and `Y=X/a≥P/2≥X^c` for large X; also Y≤X. The
totient formula is exactly `φ(m)=φ(a)(P−1)`. The other endpoint
is m+D with D=h or −h, so it satisfies (4). The prime-variable
lemma applies uniformly to each such a. If the P-range has the
endpoints [Y,2Y] as here, it is exactly its stated interval.

The cores a still have at most K+1 distinct prime factors. Their
harmonic sum is bounded by

```text
Σ_{a≤2X, ω(a)≤K+1}1/a ≪_K (log log X)^(K+1).                (14)
```

For a direct proof, expand by the number of distinct primes and
majorize by the first K+1 powers of
`Σ_{p≤2X}Σ_{ν≥1}p^(−ν)=Σ_{p≤2X}1/(p−1)=log log X+O(1)`.
The ordering factor j! can be included but is not needed for fixed K.

For each fixed a the interval length parameter is Y=X/a. Summing
(5) over these cores using (14), and adding (13), bounds the number
of possible chosen endpoints m∈[X,2X] by

```text
O_h(X^(7/8)+X L^(C+K+1)/(log X)²).                          (15)
```

The extraction need not be unique: counting all possible a,P only
enlarges the bound. There are two signs of D, and at most two choices
of the low endpoint. These fixed factors do not affect (15).

Sum dyadic intervals up to X+h; intervals below √X contribute
O(√X), and on the rest the logarithms are comparable to those of
X. This proves (1), after enlarging C_h. Formula (2) follows
because every fixed power of log log X is smaller than
(log X)^ε for sufficiently large X.

If h is odd, both totients are even once n≥3, so only finitely
many small inputs can occur and (1) is immediate. The proof
therefore covers every fixed positive h.

## 4. Scope and relation to prior work

The counting target here is the **nonzero** function-value difference
φ(n+h)−φ(n)=h. The nonzero D in the lemma is essential: it
ensures that ℓ|φ(a) makes ℓ a good auxiliary prime, instead of
making the right side vanish identically modulo ℓ. The argument
does not apply to the different equation φ(n+h)=φ(n).

Relevant primary literature on that equal-value equation includes
Graham, Holt and Pomerance,
[*On the solutions to φ(n)=φ(n+k)*](https://www.math.dartmouth.edu/~carlp/phi.pdf),
Yamada's [upper-bound paper](https://arxiv.org/abs/1001.2511),
and Ford's [infinitude results for certain shifts](https://arxiv.org/abs/2002.12155).
Those theorems are not being quoted as results for the nonzero
equation studied here. Choudhury and Wei's
[*Prime Quadruplets and Jump Conditions on Arithmetic Functions*](https://arxiv.org/html/2606.10331v4)
studies the simultaneous shift-12 problem, proves the semiprime
characterization and a lower prime-power exclusion, and reports
finite verification through 10¹². No computational-record or
prime-quadruplet-classification claim is made here.

The present deduction uses only the explicitly stated classical
upper sieve and all-prime Mertens bounds. It introduces no new
prime-distribution theorem and makes no priority claim for the
double-sieve method or all earlier uses of these ideas. The logarithmic
power C_h and constants have not been evaluated numerically.

Finite exact checks corroborated the elementary reductions: for
all m≤200000 and K=1,…,4, 233,664 retained low-valuation cases
passed the large-simple-prime inequality and the identity
`φ(aP)=φ(a)(P−1)`. For n≤10000 and 1≤h≤32, all 5,313
totient-jump pairs passed the low-endpoint test. Another 2,200
auxiliary-prime checks verified the zero-or-one root count used
in (7). The checks returned exit 0 in 1.768 seconds with exact
integers. They do not purport to validate a sieve asymptotic by
experiment; the uniform analytic argument is given in §§1–3.

This is a written proof, not a Lean theorem or a project-checker
verdict; it proves neither finiteness nor infinitude for any specified
even h.
