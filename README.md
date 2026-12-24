# An elementary parity obstruction for bounded divisor weights

Ranbaixin · 17 December 2026 · Lean 4.35.0

Let $z\ge 2$ be real. For a positive integer $D$ and real coefficients $|c_d|\le 1$ define
$$
U(m)=\sum_{d\le D,\ d\mid m} c_d,
\qquad M=\sum_{d\le D}\frac{c_d}{d}.
$$
Assume that $U(m)\le0$ on every sufficiently large prime and every sufficiently large integer with a prime divisor at most $z$. The threshold may depend on the weight.

**Main result.** For every $0<\kappa<3$ and $A>0$, there is a positive constant $C_{\kappa,A}$ such that $M\le C_{\kappa,A}(\log z)^{-A}$ for every real cutoff $1\le D'\le z^{3-\kappa}$, taking $D=\lfloor D'\rfloor$. This is the one-sided obstruction in the appendix of [*Exceptional sets for rough composite shifts*](https://github.com/Ranbaixin/exceptional-rough-composite-shifts/blob/376360603576826d1aef9864fd37591d1969e213/PAPER.md).

**Explicit refinement.** Write $v=1+\log(1+3\log z)$. For $0<\kappa\le3$ and $D\le z^{3-\kappa}$ the proof gives
$$
2^r M \le 4+3\log z \qquad( r\in\mathbb Z_{\ge0},\quad 80r^2v\le\kappa\log z ).
$$
In particular, whenever $M\ge (\log z)^{-A}$ with $A>0$, the level must satisfy
$$
D > z^3\exp\!\left[-80\left(3+\frac{A+1}{\log 2}\right)^2 v^3\right].
$$

**Proof.** The preprint invokes a quantitative prime number theorem. The Lean proof uses an elementary argument based on repeated finite divisor sums. For the Liouville partial sums $S(x)$ put $P_L f(x)=\sum_{k\le L}f(\lfloor x/k\rfloor)$ and $H_L=\sum_{k\le L}1/k$. Comparison of $P_{LT}S(x)$ with $L P_T S(\lfloor x/L\rfloor)$ reduces to the identity that the divisor sum of the Liouville function detects squares, with a truncation error at most $x/T$. The comparison commutes with $P_L$. Induction gives
$$
|P_L^r S(x)|\le(10 H_T)^r x\qquad
(1\le T\le L,\ H_L^r\le T,\ x\ge L^{2r}).
$$
Applying the same iteration to the parity-weighted divisor inequality gives $H_L^r M\le3+H_D(10H_T)^r$ whenever $D L^{2r}\le z^3$ and the same conditions on $L,T,r$ hold. These two finite estimates, the explicit bound, the necessary level and the appendix conclusion are the five comparison targets in the namespace `RoughParity`.

**Scope and credit.** The sign hypothesis is global beyond a threshold. The result concerns bounded divisor weights. The two exceptional-set estimates in the body of the preprint, its construction of positive weights, and the finiteness question in [Erdős problem 681](https://www.erdosproblems.com/681) are outside this formalization. Ranbaixin maintains the project. OpenAI Codex developed the preprint argument, the alternative proof and the Lean formalization. No claim of priority or external peer review is made.

## Proof details

The sums below start at one and use natural integer division. All logarithms are natural.

### 1. A uniform bound for iterated Liouville sums

Write $\lambda(m)=(-1)^{\Omega(m)}$ with multiplicities counted. For $x\ge0$ integral,
$$
P_K S(x)=\sum_{m\le x}\lambda(m)\min(K,\lfloor x/m\rfloor).
$$
Without the truncation, this counts the positive squares up to $x$, by evaluating the divisor sum on prime powers and using multiplicativity. Put
$$
Bf(x)=P_{LT}f(x)-L P_T f(\lfloor x/L\rfloor).
$$
For $y=\lfloor x/m\rfloor$ the coefficient in $BS(x)$ is $\min(LT,y)-L\min(T,\lfloor y/L\rfloor)$. It agrees with $y-L\lfloor y/L\rfloor$ when $y<LT$, and vanishes otherwise. The change from the untruncated difference is at most $L$ at each of at most $x/(LT)$ terms. This proves $|BS(x)|\le2L\sqrt x+x/T$.

Integer quotient maps commute. Applying $P_L$ repeatedly bounds $|BP_L^j S(x)|$ by
$$
2L^{j+1}\sqrt x+H_L^j x/T\le3x
$$
for $j<r$, $H_L^r\le T$ and $x\ge L^{2(j+1)}$. To estimate $P_L f(x)$ with $f=P_L^j S$, subtract the range $L<k\le LT$ from $P_{LT}f(x)$, and use the comparison to recover the latter from $L P_T f(\lfloor x/L\rfloor)$. All denominators in these two ranges are at most $L^2$, so the induction hypothesis applies. Their harmonic costs are at most $1+H_T$ and $H_T$. This proves [smoothed_liouville](Solution.lean#L333).

### 2. Transferring the sign constraint

Testing at a sufficiently large prime gives $c_1\le0$. Multiplying any positive integer having a prime divisor at most $z$ by a sufficiently large prime greater than $D$ preserves its weight, so it already satisfies the sign condition. An integer at most $z^3$ with all prime factors greater than $z$ and an odd number of prime factors must be prime. Hence $(1-\lambda(m))U(m)\le2\mathbf1_{m\le D}$ up to $z^3$. The exceptional allowance covers primes within the level.

Expand the divisor weight and use complete multiplicativity of $\lambda$. Since $0\le (x+1)/d-\lfloor x/d\rfloor\le1$, one obtains
$$
(x+1)M\le3D+\sum_{d\le D}c_d\lambda(d)S(\lfloor x/d\rfloor).
$$
For $M\ge0$ the left side after $r$ applications of $P_L$ dominates $(x+1)H_L^r M$. This uses $\lfloor x/k\rfloor+1\ge(x+1)/k$. Put $x=DL^{2r}$. Every argument $\lfloor x/d\rfloor$ is at least $L^{2r}$. The iterated sum on the right is bounded above by $x H_D(10H_T)^r$ and the constant term by $3DL^r\le3x$. Division gives [finite_obstruction](Solution.lean#L540). For $M<0$ the same bound is immediate.

### 3. Explicit parameters

For $r\ge1$ take $a=rv$, $T=\lfloor e^a\rfloor$ and $L=\lfloor e^{40a}\rfloor$. If $80r^2v\le\kappa\log z$ then $DL^{2r}\le z^3$. With $s=1+3\log z$ one has $H_L^r\le s^r\le T$ and $20H_T\le H_L$. This gives [explicit_obstruction](Solution.lean#L631). For $r=0$ use $M\le H_D\le s$.

Choose $j=\lceil (A+1)\log s/\log 2\rceil$. If $M\ge(\log z)^{-A}$, then $2^{j+2}M\ge4s>3+s$. Applying the explicit estimate at $r=j+2$ and using $j+2\le(3+(A+1)/\log 2)v$ proves [necessary_level](Solution.lean#L771). To obtain the appendix statement, write $B=1+10^5(1+(A+1)/\log 2)^2/\kappa$. Once $\log s\ge B$, the fourth Taylor term of $\exp(\log s)$ gives $80j^2v\le\kappa\log z$. Applying the bound at $r=j$ and treating $\log s\le B$ by $M\le s$ yields [parity_obstruction](Solution.lean#L810) with $C_{\kappa,A}=4\exp(B(A+1))$.

## Reproduction

The lockfile pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the pinned Lean toolchain and dependencies available, run

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

[Solution.lean](Solution.lean) is self-contained over Mathlib. [Challenge.lean](Challenge.lean) independently declares the common definitions and contains exactly five deliberate theorem placeholders for comparison. The proof module imports no challenge. The declared comparison targets and permitted axioms appear in [comparator.json](comparator.json).

Run `lake comparator --config=comparator.json --paranoid` to check the independent challenge against the solution.

## Reproducing the registered version

[Palomar PALOMAR-2026-12-20-000101, v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000101&version=1) records the declarations in the
[comparison configuration](https://github.com/Ranbaixin/erdos-681-lean/blob/628b1b3c25e27a22e2972f3b0a0e3c2bcca9173d/comparator.json).
Use [this source tree](https://github.com/Ranbaixin/erdos-681-lean/tree/628b1b3c25e27a22e2972f3b0a0e3c2bcca9173d) with its pinned toolchain and dependencies.
The [mechanical report](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-20-000101-v1/f2e3380b7ed1b0c3d1050617d192a47cb0e0a8b90393bbe90d11a78e17c677aa/mechanical-report.json) applies to this commit.

```sh
git clone https://github.com/Ranbaixin/erdos-681-lean.git
cd erdos-681-lean
git checkout --detach 628b1b3c25e27a22e2972f3b0a0e3c2bcca9173d
lake build Challenge Solution
```

The build checks the local modules. See the report for the separate statement
comparison and kernel checks. [Citation metadata](CITATION.cff) refers to the
formalization at the pinned commit.
