# Cubic bent functions with cubic duals lie in the completed Maiorana–McFarland class

This Lean 4 library proves the classification, its M-subspace formulation, a divisibility theorem, and a dimension-independent isolation bound for the normalized Walsh correlation. Throughout, *cubic* means algebraic degree at most three.

* **Preprint note (with self-contained proof of A, A′, A₂):** [audit/CubicBentDuals.pdf](audit/CubicBentDuals.pdf) ([LaTeX source](audit/CubicBentDuals.tex))
* **Statement and axiom audits:** [Verify.lean](Verify.lean) and independent reformulation [audit/Statements.lean](audit/Statements.lean)
* **Independent small-dimension and example checks:** [audit/small_dimensions.py](audit/small_dimensions.py)

## Statements

Let $V_n=\mathbb F_2^n$, with $x\cdot y=\bigoplus_i x_i y_i$. For $f,g:V_n\to\mathbb F_2$, put

$$
W_f(y)=\sum_{x\in V_n}(-1)^{f(x)+x\cdot y},
\qquad
\Phi(f,g)=\frac{\sum_{y\in V_n} W_f(y)(-1)^{g(y)}}{(\sqrt{2^n})^3}.
$$

**Theorem A.** Suppose $n=2m$, both functions are cubic, and $W_f(y)=2^m(-1)^{g(y)}$ for every $y$. Then $f\in\mathcal{M}^\sharp$. In suitable linear coordinates,

$$
f(L(x,z))=x\cdot\pi(z)\oplus h(z)
$$

for a linear isomorphism $L:V_m\times V_m\to V_{2m}$, a permutation $\pi$ of $V_m$, and an arbitrary Boolean function $h$ on $V_m$.

**Theorem A′ (Dillon form).** Under the same hypotheses there exists an $m$-dimensional subspace $U$ such that $f$ is affine on every coset of $U$. By Dillon's $\mathcal{M}^\sharp$ criterion (*Elementary Hadamard Difference Sets*, Ph.D. thesis, Univ. of Maryland, 1974, p. 102), this is equivalent to Theorem A. Lean gives $U=L(V_m\times\lbrace 0\rbrace)$ and proves $D_vD_u f(x)=0$ for all $u,v\in U$ and all $x\in V_{2m}$.

**Theorem A₂.** If, in addition, $D_a f$ is nonaffine for every $a\ne0$, then $6\mid 2m$. The hypothesis concerns $f$ alone.

**Theorem B.** For cubic $f,g$ in any dimension, including zero,

$$
1-|\Phi(f,g)|^2\le 2^{-30} \quad\Longrightarrow\quad |\Phi(f,g)|=1.
$$

Consequently $n=2m$ and both functions belong to $\mathcal{M}^\sharp$. For a single $b\in\mathbb F_2$, the dual of $f$ is $g\oplus b$ and the dual of $g$ is $f\oplus b$. The proof of these consequences is in [Consequences.lean](CubicBentDuals/Consequences.lean).

This repository mechanizes A, A′, A₂, and B (matching the preprint [audit/CubicBentDuals.pdf](audit/CubicBentDuals.pdf), which also includes a self-contained algebraic proof of A, A′, and A₂ in the exact case $\Phi=1$). Further structural extensions such as EA-equivalence to direct sums of six-variable Rothaus class-4 blocks and deterministic sign recovery lie outside this formalization.

## Build and audit

Lean and Mathlib are pinned to **v4.35.0**. With Elan and Python 3 installed, run the following commands from the repository root. The first command obtains the precompiled Mathlib files for a fresh checkout, and the last runs the standalone zero-dependency verification of the small-dimension table ($n \le 4$), the 3- and 6-variable witnesses, and the dual degrees of Polujan and Pott's 10-variable functions $h_3^{10}, h_4^{10} \notin \mathcal{M}^\sharp$ (both of dual degree 4).

~~~sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean audit/Statements.lean
python3 audit/small_dimensions.py
~~~

[Verify.lean](Verify.lean) prints the library definitions and degree equations, checks the theorem types, and lists each proof's dependencies. [audit/Statements.lean](audit/Statements.lean) re-states all seven principal results from scratch using vanishing fourth differences and sums over $\mathbb F_2$, proves equivalence with the library definitions, and verifies their axiom dependencies independently. In both files, the dependency list contains only `propext`, `Classical.choice`, and `Quot.sound`. Import `CubicBentDuals` to use the library. All declarations below are in that namespace.

| Result | Lean declaration | Source | Verification |
| --- | --- | --- | --- |
| A | `cubic_bent_cubic_dual_mem_Msharp` | [CubicBentDuals/Classification.lean](CubicBentDuals/Classification.lean#L240) | [Verify.lean, 31–32](Verify.lean#L31-L32) |
| A′ | `cubic_bent_cubic_dual_exists_Msubspace` | [CubicBentDuals/Classification.lean](CubicBentDuals/Classification.lean#L304) | [Verify.lean, 34–35](Verify.lean#L34-L35) |
| A₂ | `radical_free_cubic_bent_cubic_dual_six_dvd` | [CubicBentDuals/Classification.lean](CubicBentDuals/Classification.lean#L649) | [Verify.lean, 37–38](Verify.lean#L37-L38) |
| B | `unit_isolation` | [CubicBentDuals/UnitIsolation.lean](CubicBentDuals/UnitIsolation.lean#L16) | [Verify.lean, 40–41](Verify.lean#L40-L41) |
| Signed check | `signed_check_gap` | [CubicBentDuals/UnitIsolation.lean](CubicBentDuals/UnitIsolation.lean#L22) | [Verify.lean, 43–44](Verify.lean#L43-L44) |
| Parity on the support | `support_parity` | [CubicBentDuals/UnitIsolation.lean](CubicBentDuals/UnitIsolation.lean#L27) | [Verify.lean, 46–47](Verify.lean#L46-L47) |
| Affine concentration | `exact_concentration` | [CubicBentDuals/UnitIsolation.lean](CubicBentDuals/UnitIsolation.lean#L34) | [Verify.lean, 49–50](Verify.lean#L49-L50) |
| B on functions and parity of the dimension | `unit_isolation_functions` | [CubicBentDuals/Consequences.lean](CubicBentDuals/Consequences.lean#L19) | [Verify.lean, 52–53](Verify.lean#L52-L53) |
| Duals and class membership | `unit_isolation_classification` | [CubicBentDuals/Consequences.lean](CubicBentDuals/Consequences.lean#L94) | [Verify.lean, 55–56](Verify.lean#L55-L56) |

## Definitions at a glance

* [`Basis n`](CubicBentDuals/Preliminaries/Vectors.lean) is `Fin n → Bool`. False and true represent $0$ and $1$. Addition is pointwise XOR (`xorVec`), `dotB` is the binary dot product, and `bDeriv f a x` is $D_a f(x)=f(x)\oplus f(x+a)$.
* [`Degree d f`](CubicBentDuals/Isolation/Degree.lean#L15) is the upper bound $\deg f\le d$. At zero it says $\forall x,y,\ f(x)=f(y)$. At $d+1$ it says $\forall a,\ \deg(D_a f)\le d$.
* [`walsh ψ y`](CubicBentDuals/Preliminaries/Walsh.lean#L51) is $\sum_x\psi(x)(-1)^{x\cdot y}$ over the integers. [`IsBentDual f g`](CubicBentDuals/Classification.lean#L24) says exactly $\forall y,\ W_f(y)=2^m(-1)^{g(y)}$. Its sign is fixed.
* [`InCompletedMM f`](CubicBentDuals/Classification.lean#L30) quantifies over a bijection $L$, requires $L(u+v)=L(u)+L(v)$, and asserts the displayed formula of A for some permutation $\pi$ and function $h$. Additivity is linearity over $\mathbb F_2$.
* [`HasNoAffineDerivative f`](CubicBentDuals/Classification.lean#L37) means $\forall a\ne0,\ \neg\mathrm{Degree}(1,D_a f)$, excluding constant derivatives as well.
* [`Phase n`](CubicBentDuals/Preliminaries/Phases.lean) is a list of monomials of arity $0$ through $3$. `phaseBit` evaluates their XOR, with empty product one. [`walshCorrelation P Q`](CubicBentDuals/Preliminaries/Walsh.lean#L101) is $\Phi(\mathrm{phaseBit}(P),\mathrm{phaseBit}(Q))$. [`degree_subst`](CubicBentDuals/Isolation/Degree.lean#L104) applied to the identity gives the degree bound. [`exists_phase_of_degree_three`](CubicBentDuals/Classification.lean#L179) proves the converse. `functionCorrelation` uses the same sum directly on Boolean functions.

### Checks and concentration

For $c,u\in V_n$, the [weight and signed check](CubicBentDuals/Isolation/Spectrum.lean) are

$$
p(c)=\Phi(f\oplus(c\cdot -),g)^2,\qquad C(u)=\sum_c(-1)^{u\cdot c}p(c).
$$

The weights sum to one. For each $u$, either $C(u)=\pm1$ or $1-C(u)^2>2^{-30}$. Every parity equation valid on a set of mass at least $1-2^{-32}$ holds on the entire support. In particular, any affine flat of that mass contains the support.

### Six-variable example

[`Six.witness`](Verify.lean#L150) uses the quadratic involution

$$
P(a,b,c)=(a+b+bc,\ b+c+ca,\ c+a+ab)
$$

over $\mathbb F_2$. Set $f(x,z)=x\cdot P(z)$ and $g(y,t)=P(y)\cdot t$. Summing over $x$ forces $z=P(y)$, giving $W_f(y,t)=8(-1)^{g(y,t)}$. Six mixed differences of $D_a f$ recover the six coordinates of $a$. If $D_a f$ is affine, they all vanish. [`Six.exact_degrees`](Verify.lean#L155) verifies that both functions have degree exactly three.
