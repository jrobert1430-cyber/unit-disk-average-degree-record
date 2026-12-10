# World-Record Upper Bound on the Average Degree of Unit-Disk Graphs (`arXiv:2106.12322`)

## Problem & Frontier Status
- **Source:** Louis Esperet, Sébastien Julliot, and Arnaud de Mesmay, *Distributed coloring and the local structure of unit-disk graphs*, `arXiv:2106.12322` (*ALGOSENSORS 2021* / *Theoretical Computer Science*).
- **Formal Conjectures PR:** `#10094` (`FormalConjectures/Arxiv/2106.12322/UnitDiskAverageDegree.lean`, statement-only with `sorry`; `0` solving PRs).
- **Open Conjecture 1.7:** Every unit-disk graph $G$ satisfies $\operatorname{avgdeg}(G) \le 4\,\omega(G)$.
- **Published World Record (Theorem 1.8):** $\operatorname{avgdeg}(G) \le \frac{142}{25}\,\omega(G) = 5.68\,\omega(G)$ (via local 2-vertex LP + discharging).
- **Our New Certified World Records:**
  1. **Elementary 1-Term Gradient-Gaussian Proof ($N=1, \beta=2$, zero Fourier analysis):**
     $$\operatorname{avgdeg}(G) \le \frac{1351}{250}\,\omega(G) - 4.668 = 5.404\,\omega(G) - 4.668.$$
  2. **Degree-3 Exact Laguerre–Gaussian Certificate ($N=3, \beta=4$):**
     $$\operatorname{avgdeg}(G) \le \frac{5307}{1000}\,\omega(G) - 4.576 = 5.307\,\omega(G) - 4.576.$$
  3. **Degree-5 Exact Laguerre–Gaussian Certificate ($N=5, \beta=6$):**
     $$\operatorname{avgdeg}(G) \le \frac{5289}{1000}\,\omega(G) - 4.557 = 5.289\,\omega(G) - 4.557.$$
  4. **Degree-13 Exact Laguerre–Gaussian World Record ($N=13, \beta=12$):**
     $$\operatorname{avgdeg}(G) \le \frac{132}{25}\,\omega(G) - 4.546 = \mathbf{5.28\,\omega(G) - 4.546} < 5.28\,\omega(G),$$
     improving the published `5.68 \omega(G)` bound by an exact `0.40 \omega(G)` (reducing the gap above the conjectured `4 \omega(G)` by `23.8%`, and approaching the exact infinite-dimensional radial Bessel-$J_0$ LP limit `5.24317582`).

## Complete Proof Mechanism (Reuleaux Rotational Averaging + Cohn–Elkies Radial Positive-Definite Kernel)
Let $G = (V, E)$ be any finite unit-disk graph embedded via $p : V \to \mathbb{R}^2$ ($u \sim v \iff u \ne v \land \|p_u - p_v\| \le 1$) with clique number $\omega = \omega(G)$.

### Step 1: Rotational Reuleaux Averaging
Let $R_0 \subset \mathbb{R}^2$ be the closed Reuleaux triangle of constant width $1$ with one vertex at the origin $0$, and let $R_\theta$ be its rotation by angle $\theta \in [0, 2\pi)$. Since $\operatorname{diam}(R_\theta) = 1$, for every $u \in V$ and every $\theta \in [0, 2\pi)$, the set $\{v \in V : p_v \in p_u + R_\theta\}$ is a clique in $G$, so its cardinality is at most $\omega(G)$. Averaging over $\theta \in [0, 2\pi)$ gives:
$$\sum_{v \in V} K(\|p_u - p_v\|) = \frac{1}{2\pi} \int_0^{2\pi} |\{v \in V : p_v \in p_u + R_\theta\}|\,d\theta \le \omega(G),$$
where $K(0) = 1$, $K(r) = A_{\mathrm{Reul0}}(r) := \frac{1}{\pi}\arccos(r/2) - \frac{1}{6} = \frac{1}{3} - \frac{1}{\pi}\arcsin(r/2)$ for $0 < r \le 1$, and $K(r) = 0$ for $r > 1$. Summing over $u \in V$:
$$\sum_{u, v \in V} K(\|p_u - p_v\|) \le |V|\,\omega(G).$$

### Step 2: Positive-Definite Radial Laguerre–Gaussian Function
For integer $\beta > 0$, odd degree $N$, and rational coefficients $c_0, \dots, c_N \in \mathbb{Q}$, define:
$$h(r) := P(2\beta r^2)\, e^{-\beta r^2}, \qquad P(u) := \sum_{n=0}^N c_n L_n(u).$$
Using the exact 2D Laguerre–Gaussian Fourier eigenfunction identity
$$\int_{\mathbb{R}^2} L_n(2\beta \|x\|^2) e^{-\beta \|x\|^2} e^{-2\pi i x \cdot \xi}\,dx = \frac{\pi}{\beta} (-1)^n L_n\!\left(\frac{2\pi^2}{\beta}\|\xi\|^2\right) e^{-\frac{\pi^2}{\beta}\|\xi\|^2},$$
we obtain $\hat{h}(\xi) = \frac{\pi}{\beta} Q\!\left(\frac{2\pi^2}{\beta}\|\xi\|^2\right) e^{-\frac{\pi^2}{\beta}\|\xi\|^2}$, where $Q(v) := \sum_{n=0}^N (-1)^n c_n L_n(v) \in \mathbb{Q}[v]$.

- **For $N = 1, \beta = 2$ (Zero-Fourier Autoconvolution Form):** For pure $c_0 = c_1 = c > 0$, $h(r) = 2c(1 - 2r^2)e^{-2r^2}$ satisfies the elementary integral identity:
  $$\sum_{u, v \in V} (1 - 2\|p_u - p_v\|^2) e^{-2\|p_u - p_v\|^2} = \frac{64}{\pi}\int_{\mathbb{R}^2} \left\|\sum_{u \in V} (z - p_u) e^{-4\|z - p_u\|^2}\right\|^2 dz \ge 0.$$
- **For general odd $N$:** Whenever $Q(v) \ge 0$ for all $v \ge 0$, $\hat{h}(\xi) \ge 0$ for all $\xi \in \mathbb{R}^2$, so by Fourier inversion:
  $$\sum_{u, v \in V} h(\|p_u - p_v\|) = \int_{\mathbb{R}^2} \hat{h}(\xi)\left|\sum_{u \in V} e^{2\pi i \xi \cdot p_u}\right|^2 d\xi \ge 0.$$
  (Equivalently, since $Q(v) > 0$ on $[0, \infty)$ can be written as an exact rational sum of squares $Q(v) = A(v)^2 + v B(v)^2$, $h$ is an explicit sum of 3 radial Gaussian autoconvolutions!)

### Step 3: Pointwise Domination & Conclusion
Verify three exact rational conditions (all verified with `0` floating-point trust in `verify.py` via `fractions.Fraction`):
1. $Q(v) > 0$ for all $v \ge 0$ (exact rational Sturm sequence: `0` roots on $[0, \infty)$, $Q(0) > 0$, leading coeff $> 0$).
2. $-P(2\beta + t) > 0$ for all $t \ge 0$ (exact rational Sturm sequence: `0` roots on $[0, \infty)$, $-P(2\beta) > 0$, leading coeff $> 0$), hence $h(r) < 0$ for all $r \ge 1$.
3. $C \cdot A_{\mathrm{Reul0}}(r) - h(r) > 1$ for all $r \in [0, 1]$ (adaptive exact-rational interval arithmetic using Taylor bounds for $\arcsin(r/2)$ and $e^{-\beta r^2}$). Note at $r = 0$, $K(0) = 1 > 1/3 = A_{\mathrm{Reul0}}(0^+)$, so $C \cdot K(0) - h(0) = C - h(0) > 1 + \frac{2}{3} C$.

Summing over all $(u, v) \in V \times V$:
$$\sum_{u \in V} \deg(u) + |V|\cdot(C - h(0)) \le \sum_{u, v \in V} \big(C \cdot K(\|p_u - p_v\|) - h(\|p_u - p_v\|)\big) \le C\,|V|\,\omega(G),$$
giving $\operatorname{avgdeg}(G) \le C\,\omega(G) - (C - h(0))$.

## Lean 4.36.0 Formalization Blueprint (for Next Hop)
1. **Option A (Standalone `Init`-only Lean 4.36.0 — Zero Mathlib, fast `< 15s`):**
   - Formalize the **exact discrete rational certificate + finite graph algebraic bridge** (`UnitDiskAverageDegreeRecord.lean`) proving:
     - Exact Laguerre-to-monomial identities for `N = 1, 3, 5, 13` over `Rat`,
     - Exact rational **Sum-of-Squares decompositions** $Q(v) = \sum \lambda_i A_i(v)^2 + v \sum \mu_j B_j(v)^2 \ge 0$ ($\forall v \ge 0$) AND $-P(2\beta + t) = \sum \alpha_i C_i(t)^2 + t \sum \gamma_j D_j(t)^2 \ge 0$ ($\forall t \ge 0$) (even stronger and simpler than Sturm in Lean: 1-line `nlinarith` / pure-ring SOS witness!!),
     - Exact rational interval-arithmetic certificate on $[0, 1]$ (via exact rational Taylor bounds for $\arcsin(r/2)$ and $e^{-\beta r^2}$) proving $C \cdot A_{\mathrm{Reul0}}^{\mathrm{lo}}(r) - h^{\mathrm{hi}}(r) > 1$ across the certified dyadic partition of $[0, 1]$,
     - Abstract finite-graph theorem: given any finite graph $G$, clique bound $\sum_{u,v} K(d_{uv}) \le |V|\omega$, and PD kernel $\sum_{u,v} h(d_{uv}) \ge 0$ satisfying the pointwise bounds, $\sum_{u \in V} \deg(u) + |V|(C - h(0)) \le C |V| \omega$!
   - *(Note: If Mathlib is available in a cached Lake project, check whether we can ALSO discharge the real-analytic Gaussian autoconvolution + Reuleaux integral directly against Mathlib's `EuclideanSpace ℝ (Fin 2)` matching PR `#10094`'s exact `unitDiskGraph` signature!)*
2. **Bonus Optimization Check:** Check if $N = 15, 17, 19$ pushes the exact rational Sturm/SOS bound down to **`5.27`** or **`5.265`** (recall Bessel $J_0$ LP limit is `5.24317582`).
