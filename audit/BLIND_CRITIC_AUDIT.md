# Alpöge B.6 Adversarial Blind-Critic Audit — DOI-81 (`unit-disk-average-degree-record`)

**Target Repository:** `/home/jrob1/projects/unit-disk-average-degree-record`  
**Target Venue:** *Discrete & Computational Geometry (DCG)*  
**Audit Date:** 2026-12-11  
**Verdict:** **CONDITIONAL SIGN-OFF** *(Zero P0 mathematical/formalization flaws; 3 P1 manuscript/framing guardrails must be respected when drafting the DCG paper.)*

---

## Executive Summary

An adversarial audit of the Lean 4.36.0 formalization (`UnitDiskAverageDegreeRecord.lean`), exact-rational verifier (`verify.py`), certificate payloads (`certs.json`, `sos_intervals_cert.json`), and proof blueprint (`PROOF_BLUEPRINT.md`) found **no P0 mathematical, geometric, analytic, boundary, or Lean-kernel flaws**. Every continuous $\mathbb{R}^2$ identity—vertex-pinned Reuleaux rotational averaging, the 2D Laguerre–Gaussian Fourier eigenfunction transform, Bochner positive-definiteness, the elementary $N=1$ gradient-Gaussian autoconvolution identity, all `AnalyticSpec` inequalities, and pointwise domination on $[0, 1]$ and $[1, \infty)$—survived independent first-principles derivation and high-precision numerical/adversarial falsification to machine/`mpmath` precision (`1e-50` to `1e-115`).

The **CONDITIONAL SIGN-OFF** reflects **three P1 manuscript-integrity requirements** (all in exposition/framing, zero in the mathematics):
1. **Explicit Trust Boundary:** Lean 4.36.0 (`Init`-only) formally verifies the algebraic certificates (`Q > 0`, `h < 0` on $[1, \infty)$, `[0, 1]` interval domination) and the finite-graph combination theorem, **conditional** on three classical $\mathbb{R}^2$ instantiations (`AnalyticSpec ℝ`, `reuleaux_clique_bound`, and `hPD`). In particular, `Q_pos_N*` and `hPD` are not connected inside Lean (no Lebesgue/Fourier inversion in `Init`). The DCG paper must state this trust boundary explicitly and provide self-contained human proofs of the three $\mathbb{R}^2$ bridges.
2. **Accurate Attribution of Esperet–Julliot–de Mesmay (`arXiv:2106.12322`) Proof Techniques:** `PROOF_BLUEPRINT.md` states `5.68 ω(G)` came `(via local 2-vertex LP + discharging)`, whereas `arXiv:2106.12322` (*TCS* 944, 2023) explicitly notes using **Fourier-analytical tools** for partial results toward the $4\omega(G)$ conjecture alongside local/discharging/Reuleaux methods. Before finalizing the DCG Related Work section, verify directly against the published TCS/arXiv PDF which exact section proves Theorem 1.8 (`5.68 ω(G)`) vs. which section uses Fourier analysis, so we do not misattribute their proof technique.
3. **Correction of `PROOF_BLUEPRINT.md` Line 39 Autoconvolution Remark:** Line 39 claims that $Q(v) = A(v)^2 + v B(v)^2$ makes $h$ "an explicit sum of 3 radial Gaussian autoconvolutions." That is imprecise for two reasons: (a) the $v B(v)^2$ term corresponds to $\xi_1^2 + \xi_2^2$, whose inverse Fourier transforms are two **non-radial** directional/gradient components $\partial_{x_1}\psi, \partial_{x_2}\psi$ (1 radial scalar + 1 vector-valued gradient autoconvolution, or 3 scalar autoconvolutions where 2 are directional); and (b) the actual certified SOS decomposition in `UnitDiskAverageDegreeRecord.lean` has the form $d_Q Q(v) = R_{\mathrm{int}}(v)(U_{\mathrm{int}}(v)^2 + V_{\mathrm{int}}(v)^2) + \mathrm{rem}_{\mathrm{int}}(v)$, not $A(v)^2 + v B(v)^2$. Do not copy line 39 verbatim into the DCG manuscript.

---

## 1. Formal & Exact-Rational Verification Runs

| Check | Command | Exit | Wall Time | Findings |
| --- | --- | --- | --- | --- |
| Lean 4.36.0 kernel | `timeout 180s elan run leanprover/lean4:v4.36.0 lean UnitDiskAverageDegreeRecord.lean` | `0` | `52.13s` | `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, `0` custom `axiom` |
| Axiom audit | `#print axioms` on all 18 exported theorems | `0` | — | Strictly `[propext, Classical.choice, Quot.sound]` on all 18 |
| Python exact verifier | `python3 verify.py` | `0` | `0.84s` | All Pass 1–4 checks pass (`N = 1, 3, 5, 13` Sturm/SOS/interval + 3 concrete UDGs) |

### Verified Certified Bounds & Exact Constants

| Cert | $\beta$ | $C$ (exact) | $h(0) = P(0)$ (exact) | Exact $C - h(0)$ | Lean Certified $c_0$ | Lean Theorem | Dyadic Intervals |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `N = 1` | `2` | `1351/250` (`5.404`) | `3679/5000` (`0.735800`) | `4.668200` | `4668/1000` (`4.668`) | `udg_avgdeg_record_N1` | `167` |
| `N = 3` | `4` | `5307/1000` (`5.307`) | `438156/600000` (`0.730260`) | `4.576740` | `4576/1000` (`4.576`) | `udg_avgdeg_record_N3` | `213` |
| `N = 5` | `6` | `5289/1000` (`5.289`) | `8783400/12000000` (`0.731950`) | `4.557050` | `4557/1000` (`4.557`) | `udg_avgdeg_record_N5` | `124` |
| **`N = 13`** | **`12`** | **`132/25` (`5.280`)** | **`4569537311539200/6227020800000000` (`0.733824`)** | **`4.546176`** | **`4546/1000` (`4.546`)** | **`udg_avgdeg_world_record_N13`** | **`324`** |

Comparison theorem `udg_strictly_beats_esperet_julliot_de_mesmay` proves `132/25 + 2/5 = 142/25` and `132/25 < 142/25` (`-0.40 ω(G)`, reducing the `1.68 ω(G)` gap above `4 ω(G)` by `0.40 / 1.68 = 23.81%`).

---

## 2. Bibliographic Verification (`arXiv:2106.12322` & Prior Art)

- **Primary Baseline Paper:**
  - **Authors:** Louis Esperet, Sébastien Julliot, and Arnaud de Mesmay
  - **Title:** *Distributed coloring and the local structure of unit-disk graphs*
  - **Preprint:** `arXiv:2106.12322` (June 2021)
  - **Conference:** *ALGOSENSORS 2021* (17th International Symposium on Algorithms and Experiments for Wireless Sensor Networks)
  - **Journal:** *Theoretical Computer Science*, Volume 944 (2023), Article 113674 (DOI: `10.1016/j.tcs.2022.10.005` — confirm exact DOI against ScienceDirect/TCS page before final bibliography freeze)
- **Key Statements Verified:**
  - **Conjecture 1.7:** Every finite unit-disk graph $G$ has average degree at most $4\omega(G)$ (tight asymptotically via uniform dense point sets, since $\operatorname{Area}(B(0, 1)) / \operatorname{Area}(B(0, 1/2)) = \pi / (\pi/4) = 4$).
  - **Theorem 1.8:** Every finite unit-disk graph $G$ has average degree at most $5.68\,\omega(G) = \frac{142}{25}\,\omega(G)$ (no negative additive constant emphasized in their headline; implies $O(\log^* n)$-round location-oblivious LOCAL coloring with $\le 5.68\,\omega(G) + 1$ colors, and location-aware $O(1)$-round coloring with $\le 4\omega(G)$ colors).
  - **Consequence of Our Record:** Replacing $5.68\,\omega(G)$ with $5.28\,\omega(G) - 4.546$ immediately yields a sharper average-degree bound (and note: any algorithmic LOCAL-model coloring corollary should only be claimed if we verify whether Esperet–Julliot–de Mesmay's $O(\log^* n)$-round algorithm uses average degree directly or a local neighborhood/maximum-degree bound!).
- **Unit-Disk Graph Convention (`≤ 1` vs `< 1`, Simple Graphs):**
  - Simple finite graphs $G = (V, E)$ with embedding $p : V \to \mathbb{R}^2$ and edges $u \sim v \iff u \ne v \land \|p_u - p_v\|_2 \le 1$ (coincident points $p_u = p_v$ for $u \ne v$ are permitted and adjacent).
  - **Equivalence of `< 1` and `≤ 1` for finite graphs:** Every finite open unit-disk graph ($\|p_u - p_v\|_2 < 1$) is also a closed unit-disk graph ($\|p'_u - p'_v\|_2 \le 1$) by uniform dilation $p'_u = p_u / M$ where $M = \max_{u \sim v} \|p_u - p_v\|_2 < 1$ (if $E \ne \emptyset$), and conversely every closed unit-disk graph is an open unit-disk graph by uniform scaling $p'_u = \frac{2}{1 + m} p_u$ where $m = \min_{u \not\sim v} \|p_u - p_v\|_2 > 1$. Hence the theorem holds identically under both conventions.
- **Prior Literature Context Verified:**
  - **Clark, Colbourn, and Johnson (1990):** Foundational complexity of unit-disk graphs (polynomial-time max clique given coordinates, NP-hardness of coloring/MIS).
  - **Peeters (1991):** *On coloring $j$-unit sphere graphs* (Tilburg Univ. tech report) — unit-disk graphs are $(3\omega(G) - 3)$-degenerate, giving $\chi(G) \le 3\omega(G) - 2$, maximum degree $\Delta(G) \le 6\omega(G) - 6$ (or $6\omega(G) - 7$ in strict variants), and average degree $< 6\omega(G) - 6$.
  - **Marathe, Breu, Hunt, Ravi, and Rosenkrantz (1995):** Sweep-line geometric ordering bounds ($\alpha(N_{\text{left}}(v)) \le 3$) for greedy algorithms on unit-disk graphs.
  - **Malesińska (1997/1998):** Lower bounds on $\chi(G)/\omega(G)$ (at least $3/2$) and disk graph chromatic structure.

---

## 3. Four-Shard Technical Audit

### Shard A: Continuous $\mathbb{R}^2$ Geometry & Reuleaux Kernel Bridge — **PASS**

- **Important Clarification on Averaging Geometry:** The proof does **not** average over translations and rotations of a Reuleaux triangle (which would produce the overlap area of two Reuleaux triangles); rather, it uses **vertex-pinned rotational averaging** around each vertex $p_u$: let $R_0 = \overline{D}(A, 1) \cap \overline{D}(B, 1) \cap \overline{D}(C, 1)$ be the closed Reuleaux triangle of constant width $1$ with vertices $A = (0, 0)$, $B = (1, 0)$, $C = (1/2, \sqrt{3}/2)$, and let $R_\theta$ be its rotation about $A = (0, 0)$ by $\theta \in [0, 2\pi)$.
- **Diameter & Clique Property:** Because $R_0$ has constant width $1$, $\operatorname{diam}(R_\theta) = 1$ (confirmed analytically and by dense boundary sampling: `max_diam = 1.000000000000000`). Thus for every $u \in V$ and every $\theta \in [0, 2\pi)$, every pair in $\{v \in V : p_v \in p_u + R_\theta\}$ has Euclidean distance $\le 1$, so it forms a clique of size $\le \omega(G)$.
- **Exact First-Principles Derivation of $K(r)$:**
  - $r = 0$: $0 = A \in R_\theta$ for all $\theta \in [0, 2\pi) \implies K(0) = 1$.
  - $r > 1$: $q \notin \overline{D}(A, 1) \implies K(r) = 0$.
  - $0 < r \le 1$: A point $q = (r\cos\phi, r\sin\phi)$ lies in $\overline{D}(B, 1) \cap \overline{D}(C, 1)$ iff $\cos\phi \ge r/2$ and $\cos(\phi - \pi/3) \ge r/2$, i.e., $\phi \in [-\arccos(r/2), \arccos(r/2)] \cap [\pi/3 - \arccos(r/2), \pi/3 + \arccos(r/2)] = [\pi/3 - \arccos(r/2), \arccos(r/2)]$ (no wrap-around mod $2\pi$ since $\arccos(r/2) \in [\pi/3, \pi/2)$). The angular width is $2\arccos(r/2) - \pi/3$. Dividing by $2\pi$ yields:
    $$K(r) = \frac{1}{\pi}\arccos\!\left(\frac{r}{2}\right) - \frac{1}{6} = \frac{1}{3} - \frac{1}{\pi}\arcsin\!\left(\frac{r}{2}\right) = A_{\mathrm{Reul0}}(r).$$
  - Boundary checks: $K(0^+) = 1/3$ (the $120^\circ = 2\pi/3$ vertex interior angle of $R_0$), $K(1) = 1/6$ (the $60^\circ = \pi/3$ opposite circular arc $BC$ on the unit circle).
- **Independent Numerical Verification (`mpmath` 60-digit precision):**
  - Exact Reuleaux area $\frac{\pi - \sqrt{3}}{2} = 0.704770923010457972467598520887\dots$ matches the polar integral $\int_0^1 2\pi r\,K(r)\,dr$ to **`7.78e-62`**.
  - Independent indicator-function bisection on $R_0$ matches $A_{\mathrm{Reul0}}(r)$ across $r \in [10^{-6}, 1]$ to **`1.59e-50`**.
  - Monte Carlo rotational averaging ($2\times 10^5$ angles) matches $K(0.5)$ and $K(0.9)$ within $5\times 10^{-4}$ sampling noise.
- **No missing factor of $2$, $\pi$, area normalization, or orientation error.**

### Shard B: Positive-Definite Laguerre–Gaussian Kernel & Bochner Bridge — **PASS**

- **Exact 2D Laguerre–Gaussian Fourier Eigenfunction Identity:**
  With $L_n(u) = \sum_{k=0}^n \frac{(-1)^k}{k!}\binom{n}{k} u^k$ (matching both `laguerreEval` in Lean and `laguerre_to_monomial` in `verify.py`) and $h(r) = \sum_{n=0}^N c_n L_n(2\beta r^2) e^{-\beta r^2}$:
  $$\widehat{h}(\xi) = \int_{\mathbb{R}^2} h(\|x\|) e^{-2\pi i x \cdot \xi}\,dx = \frac{\pi}{\beta} Q\!\left(\frac{2\pi^2}{\beta}\|\xi\|^2\right) e^{-\frac{\pi^2}{\beta}\|\xi\|^2}, \qquad Q(v) = \sum_{n=0}^N (-1)^n c_n L_n(v).$$
  - Verified analytically via the generating function $\sum_{n \ge 0} L_n(u) t^n = (1-t)^{-1}\exp(-ut/(1-t))$ for all $n \ge 0$: the sign factor $(-1)^n$ is exact.
  - Verified independently by radial Hankel $J_0$ quadrature (`scipy.integrate.quad` on $2\pi \int_0^\infty g(r) J_0(2\pi\rho r) r\,dr$) across all $n = 0, \dots, 13$ and 5 frequencies (`max error = 4.44e-16`), and for full certificates $N \in \{1, 3, 5, 13\}$ across 25 frequencies (`max error <= 2.40e-14`).
- **Positivity of $Q(v)$ & Bochner PSD Quadratic Form:**
  - Since $h \in \mathcal{S}(\mathbb{R}^2)$ (Schwartz class), Fourier inversion holds unconditionally without regularity caveats:
    $$\sum_{u, v \in V} h(\|p_u - p_v\|) = \int_{\mathbb{R}^2} \widehat{h}(\xi)\left|\sum_{u \in V} e^{2\pi i \xi \cdot p_u}\right|^2 d\xi \ge 0$$
    whenever $Q(v) \ge 0$ for all $v \ge 0$.
  - Dense scan of $Q(v)$ on $[0, 500]$ confirms strict positivity: $\min_{v \ge 0} Q_N(v) = 2.00\times 10^{-4}$ ($N=1$), $1.24\times 10^{-4}$ ($N=3$), $1.90\times 10^{-4}$ ($N=5$), $9.27\times 10^{-5}$ ($N=13$).
  - Gram matrix $[h(\|p_u - p_v\|)]$ eigenvalues across 10 random/degenerate 60-point clouds in $\mathbb{R}^2$ are $\ge -1.06\times 10^{-15}$ (floating-point zero).
- **Elementary $N=1$ Autoconvolution Identity:**
  - For `cs_1 = [46/125, 1839/5000]`, $c_0 - c_1 = 1/5000 > 0$, so $h_1(r) = \frac{1}{5000} e^{-2r^2} + \frac{1839}{2500}(1 - 2r^2)e^{-2r^2}$.
  - Both the analytic derivation and 2D numerical quadrature (`scipy.integrate.dblquad`) confirm $(1 - 2\|p-q\|^2)e^{-2\|p-q\|^2} = \frac{64}{\pi}\int_{\mathbb{R}^2} (z-p)\cdot(z-q) e^{-4\|z-p\|^2 - 4\|z-q\|^2}\,dz$ to `< 1e-10`.
- **Exact Bridge Inequality Assembly (`unit_disk_avgdeg_from_certificate`):**
  - Ordered pairs $(u, v) \in V \times V$:
    - Diagonal ($u = v$, $r = 0$): `adjIndicator = 0`, explicit term $C - h(0)$, RHS $= C \cdot K(0) - h(0) = C - h(0)$ (exact equality).
    - Coincident distinct vertices ($u \ne v$, $r = 0$): `adjIndicator = 1`, RHS $= C \cdot 1 - h(0) \ge C \cdot A_{\mathrm{Reul0}}(0) - h(0) \ge 1$ (since $A_{\mathrm{Reul0}}(0) = 1/3 \le 1$ and $C \ge 0$).
    - Edges ($u \ne v$, $0 < r \le 1$): `adjIndicator = 1`, RHS $= C \cdot A_{\mathrm{Reul0}}(r) - h(r) \ge 1$.
    - Non-edges ($u \ne v$, $r > 1$): `adjIndicator = 0`, RHS $= 0 - h(r) \ge 0$ since $h(r) \le 0$ for all $r \ge 1$.
  - Summing over all ordered pairs $(u, v)$ counts each undirected edge twice, yielding $\sum_{u \in V} \deg(u) + |V|(C - h(0)) \le C \sum_{u,v} K(\|p_u - p_v\|) - \sum_{u,v} h(\|p_u - p_v\|) \le C |V| \omega(G)$.
  - Edge cases verified: $|V| = 0$ ($0 \le 0$), $|V| = 1$ ($\omega = 1$, $0 \le h(0) \approx 0.734$), edgeless graphs ($\omega = 1$), coincident cliques $K_m$, disconnected graphs.

### Shard C: `AnalyticSpec`, Outward-Rounded Interval Arithmetic & Trust Boundary — **PASS**

- **Every `AnalyticSpec` Axiom Verified to 60–120 Digits:**
  - `pi_ge`: $31415926535 / 10^{10} = 3.1415926535 < \pi = 3.141592653589793\dots$ (margin $+8.98\times 10^{-11}$).
  - `arcsin_nonneg`, `arcsin_mono`: standard on $[0, 1/2]$.
  - `arcsin_taylor_le`: Since $a_k = \frac{(2k)!}{4^k (k!)^2 (2k+1)}$ satisfies $a_{k+1}/a_k = \frac{(2k+1)^2}{(2k+2)(2k+3)} < 1$, the geometric tail bound $\sum_{k=T}^\infty a_k x^{2k+1} \le \frac{a_T x^{2T+1}}{1 - x^2}$ is an exact theorem on $[0, 1/2]$. Verified numerically for $T \in \{0, 1, 6, 7, 10\}$.
  - `expNeg_pos`, `expNeg_zero`, `expNeg_anti`: standard on $[0, \infty)$.
  - `expNeg_le_inv_taylor` & `expNeg_ge_inv_taylor_rem`: For $y \ge 0$, $\sum_{k=0}^{M-1} y^k/k! \le e^y$, and for $0 \le y < M + 1$, $\sum_{k=M}^\infty y^k/k! \le \frac{y^M/M!}{1 - y/(M+1)}$. Verified analytically and to 120 digits for $M \in \{1, 5, 14, 22, 28, 54\}$.
- **Interval Soundness & Cover Completeness:**
  - `divFloor` and `divCeil` use Lean 4 Euclidean integer division `Int.ediv`, with outward-rounding lemmas `divFloor_mul_le` and `le_divCeil_mul` kernel-proved for all signed `Int` inputs and `b > 0`.
  - `contiguous_cover_sound` and `cover01_sound` enforce `a_0 = 0`, exact adjacency `b_i * d_{i+1} = a_{i+1} * d_i` for every consecutive pair, and `b_last = d_last > 0`. Independent Python check confirms exact total measure `1` with `0` gaps/overlaps across all 4 dyadic covers (`167`, `213`, `124`, `324` intervals).
- **Exact Trust Boundary Summary:**
  - **Kernel-Verified in Lean 4.36.0 (`Init`-only):** `OrderedField` non-vacuity (`RatModel`), Laguerre-to-monomial conversions, integer SOS proofs of $Q(v) > 0$ ($\forall v \ge 0$), shifted all-positive proofs of $P(2\beta r^2) < 0$ ($\forall r \ge 1$), `10^25` outward-rounded interval domination of $C A_{\mathrm{Reul0}}(r) - h(r) > 1$ ($\forall r \in [0, 1]$), additive constants $C - h(0) \ge c_0$, finite-graph assembly theorem, and `132/25 + 2/5 = 142/25`.
  - **Classical $\mathbb{R}^2$ Bridges (Paper Proofs, Not Formalized in `Init`-only Lean):** (1) `OrderedField ℝ` + `AnalyticSpec ℝ`; (2) Reuleaux rotational clique averaging (`UnitDiskGraphData.reuleaux_clique_bound`); (3) 2D Laguerre–Gaussian Fourier eigenfunction identity + Fourier inversion connecting `Q_pos_N*` to `hPD`.

### Shard D: Adversarial Numerical Falsification — **PASS**

- **Pointwise Radial Stress Test ($>2.2\times 10^5$ points on $[0, 10]$ per certificate):**
  - Zero violations across $r \in [0, 10]$, including boundary probes at $0, 10^{-15}, 10^{-12}, 1-10^{-15}, 1, 1+10^{-15}$:
    - `N = 1`: $\min_{[0,1]}(C A_{\mathrm{Reul0}} - h - 1) = +1.922\times 10^{-4}$ (at $r=1$), $\max_{[1,10]} P(u) = -0.7354$.
    - `N = 3`: $\min_{[0,1]} = +9.956\times 10^{-5}$ (at $r \approx 0.09531$), $\max_{[1,10]} P(u) = -6.314$.
    - `N = 5`: $\min_{[0,1]} = +2.584\times 10^{-4}$ (at $r=1$), $\max_{[1,10]} P(u) = -47.91$.
    - `N = 13`: $\min_{[0,1]} = +9.918\times 10^{-5}$ (at $r \approx 0.06847$), $\max_{[1,10]} P(u) = -1.956\times 10^4$, closest complex root of $Q_{13}$ to $(0, \infty)$ has $|\operatorname{Im}(z)| = 7.55\times 10^{-3}$ (strictly bounded away from $\mathbb{R}_{\ge 0}$).
- **Adversarial Unit-Disk Graph Suite (11 families, exact Bron–Kerbosch $\omega(G)$):**
  - Empty ($n=0$), $K_1$, edgeless ($n=10, \omega=1$), coincident clique $K_{10}$, disconnected $K_5 + K_3$, blow-up of $C_5$ ($n=30, \omega=12, \operatorname{avgdeg}=17$), blow-up of $C_7$ ($n=28, \omega=8$), dense triangular lattice ball ($n=223, \omega=13, \operatorname{avgdeg}=33.955 = 2.612\,\omega$), unit triangular lattice ($d=1$, $n=61, \omega=3$), boundary ring at $r = 1 - 10^{-6}$ ($n=22, \omega=10$), and random uniform disk cloud ($n=120, \omega=15$).
  - Every single graph satisfies `sum_K <= n * omega`, `sum_h >= 0`, the intermediate kernel inequality, and `avgdeg(G) <= 5.28 * omega(G) - 4.546` with zero violations.

---

## 4. Prioritized Findings & Action Items for the DCG Manuscript

| Severity | Finding | Required Action for DCG Draft |
| --- | --- | --- |
| **P0** | *None.* Zero mathematical, geometric, analytic, or Lean-kernel flaws found. | — |
| **P1-1** | **Trust-Boundary Transparency:** `Q_pos_N*` and `hPD` are decoupled in `Init`-only Lean; `AnalyticSpec`, `reuleaux_clique_bound`, and `hPD` are hypotheses/structures. | Include a dedicated "Scope of Formal Verification" subsection stating exactly what is kernel-checked in Lean 4 vs. what is proved by hand in the paper (`AnalyticSpec ℝ`, Reuleaux rotational averaging, 2D Laguerre–Hankel Fourier inversion). |
| **P1-2** | **Accurate Attribution of `arXiv:2106.12322`:** `PROOF_BLUEPRINT.md` cites "local 2-vertex LP + discharging" for Theorem 1.8, while `arXiv:2106.12322`'s abstract explicitly mentions Fourier-analytical tools. Also check whether their $O(\log^* n)$ LOCAL coloring algorithm depends on average degree or a stronger local bound before claiming any distributed-coloring corollary. | Verify directly against the `arXiv:2106.12322` / *TCS* 2023 text before finalizing Related Work and algorithmic remarks. |
| **P1-3** | **`PROOF_BLUEPRINT.md` Line 39 Precision:** $v B(v)^2$ corresponds to directional/gradient autoconvolutions (not purely radial), and the certified Lean SOS uses $R(v)(U^2 + V^2) + \mathrm{rem}(v)$. | Describe the certified SOS form accurately as $d_Q Q(v) = R(v)(U(v)^2 + V(v)^2) + \mathrm{rem}(v)$ with $R, \mathrm{rem}$ having nonnegative coefficients and $\mathrm{rem}(0) > 0$; for $N=1$, state the exact decomposition $h_1(r) = \frac{1}{5000} e^{-2r^2} + \frac{1839}{2500}(1 - 2r^2)e^{-2r^2}$. |
| **P2-1** | **Unused `AnalyticSpec` Fields:** `arcsin_mono` and `expNeg_anti` are true axioms of $\mathbb{R}$ but unused in `checkOneInterval_sound`. | Harmless; optionally mention in the formalization appendix or leave as-is (do not alter existing verified Lean code unless desired). |
| **P2-2** | **Unverified `5.24317582` Limit Remark:** The radial Bessel-$J_0$ LP limit quoted in `PROOF_BLUEPRINT.md` line 17 was not independently re-solved in this audit pass. | Independently verify the Bessel-$J_0$ LP limit numerically before stating any exact 8-digit LP limit figure in the DCG manuscript. |
