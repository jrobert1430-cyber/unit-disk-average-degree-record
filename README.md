# Unit-Disk Graph Average Degree World Record (`5.28 ω(G)`)

Standalone Lean 4.36.0 (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`) formal verification and exact-rational certificate suite improving the published upper bound on the average degree of finite unit-disk graphs (`arXiv:2106.12322`, Esperet–Julliot–de Mesmay, Theorem 1.8) from `(142/25) ω(G) = 5.68 ω(G)` down to `(132/25) ω(G) = 5.28 ω(G)`.

## Certified Bounds

For any finite unit-disk graph $G = (V, E)$ with clique number $\omega = \omega(G)$, rotational Reuleaux triangle averaging paired with a radial Laguerre–Gaussian positive-definite kernel proves $\sum_{u \in V} \deg(u) + |V| \cdot c_0 \le C \cdot |V| \cdot \omega(G)$:

| Degree / Scale | Exact Rational Bound | Decimal Summary | Gap Reduction vs. `4 ω` | Lean Theorem |
| --- | --- | --- | --- | --- |
| Baseline (`arXiv:2106.12322`) | `(142/25) ω(G)` | `5.680 ω(G)` | — | — |
| `N = 1`, `β = 2` | `(1351/250) ω(G) - 4668/1000` | `5.404 ω(G) - 4.668` | `16.4%` | `udg_avgdeg_record_N1` |
| `N = 3`, `β = 4` | `(5307/1000) ω(G) - 4576/1000` | `5.307 ω(G) - 4.576` | `22.2%` | `udg_avgdeg_record_N3` |
| `N = 5`, `β = 6` | `(5289/1000) ω(G) - 4557/1000` | `5.289 ω(G) - 4.557` | `23.3%` | `udg_avgdeg_record_N5` |
| **`N = 13`, `β = 12`** | **`(132/25) ω(G) - 4546/1000`** | **`5.280 ω(G) - 4.546`** | **`23.8%`** | **`udg_avgdeg_world_record_N13`** |

`udg_strictly_beats_esperet_julliot_de_mesmay` establishes the exact rational gap `132/25 + 2/5 = 142/25` (`0.40 ω(G)` strict improvement).

## Verification Instructions

### 1. Lean 4.36.0 Formal Kernel Verification

Requires `elan` with `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`; zero external Lean dependencies):

```bash
timeout 180s elan run leanprover/lean4:v4.36.0 lean UnitDiskAverageDegreeRecord.lean
```

- Exits `0` with `0` errors and `0` warnings (~46.7s wall-clock).
- Every `#print axioms` audit at the end of `UnitDiskAverageDegreeRecord.lean` uses strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

### 2. Independent Exact-Rational Python Verification

Uses only the Python 3 standard library (`fractions.Fraction`, `json`, `math`) for exact Sturm root counts, integer SOS verification, outward-rounded interval enclosures, and concrete unit-disk graph checks:

```bash
python3 verify.py
```

## Proof Architecture & Theorem Index

All declarations live in `namespace UnitDiskAverageDegreeRecord` inside `UnitDiskAverageDegreeRecord.lean` (`3,487` LOC, `221` total theorems):

- **Part 1 — Ordered Field & Non-Vacuity Model:** `OrderedField`, `RatModel`, `orderedField_nonvacuous` (constructs a concrete ordered field model over `ℚ`).
- **Part 2 — Laguerre–Gaussian Algebra, SOS & Tail Negativity:** `laguerreCombo`, `checkLaguerreMonomial`, `checkQSos`, `checkPNegShift`, `Q_pos_of_sos`, `P_neg_ge_one_of_shift`.
- **Part 3 — `10^25` Outward-Rounded Interval Arithmetic:** `AnalyticSpec` (minimal axioms for `π`, `arcsin` on `[0, 1/2]`, and `exp(-y)` on `[0, ∞)`), `checkOneInterval`, `checkOneInterval_sound`, `cover01_sound`.
- **Part 4 — Universal Finite-Graph Average-Degree Theorem:** `reuleauxKernel`, `UnitDiskGraphData`, `sumDegrees`, `unit_disk_avgdeg_from_certificate`.
- **Part 5 — Kernel-Checked Certificates (`N = 1, 3, 5, 13`):**
  - Fourier-transform positivity on `[0, ∞)`: `Q_pos_N1`, `Q_pos_N3`, `Q_pos_N5`, `Q_pos_N13`
  - Tail negativity on `[1, ∞)`: `h_neg_ge_one_N1`, `h_neg_ge_one_N3`, `h_neg_ge_one_N5`, `h_neg_ge_one_N13`
  - `[0, 1]` dyadic interval domination: `dom_01_N1`, `dom_01_N3`, `dom_01_N5`, `dom_01_N13`
  - Final average-degree bounds: `udg_avgdeg_record_N1`, `udg_avgdeg_record_N3`, `udg_avgdeg_record_N5`, `udg_avgdeg_world_record_N13`
- **Part 6 — Record Comparison:** `udg_strictly_beats_esperet_julliot_de_mesmay`.

## Repository Contents

- `UnitDiskAverageDegreeRecord.lean` — standalone Lean 4.36.0 proof and kernel-verified certificates
- `verify.py` — zero-dependency exact-rational Python verifier (`Pass 1–4`)
- `certs.json` — Laguerre–Gaussian certificate parameters (`N = 1, 3, 5, 9, 11, 13`)
- `sos_intervals_cert.json` — integer SOS witnesses and dyadic interval partitions
- `PROOF_BLUEPRINT.md` — mathematical derivation and proof mechanism notes
- `lean-toolchain`, `LICENSE`, `CITATION.cff`, `.gitignore` — toolchain and repository metadata

## Provenance & License

Authored by Josh Roberts (`@jrobert1430-cyber`) with AI-assisted discovery and Lean 4 formalization via `micro-frontier-lab`. Released under the [MIT License](LICENSE).
