# Automated Verification Audit — `MarkedLengthFailure`

- **Paper:** *If the Burns--Katok (1985) Conjecture Fails, the Natural Measures of Its Failure Agree up to Constants* (version 1, Zenodo `25811285`, commit `fdeef4141917854d7afdd3a882b9cd4e6392e3af`)
- **Lean / Mathlib toolchain:** `leanprover/lean4:v4.37.1` / `mathlib4` `v4.37.1` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- **Library root:** `MarkedLengthFailure` (8 Lean source files, all using the Lean 4 `module` system with `autoImplicit = false` and `relaxedAutoImplicit = false`)

## Automated Machine Checks

| Check | Command / Tool | Result | Notes |
| --- | --- | --- | --- |
| Full build | `lake build MarkedLengthFailure` | **PASS** (exit 0) | 7,241 jobs, 0 errors, 0 warnings, 0 `sorry` |
| Axiom audit | `lake env lean PrintAxioms.lean` | **PASS** (exit 0) | 73/73 declarations depend solely on `[propext, Classical.choice, Quot.sound]`; 0 custom `axiom` declarations |
| Lean kernel replay | `lake env leanchecker MarkedLengthFailure` | **PASS** (exit 0, ~21 s) | Full module kernel replay |
| Independent checker (`nanoda` bundled) | `nanoda_bin 0.4.31` on `leanexport` of all 73 declarations (249 MiB export, 43,011 transitive decls) | **PASS** (exit 0, ~42 s) | `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error = true` (0 typechecker errors) |
| Independent checker (`nanoda` standalone) | `nanoda_bin 0.4.32` on `leanexport` of all 73 declarations (249 MiB export, 43,011 transitive decls) | **PASS** (exit 0, ~42 s) | `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error = true` (0 typechecker errors) |
| Source hygiene check | `module` headers, line-count limits, zero `sorry`, zero `admit`, zero `native_decide`, zero `axiom`, zero internal path/name leaks | **PASS** | 8 Lean files, 0 complaints |

## Scope Summary

- **Headline main theorems covered:** 4 of 4 (`Theorem A` / `main:compare`, `Theorem B` / `main:signs`, `Theorem C` / `main:operators`, `Theorem D` / `main:tests` — all five tests, including both inequality directions where stated), all conditional on explicit typed geometric/published-literature bridge structures.
- **Total printed theorem/corollary/lemma environments in version 1:** 198 (4 headline main theorems + 194 body environments `R:41`--`R:234`), mapped line-by-line in `CLAIM_MAP.tsv`.
- **Unconditionally proved core engines (from Lean's 3 standard axioms, zero geometric assumptions):**
  - Pointwise cost decomposition & coercivity (`R:202`, `R:210`), hyperbolic spread bounds (`R:213`), AM-GM signed spherical speed mean (`R:222`), Gaussian Hilbert-space distance formula & singular-value bounds (`R:220`), four-loop `log cosh` convexity (`R:131`), opposite-hinge quadratic bound (`R:115`), and mean-stretch `q = 1, 2` bounds (`R:221`) (`Basic.lean`).
  - Higher-moment Markov comparability (`R:193`), multiscale dyadic finite iteration & speed-error absorption (`R:212`), strict-fraction spread gap (`R:213`), balanced signed flux two-sign theorem (`R:214`), truncated-flux overlap & BV pigeonhole subinterval selection (`R:215`), and mean-stretch Jensen/`L²` bounds (`R:221`) (`MeasureEngines.lean`).
  - Hilbert-space Bessel inner-product decay, compact-operator annihilation of orthonormal sequences, essential norm lower bound, and Calderón transference (`R:166`), zero-diagonal semidefinite kernel vanishing (`R:179`), Legendre variational Green-form / quadratic-form duality (`R:179`, `R:180`), and high-frequency trace orthogonality (`R:180`) (`OperatorEngines.lean`).
  - Four-loop asymptotic rigidity (`R:131`), one-translate symmetric extremum rigidity (`R:122`), one-angle antipode extrema & uniform diameter threshold (`R:115`), and exponential-shell uniform corollary + sharp local shell extraction (`R:98`, `R:103`) (`RigidityTests.lean`).
  - Concrete compiled non-vacuous witnesses in both isometric (`hyperbolicSelfPair`) and non-isometric (`nonIsometricModelPair`, `ℓ²(ℕ)` identity distance `≥ 1` from all compact operators) regimes (`Witnesses.lean`).
- **Explicit typed bridges (not `axiom`s):** `NegCurvedMarkedPair`, `FailureMeasuresBridge`, `TwoSignsBridge`, `OperatorGapsBridge`, `IsometryTestsBridge`.
