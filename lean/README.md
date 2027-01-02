<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda.**

Partial formalization: all 4 headline main theorems (Theorems A--D, including all five isometry tests of Theorem D) are formalized and checked with zero `sorry` and zero custom `axiom` declarations (using only Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`), with the core pointwise coercivity, hyperbolic spread, AM-GM signed spherical mean, Gaussian Hilbert-space distance, higher-moment Markov comparability, multiscale dyadic finite iteration, strict-fraction spread gap, balanced signed flux, truncated-flux overlap, bounded-variation pigeonhole subinterval selection, Hilbert-space compact-operator annihilation of orthonormal sequences and essential norm lower bound, Calderón transference, zero-diagonal semidefinite kernel vanishing, Legendre variational Green-form duality, high-frequency trace orthogonality, four-loop `log cosh` convexity and asymptotic rigidity, one-translate symmetric extremum rigidity, one-angle antipode/hinge bounds, and exponential-shell scalar-deficit extraction proved unconditionally from scratch, while manifold-level Riemannian-geometric, geodesic-flow, Jacobi-field, and cited literature bridges enter explicitly as typed hypothesis structures (listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | all Lean files compile cleanly with zero `sorry`, zero warnings, and zero custom axioms | passed |
| `leanchecker` | Lean kernel replay on the full `MarkedLengthFailure` library | passed |
| `nanoda` | independent proof checker (`0.4.31` bundled and `0.4.32` standalone) run on all 73 exported theorems | passed |
<!-- LIVE-LINKS-END -->

# If the Burns--Katok (1985) Conjecture Fails, the Natural Measures of Its Failure Agree up to Constants

Theorem numbers and labels as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_marked_length_failure_measures).

**Partial formalization (Lean 4 `v4.37.1`, Mathlib `v4.37.1`).** All Lean files build cleanly with zero `sorry`, zero warnings, zero custom `axiom` declarations, and depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorem numbers and labels refer to version 1 of the paper (323 pages, 4 headline main theorems and 194 numbered body environments `R:41`--`R:234`).

No unconditional Lean proof of the manifold-level Riemannian-geometric, PDE, or geodesic-flow theorems is claimed here. External published results (D'Ambrosio, Wu--Peng, Benoist--Hulin, Biswas, Calder\'on, Coifman--Weiss, and companion work on finiteness near isometry) and unformalized differential-geometric steps of this paper enter explicitly as typed Lean hypothesis structures (`NegCurvedMarkedPair`, `FailureMeasuresBridge`, `TwoSignsBridge`, `OperatorGapsBridge`, `IsometryTestsBridge`), never as `axiom` declarations. All 198 environments (4 headline main theorems and 194 body results) and all open geometric bridges are documented transparently in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv), [`WHAT_TO_READ.md`](WHAT_TO_READ.md), and [`AUDIT.md`](AUDIT.md).

## What is proved unconditionally from Lean's three standard axioms

1. **Pointwise algebraic, hyperbolic, and coercivity engines (`MarkedLengthFailure/Basic.lean`):**
   - Pointwise cost decomposition and coercivity (`R:202`, `R:210`): `sub_one_sub_log_nonneg`, `sub_one_sub_log_eq_zero_iff`, `inv_sq_sub_one_add_two_log_ge` (`(z⁻¹ - 1)^2 ≤ z⁻¹^2 - 1 + 2 log z`), `large_J_le_mul_entropy` (`J ≤ 7(J - 1 - log J)` for `J ≥ 2`), `pointwiseCost_nonneg`, `sum_inv_sub_one_sq_le_pointwiseCost`, and `large_det_le_pointwiseCost` (`1 + J ≤ 6 b` for `J ≥ 2`).
   - Hyperbolic spread bounds (`R:213`, `R:210`): `cosh_mul_cosh_ge_sq_half_diff`, `prod_cosh_ge_sq_half_spread`, `self_le_sinh_nonneg`, and `cosh_sq_sub_one_ge_sq`.
   - Signed spherical speed mean (`R:222`): `am_gm_inv_sqrt_speed` (`0 ≤ 2(∏ D_i^(-1/2) - 1) + ∑ (D_i - 1)`) and `signed_mean_Q_lower`.
   - Gaussian Hilbert-space distance (`R:220`): `gaussianFactor_pos`, `gaussianFactor_le_one`, `gaussianFactor_eq_one_iff`, `gaussianSqDist_nonneg`, `gaussianSqDist_eq_zero_iff`, `gaussianSqDist_le_sum_sq`, and `gaussianSqDist_ge_of_large_sv` (`1/5 ≤ gaussianSqDist s` when some `s_j ≥ 2`).
   - Four-loop `log cosh` convexity and opposite-hinge bounds (`R:131`, `R:115`): `log_cosh_nonneg`, `log_cosh_eq_zero_iff`, `log_cosh_convexOn`, `four_loop_log_cosh_bound`, and `opposite_hinge_sq_bound`.
   - Mean-stretch quadratic/Taylor bounds (`R:221`): `norm_sq_eq_linear_add_sq` and `norm_le_linear_add_half_sq`.

2. **Measure-theoretic, multiscale, and bounded-variation engines (`MarkedLengthFailure/MeasureEngines.lean`):**
   - Higher-moment comparability (`R:193`): `large_sphere_markov_and_moments` proves the Markov/Chebyshev sandwich and comparability of `∫ A_X^q dν_X` for all `q ≥ d`.
   - Multiscale dyadic finite iteration (`R:212`): `linear_recurrence_telescope`, `dyadic_scale_contradiction`, and `speed_error_absorption`.
   - Strict fraction of angular Jacobian excess (`R:213`): `spread_gives_strict_gap` and `strict_fraction_of_spread_event`.
   - Balanced signed flux (`R:214`): `balanced_flux_both_signs` proves that zero signed flux with positive absolute flux on a band forces positive measure `≥ (c_1 / (4 K)) D` for both signs `±(D_i - 1) ≥ c_1 / (4 C_a)`.
   - Truncated-flux overlap and bounded-variation pigeonhole subinterval selection (`R:215`): `truncation_overlap_integral`, `setIntegral_Icc_eq_sum_subintervals`, and `bv_pigeonhole_subinterval`.
   - Mean-stretch comparison (`R:221`): `mean_stretch_jensen_lower` (all `q ≥ 1`) and `mean_stretch_upper_from_l2` (`q = 1, 2`).

3. **Hilbert-space operator, variational Green, and trace engines (`MarkedLengthFailure/OperatorEngines.lean`):**
   - Compact-operator essential norm gap (`R:166`, Theorem C(1)): `orthonormal_tendsto_inner_zero` (via Bessel's inequality), `compact_op_tendsto_zero_on_orthonormal`, `essential_norm_ge_of_orthonormal`, and `calderon_transference_norm_bound`.
   - Zero-diagonal semidefinite kernel vanishing (`R:179`): `semidefinite_zero_diag_eq_zero` and `operator_kernel_zero_diag_eq_zero`.
   - Variational Green-form / quadratic-form order duality (`R:179`, `R:180`): `variational_green_order_iff`.
   - High-frequency trace orthogonality (`R:180`, Theorem D(3)): `frobenius_sq_eq_trace`, `dual_frame_gram_identity`, `dual_frame_trace_identity`, and `high_freq_trace_forces_orthonormal`.

4. **Metric, Busemann, shell, and angle rigidity engines (`MarkedLengthFailure/RigidityTests.lean`):**
   - Four loops (`R:131`): `four_loops_busemann_hinge_bound` and `four_loops_asymptotic_rigidity`.
   - One translate (`R:122`): `one_translate_one_sided_forces_zero`.
   - One angle (`R:115`): `antipode_extrema_sum_nonneg`, `antipode_extrema_sum_upper`, and `one_angle_small_error_forces_small_diam`.
   - Scalar curvature on unit balls (`R:98`, `R:103`): `geometric_shell_sum_le`, `scalar_deficit_uniform_corollary`, `scalar_deficit_local_shell_extraction`, and `scalar_deficit_small_forces_small_diam`.

5. **Headline theorem assemblies and compiled witnesses (`MarkedLengthFailure/MainTheorems.lean`, `Witnesses.lean`):**
   - All 4 headline main theorems (`theorem_A_comparable_measures`, `theorem_B_errors_of_both_signs`, `theorem_C_operator_gaps`, `theorem_D_isometry_tests`) and body assemblies (`thm_R193_relativemass`, `thm_R213_strictfraction`), conditional on the explicit typed bridges.
   - `MarkedLengthFailure/Witnesses.lean` compiles concrete non-vacuous witnesses in both the isometric regime (`hyperbolicSelfPair`, `isometricFailureBridge`, `isometricTwoSignsBridge`, `isometricOperatorBridge`, `isometricTestsBridge`) and the non-isometric regime (`nonIsometricModelPair`, `nonIsometricFailureBridge`, `nonIsometricOperatorBridge` on `ℓ²(ℕ)`, proving `witness_l2_identity_far_from_compact`), plus standalone witnesses `witness_pointwiseCost_pos` and `witness_gaussianSqDist_pos`.

## Guide and claim map

- [`WHAT_TO_READ.md`](WHAT_TO_READ.md): proof architecture, module guide, explicit list of assumed geometric bridges and external references, and compiled witnesses.
- [`AUDIT.md`](AUDIT.md): automated verification record (`lake build`, `PrintAxioms.lean`, `leanchecker`, `nanoda 0.4.31` & `0.4.32`, source hygiene check).
- [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv): line-by-line mapping of all 4 headline main theorems and 194 numbered body environments of version 1.

## How to verify

Lean and Mathlib are pinned to `v4.37.1` (`lean-toolchain` and `lake-manifest.json`). From this directory:

```sh
lake build MarkedLengthFailure
lake env lean PrintAxioms.lean
lake env leanchecker MarkedLengthFailure
```

Expected result: `lake build MarkedLengthFailure` exits 0 with zero warnings and zero `sorry`, every `#print axioms` line in `PrintAxioms.lean` reports only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and all 73 exported theorems pass both `leanchecker` and independent `nanoda` verification.

## Rights and attribution

Copyright (C) Dave Goel 2026--now. All rights reserved for new Lean work and documentation. See [`LICENSE`](LICENSE).
