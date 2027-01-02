# What to Read — `MarkedLengthFailure`

Guide to the Lean 4 (`v4.37.1` / Mathlib `v4.37.1`) partial formalization of
*If the Burns--Katok (1985) Conjecture Fails, the Natural Measures of Its Failure
Agree up to Constants* (version 1, Zenodo `25811285`, 323 pages).

The comments above the compared theorems name all hypotheses. All other comments
of the library, also those at the head of a file, are short descriptions. They do
not always repeat each hypothesis. What is proved is the Lean statement below the
comment.

## Architecture and Module Guide

The library consists of 6 modules under `MarkedLengthFailure/` plus the root
aggregator `MarkedLengthFailure.lean` and the public axiom check `PrintAxioms.lean`:

1. **`MarkedLengthFailure/Basic.lean`** *(unconditional, standard Lean axioms only)*:
   - Pointwise cost decomposition `pointwiseCost`, coercivity `(z⁻¹ - 1)^2 ≤ z⁻¹^2 - 1 + 2 log z`,
     and large-Jacobian control `1 + J ≤ 6 b` (`R:202`, `R:210`).
   - Hyperbolic spread inequalities `cosh((x - y)/2)^2 ≤ cosh x cosh y` and
     `∏ cosh(τ_m) ≥ cosh((τ_j - τ_i)/2)^2` (`R:213`).
   - Exact AM-GM signed spherical speed-mean inequality `2(∏ D_i^(-1/2) - 1) + ∑ (D_i - 1) ≥ 0` (`R:222`).
   - Exact Gaussian Hilbert-space squared distance formula `gaussianSqDist`, vanishing iff all
     singular values equal `1`, quadratic upper bound, and `≥ 1/5` lower bound when some `s_j ≥ 2` (`R:220`).
   - Convexity of `log cosh`, the four-loop bound `4 log cosh(δ/2) ≤ 2 log cosh a + 2 log cosh b`
     (`R:131`), and the opposite-hinge quadratic bound `(D - t)^2 / 2 ≤ η` (`R:115`).
   - Mean-stretch quadratic identity (`q = 2`) and sharp linear-plus-quadratic upper bound (`q = 1`) (`R:221`).

2. **`MarkedLengthFailure/MeasureEngines.lean`** *(unconditional, standard Lean axioms only)*:
   - `large_sphere_markov_and_moments` (`R:193`): Markov/Chebyshev sandwich and comparability of
     all moments `∫ A^q dν` for `q ≥ d`.
   - `linear_recurrence_telescope`, `dyadic_scale_contradiction`, `speed_error_absorption` (`R:212`):
     exact finite-step dyadic iteration converting two-scale contraction into `𝒟 ≤ C ϱ` and `m(η) ≥ c 𝒟`.
   - `spread_gives_strict_gap`, `strict_fraction_of_spread_event` (`R:213`):
     pointwise spread gap and integral strict-fraction deduction `𝒫 - 1 ≤ (1 - c)(∫ J_* - 1) ≤ (1 - c) 𝒟`.
   - `balanced_flux_both_signs` (`R:214`): zero signed flux with positive absolute flux on a band
     forces positive measure for both signs `±(D_i - 1) ≥ t`.
   - `truncation_overlap_integral`, `setIntegral_Icc_eq_sum_subintervals`, `bv_pigeonhole_subinterval` (`R:215`):
     exact overlap bound for truncated flux densities dominated by a common finite measure `σ₀`,
     and pigeonhole extraction of a uniform-length closed subinterval `I ⊆ [a, b]` on which the
     normalized overlap density is bounded below by `m / 4` everywhere.
   - `mean_stretch_jensen_lower`, `mean_stretch_upper_from_l2` (`R:221`).

3. **`MarkedLengthFailure/OperatorEngines.lean`** *(unconditional, standard Lean axioms only)*:
   - `orthonormal_tendsto_inner_zero`, `compact_op_tendsto_zero_on_orthonormal`,
     `essential_norm_ge_of_orthonormal` (`R:166`, Theorem C(1)): complete Hilbert-space proof
     that every compact operator annihilates every orthonormal sequence in norm, yielding
     `‖T - Q‖ ≥ c` whenever `‖T(g_n)‖ ≥ c` eventually.
   - `calderon_transference_norm_bound` (`R:166`).
   - `semidefinite_zero_diag_eq_zero`, `operator_kernel_zero_diag_eq_zero` (`R:179`).
   - `variational_green_order_iff` (`R:179`, `R:180`): Legendre square-completion equivalence
     between quadratic-form order `q_X(Φ g) ≤ q_Y(g)` and Green-operator order `Φ G_Y Φ* ≤ G_X`.
   - `frobenius_sq_eq_trace`, `dual_frame_gram_identity`, `dual_frame_trace_identity`,
     `high_freq_trace_forces_orthonormal` (`R:180`, Theorem D(3)).

4. **`MarkedLengthFailure/RigidityTests.lean`** *(unconditional, standard Lean axioms only)*:
   - `four_loops_busemann_hinge_bound`, `four_loops_asymptotic_rigidity` (`R:131`, Theorem D(1)).
   - `one_translate_one_sided_forces_zero` (`R:122`, Theorem D(2)).
   - `antipode_extrema_sum_nonneg`, `antipode_extrema_sum_upper`,
     `one_angle_small_error_forces_small_diam` (`R:115`, Theorem D(4)).
   - `geometric_shell_sum_le`, `scalar_deficit_uniform_corollary`,
     `scalar_deficit_local_shell_extraction`, `scalar_deficit_small_forces_small_diam`
     (`R:98`, `R:103`, Theorem D(5)).

5. **`MarkedLengthFailure/MainTheorems.lean`**:
   - Assembles all four headline main theorems (`theorem_A_comparable_measures`,
     `theorem_B_errors_of_both_signs`, `theorem_C_operator_gaps`, `theorem_D_isometry_tests`)
     and body theorems `thm_R193_relativemass`, `thm_R213_strictfraction` from the engines above
     and the explicit typed geometric bridge structures.

6. **`MarkedLengthFailure/Witnesses.lean`**:
   - Compiles concrete non-vacuous witnesses for every input structure in both the isometric
     regime (`hyperbolicSelfPair` and all four bridge witnesses) and the non-isometric regime
     (`nonIsometricModelPair`, `nonIsometricFailureBridge`, and `nonIsometricOperatorBridge`
     with `V_op = id` on `ℓ²(ℕ)`, yielding `witness_l2_identity_far_from_compact`), together with
     concrete numerical witnesses `one_le_arcosh_two`, `witness_pointwiseCost_pos`, and
     `witness_gaussianSqDist_pos`.

## Explicit Assumed Bridges and Open Differential-Geometric Steps

Mathlib `v4.37.1` does not yet contain closed negatively curved Riemannian manifolds,
Levi-Civita sectional curvature, Anosov geodesic flows, Jacobi fields along geodesics,
horosphere operators, or Busemann functions on universal covers. Accordingly, the
manifold-level geometric/PDE steps of this paper and its cited external inputs enter
explicitly as typed Lean structures (never as `axiom` declarations):

- **`NegCurvedMarkedPair`**: typed interface for `(M, N)` of dimension `n = d + 1 ≥ 4` with
  sectional curvatures in `[-k^2, -1]`, normalized conjugacy invariants (`𝒟_X`, `𝒟_Y`, `𝒫_X`,
  `A_X`, `J`, `J_*`, `τ_i`, `D_i`, `d_Jac`, `meanStretchInf`), and the vanishing/positivity
  characterizations of D'Ambrosio and companion work on finiteness near isometry (`[near]`, Theorem 2).
- **`FailureMeasuresBridge`**: manifold-level inputs for Theorem A — the second-Bianchi / Wu--Peng
  cutoff lower bound on `p_δ^X` (`R:193`), the `d`-th moment upper bound (`[near]`, Theorem 17),
  the two-scale pair-measure estimate (`R:212`), the spread event of measure `≥ c 𝒟` (`R:80`),
  the Jacobi-norm comparison (`R:220`), and the glued Lipschitz representative (`R:63`, `R:67`, `R:221`).
- **`TwoSignsBridge`**: manifold-level inputs for Theorem B — positive-measure realization of
  `D_i ≤ 1 - c` and `D_i ≥ 1 + c` in shrinking windows (`R:195`), the positive-time band `[a, b]`
  and flow-invariance flux balance (`R:214`), and bounded-variation regularity of truncated flux
  densities (`R:188`, `R:215`).
- **`OperatorGapsBridge`**: manifold-level inputs for Theorem C — realization of `𝒱 : L²(SN) → L²(SM)`
  with its disjoint-tube orthonormal test sequence from flow boxes (`R:41`, `R:163`, `R:166`) and
  essential-spectrum extremes of `Φ 𝒢_{Y,s} Φ* - 𝒢_{X,s}` (`R:195`).
- **`IsometryTestsBridge`**: manifold-level inputs for Theorem D — rigidity near isometry (`[near]`,
  Theorem 1), four-loop shell conjugacy approximation (`R:131`), axis-translate uniform limit to
  `±2 M_b` (`R:122`), dense-orbit Green-form duality and regular-time reduction (`R:180`),
  sphere angle-error diameter bound (`R:115`), and polar scalar-deficit shell estimate (`R:98`, `R:103`).

## Machine Verification Summary

- `lake build MarkedLengthFailure`: compiles all modules with 0 errors, 0 warnings, and 0 `sorry`.
- `lake env lean PrintAxioms.lean`: checks all 73 theorems; every declaration uses only
  `[propext, Classical.choice, Quot.sound]`, with 0 custom axioms.
- `lake env leanchecker MarkedLengthFailure`: native Lean 4 kernel replay of the compiled library.
- `nanoda_bin` (both bundled `0.4.31` and standalone `0.4.32`): independent kernel verification
  of the `leanexport` of all 73 declarations with `unpermitted_axiom_hard_error: true`.
