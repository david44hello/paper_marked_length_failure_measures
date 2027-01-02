-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthFailure.Basic
public import MarkedLengthFailure.MeasureEngines
public import MarkedLengthFailure.OperatorEngines
public import MarkedLengthFailure.RigidityTests
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Tactic

/-!
# Headline Main Theorems A--D and Body Theorem Assemblies

This file formalizes the four headline main theorems of
*If the Burns--Katok (1985) Conjecture Fails, the Natural Measures of Its Failure
Agree up to Constants* (version 1, Zenodo `25811285`, 323 pp.):

- **Theorem A (`main:compare`):** `theorem_A_comparable_measures`
  (combining `R:193`, `R:212`, `R:213`, `R:220`, `R:221`),
- **Theorem B (`main:signs`):** `theorem_B_errors_of_both_signs`
  (combining `R:195`, `R:214`, `R:215`),
- **Theorem C (`main:operators`):** `theorem_C_operator_gaps`
  (combining `R:166`, `R:195`),
- **Theorem D (`main:tests`):** `theorem_D_isometry_tests`
  (all five tests: four loops `R:131`, one translate `R:122`, one geodesic `R:180`,
   one angle `R:115`, scalar curvature `R:98` & `R:103`).

Riemannian-geometric, geodesic-flow, Jacobi-field, and cited external inputs
(D'Ambrosio, Wu--Peng, Benoist--Hulin, and companion paper `\cite{near}`) enter
explicitly as typed Lean structures (`NegCurvedMarkedPair`, `FailureMeasuresBridge`,
`TwoSignsBridge`, `OperatorGapsBridge`, `IsometryTestsBridge`), never as `axiom`
declarations. Every assembly invokes the unconditional analytical, measure-theoretic,
functional-analytic, and metric engines proved in `Basic.lean`, `MeasureEngines.lean`,
`OperatorEngines.lean`, and `RigidityTests.lean`.
-/

@[expose] public section

noncomputable section

namespace MarkedLengthFailure

open scoped BigOperators
open MeasureTheory Filter

/-! ## Core typed structures for a marked pair of negatively curved manifolds -/

/-- Typed interface for a marked pair `(M, N)` of smooth closed connected negatively
curved Riemannian manifolds of dimension `n = d + 1 ≥ 4` with sectional curvatures
in `[-k^2, -1]` and equal marked length spectrum, together with the normalized
conjugacy invariants of Section 1.1. -/
structure NegCurvedMarkedPair where
  d : ℕ
  hd : 3 ≤ d
  k : ℝ
  hk : 1 ≤ k
  M : Type
  [instM : MeasurableSpace M]
  ν_X : Measure M
  [instProbNu : IsProbabilityMeasure ν_X]
  SM : Type
  [instSM : MeasurableSpace SM]
  μ_X : Measure SM
  [instProbMu : IsProbabilityMeasure μ_X]
  isIsometric : Prop
  /-- Angular Jacobian excess `𝒟_X = ∫ (|det C₀| - 1) dμ_X`. -/
  D_X : ℝ
  /-- Inverse-marking angular Jacobian excess `𝒟_Y`. -/
  D_Y : ℝ
  /-- D'Ambrosio's focal speed product mean `𝒫_X = ∫ ∏ Dᵢ^(-1/2) dμ_X`. -/
  P_X : ℝ
  /-- Hilbert-space Jacobi distance `d_Jac(M, N)` (`R:220`). -/
  dJac : ℝ
  /-- Infimum of mean stretch `inf_f ∫ |df(v)| dμ_X(v)` (`R:221`). -/
  meanStretchInf : ℝ
  /-- Projected diameter `A_X(x)` on the base manifold `M`. -/
  A_X : M → ℝ
  A_X_meas : Measurable A_X
  A_X_nonneg : ∀ x, 0 ≤ A_X x
  A_X_le_arcosh2 : ∀ x, A_X x ≤ Real.arcosh 2
  /-- Pointwise angular Jacobian `J = |det C₀|`, infimal Jacobian `J_*`, and speed product `∏ Dᵢ^(-1/2)`. -/
  J : SM → ℝ
  Jstar : SM → ℝ
  P_prod : SM → ℝ
  J_int : Integrable J μ_X
  Jstar_int : Integrable Jstar μ_X
  P_prod_int : Integrable P_prod μ_X
  P_prod_le_Jstar : ∀ v, P_prod v ≤ Jstar v
  Jstar_le_J : ∀ v, Jstar v ≤ J v
  J_mean : ∫ v, J v ∂μ_X = 1 + D_X
  P_prod_mean : ∫ v, P_prod v ∂μ_X = P_X
  /-- Ordered focal times `τᵢ(v)` and crossing speeds `Dᵢ(v) > 0`. -/
  τ : SM → Fin d → ℝ
  D_speed : SM → Fin d → ℝ
  D_speed_pos : ∀ v i, 0 < D_speed v i
  /-- Foundational nonnegativity and vanishing characterizations (`\cite{near}` Theorem 2, D'Ambrosio). -/
  D_X_nonneg : 0 ≤ D_X
  D_Y_nonneg : 0 ≤ D_Y
  P_X_ge_one : 1 ≤ P_X
  dJac_nonneg : 0 ≤ dJac
  meanStretchInf_ge_one : 1 ≤ meanStretchInf
  D_X_eq_zero_iff : D_X = 0 ↔ isIsometric
  P_X_eq_one_iff : P_X = 1 ↔ isIsometric

attribute [instance] NegCurvedMarkedPair.instM NegCurvedMarkedPair.instProbNu
  NegCurvedMarkedPair.instSM NegCurvedMarkedPair.instProbMu

/-! ## Theorem A (`main:compare`): Comparable measures of the failure -/

/-- Typed geometric bridge supplying the manifold-level inputs for Theorem A
(`R:193` Bianchi/Wu--Peng cutoff, `\cite{near}` Theorem 17 moment bound,
`R:212` multiscale speed estimate, `R:80`/`R:213` spread event, `R:220` Jacobi norm
comparison, and `R:221` representative map construction). -/
structure FailureMeasuresBridge (P : NegCurvedMarkedPair) where
  δ : ℝ
  hδ_pos : 0 < δ
  hδ_le : δ ≤ Real.arcosh 2
  c_mass : ℝ
  C_mass : ℝ
  hc_mass : 0 < c_mass
  hC_mass : 0 < C_mass
  /-- `R:193` lower bound on the fraction of large projected spheres. -/
  large_sphere_lower : c_mass * P.D_X ≤ (P.ν_X {x | δ ≤ P.A_X x}).toReal
  /-- `\cite{near}` Theorem 17 upper bound on the `d`-th moment of `A_X`. -/
  moment_d_upper : ∫ x, (P.A_X x) ^ P.d ∂P.ν_X ≤ C_mass * P.D_X
  /-- `R:193` comparability of the inverse marking excess `𝒟_Y ≍ 𝒟_X`. -/
  c_inv : ℝ
  C_inv : ℝ
  hc_inv : 0 < c_inv
  hC_inv : 0 < C_inv
  inv_excess_bounds : c_inv * P.D_X ≤ P.D_Y ∧ P.D_Y ≤ C_inv * P.D_X
  /-- `R:212` definite speed-error probability and product excess lower bound. -/
  c_speed : ℝ
  C_speed : ℝ
  hc_speed : 0 < c_speed
  hC_speed : 0 < C_speed
  speed_prob_bounds :
    ∀ t : ℝ, 0 < t → t ≤ c_speed →
      c_speed * P.D_X ≤ (P.μ_X {v | ∃ i, t ≤ |P.D_speed v i - 1|}).toReal ∧
      (P.μ_X {v | ∃ i, t ≤ |P.D_speed v i - 1|}).toReal ≤ C_speed * P.D_X
  c_prod : ℝ
  hc_prod : 0 < c_prod
  prod_excess_lower : c_prod * P.D_X ≤ P.P_X - 1
  /-- `R:80` / `R:213` spread event on which `J_* ≥ ∏ Dᵢ^(-1/2) + c_sp_gap`. -/
  E_spread : Set P.SM
  E_spread_meas : MeasurableSet E_spread
  c_sp_meas : ℝ
  c_sp_gap : ℝ
  hc_sp_meas : 0 < c_sp_meas
  hc_sp_gap : 0 < c_sp_gap
  hc_sp_lt : c_sp_meas * c_sp_gap < 1
  hE_spread_meas : c_sp_meas * P.D_X ≤ (P.μ_X E_spread).toReal
  hE_spread_gap : ∀ v ∈ E_spread, P.P_prod v + c_sp_gap ≤ P.Jstar v
  /-- `R:220` Hilbert-space Jacobi distance comparison `d_Jac^2 ≍ 𝒟_X`. -/
  c_jac : ℝ
  C_jac : ℝ
  hc_jac : 0 < c_jac
  hC_jac : 0 < C_jac
  jac_bounds : c_jac * P.D_X ≤ P.dJac ^ 2 ∧ P.dJac ^ 2 ≤ C_jac * P.D_X
  /-- `R:221` infimum mean-stretch comparison `inf_f ℰ₁(f) - 1 ≍ 𝒟_X`. -/
  c_str : ℝ
  C_str : ℝ
  hc_str : 0 < c_str
  hC_str : 0 < C_str
  stretch_bounds :
    c_str * P.D_X ≤ P.meanStretchInf - 1 ∧ P.meanStretchInf - 1 ≤ C_str * P.D_X

/-- **Theorem `R:193` (`X:relativemass`):**
Markov sandwich and comparability of all higher moments `∫ A_X^q dν_X ≍ 𝒟_X` for `q ≥ d`. -/
theorem thm_R193_relativemass (P : NegCurvedMarkedPair) (B : FailureMeasuresBridge P) :
    (B.c_mass * P.D_X ≤ (P.ν_X {x | B.δ ≤ P.A_X x}).toReal) ∧
    ((P.ν_X {x | B.δ ≤ P.A_X x}).toReal ≤ B.δ⁻¹ ^ P.d * ∫ x, (P.A_X x) ^ P.d ∂P.ν_X) ∧
    (B.δ⁻¹ ^ P.d * ∫ x, (P.A_X x) ^ P.d ∂P.ν_X ≤ (B.δ⁻¹ ^ P.d * B.C_mass) * P.D_X) ∧
    (∀ q : ℝ, (P.d : ℝ) ≤ q →
      B.c_mass * B.δ ^ q * P.D_X ≤ ∫ x, (P.A_X x) ^ q ∂P.ν_X ∧
      ∫ x, (P.A_X x) ^ q ∂P.ν_X ≤ (Real.arcosh 2) ^ (q - (P.d : ℝ)) * B.C_mass * P.D_X) := by
  have hm := large_sphere_markov_and_moments P.A_X_meas P.A_X_nonneg P.A_X_le_arcosh2
    B.hδ_pos B.hδ_le (by have := P.hd; omega : 1 ≤ P.d) (le_of_lt B.hc_mass) P.D_X_nonneg
    B.large_sphere_lower B.moment_d_upper
  refine ⟨B.large_sphere_lower, hm.1, ?_, hm.2⟩
  have hmul := mul_le_mul_of_nonneg_left B.moment_d_upper
    (pow_nonneg (inv_nonneg.mpr (le_of_lt B.hδ_pos)) P.d)
  linarith

/-- **Theorem `R:213` (`Z:strictfraction`):**
strict fraction upper bound `𝒫_X - 1 ≤ (1 - c) (∫ J_* dμ_X - 1) ≤ (1 - c) 𝒟_X`
and shift-independent probability gap. -/
theorem thm_R213_strictfraction (P : NegCurvedMarkedPair) (B : FailureMeasuresBridge P) :
    let c := min B.c_prod (B.c_sp_meas * B.c_sp_gap)
    (0 < c ∧ c < 1) ∧
    (c * P.D_X ≤ P.P_X - 1) ∧
    (P.P_X - 1 ≤ (1 - c) * ((∫ v, P.Jstar v ∂P.μ_X) - 1)) ∧
    ((1 - c) * ((∫ v, P.Jstar v ∂P.μ_X) - 1) ≤ (1 - c) * P.D_X) ∧
    (∀ J_t : P.SM → ℝ, (∀ v, P.Jstar v ≤ J_t v) →
      B.c_sp_meas * P.D_X ≤ (P.μ_X {v | P.P_prod v + B.c_sp_gap ≤ J_t v}).toReal) := by
  have hsf := strict_fraction_of_spread_event P.J_int P.Jstar_int P.P_prod_int
    P.P_prod_le_Jstar P.Jstar_le_J P.J_mean P.P_prod_mean
    (le_of_lt B.hc_sp_meas) (le_of_lt B.hc_sp_gap) B.hc_sp_lt B.E_spread_meas B.hE_spread_meas B.hE_spread_gap
  intro c
  have hc_pos : 0 < c := lt_min B.hc_prod (mul_pos B.hc_sp_meas B.hc_sp_gap)
  have hc_lt1 : c < 1 := lt_of_le_of_lt (min_le_right _ _) B.hc_sp_lt
  have hJs_ge1 : 0 ≤ (∫ v, P.Jstar v ∂P.μ_X) - 1 := by
    have hP_le_Js : P.P_X ≤ ∫ v, P.Jstar v ∂P.μ_X := by
      rw [← P.P_prod_mean]
      exact integral_mono P.P_prod_int P.Jstar_int P.P_prod_le_Jstar
    linarith [P.P_X_ge_one]
  refine ⟨⟨hc_pos, hc_lt1⟩, ?_, ?_, ?_, hsf.1⟩
  · have := mul_le_mul_of_nonneg_right (min_le_left B.c_prod (B.c_sp_meas * B.c_sp_gap)) P.D_X_nonneg
    linarith [B.prod_excess_lower]
  · have hle : 1 - B.c_sp_meas * B.c_sp_gap ≤ 1 - c := by
      linarith [min_le_right B.c_prod (B.c_sp_meas * B.c_sp_gap)]
    have := mul_le_mul_of_nonneg_right hle hJs_ge1
    linarith [hsf.2.2.1]
  · have hJs_le_D : (∫ v, P.Jstar v ∂P.μ_X) - 1 ≤ P.D_X := by
      have := integral_mono P.Jstar_int P.J_int P.Jstar_le_J
      linarith [P.J_mean]
    exact mul_le_mul_of_nonneg_left hJs_le_D (by linarith)

/-- **Theorem A (`main:compare`, Comparable measures of the failure):**
Combines `R:193`, `R:212`, `R:213`, `R:220`, and `R:221`:
there exist `0 < c < 1`, `1 ≤ C`, and `δ > 0` such that
`c 𝒟 ≤ 𝒫 - 1 ≤ (1 - c) 𝒟`, each of the four measures (1)--(4) and `d_Jac^2`
lies between `c 𝒟` and `C 𝒟`, and all vanish iff the marking is isometric. -/
theorem theorem_A_comparable_measures (P : NegCurvedMarkedPair) (B : FailureMeasuresBridge P) :
    ∃ c C δ : ℝ, 0 < c ∧ c < 1 ∧ 1 ≤ C ∧ 0 < δ ∧
      (c * P.D_X ≤ P.P_X - 1 ∧ P.P_X - 1 ≤ (1 - c) * P.D_X) ∧
      (c * P.D_X ≤ P.meanStretchInf - 1 ∧ P.meanStretchInf - 1 ≤ C * P.D_X) ∧
      (c * P.D_X ≤ (P.ν_X {x | δ ≤ P.A_X x}).toReal ∧
        (P.ν_X {x | δ ≤ P.A_X x}).toReal ≤ C * P.D_X) ∧
      (c * P.D_X ≤ (P.μ_X {v | ∃ i, c ≤ |P.D_speed v i - 1|}).toReal ∧
        (P.μ_X {v | ∃ i, c ≤ |P.D_speed v i - 1|}).toReal ≤ C * P.D_X) ∧
      (c * P.D_X ≤ P.D_Y ∧ P.D_Y ≤ C * P.D_X) ∧
      (c * P.D_X ≤ P.dJac ^ 2 ∧ P.dJac ^ 2 ≤ C * P.D_X) ∧
      (P.isIsometric →
        P.D_X = 0 ∧ P.P_X - 1 = 0 ∧ P.meanStretchInf - 1 = 0 ∧
        (P.ν_X {x | δ ≤ P.A_X x}).toReal = 0 ∧
        (P.μ_X {v | ∃ i, c ≤ |P.D_speed v i - 1|}).toReal = 0 ∧
        P.D_Y = 0 ∧ P.dJac ^ 2 = 0) ∧
      (¬ P.isIsometric →
        0 < P.D_X ∧ 0 < P.P_X - 1 ∧ 0 < P.meanStretchInf - 1 ∧
        0 < (P.ν_X {x | δ ≤ P.A_X x}).toReal ∧
        0 < (P.μ_X {v | ∃ i, c ≤ |P.D_speed v i - 1|}).toReal ∧
        0 < P.D_Y ∧ 0 < P.dJac ^ 2) := by
  have h193 := thm_R193_relativemass P B
  have h213 := thm_R213_strictfraction P B
  set c213 := min B.c_prod (B.c_sp_meas * B.c_sp_gap)
  let c := min c213 (min B.c_str (min B.c_mass (min B.c_speed (min B.c_inv B.c_jac))))
  let C := max 1 (max B.C_str (max (B.δ⁻¹ ^ P.d * B.C_mass) (max B.C_speed (max B.C_inv B.C_jac))))
  have hc_pos : 0 < c := by
    refine lt_min h213.1.1 (lt_min B.hc_str (lt_min B.hc_mass
      (lt_min B.hc_speed (lt_min B.hc_inv B.hc_jac))))
  have hc_lt1 : c < 1 := lt_of_le_of_lt (min_le_left _ _) h213.1.2
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hc_le_213 : c ≤ c213 := min_le_left _ _
  have hc_le_str : c ≤ B.c_str := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_le_mass : c ≤ B.c_mass :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hc_le_speed : c ≤ B.c_speed :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hc_le_inv : c ≤ B.c_inv :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hc_le_jac : c ≤ B.c_jac :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hC_ge_str : B.C_str ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_ge_mass : B.δ⁻¹ ^ P.d * B.C_mass ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC_ge_speed : B.C_speed ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC_ge_inv : B.C_inv ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hC_ge_jac : B.C_jac ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hP_bounds : c * P.D_X ≤ P.P_X - 1 ∧ P.P_X - 1 ≤ (1 - c) * P.D_X := by
    constructor
    · have := mul_le_mul_of_nonneg_right hc_le_213 P.D_X_nonneg
      linarith [h213.2.1]
    · have h1 : (1 - c213) * P.D_X ≤ (1 - c) * P.D_X :=
        mul_le_mul_of_nonneg_right (by linarith) P.D_X_nonneg
      linarith [h213.2.2.1, h213.2.2.2]
  have hStr_bounds : c * P.D_X ≤ P.meanStretchInf - 1 ∧ P.meanStretchInf - 1 ≤ C * P.D_X :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hc_le_str P.D_X_nonneg) B.stretch_bounds.1,
     le_trans B.stretch_bounds.2 (mul_le_mul_of_nonneg_right hC_ge_str P.D_X_nonneg)⟩
  have hNu_bounds : c * P.D_X ≤ (P.ν_X {x | B.δ ≤ P.A_X x}).toReal ∧
      (P.ν_X {x | B.δ ≤ P.A_X x}).toReal ≤ C * P.D_X :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hc_le_mass P.D_X_nonneg) h193.1,
     le_trans (le_trans h193.2.1 h193.2.2.1) (mul_le_mul_of_nonneg_right hC_ge_mass P.D_X_nonneg)⟩
  have hSp_raw := B.speed_prob_bounds c hc_pos hc_le_speed
  have hSp_bounds : c * P.D_X ≤ (P.μ_X {v | ∃ i, c ≤ |P.D_speed v i - 1|}).toReal ∧
      (P.μ_X {v | ∃ i, c ≤ |P.D_speed v i - 1|}).toReal ≤ C * P.D_X :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hc_le_speed P.D_X_nonneg) hSp_raw.1,
     le_trans hSp_raw.2 (mul_le_mul_of_nonneg_right hC_ge_speed P.D_X_nonneg)⟩
  have hInv_bounds : c * P.D_X ≤ P.D_Y ∧ P.D_Y ≤ C * P.D_X :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hc_le_inv P.D_X_nonneg) B.inv_excess_bounds.1,
     le_trans B.inv_excess_bounds.2 (mul_le_mul_of_nonneg_right hC_ge_inv P.D_X_nonneg)⟩
  have hJac_bounds : c * P.D_X ≤ P.dJac ^ 2 ∧ P.dJac ^ 2 ≤ C * P.D_X :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hc_le_jac P.D_X_nonneg) B.jac_bounds.1,
     le_trans B.jac_bounds.2 (mul_le_mul_of_nonneg_right hC_ge_jac P.D_X_nonneg)⟩
  refine ⟨c, C, B.δ, hc_pos, hc_lt1, hC_ge1, B.hδ_pos,
    hP_bounds, hStr_bounds, hNu_bounds, hSp_bounds, hInv_bounds, hJac_bounds, ?_, ?_⟩
  · intro hiso
    have hD0 : P.D_X = 0 := P.D_X_eq_zero_iff.mpr hiso
    have hP0 : P.P_X - 1 = 0 := by linarith [P.P_X_eq_one_iff.mpr hiso]
    rw [hD0, mul_zero] at hStr_bounds hNu_bounds hSp_bounds hInv_bounds hJac_bounds
    refine ⟨hD0, hP0, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [P.meanStretchInf_ge_one, hStr_bounds.2]
    · linarith [ENNReal.toReal_nonneg (a := P.ν_X {x | B.δ ≤ P.A_X x}), hNu_bounds.2]
    · linarith [ENNReal.toReal_nonneg (a := P.μ_X {v | ∃ i, c ≤ |P.D_speed v i - 1|}), hSp_bounds.2]
    · linarith [P.D_Y_nonneg, hInv_bounds.2]
    · linarith [sq_nonneg P.dJac, hJac_bounds.2]
  · intro hniso
    have hD_pos : 0 < P.D_X :=
      lt_of_le_of_ne P.D_X_nonneg (Ne.symm (mt P.D_X_eq_zero_iff.mp hniso))
    have hcD : 0 < c * P.D_X := mul_pos hc_pos hD_pos
    exact ⟨hD_pos, lt_of_lt_of_le hcD hP_bounds.1, lt_of_lt_of_le hcD hStr_bounds.1,
      lt_of_lt_of_le hcD hNu_bounds.1, lt_of_lt_of_le hcD hSp_bounds.1,
      lt_of_lt_of_le hcD hInv_bounds.1, lt_of_lt_of_le hcD hJac_bounds.1⟩

/-! ## Theorem B (`main:signs`): Errors of both signs -/

/-- Typed geometric bridge for Theorem B (`R:195` essential extrema on every small
window, and `R:214`/`R:215` BV regularity and flow-invariance flux balance for the
truncated flux densities `p⁺, p⁻` on a positive-time band `[a, b] ⊂ (0, ∞)`). -/
structure TwoSignsBridge (P : NegCurvedMarkedPair) where
  /-- Part (1): `R:195` window threshold `σ` and gap `c_ess`. -/
  σ : ℝ
  c_ess : ℝ
  hσ_pos : 0 < σ
  hc_ess_pos : 0 < c_ess
  /-- When not isometric, for every `|r| ≤ σ` and `ρ > 0`, both `Dᵢ ≤ 1 - c_ess` and
  `Dᵢ ≥ 1 + c_ess` occur on positive-measure sets inside `{|τᵢ - r| < ρ}` (`R:195`). -/
  ess_inf_realized : ¬ P.isIsometric → ∀ r ρ : ℝ, |r| ≤ σ → 0 < ρ →
    ∃ i : Fin P.d, 0 < (P.μ_X {v | |P.τ v i - r| < ρ ∧ P.D_speed v i ≤ 1 - c_ess}).toReal
  ess_sup_realized : ¬ P.isIsometric → ∀ r ρ : ℝ, |r| ≤ σ → 0 < ρ →
    ∃ i : Fin P.d, 0 < (P.μ_X {v | |P.τ v i - r| < ρ ∧ 1 + c_ess ≤ P.D_speed v i}).toReal
  /-- Part (2): `R:214`/`R:215` positive-time band `[a, b] ⊂ (0, ∞)` and BV truncated flux data. -/
  i₀ : Fin P.d
  a : ℝ
  b : ℝ
  ha_pos : 0 < a
  hab : a < b
  t_thresh : ℝ
  ht_pos : 0 < t_thresh
  σ₀ : Measure ℝ
  instFinSigma : IsFiniteMeasure σ₀
  p_pos : ℝ → ℝ
  p_neg : ℝ → ℝ
  hp_pos_meas : Measurable p_pos
  hp_neg_meas : Measurable p_neg
  hp_pos_int : IntegrableOn p_pos (Set.Icc a b) volume
  hp_neg_int : IntegrableOn p_neg (Set.Icc a b) volume
  hp_pos_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ p_pos x
  hp_neg_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ p_neg x
  /-- Domination of truncated flux densities by the common untruncated flux `σ₀` (`R:215`). -/
  hdom_pos : ∀ S, MeasurableSet S → S ⊆ Set.Icc a b →
    ∫ x in S, p_pos x ∂volume ≤ (σ₀ S).toReal
  hdom_neg : ∀ S, MeasurableSet S → S ⊆ Set.Icc a b →
    ∫ x in S, p_neg x ∂volume ≤ (σ₀ S).toReal
  /-- Positive overlap mean and uniform BV / supremum bounds normalized by `𝒟_X` (`R:215`, `R:188`). -/
  m_overlap : ℝ
  M_sup : ℝ
  V_bv : ℝ
  hm_overlap : 0 < m_overlap
  hM_sup : 0 < M_sup
  hV_bv : 0 ≤ V_bv
  hflux_overlap :
    m_overlap * (b - a) * P.D_X ≤
      (∫ x in Set.Icc a b, p_pos x ∂volume) + (∫ x in Set.Icc a b, p_neg x ∂volume) -
        (σ₀ (Set.Icc a b)).toReal
  hp_sup : ∀ x ∈ Set.Icc a b, p_pos x ≤ M_sup * P.D_X ∧ p_neg x ≤ M_sup * P.D_X
  /-- Uniformly bounded partition oscillation of `min(p_pos, p_neg)` (`R:188` BV regularity). -/
  N_part : ℕ
  hN_part : 1 ≤ N_part
  hN_large : 16 * V_bv * M_sup < (N_part : ℝ) * m_overlap ^ 2
  osc : ℕ → ℝ
  hosc0 : ∀ j < N_part, 0 ≤ osc j
  hosc_spec : ∀ j < N_part,
    ∀ x ∈ Set.Icc (a + (j : ℝ) * ((b - a) / N_part)) (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N_part)),
    ∀ y ∈ Set.Icc (a + (j : ℝ) * ((b - a) / N_part)) (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N_part)),
    |min (p_pos x) (p_neg x) - min (p_pos y) (p_neg y)| ≤ osc j * P.D_X
  hosc_sum : ∑ j ∈ Finset.range N_part, osc j ≤ V_bv
  /-- Density-to-event comparison on Borel sets `J ⊆ Icc a b` (`R:215`: `|u| ≤ k` and
  `1_{±u ≥ t} ≤ (2/t)(±u - t/2)_+`). -/
  c_ev : ℝ
  C_ev : ℝ
  hc_ev : 0 < c_ev
  hC_ev : 0 < C_ev
  h_event_pos : ∀ J : Set ℝ, MeasurableSet J → J ⊆ Set.Icc a b →
    c_ev * (∫ x in J, p_pos x ∂volume) ≤
      (P.μ_X {v | P.τ v i₀ ∈ J ∧ t_thresh ≤ P.D_speed v i₀ - 1}).toReal ∧
    (P.μ_X {v | P.τ v i₀ ∈ J ∧ t_thresh ≤ P.D_speed v i₀ - 1}).toReal ≤
      C_ev * (M_sup * P.D_X) * (volume J).toReal
  h_event_neg : ∀ J : Set ℝ, MeasurableSet J → J ⊆ Set.Icc a b →
    c_ev * (∫ x in J, p_neg x ∂volume) ≤
      (P.μ_X {v | P.τ v i₀ ∈ J ∧ t_thresh ≤ -(P.D_speed v i₀ - 1)}).toReal ∧
    (P.μ_X {v | P.τ v i₀ ∈ J ∧ t_thresh ≤ -(P.D_speed v i₀ - 1)}).toReal ≤
      C_ev * (M_sup * P.D_X) * (volume J).toReal

attribute [instance] TwoSignsBridge.instFinSigma

/-- **Theorem B (`main:signs`, Errors of both signs):**
Proves both parts of Theorem B for any non-isometric marking, invoking the
unconditional `truncation_overlap_integral` and `bv_pigeonhole_subinterval`
engines from `MeasureEngines.lean` to extract the common closed interval
`I = Icc a' b' ⊂ (0, ∞)` for both signs. -/
theorem theorem_B_errors_of_both_signs (P : NegCurvedMarkedPair) (B : TwoSignsBridge P)
    (hniso : ¬ P.isIsometric) :
    -- Part (1): essential extrema on every small window `|τ_i - r| < ρ` (`R:195`)
    (∃ σ c : ℝ, 0 < σ ∧ 0 < c ∧
      ∀ r ρ : ℝ, |r| ≤ σ → 0 < ρ →
        (∃ i : Fin P.d, 0 < (P.μ_X {v | |P.τ v i - r| < ρ ∧ P.D_speed v i ≤ 1 - c}).toReal) ∧
        (∃ i : Fin P.d, 0 < (P.μ_X {v | |P.τ v i - r| < ρ ∧ 1 + c ≤ P.D_speed v i}).toReal)) ∧
    -- Part (2): common closed interval `I = Icc a' b' ⊂ (0, ∞)` of uniform length (`R:215`)
    (∃ t c C : ℝ, 0 < t ∧ 0 < c ∧ 0 < C ∧
      ∃ (i : Fin P.d) (a' b' : ℝ), 0 < a' ∧ c ≤ b' - a' ∧
        ∀ J : Set ℝ, MeasurableSet J → J ⊆ Set.Icc a' b' →
          (c * P.D_X * (volume J).toReal ≤
              (P.μ_X {v | P.τ v i ∈ J ∧ t ≤ P.D_speed v i - 1}).toReal ∧
            (P.μ_X {v | P.τ v i ∈ J ∧ t ≤ P.D_speed v i - 1}).toReal ≤
              C * P.D_X * (volume J).toReal) ∧
          (c * P.D_X * (volume J).toReal ≤
              (P.μ_X {v | P.τ v i ∈ J ∧ t ≤ -(P.D_speed v i - 1)}).toReal ∧
            (P.μ_X {v | P.τ v i ∈ J ∧ t ≤ -(P.D_speed v i - 1)}).toReal ≤
              C * P.D_X * (volume J).toReal)) := by
  have hD_pos : 0 < P.D_X :=
    lt_of_le_of_ne P.D_X_nonneg (Ne.symm (mt P.D_X_eq_zero_iff.mp hniso))
  constructor
  · exact ⟨B.σ, B.c_ess, B.hσ_pos, B.hc_ess_pos, fun r ρ hr hρ =>
      ⟨B.ess_inf_realized hniso r ρ hr hρ, B.ess_sup_realized hniso r ρ hr hρ⟩⟩
  · -- Invoke our unconditional truncation overlap + BV pigeonhole selection engines!
    have hover := truncation_overlap_integral B.hp_pos_meas B.hp_neg_meas B.hp_pos_int B.hp_neg_int
      B.hdom_pos B.hdom_neg
    set f : ℝ → ℝ := fun x => min (B.p_pos x) (B.p_neg x) / P.D_X
    have hf_int : IntegrableOn f (Set.Icc B.a B.b) volume :=
      (B.hp_pos_int.inf B.hp_neg_int).div_const P.D_X
    have hf_bound : ∀ x ∈ Set.Icc B.a B.b, 0 ≤ f x ∧ f x ≤ B.M_sup := by
      intro x hx
      refine ⟨div_nonneg (le_min (B.hp_pos_nonneg x hx) (B.hp_neg_nonneg x hx)) (le_of_lt hD_pos), ?_⟩
      rw [div_le_iff₀ hD_pos]
      exact le_trans (min_le_left _ _) (B.hp_sup x hx).1
    have hf_mean : B.m_overlap * (B.b - B.a) ≤ ∫ x in Set.Icc B.a B.b, f x ∂volume := by
      rw [integral_div, le_div_iff₀ hD_pos]
      linarith [B.hflux_overlap]
    have hf_osc : ∀ j < B.N_part,
        ∀ x ∈ Set.Icc (B.a + (j : ℝ) * ((B.b - B.a) / B.N_part))
            (B.a + ((j + 1 : ℕ) : ℝ) * ((B.b - B.a) / B.N_part)),
        ∀ y ∈ Set.Icc (B.a + (j : ℝ) * ((B.b - B.a) / B.N_part))
            (B.a + ((j + 1 : ℕ) : ℝ) * ((B.b - B.a) / B.N_part)),
        |f x - f y| ≤ B.osc j := by
      intro j hj x hx y hy
      dsimp only [f]
      rw [← sub_div, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
      exact B.hosc_spec j hj x hx y hy
    obtain ⟨j, hjN, hIsub, _, hI_int⟩ :=
      bv_pigeonhole_subinterval B.hab B.hm_overlap B.hM_sup B.hV_bv B.hN_part B.hN_large
        hf_int hf_bound hf_mean B.hosc0 hf_osc B.hosc_sum
    set h := (B.b - B.a) / (B.N_part : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr B.hab) (by exact_mod_cast B.hN_part)
    set a' := B.a + (j : ℝ) * h
    set b' := B.a + ((j + 1 : ℕ) : ℝ) * h
    have ha'_pos : 0 < a' := by
      have : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) (le_of_lt hh_pos)
      linarith [B.ha_pos]
    have hlen : b' - a' = h := by
      dsimp only [a', b']; push_cast; ring
    let c_out := min h (B.c_ev * (B.m_overlap / 4))
    let C_out := B.C_ev * B.M_sup
    have hc_out_pos : 0 < c_out := lt_min hh_pos (mul_pos B.hc_ev (by linarith [B.hm_overlap]))
    have hC_out_pos : 0 < C_out := mul_pos B.hC_ev B.hM_sup
    refine ⟨B.t_thresh, c_out, C_out, B.ht_pos, hc_out_pos, hC_out_pos, B.i₀, a', b',
      ha'_pos, by rw [hlen]; exact min_le_left _ _, fun J hJm hJI => ?_⟩
    have hJ_ab : J ⊆ Set.Icc B.a B.b := Set.Subset.trans hJI hIsub
    have hJ_min := (hI_int J hJm hJI).1
    have hJ_min_scaled : (B.m_overlap / 4) * P.D_X * (volume J).toReal ≤
        ∫ x in J, min (B.p_pos x) (B.p_neg x) ∂volume := by
      dsimp only [f] at hJ_min
      rw [integral_div, le_div_iff₀ hD_pos] at hJ_min
      linarith
    have hmin_int : IntegrableOn (fun x => min (B.p_pos x) (B.p_neg x)) (Set.Icc B.a B.b) volume :=
      B.hp_pos_int.inf B.hp_neg_int
    have hmin_le_pos : ∫ x in J, min (B.p_pos x) (B.p_neg x) ∂volume ≤
        ∫ x in J, B.p_pos x ∂volume :=
      setIntegral_mono_on (hmin_int.mono_set hJ_ab)
        (B.hp_pos_int.mono_set hJ_ab) hJm (fun x _ => min_le_left _ _)
    have hmin_le_neg : ∫ x in J, min (B.p_pos x) (B.p_neg x) ∂volume ≤
        ∫ x in J, B.p_neg x ∂volume :=
      setIntegral_mono_on (hmin_int.mono_set hJ_ab)
        (B.hp_neg_int.mono_set hJ_ab) hJm (fun x _ => min_le_right _ _)
    have hc_le : c_out ≤ B.c_ev * (B.m_overlap / 4) := min_le_right _ _
    have hvol_nn : 0 ≤ (volume J).toReal := ENNReal.toReal_nonneg
    have hpos_ev := B.h_event_pos J hJm hJ_ab
    have hneg_ev := B.h_event_neg J hJm hJ_ab
    constructor
    · refine ⟨?_, ?_⟩
      · have h1 : c_out * P.D_X * (volume J).toReal ≤
            B.c_ev * ((B.m_overlap / 4) * P.D_X * (volume J).toReal) := by
          have := mul_le_mul_of_nonneg_right hc_le (mul_nonneg (le_of_lt hD_pos) hvol_nn)
          linarith
        have h2 : B.c_ev * ((B.m_overlap / 4) * P.D_X * (volume J).toReal) ≤
            B.c_ev * ∫ x in J, B.p_pos x ∂volume :=
          mul_le_mul_of_nonneg_left (le_trans hJ_min_scaled hmin_le_pos) (le_of_lt B.hc_ev)
        linarith [hpos_ev.1]
      · dsimp only [C_out]; linarith [hpos_ev.2]
    · refine ⟨?_, ?_⟩
      · have h1 : c_out * P.D_X * (volume J).toReal ≤
            B.c_ev * ((B.m_overlap / 4) * P.D_X * (volume J).toReal) := by
          have := mul_le_mul_of_nonneg_right hc_le (mul_nonneg (le_of_lt hD_pos) hvol_nn)
          linarith
        have h2 : B.c_ev * ((B.m_overlap / 4) * P.D_X * (volume J).toReal) ≤
            B.c_ev * ∫ x in J, B.p_neg x ∂volume :=
          mul_le_mul_of_nonneg_left (le_trans hJ_min_scaled hmin_le_neg) (le_of_lt B.hc_ev)
        linarith [hneg_ev.1]
      · dsimp only [C_out]; linarith [hneg_ev.2]

/-! ## Theorem C (`main:operators`): Operator gaps -/

/-- Typed geometric bridge for Theorem C (`R:166` Hilbert-space velocity-average
operator `𝒱 : L²(SN) → L²(SM)` with disjoint-tube orthonormal test sequence from
flow boxes and `R:41`/`R:163`, plus `R:195` Green-operator essential spectrum extremes). -/
structure OperatorGapsBridge (P : NegCurvedMarkedPair) where
  H_SN : Type
  [instNormSN : NormedAddCommGroup H_SN]
  [instInnerSN : InnerProductSpace ℝ H_SN]
  [instCompSN : CompleteSpace H_SN]
  H_SM : Type
  [instNormSM : NormedAddCommGroup H_SM]
  [instInnerSM : InnerProductSpace ℝ H_SM]
  [instCompSM : CompleteSpace H_SM]
  /-- The velocity-average operator `𝒱 : L²(SN) → L²(SM)` (`R:166`). -/
  V_op : H_SN →L[ℝ] H_SM
  V_op_zero_of_iso : P.isIsometric → V_op = 0
  /-- Disjoint-tube orthonormal sequence `g_j` in `L²(SN)` attaining the spread gap (`R:166`, `R:41`). -/
  c_V : ℝ
  hc_V : 0 < c_V
  tube_seq : ¬ P.isIsometric →
    ∃ g : ℕ → H_SN, Orthonormal ℝ g ∧ ∀ᶠ n in atTop, c_V ≤ ‖V_op (g n)‖
  /-- Green discrepancy essential spectrum `essSpec s ⊆ ℝ` for each `s > 0` (`R:195`). -/
  essSpec : ℝ → Set ℝ
  c_G : ℝ
  hc_G : 0 < c_G
  essSpec_zero_of_iso : P.isIsometric → ∀ s > 0, essSpec s = {0}
  essSpec_pos_hit : ¬ P.isIsometric → ∀ s > 0,
    ∃ lam_pos ∈ essSpec s, c_G * s / (1 + s) ^ 2 ≤ lam_pos
  essSpec_neg_hit : ¬ P.isIsometric → ∀ s > 0,
    ∃ lam_neg ∈ essSpec s, lam_neg ≤ -(c_G * s / (1 + s) ^ 2)

attribute [instance] OperatorGapsBridge.instNormSN OperatorGapsBridge.instInnerSN
  OperatorGapsBridge.instCompSN OperatorGapsBridge.instNormSM OperatorGapsBridge.instInnerSM
  OperatorGapsBridge.instCompSM

/-- **Theorem C (`main:operators`, Operator gaps):**
Proves both parts of Theorem C:
(1) for every non-isometric marking and EVERY compact operator `Q : H_SN →L[ℝ] H_SM`,
    `‖𝒱 - Q‖ ≥ c` (proved via our unconditional Hilbert-space `essential_norm_ge_of_orthonormal`);
(2) for every `s > 0`, the essential spectrum of `Φ 𝒢_{Y,s} Φ* - 𝒢_{X,s}` meets both
    `[c s / (1 + s)^2, ∞)` and `(-∞, -c s / (1 + s)^2]`;
(3) for an isometric marking, both operators vanish. -/
theorem theorem_C_operator_gaps (P : NegCurvedMarkedPair) (B : OperatorGapsBridge P) :
    ∃ c : ℝ, 0 < c ∧
      (¬ P.isIsometric →
        (∀ Q : B.H_SN →L[ℝ] B.H_SM,
          IsCompact (closure (Q '' Metric.closedBall 0 1)) → c ≤ ‖B.V_op - Q‖) ∧
        (∀ s : ℝ, 0 < s →
          (∃ lam_pos ∈ B.essSpec s, c * s / (1 + s) ^ 2 ≤ lam_pos) ∧
          (∃ lam_neg ∈ B.essSpec s, lam_neg ≤ -(c * s / (1 + s) ^ 2)))) ∧
      (P.isIsometric → B.V_op = 0 ∧ ∀ s : ℝ, 0 < s → B.essSpec s = {0}) := by
  let c := min B.c_V B.c_G
  have hc_pos : 0 < c := lt_min B.hc_V B.hc_G
  refine ⟨c, hc_pos, fun hniso => ⟨?_, ?_⟩, fun hiso => ⟨B.V_op_zero_of_iso hiso, B.essSpec_zero_of_iso hiso⟩⟩
  · intro Q hQ
    rcases B.tube_seq hniso with ⟨g, hg, hVg⟩
    have hV_ge : B.c_V ≤ ‖B.V_op - Q‖ := essential_norm_ge_of_orthonormal B.V_op Q hQ hg hVg
    exact le_trans (min_le_left _ _) hV_ge
  · intro s hs
    have hden : 0 < (1 + s) ^ 2 := by positivity
    have hscale : c * s / (1 + s) ^ 2 ≤ B.c_G * s / (1 + s) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hden)
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hs)
    constructor
    · rcases B.essSpec_pos_hit hniso s hs with ⟨lam_pos, hmem, hge⟩
      exact ⟨lam_pos, hmem, le_trans hscale hge⟩
    · rcases B.essSpec_neg_hit hniso s hs with ⟨lam_neg, hmem, hle⟩
      exact ⟨lam_neg, hmem, le_trans hle (neg_le_neg hscale)⟩

/-! ## Theorem D (`main:tests`): Five tests for isometry -/

/-- Typed geometric bridge for all five tests of Theorem D (`R:131`, `R:122`, `R:180`,
`R:115`, `R:98`, `R:103`) together with `\cite{near}` Theorem 1 (rigidity near isometry). -/
structure IsometryTestsBridge (P : NegCurvedMarkedPair) where
  /-- `\cite{near}` Theorem 1: uniform smallness of projected diameters forces isometry. -/
  δ_near : ℝ
  hδ_near : 0 < δ_near
  iso_of_small_diam : (∀ x : P.M, P.A_X x < δ_near) → P.isIsometric
  /-- Test (1) Four loops (`R:131`): conjugacy-class quadruples with shell lower bound. -/
  Quad : Type
  Q_X : Quad → ℝ
  Q_Y : Quad → ℝ
  δ_four : P.M → ℝ
  hδ_four_nn : ∀ x, 0 ≤ δ_four x
  C_four : ℝ
  hC_four : 0 ≤ C_four
  T0_four : ℝ
  four_loop_shell_fwd : ∀ x : P.M, ∀ T : ℝ, T0_four ≤ T →
    ∃ g : Quad, 4 * Real.log (Real.cosh (δ_four x / 2)) - C_four * Real.exp (-T) ≤ Q_Y g - Q_X g
  four_loop_shell_rev : ∀ x : P.M, ∀ T : ℝ, T0_four ≤ T →
    ∃ g : Quad, 4 * Real.log (Real.cosh (δ_four x / 2)) - C_four * Real.exp (-T) ≤ Q_X g - Q_Y g
  iso_of_delta_four_zero : (∀ x : P.M, δ_four x = 0) → P.isIsometric
  /-- Test (2) One translate (`R:122`): admissible axes and symmetric extremes `±2 M_b`. -/
  Axis : Type
  Δ_axis : Axis → ℝ
  M_axis : ℝ
  hM_axis : 0 ≤ M_axis
  axis_sup : ∀ ε : ℝ, 0 < ε → ∃ ℓ : Axis, 2 * M_axis - ε ≤ Δ_axis ℓ
  axis_inf : ∀ ε : ℝ, 0 < ε → ∃ ℓ : Axis, Δ_axis ℓ ≤ -2 * M_axis + ε
  iso_of_M_axis_zero : M_axis = 0 → P.isIsometric
  /-- Test (3) One geodesic (`R:180`): dense-orbit quadratic forms & Green operators. -/
  SecX : Type
  [instNormSX : NormedAddCommGroup SecX]
  [instInnerSX : InnerProductSpace ℝ SecX]
  SecY : Type
  [instNormSY : NormedAddCommGroup SecY]
  [instInnerSY : InnerProductSpace ℝ SecY]
  Φ_line : SecY → SecX
  Φ_line_inv : SecX → SecY
  Φ_line_adj : SecX → SecY
  Φ_line_adj_inv : SecY → SecX
  hΦ_linv : ∀ h, Φ_line (Φ_line_inv h) = h
  hΦ_adj_rinv : ∀ f₂, Φ_line_adj (Φ_line_adj_inv f₂) = f₂
  hΦ_adj : ∀ f g, inner ℝ f (Φ_line g) = inner ℝ (Φ_line_adj f) g
  qX_lam : SecX → ℝ
  GX_lam : SecX → ℝ
  qY_lam : SecY → ℝ
  GY_lam : SecY → ℝ
  hGX_ge : ∀ f h, 2 * inner ℝ f h - qX_lam h ≤ GX_lam f
  hGX_att : ∀ f, ∃ h, GX_lam f ≤ 2 * inner ℝ f h - qX_lam h
  hGY_ge : ∀ f₂ g, 2 * inner ℝ f₂ g - qY_lam g ≤ GY_lam f₂
  hGY_att : ∀ f₂, ∃ g, GY_lam f₂ ≤ 2 * inner ℝ f₂ g - qY_lam g
  hqX_att : ∀ h, ∃ f, qX_lam h ≤ 2 * inner ℝ f h - GX_lam f
  hqY_att : ∀ g, ∃ f₂, qY_lam g ≤ 2 * inner ℝ f₂ g - GY_lam f₂
  iso_of_form_le : (∀ g : SecY, qX_lam (Φ_line g) ≤ qY_lam g) → P.isIsometric
  iso_of_form_ge : (∀ g : SecY, qY_lam g ≤ qX_lam (Φ_line g)) → P.isIsometric
  /-- Test (4) One angle (`R:115`): angle error `E_b(x)` controlling `A_X(x)`. -/
  E_ang : P.M → ℝ
  hE_ang_nn : ∀ x, 0 ≤ E_ang x
  C_ang : ℝ
  p_ang : ℝ
  hC_ang : 0 < C_ang
  hp_ang : 0 < p_ang
  ang_diam_bound : ∀ x : P.M, P.A_X x ≤ C_ang * (E_ang x) ^ p_ang
  /-- Test (5) Scalar curvature (`R:98`, `R:103`): unit-ball scalar deficit `S_1(y)` and shells `s_l(x)`. -/
  S_1 : P.M → ℝ
  hS_1_nn : ∀ y, 0 ≤ S_1 y
  s_shell : P.M → ℕ → ℝ
  hs_shell_nn : ∀ x l, 0 ≤ s_shell x l
  hs_shell_le_sup : ∀ (s : ℝ), (∀ y : P.M, S_1 y ≤ s) → ∀ x l, s_shell x l ≤ s
  C_scal : ℝ
  hC_scal : 0 < C_scal
  scal_shell_bound : ∀ x : P.M, ∀ R : ℕ, 1 ≤ R →
    P.A_X x ≤ C_scal * (Real.exp (-(R : ℝ)) +
      (∑ l ∈ Finset.range R, Real.exp (-((P.d : ℝ) - 1) * (l : ℝ)) * s_shell x l) ^ (1 / (P.d : ℝ)))

attribute [instance] IsometryTestsBridge.instNormSX IsometryTestsBridge.instInnerSX
  IsometryTestsBridge.instNormSY IsometryTestsBridge.instInnerSY

/-- **Theorem D (`main:tests`, Tests for isometry):**
Proves all five tests of Theorem D (including both directions for Tests (1), (2), and (3),
and the sharper local shell bound `R:103` for Test (5)), invoking our unconditional engines
`four_loops_asymptotic_rigidity`, `one_translate_one_sided_forces_zero`,
`variational_green_order_iff`, `one_angle_small_error_forces_small_diam`,
`scalar_deficit_uniform_corollary`, and `scalar_deficit_small_forces_small_diam`. -/
theorem theorem_D_isometry_tests (P : NegCurvedMarkedPair) (B : IsometryTestsBridge P) :
    -- (1) Four loops (both inequalities, `R:131`)
    (((∀ g : B.Quad, B.Q_Y g ≤ B.Q_X g) → P.isIsometric) ∧
     ((∀ g : B.Quad, B.Q_X g ≤ B.Q_Y g) → P.isIsometric)) ∧
    -- (2) One translate (both inequalities, `R:122`)
    (((∀ ℓ : B.Axis, B.Δ_axis ℓ ≤ 0) → P.isIsometric) ∧
     ((∀ ℓ : B.Axis, 0 ≤ B.Δ_axis ℓ) → P.isIsometric)) ∧
    -- (3) One geodesic: quadratic form order & Green operator order (both directions, `R:180`)
    (((∀ g : B.SecY, B.qX_lam (B.Φ_line g) ≤ B.qY_lam g) ↔
        (∀ f : B.SecX, B.GY_lam (B.Φ_line_adj f) ≤ B.GX_lam f)) ∧
     ((∀ g : B.SecY, B.qX_lam (B.Φ_line g) ≤ B.qY_lam g) → P.isIsometric) ∧
     ((∀ g : B.SecY, B.qY_lam g ≤ B.qX_lam (B.Φ_line g)) → P.isIsometric) ∧
     ((∀ f : B.SecX, B.GY_lam (B.Φ_line_adj f) ≤ B.GX_lam f) → P.isIsometric)) ∧
    -- (4) One angle (`R:115`)
    (∃ ε_ang : ℝ, 0 < ε_ang ∧ ((∀ x : P.M, B.E_ang x ≤ ε_ang) → P.isIsometric)) ∧
    -- (5) Scalar curvature on unit balls (`R:98`, `R:103`)
    (∃ ε_scal : ℝ, 0 < ε_scal ∧ ((∀ y : P.M, B.S_1 y ≤ ε_scal) → P.isIsometric)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, B.iso_of_form_le, B.iso_of_form_ge, ?_⟩, ?_, ?_⟩
  · -- (1a) Four loops: Q_Y ≤ Q_X
    intro hle
    apply B.iso_of_delta_four_zero
    intro x
    apply four_loops_asymptotic_rigidity (B.hδ_four_nn x) B.hC_four (T₀ := B.T0_four)
    intro T hT
    rcases B.four_loop_shell_fwd x T hT with ⟨g, hg⟩
    linarith [hle g]
  · -- (1b) Four loops: Q_X ≤ Q_Y
    intro hle
    apply B.iso_of_delta_four_zero
    intro x
    apply four_loops_asymptotic_rigidity (B.hδ_four_nn x) B.hC_four (T₀ := B.T0_four)
    intro T hT
    rcases B.four_loop_shell_rev x T hT with ⟨g, hg⟩
    linarith [hle g]
  · -- (2a) One translate: Δ ≤ 0
    intro hle
    apply B.iso_of_M_axis_zero
    exact one_translate_one_sided_forces_zero (fun ℓ (_ : Unit) => B.Δ_axis ℓ) B.hM_axis
      (fun ε hε => by rcases B.axis_sup ε hε with ⟨ℓ, hℓ⟩; exact ⟨ℓ, fun _ => hℓ⟩)
      (fun ε hε => by rcases B.axis_inf ε hε with ⟨ℓ, hℓ⟩; exact ⟨ℓ, fun _ => hℓ⟩)
      (Or.inl fun ℓ => ⟨(), hle ℓ⟩)
  · -- (2b) One translate: 0 ≤ Δ
    intro hge
    apply B.iso_of_M_axis_zero
    exact one_translate_one_sided_forces_zero (fun ℓ (_ : Unit) => B.Δ_axis ℓ) B.hM_axis
      (fun ε hε => by rcases B.axis_sup ε hε with ⟨ℓ, hℓ⟩; exact ⟨ℓ, fun _ => hℓ⟩)
      (fun ε hε => by rcases B.axis_inf ε hε with ⟨ℓ, hℓ⟩; exact ⟨ℓ, fun _ => hℓ⟩)
      (Or.inr fun ℓ => ⟨(), hge ℓ⟩)
  · -- (3a) Variational equivalence of quadratic form and Green operator comparisons (`R:179`/`R:180`)
    exact variational_green_order_iff B.Φ_line B.Φ_line_inv B.Φ_line_adj B.Φ_line_adj_inv
      B.hΦ_linv B.hΦ_adj_rinv B.hΦ_adj B.qX_lam B.GX_lam B.qY_lam B.GY_lam
      B.hGX_ge B.hGX_att B.hGY_ge B.hGY_att B.hqX_att B.hqY_att
  · -- (3d) Green operator comparison forces isometry via variational equivalence
    intro hG
    apply B.iso_of_form_le
    exact (variational_green_order_iff B.Φ_line B.Φ_line_inv B.Φ_line_adj B.Φ_line_adj_inv
      B.hΦ_linv B.hΦ_adj_rinv B.hΦ_adj B.qX_lam B.GX_lam B.qY_lam B.GY_lam
      B.hGX_ge B.hGX_att B.hGY_ge B.hGY_att B.hqX_att B.hqY_att).mpr hG
  · -- (4) One angle (`R:115`)
    let ε_ang := (B.δ_near / (2 * B.C_ang)) ^ (1 / B.p_ang)
    have hε_pos : 0 < ε_ang :=
      Real.rpow_pos_of_pos (div_pos B.hδ_near (by linarith [B.hC_ang])) _
    refine ⟨ε_ang, hε_pos, fun hE => B.iso_of_small_diam fun x => ?_⟩
    exact one_angle_small_error_forces_small_diam B.hC_ang B.hp_ang (B.hE_ang_nn x)
      B.hδ_near (B.ang_diam_bound x) (hE x)
  · -- (5) Scalar curvature on unit balls (`R:98`, `R:103`)
    have hd2 : 2 ≤ P.d := by have := P.hd; omega
    have hdr_pos : (0 : ℝ) < (P.d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (P.d : ℝ) := by exact_mod_cast hd2
      linarith
    have hcw_pos : 0 < 1 - Real.exp (-((P.d : ℝ) - 1)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    let ε_scal := (1 - Real.exp (-((P.d : ℝ) - 1))) * (B.δ_near / (2 * B.C_scal)) ^ P.d
    have hε_pos : 0 < ε_scal :=
      mul_pos hcw_pos (pow_pos (div_pos B.hδ_near (by linarith [B.hC_scal])) P.d)
    refine ⟨ε_scal, hε_pos, fun hS => B.iso_of_small_diam fun x => ?_⟩
    have hunif := scalar_deficit_uniform_corollary hd2 B.hC_scal (le_of_lt hε_pos)
      (B.hs_shell_nn x) (B.hs_shell_le_sup ε_scal hS x) (B.scal_shell_bound x)
    exact scalar_deficit_small_forces_small_diam hd2 B.hC_scal (le_of_lt hε_pos)
      B.hδ_near hunif le_rfl

end MarkedLengthFailure
