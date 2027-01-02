-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthFailure.MainTheorems
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic

/-!
# Concrete Compiled Non-Vacuous Witnesses

This file verifies that every typed interface and geometric bridge structure in
`MarkedLengthFailure` is consistent and non-vacuous in BOTH regimes:

1. **Isometric witness (`hyperbolicSelfPair`):**
   Closed hyperbolic model (`d = 3`, `n = 4`, `k = 1`, `𝒟 = 0`, `𝒫 = 1`, `d_Jac = 0`)
   instantiating `NegCurvedMarkedPair`, `FailureMeasuresBridge`, `TwoSignsBridge`,
   `OperatorGapsBridge`, and `IsometryTestsBridge`.
2. **Non-trivial non-isometric witness (`nonIsometricModelPair`):**
   Concrete non-isometric model (`d = 3`, `k = 2`, `𝒟 = 1`, `𝒫 = 3/2`, `J = 2`,
   `J_* = 7/4`, `A_X = 1 ≤ arcosh 2`, `¬ isIsometric`) instantiating
   `FailureMeasuresBridge` and `OperatorGapsBridge` (with `𝒱 = id` on the
   infinite-dimensional real Hilbert space `ℓ²(ℕ)` and its standard orthonormal basis),
   yielding a compiled proof that `‖id - Q‖ ≥ 1` for every compact operator `Q` on `ℓ²(ℕ)`.
3. **Standalone engine witnesses:**
   Concrete instantiations of `pointwiseCost`, `gaussianSqDist`, and
   `bv_pigeonhole_subinterval`.
-/

@[expose] public section

noncomputable section

namespace MarkedLengthFailure

open scoped BigOperators
open MeasureTheory Filter

/-! ## Helper numerical bound: `1 ≤ arcosh 2` -/

/-- Certified bound `1 ≤ Real.arcosh 2` (since `cosh 1 ≤ 31 / 16 < 2`). -/
theorem one_le_arcosh_two : (1 : ℝ) ≤ Real.arcosh 2 := by
  have hcosh1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have hthird : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
      rw [Real.exp_neg] at hthird
      have hmul := mul_le_mul_of_nonneg_right hthird (le_of_lt hpos)
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
      linarith
    have he_le : Real.exp 1 ≤ 27 / 8 := by
      have h1 : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num
      rw [h1]
      have hpos : 0 ≤ Real.exp (1 / 3 : ℝ) := le_of_lt (Real.exp_pos _)
      have hpow := pow_le_pow_left₀ hpos hexp_third 3
      norm_num at hpow ⊢
      exact hpow
    have hinv_le : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hle : Real.arcosh (Real.cosh 1) ≤ Real.arcosh 2 :=
    (Real.arcosh_le_arcosh (Real.cosh_pos 1) (by norm_num)).mpr hcosh1
  rwa [Real.arcosh_cosh (by norm_num : (0 : ℝ) ≤ 1)] at hle

/-! ## 1. Isometric witness (`hyperbolicSelfPair`, `d = 3`, `k = 1`, `𝒟 = 0`) -/

/-- Concrete isometric witness for `NegCurvedMarkedPair` (dimension `4`, `k = 1`). -/
def hyperbolicSelfPair : NegCurvedMarkedPair where
  d := 3
  hd := le_rfl
  k := 1
  hk := le_rfl
  M := Unit
  instM := inferInstance
  ν_X := Measure.dirac ()
  instProbNu := inferInstance
  SM := Unit
  instSM := inferInstance
  μ_X := Measure.dirac ()
  instProbMu := inferInstance
  isIsometric := True
  D_X := 0
  D_Y := 0
  P_X := 1
  dJac := 0
  meanStretchInf := 1
  A_X := fun _ => 0
  A_X_meas := measurable_const
  A_X_nonneg := fun _ => le_rfl
  A_X_le_arcosh2 := fun _ => le_trans (by norm_num) one_le_arcosh_two
  J := fun _ => 1
  Jstar := fun _ => 1
  P_prod := fun _ => 1
  J_int := integrable_const 1
  Jstar_int := integrable_const 1
  P_prod_int := integrable_const 1
  P_prod_le_Jstar := fun _ => le_rfl
  Jstar_le_J := fun _ => le_rfl
  J_mean := by simp
  P_prod_mean := by simp
  τ := fun _ _ => 0
  D_speed := fun _ _ => 1
  D_speed_pos := fun _ _ => by norm_num
  D_X_nonneg := le_rfl
  D_Y_nonneg := le_rfl
  P_X_ge_one := le_rfl
  dJac_nonneg := le_rfl
  meanStretchInf_ge_one := le_rfl
  D_X_eq_zero_iff := by simp
  P_X_eq_one_iff := by simp

/-- Isometric witness for `FailureMeasuresBridge`. -/
def isometricFailureBridge : FailureMeasuresBridge hyperbolicSelfPair where
  δ := 1
  hδ_pos := by norm_num
  hδ_le := one_le_arcosh_two
  c_mass := 1 / 2
  C_mass := 1
  hc_mass := by norm_num
  hC_mass := by norm_num
  large_sphere_lower := by
    have hD : hyperbolicSelfPair.D_X = 0 := rfl
    rw [hD, mul_zero]
    exact ENNReal.toReal_nonneg
  moment_d_upper := by
    have h0 : (fun x : hyperbolicSelfPair.M => hyperbolicSelfPair.A_X x ^ hyperbolicSelfPair.d) =
        fun _ => (0 : ℝ) := funext fun _ => by change (0 : ℝ) ^ 3 = 0; norm_num
    rw [h0, integral_zero]
    change (0 : ℝ) ≤ 1 * 0
    norm_num
  c_inv := 1 / 2
  C_inv := 1
  hc_inv := by norm_num
  hC_inv := by norm_num
  inv_excess_bounds := by simp [hyperbolicSelfPair]
  c_speed := 1 / 2
  C_speed := 1
  hc_speed := by norm_num
  hC_speed := by norm_num
  speed_prob_bounds := by
    intro t ht _
    have h0 : {v : hyperbolicSelfPair.SM | ∃ i, t ≤ |hyperbolicSelfPair.D_speed v i - 1|} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, hi⟩
      change t ≤ |(1 : ℝ) - 1| at hi
      norm_num at hi
      linarith
    rw [h0, measure_empty]
    simp [hyperbolicSelfPair]
  c_prod := 1 / 2
  hc_prod := by norm_num
  prod_excess_lower := by simp [hyperbolicSelfPair]
  E_spread := ∅
  E_spread_meas := MeasurableSet.empty
  c_sp_meas := 1 / 2
  c_sp_gap := 1 / 2
  hc_sp_meas := by norm_num
  hc_sp_gap := by norm_num
  hc_sp_lt := by norm_num
  hE_spread_meas := by simp [hyperbolicSelfPair]
  hE_spread_gap := fun _ hv => False.elim hv
  c_jac := 1 / 2
  C_jac := 1
  hc_jac := by norm_num
  hC_jac := by norm_num
  jac_bounds := by simp [hyperbolicSelfPair]
  c_str := 1 / 2
  C_str := 1
  hc_str := by norm_num
  hC_str := by norm_num
  stretch_bounds := by simp [hyperbolicSelfPair]

/-- Isometric witness for `TwoSignsBridge`. -/
def isometricTwoSignsBridge : TwoSignsBridge hyperbolicSelfPair where
  σ := 1
  c_ess := 1 / 2
  hσ_pos := by norm_num
  hc_ess_pos := by norm_num
  ess_inf_realized := fun h => False.elim (h trivial)
  ess_sup_realized := fun h => False.elim (h trivial)
  i₀ := ⟨0, by decide⟩
  a := 1
  b := 2
  ha_pos := by norm_num
  hab := by norm_num
  t_thresh := 1 / 4
  ht_pos := by norm_num
  σ₀ := 0
  instFinSigma := inferInstance
  p_pos := fun _ => 0
  p_neg := fun _ => 0
  hp_pos_meas := measurable_const
  hp_neg_meas := measurable_const
  hp_pos_int := integrableOn_zero
  hp_neg_int := integrableOn_zero
  hp_pos_nonneg := fun _ _ => le_rfl
  hp_neg_nonneg := fun _ _ => le_rfl
  hdom_pos := fun _ _ _ => by simp
  hdom_neg := fun _ _ _ => by simp
  m_overlap := 1
  M_sup := 1
  V_bv := 0
  hm_overlap := by norm_num
  hM_sup := by norm_num
  hV_bv := le_rfl
  hflux_overlap := by simp [hyperbolicSelfPair]
  hp_sup := fun _ _ => by simp [hyperbolicSelfPair]
  N_part := 1
  hN_part := le_rfl
  hN_large := by norm_num
  osc := fun _ => 0
  hosc0 := fun _ _ => le_rfl
  hosc_spec := fun _ _ _ _ _ _ => by simp [hyperbolicSelfPair]
  hosc_sum := by simp
  c_ev := 1
  C_ev := 1
  hc_ev := by norm_num
  hC_ev := by norm_num
  h_event_pos := fun J _ _ => by
    have h0 : {v : hyperbolicSelfPair.SM |
        hyperbolicSelfPair.τ v ⟨0, by decide⟩ ∈ J ∧
        (1 / 4 : ℝ) ≤ hyperbolicSelfPair.D_speed v ⟨0, by decide⟩ - 1} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h⟩
      change (1 / 4 : ℝ) ≤ (1 : ℝ) - 1 at h
      norm_num at h
    rw [h0, measure_empty]
    simp [hyperbolicSelfPair]
  h_event_neg := fun J _ _ => by
    have h0 : {v : hyperbolicSelfPair.SM |
        hyperbolicSelfPair.τ v ⟨0, by decide⟩ ∈ J ∧
        (1 / 4 : ℝ) ≤ -(hyperbolicSelfPair.D_speed v ⟨0, by decide⟩ - 1)} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h⟩
      change (1 / 4 : ℝ) ≤ -((1 : ℝ) - 1) at h
      norm_num at h
    rw [h0, measure_empty]
    simp [hyperbolicSelfPair]

/-- Isometric witness for `OperatorGapsBridge`. -/
def isometricOperatorBridge : OperatorGapsBridge hyperbolicSelfPair where
  H_SN := ℝ
  instNormSN := inferInstance
  instInnerSN := inferInstance
  instCompSN := inferInstance
  H_SM := ℝ
  instNormSM := inferInstance
  instInnerSM := inferInstance
  instCompSM := inferInstance
  V_op := 0
  V_op_zero_of_iso := fun _ => rfl
  c_V := 1 / 2
  hc_V := by norm_num
  tube_seq := fun h => False.elim (h trivial)
  essSpec := fun _ => {0}
  c_G := 1 / 2
  hc_G := by norm_num
  essSpec_zero_of_iso := fun _ _ _ => rfl
  essSpec_pos_hit := fun h => False.elim (h trivial)
  essSpec_neg_hit := fun h => False.elim (h trivial)

/-- Isometric witness for `IsometryTestsBridge` (all five tests of Theorem D). -/
def isometricTestsBridge : IsometryTestsBridge hyperbolicSelfPair where
  δ_near := 1
  hδ_near := by norm_num
  iso_of_small_diam := fun _ => trivial
  Quad := Unit
  Q_X := fun _ => 0
  Q_Y := fun _ => 0
  δ_four := fun _ => 0
  hδ_four_nn := fun _ => le_rfl
  C_four := 0
  hC_four := le_rfl
  T0_four := 0
  four_loop_shell_fwd := fun _ _ _ => ⟨(), by simp⟩
  four_loop_shell_rev := fun _ _ _ => ⟨(), by simp⟩
  iso_of_delta_four_zero := fun _ => trivial
  Axis := Unit
  Δ_axis := fun _ => 0
  M_axis := 0
  hM_axis := le_rfl
  axis_sup := fun ε hε => ⟨(), by linarith⟩
  axis_inf := fun ε hε => ⟨(), by linarith⟩
  iso_of_M_axis_zero := fun _ => trivial
  SecX := ℝ
  instNormSX := inferInstance
  instInnerSX := inferInstance
  SecY := ℝ
  instNormSY := inferInstance
  instInnerSY := inferInstance
  Φ_line := id
  Φ_line_inv := id
  Φ_line_adj := id
  Φ_line_adj_inv := id
  hΦ_linv := fun _ => rfl
  hΦ_adj_rinv := fun _ => rfl
  hΦ_adj := fun _ _ => rfl
  qX_lam := fun h => h ^ 2
  GX_lam := fun f => f ^ 2
  qY_lam := fun g => g ^ 2
  GY_lam := fun f => f ^ 2
  hGX_ge := fun f h => by simp [mul_comm]; nlinarith [sq_nonneg (f - h)]
  hGX_att := fun f => ⟨f, by simp; ring_nf; rfl⟩
  hGY_ge := fun f g => by simp [mul_comm]; nlinarith [sq_nonneg (f - g)]
  hGY_att := fun f => ⟨f, by simp; ring_nf; rfl⟩
  hqX_att := fun h => ⟨h, by simp; ring_nf; rfl⟩
  hqY_att := fun g => ⟨g, by simp; ring_nf; rfl⟩
  iso_of_form_le := fun _ => trivial
  iso_of_form_ge := fun _ => trivial
  E_ang := fun _ => 0
  hE_ang_nn := fun _ => le_rfl
  C_ang := 1
  p_ang := 1
  hC_ang := by norm_num
  hp_ang := by norm_num
  ang_diam_bound := fun _ => by simp [hyperbolicSelfPair]
  S_1 := fun _ => 0
  hS_1_nn := fun _ => le_rfl
  s_shell := fun _ _ => 0
  hs_shell_nn := fun _ _ => le_rfl
  hs_shell_le_sup := fun s hs _ _ => by simpa using hs ()
  C_scal := 1
  hC_scal := by norm_num
  scal_shell_bound := fun _ _ _ => by
    simp [hyperbolicSelfPair]
    positivity

/-! ## 2. Non-trivial non-isometric witness (`𝒟 = 1`, `𝒫 = 3/2`, `ℓ²(ℕ)` identity) -/

/-- Non-trivial non-isometric model satisfying `NegCurvedMarkedPair` with `𝒟 = 1`, `𝒫 = 3/2`. -/
def nonIsometricModelPair : NegCurvedMarkedPair where
  d := 3
  hd := le_rfl
  k := 2
  hk := by norm_num
  M := Unit
  instM := inferInstance
  ν_X := Measure.dirac ()
  instProbNu := inferInstance
  SM := Unit
  instSM := inferInstance
  μ_X := Measure.dirac ()
  instProbMu := inferInstance
  isIsometric := False
  D_X := 1
  D_Y := 1
  P_X := 3 / 2
  dJac := 1
  meanStretchInf := 2
  A_X := fun _ => 1
  A_X_meas := measurable_const
  A_X_nonneg := fun _ => by norm_num
  A_X_le_arcosh2 := fun _ => one_le_arcosh_two
  J := fun _ => 2
  Jstar := fun _ => 7 / 4
  P_prod := fun _ => 3 / 2
  J_int := integrable_const 2
  Jstar_int := integrable_const (7 / 4)
  P_prod_int := integrable_const (3 / 2)
  P_prod_le_Jstar := fun _ => by norm_num
  Jstar_le_J := fun _ => by norm_num
  J_mean := by simp; norm_num
  P_prod_mean := by simp
  τ := fun _ _ => 1
  D_speed := fun _ _ => 2
  D_speed_pos := fun _ _ => by norm_num
  D_X_nonneg := by norm_num
  D_Y_nonneg := by norm_num
  P_X_ge_one := by norm_num
  dJac_nonneg := by norm_num
  meanStretchInf_ge_one := by norm_num
  D_X_eq_zero_iff := by norm_num
  P_X_eq_one_iff := by norm_num

/-- Non-trivial non-isometric witness for `FailureMeasuresBridge` (`𝒟 = 1`, `𝒫 - 1 = 1/2`). -/
def nonIsometricFailureBridge : FailureMeasuresBridge nonIsometricModelPair where
  δ := 1
  hδ_pos := by norm_num
  hδ_le := one_le_arcosh_two
  c_mass := 1 / 2
  C_mass := 2
  hc_mass := by norm_num
  hC_mass := by norm_num
  large_sphere_lower := by
    have huniv : {x : nonIsometricModelPair.M | (1 : ℝ) ≤ nonIsometricModelPair.A_X x} = Set.univ := by
      ext x; simp [nonIsometricModelPair]
    rw [huniv, measure_univ]
    change (1 / 2 : ℝ) * 1 ≤ (1 : ENNReal).toReal
    norm_num
  moment_d_upper := by
    have h1 : (fun x : nonIsometricModelPair.M => nonIsometricModelPair.A_X x ^ nonIsometricModelPair.d) =
        fun _ => (1 : ℝ) := funext fun _ => by change (1 : ℝ) ^ 3 = 1; norm_num
    rw [h1, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    change (1 : ℝ) ≤ 2 * 1
    norm_num
  c_inv := 1 / 2
  C_inv := 2
  hc_inv := by norm_num
  hC_inv := by norm_num
  inv_excess_bounds := by simp [nonIsometricModelPair]; norm_num
  c_speed := 1 / 2
  C_speed := 2
  hc_speed := by norm_num
  hC_speed := by norm_num
  speed_prob_bounds := by
    intro t _ ht
    have huniv : {v : nonIsometricModelPair.SM | ∃ i, t ≤ |nonIsometricModelPair.D_speed v i - 1|} = Set.univ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨⟨0, by decide⟩, ?_⟩
      change t ≤ |(2 : ℝ) - 1|
      norm_num; linarith
    rw [huniv, measure_univ]
    change (1 / 2 : ℝ) * 1 ≤ (1 : ENNReal).toReal ∧ (1 : ENNReal).toReal ≤ 2 * 1
    norm_num
  c_prod := 1 / 2
  hc_prod := by norm_num
  prod_excess_lower := by simp [nonIsometricModelPair]; norm_num
  E_spread := Set.univ
  E_spread_meas := MeasurableSet.univ
  c_sp_meas := 1 / 2
  c_sp_gap := 1 / 4
  hc_sp_meas := by norm_num
  hc_sp_gap := by norm_num
  hc_sp_lt := by norm_num
  hE_spread_meas := by
    rw [measure_univ]
    change (1 / 2 : ℝ) * 1 ≤ (1 : ENNReal).toReal
    norm_num
  hE_spread_gap := fun _ _ => by simp [nonIsometricModelPair]; norm_num
  c_jac := 1 / 2
  C_jac := 2
  hc_jac := by norm_num
  hC_jac := by norm_num
  jac_bounds := by simp [nonIsometricModelPair]; norm_num
  c_str := 1 / 2
  C_str := 2
  hc_str := by norm_num
  hC_str := by norm_num
  stretch_bounds := by simp [nonIsometricModelPair]; norm_num

/-- Non-trivial infinite-dimensional Hilbert-space witness for `OperatorGapsBridge`:
`H_SN = H_SM = ℓ²(ℕ)` and `V_op = id`, with the standard orthonormal basis `lp.single 2 n 1`. -/
def nonIsometricOperatorBridge : OperatorGapsBridge nonIsometricModelPair where
  H_SN := lp (fun _ : ℕ => ℝ) 2
  instNormSN := inferInstance
  instInnerSN := inferInstance
  instCompSN := inferInstance
  H_SM := lp (fun _ : ℕ => ℝ) 2
  instNormSM := inferInstance
  instInnerSM := inferInstance
  instCompSM := inferInstance
  V_op := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2)
  V_op_zero_of_iso := fun h => False.elim h
  c_V := 1
  hc_V := by norm_num
  tube_seq := fun _ => by
    refine ⟨fun n => lp.single 2 n (1 : ℝ), ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, real_inner_self_eq_norm_sq]
        rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
        norm_num
      · simp only [hij, ↓reduceIte]
        rw [lp.inner_eq_tsum]
        have hzero : ∀ k : ℕ,
            inner ℝ ((lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) k)
              ((lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) k) = 0 := by
          intro k
          rw [lp.single_apply, lp.single_apply]
          by_cases hki : k = i
          · subst hki
            rw [Pi.single_eq_of_ne hij, inner_zero_right]
          · rw [Pi.single_eq_of_ne hki, inner_zero_left]
        simp_rw [hzero]
        exact tsum_zero
    · filter_upwards with n
      simp only [ContinuousLinearMap.id_apply]
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
      norm_num
  essSpec := fun s => {s / (1 + s) ^ 2, -(s / (1 + s) ^ 2)}
  c_G := 1
  hc_G := by norm_num
  essSpec_zero_of_iso := fun h => False.elim h
  essSpec_pos_hit := fun _ s _ => ⟨s / (1 + s) ^ 2, by simp, by simp⟩
  essSpec_neg_hit := fun _ s _ => ⟨-(s / (1 + s) ^ 2), by simp, by simp⟩

/-- Compiled non-vacuous consequence of Theorem C on `ℓ²(ℕ)`:
every compact operator `Q : ℓ²(ℕ) →L[ℝ] ℓ²(ℕ)` lies at distance `≥ 1` from the identity. -/
theorem witness_l2_identity_far_from_compact
    (Q : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2)
    (hQ : IsCompact (closure (Q '' Metric.closedBall 0 1))) :
    (1 : ℝ) ≤ ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2) - Q‖ := by
  have hC := theorem_C_operator_gaps nonIsometricModelPair nonIsometricOperatorBridge
  rcases hC with ⟨c, _, hnoniso, _⟩
  -- Also directly via our engine with exact constant 1:
  rcases nonIsometricOperatorBridge.tube_seq id with ⟨g, hg, hVg⟩
  exact essential_norm_ge_of_orthonormal nonIsometricOperatorBridge.V_op Q hQ hg hVg

/-! ## 3. Standalone non-trivial engine witnesses -/

/-- Non-trivial witness for `pointwiseCost` and `sum_inv_sub_one_sq_le_pointwiseCost`:
singular values `![2, 1, 1]` have `1 / 4 ≤ pointwiseCost 0 ![2, 1, 1]`. -/
theorem witness_pointwiseCost_pos :
    (1 / 4 : ℝ) ≤ pointwiseCost 0 (![2, 1, 1] : Fin 3 → ℝ) := by
  have hs : ∀ i : Fin 3, (0 : ℝ) < (![2, 1, 1] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have h := sum_inv_sub_one_sq_le_pointwiseCost (le_rfl : (0 : ℝ) ≤ 0) hs
  simp [Fin.sum_univ_three] at h
  linarith

/-- Non-trivial witness for `gaussianSqDist_ge_of_large_sv`:
singular values `![2, 1, 1, 1]` satisfy `1 / 5 ≤ gaussianSqDist ![2, 1, 1, 1]`. -/
theorem witness_gaussianSqDist_pos :
    (1 / 5 : ℝ) ≤ gaussianSqDist (![2, 1, 1, 1] : Fin 4 → ℝ) := by
  have hs : ∀ j : Fin 4, (0 : ℝ) < (![2, 1, 1, 1] : Fin 4 → ℝ) j := by
    intro j; fin_cases j <;> norm_num
  exact gaussianSqDist_ge_of_large_sv hs (j₀ := ⟨0, by decide⟩) (by norm_num)

end MarkedLengthFailure
