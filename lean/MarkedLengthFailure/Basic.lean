-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

/-!
# Pointwise Algebraic, Hyperbolic, and Coercivity Engines

Unconditional Lean 4 proofs (from Lean's three standard axioms only) of the
core pointwise inequalities used throughout *If the Burns--Katok (1985)
Conjecture Fails, the Natural Measures of Its Failure Agree up to Constants*:

1. **Pointwise cost decomposition and coercivity (`R:202`, `R:210`):**
   `inv_sq_sub_one_add_two_log_ge`, `sub_one_sub_log_nonneg`,
   `large_J_le_mul_entropy`, `pointwiseCost_nonneg`,
   `sum_inv_sub_one_sq_le_pointwiseCost`, `large_det_le_pointwiseCost`.
2. **Hyperbolic spread bounds (`R:213`, `R:210`):**
   `cosh_mul_cosh_ge_sq_half_diff`, `prod_cosh_ge_sq_half_spread`,
   `cosh_sq_sub_one_ge_sq`.
3. **Signed spherical speed mean (`R:222`):**
   `am_gm_inv_sqrt_speed`, `signed_mean_Q_lower`.
4. **Gaussian Hilbert-space embedding distance (`R:220`):**
   `gaussianFactor_pos`, `gaussianFactor_le_one`, `gaussianSqDist_nonneg`,
   `gaussianSqDist_eq_zero_iff`, `gaussianSqDist_le_sum_sq`,
   `gaussianSqDist_ge_of_large_sv`.
5. **Four-loop `log cosh` convexity and opposite-hinge bounds (`R:131`, `R:115`):**
   `log_cosh_nonneg`, `log_cosh_eq_zero_iff`, `log_cosh_convexOn`,
   `four_loop_log_cosh_bound`, `opposite_hinge_sq_bound`.
6. **Mean stretch quadratic/Taylor upper bounds (`R:221`):**
   `norm_le_linear_add_half_sq`, `norm_sq_eq_linear_add_sq`.
-/

@[expose] public section

noncomputable section

namespace MarkedLengthFailure

open scoped BigOperators

/-! ## 0. Helper product inequalities -/

/-- Product of numbers in `[0, 1]` is at most `1`. -/
theorem prod_le_one_of_Icc {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    have hx0 : 0 ≤ f x := h0 x (Finset.mem_insert_self x t)
    have hx1 : f x ≤ 1 := h1 x (Finset.mem_insert_self x t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hpt0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg ht0
    have hpt1 : ∏ i ∈ t, f i ≤ 1 := ih ht0 ht1
    nlinarith

/-- Product of numbers `≥ 1` is at least `1`. -/
theorem one_le_prod_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h1 : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    have hx1 : 1 ≤ f x := h1 x (Finset.mem_insert_self x t)
    have hpt1 : 1 ≤ ∏ i ∈ t, f i := ih fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Elementary certified bound `Real.log 2 < 7 / 10` from the Taylor sum of `exp (7 / 10)`. -/
theorem log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-! ## 1. Pointwise cost decomposition and coercivity (`R:202`, `R:210`) -/

/-- Elementary logarithm inequality: for `x > 0`, `0 ≤ x - 1 - log x`. -/
theorem sub_one_sub_log_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ x - 1 - Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- Equality `x - 1 - log x = 0` holds for `x > 0` iff `x = 1`. -/
theorem sub_one_sub_log_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    x - 1 - Real.log x = 0 ↔ x = 1 := by
  constructor
  · intro h
    have hlog : Real.log x = x - 1 := by linarith
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos hx hne
    linarith
  · rintro rfl
    simp

/-- Coercivity of the singular-value entropy term (`R:202`):
for every `z > 0`, `(z⁻¹ - 1)^2 ≤ z⁻¹^2 - 1 + 2 log z`. -/
theorem inv_sq_sub_one_add_two_log_ge {z : ℝ} (hz : 0 < z) :
    (z⁻¹ - 1) ^ 2 ≤ z⁻¹ ^ 2 - 1 + 2 * Real.log z := by
  have hinv : 0 < z⁻¹ := inv_pos.mpr hz
  have hlog : Real.log (z⁻¹) ≤ z⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hlog
  nlinarith

/-- For `J ≥ 2`, `J ≤ 7 (J - 1 - log J)` (`R:202` large-Jacobian control). -/
theorem large_J_le_mul_entropy {J : ℝ} (hJ : 2 ≤ J) :
    J ≤ 7 * (J - 1 - Real.log J) := by
  have hJpos : 0 < J := by linarith
  have hlog : Real.log (J / 2) ≤ J / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (ne_of_gt hJpos) (by norm_num)] at hlog
  have hlog2 : Real.log 2 < 7 / 10 := log_two_lt_seven_tenths
  linarith

/-- For `J ≥ 2`, `1 + J ≤ 3 (J - 1)` (`R:210` large-Jacobian step). -/
theorem one_add_J_le_three_sub {J : ℝ} (hJ : 2 ≤ J) : 1 + J ≤ 3 * (J - 1) := by
  linarith

/-- The pointwise cost function `b` of Theorem `R:202` expressed in singular values
`s : Fin d → ℝ` of `C₀` and the nonnegative curvature quadratic form `KT = tr(T* K_Y T)`. -/
def pointwiseCost {d : ℕ} (KT : ℝ) (s : Fin d → ℝ) : ℝ :=
  KT + (∑ i : Fin d, ((s i)⁻¹ ^ 2 - 1 + 2 * Real.log (s i))) +
    2 * ((∏ i : Fin d, s i) - 1 - Real.log (∏ i : Fin d, s i))

/-- Nonnegativity of `b` (`R:202`): `b ≥ 0` whenever `KT ≥ 0` and all singular values are positive. -/
theorem pointwiseCost_nonneg {d : ℕ} {KT : ℝ} {s : Fin d → ℝ}
    (hKT : 0 ≤ KT) (hs : ∀ i, 0 < s i) : 0 ≤ pointwiseCost KT s := by
  unfold pointwiseCost
  have hprod : 0 < ∏ i : Fin d, s i := Finset.prod_pos (fun i _ => hs i)
  have hsum : 0 ≤ ∑ i : Fin d, ((s i)⁻¹ ^ 2 - 1 + 2 * Real.log (s i)) :=
    Finset.sum_nonneg fun i _ => le_trans (sq_nonneg _) (inv_sq_sub_one_add_two_log_ge (hs i))
  have hent : 0 ≤ (∏ i : Fin d, s i) - 1 - Real.log (∏ i : Fin d, s i) :=
    sub_one_sub_log_nonneg hprod
  linarith

/-- `b` controls the squared distance `∑ (sᵢ⁻¹ - 1)^2` of `C₀⁻¹` from isometries (`R:202`). -/
theorem sum_inv_sub_one_sq_le_pointwiseCost {d : ℕ} {KT : ℝ} {s : Fin d → ℝ}
    (hKT : 0 ≤ KT) (hs : ∀ i, 0 < s i) :
    ∑ i : Fin d, ((s i)⁻¹ - 1) ^ 2 ≤ pointwiseCost KT s := by
  unfold pointwiseCost
  have hprod : 0 < ∏ i : Fin d, s i := Finset.prod_pos (fun i _ => hs i)
  have hsum : ∑ i : Fin d, ((s i)⁻¹ - 1) ^ 2 ≤
      ∑ i : Fin d, ((s i)⁻¹ ^ 2 - 1 + 2 * Real.log (s i)) :=
    Finset.sum_le_sum fun i _ => inv_sq_sub_one_add_two_log_ge (hs i)
  have hent : 0 ≤ (∏ i : Fin d, s i) - 1 - Real.log (∏ i : Fin d, s i) :=
    sub_one_sub_log_nonneg hprod
  linarith

/-- When `J = ∏ sᵢ ≥ 2`, `1 + J ≤ 6 b` (`R:202` exceptional-set control). -/
theorem large_det_le_pointwiseCost {d : ℕ} {KT : ℝ} {s : Fin d → ℝ}
    (hKT : 0 ≤ KT) (hs : ∀ i, 0 < s i) (hJ : 2 ≤ ∏ i : Fin d, s i) :
    1 + ∏ i : Fin d, s i ≤ 6 * pointwiseCost KT s := by
  unfold pointwiseCost
  have hsum : 0 ≤ ∑ i : Fin d, ((s i)⁻¹ ^ 2 - 1 + 2 * Real.log (s i)) :=
    Finset.sum_nonneg fun i _ => le_trans (sq_nonneg _) (inv_sq_sub_one_add_two_log_ge (hs i))
  have hlarge := large_J_le_mul_entropy hJ
  linarith

/-! ## 2. Hyperbolic spread bounds (`R:213`, `R:210`) -/

/-- Exact hyperbolic identity/inequality used in Theorem `R:213`:
`cosh((x - y) / 2)^2 ≤ cosh x * cosh y`. -/
theorem cosh_mul_cosh_ge_sq_half_diff (x y : ℝ) :
    Real.cosh ((x - y) / 2) ^ 2 ≤ Real.cosh x * Real.cosh y := by
  have h1 : Real.cosh x * Real.cosh y = (Real.cosh (x + y) + Real.cosh (x - y)) / 2 := by
    rw [Real.cosh_add, Real.cosh_sub]
    ring
  have hd := Real.cosh_two_mul ((x - y) / 2)
  have heq : 2 * ((x - y) / 2) = x - y := by ring
  rw [heq] at hd
  have hcs := Real.cosh_sq_sub_sinh_sq ((x - y) / 2)
  have hge1 : 1 ≤ Real.cosh (x + y) := Real.one_le_cosh (x + y)
  linarith

/-- Product of `cosh(τₘ)` over all indices dominates `cosh((τⱼ - τᵢ) / 2)^2` for any `i ≠ j`
(`R:213`). -/
theorem prod_cosh_ge_sq_half_spread {d : ℕ} (τ : Fin d → ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    Real.cosh ((τ j - τ i) / 2) ^ 2 ≤ ∏ m : Fin d, Real.cosh (τ m) := by
  have hpair : Real.cosh (τ i) * Real.cosh (τ j) ≤ ∏ m : Fin d, Real.cosh (τ m) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hrest : 1 ≤ ∏ m ∈ (Finset.univ.erase i).erase j, Real.cosh (τ m) :=
      one_le_prod_of_one_le _ (fun m _ => Real.one_le_cosh (τ m))
    have hci : 0 ≤ Real.cosh (τ i) := le_of_lt (Real.cosh_pos _)
    have hcj : 0 ≤ Real.cosh (τ j) := le_of_lt (Real.cosh_pos _)
    calc Real.cosh (τ i) * Real.cosh (τ j)
        = Real.cosh (τ i) * (Real.cosh (τ j) * 1) := by ring
      _ ≤ Real.cosh (τ i) * (Real.cosh (τ j) * ∏ m ∈ (Finset.univ.erase i).erase j, Real.cosh (τ m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrest hcj) hci
  have hcomm := cosh_mul_cosh_ge_sq_half_diff (τ j) (τ i)
  linarith

/-- For `x ≥ 0`, `x ≤ sinh x`. -/
theorem self_le_sinh_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : Monotone (fun t : ℝ => Real.sinh t - t) := by
    apply monotone_of_deriv_nonneg
    · exact fun t => ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).differentiableAt
    · intro t
      have hd : HasDerivAt (fun s : ℝ => Real.sinh s - s) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      linarith [Real.one_le_cosh t]
  have h0 : Real.sinh 0 - 0 ≤ Real.sinh x - x := hmono hx
  rw [Real.sinh_zero, sub_zero] at h0
  linarith

/-- Quadratic lower bound `x^2 / 4 ≤ cosh(x / 2)^2 - 1` (`R:213`, `R:210`). -/
theorem cosh_sq_sub_one_ge_sq (x : ℝ) :
    (x / 2) ^ 2 ≤ Real.cosh (x / 2) ^ 2 - 1 := by
  have hsq : Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (x / 2)
  have hsinh : |x / 2| ≤ |Real.sinh (x / 2)| := by
    rcases le_total 0 (x / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
      exact self_le_sinh_nonneg h
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
      have h' : 0 ≤ -(x / 2) := by linarith
      have := self_le_sinh_nonneg h'
      rw [Real.sinh_neg] at this
      linarith
  have hsq_le : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr hsinh
  linarith

/-! ## 3. Signed spherical speed mean (`R:222`) -/

/-- Exact AM-GM inequality from Theorem `R:222`: for any `d ≥ 1` and positive speeds `Dᵢ > 0`,
`0 ≤ 2 (∏ Dᵢ^(-1/2) - 1) + ∑ (Dᵢ - 1)`. -/
theorem am_gm_inv_sqrt_speed {d : ℕ} (_hd : 1 ≤ d) {D : Fin d → ℝ} (hD : ∀ i, 0 < D i) :
    0 ≤ 2 * ((∏ i : Fin d, (D i) ^ (-(1 / 2 : ℝ))) - 1) + ∑ i : Fin d, (D i - 1) := by
  have hprod_pos : 0 < ∏ i : Fin d, (D i) ^ (-(1 / 2 : ℝ)) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hD i) _
  have hlog_prod : Real.log (∏ i : Fin d, (D i) ^ (-(1 / 2 : ℝ))) =
      -(1 / 2 : ℝ) * ∑ i : Fin d, Real.log (D i) := by
    rw [Real.log_prod (fun i _ => ne_of_gt (Real.rpow_pos_of_pos (hD i) _))]
    simp_rw [Real.log_rpow (hD _)]
    rw [← Finset.mul_sum]
  have h1 : 1 + Real.log (∏ i : Fin d, (D i) ^ (-(1 / 2 : ℝ))) ≤
      ∏ i : Fin d, (D i) ^ (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (Real.log (∏ i : Fin d, (D i) ^ (-(1 / 2 : ℝ))))
    rw [Real.exp_log hprod_pos] at this
    linarith
  have h2 : ∑ i : Fin d, Real.log (D i) ≤ ∑ i : Fin d, (D i - 1) :=
    Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hD i)
  linarith

/-- Pointwise lower bound on `Q = 2(J - 1) + ∑ (Dᵢ - 1)` in Theorem `R:222`. -/
theorem signed_mean_Q_lower {d : ℕ} (hd : 1 ≤ d) {D τ : Fin d → ℝ}
    (hD : ∀ i, 0 < D i) {J : ℝ}
    (hJ : (∏ i : Fin d, (D i) ^ (-(1 / 2 : ℝ))) * (∏ i : Fin d, Real.cosh (τ i)) ≤ J) :
    2 * ((∏ i : Fin d, Real.cosh (τ i)) - 1) * (∏ i : Fin d, (D i) ^ (-(1 / 2 : ℝ))) ≤
      2 * (J - 1) + ∑ i : Fin d, (D i - 1) := by
  have ham := am_gm_inv_sqrt_speed hd hD
  linarith

/-! ## 4. Gaussian Hilbert-space distance formula and bounds (`R:220`) -/

/-- The 1D Gaussian overlap factor `√(2 s / (1 + s^2))` for singular value `s > 0` (`R:220`). -/
def gaussianFactor (s : ℝ) : ℝ := Real.sqrt (2 * s / (1 + s ^ 2))

/-- The squared Hilbert distance between normalized Gaussians with singular values `s` (`R:220`):
`2 - 2 ∏_j √(2 s_j / (1 + s_j^2))`. -/
def gaussianSqDist {m : ℕ} (s : Fin m → ℝ) : ℝ :=
  2 - 2 * ∏ j : Fin m, gaussianFactor (s j)

theorem gaussianFactor_pos {s : ℝ} (hs : 0 < s) : 0 < gaussianFactor s := by
  unfold gaussianFactor
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))

theorem gaussianFactor_le_one {s : ℝ} (hs : 0 < s) : gaussianFactor s ≤ 1 := by
  unfold gaussianFactor
  rw [Real.sqrt_le_one]
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (s - 1)]

theorem gaussianFactor_eq_one_iff {s : ℝ} (hs : 0 < s) : gaussianFactor s = 1 ↔ s = 1 := by
  unfold gaussianFactor
  constructor
  · intro h
    have hsq : 2 * s / (1 + s ^ 2) = 1 := by
      have := congrArg (fun x => x ^ 2) h
      rw [Real.sq_sqrt (div_nonneg (by linarith) (by positivity))] at this
      simpa using this
    rw [div_eq_one_iff_eq (by positivity)] at hsq
    nlinarith [sq_nonneg (s - 1)]
  · rintro rfl
    norm_num

theorem gaussianSqDist_nonneg {m : ℕ} {s : Fin m → ℝ} (hs : ∀ j, 0 < s j) :
    0 ≤ gaussianSqDist s := by
  unfold gaussianSqDist
  have hprod : ∏ j : Fin m, gaussianFactor (s j) ≤ 1 :=
    prod_le_one_of_Icc Finset.univ
      (fun j _ => le_of_lt (gaussianFactor_pos (hs j)))
      (fun j _ => gaussianFactor_le_one (hs j))
  linarith

theorem gaussianSqDist_eq_zero_iff {m : ℕ} {s : Fin m → ℝ} (hs : ∀ j, 0 < s j) :
    gaussianSqDist s = 0 ↔ ∀ j, s j = 1 := by
  unfold gaussianSqDist
  constructor
  · intro h j
    have hprod : ∏ i : Fin m, gaussianFactor (s i) = 1 := by linarith
    have hj_le : gaussianFactor (s j) ≤ 1 := gaussianFactor_le_one (hs j)
    have hrest_le : ∏ i ∈ Finset.univ.erase j, gaussianFactor (s i) ≤ 1 :=
      prod_le_one_of_Icc _ (fun i _ => le_of_lt (gaussianFactor_pos (hs i)))
        (fun i _ => gaussianFactor_le_one (hs i))
    have hmul : gaussianFactor (s j) * ∏ i ∈ Finset.univ.erase j, gaussianFactor (s i) = 1 := by
      rw [Finset.mul_prod_erase Finset.univ (fun i => gaussianFactor (s i)) (Finset.mem_univ j)]
      exact hprod
    have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase j, gaussianFactor (s i) :=
      Finset.prod_pos fun i _ => gaussianFactor_pos (hs i)
    have hj_eq : gaussianFactor (s j) = 1 := by nlinarith
    exact (gaussianFactor_eq_one_iff (hs j)).mp hj_eq
  · intro hall
    have hprod : ∏ j : Fin m, gaussianFactor (s j) = 1 :=
      Finset.prod_eq_one fun j _ => (gaussianFactor_eq_one_iff (hs j)).mpr (hall j)
    linarith

/-- Helper: `1 - ∏ a_i ≤ ∑ (1 - a_i)` for `a_i ∈ [0, 1]`. -/
theorem one_sub_prod_le_sum_one_sub {ι : Type*} (t : Finset ι) {a : ι → ℝ}
    (h0 : ∀ i ∈ t, 0 ≤ a i) (h1 : ∀ i ∈ t, a i ≤ 1) :
    1 - ∏ i ∈ t, a i ≤ ∑ i ∈ t, (1 - a i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hps0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg hs0
    have hps1 : ∏ i ∈ s, a i ≤ 1 := prod_le_one_of_Icc s hs0 hs1
    have hih := ih hs0 hs1
    nlinarith

/-- Quantitative upper bound for the Gaussian Hilbert distance (`R:220`):
`gaussianSqDist s ≤ 2 ∑ (s_j - 1)^2 / (1 + s_j^2)`. -/
theorem gaussianSqDist_le_sum_sq {m : ℕ} {s : Fin m → ℝ} (hs : ∀ j, 0 < s j) :
    gaussianSqDist s ≤ 2 * ∑ j : Fin m, (s j - 1) ^ 2 / (1 + (s j) ^ 2) := by
  unfold gaussianSqDist
  have h1 : 1 - ∏ j : Fin m, gaussianFactor (s j) ≤
      ∑ j : Fin m, (1 - gaussianFactor (s j)) :=
    one_sub_prod_le_sum_one_sub Finset.univ
      (fun j _ => le_of_lt (gaussianFactor_pos (hs j)))
      (fun j _ => gaussianFactor_le_one (hs j))
  have h2 : ∑ j : Fin m, (1 - gaussianFactor (s j)) ≤
      ∑ j : Fin m, (s j - 1) ^ 2 / (1 + (s j) ^ 2) := by
    apply Finset.sum_le_sum
    intro j _
    have hg0 : 0 ≤ gaussianFactor (s j) := le_of_lt (gaussianFactor_pos (hs j))
    have hg1 : gaussianFactor (s j) ≤ 1 := gaussianFactor_le_one (hs j)
    have hsq : gaussianFactor (s j) ^ 2 = 2 * s j / (1 + (s j) ^ 2) := by
      unfold gaussianFactor
      exact Real.sq_sqrt (div_nonneg (by linarith [hs j]) (by positivity))
    have hle : gaussianFactor (s j) ^ 2 ≤ gaussianFactor (s j) := by nlinarith
    have hdiff : 1 - 2 * s j / (1 + (s j) ^ 2) = (s j - 1) ^ 2 / (1 + (s j) ^ 2) := by
      field_simp
      ring
    linarith
  linarith

/-- Quantitative lower bound for the Gaussian Hilbert distance (`R:220`):
if some singular value satisfies `s_j ≥ 2`, then `gaussianSqDist s ≥ 1 / 5`. -/
theorem gaussianSqDist_ge_of_large_sv {m : ℕ} {s : Fin m → ℝ} (hs : ∀ j, 0 < s j)
    {j₀ : Fin m} (hj₀ : 2 ≤ s j₀) : (1 / 5 : ℝ) ≤ gaussianSqDist s := by
  unfold gaussianSqDist
  have hprod_le : ∏ j : Fin m, gaussianFactor (s j) ≤ gaussianFactor (s j₀) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest : ∏ j ∈ Finset.univ.erase j₀, gaussianFactor (s j) ≤ 1 :=
      prod_le_one_of_Icc _ (fun j _ => le_of_lt (gaussianFactor_pos (hs j)))
        (fun j _ => gaussianFactor_le_one (hs j))
    nlinarith [gaussianFactor_pos (hs j₀)]
  have hgf : gaussianFactor (s j₀) ≤ 9 / 10 := by
    unfold gaussianFactor
    rw [Real.sqrt_le_left (by norm_num)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ## 5. Four-loop `log cosh` convexity and opposite-hinge bounds (`R:131`, `R:115`) -/

theorem log_cosh_nonneg (t : ℝ) : 0 ≤ Real.log (Real.cosh t) :=
  Real.log_nonneg (Real.one_le_cosh t)

theorem log_cosh_eq_zero_iff (t : ℝ) : Real.log (Real.cosh t) = 0 ↔ t = 0 := by
  rw [Real.log_eq_zero]
  constructor
  · intro h
    rcases h with h0 | h1 | hm1
    · linarith [Real.cosh_pos t]
    · have hsq := Real.cosh_sq_sub_sinh_sq t
      have hsh : Real.sinh t = 0 := by nlinarith
      exact Real.sinh_eq_zero.mp hsh
    · linarith [Real.cosh_pos t]
  · rintro rfl
    simp

/-- `t ↦ log(cosh t)` is convex on `ℝ` (`R:131`). -/
theorem log_cosh_convexOn : ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (Real.cosh t)) := by
  have hderiv1 : ∀ t : ℝ, HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh t) t := by
    intro t
    have h := (Real.hasDerivAt_cosh t).log (ne_of_gt (Real.cosh_pos t))
    simpa [Real.tanh_eq_sinh_div_cosh] using h
  have hderiv2 : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
    intro t
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
      (ne_of_gt (Real.cosh_pos t))
    have hnum : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      have := Real.cosh_sq_sub_sinh_sq t
      nlinarith
    rw [hnum] at h
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => Real.tanh_eq_sinh_div_cosh y)
  have hmono : Monotone Real.tanh := by
    apply monotone_of_deriv_nonneg (fun t => (hderiv2 t).differentiableAt)
    intro t
    rw [(hderiv2 t).deriv]
    positivity
  have hcont : ContinuousOn (fun x => Real.log (Real.cosh x)) Set.univ :=
    (Real.continuous_cosh.log (fun x => ne_of_gt (Real.cosh_pos x))).continuousOn
  have hdiff : DifferentiableOn ℝ (fun x => Real.log (Real.cosh x)) (interior Set.univ) :=
    fun t _ => (hderiv1 t).differentiableAt.differentiableWithinAt
  have hmonDeriv : MonotoneOn (deriv (fun x => Real.log (Real.cosh x))) (interior Set.univ) := by
    intro x _ y _ hxy
    rw [(hderiv1 x).deriv, (hderiv1 y).deriv]
    exact hmono hxy
  exact hmonDeriv.convexOn_of_deriv convex_univ hcont hdiff

/-- `t ↦ log(cosh t)` is monotone on `[0, ∞)`. -/
theorem log_cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.log (Real.cosh a) ≤ Real.log (Real.cosh b) := by
  apply Real.log_le_log (Real.cosh_pos a)
  exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ha, abs_of_nonneg (le_trans ha hab)]; exact hab)

/-- Core four-loop inequality (`R:131`):
if `0 ≤ δ` and `δ ≤ a + b`, then
`4 log cosh(δ / 2) ≤ 2 log cosh(a) + 2 log cosh(b)`. -/
theorem four_loop_log_cosh_bound {a b δ : ℝ}
    (hδ : 0 ≤ δ) (hsum : δ ≤ a + b) :
    4 * Real.log (Real.cosh (δ / 2)) ≤
      2 * Real.log (Real.cosh a) + 2 * Real.log (Real.cosh b) := by
  have hconv := log_cosh_convexOn.2 (Set.mem_univ a) (Set.mem_univ b)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hconv
  have hmon := log_cosh_mono_nonneg (by linarith : 0 ≤ δ / 2) (by linarith : δ / 2 ≤ (a + b) / 2)
  simp only [smul_eq_mul] at hconv
  linarith

/-- Opposite-hinge quadratic bound (`R:115`):
if `0 ≤ t ≤ D` and `cosh D ≤ cosh t + η`, then `(D - t)^2 / 2 ≤ η`. -/
theorem opposite_hinge_sq_bound {t D η : ℝ} (ht : 0 ≤ t) (htD : t ≤ D)
    (hcosh : Real.cosh D ≤ Real.cosh t + η) : (D - t) ^ 2 / 2 ≤ η := by
  set u := D - t
  have hu : 0 ≤ u := by linarith
  have hD : D = t + u := by ring
  rw [hD, Real.cosh_add] at hcosh
  have hct : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hcu : 1 ≤ Real.cosh u := Real.one_le_cosh u
  have hst : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
  have hsu : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu
  have hdiff : Real.cosh u - 1 ≤ Real.cosh t * Real.cosh u + Real.sinh t * Real.sinh u - Real.cosh t := by
    nlinarith
  have h2 := cosh_sq_sub_one_ge_sq u
  have hd := Real.cosh_two_mul (u / 2)
  have heq : 2 * (u / 2) = u := by ring
  rw [heq] at hd
  have hcs := Real.cosh_sq_sub_sinh_sq (u / 2)
  have hsq : u ^ 2 / 2 ≤ Real.cosh u - 1 := by linarith
  linarith

/-! ## 6. Mean stretch quadratic/Taylor upper bounds (`R:221`) -/

/-- Exact `q = 2` identity for Theorem `R:221`:
for any unit vector `u` (`‖u‖ = 1`) and any `z`,
`‖z‖^2 = 1 + 2 ⟪z - u, u⟫ + ‖z - u‖^2`. -/
theorem norm_sq_eq_linear_add_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z u : E) (hu : ‖u‖ = 1) :
    ‖z‖ ^ 2 = 1 + 2 * inner ℝ (z - u) u + ‖z - u‖ ^ 2 := by
  have h1 : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z u + ‖u‖ ^ 2 := norm_sub_sq_real z u
  have h2 : inner ℝ (z - u) u = inner ℝ z u - inner ℝ u u := inner_sub_left z u u
  have h3 : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  rw [h1, h2, h3, hu]
  ring

/-- Sharp `q = 1` upper bound for Theorem `R:221` (valid for all `z`, no norm bound needed!):
`‖z‖ ≤ 1 + ⟪z - u, u⟫ + (1 / 2) ‖z - u‖^2`. -/
theorem norm_le_linear_add_half_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z u : E) (hu : ‖u‖ = 1) :
    ‖z‖ ≤ 1 + inner ℝ (z - u) u + (1 / 2 : ℝ) * ‖z - u‖ ^ 2 := by
  have h := norm_sq_eq_linear_add_sq z u hu
  nlinarith [sq_nonneg (‖z‖ - 1)]

end MarkedLengthFailure
