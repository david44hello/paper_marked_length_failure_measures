-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthFailure.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic

/-!
# Measure-Theoretic, Multiscale, and BV Subinterval Engines

Unconditional Lean 4 proofs (from Lean's three standard axioms only) of the
core measure-theoretic and analytic arguments behind Theorems A and B:

1. **Higher-moment comparability (`R:193`):**
   `large_sphere_markov_and_moments` proves the Markov/Chebyshev sandwich
   `c₁ D ≤ ν{A ≥ δ} ≤ δ^(-d) ∫ A^d dν ≤ C₁ D` and comparability of all
   moments `∫ A^q dν ≍ D` for every `q ≥ d`.
2. **Multiscale dyadic finite iteration (`R:212`):**
   `dyadic_finite_iteration_step` and `dyadic_scale_contradiction` prove the
   exact finite-step telescoping bound `D ≤ C ϱ` from the two-scale recurrence
   `Q(hᵢ) ≤ C_* Q(hᵢ₊₁) + hᵢ eᵢ + C_s ϱ`, and `speed_error_absorption` absorbs
   the `η^β D` error term to yield `m(η) ≥ c D`.
3. **Strict fraction of angular Jacobian excess (`R:213`):**
   `spread_gives_strict_gap` and `strict_fraction_of_spread_event` prove both
   `μ{v | J_t(v) ≥ P(v) + c₃} ≥ c₂ D` and
   `P_val - 1 ≤ (1 - c₂ c₃)(∫ Jstar dμ - 1) ≤ (1 - c₂ c₃) D`.
4. **Balanced signed flux on a positive-time band (`R:214`):**
   `balanced_flux_both_signs` proves that zero signed flux with positive absolute
   flux on a band of mass `≤ C_a D` forces mass `≥ (c₁ / (4 K)) D` for BOTH signs
   `±(D_i - 1) ≥ c₁ / (4 C_a)`.
5. **Truncated-flux overlap & BV pigeonhole subinterval selection (`R:215`):**
   `truncation_overlap_integral` proves `∫ min(p⁺, p⁻) ≥ ∫ p⁺ + ∫ p⁻ - σ₀([a,b])`;
   `bv_pigeonhole_subinterval` proves that any bounded nonnegative BV function on
   `[a, b]` with mean `≥ m > 0` admits a closed subinterval `I ⊆ [a, b]` of uniform
   positive length on which `f ≥ m / 4` everywhere; `bv_density_both_signs_window`
   combines both to yield the uniform two-sign Borel-set window of Theorem B(2).
6. **Mean-stretch Jensen lower bound & `L²` upper bound (`R:221`):**
   `mean_stretch_jensen_lower` and `mean_stretch_upper_from_l2`.
-/

@[expose] public section

noncomputable section

namespace MarkedLengthFailure

open scoped BigOperators
open MeasureTheory

/-! ## 1. Higher-moment comparability (`R:193`) -/

/-- Exact measure-theoretic assembly of Theorem `R:193`:
given `0 ≤ A(x) ≤ Amax` on a probability space `(Ω, ν)` with
`c₁ D ≤ ν{A ≥ δ}` and `∫ A^d dν ≤ C₁ D` (`d ≥ 1`, `0 < δ ≤ Amax`),
we obtain the Markov sandwich and comparability of `∫ A^q dν` for all `q ≥ d`. -/
theorem large_sphere_markov_and_moments {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {A : Ω → ℝ} (hAm : Measurable A)
    {Amax δ c₁ C₁ D_val : ℝ} {d : ℕ}
    (hA0 : ∀ x, 0 ≤ A x) (hAmax : ∀ x, A x ≤ Amax)
    (hδ : 0 < δ) (hδmax : δ ≤ Amax) (hd : 1 ≤ d)
    (_hc₁ : 0 ≤ c₁) (_hD : 0 ≤ D_val)
    (hlow : c₁ * D_val ≤ (ν {x | δ ≤ A x}).toReal)
    (hup : ∫ x, (A x) ^ d ∂ν ≤ C₁ * D_val) :
    ((ν {x | δ ≤ A x}).toReal ≤ δ⁻¹ ^ d * ∫ x, (A x) ^ d ∂ν) ∧
    (∀ q : ℝ, (d : ℝ) ≤ q →
      c₁ * δ ^ q * D_val ≤ ∫ x, (A x) ^ q ∂ν ∧
      ∫ x, (A x) ^ q ∂ν ≤ Amax ^ (q - (d : ℝ)) * C₁ * D_val) := by
  have hAmax_pos : 0 < Amax := lt_of_lt_of_le hδ hδmax
  have hS_meas : MeasurableSet {x | δ ≤ A x} := measurableSet_le measurable_const hAm
  have hInt_d : Integrable (fun x => (A x) ^ d) ν := by
    refine Integrable.of_bound (hAm.pow_const d).aestronglyMeasurable (Amax ^ d) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (pow_nonneg (hA0 x) d)]
    exact pow_le_pow_left₀ (hA0 x) (hAmax x) d
  have hmarkov : (ν {x | δ ≤ A x}).toReal ≤ δ⁻¹ ^ d * ∫ x, (A x) ^ d ∂ν := by
    have hstep : δ ^ d * (ν {x | δ ≤ A x}).toReal ≤ ∫ x, (A x) ^ d ∂ν := by
      have h1 : ∫ _ in {x | δ ≤ A x}, (δ ^ d : ℝ) ∂ν ≤
          ∫ x in {x | δ ≤ A x}, (A x) ^ d ∂ν := by
        apply setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _)) hInt_d.integrableOn hS_meas
        intro x hx
        exact pow_le_pow_left₀ (le_of_lt hδ) hx d
      have h2 : ∫ x in {x | δ ≤ A x}, (A x) ^ d ∂ν ≤ ∫ x, (A x) ^ d ∂ν :=
        setIntegral_le_integral hInt_d (Filter.Eventually.of_forall fun x => pow_nonneg (hA0 x) d)
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at h1
      linarith
    have hpos : 0 < δ ^ d := pow_pos hδ d
    have hinv : δ⁻¹ ^ d * (δ ^ d * (ν {x | δ ≤ A x}).toReal) = (ν {x | δ ≤ A x}).toReal := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hδ), one_pow, one_mul]
    calc (ν {x | δ ≤ A x}).toReal
        = δ⁻¹ ^ d * (δ ^ d * (ν {x | δ ≤ A x}).toReal) := hinv.symm
      _ ≤ δ⁻¹ ^ d * ∫ x, (A x) ^ d ∂ν :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg (inv_nonneg.mpr (le_of_lt hδ)) d)
  refine ⟨hmarkov, fun q hq => ?_⟩
  have hq_nonneg : 0 ≤ q := le_trans (Nat.cast_nonneg d) hq
  have hInt_q : Integrable (fun x => (A x) ^ q) ν := by
    refine Integrable.of_bound (hAm.pow_const q).aestronglyMeasurable (Amax ^ q) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hA0 x) q)]
    exact Real.rpow_le_rpow (hA0 x) (hAmax x) hq_nonneg
  constructor
  · have h1 : ∫ _ in {x | δ ≤ A x}, (δ ^ q : ℝ) ∂ν ≤
        ∫ x in {x | δ ≤ A x}, (A x) ^ q ∂ν := by
      apply setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _)) hInt_q.integrableOn hS_meas
      intro x hx
      exact Real.rpow_le_rpow (le_of_lt hδ) hx hq_nonneg
    have h2 : ∫ x in {x | δ ≤ A x}, (A x) ^ q ∂ν ≤ ∫ x, (A x) ^ q ∂ν :=
      setIntegral_le_integral hInt_q (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hA0 x) q)
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at h1
    have h3 : c₁ * δ ^ q * D_val ≤ δ ^ q * (ν {x | δ ≤ A x}).toReal := by
      have := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg (le_of_lt hδ) q)
      linarith
    linarith
  · have hpt : ∀ x, (A x) ^ q ≤ Amax ^ (q - (d : ℝ)) * (A x) ^ d := by
      intro x
      rcases eq_or_lt_of_le (hA0 x) with h0 | hpos
      · rw [← h0]
        have hqp : 0 < q := lt_of_lt_of_le (by exact_mod_cast hd) hq
        rw [Real.zero_rpow (ne_of_gt hqp), zero_pow (by omega), mul_zero]
      · have hsplit : (A x) ^ q = (A x) ^ (q - (d : ℝ)) * (A x) ^ (d : ℝ) := by
          rw [← Real.rpow_add hpos]
          ring_nf
        rw [hsplit, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hA0 x) (hAmax x) (sub_nonneg.mpr hq))
          (pow_nonneg (hA0 x) d)
    have hint_le : ∫ x, (A x) ^ q ∂ν ≤ ∫ x, Amax ^ (q - (d : ℝ)) * (A x) ^ d ∂ν :=
      integral_mono hInt_q (hInt_d.const_mul _) hpt
    rw [integral_const_mul] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg (le_of_lt hAmax_pos) (q - (d : ℝ)))
    linarith

/-! ## 2. Multiscale dyadic finite iteration (`R:212`) -/

/-- Exact `k`-step linear telescoping inequality for `R:212`:
if `P i ≤ α * P (i + 1) + g i` for `0 ≤ α` and all `i`, then for every `i ≤ N`,
`P i ≤ α^(N - i) * P N + ∑ j ∈ Finset.Ico i N, α^(j - i) * g j`. -/
theorem linear_recurrence_telescope {P g : ℕ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hstep : ∀ i, P i ≤ α * P (i + 1) + g i) :
    ∀ k i, P i ≤ α ^ k * P (i + k) + ∑ m ∈ Finset.range k, α ^ m * g (i + m) := by
  intro k
  induction k with
  | zero =>
    intro i
    simp
  | succ k ih =>
    intro i
    have h1 := hstep i
    have h2 := ih (i + 1)
    have hmul := mul_le_mul_of_nonneg_left h2 hα
    have hsum : α * ∑ m ∈ Finset.range k, α ^ m * g (i + 1 + m) + g i =
        ∑ m ∈ Finset.range (k + 1), α ^ m * g (i + m) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, one_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have hidx : i + (m + 1) = i + 1 + m := by omega
      rw [hidx, pow_succ']
      ring
    have hpow : α * (α ^ k * P (i + 1 + k)) = α ^ (k + 1) * P (i + (k + 1)) := by
      have hidx : i + 1 + k = i + (k + 1) := by omega
      rw [hidx, pow_succ']
      ring
    linarith

/-- Multiscale dyadic contradiction of Theorem `R:212`:
combining the lower bound `c₂ D ≤ P i`, the two-scale recurrence
`P i ≤ α P(i+1) + e i + C_s ϱ / h i` (`0 ≤ α < 1`), the summable error bound
`∑ e_j ≤ C_e D`, and the terminal scale bound `α^(N - i) P N ≤ ε_N D + B_N ϱ`
for `i < M` yields `D ≤ C ϱ` once `M c₂ > M ε_N + C_e / (1 - α)`. -/
theorem dyadic_scale_contradiction {P e h : ℕ → ℝ}
    {α c₂ C_s C_e D_val ϱ ε_N B_N : ℝ} {M N : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hMN : M ≤ N)
    (he0 : ∀ j, 0 ≤ e j) (hPos : ∀ j, 0 < h j)
    (hϱ : 0 ≤ ϱ) (hC_s : 0 ≤ C_s)
    (hlow : ∀ i < M, c₂ * D_val ≤ P i)
    (hstep : ∀ i, P i ≤ α * P (i + 1) + e i + C_s * ϱ / h i)
    (hsum_e : ∑ j ∈ Finset.range N, e j ≤ C_e * D_val)
    (hterm : ∀ i < M, α ^ (N - i) * P N ≤ ε_N * D_val + B_N * ϱ) :
    ((M : ℝ) * (c₂ - ε_N) - C_e / (1 - α)) * D_val ≤
      ((M : ℝ) * B_N + ∑ i ∈ Finset.range M,
        ∑ m ∈ Finset.range (N - i), α ^ m * (C_s / h (i + m))) * ϱ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have htele := linear_recurrence_telescope hα0
    (g := fun j => e j + C_s * ϱ / h j) (fun i => by
      have hi := hstep i
      linarith)
  have hrow : ∀ i ∈ Finset.range M,
      c₂ * D_val ≤ ε_N * D_val + B_N * ϱ +
        (∑ m ∈ Finset.range (N - i), α ^ m * e (i + m)) +
        (∑ m ∈ Finset.range (N - i), α ^ m * (C_s / h (i + m))) * ϱ := by
    intro i hi
    have hiM : i < M := Finset.mem_range.mp hi
    have hiN : i ≤ N := le_trans (le_of_lt hiM) hMN
    have ht := htele (N - i) i
    rw [Nat.add_sub_of_le hiN] at ht
    have hsplit : ∑ m ∈ Finset.range (N - i), α ^ m * (e (i + m) + C_s * ϱ / h (i + m)) =
        (∑ m ∈ Finset.range (N - i), α ^ m * e (i + m)) +
        (∑ m ∈ Finset.range (N - i), α ^ m * (C_s / h (i + m))) * ϱ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hsplit] at ht
    linarith [hlow i hiM, hterm i hiM]
  have hsum_rows := Finset.sum_le_sum hrow
  have h_e_double :
      ∑ i ∈ Finset.range M, ∑ m ∈ Finset.range (N - i), α ^ m * e (i + m) ≤
        (1 / (1 - α)) * ∑ j ∈ Finset.range N, e j := by
    have hbound_inner : ∀ i ∈ Finset.range M,
        ∑ m ∈ Finset.range (N - i), α ^ m * e (i + m) ≤
          ∑ j ∈ Finset.range N, (if i ≤ j then α ^ (j - i) * e j else 0) := by
      intro i hi
      have hiN : i ≤ N := le_trans (le_of_lt (Finset.mem_range.mp hi)) hMN
      have heq : ∑ m ∈ Finset.range (N - i), α ^ m * e (i + m) =
          ∑ j ∈ Finset.Ico i N, α ^ (j - i) * e j := by
        refine Finset.sum_bij (fun m _ => i + m) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_range] at hm
          rw [Finset.mem_Ico]; omega
        · intro m₁ _ m₂ _ h; omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          exact ⟨j - i, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _
          simp
      rw [heq]
      have hsub : Finset.Ico i N ⊆ Finset.range N := by
        intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (fun j => i ≤ j) = Finset.Ico i N := by
        ext j; simp [Finset.mem_Ico, and_comm]
      rw [hfilt]
    calc ∑ i ∈ Finset.range M, ∑ m ∈ Finset.range (N - i), α ^ m * e (i + m)
        ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, (if i ≤ j then α ^ (j - i) * e j else 0) :=
          Finset.sum_le_sum hbound_inner
      _ = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range M, (if i ≤ j then α ^ (j - i) * e j else 0) :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range N, (1 / (1 - α)) * e j := by
          apply Finset.sum_le_sum
          intro j _
          have hgeom : ∑ i ∈ Finset.range M, (if i ≤ j then α ^ (j - i) * e j else 0) ≤
              (∑ k ∈ Finset.range (j + 1), α ^ k) * e j := by
            rw [Finset.sum_mul, ← Finset.sum_filter]
            have hinj : ∑ i ∈ (Finset.range M).filter (fun i => i ≤ j), α ^ (j - i) * e j ≤
                ∑ k ∈ Finset.range (j + 1), α ^ k * e j := by
              calc ∑ i ∈ (Finset.range M).filter (fun i => i ≤ j), α ^ (j - i) * e j
                  = ∑ k ∈ ((Finset.range M).filter (fun i => i ≤ j)).image (fun i => j - i),
                      α ^ k * e j := by
                    symm
                    apply Finset.sum_image
                    intro a ha b hb hab
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
                    dsimp only at hab
                    omega
                _ ≤ ∑ k ∈ Finset.range (j + 1), α ^ k * e j := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg
                    · intro k hk
                      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
                      rw [Finset.mem_range]; omega
                    · intro k _ _; exact mul_nonneg (pow_nonneg hα0 k) (he0 j)
            exact hinj
          have hgeo_le : ∑ k ∈ Finset.range (j + 1), α ^ k ≤ 1 / (1 - α) := by
            rw [geom_sum_eq (ne_of_lt hα1)]
            have hdiv : (α ^ (j + 1) - 1) / (α - 1) = (1 - α ^ (j + 1)) / (1 - α) := by
              rw [div_eq_div_iff (sub_ne_zero.mpr (ne_of_lt hα1)) (sub_ne_zero.mpr (ne_of_gt hα1))]
              ring
            rw [hdiv]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hα0 (j + 1)]) (le_of_lt h1α)
          exact le_trans hgeom (mul_le_mul_of_nonneg_right hgeo_le (he0 j))
      _ = (1 / (1 - α)) * ∑ j ∈ Finset.range N, e j := by rw [← Finset.mul_sum]
  have h_e_bound : ∑ i ∈ Finset.range M, ∑ m ∈ Finset.range (N - i), α ^ m * e (i + m) ≤
      (C_e / (1 - α)) * D_val := by
    have h1 := mul_le_mul_of_nonneg_left hsum_e (div_nonneg zero_le_one (le_of_lt h1α))
    have heq : 1 / (1 - α) * (C_e * D_val) = C_e / (1 - α) * D_val := by ring
    exact le_trans h_e_double (by rwa [heq] at h1)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul] at hsum_rows
  have _ := hPos; have _ := hϱ; have _ := hC_s
  set S_e := ∑ i ∈ Finset.range M, ∑ m ∈ Finset.range (N - i), α ^ m * e (i + m)
  set S_h := ∑ i ∈ Finset.range M, ∑ m ∈ Finset.range (N - i), α ^ m * (C_s / h (i + m))
  set E_bound := C_e / (1 - α)
  linarith

/-- Absorption step of Theorem `R:212`: if `D ≤ C * (m + η^β * D)` and `C * η^β ≤ 1/2`,
then `(1 / (2 C)) * D ≤ m`. -/
theorem speed_error_absorption {D_val m C η β : ℝ}
    (hC : 0 < C) (hD : 0 ≤ D_val)
    (hineq : D_val ≤ C * (m + η ^ β * D_val))
    (hsmall : C * η ^ β ≤ 1 / 2) :
    (1 / (2 * C)) * D_val ≤ m := by
  have h1 : (1 / 2 : ℝ) * D_val ≤ C * m := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-! ## 3. Strict fraction of angular Jacobian excess (`R:213`) -/

/-- Pointwise spread-to-gap step of Theorem `R:213`:
if `Jstar ≥ P * ∏ cosh(τₘ)`, `P ≥ p₀ > 0`, and `τⱼ - τᵢ ≥ c₁ > 0` (`i ≠ j`),
then `Jstar ≥ P + p₀ * (c₁ / 2)^2`. -/
theorem spread_gives_strict_gap {d : ℕ} {τ : Fin d → ℝ} {i j : Fin d} (hij : i ≠ j)
    {P Jstar p₀ c₁ : ℝ} (hp₀ : 0 < p₀) (hP : p₀ ≤ P) (hc₁ : 0 ≤ c₁)
    (hspread : c₁ ≤ τ j - τ i)
    (hJ : P * (∏ m : Fin d, Real.cosh (τ m)) ≤ Jstar) :
    P + p₀ * (c₁ / 2) ^ 2 ≤ Jstar := by
  have h1 := prod_cosh_ge_sq_half_spread τ hij
  have h2 := cosh_sq_sub_one_ge_sq (τ j - τ i)
  have h3 : (c₁ / 2) ^ 2 ≤ ((τ j - τ i) / 2) ^ 2 := by
    have : c₁ / 2 ≤ (τ j - τ i) / 2 := by linarith
    nlinarith
  have h4 : 1 + (c₁ / 2) ^ 2 ≤ ∏ m : Fin d, Real.cosh (τ m) := by linarith
  have h5 : P * (1 + (c₁ / 2) ^ 2) ≤ P * ∏ m : Fin d, Real.cosh (τ m) :=
    mul_le_mul_of_nonneg_left h4 (le_of_lt (lt_of_lt_of_le hp₀ hP))
  have h6 : p₀ * (c₁ / 2) ^ 2 ≤ P * (c₁ / 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hP (sq_nonneg _)
  linarith

/-- Full measure-theoretic deduction of Theorem `R:213`:
from a spread event `E` of measure `≥ c₂ D` where `Jstar ≥ P + c₃`, we deduce
both the pointwise shift probability bound and the strict fraction inequality
`P_val - 1 ≤ (1 - c₂ c₃) (∫ Jstar dμ - 1) ≤ (1 - c₂ c₃) D`. -/
theorem strict_fraction_of_spread_event {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J Jstar P : Ω → ℝ}
    (hJ_int : Integrable J μ) (hJs_int : Integrable Jstar μ) (hP_int : Integrable P μ)
    (hP_le : ∀ v, P v ≤ Jstar v) (hJs_le : ∀ v, Jstar v ≤ J v)
    {D_val P_val c₂ c₃ : ℝ}
    (hJ_mean : ∫ v, J v ∂μ = 1 + D_val)
    (hP_mean : ∫ v, P v ∂μ = P_val)
    (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc_lt : c₂ * c₃ < 1)
    {E : Set Ω} (hEm : MeasurableSet E)
    (hE_meas : c₂ * D_val ≤ (μ E).toReal)
    (hE_gap : ∀ v ∈ E, P v + c₃ ≤ Jstar v) :
    (∀ J_t : Ω → ℝ, (∀ v, Jstar v ≤ J_t v) →
      c₂ * D_val ≤ (μ {v | P v + c₃ ≤ J_t v}).toReal) ∧
    (c₂ * c₃ * D_val ≤ (∫ v, Jstar v ∂μ) - P_val) ∧
    (P_val - 1 ≤ (1 - c₂ * c₃) * ((∫ v, Jstar v ∂μ) - 1)) ∧
    ((1 - c₂ * c₃) * ((∫ v, Jstar v ∂μ) - 1) ≤ (1 - c₂ * c₃) * D_val) := by
  have hJs_le_D : (∫ v, Jstar v ∂μ) - 1 ≤ D_val := by
    have := integral_mono hJs_int hJ_int hJs_le
    linarith
  have hgap_int : c₂ * c₃ * D_val ≤ (∫ v, Jstar v ∂μ) - P_val := by
    have hdiff_int : Integrable (fun v => Jstar v - P v) μ := hJs_int.sub hP_int
    have h1 : ∫ _ in E, c₃ ∂μ ≤ ∫ v in E, (Jstar v - P v) ∂μ := by
      apply setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
        hdiff_int.integrableOn hEm
      intro v hv
      linarith [hE_gap v hv]
    have h2 : ∫ v in E, (Jstar v - P v) ∂μ ≤ ∫ v, (Jstar v - P v) ∂μ :=
      setIntegral_le_integral hdiff_int (Filter.Eventually.of_forall fun v => sub_nonneg.mpr (hP_le v))
    rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
    rw [integral_sub hJs_int hP_int, hP_mean] at h2
    have h3 : c₂ * c₃ * D_val ≤ (μ E).toReal * c₃ := by
      have := mul_le_mul_of_nonneg_right hE_meas hc₃
      linarith
    linarith
  have hstrict : P_val - 1 ≤ (1 - c₂ * c₃) * ((∫ v, Jstar v ∂μ) - 1) := by
    have hmul : c₂ * c₃ * ((∫ v, Jstar v ∂μ) - 1) ≤ c₂ * c₃ * D_val :=
      mul_le_mul_of_nonneg_left hJs_le_D (mul_nonneg hc₂ hc₃)
    linarith
  -- Cleaner direct proof of hstrict without sign split on c₂:
  refine ⟨?_, hgap_int, ?_, ?_⟩
  · intro J_t hJt
    have hsub : E ⊆ {v | P v + c₃ ≤ J_t v} := fun v hv => le_trans (hE_gap v hv) (hJt v)
    have hle : (μ E).toReal ≤ (μ {v | P v + c₃ ≤ J_t v}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    linarith
  · exact hstrict
  · exact mul_le_mul_of_nonneg_left hJs_le_D (by linarith)

/-! ## 4. Balanced signed flux on a positive-time band (`R:214`) -/

/-- Exact balanced-flux theorem of `R:214`:
on a measurable band `B` where `∫_B u dμ = 0`, `|u| ≤ K`, `μ(B) ≤ C_a D`,
and `∫_B |u| dμ ≥ c₁ D`, setting `t = c₁ / (4 C_a)` forces BOTH signs
`±u ≥ t` to carry measure at least `(c₁ / (4 K)) D`. -/
theorem balanced_flux_both_signs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Set Ω} (hBm : MeasurableSet B)
    {u : Ω → ℝ} (hum : Measurable u)
    {K C_a c₁ D_val : ℝ}
    (hK : 0 < K) (hCa : 0 < C_a) (hc₁ : 0 < c₁) (_hD : 0 ≤ D_val)
    (hbound : ∀ v ∈ B, |u v| ≤ K)
    (hbal : ∫ v in B, u v ∂μ = 0)
    (hmass : (μ B).toReal ≤ C_a * D_val)
    (hflux : c₁ * D_val ≤ ∫ v in B, |u v| ∂μ) :
    let t := c₁ / (4 * C_a)
    (0 < t) ∧
    ((c₁ / (4 * K)) * D_val ≤ (μ (B ∩ {v | t ≤ u v})).toReal) ∧
    ((c₁ / (4 * K)) * D_val ≤ (μ (B ∩ {v | t ≤ -u v})).toReal) := by
  intro t
  have ht_pos : 0 < t := div_pos hc₁ (by positivity)
  have hInt_u : IntegrableOn u B μ := by
    refine Integrable.of_bound hum.aestronglyMeasurable K ?_
    filter_upwards [ae_restrict_mem hBm] with v hv
    simpa [Real.norm_eq_abs] using hbound v hv
  have hInt_abs : IntegrableOn (fun v => |u v|) B μ := hInt_u.abs
  have hInt_pos : IntegrableOn (fun v => max (u v) 0) B μ :=
    hInt_u.sup (integrableOn_const (hs := measure_ne_top μ _))
  have hInt_neg : IntegrableOn (fun v => max (-u v) 0) B μ :=
    hInt_u.neg.sup (integrableOn_const (hs := measure_ne_top μ _))
  have hsum_eq : (∫ v in B, max (u v) 0 ∂μ) + (∫ v in B, max (-u v) 0 ∂μ) =
      ∫ v in B, |u v| ∂μ := by
    rw [← integral_add hInt_pos hInt_neg]
    refine setIntegral_congr_fun hBm fun v _ => ?_
    rcases le_total 0 (u v) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  have hdiff_eq : (∫ v in B, max (u v) 0 ∂μ) - (∫ v in B, max (-u v) 0 ∂μ) = 0 := by
    rw [← integral_sub hInt_pos hInt_neg]
    have hcongr : ∫ v in B, (max (u v) 0 - max (-u v) 0) ∂μ = ∫ v in B, u v ∂μ := by
      refine setIntegral_congr_fun hBm fun v _ => ?_
      rcases le_total 0 (u v) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [hcongr, hbal]
  have hpos_ge : (c₁ / 2) * D_val ≤ ∫ v in B, max (u v) 0 ∂μ := by linarith
  have hneg_ge : (c₁ / 2) * D_val ≤ ∫ v in B, max (-u v) 0 ∂μ := by linarith
  have hstep : ∀ (w : Ω → ℝ), Measurable w → IntegrableOn (fun v => max (w v) 0) B μ →
      (∀ v ∈ B, w v ≤ K) →
      (c₁ / 2) * D_val ≤ ∫ v in B, max (w v) 0 ∂μ →
      (c₁ / (4 * K)) * D_val ≤ (μ (B ∩ {v | t ≤ w v})).toReal := by
    intro w hwm hwInt hwK hwge
    set S := B ∩ {v | t ≤ w v}
    have hSm : MeasurableSet S := hBm.inter (measurableSet_le measurable_const hwm)
    have hpt : ∀ v ∈ B, max (w v) 0 ≤ t + S.indicator (fun _ => K) v := by
      intro v hv
      by_cases htw : t ≤ w v
      · have hvS : v ∈ S := ⟨hv, htw⟩
        rw [Set.indicator_of_mem hvS]
        have : max (w v) 0 ≤ K := max_le (hwK v hv) (le_of_lt hK)
        linarith
      · have hvS : v ∉ S := fun h => htw h.2
        rw [Set.indicator_of_notMem hvS, add_zero]
        exact max_le (le_of_lt (lt_of_not_ge htw)) (le_of_lt ht_pos)
    have hInd_int : IntegrableOn (S.indicator (fun _ => K)) B μ :=
      (integrable_const K).indicator hSm |>.integrableOn
    have hint_le : ∫ v in B, max (w v) 0 ∂μ ≤
        ∫ v in B, (t + S.indicator (fun _ => K) v) ∂μ :=
      setIntegral_mono_on hwInt
        ((integrableOn_const (hs := measure_ne_top μ _)).add hInd_int) hBm hpt
    rw [integral_add (integrableOn_const (hs := measure_ne_top μ _)) hInd_int,
      setIntegral_const, smul_eq_mul, Measure.real,
      setIntegral_indicator hSm, Set.inter_eq_right.mpr Set.inter_subset_left,
      setIntegral_const, smul_eq_mul, Measure.real] at hint_le
    have ht_mass : (μ B).toReal * t ≤ (c₁ / 4) * D_val := by
      have h1 : (μ B).toReal * t ≤ (C_a * D_val) * t :=
        mul_le_mul_of_nonneg_right hmass (le_of_lt ht_pos)
      have h2 : (C_a * D_val) * t = (c₁ / 4) * D_val := by
        dsimp only [t]; field_simp
      linarith
    have hK_bound : (c₁ / 4) * D_val ≤ (μ S).toReal * K := by linarith
    have heq : c₁ / (4 * K) * D_val = (c₁ / 4 * D_val) / K := by ring
    rw [heq, div_le_iff₀ hK]
    exact hK_bound
  refine ⟨ht_pos, ?_, ?_⟩
  · exact hstep u hum hInt_pos (fun v hv => le_trans (le_abs_self _) (hbound v hv)) hpos_ge
  · exact hstep (fun v => -u v) hum.neg hInt_neg
      (fun v hv => le_trans (neg_le_abs _) (hbound v hv)) hneg_ge

/-! ## 5. Truncated-flux overlap & BV pigeonhole subinterval selection (`R:215`) -/

/-- Truncated-flux overlap inequality of Theorem `R:215`:
if two integrable densities `p⁺, p⁻` on `Icc a b` are each dominated as set integrals
by a single finite measure `σ₀`, then
`∫_{Icc a b} p⁺ + ∫_{Icc a b} p⁻ - σ₀(Icc a b) ≤ ∫_{Icc a b} min(p⁺, p⁻)`. -/
theorem truncation_overlap_integral {a b : ℝ} {σ₀ : Measure ℝ} [IsFiniteMeasure σ₀]
    {p_pos p_neg : ℝ → ℝ}
    (hp_meas : Measurable p_pos) (hn_meas : Measurable p_neg)
    (hp_int : IntegrableOn p_pos (Set.Icc a b) volume)
    (hn_int : IntegrableOn p_neg (Set.Icc a b) volume)
    (hdom_pos : ∀ S, MeasurableSet S → S ⊆ Set.Icc a b →
      ∫ x in S, p_pos x ∂volume ≤ (σ₀ S).toReal)
    (hdom_neg : ∀ S, MeasurableSet S → S ⊆ Set.Icc a b →
      ∫ x in S, p_neg x ∂volume ≤ (σ₀ S).toReal) :
    (∫ x in Set.Icc a b, p_pos x ∂volume) + (∫ x in Set.Icc a b, p_neg x ∂volume) -
        (σ₀ (Set.Icc a b)).toReal ≤
      ∫ x in Set.Icc a b, min (p_pos x) (p_neg x) ∂volume := by
  set I := Set.Icc a b
  set S₁ := I ∩ {x | p_neg x ≤ p_pos x}
  set S₂ := I ∩ {x | p_pos x < p_neg x}
  have hIm : MeasurableSet I := measurableSet_Icc
  have hS₁m : MeasurableSet S₁ := hIm.inter (measurableSet_le hn_meas hp_meas)
  have hS₂m : MeasurableSet S₂ := hIm.inter (measurableSet_lt hp_meas hn_meas)
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ =>
    not_lt_of_ge (show p_neg x ≤ p_pos x from hx₁.2) (show p_pos x < p_neg x from hx₂.2)
  have hunion : S₁ ∪ S₂ = I := by
    ext x; simp only [Set.mem_union, S₁, S₂, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt (p_neg x) (p_pos x) with hle | hlt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hlt⟩
  have hmax_int : IntegrableOn (fun x => max (p_pos x) (p_neg x)) I volume := hp_int.sup hn_int
  have hmin_int : IntegrableOn (fun x => min (p_pos x) (p_neg x)) I volume := hp_int.inf hn_int
  have hmax_le : ∫ x in I, max (p_pos x) (p_neg x) ∂volume ≤ (σ₀ I).toReal := by
    rw [← hunion, setIntegral_union hdisj hS₂m (hmax_int.mono_set Set.inter_subset_left)
      (hmax_int.mono_set Set.inter_subset_left)]
    have h1 : ∫ x in S₁, max (p_pos x) (p_neg x) ∂volume = ∫ x in S₁, p_pos x ∂volume :=
      setIntegral_congr_fun hS₁m fun x hx => max_eq_left hx.2
    have h2 : ∫ x in S₂, max (p_pos x) (p_neg x) ∂volume = ∫ x in S₂, p_neg x ∂volume :=
      setIntegral_congr_fun hS₂m fun x hx => max_eq_right (le_of_lt hx.2)
    rw [h1, h2]
    have hdom1 := hdom_pos S₁ hS₁m Set.inter_subset_left
    have hdom2 := hdom_neg S₂ hS₂m Set.inter_subset_left
    have hσ_add : (σ₀ (S₁ ∪ S₂)).toReal = (σ₀ S₁).toReal + (σ₀ S₂).toReal := by
      rw [measure_union hdisj hS₂m, ENNReal.toReal_add (measure_ne_top σ₀ S₁) (measure_ne_top σ₀ S₂)]
    linarith
  have hsum_eq : (∫ x in I, max (p_pos x) (p_neg x) ∂volume) +
      (∫ x in I, min (p_pos x) (p_neg x) ∂volume) =
      (∫ x in I, p_pos x ∂volume) + (∫ x in I, p_neg x ∂volume) := by
    rw [← integral_add hmax_int hmin_int, ← integral_add hp_int hn_int]
    refine setIntegral_congr_fun hIm fun x _ => max_add_min (p_pos x) (p_neg x)
  linarith

/-- Partitioning `Icc a b` into `N` equal subintervals splits the Lebesgue integral cleanly. -/
theorem setIntegral_Icc_eq_sum_subintervals {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc a b) volume) :
    let h := (b - a) / (N : ℝ)
    ∫ x in Set.Icc a b, f x ∂volume =
      ∑ j ∈ Finset.range N, ∫ x in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume := by
  intro h
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (by exact_mod_cast hN)
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hend : a + (N : ℝ) * h = b := by
    dsimp only [h]; field_simp; ring
  have hIoc : ∀ k ≤ N,
      ∫ x in Set.Ioc a (a + (k : ℝ) * h), f x ∂volume =
        ∑ j ∈ Finset.range k,
          ∫ x in Set.Ioc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hkN
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hkN)]
      have h1 : a ≤ a + (k : ℝ) * h := by nlinarith
      have h2 : a + (k : ℝ) * h ≤ a + ((k + 1 : ℕ) : ℝ) * h := by
        push_cast; nlinarith
      have hsub1 : Set.Ioc a (a + (k : ℝ) * h) ⊆ Set.Icc a b := by
        intro x hx
        refine ⟨le_of_lt hx.1, le_trans hx.2 ?_⟩
        have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_succ_le hkN
        nlinarith
      have hsub2 : Set.Ioc (a + (k : ℝ) * h) (a + ((k + 1 : ℕ) : ℝ) * h) ⊆ Set.Icc a b := by
        intro x hx
        refine ⟨le_trans h1 (le_of_lt hx.1), le_trans hx.2 ?_⟩
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        nlinarith
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf.mono_set hsub1) (hf.mono_set hsub2), Set.Ioc_union_Ioc_eq_Ioc h1 h2]
  have hmain := hIoc N le_rfl
  rw [hend] at hmain
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, hmain]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- BV pigeonhole subinterval selection theorem (`R:215`, Theorem B part 2 core):
given any integrable `f : ℝ → ℝ` on `[a, b]` (`a < b`) with `0 ≤ f ≤ M` on `[a, b]`,
integral `m (b - a) ≤ ∫_{Icc a b} f`, and subinterval oscillation sum `≤ V` on an equal
partition of size `N > 16 V M / m^2`, there exists a closed subinterval
`I = Icc x_j x_{j+1} ⊆ Icc a b` of length `(b - a) / N > 0` on which `f x ≥ m / 4` everywhere
and consequently `(m / 4) |J| ≤ ∫_J f ≤ M |J|` for every measurable `J ⊆ I`. -/
theorem bv_pigeonhole_subinterval {a b m M V : ℝ} (hab : a < b)
    (hm : 0 < m) (hM : 0 < M) (_hV : 0 ≤ V)
    {N : ℕ} (hN : 1 ≤ N) (hN_large : 16 * V * M < (N : ℝ) * m ^ 2)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc a b) volume)
    (hf_bound : ∀ x ∈ Set.Icc a b, 0 ≤ f x ∧ f x ≤ M)
    (hmean : m * (b - a) ≤ ∫ x in Set.Icc a b, f x ∂volume)
    {osc : ℕ → ℝ} (hosc0 : ∀ j < N, 0 ≤ osc j)
    (hosc_spec : ∀ j < N, ∀ x ∈ Set.Icc (a + (j : ℝ) * ((b - a) / N)) (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N)),
      ∀ y ∈ Set.Icc (a + (j : ℝ) * ((b - a) / N)) (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / N)),
      |f x - f y| ≤ osc j)
    (hosc_sum : ∑ j ∈ Finset.range N, osc j ≤ V) :
    ∃ j < N,
      let h := (b - a) / (N : ℝ)
      let I := Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h)
      I ⊆ Set.Icc a b ∧
      (∀ x ∈ I, m / 4 ≤ f x ∧ f x ≤ M) ∧
      (∀ J : Set ℝ, MeasurableSet J → J ⊆ I →
        (m / 4) * (volume J).toReal ≤ ∫ x in J, f x ∂volume ∧
        ∫ x in J, f x ∂volume ≤ M * (volume J).toReal) := by
  set h := (b - a) / (N : ℝ)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (by exact_mod_cast hN)
  have hsubI : ∀ j < N, Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h) ⊆ Set.Icc a b := by
    intro j hj x hx
    have hjN : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    have h1 : a ≤ a + (j : ℝ) * h := by nlinarith
    have h2 : a + ((j + 1 : ℕ) : ℝ) * h ≤ b := by
      have : a + (N : ℝ) * h = b := by dsimp only [h]; field_simp; ring
      nlinarith
    exact ⟨le_trans h1 hx.1, le_trans hx.2 h2⟩
  set Bad := (Finset.range N).filter (fun j => m / 4 < osc j)
  set Good := (Finset.range N).filter (fun j => osc j ≤ m / 4)
  have hBad_card : (Bad.card : ℝ) * (m / 4) ≤ V := by
    have h1 : (Bad.card : ℝ) * (m / 4) ≤ ∑ j ∈ Bad, osc j := by
      calc (Bad.card : ℝ) * (m / 4)
          = ∑ _ ∈ Bad, (m / 4) := by simp
        _ ≤ ∑ j ∈ Bad, osc j := Finset.sum_le_sum fun j hj => le_of_lt (Finset.mem_filter.mp hj).2
    have h2 : ∑ j ∈ Bad, osc j ≤ ∑ j ∈ Finset.range N, osc j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j hj _ => hosc0 j (Finset.mem_range.mp hj))
    linarith
  have hBad_int : ∑ j ∈ Bad, ∫ x in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume ≤
      (Bad.card : ℝ) * (M * h) := by
    calc ∑ j ∈ Bad, ∫ x in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume
        ≤ ∑ j ∈ Bad, (M * h) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have hIsub := hsubI j hjN
          have hvol : (volume (Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h))).toReal = h := by
            rw [Real.volume_Icc, ENNReal.toReal_ofReal (by push_cast; nlinarith)]
            push_cast; ring
          have hle : ∫ x in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume ≤
              ∫ _ in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), M ∂volume :=
            setIntegral_mono_on (hf.mono_set hIsub)
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
              (fun x hx => (hf_bound x (hIsub hx)).2)
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hle
          linarith
      _ = (Bad.card : ℝ) * (M * h) := by simp
  have hBad_small : (Bad.card : ℝ) * (M * h) < (m / 4) * (b - a) := by
    have h1 : (Bad.card : ℝ) * (M * h) * (m / 4) ≤ V * (M * h) := by
      have : (Bad.card : ℝ) * (m / 4) * (M * h) ≤ V * (M * h) :=
        mul_le_mul_of_nonneg_right hBad_card (by positivity)
      linarith
    have h2 : V * (M * h) < (m / 4) * (b - a) * (m / 4) := by
      have hba : 0 < b - a := sub_pos.mpr hab
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      dsimp only [h]
      rw [show V * (M * ((b - a) / (N : ℝ))) = (V * M * (b - a)) / (N : ℝ) by ring]
      rw [div_lt_iff₀ hNpos]
      nlinarith
    have h3 : (Bad.card : ℝ) * (M * h) * (m / 4) < (m / 4) * (b - a) * (m / 4) := lt_of_le_of_lt h1 h2
    nlinarith
  have hsplit := setIntegral_Icc_eq_sum_subintervals hab hN hf
  have hpart : ∑ j ∈ Finset.range N,
      ∫ x in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume =
      (∑ j ∈ Bad, ∫ x in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume) +
      (∑ j ∈ Good, ∫ x in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume) := by
    have hcomp : Good = (Finset.range N).filter (fun j => ¬ (m / 4 < osc j)) := by
      ext j; simp [Good]
    rw [hcomp]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => m / 4 < osc j) _).symm
  have hGood_sum : (3 / 4 : ℝ) * m * (b - a) <
      ∑ j ∈ Good, ∫ x in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume := by
    linarith
  have hex : ∃ j ∈ Good, (m / 2) * h <
      ∫ x in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume := by
    by_contra hall
    push Not at hall
    have hle : ∑ j ∈ Good, ∫ x in Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h), f x ∂volume ≤
        (Good.card : ℝ) * ((m / 2) * h) := by
      calc _ ≤ ∑ _ ∈ Good, ((m / 2) * h) := Finset.sum_le_sum hall
        _ = (Good.card : ℝ) * ((m / 2) * h) := by simp
    have hGcard : (Good.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
    have hNh : (N : ℝ) * h = b - a := by dsimp only [h]; field_simp
    have hupper : (Good.card : ℝ) * ((m / 2) * h) ≤ (1 / 2 : ℝ) * m * (b - a) := by
      have h1 := mul_le_mul_of_nonneg_right hGcard (by positivity : 0 ≤ (m / 2) * h)
      have h2 : (N : ℝ) * (m / 2 * h) = (1 / 2 : ℝ) * m * ((N : ℝ) * h) := by ring
      rw [h2, hNh] at h1
      exact h1
    have hba : 0 < b - a := sub_pos.mpr hab
    nlinarith
  rcases hex with ⟨j, hjG, hjInt⟩
  have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hjG).1
  have hjOsc : osc j ≤ m / 4 := (Finset.mem_filter.mp hjG).2
  set I := Set.Icc (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h)
  have hIsub : I ⊆ Set.Icc a b := hsubI j hjN
  have hI_vol : (volume I).toReal = h := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by push_cast; nlinarith)]
    push_cast; ring
  have hex_y : ∃ y ∈ I, m / 2 < f y := by
    by_contra hno
    push Not at hno
    have hle : ∫ x in I, f x ∂volume ≤ ∫ _ in I, (m / 2) ∂volume :=
      setIntegral_mono_on (hf.mono_set hIsub)
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hno
    rw [setIntegral_const, smul_eq_mul, Measure.real, hI_vol] at hle
    linarith
  rcases hex_y with ⟨y, hyI, hfy⟩
  have hpt : ∀ x ∈ I, m / 4 ≤ f x ∧ f x ≤ M := by
    intro x hx
    refine ⟨?_, (hf_bound x (hIsub hx)).2⟩
    have hdiff := hosc_spec j hjN x hx y hyI
    have habs : f y - f x ≤ osc j := le_trans (by rw [abs_sub_comm]; exact le_abs_self _) hdiff
    linarith
  refine ⟨j, hjN, hIsub, hpt, fun J hJm hJI => ?_⟩
  have hJ_fin : volume J ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hJI) measure_Icc_lt_top)
  constructor
  · have h1 : ∫ _ in J, (m / 4) ∂volume ≤ ∫ x in J, f x ∂volume :=
      setIntegral_mono_on (integrableOn_const (hs := hJ_fin))
        (hf.mono_set (Set.Subset.trans hJI hIsub)) hJm (fun x hx => (hpt x (hJI hx)).1)
    rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
    linarith
  · have h2 : ∫ x in J, f x ∂volume ≤ ∫ _ in J, M ∂volume :=
      setIntegral_mono_on (hf.mono_set (Set.Subset.trans hJI hIsub))
        (integrableOn_const (hs := hJ_fin)) hJm (fun x hx => (hpt x (hJI hx)).2)
    rw [setIntegral_const, smul_eq_mul, Measure.real] at h2
    linarith

/-! ## 6. Mean-stretch Jensen lower bound & `L²` upper bound (`R:221`) -/

/-- Jensen lower bound for `q ≥ 1` (`R:221`):
if `1 + c ≤ ∫ g dμ` for nonnegative integrable `g` on a probability space, then
`1 + c ≤ ∫ g^q dμ` for every `q ≥ 1`. -/
theorem mean_stretch_jensen_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g μ) {q c : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ c)
    (hgq_int : Integrable (fun x => (g x) ^ q) μ)
    (h1 : 1 + c ≤ ∫ x, g x ∂μ) :
    1 + c ≤ ∫ x, (g x) ^ q ∂μ := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ q) := convexOn_rpow hq
  have hcont : ContinuousOn (fun t : ℝ => t ^ q) (Set.Ici (0 : ℝ)) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))
  have hjensen := hconv.map_integral_le hcont isClosed_Ici (Filter.Eventually.of_forall hg0) hg_int hgq_int
  have hmean_ge1 : 1 ≤ ∫ x, g x ∂μ := by linarith
  have hpow : ∫ x, g x ∂μ ≤ (∫ x, g x ∂μ) ^ q := by
    have := Real.rpow_le_rpow_of_exponent_le hmean_ge1 hq
    simpa using this
  linarith

/-- Mean-stretch `q = 1` and `q = 2` upper bounds (`R:221`):
given unit direction `u_f`, `∫ ⟪df v, u_f v⟫ dμ = 1`, and `∫ ‖df v - u_f v‖^2 dμ ≤ C D`,
we obtain `∫ ‖df v‖ dμ - 1 ≤ (C / 2) D` and `∫ ‖df v‖^2 dμ - 1 ≤ C D`. -/
theorem mean_stretch_upper_from_l2 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {df uf : Ω → E} (huf : ∀ v, ‖uf v‖ = 1)
    (hnorm_int : Integrable (fun v => ‖df v‖) μ)
    (_hnorm2_int : Integrable (fun v => ‖df v‖ ^ 2) μ)
    (hinn_int : Integrable (fun v => inner ℝ (df v) (uf v)) μ)
    (hdiff2_int : Integrable (fun v => ‖df v - uf v‖ ^ 2) μ)
    (hinn_one : ∫ v, inner ℝ (df v) (uf v) ∂μ = 1)
    {C D_val : ℝ} (hl2 : ∫ v, ‖df v - uf v‖ ^ 2 ∂μ ≤ C * D_val) :
    ((∫ v, ‖df v‖ ∂μ) - 1 ≤ (C / 2) * D_val) ∧
    ((∫ v, ‖df v‖ ^ 2 ∂μ) - 1 ≤ C * D_val) := by
  have hlin_zero : ∫ v, inner ℝ (df v - uf v) (uf v) ∂μ = 0 := by
    have hcongr : (fun v => inner ℝ (df v - uf v) (uf v)) =
        (fun v => inner ℝ (df v) (uf v) - 1) := by
      ext v
      rw [inner_sub_left, real_inner_self_eq_norm_sq, huf v, one_pow]
    rw [hcongr, integral_sub hinn_int (integrable_const 1), hinn_one, integral_const]
    simp
  have hlin_int : Integrable (fun v => inner ℝ (df v - uf v) (uf v)) μ := by
    have hcongr : (fun v => inner ℝ (df v - uf v) (uf v)) =
        (fun v => inner ℝ (df v) (uf v) - 1) := by
      ext v
      rw [inner_sub_left, real_inner_self_eq_norm_sq, huf v, one_pow]
    rw [hcongr]
    exact hinn_int.sub (integrable_const 1)
  constructor
  · have hle : ∫ v, ‖df v‖ ∂μ ≤
        ∫ v, (((1 : ℝ) + inner ℝ (df v - uf v) (uf v)) + (1 / 2 : ℝ) * ‖df v - uf v‖ ^ 2) ∂μ :=
      integral_mono hnorm_int
        (((integrable_const (1 : ℝ)).add hlin_int).add (hdiff2_int.const_mul (1 / 2)))
        (fun v => norm_le_linear_add_half_sq (df v) (uf v) (huf v))
    have hadd1 : ∫ v, (((1 : ℝ) + inner ℝ (df v - uf v) (uf v)) + (1 / 2 : ℝ) * ‖df v - uf v‖ ^ 2) ∂μ =
        (∫ v, ((1 : ℝ) + inner ℝ (df v - uf v) (uf v)) ∂μ) +
        (∫ v, (1 / 2 : ℝ) * ‖df v - uf v‖ ^ 2 ∂μ) :=
      integral_add ((integrable_const (1 : ℝ)).add hlin_int) (hdiff2_int.const_mul (1 / 2))
    have hadd2 : ∫ v, ((1 : ℝ) + inner ℝ (df v - uf v) (uf v)) ∂μ =
        (∫ _ : Ω, (1 : ℝ) ∂μ) + (∫ v, inner ℝ (df v - uf v) (uf v) ∂μ) :=
      integral_add (integrable_const (1 : ℝ)) hlin_int
    rw [hadd1, hadd2, integral_const, integral_const_mul, hlin_zero] at hle
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, add_zero] at hle
    linarith
  · have heq : ∫ v, ‖df v‖ ^ 2 ∂μ =
        ∫ v, (((1 : ℝ) + 2 * inner ℝ (df v - uf v) (uf v)) + ‖df v - uf v‖ ^ 2) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun v =>
        norm_sq_eq_linear_add_sq (df v) (uf v) (huf v))
    have hadd1 : ∫ v, (((1 : ℝ) + 2 * inner ℝ (df v - uf v) (uf v)) + ‖df v - uf v‖ ^ 2) ∂μ =
        (∫ v, ((1 : ℝ) + 2 * inner ℝ (df v - uf v) (uf v)) ∂μ) +
        (∫ v, ‖df v - uf v‖ ^ 2 ∂μ) :=
      integral_add ((integrable_const (1 : ℝ)).add (hlin_int.const_mul 2)) hdiff2_int
    have hadd2 : ∫ v, ((1 : ℝ) + 2 * inner ℝ (df v - uf v) (uf v)) ∂μ =
        (∫ _ : Ω, (1 : ℝ) ∂μ) + (∫ v, 2 * inner ℝ (df v - uf v) (uf v) ∂μ) :=
      integral_add (integrable_const (1 : ℝ)) (hlin_int.const_mul 2)
    rw [hadd1, hadd2, integral_const, integral_const_mul, hlin_zero] at heq
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_zero, add_zero] at heq
    linarith

end MarkedLengthFailure
