-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthFailure.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Metric, Busemann, Shell, and Angle Rigidity Engines for Theorem D (`R:98`--`R:131`)

Unconditional Lean 4 proofs (from Lean's three standard axioms only) of the
quantitative and asymptotic rigidity deductions behind all five tests of
Theorem D:

1. **Four loops (`R:131`, Theorem D(1)):**
   `four_loops_busemann_hinge_bound` and `four_loops_asymptotic_rigidity`
   prove that `Q_Y(g) - Q_X(g) ≥ 4 log cosh(δ(x)/2) - C_M e^{-T}` together with
   `Q_Y ≤ Q_X` on large-distance quadruples forces `δ(x) = 0`.
2. **One translate (`R:122`, Theorem D(2)):**
   `one_translate_one_sided_forces_zero` proves that symmetric extreme values
   `sup_ℓ min_{g ∈ A} Δ_g = 2 M_b` and `inf_ℓ max_{g ∈ A} Δ_g = -2 M_b` turn
   either one-sided comparison into `M_b = 0`.
3. **One angle (`R:115`, Theorem D(4)):**
   `antipode_extrema_sum_nonneg`, `antipode_extrema_sum_upper`, and
   `one_angle_small_error_forces_small_diam`.
4. **Scalar curvature on unit balls (`R:98`, `R:103`, Theorem D(5)):**
   `geometric_shell_sum_le`, `scalar_deficit_uniform_corollary`
   (`a(x) ≤ C (1 - e^{-(d-1)})^{-1/d} s^{1/d}`), `scalar_deficit_local_shell_extraction`
   (the sharp exponential-weight shell extraction of `R:103`), and
   `scalar_deficit_small_forces_small_diam`.
-/

@[expose] public section

noncomputable section

namespace MarkedLengthFailure

open scoped BigOperators

/-! ## 1. Four loops rigidity engine (`R:131`, Theorem D(1)) -/

/-- Two-pair Busemann hinge lower bound for Theorem `R:131`:
if `U ≥ 2 log cosh(d₁) + 2 log cosh(d₂)` and `δ ≤ d₁ + d₂` (`δ ≥ 0`), then
`4 log cosh(δ / 2) ≤ U`. -/
theorem four_loops_busemann_hinge_bound {U d₁ d₂ δ : ℝ}
    (hδ : 0 ≤ δ) (htri : δ ≤ d₁ + d₂)
    (hU : 2 * Real.log (Real.cosh d₁) + 2 * Real.log (Real.cosh d₂) ≤ U) :
    4 * Real.log (Real.cosh (δ / 2)) ≤ U :=
  le_trans (four_loop_log_cosh_bound hδ htri) hU

/-- Asymptotic `T → ∞` deduction of Theorem `R:131` (Theorem D(1)):
if `4 log cosh(δ / 2) - C_M e^{-T} ≤ 0` for all sufficiently large `T`, then `δ = 0`. -/
theorem four_loops_asymptotic_rigidity {δ C_M T₀ : ℝ}
    (hδ : 0 ≤ δ) (hC : 0 ≤ C_M)
    (hbound : ∀ T : ℝ, T₀ ≤ T → 4 * Real.log (Real.cosh (δ / 2)) - C_M * Real.exp (-T) ≤ 0) :
    δ = 0 := by
  have hlc_le : 4 * Real.log (Real.cosh (δ / 2)) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set L := 4 * Real.log (Real.cosh (δ / 2))
    let T := max T₀ (Real.log ((C_M + 1) / L) + 1)
    have hT0 : T₀ ≤ T := le_max_left _ _
    have hT1 : Real.log ((C_M + 1) / L) < T := by
      have := le_max_right T₀ (Real.log ((C_M + 1) / L) + 1)
      linarith
    have hexp : (C_M + 1) / L < Real.exp T := by
      rw [← Real.exp_log (div_pos (by linarith) hpos)]
      exact Real.exp_lt_exp.mpr hT1
    have hstep : C_M * Real.exp (-T) < L := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos T)]
      have h1 : C_M + 1 < L * Real.exp T := by
        have := (div_lt_iff₀ hpos).mp hexp
        linarith
      linarith
    linarith [hbound T hT0]
  have hlc_ge : 0 ≤ 4 * Real.log (Real.cosh (δ / 2)) := by
    linarith [log_cosh_nonneg (δ / 2)]
  have hlc_eq : Real.log (Real.cosh (δ / 2)) = 0 := by linarith
  have hhalf : δ / 2 = 0 := (log_cosh_eq_zero_iff (δ / 2)).mp hlc_eq
  have _ := hδ
  linarith

/-! ## 2. One translate symmetric extremum engine (`R:122`, Theorem D(2)) -/

/-- One-sided rigidity from symmetric opposite extrema (`R:122`, Theorem D(2)):
if `M_b ≥ 0`, for every `ε > 0` there is an admissible axis `ℓ` with `Δ ℓ g ≥ 2 M_b - ε`
for all `g ∈ A`, and another with `Δ ℓ g ≤ -2 M_b + ε` for all `g ∈ A`, then
either one-sided condition (`∀ ℓ, ∃ g, Δ ℓ g ≤ 0` or `∀ ℓ, ∃ g, 0 ≤ Δ ℓ g`) forces `M_b = 0`. -/
theorem one_translate_one_sided_forces_zero {L A : Type*} (Δ : L → A → ℝ) {M_b : ℝ}
    (hM : 0 ≤ M_b)
    (hsup : ∀ ε : ℝ, 0 < ε → ∃ ℓ : L, ∀ g : A, 2 * M_b - ε ≤ Δ ℓ g)
    (hinf : ∀ ε : ℝ, 0 < ε → ∃ ℓ : L, ∀ g : A, Δ ℓ g ≤ -2 * M_b + ε)
    (hside : (∀ ℓ : L, ∃ g : A, Δ ℓ g ≤ 0) ∨ (∀ ℓ : L, ∃ g : A, 0 ≤ Δ ℓ g)) :
    M_b = 0 := by
  by_contra hne
  have hpos : 0 < M_b := lt_of_le_of_ne hM (Ne.symm hne)
  rcases hside with hle | hge
  · rcases hsup M_b hpos with ⟨ℓ, hℓ⟩
    rcases hle ℓ with ⟨g, hg⟩
    linarith [hℓ g]
  · rcases hinf M_b hpos with ⟨ℓ, hℓ⟩
    rcases hge ℓ with ⟨g, hg⟩
    linarith [hℓ g]

/-! ## 3. One angle antipode extrema & rigidity engine (`R:115`, Theorem D(4)) -/

/-- Antipode lower bound (`R:115` eq. `O:angletwoextrema`):
if `B a + B (neg a) ≥ 0` on a symmetric set `S` and `m ≤ B ≤ M` on `S`, then `0 ≤ m + M`. -/
theorem antipode_extrema_sum_nonneg {α : Type*} {S : Set α} (neg : α → α)
    (hneg : ∀ a ∈ S, neg a ∈ S) {B : α → ℝ} {m M : ℝ}
    (hm_att : ∃ a ∈ S, B a = m)
    (hM : ∀ a ∈ S, B a ≤ M)
    (hanti : ∀ a ∈ S, 0 ≤ B a + B (neg a)) :
    0 ≤ m + M := by
  rcases hm_att with ⟨a, haS, rfl⟩
  have h1 := hanti a haS
  have h2 := hM (neg a) (hneg a haS)
  linarith

/-- Antipode upper bound (`R:115` eq. `O:angletwoextrema`):
if a maximizer `a'` (`B a' = M`) admits an approximate antipode `a'' ∈ S` with
`B a' + B a'' ≤ η`, then `m + M ≤ η`. -/
theorem antipode_extrema_sum_upper {α : Type*} {S : Set α} {B : α → ℝ} {m M η : ℝ}
    (hm : ∀ a ∈ S, m ≤ B a)
    (hpair : ∃ a' ∈ S, ∃ a'' ∈ S, B a' = M ∧ B a' + B a'' ≤ η) :
    m + M ≤ η := by
  rcases hpair with ⟨a', _, a'', ha''S, hM', hsum⟩
  have h1 := hm a'' ha''S
  linarith

/-- Quantitative threshold for Theorem `R:115` (Theorem D(4)):
if `a ≤ C * E^p` (`C > 0`, `p > 0`, `0 ≤ E`) and `E ≤ (δ₀ / (2 C))^(1/p)` (`δ₀ > 0`),
then `a < δ₀`. -/
theorem one_angle_small_error_forces_small_diam {a C E p δ₀ : ℝ}
    (hC : 0 < C) (hp : 0 < p) (hE0 : 0 ≤ E) (hδ₀ : 0 < δ₀)
    (ha : a ≤ C * E ^ p)
    (hE : E ≤ (δ₀ / (2 * C)) ^ (1 / p)) :
    a < δ₀ := by
  have hbase_pos : 0 < δ₀ / (2 * C) := div_pos hδ₀ (by positivity)
  have hpow : E ^ p ≤ ((δ₀ / (2 * C)) ^ (1 / p)) ^ p :=
    Real.rpow_le_rpow hE0 hE (le_of_lt hp)
  rw [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt hp),
    Real.rpow_one] at hpow
  have hmul : C * E ^ p ≤ C * (δ₀ / (2 * C)) := mul_le_mul_of_nonneg_left hpow (le_of_lt hC)
  have hsimp : C * (δ₀ / (2 * C)) = δ₀ / 2 := by field_simp
  linarith

/-! ## 4. Scalar curvature on unit balls (`R:98`, `R:103`, Theorem D(5)) -/

/-- Exact geometric-series upper bound for exponentially decaying shell weights (`R:103`). -/
theorem geometric_shell_sum_le {r : ℝ} (hr : 0 < r) (R : ℕ) :
    ∑ l ∈ Finset.range R, Real.exp (-r * (l : ℝ)) ≤ (1 - Real.exp (-r))⁻¹ := by
  set q := Real.exp (-r)
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : ∀ l : ℕ, Real.exp (-r * (l : ℝ)) = q ^ l := fun l => by
    rw [← Real.exp_natCast_mul]
    congr 1; ring
  simp_rw [hpow]
  rw [geom_sum_eq (ne_of_lt hq1)]
  have hdiv : (q ^ R - 1) / (q - 1) = (1 - q ^ R) / (1 - q) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr (ne_of_lt hq1)) (sub_ne_zero.mpr (ne_of_gt hq1))]
    ring
  rw [hdiv, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 R]) (sub_nonneg.mpr (le_of_lt hq1))

/-- Uniform unit-ball consequence of Theorem `R:103` (and Theorem D(5)):
if `0 ≤ s_l l ≤ s` for all shells `l` and for every integer radius `R ≥ 1`,
`a ≤ C * (exp(-R) + (∑_{l < R} exp(-(d - 1) l) s_l l)^(1/d))` (`d ≥ 2`),
then `a ≤ C * ((1 - exp(-(d - 1)))⁻¹ * s)^(1/d)`. -/
theorem scalar_deficit_uniform_corollary {d : ℕ} (hd : 2 ≤ d)
    {a C s : ℝ} {s_l : ℕ → ℝ}
    (hC : 0 < C) (hs : 0 ≤ s)
    (hsl0 : ∀ l, 0 ≤ s_l l) (hsl : ∀ l, s_l l ≤ s)
    (hshell : ∀ R : ℕ, 1 ≤ R →
      a ≤ C * (Real.exp (-(R : ℝ)) +
        (∑ l ∈ Finset.range R, Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s_l l) ^ (1 / (d : ℝ)))) :
    a ≤ C * ((1 - Real.exp (-((d : ℝ) - 1)))⁻¹ * s) ^ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdr_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set B := C * ((1 - Real.exp (-((d : ℝ) - 1)))⁻¹ * s) ^ (1 / (d : ℝ))
  by_contra hlt
  push Not at hlt
  set gap := a - B
  have hgap : 0 < gap := sub_pos.mpr hlt
  obtain ⟨R, hR⟩ := exists_nat_gt (max 1 (Real.log (C / gap) + 1))
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) < (R : ℝ) := lt_of_le_of_lt (le_max_left _ _) hR
    exact_mod_cast le_of_lt this
  have hR_log : Real.log (C / gap) < (R : ℝ) := by
    have : Real.log (C / gap) + 1 < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hR
    linarith
  have hexp_small : C * Real.exp (-(R : ℝ)) < gap := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
    have h1 : C / gap < Real.exp (R : ℝ) := by
      rw [← Real.exp_log (div_pos hC hgap)]
      exact Real.exp_lt_exp.mpr hR_log
    have := (div_lt_iff₀ hgap).mp h1
    linarith
  have hsum_le : ∑ l ∈ Finset.range R, Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s_l l ≤
      (1 - Real.exp (-((d : ℝ) - 1)))⁻¹ * s := by
    calc ∑ l ∈ Finset.range R, Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s_l l
        ≤ ∑ l ∈ Finset.range R, Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (hsl l) (le_of_lt (Real.exp_pos _))
      _ = (∑ l ∈ Finset.range R, Real.exp (-((d : ℝ) - 1) * (l : ℝ))) * s :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - Real.exp (-((d : ℝ) - 1)))⁻¹ * s :=
          mul_le_mul_of_nonneg_right (geometric_shell_sum_le hdr_pos R) hs
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.range R, Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s_l l :=
    Finset.sum_nonneg fun l _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (hsl0 l)
  have hrpow_le : (∑ l ∈ Finset.range R, Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s_l l) ^ (1 / (d : ℝ)) ≤
      ((1 - Real.exp (-((d : ℝ) - 1)))⁻¹ * s) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow hsum_nn hsum_le (by positivity)
  have hstep := hshell R hR1
  have hmul : C * (∑ l ∈ Finset.range R, Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s_l l) ^ (1 / (d : ℝ)) ≤ B :=
    mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hC)
  linarith

/-- Sharp local shell extraction of Theorem `R:103` (second display):
if `0 < δ`, `δ ≤ a`, and the shell bound holds at `R ≥ 1` with `C exp(-R) ≤ δ / 2`,
then there is an explicit shell `l < R` with
`(1 - exp(-(d - 1)/2)) * (δ / (2 C))^d * exp(((d - 1)/2) * l) ≤ s_l l`. -/
theorem scalar_deficit_local_shell_extraction {d : ℕ} (hd : 2 ≤ d)
    {a C δ : ℝ} {s_l : ℕ → ℝ} {R : ℕ}
    (hC : 0 < C) (hδ : 0 < δ) (hR : 1 ≤ R)
    (hsl0 : ∀ l, 0 ≤ s_l l)
    (ha_ge : δ ≤ a)
    (hR_small : C * Real.exp (-(R : ℝ)) ≤ δ / 2)
    (hshell : a ≤ C * (Real.exp (-(R : ℝ)) +
      (∑ l ∈ Finset.range R, Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s_l l) ^ (1 / (d : ℝ)))) :
    ∃ l < R,
      (1 - Real.exp (-(((d : ℝ) - 1) / 2))) * (δ / (2 * C)) ^ d *
          Real.exp ((((d : ℝ) - 1) / 2) * (l : ℝ)) ≤ s_l l := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdr_half : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set S := ∑ l ∈ Finset.range R, Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s_l l
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (hsl0 l)
  have hrpow_ge : δ / (2 * C) ≤ S ^ (1 / (d : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hS_ge : (δ / (2 * C)) ^ d ≤ S := by
    have h1 := Real.rpow_le_rpow (by positivity) hrpow_ge (le_of_lt hd_pos)
    rw [← Real.rpow_mul hS_nn, one_div_mul_cancel (ne_of_gt hd_pos), Real.rpow_one,
      Real.rpow_natCast] at h1
    exact h1
  set c_w := 1 - Real.exp (-(((d : ℝ) - 1) / 2))
  have hcw_pos : 0 < c_w := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  by_contra hno
  push Not at hno
  have hsum_lt : S < (δ / (2 * C)) ^ d := by
    have hterm : ∀ l ∈ Finset.range R,
        Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s_l l <
          c_w * (δ / (2 * C)) ^ d * Real.exp (-(((d : ℝ) - 1) / 2) * (l : ℝ)) := by
      intro l hl
      have hlR : l < R := Finset.mem_range.mp hl
      have hlt := hno l hlR
      have hexp_split : Real.exp (-((d : ℝ) - 1) * (l : ℝ)) *
          Real.exp ((((d : ℝ) - 1) / 2) * (l : ℝ)) =
          Real.exp (-(((d : ℝ) - 1) / 2) * (l : ℝ)) := by
        rw [← Real.exp_add]
        congr 1; ring
      have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-((d : ℝ) - 1) * (l : ℝ)))
      calc Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * s_l l
          < Real.exp (-((d : ℝ) - 1) * (l : ℝ)) *
              (c_w * (δ / (2 * C)) ^ d * Real.exp ((((d : ℝ) - 1) / 2) * (l : ℝ))) := hmul
        _ = c_w * (δ / (2 * C)) ^ d *
              (Real.exp (-((d : ℝ) - 1) * (l : ℝ)) * Real.exp ((((d : ℝ) - 1) / 2) * (l : ℝ))) := by ring
        _ = c_w * (δ / (2 * C)) ^ d * Real.exp (-(((d : ℝ) - 1) / 2) * (l : ℝ)) := by rw [hexp_split]
    have hnonempty : (Finset.range R).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hlt_sum : S < ∑ l ∈ Finset.range R,
        c_w * (δ / (2 * C)) ^ d * Real.exp (-(((d : ℝ) - 1) / 2) * (l : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hnonempty hterm
    rw [← Finset.mul_sum] at hlt_sum
    have hgeo := geometric_shell_sum_le hdr_half R
    have hupper : c_w * (δ / (2 * C)) ^ d *
        ∑ l ∈ Finset.range R, Real.exp (-(((d : ℝ) - 1) / 2) * (l : ℝ)) ≤
        (δ / (2 * C)) ^ d := by
      have h1 := mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ c_w * (δ / (2 * C)) ^ d)
      have h2 : c_w * (δ / (2 * C)) ^ d * c_w⁻¹ = (δ / (2 * C)) ^ d := by
        field_simp [ne_of_gt hcw_pos]
      linarith
    exact lt_of_lt_of_le hlt_sum hupper
  linarith

/-- Explicit unit-ball threshold for Theorem D(5) (`R:103`):
if `s ≤ (1 - exp(-(d - 1))) * (δ₀ / (2 C))^d` (`d ≥ 2`, `C > 0`, `δ₀ > 0`),
then `a < δ₀`. -/
theorem scalar_deficit_small_forces_small_diam {d : ℕ} (hd : 2 ≤ d)
    {a C s δ₀ : ℝ} (hC : 0 < C) (hs : 0 ≤ s) (hδ₀ : 0 < δ₀)
    (ha : a ≤ C * ((1 - Real.exp (-((d : ℝ) - 1)))⁻¹ * s) ^ (1 / (d : ℝ)))
    (hs_small : s ≤ (1 - Real.exp (-((d : ℝ) - 1))) * (δ₀ / (2 * C)) ^ d) :
    a < δ₀ := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdr_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hcw_pos : 0 < 1 - Real.exp (-((d : ℝ) - 1)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hinner : (1 - Real.exp (-((d : ℝ) - 1)))⁻¹ * s ≤ (δ₀ / (2 * C)) ^ d := by
    have h1 := mul_le_mul_of_nonneg_left hs_small (inv_nonneg.mpr (le_of_lt hcw_pos))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcw_pos), one_mul] at h1
  have hrpow : ((1 - Real.exp (-((d : ℝ) - 1)))⁻¹ * s) ^ (1 / (d : ℝ)) ≤ δ₀ / (2 * C) := by
    have h1 := Real.rpow_le_rpow (by positivity) hinner (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hd_pos), Real.rpow_one] at h1
    exact h1
  have hmul : C * ((1 - Real.exp (-((d : ℝ) - 1)))⁻¹ * s) ^ (1 / (d : ℝ)) ≤ δ₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hrpow (le_of_lt hC)
    have h2 : C * (δ₀ / (2 * C)) = δ₀ / 2 := by field_simp
    linarith
  linarith

end MarkedLengthFailure
