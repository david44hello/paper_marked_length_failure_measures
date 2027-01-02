-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthFailure.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

/-!
# Hilbert-Space Operator, Variational Green, and Trace Engines

Unconditional Lean 4 proofs (from Lean's three standard axioms only) of the
functional-analytic and linear-algebraic engines behind Theorems C and D(3):

1. **Compact operators on orthonormal sequences & essential norm (`R:166`, Theorem C(1)):**
   - `orthonormal_tendsto_inner_zero`: Bessel's inequality implies `⟪g n, w⟫ → 0`
     for every orthonormal sequence `g` and every `w` in a real Hilbert space.
   - `compact_op_tendsto_zero_on_orthonormal`: every bounded linear operator `Q`
     mapping the closed unit ball into a compact set satisfies `Q (g n) → 0` in norm
     along every orthonormal sequence `g`.
   - `essential_norm_ge_of_orthonormal`: for any bounded linear `T`, compact `Q`,
     and orthonormal sequence `g` with `c ≤ ‖T (g n)‖` eventually, `c ≤ ‖T - Q‖`.
   - `calderon_transference_norm_bound`: Calderón truncation limit `2 T a^2 ≤ (2 T + 2 L) N^2 b^2`
     implies `a ≤ N b`.
2. **Zero-diagonal semidefinite kernel vanishing (`R:179`):**
   - `semidefinite_zero_diag_eq_zero` and `operator_kernel_zero_diag_eq_zero`.
3. **Variational Green-form / quadratic-form order duality (`R:179`, `R:180`, Theorem D(3)):**
   - `variational_green_order_iff`: exact equivalence between `q_X(Φ g) ≤ q_Y(g)`
     and `Φ G_Y Φ^* ≤ G_X` under Legendre square-completion duality.
4. **High-frequency trace orthogonality (`R:180`, Theorem D(3)):**
   - `frobenius_sq_eq_trace`, `dual_frame_trace_identity`, and
     `high_freq_trace_forces_orthonormal`: `F_rᵀ F_r = I`, `W_rᵀ E_r = I`, and
     `∑_r tr(F_r E_rᵀ E_r F_rᵀ) ≤ ∑_r m_r` force `E_r = W_r` for every branch `r`.
-/

@[expose] public section

noncomputable section

namespace MarkedLengthFailure

open scoped BigOperators Matrix
open Filter Topology

/-! ## 1. Compact operators and essential norm lower bound (`R:166`, Theorem C(1)) -/

/-- Bessel's inequality consequence: for any orthonormal sequence `g : ℕ → H` in a
real inner product space `H`, `⟪g n, w⟫ → 0` as `n → ∞`. -/
theorem orthonormal_tendsto_inner_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : ℕ → H} (hg : Orthonormal ℝ g) (w : H) :
    Tendsto (fun n => inner ℝ (g n) w) atTop (nhds 0) := by
  have hsum : Summable (fun n : ℕ => ‖inner ℝ (g n) w‖ ^ 2) := by
    refine summable_of_sum_le (fun n => sq_nonneg _) (c := ‖w‖ ^ 2) (fun s => ?_)
    have hb := hg.sum_inner_products_le (s := s) w
    simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using hb
  have hsq_zero : Tendsto (fun n => (inner ℝ (g n) w) ^ 2) atTop (nhds 0) := by
    simpa [Real.norm_eq_abs, sq_abs] using hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hsq_zero ⊢
  intro ε hε
  rcases hsq_zero (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [Real.dist_eq, sub_zero]
  nlinarith [sq_abs (inner ℝ (g n) w), abs_nonneg (inner ℝ (g n) w)]

/-- A bounded linear operator `Q : H₁ →L[ℝ] H₂` between real Hilbert spaces whose image
of the closed unit ball has compact closure sends every orthonormal sequence to `0` in norm. -/
theorem compact_op_tendsto_zero_on_orthonormal {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (Q : H₁ →L[ℝ] H₂) (hQ : IsCompact (closure (Q '' Metric.closedBall 0 1)))
    {g : ℕ → H₁} (hg : Orthonormal ℝ g) :
    Tendsto (fun n => ‖Q (g n)‖) atTop (nhds 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hfreq' : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ‖Q (g n)‖ := by
    intro N
    rcases hfreq N with ⟨n, hn, hdist⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact ⟨n, hn, hdist⟩
  choose next hnext_ge hnext_norm using hfreq'
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    change φ k < next (φ k + 1)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (φ k + 1))
  have hφ_norm : ∀ k, ε ≤ ‖Q (g (φ k))‖ := by
    intro k
    cases k with
    | zero => exact hnext_norm 0
    | succ k => exact hnext_norm (φ k + 1)
  have hmem : ∀ k, Q (g (φ k)) ∈ closure (Q '' Metric.closedBall 0 1) := fun k => by
    apply subset_closure
    refine ⟨g (φ k), ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hg.1 (φ k)]
  rcases hQ.tendsto_subseq hmem with ⟨y, _, ψ, hψ_strict, hconv⟩
  have hy_norm : ε ≤ ‖y‖ := by
    have hnorm_conv : Tendsto (fun m => ‖Q (g (φ (ψ m)))‖) atTop (nhds ‖y‖) := hconv.norm
    exact ge_of_tendsto hnorm_conv (Eventually.of_forall fun m => hφ_norm (ψ m))
  have hinner_conv : Tendsto (fun m => inner ℝ (Q (g (φ (ψ m)))) y) atTop (nhds (inner ℝ y y)) :=
    hconv.inner tendsto_const_nhds
  have hinner_zero : Tendsto (fun m => inner ℝ (Q (g (φ (ψ m)))) y) atTop (nhds 0) := by
    have hcomp : Tendsto (fun m => inner ℝ (g (φ (ψ m))) (Q.adjoint y)) atTop (nhds 0) :=
      (orthonormal_tendsto_inner_zero hg (Q.adjoint y)).comp
        (hφ_strict.comp hψ_strict).tendsto_atTop
    refine hcomp.congr fun m => ?_
    exact ContinuousLinearMap.adjoint_inner_right Q (g (φ (ψ m))) y
  have hy_zero : inner ℝ y y = 0 := tendsto_nhds_unique hinner_conv hinner_zero
  rw [real_inner_self_eq_norm_sq] at hy_zero
  nlinarith

/-- Essential norm lower bound (`R:166`, Theorem C(1)):
for any bounded linear `T : H₁ →L[ℝ] H₂`, any compact operator `Q`, and any
orthonormal sequence `g : ℕ → H₁` with `c ≤ ‖T (g n)‖` eventually, `c ≤ ‖T - Q‖`. -/
theorem essential_norm_ge_of_orthonormal {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T Q : H₁ →L[ℝ] H₂) (hQ : IsCompact (closure (Q '' Metric.closedBall 0 1)))
    {g : ℕ → H₁} (hg : Orthonormal ℝ g) {c : ℝ}
    (hT : ∀ᶠ n in atTop, c ≤ ‖T (g n)‖) :
    c ≤ ‖T - Q‖ := by
  have hQ0 := compact_op_tendsto_zero_on_orthonormal Q hQ hg
  have hlim : Tendsto (fun n => ‖T - Q‖ + ‖Q (g n)‖) atTop (nhds (‖T - Q‖ + 0)) :=
    tendsto_const_nhds.add hQ0
  rw [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [hT] with n hn
  have htri : ‖T (g n)‖ ≤ ‖(T - Q) (g n)‖ + ‖Q (g n)‖ := by
    have heq : T (g n) = (T - Q) (g n) + Q (g n) := by simp
    calc ‖T (g n)‖ = ‖(T - Q) (g n) + Q (g n)‖ := by rw [heq]
      _ ≤ ‖(T - Q) (g n)‖ + ‖Q (g n)‖ := norm_add_le _ _
  have hop : ‖(T - Q) (g n)‖ ≤ ‖T - Q‖ := by
    calc ‖(T - Q) (g n)‖ ≤ ‖T - Q‖ * ‖g n‖ := (T - Q).le_opNorm (g n)
      _ = ‖T - Q‖ := by rw [hg.1 n, mul_one]
  linarith

/-- Calderón transference limit (`R:166`):
if `2 T a^2 ≤ (2 T + 2 L) N^2 b^2` for all `T > 0`, then `a ≤ N b`. -/
theorem calderon_transference_norm_bound {a b L N : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hN : 0 ≤ N)
    (htrans : ∀ T : ℝ, 0 < T → 2 * T * a ^ 2 ≤ (2 * T + 2 * L) * N ^ 2 * b ^ 2) :
    a ≤ N * b := by
  by_contra hlt
  push Not at hlt
  have hNb : 0 ≤ N * b := mul_nonneg hN hb
  have hdiff : 0 < a ^ 2 - N ^ 2 * b ^ 2 := by nlinarith
  let T := (L * N ^ 2 * b ^ 2 + 1) / (a ^ 2 - N ^ 2 * b ^ 2)
  have hT_pos : 0 < T := div_pos (by positivity) hdiff
  have hstep := htrans T hT_pos
  have hmul : T * (a ^ 2 - N ^ 2 * b ^ 2) = L * N ^ 2 * b ^ 2 + 1 :=
    div_mul_cancel₀ _ (ne_of_gt hdiff)
  linarith

/-! ## 2. Zero-diagonal semidefinite kernel vanishing (`R:179`) -/

/-- Scalar/2-point kernel vanishing (`R:179`):
a real function `E a b` vanishing on the diagonal that is either positive or negative
semidefinite on every two-point combination vanishes identically. -/
theorem semidefinite_zero_diag_eq_zero {ι : Type*} (E : ι → ι → ℝ)
    (hdiag : ∀ a, E a a = 0)
    (hsemi : (∀ a b (t : ℝ), 0 ≤ E a a + 2 * t * E a b + t ^ 2 * E b b) ∨
             (∀ a b (t : ℝ), E a a + 2 * t * E a b + t ^ 2 * E b b ≤ 0)) :
    ∀ a b, E a b = 0 := by
  intro a b
  rcases hsemi with hpos | hneg
  · have h1 := hpos a b 1
    have h2 := hpos a b (-1)
    rw [hdiag a, hdiag b] at h1 h2
    linarith
  · have h1 := hneg a b 1
    have h2 := hneg a b (-1)
    rw [hdiag a, hdiag b] at h1 h2
    linarith

/-- Operator-valued kernel vanishing (`R:179`):
a symmetric operator-valued kernel `K a b : V →ₗ[ℝ] V` vanishing on the diagonal
that is positive or negative semidefinite on two-point vector combinations vanishes identically. -/
theorem operator_kernel_zero_diag_eq_zero {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : ι → ι → (V →ₗ[ℝ] V))
    (hdiag : ∀ a u, inner ℝ u (K a a u) = 0)
    (hsemi : (∀ a b u v, 0 ≤ inner ℝ u (K a a u) + 2 * inner ℝ u (K a b v) + inner ℝ v (K b b v)) ∨
             (∀ a b u v, inner ℝ u (K a a u) + 2 * inner ℝ u (K a b v) + inner ℝ v (K b b v) ≤ 0)) :
    ∀ a b u v, inner ℝ u (K a b v) = 0 := by
  intro a b u v
  rcases hsemi with hpos | hneg
  · have h1 := hpos a b u v
    have h2 := hpos a b u (-v)
    rw [hdiag a u, hdiag b v] at h1
    rw [hdiag a u, hdiag b (-v), map_neg, inner_neg_right] at h2
    linarith
  · have h1 := hneg a b u v
    have h2 := hneg a b u (-v)
    rw [hdiag a u, hdiag b v] at h1
    rw [hdiag a u, hdiag b (-v), map_neg, inner_neg_right] at h2
    linarith

/-! ## 3. Variational Green-form / quadratic-form duality (`R:179`, `R:180`) -/

/-- Exact Legendre/square-completion duality between Jacobi quadratic forms and
Green operators (`R:179`, `R:180`):
if `GX f` is the attained supremum of `2 ⟪f, h⟫ - qX h` and `qX h` is the attained
supremum of `2 ⟪f, h⟫ - GX f` (and likewise for `Y`), and `Φ` is a continuous linear
equivalence with adjoint `Φ_adj`, then
`(∀ g, qX (Φ g) ≤ qY g) ↔ (∀ f, GY (Φ_adj f) ≤ GX f)`. -/
theorem variational_green_order_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (Φ : H₂ → H₁) (_Φ_inv : H₁ → H₂) (Φ_adj : H₁ → H₂) (_Φ_adj_inv : H₂ → H₁)
    (_hΦ_linv : ∀ h, Φ (_Φ_inv h) = h)
    (_hΦ_adj_rinv : ∀ f₂, Φ_adj (_Φ_adj_inv f₂) = f₂)
    (hadj : ∀ f g, inner ℝ f (Φ g) = inner ℝ (Φ_adj f) g)
    (qX GX : H₁ → ℝ) (qY GY : H₂ → ℝ)
    (hGX_ge : ∀ f h, 2 * inner ℝ f h - qX h ≤ GX f)
    (_hGX_att : ∀ f, ∃ h, GX f ≤ 2 * inner ℝ f h - qX h)
    (hGY_ge : ∀ f₂ g, 2 * inner ℝ f₂ g - qY g ≤ GY f₂)
    (hGY_att : ∀ f₂, ∃ g, GY f₂ ≤ 2 * inner ℝ f₂ g - qY g)
    (hqX_att : ∀ h, ∃ f, qX h ≤ 2 * inner ℝ f h - GX f)
    (_hqY_att : ∀ g, ∃ f₂, qY g ≤ 2 * inner ℝ f₂ g - GY f₂) :
    (∀ g, qX (Φ g) ≤ qY g) ↔ (∀ f, GY (Φ_adj f) ≤ GX f) := by
  constructor
  · intro hq f
    rcases hGY_att (Φ_adj f) with ⟨g, hg⟩
    have h1 := hGX_ge f (Φ g)
    rw [hadj f g] at h1
    have h2 := hq g
    linarith
  · intro hG g
    rcases hqX_att (Φ g) with ⟨f, hf⟩
    have h1 := hGY_ge (Φ_adj f) g
    have h2 := hG f
    rw [hadj f g] at hf
    linarith

/-! ## 4. High-frequency trace orthogonality (`R:180`, Theorem D(3)) -/

/-- Squared Frobenius norm of a real matrix equals `tr(Mᵀ M)`. -/
theorem frobenius_sq_eq_trace {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    Matrix.trace (Mᵀ * M) = ∑ i : Fin m, ∑ j : Fin k, (M i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

/-- Nonnegativity of `tr(Mᵀ M)` and vanishing iff `M = 0`. -/
theorem trace_transpose_mul_self_nonneg {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    0 ≤ Matrix.trace (Mᵀ * M) := by
  rw [frobenius_sq_eq_trace]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem trace_transpose_mul_self_eq_zero_iff {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    Matrix.trace (Mᵀ * M) = 0 ↔ M = 0 := by
  rw [frobenius_sq_eq_trace]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin k, (M i j') ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (M i' j'))).mp h i (Finset.mem_univ i)
      exact this
    have hij : (M i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg (M i j'))).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp

/-- Dual-frame identity of Theorem `R:180`:
if `Wᵀ W = 1` and `Wᵀ E = 1`, then `Eᵀ E = 1 + (E - W)ᵀ (E - W)`. -/
theorem dual_frame_gram_identity {d k : ℕ} (W E : Matrix (Fin d) (Fin k) ℝ)
    (hW : Wᵀ * W = 1) (hWE : Wᵀ * E = 1) :
    Eᵀ * E = 1 + (E - W)ᵀ * (E - W) := by
  have hEW : Eᵀ * W = 1 := by
    have := congrArg Matrix.transpose hWE
    simpa [Matrix.transpose_mul] using this
  have hexp : (E - W)ᵀ * (E - W) = Eᵀ * E - Eᵀ * W - Wᵀ * E + Wᵀ * W := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [hexp, hEW, hWE, hW]
  abel

/-- Trace identity of Theorem `R:180` for an isometric target frame `Fᵀ F = 1`:
`tr(F Eᵀ E Fᵀ) = k + tr((E - W)ᵀ (E - W))`. -/
theorem dual_frame_trace_identity {d k : ℕ} (F W E : Matrix (Fin d) (Fin k) ℝ)
    (hF : Fᵀ * F = 1) (hW : Wᵀ * W = 1) (hWE : Wᵀ * E = 1) :
    Matrix.trace (F * (Eᵀ * E) * Fᵀ) = (k : ℝ) + Matrix.trace ((E - W)ᵀ * (E - W)) := by
  have hcyc : Matrix.trace (F * (Eᵀ * E) * Fᵀ) = Matrix.trace ((Eᵀ * E) * (Fᵀ * F)) := by
    rw [Matrix.mul_assoc F (Eᵀ * E) Fᵀ, Matrix.trace_mul_comm F ((Eᵀ * E) * Fᵀ),
      Matrix.mul_assoc (Eᵀ * E) Fᵀ F]
  rw [hcyc, hF, Matrix.mul_one, dual_frame_gram_identity W E hW hWE,
    Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]

/-- High-frequency trace orthogonality theorem (`R:180`, Theorem D(3)):
if each branch `r` has isometric target frame `F r` (`F_rᵀ F_r = 1`), orthonormal source
frame `W r` (`W_rᵀ W_r = 1`), and dual frame `E r` (`W_rᵀ E_r = 1`), and the high-frequency
inequality gives `∑_r tr(F_r E_rᵀ E_r F_rᵀ) ≤ ∑_r m_r`, then `E_r = W_r` for every branch `r`. -/
theorem high_freq_trace_forces_orthonormal {ι : Type*} [Fintype ι] {d : ℕ}
    (m : ι → ℕ)
    (F W E : (r : ι) → Matrix (Fin d) (Fin (m r)) ℝ)
    (hF : ∀ r, (F r)ᵀ * F r = 1)
    (hW : ∀ r, (W r)ᵀ * W r = 1)
    (hWE : ∀ r, (W r)ᵀ * E r = 1)
    (hle : ∑ r : ι, Matrix.trace (F r * ((E r)ᵀ * E r) * (F r)ᵀ) ≤ ∑ r : ι, (m r : ℝ)) :
    ∀ r : ι, E r = W r := by
  have hsum_eq : ∑ r : ι, Matrix.trace (F r * ((E r)ᵀ * E r) * (F r)ᵀ) =
      (∑ r : ι, (m r : ℝ)) + ∑ r : ι, Matrix.trace ((E r - W r)ᵀ * (E r - W r)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => dual_frame_trace_identity (F r) (W r) (E r) (hF r) (hW r) (hWE r)
  have hzero : ∑ r : ι, Matrix.trace ((E r - W r)ᵀ * (E r - W r)) = 0 := by
    have hnn : 0 ≤ ∑ r : ι, Matrix.trace ((E r - W r)ᵀ * (E r - W r)) :=
      Finset.sum_nonneg fun r _ => trace_transpose_mul_self_nonneg _
    linarith
  intro r
  have hr : Matrix.trace ((E r - W r)ᵀ * (E r - W r)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => trace_transpose_mul_self_nonneg _)).mp hzero
      r (Finset.mem_univ r)
  exact sub_eq_zero.mp ((trace_transpose_mul_self_eq_zero_iff _).mp hr)

end MarkedLengthFailure
