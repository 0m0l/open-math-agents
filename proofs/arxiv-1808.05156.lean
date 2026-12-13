import OMAStatements.S_arxiv_1808_05156
import Mathlib

namespace A1808

open OMA.S_arxiv_1808_05156 Matrix

theorem det_transition (p q : ℝ) : (transition p q).det = q * p := by
  unfold transition
  rw [Matrix.det_fin_two_of]
  ring

theorem det_basis (ψ ϕ : ℕ → ℝ) (hψ : ∀ t, ψ t ≠ 0) (hϕ : ∀ t, ϕ t ≠ 0) :
    ∀ t, (basis ψ ϕ t).det ≠ 0 := by
  intro t
  induction t with
  | zero => simp [basis]
  | succ t ih =>
    simp only [basis, Matrix.det_mul, det_transition]
    exact mul_ne_zero (mul_ne_zero (hϕ t) (hψ (t + 1))) ih

theorem step (n : ℕ) (ψ ϕ φ : ℕ → ℝ) (k : ℕ → Fin n) (d : ℕ → ℝ)
    (s : Fin n → ℝ) (hψ : ∀ t, ψ t ≠ 0) (hϕ : ∀ t, ϕ t ≠ 0) (j : Fin n) (t : ℕ) :
    basis ψ ϕ (t + 1) *ᵥ stored n ψ ϕ φ k d s j (t + 1) =
      transition (ψ (t + 1)) (ϕ t) *ᵥ (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) +
      ![(1 - ψ (t + 1) * (1 - n * φ t)) * (if j = k t then d t else 0),
        if j = k t then d t else 0] := by
  have hu : IsUnit (basis ψ ϕ (t + 1)).det := isUnit_iff_ne_zero.mpr (det_basis ψ ϕ hψ hϕ (t + 1))
  rw [stored, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mulVec, Matrix.mulVec_mulVec]
  rfl

theorem inv (n : ℕ) (ψ ϕ φ : ℕ → ℝ) (k : ℕ → Fin n) (d : ℕ → ℝ)
    (s : Fin n → ℝ) (hψ : ∀ t, ψ t ≠ 0) (hϕ : ∀ t, ϕ t ≠ 0) (j : Fin n) :
    ∀ t, (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 0 =
        mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2 ∧
      (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 1 = (basic n ψ ϕ φ k d s j t).2 := by
  intro t
  induction t with
  | zero =>
    simp [basis, stored, basic, mix]; ring
  | succ t ih =>
    rw [step n ψ ϕ φ k d s hψ hϕ j t]
    obtain ⟨h0, h1⟩ := ih
    set r := basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t
    have e0 : (transition (ψ (t + 1)) (ϕ t) *ᵥ r) 0 =
        (1 - ϕ t * (1 - ψ (t + 1))) * r 0 + ϕ t * (1 - ψ (t + 1)) * r 1 := by
      simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have e1 : (transition (ψ (t + 1)) (ϕ t) *ᵥ r) 1 = (1 - ϕ t) * r 0 + ϕ t * r 1 := by
      simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Pi.add_apply, e0, e1, h0, h1]
    simp only [basic, mix, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> ring

end A1808

open OMA.S_arxiv_1808_05156 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05156.main := by
  intro n ψ ϕ φ k d s hψ hϕ t j b y r
  obtain ⟨h0, h1⟩ := A1808.inv n ψ ϕ φ k d s hψ hϕ j t
  have hr0 : r 0 = y := h0
  have hr1 : r 1 = b.2 := h1
  refine ⟨?_, hr0, hr1, by rw [hr0, hr1]⟩
  rw [hr0, hr1]
  show (mix (ψ t) b.1 b.2 - (1 - ψ t) * b.2) / ψ t = b.1
  unfold mix
  field_simp [hψ t]
  ring
