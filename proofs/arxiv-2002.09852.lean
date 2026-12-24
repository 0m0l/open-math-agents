import OMAStatements.S_arxiv_2002_09852
import Mathlib

open Matrix OMA.S_arxiv_2002_09852

namespace OMA.P2002

lemma frobSq_eq_trace {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    frobSq M = trace (M * Mᵀ) := by
  simp [frobSq, trace, mul_apply, sq]

lemma frobSq_nonneg {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ frobSq M := by
  unfold frobSq; positivity

variable {dx m : ℕ} (X : Matrix (Fin dx) (Fin m) ℝ) (hX : IsUnit (X * Xᵀ).det)
include hX

lemma X_mul_proj : X * projX X = X := by
  unfold projX
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX, Matrix.one_mul]

lemma proj_idem : projX X * projX X = projX X := by
  have h := X_mul_proj X hX
  unfold projX at *
  calc Xᵀ * (X * Xᵀ)⁻¹ * X * (Xᵀ * (X * Xᵀ)⁻¹ * X)
      = Xᵀ * (X * Xᵀ)⁻¹ * (X * (Xᵀ * (X * Xᵀ)⁻¹ * X)) := by
        simp only [Matrix.mul_assoc]
    _ = Xᵀ * (X * Xᵀ)⁻¹ * X := by rw [h]

omit hX in
lemma proj_symm : (projX X)ᵀ = projX X := by
  unfold projX
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

lemma pyth {a : ℕ} (A : Matrix (Fin a) (Fin m) ℝ) :
    frobSq A = frobSq (A * projX X) + frobSq (A * (1 - projX X)) := by
  have hi := proj_idem X hX
  have hs := proj_symm X
  set P := projX X
  have hA : A = A * P + A * (1 - P) := by
    rw [Matrix.mul_sub, Matrix.mul_one]; abel
  have c1 : A * P * (A * (1 - P))ᵀ = 0 := by
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hs]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, Matrix.mul_sub, Matrix.mul_one, hi, sub_self,
      Matrix.zero_mul, Matrix.mul_zero]
  have c2 : A * (1 - P) * (A * P)ᵀ = 0 := by
    rw [Matrix.transpose_mul, hs]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), Matrix.sub_mul, Matrix.one_mul, hi, sub_self,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [frobSq_eq_trace, frobSq_eq_trace, frobSq_eq_trace]
  conv_lhs => rw [hA]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, c1, c2]
  simp [Matrix.trace_add]

end OMA.P2002

open OMA.P2002 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_09852.main := by
  intro dx dy m r X Y hX
  have hXP := X_mul_proj X hX
  have hi := proj_idem X hX
  -- decomposition of L_2
  have split : ∀ (P : Matrix (Fin dy) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin dx) ℝ),
      frobSq (Y - P * Q * X) = frobSq (Y * projX X - P * (Q * X)) +
        frobSq (Y * (1 - projX X)) := by
    intro P Q
    rw [pyth X hX (Y - P * Q * X)]
    congr 2
    · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hXP]
    · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub X, Matrix.mul_one, hXP,
        sub_self]
      simp
  have bdd1 : BddBelow (Set.range fun PQ : Matrix (Fin dy) (Fin r) ℝ × Matrix (Fin r) (Fin dx) ℝ =>
      (1 / 2 : ℝ) * frobSq (Y - PQ.1 * PQ.2 * X)) :=
    ⟨0, by rintro _ ⟨PQ, rfl⟩; have := frobSq_nonneg (Y - PQ.1 * PQ.2 * X); positivity⟩
  have bdd2 : BddBelow (Set.range fun PQ : Matrix (Fin dy) (Fin r) ℝ × Matrix (Fin r) (Fin m) ℝ =>
      (1 / 2 : ℝ) * frobSq (Y * projX X - PQ.1 * PQ.2)) :=
    ⟨0, by rintro _ ⟨PQ, rfl⟩; have := frobSq_nonneg (Y * projX X - PQ.1 * PQ.2); positivity⟩
  apply le_antisymm
  · -- relaxation is tight
    have : (⨅ PQ : Matrix (Fin dy) (Fin r) ℝ × Matrix (Fin r) (Fin dx) ℝ,
        (1 / 2 : ℝ) * frobSq (Y - PQ.1 * PQ.2 * X)) ≤
        (1 / 2) * frobSq (Y * (1 - projX X)) + ⨅ PQ : Matrix (Fin dy) (Fin r) ℝ × Matrix (Fin r) (Fin m) ℝ,
          (1 / 2 : ℝ) * frobSq (Y * projX X - PQ.1 * PQ.2) := by
      rw [← sub_le_iff_le_add']
      apply le_ciInf
      rintro ⟨P, Q'⟩
      rw [sub_le_iff_le_add']
      refine (ciInf_le bdd1 (P, Q' * Xᵀ * (X * Xᵀ)⁻¹)).trans ?_
      dsimp only
      rw [split]
      have hQ : Q' * Xᵀ * (X * Xᵀ)⁻¹ * X = Q' * projX X := by
        unfold projX; simp only [Matrix.mul_assoc]
      rw [hQ]
      have h2 := pyth X hX (Y * projX X - P * Q')
      have h3 : (Y * projX X - P * Q') * projX X = Y * projX X - P * (Q' * projX X) := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, hi, Matrix.mul_assoc]
      rw [h3] at h2
      have h4 := frobSq_nonneg ((Y * projX X - P * Q') * (1 - projX X))
      linarith
    linarith
  · have : (1 / 2) * frobSq (Y * (1 - projX X)) + (⨅ PQ : Matrix (Fin dy) (Fin r) ℝ × Matrix (Fin r) (Fin m) ℝ,
          (1 / 2 : ℝ) * frobSq (Y * projX X - PQ.1 * PQ.2)) ≤
        ⨅ PQ : Matrix (Fin dy) (Fin r) ℝ × Matrix (Fin r) (Fin dx) ℝ,
        (1 / 2 : ℝ) * frobSq (Y - PQ.1 * PQ.2 * X) := by
      apply le_ciInf
      rintro ⟨P, Q⟩
      have h1 := ciInf_le bdd2 (P, Q * X)
      dsimp only at h1 ⊢
      rw [split]
      linarith
    linarith
