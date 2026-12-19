import OMAStatements.S_mo_481486
import Mathlib
-- Credit: @pankajarm

namespace OMA.P481486

open OMA.S_mo_481486

theorem sumsq (n p : ℕ) (C : Matrix (Fin p) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : X ∈ stiefelC n p C) : ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2 = C.trace := by
  have h : X.transpose * X = C := hX
  rw [← h, Matrix.trace, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.transpose_apply, pow_two]

theorem entry_le (n p : ℕ) (C : Matrix (Fin p) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : X ∈ stiefelC n p C) (i : Fin n) (j : Fin p) : (X i j) ^ 2 ≤ C.trace := by
  rw [← sumsq n p C X hX]
  calc (X i j) ^ 2 ≤ ∑ j' : Fin p, (X i j') ^ 2 :=
        Finset.single_le_sum (f := fun j' => (X i j') ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i' : Fin n, ∑ j' : Fin p, (X i' j') ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin p, (X i' j') ^ 2)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)

theorem closed (n p : ℕ) (C : Matrix (Fin p) (Fin p) ℝ) : IsClosed (stiefelC n p C) := by
  apply isClosed_eq
  · exact Continuous.matrix_mul continuous_id.matrix_transpose continuous_id
  · exact continuous_const

theorem compact (n p : ℕ) (C : Matrix (Fin p) (Fin p) ℝ) : IsCompact (stiefelC n p C) := by
  set M := 1 + C.trace
  have hK : IsCompact (Set.univ.pi (fun _ : Fin n => Set.univ.pi (fun _ : Fin p => Set.Icc (-M) M))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  refine IsCompact.of_isClosed_subset hK (closed n p C) ?_
  intro X hX
  refine Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => ?_
  rw [Set.mem_Icc]
  have h := entry_le n p C X hX i j
  constructor <;> nlinarith [sq_nonneg (X i j + 1 / 2), sq_nonneg (X i j - 1 / 2)]

noncomputable def homeo (n p : ℕ) (C B Binv : Matrix (Fin p) (Fin p) ℝ)
    (h1 : B * Binv = 1) (h2 : Binv * B = 1) (hC : C = B.transpose * B) :
    stiefelC n p 1 ≃ₜ stiefelC n p C where
  toFun X := ⟨X.1 * B, by
    have h : X.1.transpose * X.1 = 1 := X.2
    show (X.1 * B).transpose * (X.1 * B) = C
    rw [Matrix.transpose_mul, hC, Matrix.mul_assoc, ← Matrix.mul_assoc X.1.transpose, h,
      Matrix.one_mul]⟩
  invFun Y := ⟨Y.1 * Binv, by
    have h : Y.1.transpose * Y.1 = C := Y.2
    show (Y.1 * Binv).transpose * (Y.1 * Binv) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y.1.transpose, h, hC,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one,
      Matrix.one_mul]
    exact h1⟩
  left_inv X := by
    apply Subtype.ext
    show X.1 * B * Binv = X.1
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  right_inv Y := by
    apply Subtype.ext
    show Y.1 * Binv * B = Y.1
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Continuous.matrix_mul continuous_subtype_val continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact Continuous.matrix_mul continuous_subtype_val continuous_const

end OMA.P481486

theorem OMA.solution : type_of% @OMA.S_mo_481486.main := by
  intro n p C
  refine ⟨OMA.P481486.sumsq n p C, OMA.P481486.compact n p C, ?_⟩
  intro B Binv h1 h2 hC
  exact ⟨OMA.P481486.homeo n p C B Binv h1 h2 hC⟩
