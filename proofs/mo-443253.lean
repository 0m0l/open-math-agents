import OMAStatements.S_mo_443253
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

open OMA.S_mo_443253

namespace OMA.P_mo_443253

lemma injective_of_elliptic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * dotProduct x x ≤ dotProduct x (A.mulVec x)) :
    Function.Injective A.mulVec := by
  intro x y heq
  have hz : A.mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  have hle := h (x - y)
  rw [hz, dotProduct_zero] at hle
  have hnonneg : 0 ≤ dotProduct (x - y) (x - y) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg ((x - y) i)
  have hzero : dotProduct (x - y) (x - y) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hc) hnonneg
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzero)

end OMA.P_mo_443253

open OMA.P_mo_443253

theorem OMA.solution : type_of% @OMA.S_mo_443253.main := by
  intro n A c hc h
  have hinj := injective_of_elliptic A hc h
  refine ⟨hinj, A.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj), ?_, ?_⟩
  · intro x
    by_cases hx : dotProduct x x = 0
    · simpa [hx] using Real.sqrt_nonneg (dotProduct (A.mulVec x) (A.mulVec x))
    have hnonneg : 0 ≤ dotProduct x x :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have hs : 0 < Real.sqrt (dotProduct x x) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne hnonneg (Ne.symm hx))
    have hcs : dotProduct x (A.mulVec x) ≤
        Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct (A.mulVec x) (A.mulVec x)) := by
      simpa only [dotProduct, pow_two] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x (A.mulVec x)
    apply le_of_mul_le_mul_right _ hs
    calc
      (c * Real.sqrt (dotProduct x x)) * Real.sqrt (dotProduct x x)
          = c * dotProduct x x := by rw [mul_assoc, Real.mul_self_sqrt hnonneg]
      _ ≤ dotProduct x (A.mulVec x) := h x
      _ ≤ Real.sqrt (dotProduct (A.mulVec x) (A.mulVec x)) *
          Real.sqrt (dotProduct x x) := by simpa only [mul_comm] using hcs
  · intro B M δ hB hδ hsmall
    have hpert : ∀ x, (c - δ * M) * dotProduct x x ≤
        dotProduct x ((A + δ • B).mulVec x) := by
      intro x
      have hlo : -(M * dotProduct x x) ≤ dotProduct x (B.mulVec x) :=
        (abs_le.mp (hB x)).1
      have hscaled := mul_le_mul_of_nonneg_left hlo hδ
      have ha := h x
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith only [ha, hscaled]
    exact ⟨hpert, (A + δ • B).isUnit_iff_isUnit_det.mp
      (Matrix.mulVec_injective_iff_isUnit.mp (injective_of_elliptic _ (sub_pos.mpr hsmall) hpert))⟩
