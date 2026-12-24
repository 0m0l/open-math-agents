import OMAStatements.S_mo_328328
import Mathlib

namespace OMA_H_S
open OMA.S_mo_328328

lemma j_inl (r s : ℕ) (J : Fin r → Fin r → ℝ) (Ψ : Fin s → Fin s → ℝ) (dΨy : Fin s → Fin s → Fin s → ℝ)
    (A B C : Fin r ⊕ Fin s) (h : A.isLeft ∨ B.isLeft ∨ C.isLeft) :
    jacobi3 (splitBiv r s J Ψ) (splitDeriv r s (fun _ _ _ => 0) dΨy) A B C = 0 := by
  unfold jacobi3
  apply Finset.sum_eq_zero
  intro D _
  rcases A with a | a <;> rcases B with b | b <;> rcases C with c | c <;> rcases D with d | d <;>
    simp [splitBiv, splitDeriv] at h ⊢

lemma j_inr (r s : ℕ) (J : Fin r → Fin r → ℝ) (Ψ : Fin s → Fin s → ℝ) (dΨy : Fin s → Fin s → Fin s → ℝ)
    (a b c : Fin s) :
    jacobi3 (splitBiv r s J Ψ) (splitDeriv r s (fun _ _ _ => 0) dΨy) (Sum.inr a) (Sum.inr b) (Sum.inr c) = jacobi3 Ψ dΨy a b c := by
  unfold jacobi3
  rw [Fintype.sum_sum_type]
  simp [splitBiv, splitDeriv]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_328328.main := by
  unfold OMA.S_mo_328328.jacobi3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ π dπ A B C hπ hd
    constructor
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro D _
      rw [hd D A C, hd D C B, hd D B A]; ring
    · apply Finset.sum_congr rfl
      intro D _
      ring
  · intro r s B Ψ dx dy hB h k a b
    have h2 : B.mulVec (fun k => dx k a b) = 0 := by
      funext i
      have := h i a b
      rw [Fintype.sum_sum_type] at this
      simpa [OMA.S_mo_328328.splitBiv, OMA.S_mo_328328.splitDeriv, Matrix.mulVec, dotProduct] using this
    have h3 := congrArg (B⁻¹.mulVec) h2
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
    exact congrFun h3 k
  · intro r s J Ψ dy
    change (∀ A B C, OMA.S_mo_328328.jacobi3 (OMA.S_mo_328328.splitBiv r s J Ψ) (OMA.S_mo_328328.splitDeriv r s (fun _ _ _ => 0) dy) A B C = 0) ↔ (∀ a b c, OMA.S_mo_328328.jacobi3 Ψ dy a b c = 0)
    constructor
    · intro h a b c
      rw [← OMA_H_S.j_inr r s J]; exact h _ _ _
    · intro h A B C
      rcases A with a | a
      · exact OMA_H_S.j_inl _ _ _ _ _ _ _ _ (Or.inl rfl)
      rcases B with b | b
      · exact OMA_H_S.j_inl _ _ _ _ _ _ _ _ (Or.inr (Or.inl rfl))
      rcases C with c | c
      · exact OMA_H_S.j_inl _ _ _ _ _ _ _ _ (Or.inr (Or.inr rfl))
      rw [OMA_H_S.j_inr]; exact h _ _ _
  · intro f df
    refine ⟨?_, ?_, ?_⟩
    · intro A B C
      fin_cases A <;> fin_cases B <;> fin_cases C <;> simp [Fin.sum_univ_three, OMA.S_mo_328328.biv3, OMA.S_mo_328328.dbiv3] <;> ring
    · intro k; rfl
    · intro hf
      exact ⟨inv_mul_cancel₀ hf, rfl⟩
