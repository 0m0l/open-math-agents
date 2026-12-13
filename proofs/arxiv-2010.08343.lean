import OMAStatements.S_arxiv_2010_08343
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A
  refine ⟨?_, ?_⟩
  · intro z
    refine ⟨Sum.elim 0 z, ?_⟩
    rw [fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]
  · intro c
    have hc : c = Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) := by
      funext i; cases i <;> rfl
    constructor
    · intro h
      refine ⟨c ∘ Sum.inl, ?_⟩
      rw [hc, fromCols_mulVec_sumElim, one_mulVec, neg_mulVec, mulVec_transpose] at h
      rw [vecMul_fromCols, vecMul_one]
      conv_rhs => rw [hc]
      congr 1
      have : c ∘ Sum.inr = (c ∘ Sum.inl) ᵥ* A := by
        have h' := h
        rw [neg_add_eq_zero] at h'
        exact h'.symm
      exact this.symm
    · rintro ⟨x, rfl⟩
      rw [vecMul_fromCols, vecMul_one, fromCols_mulVec_sumElim, one_mulVec, neg_mulVec,
        mulVec_transpose, neg_add_cancel]
