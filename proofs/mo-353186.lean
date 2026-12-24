import OMAStatements.S_mo_353186
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_353186.main := by
  rintro ⟨W, _, _, ev, coev, C, h1, h2⟩
  have key : ∀ t : TensorProduct ℚ (ℕ →₀ ℚ) W, ∃ N : ℕ, ∀ x, ∀ k, N ≤ k → C t x k = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun x k _ => by simp⟩
    | tmul v w =>
      refine ⟨v.support.sup id + 1, fun x k hk => ?_⟩
      rw [h1]
      have : k ∉ v.support := by
        intro hm
        have := Finset.le_sup (f := id) hm
        simp at this; omega
      simp [Finsupp.notMem_support_iff.mp this]
    | add s t hs ht =>
      obtain ⟨N1, h1⟩ := hs
      obtain ⟨N2, h2⟩ := ht
      exact ⟨max N1 N2, fun x k hk => by
        simp [h1 x k (le_of_max_le_left hk), h2 x k (le_of_max_le_right hk)]⟩
  obtain ⟨N, hN⟩ := key (coev 1)
  have := hN (Finsupp.single N 1) N le_rfl
  rw [h2] at this
  simp at this
