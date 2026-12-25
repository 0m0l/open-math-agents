import OMAStatements.S_mo_351433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351433.main := by
  have hshift : ∀ (W : Multiset ℤ) (j : ℤ), (W.map (fun k ↦ k + j)).sum = W.sum + (W.card : ℤ) * j := by
    intro W j
    induction W using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]; ring
  refine ⟨fun W j ↦ ⟨hshift W j, Multiset.card_map _ _⟩, ?_, ?_, ?_⟩
  · intro W
    induction W using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]; rw [ih]; ring
  · intro W₁ W₂
    induction W₁ using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.cons_bind, Multiset.sum_add, Multiset.sum_cons, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one]
      have h1 : (W₂.map (fun b ↦ a + b)).sum = W₂.sum + (W₂.card : ℤ) * a := by
        simpa [add_comm] using hshift W₂ a
      rw [h1, ih]; ring
  · intro W i hsym
    have hmap : ∀ (M : Multiset ℤ), (M.map (fun k ↦ i - k)).sum = (M.card : ℤ) * i - M.sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        rw [ih]; ring
    have heq := congrArg Multiset.sum hsym
    rw [hmap] at heq
    linarith
