import OMAStatements.S_mo_184679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184679.main := by
  have hsum_sub : ∀ (M : Multiset ℤ) (w : ℤ), (M.map (fun k ↦ w - k)).sum = (M.card : ℤ) * w - M.sum := by
    intro M w
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro W w hsym
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hinj : Function.Injective (fun x : ℤ ↦ w - x) := fun a b h ↦ by linarith
      have hc := Multiset.count_map_eq_count' (fun x : ℤ ↦ w - x) W hinj (w - k)
      rw [show w - (w - k) = k by ring, hsym] at hc
      exact hc
    · have hs := congrArg Multiset.sum hsym
      rw [hsum_sub] at hs; linarith
  · intro W
    constructor
    · intro hneg
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hinj : Function.Injective (Neg.neg : ℤ → ℤ) := neg_injective
        have hc := Multiset.count_map_eq_count' (Neg.neg : ℤ → ℤ) W hinj (-k)
        rw [neg_neg, hneg] at hc
        exact hc
      · have hs := congrArg Multiset.sum hneg
        have h0 : (W.map Neg.neg).sum = -W.sum := by
          simpa using hsum_sub W 0
        rw [h0] at hs; linarith
    · intro hall
      induction W using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have ha : a = 0 := hall a (Multiset.mem_cons_self a s)
        have ⟨hc, hs⟩ := ih (fun k hk ↦ hall k (Multiset.mem_cons_of_mem hk))
        subst ha
        simp [hc, hs]
  · intro W₁ d
    dsimp only
    exact ⟨Multiset.card_map _ _, by rw [hsum_sub]; ring⟩
