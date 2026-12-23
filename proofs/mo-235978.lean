import OMAStatements.S_mo_235978
import Mathlib
open OMA.S_mo_235978 in
theorem OMA.solution : type_of% @OMA.S_mo_235978.main := by
  intro S _ _ P
  have hnn : ∀ A, 0 ≤ P.f A := fun A => P.empty ▸ P.mono ∅ A (Finset.empty_subset A)
  have hsub : ∀ A B, P.f (A ∪ B) ≤ P.f A + P.f B := fun A B => by
    have := P.submod A B
    have := hnn (A ∩ B)
    linarith
  have hcard : ∀ B : Finset S, P.f B ≤ 2 * (B.card : ℤ) := by
    intro B
    induction B using Finset.induction_on with
    | empty => rw [P.empty]; simp
    | insert a B ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.insert_eq]
      have := hsub {a} B
      have := P.singleton a
      push_cast
      linarith
  have hdual : ∀ X, dualFun P X = 2 * (X.card : ℤ) - P.f Finset.univ + P.f (Finset.univ \ X) :=
    fun X => rfl
  have hcompl : ∀ X : Finset S, Finset.univ \ (Finset.univ \ X) = X := fun X => by simp
  have hcs : ∀ X : Finset S, ((Finset.univ \ X).card : ℤ) + X.card = ((Finset.univ : Finset S).card : ℤ) := by
    intro X
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  have h5 : ∀ X : Finset S, IsMatching (dualFun P) X ↔ IsSpanning (P.f) (Finset.univ \ X) := by
    intro X
    unfold IsMatching IsSpanning
    rw [hdual]
    constructor <;> intro h <;> linarith
  have h6 : ∀ X : Finset S, IsSpanning (dualFun P) X ↔ IsMatching (P.f) (Finset.univ \ X) := by
    intro X
    unfold IsMatching IsSpanning
    rw [hdual, hdual, Finset.sdiff_self, P.empty]
    have := hcs X
    constructor <;> intro h <;> linarith
  have h7 : ∀ (w : S → ℤ) (X : Finset S),
      weight w (Finset.univ \ X) = weight w Finset.univ - weight w X := by
    intro w X
    unfold weight
    have := Finset.sum_sdiff (s₁ := X) (s₂ := Finset.univ) (f := w) (Finset.subset_univ X)
    linarith
  refine ⟨?_, ?_, ?_, ?_, h5, h6, h7, ?_, ?_⟩
  · rw [hdual, Finset.sdiff_empty]
    simp
  · intro X Y hXY
    rw [hdual, hdual]
    have hU : Finset.univ \ X = (Finset.univ \ Y) ∪ (Y \ X) := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro ha
        by_cases hy : a ∈ Y
        · exact Or.inr ⟨hy, ha⟩
        · exact Or.inl hy
      · rintro (h | ⟨_, h⟩)
        · exact fun hx => h (hXY hx)
        · exact h
    have h1 := hsub (Finset.univ \ Y) (Y \ X)
    have h2 := hcard (Y \ X)
    have h3 : ((Y \ X).card : ℤ) + X.card = Y.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hXY
    rw [← hU] at h1
    linarith
  · intro X Y
    rw [hdual, hdual, hdual, hdual]
    have e1 : Finset.univ \ (X ∪ Y) = (Finset.univ \ X) ∩ (Finset.univ \ Y) := by
      ext a; simp
    have e2 : Finset.univ \ (X ∩ Y) = (Finset.univ \ X) ∪ (Finset.univ \ Y) := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_union]; tauto
    have hc : ((X ∪ Y).card : ℤ) + (X ∩ Y).card = X.card + Y.card := by
      exact_mod_cast Finset.card_union_add_card_inter X Y
    rw [e1, e2]
    have := P.submod (Finset.univ \ X) (Finset.univ \ Y)
    linarith
  · intro x
    rw [hdual, Finset.card_singleton]
    have := P.mono (Finset.univ \ {x}) Finset.univ (Finset.subset_univ _)
    push_cast
    linarith
  · intro w t
    constructor
    · rintro ⟨X, hX, hw⟩
      refine ⟨Finset.univ \ X, ?_, ?_⟩
      · rw [h6, hcompl]; exact hX
      · rw [h7, hw]
    · rintro ⟨Y, hY, hw⟩
      refine ⟨Finset.univ \ Y, (h6 Y).mp hY, ?_⟩
      rw [h7, hw]; ring
  · intro w t
    constructor
    · rintro ⟨X, hX, hw⟩
      refine ⟨Finset.univ \ X, ?_, ?_⟩
      · rw [h5, hcompl]; exact hX
      · rw [h7, hw]
    · rintro ⟨Y, hY, hw⟩
      refine ⟨Finset.univ \ Y, (h5 Y).mp hY, ?_⟩
      rw [h7, hw]; ring
