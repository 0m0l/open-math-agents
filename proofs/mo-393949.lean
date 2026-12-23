import OMAStatements.S_mo_393949
import Mathlib

namespace OMA.MO393949

open OMA.S_mo_393949

open OMA.S_mo_393949

open OMA.S_mo_393949
theorem main' : 
    ∀ (D : Type) (X : Divisors D) (B : D) (l : List D),
    X.genus ≤ X.deg B →
    (∀ e, e ∈ l ↔ X.eff e ∧ X.deg e = X.deg B) →
    (∀ x y, X.deg x = X.deg y →
      (X.test (X.sub x y) = true ↔ X.equiv x y)) ∧
    (∀ d, X.deg d = 0 → ∃ e, e ∈ l ∧ reduceDiv X (X.plus d B) l = some e ∧
      X.equiv (X.plus d B) e) ∧
    (∀ a b, a ∈ l → b ∈ l → ∃ e, e ∈ l ∧ addLabel X B l a b = some e ∧
      X.equiv (X.sub (X.plus a b) B) e)
    := by
  intro D X B l hg hl
  have hdeg0 : ∀ x y, X.deg x = X.deg y → (X.test (X.sub x y) = true ↔ X.equiv x y) := by
    intro x y hxy
    rw [X.sections]
    constructor
    · rintro ⟨e, he, hde, heq⟩
      have h0 : X.deg e = 0 := by rw [hde, X.degSub, hxy, sub_self]
      rw [X.eff0 e he h0] at heq
      exact (X.eq0 x y).mp heq
    · intro h
      exact ⟨X.zero, X.effZero, by rw [X.degZero, X.degSub, hxy, sub_self], (X.eq0 x y).mpr h⟩
  have hred : ∀ (d : D) (l' : List D), (∃ e0, e0 ∈ l' ∧ X.test (X.sub d e0) = true) → ∃ e, e ∈ l' ∧ reduceDiv X d l' = some e ∧ X.test (X.sub d e) = true := by
    intro d l'
    induction l' with
    | nil =>
      rintro ⟨e0, he0, _⟩
      simp at he0
    | cons e l' ih =>
      intro hex
      by_cases ht : X.test (X.sub d e) = true
      · refine ⟨e, by simp, ?_, ht⟩
        show (if X.test (X.sub d e) then some e else reduceDiv X d l') = some e
        rw [if_pos ht]
      · obtain ⟨e0, he0, ht0⟩ := hex
        have hmem : e0 ∈ l' := by
          rcases List.mem_cons.mp he0 with h | h
          · rw [h] at ht0
            exact absurd ht0 ht
          · exact h
        obtain ⟨e1, he1, hr1, ht1⟩ := ih ⟨e0, hmem, ht0⟩
        refine ⟨e1, List.mem_cons_of_mem e he1, ?_, ht1⟩
        show (if X.test (X.sub d e) then some e else reduceDiv X d l') = some e1
        rw [if_neg ht]
        exact hr1
  have hgen : ∀ d, X.deg d = X.deg B → ∃ e, e ∈ l ∧ reduceDiv X d l = some e ∧ X.equiv d e := by
    intro d hd
    have ht : X.test d = true := X.rr d (by rw [hd]; exact hg)
    obtain ⟨e0, he0, hde0, heq0⟩ := (X.sections d).mp ht
    have he0l : e0 ∈ l := (hl e0).mpr ⟨he0, by rw [hde0, hd]⟩
    obtain ⟨e, hel, hr, hte⟩ := hred d l ⟨e0, he0l, (hdeg0 d e0 hde0.symm).mpr heq0⟩
    exact ⟨e, hel, hr, (hdeg0 d e (by rw [hd, ((hl e).mp hel).2])).mp hte⟩
  refine ⟨hdeg0, ?_, ?_⟩
  · intro d hd
    exact hgen (X.plus d B) (by rw [X.degPlus, hd, zero_add])
  · intro a b ha hb
    exact hgen (X.sub (X.plus a b) B) (by rw [X.degSub, X.degPlus, ((hl a).mp ha).2, ((hl b).mp hb).2]; ring)

end OMA.MO393949

theorem OMA.solution : type_of% @OMA.S_mo_393949.main := by
  exact OMA.MO393949.main'
