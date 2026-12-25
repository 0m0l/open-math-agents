import OMAStatements.S_mo_393949
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_393949

theorem reduce_ex {D : Type} (X : Divisors D) (x : D) (l : List D)
    (h : ∃ e ∈ l, X.test (X.sub x e) = true) :
    ∃ e ∈ l, reduceDiv X x l = some e ∧ X.test (X.sub x e) = true := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : X.test (X.sub x a) = true
    · exact ⟨a, by simp, by simp [reduceDiv, ha], ha⟩
    · obtain ⟨e, he, hte⟩ := h
      rcases List.mem_cons.mp he with rfl | he'
      · exact absurd hte ha
      · obtain ⟨f, hf, h1, h2⟩ := ih ⟨e, he', hte⟩
        exact ⟨f, by simp [hf], by simp [reduceDiv, ha, h1], h2⟩

end OMA_Helpers

open OMA.S_mo_393949 in
theorem OMA.solution : type_of% @OMA.S_mo_393949.main := by
  intro D X B l hg hl
  have P1 : ∀ x y, X.deg x = X.deg y →
      (X.test (X.sub x y) = true ↔ X.equiv x y) := by
    intro x y hxy
    rw [X.sections, ← X.eq0]
    constructor
    · rintro ⟨e, he, hd, heq⟩
      have : e = X.zero := X.eff0 e he (by rw [hd, X.degSub]; omega)
      subst this; exact heq
    · intro h
      exact ⟨X.zero, X.effZero, by rw [X.degZero, X.degSub]; omega, h⟩
  have key : ∀ x, X.deg x = X.deg B →
      ∃ e, e ∈ l ∧ reduceDiv X x l = some e ∧ X.equiv x e := by
    intro x hx
    have ht := X.rr x (by omega)
    obtain ⟨e, he, hd, heq⟩ := (X.sections x).mp ht
    have hel : e ∈ l := (hl e).mpr ⟨he, by omega⟩
    obtain ⟨f, hf, h1, h2⟩ := OMA_Helpers.reduce_ex X x l
      ⟨e, hel, (P1 x e (by omega)).mpr heq⟩
    have hfd := ((hl f).mp hf).2
    exact ⟨f, hf, h1, (P1 x f (by omega)).mp h2⟩
  refine ⟨P1, ?_, ?_⟩
  · intro d hd
    exact key _ (by rw [X.degPlus]; omega)
  · intro a b ha hb
    have := ((hl a).mp ha).2
    have := ((hl b).mp hb).2
    exact key _ (by rw [X.degSub, X.degPlus]; omega)
