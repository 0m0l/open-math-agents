import OMAStatements.S_mo_187535
import Mathlib

open OMA.S_mo_187535 in
theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  refine ⟨?_, ?_⟩
  · intro X ρ σ τ
    refine ⟨?_, ?_⟩
    · rintro a b ⟨c, hac, hc⟩ d
      rcases hc d with h | h
      · exact Or.inl ⟨c, hac, h⟩
      · exact Or.inr h
    · rintro a b ⟨c, hc, hcb⟩ d
      rcases hc d with h | h
      · exact Or.inl h
      · exact Or.inr ⟨c, h, hcb⟩
  · refine ⟨fun x _ => x = true, fun _ _ => False, fun _ _ => True, ?_⟩
    intro h
    have h1 : comp (fun x _ => x = true) (star (fun _ _ => False) (fun _ _ => True)) true true :=
      ⟨true, rfl, fun _ => Or.inr trivial⟩
    rcases h true true h1 false with ⟨c, _, hc⟩ | ⟨c, hc, _⟩
    · exact hc
    · exact Bool.false_ne_true hc
