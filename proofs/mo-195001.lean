import OMAStatements.S_mo_195001
import Mathlib.Tactic
open OMA.S_mo_195001

theorem OMA.solution : type_of% @OMA.S_mo_195001.main := by
  intro k h
  have c n : continuant n = n + 1 := by
    induction n using Nat.twoStepInduction with
    | zero | one => rfl
    | more n i j => rw [continuant, i, j]; grind
  refine ⟨fun {T} _ => ?_, by rw [c]; grind, by rw [c]; grind⟩
  have i : (wind (T := T) k).Injective := fun s t h => by
    obtain ⟨a, b⟩ := Prod.mk.inj h
    simpa [a] using b
  have n (t : T) : (-(wind k t).1, -(wind k t).2) = wind k (-t) := by simp [wind, add_comm]
  simp only [same, n, i.eq_iff]
  exact ⟨fun _ _ => ⟨⟩, fun t => eq_neg_iff_add_eq_zero, fun H h p => ⟨fun ⟨t, _, e⟩ => e.elim (⟨_, ·⟩) (⟨_, ·⟩), fun ⟨t, e⟩ => (h t).elim (⟨t, ·, .inl e⟩) (⟨-t, ·, .inr (by simpa)⟩)⟩⟩
