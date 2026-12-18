import OMAStatements.S_mo_417145
import Mathlib
open OMA.S_mo_417145
open scoped Classical

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417145.main) := by
  intro h
  obtain ⟨e⟩ := h (Multiplicative (ZMod 2)) ⊥ ⊥ le_rfl
  have : Unique (classes (⊥ : Subgroup (Multiplicative (ZMod 2))) ⊥) := ⟨⟨.mk _ ⟨⊥, le_rfl, 1, Subgroup.map_bot _⟩⟩, fun a => by
    induction a using Quot.ind; exact congrArg _ (Subtype.ext (le_bot_iff.1 ‹conjugatesIn _ _›.2.1))⟩
  unfold fixedCosets at e
  have := e.finrank_eq
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_congr (QuotientGroup.quotientBot (G := Multiplicative (ZMod 2))).toEquiv] at this
