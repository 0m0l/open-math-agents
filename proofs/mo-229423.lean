-- Upstream: statements/mo-229423.lean (declaration OMA.S_mo_229423.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_229423
import Mathlib

open OMA.S_mo_229423

theorem OMA.solution : type_of% @OMA.S_mo_229423.main := by
  intro G _ _ _
  letI : Setoid (G × G) := wedgeSetoid G
  have hc : Continuous (OMA.S_mo_229423.commutator G) := by
    unfold OMA.S_mo_229423.commutator; fun_prop
  have h1 : ∀ p : G × G, (p.1 = 1 ∨ p.2 = 1) → OMA.S_mo_229423.commutator G p = 1 := by
    rintro ⟨x, y⟩ (h | h) <;> simp_all [OMA.S_mo_229423.commutator]
  have hl : ∀ p q : G × G, p ≈ q →
      OMA.S_mo_229423.commutator G p = OMA.S_mo_229423.commutator G q := by
    intro p q h
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · rw [h1 p hp, h1 q hq]
  refine ⟨hc, fun x y => by simp only [OMA.S_mo_229423.commutator]; group, fun x y => ?_,
    ⟨Quotient.lift (OMA.S_mo_229423.commutator G) hl, ⟨hc.quotient_lift hl, fun p => rfl⟩, ?_⟩⟩
  · rw [OMA.S_mo_229423.commutator, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]; rfl
  · rintro g ⟨-, hg⟩
    funext z
    induction z using Quotient.inductionOn with
    | h p => exact hg p
