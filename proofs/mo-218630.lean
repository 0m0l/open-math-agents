-- Upstream: statements/mo-218630.lean (declaration OMA.S_mo_218630.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_218630
import Mathlib

open OMA.S_mo_218630

theorem OMA.solution : type_of% @OMA.S_mo_218630.main := by
  intro M k
  have h1 : ∀ x : Conf M k, permAct 1 x = x := by
    intro x; apply Subtype.ext; funext i; simp [permAct]
  have h2 : ∀ (σ τ : Equiv.Perm (Fin k)) (x : Conf M k),
      permAct (σ * τ) x = permAct σ (permAct τ x) := by
    intro σ τ x; apply Subtype.ext; funext i; simp [permAct, mul_inv_rev]
  have h3 : ∀ (σ : Equiv.Perm (Fin k)) (x : Conf M k), permAct σ x = x → σ = 1 := by
    intro σ x h
    refine inv_eq_one.mp (Equiv.ext fun i => ?_)
    have := x.2 (congrFun (congrArg Subtype.val h) i)
    simpa [permAct] using this
  refine ⟨h1, h2, h3, ?_⟩
  intro x
  have hinj : Function.Injective (fun σ : Equiv.Perm (Fin k) => permAct σ x) := by
    intro σ τ h
    have : permAct (τ⁻¹ * σ) x = x := by
      rw [h2]; simp only at h; rw [h, ← h2]; simp [h1]
    have := h3 _ x this
    exact (inv_mul_eq_one.mp this).symm
  rw [Nat.card_range_of_injective hinj]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]
