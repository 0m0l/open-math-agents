-- Upstream: statements/mo-55176.lean (declaration OMA.S_mo_55176.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_55176
import Mathlib

namespace OMA.P_mo_55176

theorem main_proof : type_of% @OMA.S_mo_55176.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g m r s h
    rw [← Finset.sum_add_distrib]
    simp [h]
  · intro g m r s h
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> intro h' ν <;> have h1 := h ν <;> have h2 := h' ν <;> omega
    · intro hg h'
      let ν0 : Fin g := ⟨0, by omega⟩
      have h1 := h ν0
      have h2 := h' ν0
      exact ⟨r ν0, by omega⟩
    · intro hg hm h'
      let ν0 : Fin g := ⟨0, by omega⟩
      have h1 := h ν0
      have h2 := h' ν0
      omega
  · intro G T _ _ _ Φ
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G Φ), ← Subgroup.index_eq_card]
    exact Subgroup.index_mul_card (MulAction.stabilizer G Φ)
  · intro g
    let e : {p : (Fin g → ℕ) × (Fin g → ℕ) // ∀ ν : Fin g, p.1 ν + p.2 ν = 1} ≃ (Fin g → Bool) :=
      { toFun := fun p ν => decide (p.1.1 ν = 1)
        invFun := fun b =>
          ⟨(fun ν => if b ν then 1 else 0, fun ν => if b ν then 0 else 1),
           fun ν => by cases h : b ν <;> simp [h]⟩
        left_inv := fun ⟨⟨r, s⟩, h⟩ => by
          apply Subtype.ext
          apply Prod.ext <;> funext ν <;> have hν : r ν + s ν = 1 := h ν <;> by_cases hr : r ν = 1 <;> simp [hr] <;> omega
        right_inv := fun b => by
          funext ν
          cases h : b ν <;> simp [h] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end OMA.P_mo_55176

theorem OMA.solution : type_of% @OMA.S_mo_55176.main := OMA.P_mo_55176.main_proof
