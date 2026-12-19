import OMAStatements.S_mo_442563
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442563.main) := by
  intro H
  let _ : Module (ZMod 2 × ZMod 2) (ZMod 2) := Module.compHom _ (RingHom.fst _ _)
  let ρ : Multiplicative (ZMod 2) →* (ZMod 2 × ZMod 2) ≃ₐ[ZMod 2] (ZMod 2 × ZMod 2) := .mk' (fun g => if g = 1 then 1 else { RingEquiv.prodComm with commutes' _ := rfl }) fun g h => by
    fin_cases g <;> fin_cases h <;> ext ⟨a, b⟩ <;> rfl
  obtain ⟨d, hd, -⟩ := (H _ _ _ (ZMod 2) ρ).2 ⟨1⟩
  have := hd (.ofAdd 1) (1, 0) 1
  change d _ 1 = (0 : ZMod 2) * d _ 1 at this
  exact one_ne_zero ((d (.ofAdd 1)).injective (by simpa using this))
