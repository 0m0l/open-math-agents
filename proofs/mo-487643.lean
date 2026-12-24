import OMAStatements.S_mo_487643
import Mathlib

-- Problem: mo-487643
-- Upstream: https://mathoverflow.net/questions/487643
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_487643.main := by
  intro p hp
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Nat.card_units, GaloisField.card p 2 (by decide)]
  · let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2)
      (GaloisField.finrank p (by decide))
    exact ⟨Units.map (Algebra.leftMulMatrix b).toMonoidHom,
      Units.map_injective (Algebra.leftMulMatrix_injective b)⟩
