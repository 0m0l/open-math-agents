import OMAStatements.S_mo_233306
import Mathlib
open OMA.S_mo_233306
theorem OMA.solution : type_of% @OMA.S_mo_233306.main := by
  intro r hr A H K _ _ _ _ _ ⟨k, hk⟩ e β square hex hs x hx hz
  obtain ⟨y, rfl⟩ := (hex x).1 ((hs x).symm.trans hz)
  refine hx (AddMonoidHom.ext fun h => ?_)
  have := (by decide : ∀ z : ZMod 4, z + z = 0 → red z = 0) (y (Fintype.card A • h)) (by
    rw [← map_add, ← map_zero y, ← map_zero e.symm]
    congr
    apply e.injective
    ext <;> simp [CharTwo.add_self_eq_zero])
  rw [map_nsmul, map_nsmul, hk] at this
  simpa [show (2 : ZMod 2) = 0 from rfl] using this
