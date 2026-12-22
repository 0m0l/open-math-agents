import OMAStatements.S_mo_269021
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  refine ⟨fun x y => by simp only [OMA.S_mo_269021.rot]; ring, fun k hk => ⟨?_, by ring, ?_⟩⟩
  · simp only [OMA.S_mo_269021.rot, Prod.mk.injEq]
    constructor <;> ring
  · intro h
    have := congrArg Prod.snd h
    simp at this
    omega
