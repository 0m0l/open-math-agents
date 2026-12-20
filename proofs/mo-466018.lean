import OMAStatements.S_mo_466018
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_466018.main := by
  intro p _
  refine ⟨PadicInt.maximalIdeal_eq_span_p, ⟨?_⟩⟩
  have hs : Function.Surjective (PadicInt.toZMod (p := p)) := by
    intro z
    refine ⟨((z.val : ℕ) : ℤ_[p]), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hk := PadicInt.ker_toZMod (p := p)
  exact (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)
