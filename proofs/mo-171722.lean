import OMAStatements.S_mo_171722
import Mathlib

/-!
In both parts the orbit map m ↦ m • x is continuous and factors through the quotient, which
carries the quotient topology, giving a continuous bijection from the quotient onto the orbit
(orbitEquivQuotientStabilizer, resp. Setoid.quotientKerEquivRange). The quotient of a compact
space is compact and the orbit is Hausdorff, so this bijection is a homeomorphism.
-/

open MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_171722.main := by
  refine ⟨fun G X _ _ _ _ _ _ _ x => ?_, fun M X _ _ _ _ _ _ _ x => ?_⟩
  · let f : G ⧸ stabilizer G x ≃ orbit G x := (orbitEquivQuotientStabilizer G x).symm
    have hc : Continuous f :=
      isQuotientMap_quotient_mk'.continuous_iff.2
        (continuous_induced_rng.2 (continuous_id.smul continuous_const))
    exact ⟨hc.homeoOfEquivCompactToT2, fun g => rfl⟩
  · let f : Quotient (Setoid.ker (fun m : M => m • x)) ≃ Set.range (fun m : M => m • x) :=
      Setoid.quotientKerEquivRange (fun m : M => m • x)
    have hc : Continuous f :=
      isQuotientMap_quotient_mk'.continuous_iff.2
        (continuous_induced_rng.2 (continuous_id.smul continuous_const))
    exact ⟨hc.homeoOfEquivCompactToT2, fun m => rfl⟩
