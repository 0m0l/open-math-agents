import OMAStatements.S_mo_90655
import Mathlib
open CategoryTheory Rep

theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  letI := Fintype.ofFinite H
  refine ⟨⟨indResAdjunction _ _⟩, ⟨resIndAdjunction _ _⟩, ⟨indCoindNatIso _ _⟩, ?_⟩
  intro A hA
  have hc : FiniteDimensional k (coind S.subtype A).V := by
    change FiniteDimensional k (Representation.coindV S.subtype A.ρ)
    infer_instance
  refine ⟨?_, hc⟩
  let e := (indCoindNatIso k S).app A
  let d := (forget₂ (Rep k H) (ModuleCat k)).mapIso e
  let f : (ind S.subtype A).V ≃ₗ[k] (coind S.subtype A).V := d.toLinearEquiv
  exact Module.Finite.of_surjective f.symm.toLinearMap f.symm.surjective
