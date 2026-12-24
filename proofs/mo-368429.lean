import OMAStatements.S_mo_368429
import Mathlib
open CategoryTheory OMA.S_mo_368429

theorem OMA.solution : type_of% @OMA.S_mo_368429.main := by
  intro k G _ _
  refine ⟨fun h => ?_, fun h => ⟨inferInstance, inferInstance, ⟨fun V => ⟨⟨V, fun v => Module.Finite.span_of_finite _ (Set.finite_range _)⟩, ⟨Iso.refl V⟩⟩⟩⟩⟩
  let e := (rational k G).ι.objObjPreimageIso (Rep.of (Representation.ofMulAction k G G))
  have := (Module.Finite.iff_fg.1 (((rational k G).ι.objPreimage _).property (e.inv.hom (.single 1 1)))).map e.hom.hom.toLinearMap
  rw [Submodule.map_span, ← Set.range_comp, show _ ∘ _ = MonoidAlgebra.basis G k from funext fun g => by exact (Rep.hom_comm_apply e.hom g _).trans (by simp), (MonoidAlgebra.basis G k).span_eq] at this
  exact (Module.finite_def.2 this).finite_basis (MonoidAlgebra.basis G k)
