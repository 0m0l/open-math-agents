import OMAStatements.S_mo_124610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124610.main := by
  intro 𝕜 _ H X _ _ _ _ _ _ _ _ f hf F g
  constructor
  · rintro ⟨d, htop, hiso⟩
    have hce : @Topology.IsClosedEmbedding H F _
        d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace g := by
      letI := d
      exact hiso.isClosedEmbedding
    rw [htop] at hce
    have hval : Topology.IsClosedEmbedding (Subtype.val : F → X) :=
      isClosed_closure.isClosedEmbedding_subtypeVal
    have hcomp := hval.comp hce
    exact ⟨hcomp.isEmbedding, hcomp.isClosed_range⟩
  · rintro ⟨hemb, hcl⟩
    have hgs : Function.Surjective g := by
      rintro ⟨y, hy⟩
      rw [hcl.closure_eq] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, rfl⟩
    have hgi : Function.Injective g := fun a b hab => hf (congrArg Subtype.val hab)
    let e : H ≃ F := Equiv.ofBijective g ⟨hgi, hgs⟩
    refine ⟨MetricSpace.induced e.symm e.symm.injective inferInstance, ?_, ?_⟩
    · have h1 : (inferInstance : TopologicalSpace H) = TopologicalSpace.induced f inferInstance :=
        hemb.eq_induced
      show TopologicalSpace.induced e.symm (inferInstance : TopologicalSpace H) = _
      rw [h1, induced_compose]
      congr 1
      funext y
      show f (e.symm y) = y.1
      have h2 : g (e.symm y) = y := e.apply_symm_apply y
      exact congrArg Subtype.val h2
    · intro a b
      have ha : e.symm (g a) = a := e.symm_apply_apply a
      have hb : e.symm (g b) = b := e.symm_apply_apply b
      exact congrArg₂ edist ha hb
