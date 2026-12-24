import OMAStatements.S_mo_370007
open OMA.S_mo_370007 Submodule Finsupp

noncomputable def OMA.F {A B} (f : Map A B) : Free A →ₗ[ℝ] Free B :=
  lmapDomain ℝ ℝ fun g => ⟨push f g.1, g.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_370007.main := by
  refine ⟨fun A B f => (relations A).mapQ _ (OMA.F f) (span_le.2 fun x hx =>
    subset_span (by
      induction hx with
      | add p v w => simpa [OMA.F, gen, mapDomain_sub] using Rel.add (push f p) v w
      | scale p r v => simpa [OMA.F, gen, mapDomain_sub] using Rel.scale (push f p) r v
      | change p q h s z m t v =>
        simpa [OMA.F, gen, mapDomain_sub] using Rel.change (push f p) (push f q) h s z m (by simp [t]) v)),
    fun _ _ f p v => congrArg Submodule.Quotient.mk (by simp [OMA.F, gen]), fun A => ?_, fun A B C f g => ?_⟩ <;>
  · refine linearMap_qext _ (lhom_ext fun ⟨⟨_, _, _, _⟩, v⟩ r => ?_)
    simp [OMA.F]
    rfl