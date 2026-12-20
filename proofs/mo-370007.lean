import OMAStatements.S_mo_370007
open OMA.S_mo_370007

noncomputable def OMA.F {A B} (f : Map A B) : Free A →ₗ[ℝ] Free B :=
  Finsupp.lmapDomain ℝ ℝ fun g => ⟨push f g.1, g.2⟩

theorem OMA.Fg {A B} (f : Map A B) (p : Plot A) (v) : OMA.F f (gen p v) = gen (push f p) v := by
  simp [OMA.F, gen]

theorem OMA.solution : type_of% @OMA.S_mo_370007.main := by
  refine ⟨fun A B f => (relations A).mapQ _ (OMA.F f) (Submodule.span_le.2 fun x hx =>
    Submodule.subset_span (by
      induction hx with
      | add p v w => simpa [OMA.Fg] using Rel.add (push f p) v w
      | scale p r v => simpa [OMA.Fg] using Rel.scale (push f p) r v
      | change p q h s z m t v =>
        simpa [OMA.Fg] using Rel.change (push f p) (push f q) h s z m (by simp [t]) v)),
    fun _ _ f p v => congrArg Submodule.Quotient.mk (OMA.Fg f p v), fun A => ?_, fun A B C f g => ?_⟩ <;>
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun ⟨⟨_, _, _, _⟩, v⟩ r => ?_)
    simp [OMA.F]
    rfl
