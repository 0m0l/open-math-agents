import OMAStatements.S_mo_392924

open OMA.S_mo_392924

theorem OMA.solution : type_of% @OMA.S_mo_392924.main := by
  intro K _ _ f t y hty hinj
  classical
  set L := f.SplittingField
  haveI : IsGalois K L := IsGalois.mk
  set E := IntermediateField.adjoin K
    {MvPolynomial.aeval (fun r : f.rootSet L => r.val) t}
  rw [← IsGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro g hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg
  let σ : Equiv.Perm (f.rootSet L) := MulAction.toPerm (α := f.Gal) g
  have hσ : ∀ r : f.rootSet L, ((σ r : f.rootSet L) : L) = g r.val := fun r => rfl
  have key : ∀ p : MvPolynomial (f.rootSet L) K,
      g (MvPolynomial.aeval (fun r : f.rootSet L => r.val) p) =
        MvPolynomial.aeval (fun r : f.rootSet L => r.val) (MvPolynomial.rename σ p) := by
    intro p
    rw [MvPolynomial.aeval_rename]
    have h1 := congrArg (fun φ => φ p) (MvPolynomial.comp_aeval (R := K)
      (fun r : f.rootSet L => r.val) (g.toAlgHom))
    simp only [AlgHom.comp_apply] at h1
    exact h1
  have ht : MvPolynomial.rename σ t = t := by
    apply hinj
    rw [← key]
    exact hg _ (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))
  rw [key, hty σ ht]
