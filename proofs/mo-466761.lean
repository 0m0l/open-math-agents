import OMAStatements.S_mo_466761
import Mathlib
open Polynomial IntermediateField
theorem OMA.solution : type_of% @OMA.S_mo_466761.main := by
  intro k _ P Q hp hq
  have : Fact (Irreducible P) := ⟨hp⟩
  have : Fact (Irreducible Q) := ⟨hq⟩
  change (Nonempty (AdjoinRoot Q ≃ₐ[k] AdjoinRoot P) ↔ _) ∧ _
  constructor
  · constructor
    · rintro ⟨e⟩
      refine ⟨?_, ?_⟩
      · exact (finrank_quotient_span_eq_natDegree (f := Q)).symm.trans
          (e.toLinearEquiv.finrank_eq.trans (finrank_quotient_span_eq_natDegree (f := P)))
      · obtain ⟨T, ht⟩ := AdjoinRoot.mk_surjective (e (AdjoinRoot.root Q))
        refine ⟨T % P, natDegree_mod_lt _ hp.natDegree_pos.ne', ?_⟩
        have hm : AdjoinRoot.mk P (T % P) = AdjoinRoot.mk P T := by
          simpa only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] using
            congrArg (AdjoinRoot.mk P) (EuclideanDomain.mod_add_div T P)
        rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_comp,
          AdjoinRoot.aeval_eq, hm, ht, aeval_algHom_apply, AdjoinRoot.aeval_eq,
          AdjoinRoot.mk_self, map_zero]
    · rintro ⟨hd, R, _, hR⟩
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_comp] at hR
      let f : AdjoinRoot Q →ₐ[k] AdjoinRoot P := AdjoinRoot.liftAlgHom Q
        (Algebra.ofId k _) _ hR
      have : FiniteDimensional k (AdjoinRoot Q) :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis hq.ne_zero).basis
      have : FiniteDimensional k (AdjoinRoot P) :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis hp.ne_zero).basis
      have h : Module.finrank k (AdjoinRoot Q) = Module.finrank k (AdjoinRoot P) :=
        finrank_quotient_span_eq_natDegree.trans (hd.trans finrank_quotient_span_eq_natDegree.symm)
      exact ⟨AlgEquiv.ofBijective f ⟨f.injective,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
          (f := f.toLinearMap)).mp f.injective⟩⟩
  · intro L _ _ _ _ α β ha hb
    have identify (T : k[X]) (ht : Irreducible T) (x : L) (hx : aeval x T = 0) :
        Nonempty (AdjoinRoot T ≃ₐ[k] ↥(IntermediateField.adjoin k {x})) := by
      have hi := IsIntegral.of_finite k x
      have hd := minpoly.dvd k x hx
      exact ⟨(AdjoinRoot.algEquivOfAssociated k T (minpoly k x)
        (associated_of_dvd_dvd ((minpoly.irreducible hi).dvd_symm ht hd) hd)).trans
          (adjoinRootEquivAdjoin k hi)⟩
    let A := IntermediateField.adjoin k ({α} : Set L)
    let B := IntermediateField.adjoin k ({β} : Set L)
    obtain ⟨ea⟩ := identify P hp α ha
    obtain ⟨eb⟩ := identify Q hq β hb
    have conj (σ : L ≃ₐ[k] L) : (B.map σ.toAlgHom).fixingSubgroup =
        Subgroup.map (MulAut.conj σ).toMonoidHom B.fixingSubgroup :=
      IsGalois.map_fixingSubgroup B σ
    constructor
    · rintro ⟨e⟩
      let g : B ≃ₐ[k] A := (eb.symm.trans e).trans ea
      let σ := g.liftNormal L
      have hσ (x : B) : σ x = (g x : L) := g.liftNormal_commutes L x
      have hm : B.map σ.toAlgHom = A := by
        ext y
        change (∃ x ∈ B, σ x = y) ↔ y ∈ A
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [show σ x = _ from hσ ⟨x, hx⟩]
          exact (g ⟨x, hx⟩).property
        · intro hy
          obtain ⟨x, hx⟩ := g.surjective ⟨y, hy⟩
          exact ⟨x, x.property, (hσ x).trans (congrArg Subtype.val hx)⟩
      exact ⟨σ, (conj σ).symm.trans (congrArg IntermediateField.fixingSubgroup hm)⟩
    · rintro ⟨σ, hσ⟩
      have h : (B.map σ.toAlgHom).fixingSubgroup = A.fixingSubgroup := (conj σ).trans hσ
      have hm := congrArg IntermediateField.fixedField h
      rw [IsGalois.fixedField_fixingSubgroup, IsGalois.fixedField_fixingSubgroup] at hm
      exact ⟨((eb.trans (B.equivMap σ.toAlgHom)).trans
        (IntermediateField.equivOfEq hm)).trans ea.symm⟩

