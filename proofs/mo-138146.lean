import OMAStatements.S_mo_138146
import Mathlib

namespace OMA.W3010.mo138146

open CategoryTheory Limits OMA.S_mo_138146
open scoped ZeroObject

noncomputable local instance : HasDerivedCategory (ModuleCat.{0} QuotientRing) :=
  HasDerivedCategory.standard _

lemma two_mem : (2 : ℤ) ∈ relationIdeal := Ideal.subset_span rfl

lemma cond : evalZero ≫ quotientMap = evalTwo ≫ quotientMap := by
  ext : 1
  apply Polynomial.algHom_ext
  simp only [evalZero, evalTwo, quotientMap, CommAlgCat.hom_comp, CommAlgCat.hom_ofHom,
    AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_X, map_zero]
  rw [Ideal.Quotient.mkₐ_eq_mk, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
  exact two_mem

lemma colim : Nonempty (IsColimit (Cofork.ofπ quotientMap cond)) := by
  refine ⟨Cofork.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)⟩
  · have h2 : s.π.hom 2 = 0 := by
      have := congrArg (fun f => f.hom Polynomial.X) s.condition
      simp only [evalZero, evalTwo, CommAlgCat.hom_comp, CommAlgCat.hom_ofHom,
        AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_X, map_zero] at this
      exact this.symm
    refine CommAlgCat.ofHom (Ideal.Quotient.liftₐ relationIdeal s.π.hom ?_)
    intro a ha
    change a ∈ Ideal.span {(2 : ℤ)} at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, h2, zero_mul]
  · ext
  · ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have := congrArg (fun f => f.hom y) hm
    simp only [Cofork.π_ofπ, CommAlgCat.hom_comp, AlgHom.coe_comp,
      Function.comp_apply] at this
    exact this

lemma cot_nontrivial : ¬ Subsingleton relationIdeal.Cotangent := by
  intro hs
  have h := Subsingleton.elim (relationIdeal.toCotangent ⟨2, two_mem⟩) 0
  rw [Ideal.toCotangent_eq_zero] at h
  simp only [relationIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  omega

lemma not_zero : ¬ IsZero quotientComplex := by
  intro hz
  apply cot_nontrivial
  have hX : IsZero (ModuleCat.of QuotientRing relationIdeal.Cotangent) := by
    rw [IsZero.iff_id_eq_zero]
    apply (DerivedCategory.singleFunctor (ModuleCat.{0} QuotientRing) (-1)).map_injective
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact hz.eq_of_src _ _
  exact ModuleCat.subsingleton_of_isZero hX

theorem aux : ∃ h : evalZero ≫ quotientMap = evalTwo ≫ quotientMap,
      Nonempty (IsColimit (Cofork.ofπ quotientMap h)) ∧
      ¬ Nonempty (IsColimit (Cofork.ofπ
        (f := (0 : sourceComplex ⟶ 0)) (g := 0)
        (0 : 0 ⟶ quotientComplex) rfl)) := by
  refine ⟨cond, colim, ?_⟩
  rintro ⟨hc⟩
  apply not_zero
  rw [IsZero.iff_id_eq_zero]
  apply Cofork.IsColimit.hom_ext hc
  apply (isZero_zero _).eq_of_src

end OMA.W3010.mo138146

theorem OMA.solution : type_of% @OMA.S_mo_138146.main := OMA.W3010.mo138146.aux
