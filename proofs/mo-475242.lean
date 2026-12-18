import OMAStatements.S_mo_475242
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

open OMA.S_mo_475242
open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.P_mo_475242

abbrev G := countableGroups.FullSubcategory

instance : countableGroups.IsClosedUnderSubobjects where
  prop_of_mono f _ h := by
    letI : Countable _ := h
    exact ((ModuleCat.mono_iff_injective f).mp inferInstance).countable

instance : countableGroups.IsClosedUnderQuotients where
  prop_of_epi f _ h := by
    letI : Countable _ := h
    exact ((ModuleCat.epi_iff_surjective f).mp inferInstance).countable

instance : countableGroups.ContainsZero where
  exists_zero := ⟨ModuleCat.of ℤ PUnit, ModuleCat.isZero_of_subsingleton _, by
    change Countable PUnit
    infer_instance⟩

instance : countableGroups.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    constructor
    rintro X ⟨p⟩
    let F := p.diag ⋙ forget (ModuleCat ℤ)
    letI (j : Discrete J) : Countable (F.obj j) := p.prop_diag_obj j
    let e := Types.isLimitEquivSections (isLimitOfPreserves (forget (ModuleCat ℤ)) p.isLimit)
    change Countable X
    exact (Subtype.val_injective.comp e.injective).countable

instance : countableGroups.IsClosedUnderColimitsOfShape ℕ where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    let F := p.diag ⋙ forget (ModuleCat ℤ)
    letI (j : ℕ) : Countable (F.obj j) := p.prop_diag_obj j
    let t := (forget (ModuleCat ℤ)).mapCocone p.cocone
    have ht : IsColimit t := isColimitOfPreserves (forget (ModuleCat ℤ)) p.isColimit
    change Countable X
    let f : (Σ j, F.obj j) → X := fun a => t.ι.app a.1 a.2
    apply Function.Surjective.countable (f := f)
    intro x
    obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit ht x
    exact ⟨⟨j, y⟩, hy⟩

lemma projection : HasEpimorphicTowerProjections Witness := by
  intro F h s hs
  let t := coconeUnopOfCone s
  have ht : IsColimit t := isColimitCoconeUnopOfCone F hs
  letI : countableGroups.ι.PreservesMonomorphisms :=
    countableGroups.preservesMonomorphisms_ι_of_isNormalEpiCategory
  haveI (i j : ℕ) (f : i ⟶ j) : Mono ((F.unop ⋙ countableGroups.ι).map f) := by
    haveI : Epi (F.map f.op) := h _
    change Mono (countableGroups.ι.map (F.map f.op).unop)
    infer_instance
  have hm : Mono ((countableGroups.ι.mapCocone t).ι.app 0) :=
    (isColimitOfPreserves countableGroups.ι ht).mono_ι_app_of_isFiltered 0
  haveI : Mono (t.ι.app 0) := countableGroups.ι.mono_of_mono_map hm
  change Epi ((t.ι.app 0).op)
  infer_instance

lemma noProducts : ¬ HasProducts.{0} Witness := by
  classical
  intro h
  letI : HasProducts.{0} Witness := h
  letI : HasCoproducts.{0} G := hasCoproducts_of_opposite
  let Z : G := ⟨ModuleCat.of ℤ ℤ, by exact inferInstanceAs (Countable ℤ)⟩
  let A : ℝ → G := fun _ => Z
  let P := ∐ A
  letI : Countable P.obj := P.property
  let f : ℝ → P.obj := fun i => (Sigma.ι A i).hom (1 : ℤ)
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hn
    let d : ∀ k : ℝ, A k ⟶ Z := fun k => if k = i then 𝟙 Z else 0
    let g := Sigma.desc d
    have hi : Sigma.ι A i ≫ g = 𝟙 Z := by simp [g, d]
    have hj : Sigma.ι A j ≫ g = 0 := by simp [g, d, Ne.symm hn]
    have hh := congrArg (fun x : P.obj => g.hom x) hij
    have hi' := congrArg (fun a : A i ⟶ Z => a.hom (1 : ℤ)) hi
    have hj' := congrArg (fun a : A j ⟶ Z => a.hom (1 : ℤ)) hj
    change g.hom (f i) = 1 at hi'
    change g.hom (f j) = 0 at hj'
    rw [hi', hj'] at hh
    exact one_ne_zero hh
  exact (not_countable (α := ℝ)) hf.countable

end OMA.P_mo_475242

open OMA.P_mo_475242

theorem OMA.solution : type_of% @OMA.S_mo_475242.main := by
  refine ⟨⟨inferInstance⟩, ?_, projection, noProducts⟩
  letI : HasColimitsOfShape ℕᵒᵖᵒᵖ G := hasColimitsOfShape_of_equivalence (opOpEquivalence ℕ).symm
  exact hasLimitsOfShape_op_of_hasColimitsOfShape
