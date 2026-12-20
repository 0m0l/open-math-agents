import OMAStatements.S_mo_489978
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

open CategoryTheory Limits DerivedCategory
open Rep.FiniteCyclicGroup

namespace BM
noncomputable section

def post {D : Type*} [Category D] [Preadditive D] (X : D) {Y Z : D}
    (e : Y ≅ Z) : (X ⟶ Y) ≃+ (X ⟶ Z) where
  toFun f := f ≫ e.hom
  invFun f := f ≫ e.inv
  left_inv f := by simp
  right_inv f := by simp
  map_add' f g := by simp

def combine {D : Type*} [Category D] [HasShift D ℤ] (X : D) (n i : ℤ) :
    (X⟦n⟧)⟦-i⟧ ≅ X⟦n - i⟧ :=
  (shiftFunctorAdd' D n (-i) (n-i) (sub_eq_add_neg n i).symm).symm.app X

def cancel {D : Type*} [Category D] [HasShift D ℤ] (X : D) (n : ℤ) :
    X⟦n - n⟧ ≅ X :=
  (eqToIso (congrArg (fun m : ℤ => X⟦m⟧) (sub_self n))) ≪≫ (shiftFunctorZero D ℤ).app X

universe u

lemma vanish {k : Type u} [CommRing k] [HasDerivedCategory (ModuleCat.{u} k)]
    (C : CochainComplex (ModuleCat.{u} k) ℤ) [C.IsStrictlyGE 0]
    (n i : ℤ) (hi : n < i)
    (f : (singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k) ⟶
      ((Q.obj C)⟦n⟧)⟦-i⟧) : f = 0 := by
  let X := ModuleCat.of k k
  have : ((singleFunctor (ModuleCat k) 0).obj X).IsLE 0 :=
    ⟨_, (singleFunctorIsoCompQ _ 0).app X, inferInstance⟩
  have : (Q.obj C).IsGE 0 := ⟨C, Iso.refl _, inferInstance⟩
  have := TStructure.t.isGE_shift (Q.obj C) 0 n (-n) (by omega)
  have := TStructure.t.isGE_shift ((Q.obj C)⟦n⟧) (-n) (-i) (i-n) (by omega)
  exact TStructure.t.zero f 0 (i-n) (by omega)

abbrev A := Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)
abbrev gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

def evenIso (r : ℕ) (hr : 1 ≤ r) :
    groupCohomology A (2*r) ≅ ModuleCat.of (ZMod 2) (ZMod 2) := by
  have hg : ∀ x, x ∈ Subgroup.zpowers gen := by
    intro x
    have h : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = gen := by decide
    rcases h x with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
  have : NeZero (2*r) := ⟨by omega⟩
  have hf : (normHomCompSub A gen).f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (∑ _ : Multiplicative (ZMod 2), x) = (0 : ZMod 2)
    simp [ZMod.card]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hg' : (normHomCompSub A gen).g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x - x = (0 : ZMod 2)
    exact sub_self _
  exact groupCohomologyIsoEven A gen hg _ (even_two_mul r) ≪≫
    (ShortComplex.LeftHomologyData.ofZeros _ hf hg').homologyIso

end
end BM

open BM

theorem OMA.solution : type_of% @OMA.S_mo_489978.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S D _ _ _ _ _ _ F G H adj _ _ X g h
    obtain ⟨e⟩ := h
    let n : ℤ := -(2 * (g : ℤ))
    let adjAdd (Y : D) : (F.obj X ⟶ Y) ≃+ (X ⟶ G.obj Y) :=
      { toEquiv := adj.homEquiv X Y
        map_add' := by
          intro f l
          simp [Adjunction.homEquiv_unit] }
    let E (i : ℤ) : (F.obj X ⟶ (H.obj X)⟦-i⟧) ≃+ (X ⟶ (G.obj (F.obj X))⟦n-i⟧) :=
      (post (F.obj X) ((shiftFunctor D (-i)).mapIso e ≪≫ combine (F.obj X) n i)).trans
        ((adjAdd _).trans (post X ((G.commShiftIso (n-i)).app (F.obj X))))
    refine ⟨fun i => ⟨E i⟩, ⟨(E n).trans (post X (BM.cancel _ n))⟩, ?_⟩
    intro hz i hi f
    apply (E i).injective
    rw [map_zero]
    exact hz (n-i) (sub_neg.mpr hi) _
  · intro k _ _ C _ g
    let n : ℤ := -(2 * (g : ℤ))
    have : (Q.obj C).IsGE 0 := ⟨C, Iso.refl _, inferInstance⟩
    refine ⟨fun i => ⟨post _ (combine _ n i)⟩, ?_,
      ⟨post _ (combine _ n n ≪≫ BM.cancel _ n)⟩, ?_⟩
    · intro i hi
      exact ⟨vanish C n i hi, isZero_of_isGE (Q.obj C) 0 (n-i) (sub_neg.mpr hi)⟩
    · rw [sub_self]
      exact ⟨(homologyFunctorFactors _ 0).app C⟩
  · intro k _ _ G _ g
    let B := groupCohomology.inhomogeneousCochains (Rep.trivial k G k)
    let C := B.extend ComplexShape.embeddingUpNat
    refine ⟨fun i hi => vanish C _ i hi, ?_⟩
    rw [sub_self]
    exact ⟨(homologyFunctorFactors _ 0).app C ≪≫
      B.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl ≪≫
      groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)⟩
  · intro g r hr
    dsimp
    refine ⟨by omega, by omega, ⟨evenIso r hr⟩, ?_⟩
    intro hz
    have h := ModuleCat.isZero_iff_subsingleton.mp ((evenIso r hr).isZero_iff.mp hz)
    exact zero_ne_one (h.elim 0 1)
