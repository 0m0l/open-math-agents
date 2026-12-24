import OMAStatements.S_mo_492915
import Mathlib

universe w

namespace OMA.W256
open CategoryTheory CategoryTheory.Limits OMA.S_mo_492915

theorem hmod (M : ModuleCat.{0} PUnit.{1}) : IsZero M := by
  haveI := Module.subsingleton PUnit.{1} M
  exact ModuleCat.isZero_of_subsingleton M

theorem hcx (K : CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro i
  exact (hmod _).eq_of_src _ _

noncomputable def hdc : HasDerivedCategory.{w} (ModuleCat.{0} PUnit.{1}) where
  D := ULiftHom.{w} (CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ)
  L := (ULiftHom.equiv (C := CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ)).functor
  hL := Functor.IsLocalization.of_isEquivalence _ _
    (fun K L f _ => (MorphismProperty.isomorphisms.iff _).2 ((hcx K).isIso (hcx L) f))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
def grd : GradedAlgebra (fun _ : ℤ => (⊤ : Submodule ℚ PUnit.{1})) where
  one_mem := Submodule.mem_top
  mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
  decompose' := fun _ => 0
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => DFinsupp.ext fun _ => Subsingleton.elim _ _

theorem allZero {C : Type*} [Category* C] (hz : ∀ X : C, IsZero X) (X0 : C) (J : Type)
    [Category J] : HasColimitsOfShape J C :=
  ⟨fun F => HasColimit.mk
    { cocone :=
        { pt := X0
          ι := { app := fun j => (hz _).to_ X0
                 naturality := by intros; apply (hz _).eq_of_src } }
      isColimit :=
        { desc := fun s => (hz X0).to_ s.pt
          fac := by intros; apply (hz _).eq_of_src
          uniq := by intros; apply (hz _).eq_of_src } }⟩

theorem aux : ¬ (type_of% @OMA.S_mo_492915.main.{w}) := by
  intro h
  letI : HasDerivedCategory.{w} (ModuleCat.{0} PUnit.{1}) := hdc
  letI := grd
  have hD : ∀ Y : DerivedCategory (ModuleCat.{0} PUnit.{1}), IsZero Y := fun Y =>
    IsZero.of_iso (DerivedCategory.Q.map_isZero (hcx _)) (DerivedCategory.Q.objObjPreimageIso Y).symm
  let K0 : CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ :=
    (CochainComplex.singleFunctor (ModuleCat.{0} PUnit.{1}) 0).obj (ModuleCat.of PUnit.{1} PUnit.{1})
  have hP : HasFiniteDimensionalTotalCohomology ℚ PUnit.{1}
      (DerivedCategory.Q.obj K0) := by
    constructor
    · exact Set.finite_empty.subset (fun n hn => (hn (hmod _)).elim)
    · intro n
      dsimp only
      haveI := Module.subsingleton PUnit.{1}
        ((DerivedCategory.homologyFunctor (ModuleCat.{0} PUnit.{1}) n).obj
          (DerivedCategory.Q.obj K0))
      infer_instance
  let X0 : Dfd ℚ PUnit.{1} := ⟨_, hP⟩
  have hz : ∀ X : Dfd ℚ PUnit.{1}, IsZero X := fun X =>
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X (hD _)
  haveI : HasZeroObject (Dfd ℚ PUnit.{1}) := ⟨⟨X0, hz X0⟩⟩
  haveI : HasFiniteCoproducts (Dfd ℚ PUnit.{1}) := ⟨fun n => allZero hz X0 _⟩
  have hKS := h ℚ PUnit.{1} (fun _ => ⊤)
  obtain ⟨n, Y, _, ⟨_⟩, huniq⟩ := hKS X0
  obtain ⟨e, _⟩ := huniq (n + 1) (fun _ => X0)
    (fun _ _ _ _ => Or.inl (hz _)) ⟨(hz _).iso (hz _)⟩
  have := Fintype.card_congr e
  simp at this

end OMA.W256

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492915.main) := OMA.W256.aux
