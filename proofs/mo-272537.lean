import OMAStatements.S_mo_272537
import Mathlib

/-! A preadditive category with two objects, a zero object and a one-dimensional
space over `ZMod 2`. Every morphism is zero or an isomorphism, so kernels,
cokernels and the Palamodov condition hold, yet the product of the nonzero
object with itself (the pullback of its map to the zero object along itself)
does not exist. -/

namespace OMA.P_mo_272537

open CategoryTheory CategoryTheory.Limits

universe v u

abbrev Fo : Bool → ModuleCat.{v} (ZMod 2)
  | false => ModuleCat.of (ZMod 2) PUnit.{v + 1}
  | true => ModuleCat.of (ZMod 2) (ULift.{v} (ZMod 2))

abbrev C := InducedCategory (ModuleCat.{v} (ZMod 2)) (fun X : ULift.{u} Bool => Fo.{v} X.down)

def Z0 : C.{v, u} := (⟨false⟩ : ULift.{u} Bool)
def X1 : C.{v, u} := (⟨true⟩ : ULift.{u} Bool)

theorem obj_cases (X : C.{v, u}) : X = Z0 ∨ X = X1 := by
  change ULift.{u} Bool at X
  rcases X with ⟨_ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem isZero_Z0 : IsZero (Z0.{v, u}) := by
  rw [IsZero.iff_id_eq_zero]
  apply (inducedFunctor _).map_injective
  rw [Functor.map_zero]
  ext x
  rfl

theorem lin_eq (g : ULift.{v} (ZMod 2) →ₗ[ZMod 2] ULift.{v} (ZMod 2)) (x : ULift.{v} (ZMod 2)) :
    g x = x.down • g ⟨1⟩ := by
  have hx : x = x.down • (⟨1⟩ : ULift.{v} (ZMod 2)) := by
    ext
    simp
  conv_lhs => rw [hx]
  exact g.map_smul _ _

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem endo_cases (f : X1.{v, u} ⟶ X1.{v, u}) : f = 0 ∨ f = 𝟙 _ := by
  rcases zmod2_cases (f.hom.hom ⟨1⟩).down with h | h
  · left
    apply (inducedFunctor _).map_injective
    rw [Functor.map_zero]
    ext x
    refine (lin_eq f.hom.hom x).trans ?_
    apply ULift.ext
    change x.down • (f.hom.hom ⟨1⟩).down = 0
    rw [h, smul_zero]
  · right
    apply (inducedFunctor _).map_injective
    rw [CategoryTheory.Functor.map_id]
    ext x
    refine (lin_eq f.hom.hom x).trans ?_
    apply ULift.ext
    change x.down • (f.hom.hom ⟨1⟩).down = x.down
    rw [h, smul_eq_mul, mul_one]

theorem id_ne_zero : (𝟙 X1.{v, u}) ≠ 0 := by
  intro h
  have h1 := congrArg (fun g : X1.{v, u} ⟶ X1.{v, u} => (g.hom.hom ⟨1⟩).down) h
  have h2 : (((𝟙 X1.{v, u}) : X1.{v, u} ⟶ X1.{v, u}).hom.hom ⟨1⟩).down = 1 := rfl
  have h3 : (((0 : X1.{v, u} ⟶ X1.{v, u})).hom.hom ⟨1⟩).down = 0 := by
    have := congrArg (fun g : Fo.{v} true ⟶ Fo.{v} true =>
        (ModuleCat.Hom.hom g (⟨1⟩ : ULift.{v} (ZMod 2))).down)
      ((inducedFunctor (fun X : ULift.{u} Bool => Fo.{v} X.down)).map_zero X1.{v, u} X1.{v, u})
    exact this
  change (((𝟙 X1.{v, u}) : X1.{v, u} ⟶ X1.{v, u}).hom.hom ⟨1⟩).down =
    (((0 : X1.{v, u} ⟶ X1.{v, u})).hom.hom ⟨1⟩).down at h1
  rw [h2, h3] at h1
  exact absurd h1 (by decide)

theorem dich {X Y : C.{v, u}} (f : X ⟶ Y) : f = 0 ∨ IsIso f := by
  rcases obj_cases X with rfl | rfl
  · exact Or.inl (isZero_Z0.eq_of_src _ _)
  rcases obj_cases Y with rfl | rfl
  · exact Or.inl (isZero_Z0.eq_of_tgt _ _)
  rcases endo_cases f with h | h
  · exact Or.inl h
  · subst h
    exact Or.inr inferInstance

instance : HasZeroObject C.{v, u} := isZero_Z0.hasZeroObject

theorem mono_of_isZero_src {A B : C.{v, u}} (hA : IsZero A) (g : A ⟶ B) : Mono g :=
  ⟨fun a b _ => hA.eq_of_tgt a b⟩

theorem epi_of_isZero_tgt {A B : C.{v, u}} (hB : IsZero B) (g : A ⟶ B) : Epi g :=
  ⟨fun a b _ => hB.eq_of_src a b⟩

theorem hasKernel_all {X Y : C.{v, u}} (f : X ⟶ Y) : HasKernel f := by
  rcases dich f with h | h
  · exact HasLimit.mk ⟨_, KernelFork.IsLimit.ofId f h⟩
  · exact HasLimit.mk ⟨_, KernelFork.IsLimit.ofMonoOfIsZero
      (KernelFork.ofι (0 : Z0 ⟶ X) (by simp)) inferInstance isZero_Z0⟩

theorem hasCokernel_all {X Y : C.{v, u}} (f : X ⟶ Y) : HasCokernel f := by
  rcases dich f with h | h
  · exact HasColimit.mk ⟨_, CokernelCofork.IsColimit.ofId f h⟩
  · exact HasColimit.mk ⟨_, CokernelCofork.IsColimit.ofEpiOfIsZero
      (CokernelCofork.ofπ (0 : Y ⟶ Z0) (by simp)) inferInstance isZero_Z0⟩

instance : HasKernels C.{v, u} := ⟨fun f => hasKernel_all f⟩
instance : HasCokernels C.{v, u} := ⟨fun f => hasCokernel_all f⟩

theorem palamodov : OMA.S_mo_272537.IsPalamodovSemiAbelian C.{v, u} := by
  intro A B f
  rcases dich (Abelian.coimageImageComparison f) with h | h
  · have hf : f = 0 := by
      rw [← Abelian.coimage_image_factorisation f, h]
      simp
    subst hf
    have h1 : IsZero (Abelian.coimage (0 : A ⟶ B)) := isZero_cokernel_of_epi _
    have h2 : IsZero (Abelian.image (0 : A ⟶ B)) := isZero_kernel_of_mono _
    exact ⟨mono_of_isZero_src h1 _, epi_of_isZero_tgt h2 _⟩
  · exact ⟨inferInstance, inferInstance⟩

theorem strongEpi_to_zero (f : X1.{v, u} ⟶ Z0.{v, u}) : StrongEpi f := by
  refine ⟨epi_of_isZero_tgt isZero_Z0 f, ?_⟩
  intro A B m hm
  constructor
  intro u w sq
  refine ⟨⟨{ l := 0, fac_left := ?_, fac_right := ?_ }⟩⟩
  · have hu : u ≫ m = 0 ≫ m := by
      rw [sq.w, isZero_Z0.eq_of_src w 0, comp_zero, zero_comp]
    rw [cancel_mono] at hu
    rw [comp_zero, hu]
  · exact isZero_Z0.eq_of_src _ _

theorem no_pullback (f : X1.{v, u} ⟶ Z0.{v, u}) : ¬ HasPullback f f := by
  intro hP
  have w : (𝟙 X1) ≫ f = (0 : X1.{v, u} ⟶ X1) ≫ f := isZero_Z0.eq_of_tgt _ _
  have w' : (0 : X1.{v, u} ⟶ X1) ≫ f = (𝟙 X1) ≫ f := isZero_Z0.eq_of_tgt _ _
  let l1 := pullback.lift (𝟙 X1) (0 : X1.{v, u} ⟶ X1) w
  let l2 := pullback.lift (0 : X1.{v, u} ⟶ X1) (𝟙 X1) w'
  have a1 : l1 ≫ pullback.fst f f = 𝟙 X1 := pullback.lift_fst _ _ _
  have b1 : l1 ≫ pullback.snd f f = 0 := pullback.lift_snd _ _ _
  have a2 : l2 ≫ pullback.fst f f = 0 := pullback.lift_fst _ _ _
  have b2 : l2 ≫ pullback.snd f f = 𝟙 X1 := pullback.lift_snd _ _ _
  rcases dich l1 with h1 | h1
  · rw [h1, zero_comp] at a1
    exact id_ne_zero a1.symm
  rcases dich l2 with h2 | h2
  · rw [h2, zero_comp] at b2
    exact id_ne_zero b2.symm
  have hs : pullback.snd f f = 0 := by
    rw [← cancel_epi l1, b1, comp_zero]
  rw [hs, comp_zero] at b2
  exact id_ne_zero b2.symm

end OMA.P_mo_272537

open CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272537.main) := by
  intro h
  exact OMA.P_mo_272537.no_pullback (0 : OMA.P_mo_272537.X1 ⟶ OMA.P_mo_272537.Z0)
    (h _ OMA.P_mo_272537.palamodov (0 : OMA.P_mo_272537.X1 ⟶ OMA.P_mo_272537.Z0)
      (0 : OMA.P_mo_272537.X1 ⟶ OMA.P_mo_272537.Z0) (OMA.P_mo_272537.strongEpi_to_zero _))
