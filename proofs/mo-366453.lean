import OMAStatements.S_mo_366453
import Mathlib

namespace OMA.D366453

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits

universe u v

abbrev Rg := ULift.{u} ℤ

theorem smulZ (r : Rg.{u}) (x : ULift.{v} ℤ) : r • x = ⟨r.down * x.down⟩ := rfl

theorem smul2 (r : Rg.{u}) (x : ULift.{v} (ZMod 2)) : r • x = ⟨(r.down : ZMod 2) * x.down⟩ := by
  apply ULift.ext
  change r.down • x.down = _
  simp [zsmul_eq_mul]

def twoL : ULift.{v} ℤ →ₗ[Rg.{u}] ULift.{v} ℤ where
  toFun x := ⟨2 * x.down⟩
  map_add' x y := by apply ULift.ext; simp; ring
  map_smul' r x := by apply ULift.ext; simp; ring

def projL : ULift.{v} ℤ →ₗ[Rg.{u}] ULift.{v} (ZMod 2) where
  toFun x := ⟨(x.down : ZMod 2)⟩
  map_add' x y := by apply ULift.ext; simp
  map_smul' r x := by apply ULift.ext; simp

abbrev MZ : ModuleCat.{v} Rg.{u} := ModuleCat.of Rg.{u} (ULift.{v} ℤ)
abbrev M2 : ModuleCat.{v} Rg.{u} := ModuleCat.of Rg.{u} (ULift.{v} (ZMod 2))

noncomputable def S0 : ShortComplex (ModuleCat.{v} Rg.{u}) :=
  ShortComplex.mk (X₁ := MZ) (X₂ := MZ) (X₃ := M2) (ModuleCat.ofHom twoL) (ModuleCat.ofHom projL) (by
    ext x
    change (((2 * x.down : ℤ)) : ZMod 2) = 0
    rw [Int.cast_mul]
    have : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [this, zero_mul])

theorem hS0 : S0.{u, v}.ShortExact := by
  have hm : Mono S0.{u, v}.f := (ModuleCat.mono_iff_injective _).2 (by
    intro x y h
    have := congrArg ULift.down h
    apply ULift.ext
    change 2 * x.down = 2 * y.down at this
    omega)
  have he : Epi S0.{u, v}.g := (ModuleCat.epi_iff_surjective _).2 (by
    intro y
    refine ⟨⟨(y.down.val : ℤ)⟩, ?_⟩
    apply ULift.ext
    change ((y.down.val : ℤ) : ZMod 2) = y.down
    simp)
  refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).2 ?_) hm he
  intro x hx
  have h2 : ((x.down : ℤ) : ZMod 2) = 0 := congrArg ULift.down hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨⟨c⟩, ?_⟩
  apply ULift.ext
  change 2 * c = x.down
  push_cast at hc
  omega

theorem homZero (φ : M2.{u, v} ⟶ MZ.{u, v}) : φ = 0 := by
  ext x
  have h1 : (2 : Rg.{u}) • x = 0 := by
    rw [smul2]
    apply ULift.ext
    change ((2 : ℤ) : ZMod 2) * x.down = 0
    have : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [this, zero_mul]
  have h2 := φ.hom.map_smul (2 : Rg.{u}) x
  rw [h1, map_zero, smulZ] at h2
  have h3 := congrArg ULift.down h2
  change (0 : ℤ) = (2 : ℤ) * (φ.hom x).down at h3
  change (φ.hom x).down = 0
  omega

end OMA.D366453

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits ZeroObject OMA.D366453 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366453.main) := by
  intro hmain
  letI := HasDerivedCategory.standard (ModuleCat Rg)
  have H := hmain Rg
  dsimp only at H
  let S := S0.map (HomologicalComplex.single (ModuleCat Rg) (ComplexShape.up ℤ) 0)
  have hS : S.ShortExact := hS0.map_of_exact _
  let desc := CochainComplex.mappingCone.descShortComplex S
  have hq : QuasiIso desc := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  let Q := (DerivedCategory.Q : CochainComplex (ModuleCat Rg) ℤ ⥤ _)
  have hiso : IsIso (Q.map desc) := by
    show IsIso (DerivedCategory.Q.map desc)
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact hq
  have hZ : IsZero (Q.obj 0) := Q.map_isZero (isZero_zero _)
  have hZX : ∀ n : ℤ, IsZero ((0 : CochainComplex (ModuleCat Rg) ℤ).X n) := fun n =>
    (HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)
  let b' : Q.obj S.X₃ ⟶ Q.obj (CochainComplex.mappingCone S.f) := inv (Q.map desc)
  obtain ⟨k, hk⟩ := H 0 0 0 0 S.X₃ (CochainComplex.mappingCone S.f) 0 0 0 0 b' 0 (𝟙 _) 0 0
    (by
      refine isomorphic_distinguished _ (contractible_distinguished (Q.obj 0)) _ ?_
      exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (hZ.iso (isZero_zero _))
        (hZ.eq_of_src _ _) (hZ.eq_of_src _ _) (hZ.eq_of_src _ _))
    (by
      refine isomorphic_distinguished _ (contractible_distinguished₁ (Q.obj S.X₃)) _ ?_
      exact Triangle.isoMk _ _ (hZ.iso (isZero_zero _)) (Iso.refl _) (@asIso _ _ _ _ _ hiso)
        (hZ.eq_of_src _ _) (by change inv (Q.map desc) ≫ Q.map desc = 𝟙 _ ≫ 𝟙 _; rw [IsIso.inv_hom_id, Category.comp_id])
        (((shiftFunctor _ (1 : ℤ)).map_isZero (isZero_zero _)).eq_of_tgt _ _))
    (hZ.eq_of_src _ _) (hZ.eq_of_src _ _) (hZ.eq_of_src _ _) inferInstance
  have hz : ∀ ψ : ((HomologicalComplex.single (ModuleCat Rg) (ComplexShape.up ℤ) 0).obj
      M2.{u_1, u_2}).X 0 ⟶ ((HomologicalComplex.single (ModuleCat Rg) (ComplexShape.up ℤ) 0).obj
      MZ.{u_1, u_2}).X 0, ψ = 0 := by
    intro ψ
    let e1 := HomologicalComplex.singleObjXSelf (V := ModuleCat Rg) (ComplexShape.up ℤ) 0 M2.{u_1, u_2}
    let e2 := HomologicalComplex.singleObjXSelf (V := ModuleCat Rg) (ComplexShape.up ℤ) 0 MZ.{u_1, u_2}
    have h1 : ψ = e1.hom ≫ (e1.inv ≫ ψ ≫ e2.hom) ≫ e2.inv := by
      rw [Category.assoc, Category.assoc, e2.hom_inv_id, Category.comp_id, e1.hom_inv_id_assoc]
    rw [h1, homZero (e1.inv ≫ ψ ≫ e2.hom)]
    simp only [zero_comp, comp_zero]
  have hk0 : k.f 0 = 0 := by
    apply CochainComplex.mappingCone.ext_from _ 1 0 (by norm_num)
    · exact (hZX 1).eq_of_src _ _
    · apply CochainComplex.mappingCone.ext_to _ 0 1 (by norm_num)
      · exact (hZX 1).eq_of_tgt _ _
      · apply CochainComplex.mappingCone.ext_to _ 0 1 (by norm_num)
        · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by norm_num)).eq_of_tgt _ _
        · simp only [Category.assoc, zero_comp]
          exact hz _
  have hzero : HomologicalComplex.homologyMap k 0 = 0 := by
    rw [← cancel_epi (HomologicalComplex.homologyπ _ 0), HomologicalComplex.homologyπ_naturality,
      comp_zero]
    have h0 : HomologicalComplex.cyclesMap k 0 = 0 := by
      rw [← cancel_mono (HomologicalComplex.iCycles _ 0), HomologicalComplex.cyclesMap_i, hk0,
        comp_zero, zero_comp]
    rw [h0, zero_comp]
  have hI : IsIso (HomologicalComplex.homologyMap k 0) := by
    have := hk
    infer_instance
  rw [hzero] at hI
  have hH : IsZero ((CochainComplex.mappingCone
      (0 : (0 : CochainComplex (ModuleCat Rg) ℤ) ⟶ S.X₃)).homology 0) :=
    IsZero.of_mono_zero _ ((CochainComplex.mappingCone (0 : (0 : CochainComplex (ModuleCat Rg) ℤ) ⟶
      CochainComplex.mappingCone S.f)).homology 0)
  have hKX : ∀ i : ℤ, i ≠ 0 → IsZero ((CochainComplex.mappingCone
      (0 : (0 : CochainComplex (ModuleCat Rg) ℤ) ⟶ S.X₃)).X i) := fun i hi =>
    (CochainComplex.mappingCone.isZero_X_iff _ i).2
      ⟨hZX _, HomologicalComplex.isZero_single_obj_X _ _ _ _ hi⟩
  have hex := (HomologicalComplex.exactAt_iff_isZero_homology _ 0).2 hH
  have hX0 := hex.isZero_X₂ ((hKX _ (by simp)).eq_of_src _ _) ((hKX _ (by simp)).eq_of_tgt _ _)
  have hB := ((CochainComplex.mappingCone.isZero_X_iff
    (0 : (0 : CochainComplex (ModuleCat Rg) ℤ) ⟶ S.X₃) 0).1 hX0).2
  have hM := hB.of_iso (HomologicalComplex.singleObjXSelf (V := ModuleCat Rg) (ComplexShape.up ℤ)
    0 M2.{u_1, u_2}).symm
  rw [ModuleCat.isZero_iff_subsingleton] at hM
  have := congrArg (fun x : ULift (ZMod 2) => x.down) (Subsingleton.elim (⟨0⟩ : ULift (ZMod 2)) ⟨1⟩)
  exact absurd this (by decide)
