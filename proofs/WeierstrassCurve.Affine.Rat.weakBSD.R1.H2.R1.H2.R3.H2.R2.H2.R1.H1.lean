import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
Restriction from rational Sha to Gaussian Sha for `y² = x³ + z x`, with kernel killed by 2.
-/

namespace OMA.GaussianShaRes

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2
open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve WeierstrassCurve.Affine
open NumberField IsDedekindDomain

universe u

section HomologyBridge

variable {k : Type u} [Ring k] [TopologicalSpace k]

noncomputable def topLHD (S : ShortComplex (TopModuleCat.{u} k)) : S.LeftHomologyData :=
  ⟨_, _, _, _, _, TopModuleCat.isLimitKer S.g, by simp, TopModuleCat.isColimitCoker _⟩

noncomputable def topHomologyIso (S : ShortComplex (TopModuleCat.{u} k)) :
    S.homology ≅ (topLHD S).H :=
  (topLHD S).homologyIso

lemma topLHD_f'_val (S : ShortComplex (TopModuleCat.{u} k)) (u : S.X₁) :
    ((topLHD S).f'.hom u).val = S.f.hom u := by
  have h := ConcreteCategory.congr_hom (topLHD S).f'_i u
  exact h

lemma topHomology_map_mkQ {S₁ S₂ : ShortComplex (TopModuleCat.{u} k)} (φ : S₁ ⟶ S₂)
    (z : S₁.X₂) (hz : S₁.g.hom z = 0) :
    (topHomologyIso S₂).hom.hom
      ((ShortComplex.homologyMap φ).hom
        ((topHomologyIso S₁).inv.hom (Submodule.mkQ (topLHD S₁).f'.hom.range ⟨z, hz⟩))) =
      Submodule.mkQ (topLHD S₂).f'.hom.range
        ⟨φ.τ₂.hom z, by
          show S₂.g.hom (φ.τ₂.hom z) = 0
          have h := ConcreteCategory.congr_hom φ.comm₂₃ z
          change S₂.g.hom (φ.τ₂.hom z) = φ.τ₃.hom (S₁.g.hom z) at h
          rw [h, hz, map_zero]⟩ := by
  let D₁ := topLHD S₁
  let D₂ := topLHD S₂
  have hz2 : S₂.g.hom (φ.τ₂.hom z) = 0 := by
    have h := ConcreteCategory.congr_hom φ.comm₂₃ z
    change S₂.g.hom (φ.τ₂.hom z) = φ.τ₃.hom (S₁.g.hom z) at h
    rw [h, hz, map_zero]
  have h1 : (Submodule.mkQ D₁.f'.hom.range ⟨z, hz⟩ : D₁.H) = D₁.π.hom ⟨z, hz⟩ := rfl
  have h2 : (Submodule.mkQ D₂.f'.hom.range ⟨φ.τ₂.hom z, hz2⟩ : D₂.H) = D₂.π.hom ⟨φ.τ₂.hom z, hz2⟩ := rfl
  rw [h1, h2]
  have hπ1 : CategoryStruct.comp D₁.π (topHomologyIso S₁).inv =
      CategoryStruct.comp D₁.cyclesIso.inv S₁.homologyπ := by
    change CategoryStruct.comp D₁.π (CategoryStruct.comp D₁.leftHomologyIso.inv S₁.leftHomologyIso.hom) = _
    rw [ShortComplex.LeftHomologyData.π_comp_leftHomologyIso_inv_assoc, ShortComplex.homologyπ]
  have hπ2 : CategoryStruct.comp S₂.homologyπ (topHomologyIso S₂).hom =
      CategoryStruct.comp D₂.cyclesIso.hom D₂.π := by
    change CategoryStruct.comp S₂.homologyπ (CategoryStruct.comp S₂.leftHomologyIso.inv D₂.leftHomologyIso.hom) = _
    rw [ShortComplex.homologyπ_comp_leftHomologyIso_inv_assoc,
      ShortComplex.LeftHomologyData.leftHomologyπ_comp_leftHomologyIso_hom]
  have hcomp : CategoryStruct.comp D₁.π
        (CategoryStruct.comp (topHomologyIso S₁).inv
          (CategoryStruct.comp (ShortComplex.homologyMap φ) (topHomologyIso S₂).hom)) =
      CategoryStruct.comp
        (CategoryStruct.comp D₁.cyclesIso.inv
          (CategoryStruct.comp (ShortComplex.cyclesMap φ) D₂.cyclesIso.hom))
        D₂.π := by
    rw [reassoc_of% hπ1, ShortComplex.homologyπ_naturality_assoc, hπ2, Category.assoc, Category.assoc]
  have hval := ConcreteCategory.congr_hom hcomp ⟨z, hz⟩
  change (topHomologyIso S₂).hom.hom
      ((ShortComplex.homologyMap φ).hom
        ((topHomologyIso S₁).inv.hom (D₁.π.hom ⟨z, hz⟩))) =
      D₂.π.hom ((CategoryStruct.comp D₁.cyclesIso.inv
        (CategoryStruct.comp (ShortComplex.cyclesMap φ) D₂.cyclesIso.hom)).hom ⟨z, hz⟩) at hval
  rw [hval]
  congr 1
  apply Subtype.ext
  have hi : CategoryStruct.comp
        (CategoryStruct.comp D₁.cyclesIso.inv
          (CategoryStruct.comp (ShortComplex.cyclesMap φ) D₂.cyclesIso.hom))
        D₂.i =
      CategoryStruct.comp D₁.i φ.τ₂ := by
    rw [Category.assoc, Category.assoc, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
      ShortComplex.cyclesMap_i, ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles_assoc]
  have hiv := ConcreteCategory.congr_hom hi ⟨z, hz⟩
  exact hiv

lemma topHomology_mkQ_eq_zero_iff (S : ShortComplex (TopModuleCat.{u} k))
    (z : S.X₂) (hz : S.g.hom z = 0) :
    Submodule.mkQ (topLHD S).f'.hom.range ⟨z, hz⟩ = 0 ↔ ∃ u : S.X₁, S.f.hom u = z := by
  have hker : Submodule.mkQ (topLHD S).f'.hom.range ⟨z, hz⟩ = 0 ↔
      (⟨z, hz⟩ : (topLHD S).K) ∈ (topLHD S).f'.hom.range :=
    Submodule.Quotient.mk_eq_zero (topLHD S).f'.hom.range
  rw [hker]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, by rw [← topLHD_f'_val S u]; exact congrArg Subtype.val hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, Subtype.ext ((topLHD_f'_val S u).trans hu)⟩

lemma up_prev_one : (ComplexShape.up ℕ).prev 1 = 0 :=
  (ComplexShape.up ℕ).prev_eq' (by simp : (ComplexShape.up ℕ).Rel 0 1)

lemma up_next_one : (ComplexShape.up ℕ).next 1 = 2 :=
  (ComplexShape.up ℕ).next_eq' (by simp : (ComplexShape.up ℕ).Rel 1 2)

noncomputable def h1Iso (K : CochainComplex (TopModuleCat.{u} k) ℕ) :
    K.homology 1 ≅ (topLHD (K.sc' 0 1 2)).H :=
  K.homologyIsoSc' 0 1 2 up_prev_one up_next_one ≪≫ topHomologyIso (K.sc' 0 1 2)

lemma h1Iso_map_mkQ {K₁ K₂ : CochainComplex (TopModuleCat.{u} k) ℕ} (F : K₁ ⟶ K₂)
    (z : K₁.X 1) (hz : (K₁.d 1 2).hom z = 0) :
    (h1Iso K₂).hom.hom
      ((HomologicalComplex.homologyMap F 1).hom
        ((h1Iso K₁).inv.hom (Submodule.mkQ (topLHD (K₁.sc' 0 1 2)).f'.hom.range ⟨z, hz⟩))) =
      Submodule.mkQ (topLHD (K₂.sc' 0 1 2)).f'.hom.range
        ⟨(F.f 1).hom z, by
          show (K₂.d 1 2).hom ((F.f 1).hom z) = 0
          have h := ConcreteCategory.congr_hom (F.comm 1 2) z
          change (K₂.d 1 2).hom ((F.f 1).hom z) = (F.f 2).hom ((K₁.d 1 2).hom z) at h
          rw [h, hz, map_zero]⟩ := by
  let φ : K₁.sc' 0 1 2 ⟶ K₂.sc' 0 1 2 :=
    (HomologicalComplex.shortComplexFunctor' (TopModuleCat.{u} k) (ComplexShape.up ℕ) 0 1 2).map F
  have hnat : CategoryStruct.comp (K₁.homologyIsoSc' 0 1 2 up_prev_one up_next_one).inv
        (CategoryStruct.comp (HomologicalComplex.homologyMap F 1)
          (K₂.homologyIsoSc' 0 1 2 up_prev_one up_next_one).hom) = ShortComplex.homologyMap φ := by
    rw [Iso.inv_comp_eq]
    change CategoryStruct.comp
        (ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor (TopModuleCat.{u} k) (ComplexShape.up ℕ) 1).map F))
        (ShortComplex.homologyMap (K₂.isoSc' 0 1 2 up_prev_one up_next_one).hom) =
      CategoryStruct.comp (ShortComplex.homologyMap (K₁.isoSc' 0 1 2 up_prev_one up_next_one).hom)
        (ShortComplex.homologyMap φ)
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    ext <;> simp [φ, HomologicalComplex.isoSc']
  have hcomp : CategoryStruct.comp (h1Iso K₁).inv
        (CategoryStruct.comp (HomologicalComplex.homologyMap F 1) (h1Iso K₂).hom) =
      CategoryStruct.comp (topHomologyIso (K₁.sc' 0 1 2)).inv
        (CategoryStruct.comp (ShortComplex.homologyMap φ) (topHomologyIso (K₂.sc' 0 1 2)).hom) := by
    dsimp [h1Iso]
    rw [Category.assoc, reassoc_of% hnat]
  have hv := ConcreteCategory.congr_hom hcomp
    (Submodule.mkQ (topLHD (K₁.sc' 0 1 2)).f'.hom.range ⟨z, hz⟩ : (topLHD (K₁.sc' 0 1 2)).H)
  change (h1Iso K₂).hom.hom
      ((HomologicalComplex.homologyMap F 1).hom
        ((h1Iso K₁).inv.hom (Submodule.mkQ (topLHD (K₁.sc' 0 1 2)).f'.hom.range ⟨z, hz⟩))) =
    (topHomologyIso (K₂.sc' 0 1 2)).hom.hom
      ((ShortComplex.homologyMap φ).hom
        ((topHomologyIso (K₁.sc' 0 1 2)).inv.hom
          (Submodule.mkQ (topLHD (K₁.sc' 0 1 2)).f'.hom.range ⟨z, hz⟩))) at hv
  rw [hv]
  exact topHomology_map_mkQ φ z hz

lemma h1_map_eq_id_of_coboundary {K : CochainComplex (TopModuleCat.{u} k) ℕ} (F : K ⟶ K)
    (hcob : ∀ (z : K.X 1), (K.d 1 2).hom z = 0 → ∃ u : K.X 0, (K.d 0 1).hom u = (F.f 1).hom z - z) :
    HomologicalComplex.homologyMap F 1 = 𝟙 (K.homology 1) := by
  let S := K.sc' 0 1 2
  suffices h : CategoryStruct.comp (h1Iso K).inv
        (CategoryStruct.comp (HomologicalComplex.homologyMap F 1) (h1Iso K).hom) =
      𝟙 (topLHD S).H by
    calc HomologicalComplex.homologyMap F 1
        = CategoryStruct.comp (h1Iso K).hom
            (CategoryStruct.comp
              (CategoryStruct.comp (h1Iso K).inv
                (CategoryStruct.comp (HomologicalComplex.homologyMap F 1) (h1Iso K).hom))
              (h1Iso K).inv) := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
      _ = CategoryStruct.comp (h1Iso K).hom (CategoryStruct.comp (𝟙 _) (h1Iso K).inv) := by rw [h]
      _ = 𝟙 (K.homology 1) := by simp
  ext q
  obtain ⟨⟨σ, hσ⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  change K.X 1 at σ
  change (K.d 1 2).hom σ = 0 at hσ
  let σS : S.X₂ := σ
  let fσ : S.X₂ := (F.f 1).hom σ
  have hfσ : S.g.hom fσ = 0 := by
    change (K.d 1 2).hom ((F.f 1).hom σ) = 0
    have hc := ConcreteCategory.congr_hom (F.comm 1 2) σ
    change (K.d 1 2).hom ((F.f 1).hom σ) = (F.f 2).hom ((K.d 1 2).hom σ) at hc
    exact hc.trans (by rw [hσ, map_zero])
  let kσ : (topLHD S).K := ⟨σS, hσ⟩
  let kfσ : (topLHD S).K := ⟨fσ, hfσ⟩
  have hdiff_ker : S.g.hom (fσ - σS) = 0 := by
    rw [map_sub, hfσ, show S.g.hom σS = 0 from hσ, sub_self]
  let kdiff : (topLHD S).K := ⟨fσ - σS, hdiff_ker⟩
  change (h1Iso K).hom.hom
      ((HomologicalComplex.homologyMap F 1).hom
        ((h1Iso K).inv.hom (Submodule.mkQ (topLHD S).f'.hom.range kσ))) =
      Submodule.mkQ (topLHD S).f'.hom.range kσ
  refine (h1Iso_map_mkQ F σ hσ).trans (eq_of_sub_eq_zero ?_)
  have hsub : Submodule.mkQ (topLHD S).f'.hom.range kfσ -
      Submodule.mkQ (topLHD S).f'.hom.range kσ =
      Submodule.mkQ (topLHD S).f'.hom.range kdiff :=
    (map_sub (Submodule.mkQ (topLHD S).f'.hom.range) kfσ kσ).symm.trans
      (congrArg (Submodule.mkQ (topLHD S).f'.hom.range) (Subtype.ext rfl))
  exact hsub.trans ((topHomology_mkQ_eq_zero_iff S (fσ - σS) hdiff_ker).mpr (hcob σ hσ))

lemma h1_nsmul_eq_zero_of_coboundary {K₁ K₂ : CochainComplex (TopModuleCat.{u} k) ℕ} (F : K₁ ⟶ K₂)
    (n : ℕ) {x : K₁.homology 1} (hx : (HomologicalComplex.homologyMap F 1).hom x = 0)
    (hcob : ∀ (z : K₁.X 1), (K₁.d 1 2).hom z = 0 →
      (∃ u : K₂.X 0, (K₂.d 0 1).hom u = (F.f 1).hom z) →
      ∃ v w : K₁.X 0, (K₁.d 0 1).hom w = n • (z - (K₁.d 0 1).hom v)) :
    n • x = 0 := by
  let S₁ := K₁.sc' 0 1 2
  let S₂ := K₂.sc' 0 1 2
  obtain ⟨⟨σ, hσ⟩, hq⟩ := Submodule.mkQ_surjective (topLHD S₁).f'.hom.range ((h1Iso K₁).hom.hom x)
  change K₁.X 1 at σ
  change (K₁.d 1 2).hom σ = 0 at hσ
  have hx_eq : x = (h1Iso K₁).inv.hom (Submodule.mkQ (topLHD S₁).f'.hom.range ⟨σ, hσ⟩) := by
    rw [hq]
    exact (ConcreteCategory.congr_hom (h1Iso K₁).hom_inv_id x).symm
  have hres0 : Submodule.mkQ (topLHD S₂).f'.hom.range ⟨(F.f 1).hom σ, by
      show (K₂.d 1 2).hom ((F.f 1).hom σ) = 0
      have h := ConcreteCategory.congr_hom (F.comm 1 2) σ
      change (K₂.d 1 2).hom ((F.f 1).hom σ) = (F.f 2).hom ((K₁.d 1 2).hom σ) at h
      exact h.trans ((congrArg (F.f 2).hom hσ).trans (map_zero _))⟩ = 0 := by
    rw [← h1Iso_map_mkQ F σ hσ, ← hx_eq, hx, (h1Iso K₂).hom.hom.map_zero]; rfl
  have hu : ∃ u : K₂.X 0, (K₂.d 0 1).hom u = (F.f 1).hom σ :=
    (topHomology_mkQ_eq_zero_iff S₂ _ _).mp hres0
  obtain ⟨v, w, hw⟩ := hcob σ hσ hu
  let vS : S₁.X₁ := v
  let σ' : S₁.X₂ := σ - (K₁.d 0 1).hom v
  have hσ' : S₁.g.hom σ' = 0 := by
    change (K₁.d 1 2).hom (σ - (K₁.d 0 1).hom v) = 0
    rw [map_sub, hσ]
    have hd : (K₁.d 1 2).hom ((K₁.d 0 1).hom v) = 0 := by
      change (CategoryStruct.comp (K₁.d 0 1) (K₁.d 1 2)).hom v = 0
      rw [HomologicalComplex.d_comp_d]; rfl
    rw [hd, sub_self]
  let kσ : (topLHD S₁).K := ⟨σ, hσ⟩
  let kσ' : (topLHD S₁).K := ⟨σ', hσ'⟩
  have hkv_ker : S₁.g.hom (-(S₁.f.hom vS)) = 0 := by
    change (K₁.d 1 2).hom (-((K₁.d 0 1).hom v)) = 0
    rw [map_neg]
    have hd : (K₁.d 1 2).hom ((K₁.d 0 1).hom v) = 0 := by
      change (CategoryStruct.comp (K₁.d 0 1) (K₁.d 1 2)).hom v = 0
      rw [HomologicalComplex.d_comp_d]; rfl
    rw [hd, neg_zero]
  let kv : (topLHD S₁).K := ⟨-(S₁.f.hom vS), hkv_ker⟩
  have h_eq_x : Submodule.mkQ (topLHD S₁).f'.hom.range kσ' = (h1Iso K₁).hom.hom x := by
    apply eq_of_sub_eq_zero
    rw [← hq]
    have hsub : Submodule.mkQ (topLHD S₁).f'.hom.range kσ' -
        Submodule.mkQ (topLHD S₁).f'.hom.range kσ =
        Submodule.mkQ (topLHD S₁).f'.hom.range kv :=
      (map_sub (Submodule.mkQ (topLHD S₁).f'.hom.range) kσ' kσ).symm.trans
        (congrArg (Submodule.mkQ (topLHD S₁).f'.hom.range)
          (Subtype.ext (by change (σ - (K₁.d 0 1).hom v) - σ = -((K₁.d 0 1).hom v); abel)))
    exact hsub.trans ((topHomology_mkQ_eq_zero_iff S₁ (-(S₁.f.hom vS)) hkv_ker).mpr ⟨-vS, map_neg S₁.f.hom vS⟩)
  have hn_zero : (h1Iso K₁).hom.hom (n • x) = 0 := by
    have hn_ker : S₁.g.hom (n • σ') = 0 := by rw [map_nsmul, hσ', smul_zero]
    have hnv : n • kσ' = ⟨n • σ', hn_ker⟩ := Subtype.ext rfl
    have h1 : n • Submodule.mkQ (topLHD S₁).f'.hom.range kσ' =
        Submodule.mkQ (topLHD S₁).f'.hom.range (n • kσ') :=
      (map_nsmul (Submodule.mkQ (topLHD S₁).f'.hom.range) n kσ').symm
    have h2 : Submodule.mkQ (topLHD S₁).f'.hom.range (n • kσ') = 0 := by
      rw [hnv]
      exact (topHomology_mkQ_eq_zero_iff S₁ (n • σ') hn_ker).mpr ⟨w, hw⟩
    exact (map_nsmul (h1Iso K₁).hom.hom n x).trans
      ((congrArg (n • ·) h_eq_x.symm).trans (h1.trans h2))
  have hinv := congrArg (h1Iso K₁).inv.hom hn_zero
  rw [(h1Iso K₁).inv.hom.map_zero] at hinv
  exact (ConcreteCategory.congr_hom (h1Iso K₁).hom_inv_id (n • x)).symm.trans hinv

end HomologyBridge

section H1Cocycles

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

lemma cocycle_d1_apply (X : TopRep k G) (u : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom u).val x y = u.val y - u.val x := by
  rw [TopRep.homogeneousCochains.d_apply]
  rfl

lemma cocycle_d2_apply (X : TopRep k G) (σ : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom σ).val x y z =
      σ.val y z - σ.val x z + σ.val x y := by
  rw [TopRep.homogeneousCochains.d_apply]
  show σ.val y z - (σ.val x z - σ.val x y) = _
  abel

lemma invar0_apply (X : TopRep k G) (u : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (u.val (g⁻¹ * x)) = u.val x :=
  congrFun (congrArg DFunLike.coe (u.property g)) x

lemma invar0_eq_mul_one (X : TopRep k G) (u : (homogeneousCochains X).X 0) (g : G) :
    u.val g = X.ρ g (u.val 1) := by
  have h := invar0_apply X u g g
  simpa using h.symm

lemma invar1_apply (X : TopRep k G) (σ : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (σ.val (g⁻¹ * x) (g⁻¹ * y)) = σ.val x y :=
  congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe (σ.property g)) x)) y

lemma invar1_mul (X : TopRep k G) (σ : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (σ.val x y) = σ.val (g * x) (g * y) := by
  have h := invar1_apply X σ g (g * x) (g * y)
  simpa using h

lemma cocycle1_add (X : TopRep k G) (σ : (homogeneousCochains X).X 1)
    (hσ : ((homogeneousCochains X).d 1 2).hom σ = 0) (x y z : G) :
    σ.val x z = σ.val x y + σ.val y z := by
  have h := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
    (congrFun (congrArg DFunLike.coe (congrArg Subtype.val hσ)) x)) y)) z
  rw [cocycle_d2_apply] at h
  change σ.val y z - σ.val x z + σ.val x y = 0 at h
  calc σ.val x z = σ.val x z + (σ.val y z - σ.val x z + σ.val x y) := by rw [h, add_zero]
    _ = σ.val x y + σ.val y z := by abel

lemma cochainsMap_f1_apply {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : res φ.toMonoidHom X ⟶ Y) (σ : (homogeneousCochains X).X 1) (x y : H) :
    (((cochainsMap φ f).f 1).hom σ).val x y = f.hom (σ.val (φ x) (φ y)) :=
  rfl

/-- Build a G-invariant 0-cochain `g ↦ X.ρ g m` given continuity of the orbit map. -/
def orbitCochain (X : TopRep k G) (m : X) (hcont : Continuous fun g : G => X.ρ g m) :
    (homogeneousCochains X).X 0 :=
  ⟨⟨fun g => X.ρ g m, hcont⟩, fun g => by
    ext x
    change X.ρ g (X.ρ (g⁻¹ * x) m) = X.ρ x m
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      mul_inv_cancel_left]⟩

lemma orbitCochain_d (X : TopRep k G) (m : X) (hcont : Continuous fun g : G => X.ρ g m) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom (orbitCochain X m hcont)).val x y =
      X.ρ y m - X.ρ x m := by
  rw [cocycle_d1_apply]
  rfl

/-- Inner automorphism `g ↦ γ⁻¹ * g * γ` as a continuous group homomorphism. -/
def conjHom (γ : G) : G →ₜ* G where
  toFun g := γ⁻¹ * g * γ
  map_one' := by simp
  map_mul' a b := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

/-- The intertwining isomorphism `res (conjHom γ) X ⟶ X` given by `m ↦ X.ρ γ m`. -/
def conjRepHom (X : TopRep k G) (γ : G) : res (conjHom γ).toMonoidHom X ⟶ X :=
  TopRep.ofHom {
    toContinuousLinearMap := X.ρ γ
    isIntertwining' := fun g => by
      ext m
      change X.ρ γ (X.ρ (γ⁻¹ * g * γ) m) = X.ρ g (X.ρ γ m)
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
      congr 2
      group }

set_option maxHeartbeats 600000 in
/-- Conjugation acts trivially on `H¹(G, X)` whenever `X` has continuous orbits. -/
theorem map_conj_eq_id (X : TopRep.{u} k G) (horb : ∀ m : X, Continuous fun g : G => X.ρ g m)
    (γ : G) :
    ContinuousCohomology.map (conjHom γ) (conjRepHom X γ) 1 = 𝟙 (continuousCohomology 1 X) := by
  dsimp only [ContinuousCohomology.map, continuousCohomology]
  refine h1_map_eq_id_of_coboundary (K := homogeneousCochains X)
    (cochainsMap (conjHom γ) (conjRepHom X γ)) fun σ hσ => ?_
  refine ⟨orbitCochain X (σ.val 1 γ) (horb _), ?_⟩
  apply Subtype.ext
  ext x y
  change (((homogeneousCochains X).d 0 1).hom (orbitCochain X (σ.val 1 γ) (horb _))).val x y =
    (((cochainsMap (conjHom γ) (conjRepHom X γ)).f 1).hom σ).val x y - σ.val x y
  rw [orbitCochain_d, cochainsMap_f1_apply]
  change X.ρ y (σ.val 1 γ) - X.ρ x (σ.val 1 γ) =
    X.ρ γ (σ.val (γ⁻¹ * x * γ) (γ⁻¹ * y * γ)) - σ.val x y
  have h1 : X.ρ γ (σ.val (γ⁻¹ * x * γ) (γ⁻¹ * y * γ)) = σ.val (x * γ) (y * γ) := by
    rw [invar1_mul]
    congr 1 <;> group
  have h2 : X.ρ y (σ.val 1 γ) = σ.val y (y * γ) := by simpa using invar1_mul X σ y 1 γ
  have h3 : X.ρ x (σ.val 1 γ) = σ.val x (x * γ) := by simpa using invar1_mul X σ x 1 γ
  rw [h1, h2, h3]
  have hc1 : σ.val x (y * γ) = σ.val x y + σ.val y (y * γ) := cocycle1_add X σ hσ x y (y * γ)
  have hc2 : σ.val x (y * γ) = σ.val x (x * γ) + σ.val (x * γ) (y * γ) :=
    cocycle1_add X σ hσ x (x * γ) (y * γ)
  have hsum : σ.val x y + σ.val y (y * γ) = σ.val x (x * γ) + σ.val (x * γ) (y * γ) :=
    hc1.symm.trans hc2
  calc σ.val y (y * γ) - σ.val x (x * γ)
      = (σ.val x y + σ.val y (y * γ)) - σ.val x (x * γ) - σ.val x y := by abel
    _ = (σ.val x (x * γ) + σ.val (x * γ) (y * γ)) - σ.val x (x * γ) - σ.val x y := by rw [hsum]
    _ = σ.val (x * γ) (y * γ) - σ.val x y := by abel

set_option maxHeartbeats 600000 in
/-- If `ψ₁ = (conjHom γ).comp ψ₂`, then `ψ₁` and `ψ₂` have the same kernel on `H¹(G, X)`. -/
theorem map_eq_zero_of_conj {X : TopRep.{u} k G} (horb : ∀ m : X, Continuous fun g : G => X.ρ g m)
    (ψ₁ ψ₂ : H →ₜ* G) (γ : G) (hψ : ∀ h : H, ψ₁ h = γ⁻¹ * ψ₂ h * γ)
    {x : continuousCohomology 1 X}
    (hx : (ContinuousCohomology.map ψ₂ (𝟙 (res ψ₂.toMonoidHom X)) 1).hom x = 0) :
    (ContinuousCohomology.map ψ₁ (𝟙 (res ψ₁.toMonoidHom X)) 1).hom x = 0 := by
  have hcomp_eq : ψ₁ = (conjHom γ).comp ψ₂ := by
    ext h; exact hψ h
  subst hcomp_eq
  let e : res ((conjHom γ).comp ψ₂).toMonoidHom X ≅ res ψ₂.toMonoidHom X :=
    (resFunctor ψ₂.toMonoidHom).mapIso
      { hom := conjRepHom X γ
        inv := TopRep.ofHom {
          toContinuousLinearMap := X.ρ γ⁻¹
          isIntertwining' := fun g => by
            ext m
            change X.ρ γ⁻¹ (X.ρ g m) = X.ρ (γ⁻¹ * g * γ) (X.ρ γ⁻¹ m)
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
              ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
            congr 2; group }
        hom_inv_id := by
          ext m; change X.ρ γ⁻¹ (X.ρ γ m) = m
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]; simp
        inv_hom_id := by
          ext m; change X.ρ γ (X.ρ γ⁻¹ m) = m
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]; simp }
  have hnat : CategoryStruct.comp
        (ContinuousCohomology.map ((conjHom γ).comp ψ₂) (𝟙 (res ((conjHom γ).comp ψ₂).toMonoidHom X)) 1)
        (ContinuousCohomology.map (ContinuousMonoidHom.id H) (X := res ((conjHom γ).comp ψ₂).toMonoidHom X) e.hom 1) =
      CategoryStruct.comp
        (ContinuousCohomology.map (conjHom γ) (conjRepHom X γ) 1)
        (ContinuousCohomology.map ψ₂ (𝟙 (res ψ₂.toMonoidHom X)) 1) := by
    have h1 := ContinuousCohomology.map_comp (X := X) ((conjHom γ).comp ψ₂)
      (ContinuousMonoidHom.id H) (𝟙 (res ((conjHom γ).comp ψ₂).toMonoidHom X)) e.hom 1
    have h2 := ContinuousCohomology.map_comp (X := X) (conjHom γ) ψ₂
      (conjRepHom X γ) (𝟙 (res ψ₂.toMonoidHom X)) 1
    rw [← h1, ← h2]
    congr 1
  rw [map_conj_eq_id X horb γ, Category.id_comp] at hnat
  have h0 : (ContinuousCohomology.map (ContinuousMonoidHom.id H)
        (X := res ((conjHom γ).comp ψ₂).toMonoidHom X) e.hom 1).hom
      ((ContinuousCohomology.map ((conjHom γ).comp ψ₂) (𝟙 _) 1).hom x) = 0 := by
    have hnat_x := ConcreteCategory.congr_hom hnat x
    change (ContinuousCohomology.map (ContinuousMonoidHom.id H)
          (X := res ((conjHom γ).comp ψ₂).toMonoidHom X) e.hom 1).hom
        ((ContinuousCohomology.map ((conjHom γ).comp ψ₂) (𝟙 _) 1).hom x) =
      (ContinuousCohomology.map ψ₂ (𝟙 _) 1).hom x at hnat_x
    exact hnat_x.trans hx
  have hinv := congrArg (fun y => (ContinuousCohomology.map (ContinuousMonoidHom.id H)
      (X := res ψ₂.toMonoidHom X) e.inv 1).hom y) h0
  rw [map_zero] at hinv
  have hcomp_id : CategoryStruct.comp
        (ContinuousCohomology.map (ContinuousMonoidHom.id H)
          (X := res ((conjHom γ).comp ψ₂).toMonoidHom X) e.hom 1)
        (ContinuousCohomology.map (ContinuousMonoidHom.id H)
          (X := res ψ₂.toMonoidHom X) e.inv 1) = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp (X := res ((conjHom γ).comp ψ₂).toMonoidHom X)
      (ContinuousMonoidHom.id H) (ContinuousMonoidHom.id H) e.hom e.inv 1]
    have hmap : ContinuousCohomology.map
        ((ContinuousMonoidHom.id H).comp (ContinuousMonoidHom.id H))
        (CategoryStruct.comp ((resFunctor (ContinuousMonoidHom.id H).toMonoidHom).map e.hom) e.inv) 1 =
      ContinuousCohomology.map (ContinuousMonoidHom.id H)
        (𝟙 (res ((conjHom γ).comp ψ₂).toMonoidHom X)) 1 := by
      congr 1
      exact e.hom_inv_id
    exact hmap.trans (ContinuousCohomology.map_id _ 1)
  have hret := ConcreteCategory.congr_hom hcomp_id
    ((ContinuousCohomology.map ((conjHom γ).comp ψ₂) (𝟙 _) 1).hom x)
  exact hret.symm.trans hinv

set_option maxHeartbeats 600000 in
/-- Abstract local triviality transfer across a square commuting up to inner conjugation. -/
theorem map_local_zero {L M : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {X : TopRep.{u} k G} {Y : TopRep.{u} k H}
    (horb : ∀ m : X, Continuous fun g : G => X.ρ g m)
    (φ : H →ₜ* G) (e : res φ.toMonoidHom X ≅ Y)
    (ψM : M →ₜ* H) (ψL : L →ₜ* G) (ψι : M →ₜ* L) (γ : G)
    (hγ : ∀ m : M, φ (ψM m) = γ⁻¹ * ψL (ψι m) * γ)
    {x : continuousCohomology 1 X}
    (hxL : (ContinuousCohomology.map ψL (𝟙 (res ψL.toMonoidHom X)) 1).hom x = 0) :
    (ContinuousCohomology.map ψM (𝟙 (res ψM.toMonoidHom Y)) 1).hom
      ((ContinuousCohomology.map φ e.hom 1).hom x) = 0 := by
  have hx2 : (ContinuousCohomology.map (ψL.comp ψι)
      (𝟙 (res (ψL.comp ψι).toMonoidHom X)) 1).hom x = 0 := by
    have hcomp := ContinuousCohomology.map_comp (X := X)
      ψL ψι (𝟙 (res ψL.toMonoidHom X))
      (𝟙 (res ψι.toMonoidHom (res ψL.toMonoidHom X))) 1
    have hid : CategoryStruct.comp
        ((resFunctor ψι.toMonoidHom).map (𝟙 (res ψL.toMonoidHom X)))
        (𝟙 (res ψι.toMonoidHom (res ψL.toMonoidHom X))) =
        𝟙 (res (ψL.comp ψι).toMonoidHom X) := by
      ext v; rfl
    have hcomp' := (congrArg (fun f => ContinuousCohomology.map (ψL.comp ψι) f 1) hid).symm.trans hcomp
    have heq := ConcreteCategory.congr_hom hcomp' x
    change (ContinuousCohomology.map (ψL.comp ψι) (𝟙 (res (ψL.comp ψι).toMonoidHom X)) 1).hom x =
      (ContinuousCohomology.map ψι (𝟙 (res ψι.toMonoidHom (res ψL.toMonoidHom X))) 1).hom
        ((ContinuousCohomology.map ψL (𝟙 (res ψL.toMonoidHom X)) 1).hom x) at heq
    exact heq.trans
      ((congrArg (ContinuousCohomology.map ψι (𝟙 (res ψι.toMonoidHom (res ψL.toMonoidHom X))) 1).hom hxL).trans
        (map_zero _))
  have hx1 : (ContinuousCohomology.map (φ.comp ψM)
      (𝟙 (res (φ.comp ψM).toMonoidHom X)) 1).hom x = 0 :=
    map_eq_zero_of_conj horb (φ.comp ψM) (ψL.comp ψι) γ hγ hx2
  have hnat : CategoryStruct.comp (ContinuousCohomology.map φ e.hom 1)
        (ContinuousCohomology.map ψM (𝟙 (res ψM.toMonoidHom Y)) 1) =
      CategoryStruct.comp
        (ContinuousCohomology.map (φ.comp ψM)
          (𝟙 (res (φ.comp ψM).toMonoidHom X)) 1)
        (ContinuousCohomology.map (ContinuousMonoidHom.id M)
          (X := res (φ.comp ψM).toMonoidHom X)
          ((resFunctor ψM.toMonoidHom).map e.hom) 1) := by
    have h1 := ContinuousCohomology.map_comp (X := X) φ ψM e.hom
      (𝟙 (res ψM.toMonoidHom Y)) 1
    have h2 := ContinuousCohomology.map_comp (X := X)
      (φ.comp ψM) (ContinuousMonoidHom.id M)
      (𝟙 (res (φ.comp ψM).toMonoidHom X))
      ((resFunctor ψM.toMonoidHom).map e.hom) 1
    rw [← h1, ← h2]
    congr 1
  have hres := ConcreteCategory.congr_hom hnat x
  change (ContinuousCohomology.map ψM (𝟙 _) 1).hom ((ContinuousCohomology.map φ e.hom 1).hom x) =
    (ContinuousCohomology.map (ContinuousMonoidHom.id M)
      (X := res (φ.comp ψM).toMonoidHom X)
      ((resFunctor ψM.toMonoidHom).map e.hom) 1).hom
      ((ContinuousCohomology.map (φ.comp ψM)
        (𝟙 (res (φ.comp ψM).toMonoidHom X)) 1).hom x) at hres
  exact hres.trans (by rw [hx1, map_zero])

set_option maxHeartbeats 600000 in
/-- Stripping a coefficient isomorphism from `ContinuousCohomology.map φ e.hom 1`. -/
theorem map_strip_iso {X : TopRep.{u} k G} {Y : TopRep.{u} k H}
    (φ : H →ₜ* G) (e : res φ.toMonoidHom X ≅ Y) {x : continuousCohomology 1 X}
    (hx : (ContinuousCohomology.map φ e.hom 1).hom x = 0) :
    (ContinuousCohomology.map φ (𝟙 (res φ.toMonoidHom X)) 1).hom x = 0 := by
  have hfac : CategoryStruct.comp (ContinuousCohomology.map φ e.hom 1)
        (ContinuousCohomology.map (ContinuousMonoidHom.id H) (X := Y) e.inv 1) =
      ContinuousCohomology.map φ (𝟙 (res φ.toMonoidHom X)) 1 := by
    have h1 := ContinuousCohomology.map_comp (X := X) φ (ContinuousMonoidHom.id H) e.hom e.inv 1
    rw [← h1]
    have he : CategoryStruct.comp
        ((resFunctor (ContinuousMonoidHom.id H).toMonoidHom).map e.hom) e.inv =
        𝟙 (res φ.toMonoidHom X) := e.hom_inv_id
    exact congrArg (fun f => ContinuousCohomology.map φ f 1) he
  have hcomp := ConcreteCategory.congr_hom hfac x
  change (ContinuousCohomology.map (ContinuousMonoidHom.id H) (X := Y) e.inv 1).hom
      ((ContinuousCohomology.map φ e.hom 1).hom x) =
    (ContinuousCohomology.map φ (𝟙 (res φ.toMonoidHom X)) 1).hom x at hcomp
  exact hcomp.symm.trans (by rw [hx, map_zero])

set_option maxHeartbeats 600000 in
/-- Index-2 restriction kernel lemma: if `φ : H →ₜ* G` has normal image of index 2 in `G` and `X`
has continuous orbits, then `ker(Res : H¹(G, X) → H¹(H, res φ X))` is annihilated by `2`. -/
theorem ker_res_index_two (X : TopRep.{u} k G) (horb : ∀ m : X, Continuous fun g : G => X.ρ g m)
    (φ : H →ₜ* G) (τ : G)
    (hcover : ∀ g : G, (∃ h : H, φ h = g) ∨ (∃ h : H, τ * φ h = g))
    (hnorm : ∀ h : H, ∃ h' : H, φ h * τ = τ * φ h')
    (hsq : ∃ h : H, φ h = τ * τ)
    {x : continuousCohomology 1 X}
    (hx : (ContinuousCohomology.map φ (𝟙 (res φ.toMonoidHom X)) 1).hom x = 0) :
    (2 : ℕ) • x = 0 := by
  dsimp only [ContinuousCohomology.map, continuousCohomology] at hx ⊢
  refine h1_nsmul_eq_zero_of_coboundary (K₁ := homogeneousCochains X)
    (K₂ := homogeneousCochains (res φ.toMonoidHom X)) (cochainsMap φ (𝟙 (res φ.toMonoidHom X))) 2 hx ?_
  intro σ hσ ⟨u, hu⟩
  let m : X := u.val 1
  let v : (homogeneousCochains X).X 0 := orbitCochain X m (horb m)
  let σ' : (homogeneousCochains X).X 1 := σ - ((homogeneousCochains X).d 0 1).hom v
  have hσ' : ((homogeneousCochains X).d 1 2).hom σ' = 0 := by
    rw [map_sub, hσ]
    have hd : ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).d 0 1).hom v) = 0 := by
      change (CategoryStruct.comp ((homogeneousCochains X).d 0 1) ((homogeneousCochains X).d 1 2)).hom v = 0
      rw [HomologicalComplex.d_comp_d]; rfl
    rw [hd, sub_zero]
  have hσ'_apply (a b : G) : σ'.val a b = σ.val a b - (X.ρ b m - X.ρ a m) := by
    change σ.val a b - (((homogeneousCochains X).d 0 1).hom v).val a b = _
    rw [orbitCochain_d]
  have hσ'_H (h₁ h₂ : H) : σ'.val (φ h₁) (φ h₂) = 0 := by
    have heq := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrArg Subtype.val hu)) h₁)) h₂
    change (((homogeneousCochains (res φ.toMonoidHom X)).d 0 1).hom u).val h₁ h₂ =
      (((cochainsMap φ (𝟙 (res φ.toMonoidHom X))).f 1).hom σ).val h₁ h₂ at heq
    rw [cocycle_d1_apply, cochainsMap_f1_apply] at heq
    change u.val h₂ - u.val h₁ = σ.val (φ h₁) (φ h₂) at heq
    have hu1 : u.val h₁ = X.ρ (φ h₁) m := invar0_eq_mul_one (res φ.toMonoidHom X) u h₁
    have hu2 : u.val h₂ = X.ρ (φ h₂) m := invar0_eq_mul_one (res φ.toMonoidHom X) u h₂
    rw [hσ'_apply, ← heq, hu1, hu2, sub_self]
  have hσ'_1H (h : H) : σ'.val 1 (φ h) = 0 := by
    simpa [map_one] using hσ'_H 1 h
  let c : X := σ'.val 1 τ
  have hσ'_τH (h : H) : σ'.val 1 (τ * φ h) = c := by
    rw [cocycle1_add X σ' hσ' 1 τ (τ * φ h)]
    have htr : σ'.val τ (τ * φ h) = X.ρ τ (σ'.val 1 (φ h)) := by
      simpa using (invar1_mul X σ' τ 1 (φ h)).symm
    rw [htr, hσ'_1H, map_zero, add_zero]
  have hH_fix (h : H) : X.ρ (φ h) c = c := by
    obtain ⟨h', hh'⟩ := hnorm h
    have h1 : X.ρ (φ h) c = σ'.val (φ h) (φ h * τ) := by
      simpa [c] using invar1_mul X σ' (φ h) 1 τ
    rw [h1, hh']
    have h2 := cocycle1_add X σ' hσ' 1 (φ h) (τ * φ h')
    rw [hσ'_1H, zero_add, hσ'_τH] at h2
    exact h2.symm
  have hτ_neg : X.ρ τ c = -c := by
    obtain ⟨h, hh⟩ := hsq
    have h1 : X.ρ τ c = σ'.val τ (τ * τ) := by simpa [c] using invar1_mul X σ' τ 1 τ
    rw [h1]
    have h0 : σ'.val 1 (τ * τ) = 0 := by rw [← hh]; exact hσ'_1H h
    have h2 := cocycle1_add X σ' hσ' 1 τ (τ * τ)
    rw [h0] at h2
    exact eq_neg_of_add_eq_zero_right h2.symm
  have h_act (g : G) : X.ρ g (-c) = (2 : ℕ) • σ'.val 1 g - c := by
    rcases hcover g with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [map_neg, hH_fix, hσ'_1H, smul_zero, zero_sub]
    · rw [map_neg, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hH_fix, hτ_neg, neg_neg, hσ'_τH, two_nsmul]
      abel
  refine ⟨v, orbitCochain X (-c) (horb (-c)), ?_⟩
  apply Subtype.ext
  ext a b
  change (((homogeneousCochains X).d 0 1).hom (orbitCochain X (-c) (horb (-c)))).val a b =
    (2 : ℕ) • σ'.val a b
  rw [orbitCochain_d, h_act b, h_act a]
  have hcoc : σ'.val 1 b = σ'.val 1 a + σ'.val a b := cocycle1_add X σ' hσ' 1 a b
  rw [hcoc, smul_add]
  abel

end H1Cocycles

section GaloisAndPlaces

open scoped Classical

/-- Unfold `Field.absoluteGaloisGroup K` to `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`. -/
abbrev galEquiv {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := g

lemma rat_ringHom_apply_eq {R : Type*} [DivisionRing R] (f g : ℚ →+* R) (q : ℚ) :
    f q = g q := by
  have h1 : f q = (q : R) := by simp
  have h2 : g q = (q : R) := by simp
  exact h1.trans h2.symm

lemma rat_isAlgebraic_algClosure : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  constructor
  intro x
  obtain ⟨p, hp0, hp⟩ := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
  refine ⟨p, hp0, ?_⟩
  rw [Polynomial.aeval_def] at hp ⊢
  convert hp using 2
  ext q
  exact rat_ringHom_apply_eq _ _ q

lemma rat_isIntegral_algClosure : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) :=
  ⟨fun x => (rat_isAlgebraic_algClosure.isAlgebraic x).isIntegral⟩

/-- The `IsAlgClosed.lift` ring hom used internally by `Field.absoluteGaloisGroup.map f`. -/
noncomputable def galoisLift {K L : Type} [Field K] [Field L] (f : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  letI : Algebra K L := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

lemma galoisLift_intertwines {K L : Type} [Field K] [Field L] (f : K →+* L)
    (σ : Field.absoluteGaloisGroup L) (a : AlgebraicClosure K) :
    galoisLift f (galEquiv (Field.absoluteGaloisGroup.map f σ) a) =
      galEquiv σ (galoisLift f a) := by
  let : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  exact ((galEquiv σ).restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) a

/-- Every geometric point of a Weierstrass curve over `ℚ` has a locally constant Galois orbit. -/
lemma continuous_orbit_point (F : WeierstrassCurve.Affine ℚ)
    (P : F.galoisRepresentation) :
    Continuous fun g : Field.absoluteGaloisGroup ℚ => F.galoisRepresentation.ρ g P := by
  let : DiscreteTopology F.galoisRepresentation := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro Q
  rw [isOpen_iff_mem_nhds]
  intro g hg
  change F.galoisRepresentation.ρ g P = Q at hg
  cases P with
  | zero =>
    filter_upwards with τ
    change F.galoisRepresentation.ρ τ 0 = Q
    have h0g : F.galoisRepresentation.ρ g 0 = 0 := map_zero _
    have h0τ : F.galoisRepresentation.ρ τ 0 = 0 := map_zero _
    exact h0τ.trans (h0g.symm.trans hg)
  | some x y hns =>
    let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      IntermediateField.adjoin ℚ ({x, y} : Set (AlgebraicClosure ℚ))
    have hfin : FiniteDimensional ℚ L :=
      IntermediateField.finiteDimensional_adjoin fun z _ =>
        (rat_isAlgebraic_algClosure.isAlgebraic z).isIntegral
    have hmem : (L.fixingSubgroup : Set Gal(AlgebraicClosure ℚ/ℚ)) ∈
        nhds (1 : Gal(AlgebraicClosure ℚ/ℚ)) := by
      rw [(galGroupBasis ℚ (AlgebraicClosure ℚ)).nhds_one_hasBasis.mem_iff]
      exact ⟨L.fixingSubgroup, ⟨L.fixingSubgroup, ⟨L, hfin, rfl⟩, rfl⟩, subset_rfl⟩
    let U : Subgroup (Field.absoluteGaloisGroup ℚ) := L.fixingSubgroup
    have hopen : IsOpen (U : Set (Field.absoluteGaloisGroup ℚ)) :=
      L.fixingSubgroup.isOpen_of_mem_nhds hmem
    have hcoset : (fun τ => g * τ) '' (U : Set (Field.absoluteGaloisGroup ℚ)) ∈
        nhds g := by
      have h1 : IsOpen ((fun τ => g * τ) '' (U : Set (Field.absoluteGaloisGroup ℚ))) :=
        (Homeomorph.mulLeft g).isOpenMap _ hopen
      exact h1.mem_nhds ⟨1, U.one_mem, mul_one g⟩
    filter_upwards [hcoset] with τ hτ
    rcases hτ with ⟨s, hs, rfl⟩
    have hsx : galEquiv s x = x := hs ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    have hsy : galEquiv s y = y := hs ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    change Point.map (W' := F) (galEquiv (g * s)).toAlgHom (Point.some x y hns) = Q
    rw [← hg]
    change Point.some (galEquiv (g * s) x) (galEquiv (g * s) y) _ =
      Point.some (galEquiv g x) (galEquiv g y) _
    congr 1
    · change galEquiv g (galEquiv s x) = galEquiv g x; rw [hsx]
    · change galEquiv g (galEquiv s y) = galEquiv g y; rw [hsy]

/-- Helper: given two `ℚ`-algebra embeddings `α₁ α₂ : AlgebraicClosure ℚ →ₐ[ℚ] M`,
the image of `α₂` is contained in the image of `α₁`. -/
lemma algClosure_emb_image_subset {M : Type} [Field M] [Algebra ℚ M]
    (α₁ α₂ : AlgebraicClosure ℚ →ₐ[ℚ] M) (a : AlgebraicClosure ℚ) :
    ∃ b : AlgebraicClosure ℚ, α₁ b = α₂ a := by
  have := rat_isIntegral_algClosure
  let p : Polynomial ℚ := minpoly ℚ a
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
  have hsplit : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  have hroot : Polynomial.aeval (α₂ a) p = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [Polynomial.splits_iff_exists_multiset] at hsplit
  obtain ⟨s, hs⟩ := hsplit
  have hcomp1 : α₁.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)) = algebraMap ℚ M :=
    α₁.comp_algebraMap
  have hp_map : p.map (algebraMap ℚ M) =
      Polynomial.C (algebraMap ℚ M p.leadingCoeff) *
        (s.map (fun r => Polynomial.X - Polynomial.C (α₁ r))).prod := by
    have h1 := congrArg (Polynomial.map α₁.toRingHom) hs
    rw [Polynomial.map_map, hcomp1] at h1
    rw [h1, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    · congr 1
      have hlc : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).leadingCoeff =
          algebraMap ℚ (AlgebraicClosure ℚ) p.leadingCoeff :=
        Polynomial.leadingCoeff_map_of_injective (RingHom.injective _) p
      rw [hlc]
      exact α₁.commutes p.leadingCoeff
    · congr 1
      apply Multiset.map_congr rfl
      intro r _
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
  have heval : Polynomial.eval (α₂ a) (p.map (algebraMap ℚ M)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hroot
    exact hroot
  rw [hp_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at heval
  have hlc : algebraMap ℚ M p.leadingCoeff ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
      (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))
  have hprod : (Multiset.map (fun x => Polynomial.eval (α₂ a) x)
      (Multiset.map (fun r => Polynomial.X - Polynomial.C (α₁ r)) s)).prod = 0 :=
    (mul_eq_zero.mp heval).resolve_left hlc
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
  obtain ⟨q, hqs, hq0⟩ := hprod
  rw [Multiset.mem_map] at hqs
  obtain ⟨b, _, rfl⟩ := hqs
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
  exact ⟨b, hq0.symm⟩

/-- Any two `ℚ`-algebra embeddings `AlgebraicClosure ℚ →ₐ[ℚ] M` into an extension `M`
differ by a `ℚ`-automorphism of `AlgebraicClosure ℚ`. -/
lemma exists_galois_comp_eq {M : Type} [Field M] [Algebra ℚ M]
    (α₁ α₂ : AlgebraicClosure ℚ →ₐ[ℚ] M) :
    ∃ γ : Field.absoluteGaloisGroup ℚ, ∀ a : AlgebraicClosure ℚ, α₁ (galEquiv γ a) = α₂ a := by
  let toFun : AlgebraicClosure ℚ → AlgebraicClosure ℚ :=
    fun a => Classical.choose (algClosure_emb_image_subset α₁ α₂ a)
  have hto (a : AlgebraicClosure ℚ) : α₁ (toFun a) = α₂ a :=
    Classical.choose_spec (algClosure_emb_image_subset α₁ α₂ a)
  let invFun : AlgebraicClosure ℚ → AlgebraicClosure ℚ :=
    fun b => Classical.choose (algClosure_emb_image_subset α₂ α₁ b)
  have hinv (b : AlgebraicClosure ℚ) : α₂ (invFun b) = α₁ b :=
    Classical.choose_spec (algClosure_emb_image_subset α₂ α₁ b)
  have hinj1 : Function.Injective α₁ := α₁.injective
  have hinj2 : Function.Injective α₂ := α₂.injective
  let f : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ :=
    { toFun := toFun
      map_one' := hinj1 (by rw [hto, map_one, map_one])
      map_mul' := fun x y => hinj1 (by rw [hto, map_mul, map_mul, hto, hto])
      map_zero' := hinj1 (by rw [hto, map_zero, map_zero])
      map_add' := fun x y => hinj1 (by rw [hto, map_add, map_add, hto, hto])
      commutes' := fun q => hinj1 (by rw [hto, α₁.commutes, α₂.commutes]) }
  have hbij : Function.Bijective f :=
    ⟨fun x y h => hinj2 (by rw [← hto x, ← hto y]; exact congrArg α₁ h),
     fun b => ⟨invFun b, hinj1 (by change α₁ (toFun (invFun b)) = α₁ b; rw [hto, hinv])⟩⟩
  refine ⟨AlgEquiv.ofBijective f hbij, fun a => hto a⟩

/-- Two paths `G_M → G_K → G_ℚ` and `G_M → G_L → G_ℚ` arising from a commuting square of fields
`ℚ → K → M` and `ℚ → L → M` are conjugate in `G_ℚ`. -/
lemma galois_map_square_conj {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra ℚ K] [Algebra ℚ L] [Algebra K M] (ι : L →+* M) :
    ∃ γ : Field.absoluteGaloisGroup ℚ, ∀ σ : Field.absoluteGaloisGroup M,
      Field.absoluteGaloisGroup.map (algebraMap ℚ K)
        (Field.absoluteGaloisGroup.map (algebraMap K M) σ) =
      γ⁻¹ *
        Field.absoluteGaloisGroup.map (algebraMap ℚ L)
          (Field.absoluteGaloisGroup.map ι σ) * γ := by
  let : Algebra ℚ (AlgebraicClosure M) :=
    RingHom.toAlgebra ((algebraMap M (AlgebraicClosure M)).comp
      ((algebraMap K M).comp (algebraMap ℚ K)))
  let α₁ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure M :=
    { toRingHom := (galoisLift (algebraMap K M)).comp (galoisLift (algebraMap ℚ K))
      commutes' := fun q =>
        rat_ringHom_apply_eq
          (((galoisLift (algebraMap K M)).comp (galoisLift (algebraMap ℚ K))).comp
            (algebraMap ℚ (AlgebraicClosure ℚ)))
          (algebraMap ℚ (AlgebraicClosure M)) q }
  let α₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure M :=
    { toRingHom := (galoisLift ι).comp (galoisLift (algebraMap ℚ L))
      commutes' := fun q =>
        rat_ringHom_apply_eq
          (((galoisLift ι).comp (galoisLift (algebraMap ℚ L))).comp
            (algebraMap ℚ (AlgebraicClosure ℚ)))
          (algebraMap ℚ (AlgebraicClosure M)) q }
  obtain ⟨δ, hδ⟩ := exists_galois_comp_eq α₁ α₂
  refine ⟨δ⁻¹, fun σ => ?_⟩
  apply AlgEquiv.ext
  intro a
  apply α₁.injective
  have hc1 (b : AlgebraicClosure ℚ) :
      α₁ (galEquiv (Field.absoluteGaloisGroup.map (algebraMap ℚ K)
        (Field.absoluteGaloisGroup.map (algebraMap K M) σ)) b) = galEquiv σ (α₁ b) := by
    change galoisLift (algebraMap K M) (galoisLift (algebraMap ℚ K)
        (galEquiv (Field.absoluteGaloisGroup.map (algebraMap ℚ K)
          (Field.absoluteGaloisGroup.map (algebraMap K M) σ)) b)) =
      galEquiv σ (galoisLift (algebraMap K M) (galoisLift (algebraMap ℚ K) b))
    rw [galoisLift_intertwines, galoisLift_intertwines]
  have hc2 (b : AlgebraicClosure ℚ) :
      α₂ (galEquiv (Field.absoluteGaloisGroup.map (algebraMap ℚ L)
        (Field.absoluteGaloisGroup.map ι σ)) b) = galEquiv σ (α₂ b) := by
    change galoisLift ι (galoisLift (algebraMap ℚ L)
        (galEquiv (Field.absoluteGaloisGroup.map (algebraMap ℚ L)
          (Field.absoluteGaloisGroup.map ι σ)) b)) =
      galEquiv σ (galoisLift ι (galoisLift (algebraMap ℚ L) b))
    rw [galoisLift_intertwines, galoisLift_intertwines]
  change α₁ (galEquiv (Field.absoluteGaloisGroup.map (algebraMap ℚ K)
      (Field.absoluteGaloisGroup.map (algebraMap K M) σ)) a) =
    α₁ (galEquiv ((δ⁻¹)⁻¹ * Field.absoluteGaloisGroup.map (algebraMap ℚ L)
      (Field.absoluteGaloisGroup.map ι σ) * δ⁻¹) a)
  rw [hc1]
  have hr : galEquiv ((δ⁻¹)⁻¹ * Field.absoluteGaloisGroup.map (algebraMap ℚ L)
      (Field.absoluteGaloisGroup.map ι σ) * δ⁻¹) a =
      galEquiv δ (galEquiv (Field.absoluteGaloisGroup.map (algebraMap ℚ L)
        (Field.absoluteGaloisGroup.map ι σ)) (galEquiv δ⁻¹ a)) := by
    rw [inv_inv]; rfl
  rw [hr, hδ, hc2, ← hδ]
  change galEquiv σ (α₁ a) = galEquiv σ (α₁ (galEquiv δ (galEquiv δ⁻¹ a)))
  have hinv : galEquiv δ (galEquiv δ⁻¹ a) = a := (galEquiv δ).apply_symm_apply a
  rw [hinv]

/-- Finite-place completion ring homomorphism `v.adicCompletion ℚ →+* w.adicCompletion K`
for `v = w.under (𝓞 ℚ)`. -/
noncomputable def finiteCompletionMap {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.under (𝓞 ℚ)).adicCompletion ℚ →+* w.adicCompletion K :=
  let v := w.under (𝓞 ℚ)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let f : WithVal (v.valuation ℚ) →+* WithVal (w.valuation K) :=
    algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation K))
  let hf : UniformContinuous f :=
    IsDedekindDomain.HeightOneSpectrum.uniformContinuous_algebraMap_liesOver
      (A := 𝓞 ℚ) (B := 𝓞 K) (K := ℚ) (L := K) (v := v) (w := w)
  ((HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
    (UniformSpace.Completion.mapRingHom f hf.continuous)).comp
    (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom

lemma finiteCompletionMap_comp {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    (finiteCompletionMap w).comp (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ)) =
      (algebraMap K (w.adicCompletion K)).comp (algebraMap ℚ K) := by
  apply RingHom.ext
  intro q
  exact rat_ringHom_apply_eq
    ((finiteCompletionMap w).comp (algebraMap ℚ ((w.under (𝓞 ℚ)).adicCompletion ℚ)))
    ((algebraMap K (w.adicCompletion K)).comp (algebraMap ℚ K)) q

/-- Surjectivity of `galoisLift (algebraMap ℚ K) : AlgebraicClosure ℚ →+* AlgebraicClosure K`
for a number field `K`, producing a `ℚ`-algebra equivalence. -/
noncomputable def algClosureEquiv (K : Type) [Field K] [NumberField K] :
    AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K :=
  let g : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
    { toRingHom := galoisLift (algebraMap ℚ K)
      commutes' := fun q =>
        rat_ringHom_apply_eq
          ((galoisLift (algebraMap ℚ K)).comp (algebraMap ℚ (AlgebraicClosure ℚ)))
          (algebraMap ℚ (AlgebraicClosure K)) q }
  AlgEquiv.ofBijective g ⟨g.injective, fun y => by
    have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
    have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
    have halg : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
      ⟨fun z => ((AlgebraicClosure.isAlgebraic K).1 z).restrictScalars ℚ⟩
    have hy_int : IsIntegral ℚ y := (halg.isAlgebraic y).isIntegral
    let p : Polynomial ℚ := minpoly ℚ y
    have hp0 : p ≠ 0 := minpoly.ne_zero hy_int
    have hsplit : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
    rw [Polynomial.splits_iff_exists_multiset] at hsplit
    obtain ⟨s, hs⟩ := hsplit
    have hcompg : g.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)) =
        algebraMap ℚ (AlgebraicClosure K) := g.comp_algebraMap
    have hp_map : p.map (algebraMap ℚ (AlgebraicClosure K)) =
        Polynomial.C (algebraMap ℚ (AlgebraicClosure K) p.leadingCoeff) *
          (s.map (fun r => Polynomial.X - Polynomial.C (g r))).prod := by
      have h1 := congrArg (Polynomial.map g.toRingHom) hs
      rw [Polynomial.map_map, hcompg] at h1
      rw [h1, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      · congr 1
        have hlc : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).leadingCoeff =
            algebraMap ℚ (AlgebraicClosure ℚ) p.leadingCoeff :=
          Polynomial.leadingCoeff_map_of_injective (RingHom.injective _) p
        rw [hlc]
        exact g.commutes p.leadingCoeff
      · congr 1
        apply Multiset.map_congr rfl
        intro r _
        simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        rfl
    have heval : Polynomial.eval y (p.map (algebraMap ℚ (AlgebraicClosure K))) = 0 := by
      have hroot : Polynomial.aeval y p = 0 := minpoly.aeval ℚ y
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hroot
      exact hroot
    rw [hp_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at heval
    have hlc : algebraMap ℚ (AlgebraicClosure K) p.leadingCoeff ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
        (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))
    have hprod : (Multiset.map (fun x => Polynomial.eval y x)
        (Multiset.map (fun r => Polynomial.X - Polynomial.C (g r)) s)).prod = 0 :=
      (mul_eq_zero.mp heval).resolve_left hlc
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨q, hqs, hq0⟩ := hprod
    rw [Multiset.mem_map] at hqs
    obtain ⟨b, _, rfl⟩ := hqs
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact ⟨b, hq0.symm⟩⟩

lemma algClosureEquiv_intertwines (K : Type) [Field K] [NumberField K]
    (σ : Field.absoluteGaloisGroup K) (a : AlgebraicClosure ℚ) :
    algClosureEquiv K (galEquiv (Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ) a) =
      galEquiv σ (algClosureEquiv K a) :=
  galoisLift_intertwines (algebraMap ℚ K) σ a

/-- Transport the point group along an equality of affine Weierstrass curves over a field. -/
def pointCast {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) :
    W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

lemma pointCast_some {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂)
    (x y : F) (hns : W₁.Nonsingular x y) :
    pointCast h (Point.some x y hns) = Point.some x y (h ▸ hns) := by
  subst h; rfl

/-- Isomorphism between restricted rational Galois representation and Gaussian Galois representation
for a rational elliptic curve `F`. -/
noncomputable def resGaloisIso (K : Type) [Field K] [NumberField K]
    (F : WeierstrassCurve.Affine ℚ) [F.IsElliptic] :
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    res φ.toMonoidHom F.galoisRepresentation ≅
      (F.baseChange K).toAffine.galoisRepresentation := by
  intro φ
  let e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K := algClosureEquiv K
  have he_comm (σ : Field.absoluteGaloisGroup K) (a : AlgebraicClosure ℚ) :
      e (galEquiv (φ σ) a) = galEquiv σ (e a) :=
    algClosureEquiv_intertwines K σ a
  have hcurve : F.baseChange (AlgebraicClosure K) =
      (F.baseChange K).toAffine.baseChange (AlgebraicClosure K) := by
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
      IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K)]
  let mapFwd : (F.baseChange (AlgebraicClosure ℚ)).Point ≃+
      ((F.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point :=
    { toFun := fun P => pointCast hcurve (Point.map (W' := F) e.toAlgHom P)
      invFun := fun Q => Point.map (W' := F) e.symm.toAlgHom ((pointCast hcurve).symm Q)
      left_inv := fun P => by
        dsimp only
        rw [AddEquiv.symm_apply_apply, Point.map_map]
        have hcomp : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id ℚ (AlgebraicClosure ℚ) := by
          ext a; exact e.symm_apply_apply a
        rw [hcomp, Point.map_id']
      right_inv := fun Q => by
        dsimp only
        rw [Point.map_map]
        have hcomp : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id ℚ (AlgebraicClosure K) := by
          ext a; exact e.apply_symm_apply a
        rw [hcomp, Point.map_id', AddEquiv.apply_symm_apply]
      map_add' := fun P₁ P₂ => by simp only [map_add] }
  have hfwd_inter (σ : Field.absoluteGaloisGroup K) (P : (F.baseChange (AlgebraicClosure ℚ)).Point) :
      mapFwd (Point.map (W' := F) (galEquiv (φ σ)).toAlgHom P) =
        Point.map (W' := (F.baseChange K).toAffine) (galEquiv σ).toAlgHom (mapFwd P) := by
    cases P with
    | zero =>
      change mapFwd (Point.map (W' := F) (galEquiv (φ σ)).toAlgHom 0) =
        Point.map (W' := (F.baseChange K).toAffine) (galEquiv σ).toAlgHom (mapFwd 0)
      rw [map_zero, map_zero, map_zero]
    | some x y h =>
      change Point.some (e (galEquiv (φ σ) x)) (e (galEquiv (φ σ) y)) _ =
        Point.some (galEquiv σ (e x)) (galEquiv σ (e y)) _
      congr 1
      · exact he_comm σ x
      · exact he_comm σ y
  letI : TopologicalSpace (F.baseChange (AlgebraicClosure ℚ)).Point := ⊥
  letI : DiscreteTopology (F.baseChange (AlgebraicClosure ℚ)).Point := ⟨rfl⟩
  letI : TopologicalSpace ((F.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology ((F.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  let A := res φ.toMonoidHom F.galoisRepresentation
  let B := (F.baseChange K).toAffine.galoisRepresentation
  letI : DiscreteTopology A := ⟨rfl⟩
  letI : DiscreteTopology B := ⟨rfl⟩
  let lmFwd : A →ₗ[ℤ] B :=
    { toFun := fun P => mapFwd P
      map_add' := fun P₁ P₂ => mapFwd.map_add P₁ P₂
      map_smul' := fun n P => map_zsmul mapFwd n P }
  let lmInv : B →ₗ[ℤ] A :=
    { toFun := fun Q => mapFwd.symm Q
      map_add' := fun Q₁ Q₂ => mapFwd.symm.map_add Q₁ Q₂
      map_smul' := fun n Q => map_zsmul mapFwd.symm n Q }
  let clmFwd : A →L[ℤ] B := ⟨lmFwd, continuous_of_discreteTopology⟩
  let clmInv : B →L[ℤ] A := ⟨lmInv, continuous_of_discreteTopology⟩
  exact
    { hom := TopRep.ofHom {
        toContinuousLinearMap := clmFwd
        isIntertwining' := fun σ => ContinuousLinearMap.ext fun P => hfwd_inter σ P }
      inv := TopRep.ofHom {
        toContinuousLinearMap := clmInv
        isIntertwining' := fun σ => ContinuousLinearMap.ext fun Q => by
          apply mapFwd.injective
          have h := hfwd_inter σ (mapFwd.symm Q)
          rw [mapFwd.apply_symm_apply] at h
          change mapFwd (mapFwd.symm (Point.map (W' := (F.baseChange K).toAffine) (galEquiv σ).toAlgHom Q)) =
            mapFwd (Point.map (W' := F) (galEquiv (φ σ)).toAlgHom (mapFwd.symm Q))
          rw [mapFwd.apply_symm_apply]
          exact h.symm }
      hom_inv_id := by ext P; exact mapFwd.symm_apply_apply P
      inv_hom_id := by ext Q; exact mapFwd.apply_symm_apply Q }

/-- Index-2 property of `Field.absoluteGaloisGroup.map (algebraMap ℚ (CyclotomicField 4 ℚ))`. -/
lemma cyclotomic4_galois_index_two :
    let K := CyclotomicField 4 ℚ
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    ∃ τ : Field.absoluteGaloisGroup ℚ,
      (∀ g : Field.absoluteGaloisGroup ℚ,
        (∃ h : Field.absoluteGaloisGroup K, φ h = g) ∨
        (∃ h : Field.absoluteGaloisGroup K, τ * φ h = g)) ∧
      (∀ h : Field.absoluteGaloisGroup K, ∃ h' : Field.absoluteGaloisGroup K, φ h * τ = τ * φ h') ∧
      (∃ h : Field.absoluteGaloisGroup K, φ h = τ * τ) := by
  intro K φ
  have : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  have := rat_isIntegral_algClosure
  have : Normal ℚ (AlgebraicClosure ℚ) :=
    { toIsAlgebraic := rat_isAlgebraic_algClosure
      splits' := fun _ => IsAlgClosed.splits _ }
  let ζ : K := IsCyclotomicExtension.zeta 4 ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hζ2 : ζ ^ 2 = -1 :=
    (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
  let e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K := algClosureEquiv K
  have he_comm (σ : Field.absoluteGaloisGroup K) (a : AlgebraicClosure ℚ) :
      e (galEquiv (φ σ) a) = galEquiv σ (e a) :=
    algClosureEquiv_intertwines K σ a
  let α : AlgebraicClosure ℚ := e.symm (algebraMap K (AlgebraicClosure K) ζ)
  have hα2 : α ^ 2 = -1 := by
    apply e.injective
    dsimp only [α]
    rw [map_pow, AlgEquiv.apply_symm_apply, ← map_pow, hζ2, map_neg, map_one, map_neg, map_one]
  -- Characterize `g ∈ range φ` as `galEquiv g α = α`
  have hmem_iff (g : Field.absoluteGaloisGroup ℚ) :
      (∃ h : Field.absoluteGaloisGroup K, φ h = g) ↔ galEquiv g α = α := by
    constructor
    · rintro ⟨h, rfl⟩
      apply e.injective
      rw [he_comm h α]
      simp [α, (galEquiv h).commutes]
    · intro hg
      let ψ_ring : AlgebraicClosure K ≃+* AlgebraicClosure K :=
        e.symm.toRingEquiv.trans ((galEquiv g).toRingEquiv.trans e.toRingEquiv)
      let ψ_Q : AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K :=
        { toRingEquiv := ψ_ring
          commutes' := fun q =>
            rat_ringHom_apply_eq
              (ψ_ring.toRingHom.comp (algebraMap ℚ (AlgebraicClosure K)))
              (algebraMap ℚ (AlgebraicClosure K)) q }
      have hψ_apply (x : AlgebraicClosure K) : ψ_Q x = e (galEquiv g (e.symm x)) := rfl
      have hψ_ζ : ψ_Q (algebraMap K (AlgebraicClosure K) ζ) = algebraMap K (AlgebraicClosure K) ζ := by
        rw [hψ_apply]
        change e (galEquiv g α) = algebraMap K (AlgebraicClosure K) ζ
        rw [hg]
        exact e.apply_symm_apply _
      have hψ_K : ∀ k : K, ψ_Q (algebraMap K (AlgebraicClosure K) k) =
          algebraMap K (AlgebraicClosure K) k := by
        intro k
        have hk : k ∈ Algebra.adjoin ℚ ({ζ} : Set K) := by
          rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]
          trivial
        refine Algebra.adjoin_induction (p := fun k _ => ψ_Q (algebraMap K (AlgebraicClosure K) k) =
            algebraMap K (AlgebraicClosure K) k) ?_ ?_ ?_ ?_ hk
        · intro x hx
          rw [Set.mem_singleton_iff.mp hx]
          exact hψ_ζ
        · intro q
          rw [← IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K), ψ_Q.commutes]
        · intro x y _ _ hx hy
          rw [map_add, map_add, hx, hy]
        · intro x y _ _ hx hy
          rw [map_mul, map_mul, hx, hy]
      let h : Field.absoluteGaloisGroup K :=
        ({ toRingEquiv := ψ_Q.toRingEquiv
           commutes' := hψ_K } : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      refine ⟨h, ?_⟩
      apply AlgEquiv.ext
      intro a
      apply e.injective
      rw [he_comm h a]
      change ψ_Q (e a) = e (galEquiv g a)
      rw [hψ_apply, e.symm_apply_apply]
  -- Every `g : G_ℚ` maps `α` to `α` or `-α`
  have hact (g : Field.absoluteGaloisGroup ℚ) : galEquiv g α = α ∨ galEquiv g α = -α := by
    have hsq : (galEquiv g α) ^ 2 = α ^ 2 := by rw [← map_pow, hα2, map_neg, map_one]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  -- Construct `τ : G_ℚ` with `galEquiv τ α = -α`
  have hmon : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).Monic := by
    simpa using (Polynomial.monic_X_pow_add_C (R := ℚ) (1 : ℚ) (by norm_num : 2 ≠ 0))
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (R := ℚ) (n := 2) (r := (1 : ℚ)))
  have hirr : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
    intro q hq
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hq
    nlinarith [sq_nonneg q]
  have hmin : minpoly ℚ α = Polynomial.X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα2]) hmon).symm
  have hmin_neg : minpoly ℚ (-α) = Polynomial.X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα2]) hmon).symm
  let pb1 := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  let pb2 := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) (-α))
  have hmin_pb : minpoly ℚ pb1.gen = minpoly ℚ pb2.gen := by
    have h1 : minpoly ℚ pb1.gen = minpoly ℚ α :=
      (minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective pb1.gen).symm
    have h2 : minpoly ℚ pb2.gen = minpoly ℚ (-α) :=
      (minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective pb2.gen).symm
    rw [h1, h2, hmin, hmin_neg]
  let eq12 : IntermediateField.adjoin ℚ {α} ≃ₐ[ℚ] IntermediateField.adjoin ℚ {-α} :=
    pb1.equivOfMinpoly pb2 hmin_pb
  have heq12_gen : (eq12 ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩).val = -α := by
    have h := pb1.equivOfMinpoly_gen pb2 hmin_pb
    exact congrArg Subtype.val h
  let adjEq : IntermediateField.adjoin ℚ {-α} ≃ₐ[ℚ] IntermediateField.adjoin ℚ {α} :=
    IntermediateField.equivOfEq (by
      ext x
      simp only [IntermediateField.mem_adjoin_simple_iff]
      constructor
      · rintro ⟨p, s, hp⟩
        refine ⟨p.comp (-Polynomial.X), s.comp (-Polynomial.X), ?_⟩
        simpa [Polynomial.aeval_comp] using hp
      · rintro ⟨p, s, hp⟩
        refine ⟨p.comp (-Polynomial.X), s.comp (-Polynomial.X), ?_⟩
        simpa [Polynomial.aeval_comp] using hp)
  let τ : Field.absoluteGaloisGroup ℚ :=
    (eq12.trans adjEq).liftNormal (AlgebraicClosure ℚ)
  have hτα : galEquiv τ α = -α := by
    have h := AlgEquiv.liftNormal_commutes (eq12.trans adjEq) (AlgebraicClosure ℚ)
      ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
    change galEquiv τ α = ((eq12.trans adjEq) ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩).val at h
    rw [h, AlgEquiv.trans_apply]
    exact heq12_gen
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro g
    rcases hact g with hg | hg
    · exact Or.inl ((hmem_iff g).mpr hg)
    · right
      have htg : galEquiv (τ⁻¹ * g) α = α := by
        apply (galEquiv τ).injective
        have hl : galEquiv τ (galEquiv (τ⁻¹ * g) α) = galEquiv g α := by
          rw [← AlgEquiv.mul_apply]; change galEquiv (τ * (τ⁻¹ * g)) α = galEquiv g α
          rw [mul_inv_cancel_left]
        rw [hl, hg, hτα]
      obtain ⟨h, hh⟩ := (hmem_iff (τ⁻¹ * g)).mpr htg
      exact ⟨h, by rw [hh, mul_inv_cancel_left]⟩
  · intro h
    have hconj : galEquiv (τ⁻¹ * φ h * τ) α = α := by
      have hh : galEquiv (φ h) α = α := (hmem_iff (φ h)).mp ⟨h, rfl⟩
      apply (galEquiv τ).injective
      have hr : galEquiv τ (galEquiv (τ⁻¹ * φ h * τ) α) = galEquiv (φ h) (galEquiv τ α) := by
        change galEquiv (τ * (τ⁻¹ * φ h * τ)) α = galEquiv (φ h * τ) α
        congr 1; group
      rw [hr, hτα, map_neg, hh]
    obtain ⟨h', hh'⟩ := (hmem_iff (τ⁻¹ * φ h * τ)).mpr hconj
    exact ⟨h', by rw [hh']; group⟩
  · refine (hmem_iff (τ * τ)).mpr ?_
    change galEquiv τ (galEquiv τ α) = α
    rw [hτα, map_neg, hτα, neg_neg]

set_option maxHeartbeats 600000 in
/-- Abstract Sha restriction theorem: given an index-2 extension `K / ℚ` and an isomorphism
`res φ A ≅ B` of continuous Galois representations where `A` has continuous orbits, the induced
restriction map on `Ш` has kernel annihilated by `2`. -/
theorem sha_res_exists (K : Type) [Field K] [NumberField K]
    {A : TopRep.{0} ℤ (Field.absoluteGaloisGroup ℚ)}
    {B : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)}
    (horb : ∀ m : A, Continuous fun g : Field.absoluteGaloisGroup ℚ => A.ρ g m)
    (e : res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom A ≅ B)
    (hidx : let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
      ∃ τ : Field.absoluteGaloisGroup ℚ,
        (∀ g : Field.absoluteGaloisGroup ℚ,
          (∃ h : Field.absoluteGaloisGroup K, φ h = g) ∨
          (∃ h : Field.absoluteGaloisGroup K, τ * φ h = g)) ∧
        (∀ h : Field.absoluteGaloisGroup K, ∃ h' : Field.absoluteGaloisGroup K, φ h * τ = τ * φ h') ∧
        (∃ h : Field.absoluteGaloisGroup K, φ h = τ * τ)) :
    let SA : AddSubgroup (continuousCohomology 1 A) :=
      ContinuousCohomology.tateShafarevich (fun v : InfinitePlace ℚ => v.Completion) A 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) A 1
    let SB : AddSubgroup (continuousCohomology 1 B) :=
      ContinuousCohomology.tateShafarevich (fun v : InfinitePlace K => v.Completion) B 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) B 1
    ∃ r : SA →+ SB, ∀ x, r x = 0 → (2 : ℕ) • x = 0 := by
  intro SA SB
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let rH1 : continuousCohomology 1 A ⟶ continuousCohomology 1 B :=
    ContinuousCohomology.map φ e.hom 1
  have hmaps (x : SA) : rH1.hom x.val ∈ SB := by
    have hlocal {L M : Type} [Field L] [Field M] [Algebra ℚ L] [Algebra K M]
        (ι : L →+* M)
        (hxL : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ L)) (𝟙 _) 1).hom
          x.val = 0) :
        (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K M)) (𝟙 _) 1).hom
          (rH1.hom x.val) = 0 := by
      obtain ⟨γ, hγ⟩ := galois_map_square_conj (K := K) (L := L) (M := M) ι
      exact map_local_zero horb φ e
        (Field.absoluteGaloisGroup.map (algebraMap K M))
        (Field.absoluteGaloisGroup.map (algebraMap ℚ L))
        (Field.absoluteGaloisGroup.map ι) γ hγ hxL
    refine ⟨?_, ?_⟩
    · change rH1.hom x.val ∈ ContinuousCohomology.tateShafarevich (fun v : InfinitePlace K => v.Completion) B 1
      rw [ContinuousCohomology.mem_tateShafarevich]
      intro w
      let v : InfinitePlace ℚ := w.comap (algebraMap ℚ K)
      have : w.LiesOver v := ⟨rfl⟩
      exact hlocal (L := v.Completion) (M := w.Completion)
        (NumberField.LiesOver.completionMap (v := v) (w := w))
        ((ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp x.property.1 v)
    · change rH1.hom x.val ∈ ContinuousCohomology.tateShafarevich
        (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) B 1
      rw [ContinuousCohomology.mem_tateShafarevich]
      intro w
      let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
      exact hlocal (L := v.adicCompletion ℚ) (M := w.adicCompletion K)
        (finiteCompletionMap w)
        ((ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp x.property.2 v)
  let r : SA →+ SB :=
    (rH1.hom.toAddMonoidHom.comp SA.subtype).codRestrict SB hmaps
  refine ⟨r, fun x hx => ?_⟩
  apply Subtype.ext
  have hval : rH1.hom x.val = 0 := congrArg Subtype.val hx
  have hres0 : (ContinuousCohomology.map φ (𝟙 (res φ.toMonoidHom A)) 1).hom x.val = 0 :=
    map_strip_iso φ e hval
  obtain ⟨τ, hcov, hnorm, hsq⟩ := hidx
  exact ker_res_index_two A horb φ τ hcov hnorm hsq hres0

/-- Main theorem: restriction from `ℚ` to `ℚ(ζ₄)` on Sha has kernel annihilated by 2. -/
theorem target : ∀ z : ℤ, z ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ)) →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (z : ℚ), 0⟩
    let S := (F.baseChange (CyclotomicField 4 ℚ)).toAffine.tateShafarevich
    ∃ r : F.tateShafarevich →+ S, ∀ x, r x = 0 → (2 : ℕ) • x = 0 := by
  intro z hz _ _ F _
  have : F.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    simp [F, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, hz]
  exact sha_res_exists (CyclotomicField 4 ℚ)
    (A := F.galoisRepresentation)
    (B := (F.baseChange (CyclotomicField 4 ℚ)).toAffine.galoisRepresentation)
    (continuous_orbit_point F)
    (resGaloisIso (CyclotomicField 4 ℚ) F)
    cyclotomic4_galois_index_two

end GaloisAndPlaces

end OMA.GaussianShaRes

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1.H1 :=
  OMA.GaussianShaRes.target
