import OMAStatements.S_arxiv_2110_14561
import Mathlib

namespace Arxiv211014561Aux

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
open OMA.S_arxiv_2110_14561

universe u v

private lemma subsingleton_shift_hom {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [HasShift 𝒞 ℤ]
    (A B : 𝒞) (k m n : ℤ) (hkm : k + m = n) (h : Subsingleton (A ⟶ B⟦m⟧)) :
    Subsingleton (A⟦k⟧ ⟶ B⟦n⟧) := by
  have e1 : (A⟦k⟧ ⟶ (B⟦m⟧)⟦k⟧) ≃ (A ⟶ B⟦m⟧) :=
    ((shiftEquiv 𝒞 k).fullyFaithfulFunctor.homEquiv).symm
  have eIso : (B⟦m⟧)⟦k⟧ ≅ B⟦n⟧ :=
    (shiftFunctorAdd' 𝒞 m k n (by omega)).symm.app B
  have e2 : (A⟦k⟧ ⟶ B⟦n⟧) ≃ (A⟦k⟧ ⟶ (B⟦m⟧)⟦k⟧) :=
    Iso.homCongr (Iso.refl _) eIso.symm
  exact (e2.trans e1).subsingleton

private lemma subsingleton_shift_hom_zero {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [HasShift 𝒞 ℤ]
    (A B : 𝒞) (k : ℤ) (h : Subsingleton (A ⟶ B⟦k⟧)) :
    Subsingleton (A⟦-k⟧ ⟶ B) := by
  have h1 : Subsingleton (A⟦-k⟧ ⟶ B⟦(0 : ℤ)⟧) :=
    subsingleton_shift_hom A B (-k) k 0 (by omega) h
  have eIso : B⟦(0 : ℤ)⟧ ≅ B := (shiftFunctorZero 𝒞 ℤ).app B
  exact (Iso.homCongr (Iso.refl _) eIso.symm).subsingleton

private lemma subsingleton_shift_hom_from_zero {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [HasShift 𝒞 ℤ]
    (A B : 𝒞) (k : ℤ) (h : Subsingleton (A ⟶ B)) :
    Subsingleton (A⟦k⟧ ⟶ B⟦k⟧) := by
  have e1 : (A⟦k⟧ ⟶ B⟦k⟧) ≃ (A ⟶ B) :=
    ((shiftEquiv 𝒞 k).fullyFaithfulFunctor.homEquiv).symm
  exact e1.subsingleton

private lemma subsingleton_mid_yoneda {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞]
    [HasShift 𝒞 ℤ] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞]
    (T : Triangle 𝒞) (hT : T ∈ distTriang 𝒞) (X : 𝒞)
    (h1 : Subsingleton (T.obj₁ ⟶ X)) (h3 : Subsingleton (T.obj₃ ⟶ X)) :
    Subsingleton (T.obj₂ ⟶ X) := by
  refine ⟨fun f g => sub_eq_zero.mp ?_⟩
  have h0 : T.mor₁ ≫ (f - g) = 0 := Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ T hT (f - g) h0
  rw [hu, Subsingleton.elim u 0, comp_zero]

private lemma subsingleton_mid_coyoneda {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞]
    [HasShift 𝒞 ℤ] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞]
    (T : Triangle 𝒞) (hT : T ∈ distTriang 𝒞) (X : 𝒞)
    (h1 : Subsingleton (X ⟶ T.obj₁)) (h3 : Subsingleton (X ⟶ T.obj₃)) :
    Subsingleton (X ⟶ T.obj₂) := by
  refine ⟨fun f g => sub_eq_zero.mp ?_⟩
  have h0 : (f - g) ≫ T.mor₂ = 0 := Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ T hT (f - g) h0
  rw [hu, Subsingleton.elim u 0, zero_comp]

private lemma part1 {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞]
    (O_Y F I I_C Q : 𝒞) (T_I T_C : Triangle 𝒞)
    (hTI : T_I ∈ distTriang 𝒞)
    (hI₁ : T_I.obj₁ = I) (hI₂ : T_I.obj₂ = O_Y) (hI₃ : T_I.obj₃ = F)
    (hTC : T_C ∈ distTriang 𝒞)
    (hC₁ : T_C.obj₁ = I_C) (hC₂ : T_C.obj₂ = I) (hC₃ : T_C.obj₃ = Q⟦(-1 : ℤ)⟧)
    (hQO : ∀ i : ℤ, i ≤ 0 → Subsingleton (Q ⟶ O_Y⟦i⟧))
    (hICO : ∀ i : ℤ, i ≤ -1 → Subsingleton (I_C ⟶ O_Y⟦i⟧))
    (hQF : ∀ i : ℤ, i ≤ 0 → Subsingleton (Q ⟶ F⟦i⟧))
    (hICF : ∀ i : ℤ, i ≤ -1 → Subsingleton (I_C ⟶ F⟦i⟧))
    (i : ℤ) (hi : i ≤ -1) : Subsingleton (I ⟶ I⟦i⟧) := by
  have hIO : Subsingleton (I ⟶ O_Y⟦i⟧) := by
    have h1 : Subsingleton (T_C.obj₁ ⟶ O_Y⟦i⟧) := hC₁ ▸ hICO i hi
    have h3 : Subsingleton (T_C.obj₃ ⟶ O_Y⟦i⟧) :=
      hC₃ ▸ subsingleton_shift_hom Q O_Y (-1) (i + 1) i (by omega) (hQO (i + 1) (by omega))
    exact hC₂ ▸ subsingleton_mid_yoneda T_C hTC (O_Y⟦i⟧) h1 h3
  have hIF : Subsingleton (I ⟶ F⟦i - 1⟧) := by
    have h1 : Subsingleton (T_C.obj₁ ⟶ F⟦i - 1⟧) := hC₁ ▸ hICF (i - 1) (by omega)
    have h3 : Subsingleton (T_C.obj₃ ⟶ F⟦i - 1⟧) :=
      hC₃ ▸ subsingleton_shift_hom Q F (-1) i (i - 1) (by omega) (hQF i (by omega))
    exact hC₂ ▸ subsingleton_mid_yoneda T_C hTC (F⟦i - 1⟧) h1 h3
  have hF_shift : Subsingleton (I⟦-i⟧ ⟶ F⟦(-1 : ℤ)⟧) :=
    subsingleton_shift_hom I F (-i) (i - 1) (-1) (by omega) hIF
  have hO_shift : Subsingleton (I⟦-i⟧ ⟶ O_Y) :=
    subsingleton_shift_hom_zero I O_Y i hIO
  have hrot : T_I.invRotate ∈ distTriang 𝒞 := inv_rot_of_distTriang T_I hTI
  have hmid : Subsingleton (I⟦-i⟧ ⟶ T_I.invRotate.obj₂) :=
    subsingleton_mid_coyoneda T_I.invRotate hrot (I⟦-i⟧)
      (by change Subsingleton (I⟦-i⟧ ⟶ T_I.obj₃⟦(-1 : ℤ)⟧); rw [hI₃]; exact hF_shift)
      (by change Subsingleton (I⟦-i⟧ ⟶ T_I.obj₂); rw [hI₂]; exact hO_shift)
  have hmid' : Subsingleton (I⟦-i⟧ ⟶ I) := hI₁ ▸ hmid
  have hfinal : Subsingleton ((I⟦-i⟧)⟦i⟧ ⟶ I⟦i⟧) :=
    subsingleton_shift_hom_from_zero (I⟦-i⟧) I i hmid'
  have eI : I ≅ (I⟦-i⟧)⟦i⟧ :=
    ((shiftFunctorZero 𝒞 ℤ).app I).symm ≪≫
      (shiftFunctorAdd' 𝒞 (-i) i 0 (by omega)).app I
  exact (Iso.homCongr eI (Iso.refl _)).subsingleton

private lemma part2 {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] [Linear ℂ 𝒞]
    (O_Y F G I J I_D K : 𝒞)
    (T_I T_J T_D : Triangle 𝒞)
    (hI₁ : T_I.obj₁ = I) (hI₂ : T_I.obj₂ = O_Y) (hI₃ : T_I.obj₃ = F)
    (hJ₁ : T_J.obj₁ = J) (hJ₂ : T_J.obj₂ = O_Y) (hJ₃ : T_J.obj₃ = G)
    (hD₁ : T_D.obj₁ = I_D) (hD₂ : T_D.obj₂ = J) (hD₃ : T_D.obj₃ = K⟦(-1 : ℤ)⟧)
    (hTI : T_I ∈ distTriang 𝒞) (hTJ : T_J ∈ distTriang 𝒞) (hTD : T_D ∈ distTriang 𝒞)
    (hGO : Subsingleton (G ⟶ O_Y))
    (hGO1 : Subsingleton (G ⟶ O_Y⟦(1 : ℤ)⟧))
    (hKF : Subsingleton (K ⟶ F))
    (hIDF : Subsingleton (I_D ⟶ F⟦(-1 : ℤ)⟧)) :
    let fI : I ⟶ O_Y := eqToHom hI₁.symm ≫ T_I.mor₁ ≫ eqToHom hI₂
    let fJ : J ⟶ O_Y := eqToHom hJ₁.symm ≫ T_J.mor₁ ≫ eqToHom hJ₂
    Function.Bijective (fun β : O_Y ⟶ O_Y => fJ ≫ β) ∧
    (∃ natMap : (J ⟶ I) →+ (O_Y ⟶ O_Y),
      Function.Injective natMap ∧
      (∀ φ : J ⟶ I, fJ ≫ natMap φ = φ ≫ fI) ∧
      (∀ g : (J ⟶ I) →+ (O_Y ⟶ O_Y), (∀ φ : J ⟶ I, fJ ≫ g φ = φ ≫ fI) → g = natMap)) ∧
    (∀ hIJ : I = J, eqToHom hIJ ≫ fJ = fI →
      (∀ β : O_Y ⟶ O_Y, ∃ c : ℂ, β = c • 𝟙 O_Y) →
      ∀ φ : I ⟶ I, ∃ c : ℂ, φ = c • 𝟙 I) := by
  intro fI fJ
  subst hI₁ hI₂ hI₃ hJ₁ hJ₃ hD₁
  have hfI_eq : fI = T_I.mor₁ := by simp [fI]
  have hfJ_eq : fJ = T_J.mor₁ ≫ eqToHom hJ₂ := by simp [fJ]
  have hbij : Function.Bijective (fun β : T_I.obj₂ ⟶ T_I.obj₂ => fJ ≫ β) := by
    rw [hfJ_eq]
    constructor
    · intro β₁ β₂ h
      apply sub_eq_zero.mp
      have h0 : T_J.mor₁ ≫ (eqToHom hJ₂ ≫ (β₁ - β₂)) = 0 := by
        rw [Preadditive.comp_sub, Preadditive.comp_sub, sub_eq_zero]
        simpa [Category.assoc] using h
      obtain ⟨γ, hγ⟩ := Triangle.yoneda_exact₂ T_J hTJ (eqToHom hJ₂ ≫ (β₁ - β₂)) h0
      rw [hGO.elim γ 0, comp_zero] at hγ
      have := congrArg (fun u => eqToHom hJ₂.symm ≫ u) hγ
      simpa [← Category.assoc] using this
    · intro α
      have hrot : T_J.invRotate ∈ distTriang 𝒞 := inv_rot_of_distTriang T_J hTJ
      have hGm1 : Subsingleton (T_J.obj₃⟦(-1 : ℤ)⟧ ⟶ T_I.obj₂) :=
        subsingleton_shift_hom_zero T_J.obj₃ T_I.obj₂ 1 hGO1
      have hα0 : T_J.invRotate.mor₁ ≫ α = 0 := hGm1.elim _ _
      obtain ⟨β', hβ'⟩ := Triangle.yoneda_exact₂ T_J.invRotate hrot α hα0
      refine ⟨eqToHom hJ₂.symm ≫ β', ?_⟩
      change (T_J.mor₁ ≫ eqToHom hJ₂) ≫ (eqToHom hJ₂.symm ≫ β') = α
      have heq : (T_J.mor₁ ≫ eqToHom hJ₂) ≫ (eqToHom hJ₂.symm ≫ β') = T_J.mor₁ ≫ β' := by
        have hcomp : eqToHom hJ₂ ≫ eqToHom hJ₂.symm = 𝟙 T_J.obj₂ := by simp
        have h1 : (eqToHom hJ₂ ≫ eqToHom hJ₂.symm) ≫ β' = β' :=
          (congrArg (· ≫ β') hcomp).trans (Category.id_comp β')
        exact (Category.assoc T_J.mor₁ (eqToHom hJ₂) (eqToHom hJ₂.symm ≫ β')).trans
          (congrArg (T_J.mor₁ ≫ ·) ((Category.assoc (eqToHom hJ₂) (eqToHom hJ₂.symm) β').symm.trans h1))
      exact heq.trans hβ'.symm
  have hJF : Subsingleton (T_J.obj₁ ⟶ T_I.obj₃⟦(-1 : ℤ)⟧) := by
    have h3 : Subsingleton (T_D.obj₃ ⟶ T_I.obj₃⟦(-1 : ℤ)⟧) := by
      rw [hD₃]
      exact subsingleton_shift_hom_from_zero K T_I.obj₃ (-1) hKF
    have hmid : Subsingleton (T_D.obj₂ ⟶ T_I.obj₃⟦(-1 : ℤ)⟧) :=
      subsingleton_mid_yoneda T_D hTD (T_I.obj₃⟦(-1 : ℤ)⟧) hIDF h3
    haveI : Subsingleton (T_D.obj₂ ⟶ T_I.obj₃⟦(-1 : ℤ)⟧) := hmid
    exact (Iso.homCongr (eqToIso hD₂.symm) (Iso.refl _)).subsingleton
  have hinj_post : Function.Injective (fun φ : T_J.obj₁ ⟶ T_I.obj₁ => φ ≫ fI) := by
    rw [hfI_eq]
    intro φ₁ φ₂ h
    apply sub_eq_zero.mp
    have h0 : (φ₁ - φ₂) ≫ T_I.mor₁ = 0 := by rw [Preadditive.sub_comp, sub_eq_zero]; exact h
    have hrot : T_I.invRotate ∈ distTriang 𝒞 := inv_rot_of_distTriang T_I hTI
    obtain ⟨ψ, hψ⟩ := Triangle.coyoneda_exact₂ T_I.invRotate hrot (φ₁ - φ₂) h0
    have hψ0 : ψ = 0 := hJF.elim ψ 0
    exact hψ.trans ((congrArg (· ≫ T_I.invRotate.mor₁) hψ0).trans zero_comp)
  let preAdd : (T_I.obj₂ ⟶ T_I.obj₂) →+ (T_J.obj₁ ⟶ T_I.obj₂) :=
    AddMonoidHom.mk' (fun β => fJ ≫ β) (fun a b => Preadditive.comp_add _ _ _ _ _ _)
  let preEquiv : (T_I.obj₂ ⟶ T_I.obj₂) ≃+ (T_J.obj₁ ⟶ T_I.obj₂) :=
    AddEquiv.ofBijective preAdd hbij
  let postAdd : (T_J.obj₁ ⟶ T_I.obj₁) →+ (T_J.obj₁ ⟶ T_I.obj₂) :=
    AddMonoidHom.mk' (fun φ => φ ≫ fI) (fun a b => Preadditive.add_comp _ _ _ _ _ _)
  let natMap : (T_J.obj₁ ⟶ T_I.obj₁) →+ (T_I.obj₂ ⟶ T_I.obj₂) := preEquiv.symm.toAddMonoidHom.comp postAdd
  have hcompat : ∀ φ : T_J.obj₁ ⟶ T_I.obj₁, fJ ≫ natMap φ = φ ≫ fI :=
    fun φ => preEquiv.apply_symm_apply (φ ≫ fI)
  have hnat_inj : Function.Injective natMap := preEquiv.symm.injective.comp hinj_post
  have hnat_uniq : ∀ g : (T_J.obj₁ ⟶ T_I.obj₁) →+ (T_I.obj₂ ⟶ T_I.obj₂),
      (∀ φ : T_J.obj₁ ⟶ T_I.obj₁, fJ ≫ g φ = φ ≫ fI) → g = natMap := fun g hg =>
    AddMonoidHom.ext fun φ => hbij.1 ((hg φ).trans (hcompat φ).symm)
  refine ⟨hbij, ⟨natMap, hnat_inj, hcompat, hnat_uniq⟩, ?_⟩
  intro hIJ hfEq hscal φ
  let ψ : T_J.obj₁ ⟶ T_I.obj₁ := eqToHom hIJ.symm ≫ φ
  obtain ⟨c, hc⟩ := hscal (natMap ψ)
  refine ⟨c, ?_⟩
  have hcomp : ψ ≫ fI = (eqToHom hIJ.symm ≫ (c • 𝟙 T_I.obj₁)) ≫ fI := by
    calc ψ ≫ fI = fJ ≫ natMap ψ := (hcompat ψ).symm
      _ = fJ ≫ (c • 𝟙 T_I.obj₂) := by rw [hc]
      _ = c • fJ := by rw [Linear.comp_smul, Category.comp_id]
      _ = eqToHom hIJ.symm ≫ (eqToHom hIJ ≫ (c • fJ)) := by simp [← Category.assoc]
      _ = eqToHom hIJ.symm ≫ (c • (eqToHom hIJ ≫ fJ)) := by simp [Linear.comp_smul]
      _ = eqToHom hIJ.symm ≫ (c • fI) := by rw [hfEq]
      _ = (eqToHom hIJ.symm ≫ (c • 𝟙 T_I.obj₁)) ≫ fI := by simp [Linear.smul_comp]
  have hψeq : ψ = eqToHom hIJ.symm ≫ (c • 𝟙 T_I.obj₁) := hinj_post hcomp
  have := congrArg (fun u => eqToHom hIJ ≫ u) hψeq
  simpa [ψ, ← Category.assoc] using this

/-! ### Part 3: Concrete all-nonzero realization in `HomotopyCategory (ModuleCat (T2C × ℂ))` -/

private abbrev R : Type := T2C × ℂ

private structure S1Mod where
  val : ℂ

private lemma S1Mod.ext {a b : S1Mod} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg S1Mod.mk h

private instance : AddCommGroup S1Mod where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨(n : ℂ) * a.val⟩
  zsmul z a := ⟨(z : ℂ) * a.val⟩
  nsmul_zero a := S1Mod.ext (by change ((0 : ℕ) : ℂ) * a.val = 0; simp)
  nsmul_succ n a := S1Mod.ext (by change ((n + 1 : ℕ) : ℂ) * a.val = (n : ℂ) * a.val + a.val; push_cast; ring)
  zsmul_zero' a := S1Mod.ext (by change ((0 : ℤ) : ℂ) * a.val = 0; simp)
  zsmul_succ' n a := S1Mod.ext (by change ((Int.ofNat n.succ : ℂ) * a.val) = (Int.ofNat n : ℂ) * a.val + a.val; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring)
  zsmul_neg' n a := S1Mod.ext (by change ((Int.negSucc n : ℂ) * a.val) = -((Int.ofNat n.succ : ℂ) * a.val); rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring)
  add_assoc a b c := S1Mod.ext (add_assoc _ _ _)
  zero_add a := S1Mod.ext (zero_add _)
  add_zero a := S1Mod.ext (add_zero _)
  neg_add_cancel a := S1Mod.ext (neg_add_cancel _)
  add_comm a b := S1Mod.ext (add_comm _ _)
  sub_eq_add_neg a b := S1Mod.ext (sub_eq_add_neg _ _)

private instance : Module ℂ S1Mod where
  smul c a := ⟨c * a.val⟩
  one_smul _ := S1Mod.ext (one_mul _)
  mul_smul _ _ _ := S1Mod.ext (mul_assoc _ _ _)
  smul_zero _ := S1Mod.ext (mul_zero _)
  smul_add _ _ _ := S1Mod.ext (mul_add _ _ _)
  add_smul _ _ _ := S1Mod.ext (add_mul _ _ _)
  zero_smul _ := S1Mod.ext (zero_mul _)

private instance : Module R S1Mod where
  smul r x := ⟨r.1.val 0 0 * x.val⟩
  one_smul x := S1Mod.ext (by change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * x.val = x.val; simp)
  mul_smul r s x := S1Mod.ext (by
    change (r.1.val * s.1.val) 0 0 * x.val = r.1.val 0 0 * (s.1.val 0 0 * x.val)
    have hs : s.1.val 1 0 = 0 := s.1.property
    simp [Matrix.mul_apply, Fin.sum_univ_two, hs, mul_assoc])
  smul_zero _ := S1Mod.ext (mul_zero _)
  smul_add _ _ _ := S1Mod.ext (mul_add _ _ _)
  add_smul _ _ _ := S1Mod.ext (add_mul _ _ _)
  zero_smul _ := S1Mod.ext (zero_mul _)

private instance : SMulCommClass R ℂ S1Mod :=
  ⟨fun r c x => S1Mod.ext (by change r.1.val 0 0 * (c * x.val) = c * (r.1.val 0 0 * x.val); ring)⟩

private structure S3Mod where
  val : ℂ

private lemma S3Mod.ext {a b : S3Mod} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg S3Mod.mk h

private instance : AddCommGroup S3Mod where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨(n : ℂ) * a.val⟩
  zsmul z a := ⟨(z : ℂ) * a.val⟩
  nsmul_zero a := S3Mod.ext (by change ((0 : ℕ) : ℂ) * a.val = 0; simp)
  nsmul_succ n a := S3Mod.ext (by change ((n + 1 : ℕ) : ℂ) * a.val = (n : ℂ) * a.val + a.val; push_cast; ring)
  zsmul_zero' a := S3Mod.ext (by change ((0 : ℤ) : ℂ) * a.val = 0; simp)
  zsmul_succ' n a := S3Mod.ext (by change ((Int.ofNat n.succ : ℂ) * a.val) = (Int.ofNat n : ℂ) * a.val + a.val; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring)
  zsmul_neg' n a := S3Mod.ext (by change ((Int.negSucc n : ℂ) * a.val) = -((Int.ofNat n.succ : ℂ) * a.val); rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring)
  add_assoc a b c := S3Mod.ext (add_assoc _ _ _)
  zero_add a := S3Mod.ext (zero_add _)
  add_zero a := S3Mod.ext (add_zero _)
  neg_add_cancel a := S3Mod.ext (neg_add_cancel _)
  add_comm a b := S3Mod.ext (add_comm _ _)
  sub_eq_add_neg a b := S3Mod.ext (sub_eq_add_neg _ _)

private instance : Module ℂ S3Mod where
  smul c a := ⟨c * a.val⟩
  one_smul _ := S3Mod.ext (one_mul _)
  mul_smul _ _ _ := S3Mod.ext (mul_assoc _ _ _)
  smul_zero _ := S3Mod.ext (mul_zero _)
  smul_add _ _ _ := S3Mod.ext (mul_add _ _ _)
  add_smul _ _ _ := S3Mod.ext (add_mul _ _ _)
  zero_smul _ := S3Mod.ext (zero_mul _)

private instance : Module R S3Mod where
  smul r x := ⟨r.2 * x.val⟩
  one_smul _ := S3Mod.ext (one_mul _)
  mul_smul _ _ _ := S3Mod.ext (mul_assoc _ _ _)
  smul_zero _ := S3Mod.ext (mul_zero _)
  smul_add _ _ _ := S3Mod.ext (mul_add _ _ _)
  add_smul _ _ _ := S3Mod.ext (add_mul _ _ _)
  zero_smul _ := S3Mod.ext (zero_mul _)

private instance : SMulCommClass R ℂ S3Mod :=
  ⟨fun r c x => S3Mod.ext (by change r.2 * (c * x.val) = c * (r.2 * x.val); ring)⟩

private structure P2Mod where
  fst : ℂ
  snd : ℂ

private lemma P2Mod.ext {a b : P2Mod} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; dsimp at h1 h2; subst h1; subst h2; rfl

private instance : AddCommGroup P2Mod where
  zero := ⟨0, 0⟩
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨(n : ℂ) * a.fst, (n : ℂ) * a.snd⟩
  zsmul z a := ⟨(z : ℂ) * a.fst, (z : ℂ) * a.snd⟩
  nsmul_zero a := P2Mod.ext (by change ((0 : ℕ) : ℂ) * a.fst = 0; simp) (by change ((0 : ℕ) : ℂ) * a.snd = 0; simp)
  nsmul_succ n a := P2Mod.ext
    (by change ((n + 1 : ℕ) : ℂ) * a.fst = (n : ℂ) * a.fst + a.fst; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℂ) * a.snd = (n : ℂ) * a.snd + a.snd; push_cast; ring)
  zsmul_zero' a := P2Mod.ext (by change ((0 : ℤ) : ℂ) * a.fst = 0; simp) (by change ((0 : ℤ) : ℂ) * a.snd = 0; simp)
  zsmul_succ' n a := P2Mod.ext
    (by change ((Int.ofNat n.succ : ℂ) * a.fst) = (Int.ofNat n : ℂ) * a.fst + a.fst; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring)
    (by change ((Int.ofNat n.succ : ℂ) * a.snd) = (Int.ofNat n : ℂ) * a.snd + a.snd; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring)
  zsmul_neg' n a := P2Mod.ext
    (by change ((Int.negSucc n : ℂ) * a.fst) = -((Int.ofNat n.succ : ℂ) * a.fst); rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring)
    (by change ((Int.negSucc n : ℂ) * a.snd) = -((Int.ofNat n.succ : ℂ) * a.snd); rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring)
  add_assoc a b c := P2Mod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := P2Mod.ext (zero_add _) (zero_add _)
  add_zero a := P2Mod.ext (add_zero _) (add_zero _)
  neg_add_cancel a := P2Mod.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := P2Mod.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := P2Mod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private instance : Module ℂ P2Mod where
  smul c a := ⟨c * a.fst, c * a.snd⟩
  one_smul _ := P2Mod.ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := P2Mod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := P2Mod.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := P2Mod.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := P2Mod.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := P2Mod.ext (zero_mul _) (zero_mul _)

private instance : Module R P2Mod where
  smul r p := ⟨r.1.val 0 0 * p.fst + r.1.val 0 1 * p.snd, r.1.val 1 1 * p.snd⟩
  one_smul p := P2Mod.ext
    (by change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * p.fst + (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * p.snd = p.fst; simp)
    (by change (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * p.snd = p.snd; simp)
  mul_smul r s p := by
    have hr : r.1.val 1 0 = 0 := r.1.property
    have hs : s.1.val 1 0 = 0 := s.1.property
    refine P2Mod.ext ?_ ?_
    · change (r.1.val * s.1.val) 0 0 * p.fst + (r.1.val * s.1.val) 0 1 * p.snd =
        r.1.val 0 0 * (s.1.val 0 0 * p.fst + s.1.val 0 1 * p.snd) +
        r.1.val 0 1 * (s.1.val 1 1 * p.snd)
      simp [Matrix.mul_apply, Fin.sum_univ_two, hs]; ring
    · change (r.1.val * s.1.val) 1 1 * p.snd = r.1.val 1 1 * (s.1.val 1 1 * p.snd)
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr]; ring
  smul_zero r := P2Mod.ext (by change r.1.val 0 0 * 0 + r.1.val 0 1 * 0 = 0; ring)
    (by change r.1.val 1 1 * 0 = 0; ring)
  smul_add r p q := P2Mod.ext
    (by change r.1.val 0 0 * (p.fst + q.fst) + r.1.val 0 1 * (p.snd + q.snd) =
          (r.1.val 0 0 * p.fst + r.1.val 0 1 * p.snd) + (r.1.val 0 0 * q.fst + r.1.val 0 1 * q.snd); ring)
    (by change r.1.val 1 1 * (p.snd + q.snd) = r.1.val 1 1 * p.snd + r.1.val 1 1 * q.snd; ring)
  add_smul r s p := P2Mod.ext
    (by change (r.1.val 0 0 + s.1.val 0 0) * p.fst + (r.1.val 0 1 + s.1.val 0 1) * p.snd =
          (r.1.val 0 0 * p.fst + r.1.val 0 1 * p.snd) + (s.1.val 0 0 * p.fst + s.1.val 0 1 * p.snd); ring)
    (by change (r.1.val 1 1 + s.1.val 1 1) * p.snd = r.1.val 1 1 * p.snd + s.1.val 1 1 * p.snd; ring)
  zero_smul p := P2Mod.ext
    (by change (0 : ℂ) * p.fst + 0 * p.snd = 0; ring)
    (by change (0 : ℂ) * p.snd = 0; ring)

private instance : SMulCommClass R ℂ P2Mod :=
  ⟨fun r c p => P2Mod.ext
    (by change r.1.val 0 0 * (c * p.fst) + r.1.val 0 1 * (c * p.snd) =
          c * (r.1.val 0 0 * p.fst + r.1.val 0 1 * p.snd); ring)
    (by change r.1.val 1 1 * (c * p.snd) = c * (r.1.val 1 1 * p.snd); ring)⟩

private def e11 : R := (⟨!![1, 0; 0, 0], rfl⟩, 0)
private def e22 : R := (⟨!![0, 0; 0, 1], rfl⟩, 0)
private def e12 : R := (⟨!![0, 1; 0, 0], rfl⟩, 0)
private def scalR (c : ℂ) : R := (⟨!![c, 0; 0, c], rfl⟩, c)

private def iotaLin : S1Mod →ₗ[R] P2Mod where
  toFun x := ⟨x.val, 0⟩
  map_add' x y := P2Mod.ext rfl (add_zero 0).symm
  map_smul' r x := P2Mod.ext
    (by change r.1.val 0 0 * x.val = r.1.val 0 0 * x.val + r.1.val 0 1 * 0; ring)
    (by change (0 : ℂ) = r.1.val 1 1 * 0; ring)

private lemma iota_inj : Function.Injective iotaLin := fun a b h => S1Mod.ext (congrArg P2Mod.fst h)

private lemma end_P2_scalar (φ : P2Mod →ₗ[R] P2Mod) :
    ∃ c : ℂ, φ = c • (LinearMap.id : P2Mod →ₗ[R] P2Mod) := by
  let c : ℂ := (φ ⟨0, 1⟩).snd
  have h01 : φ ⟨0, 1⟩ = ⟨0, c⟩ := by
    have he := φ.map_smul e22 ⟨0, 1⟩
    have hfix : e22 • (⟨0, 1⟩ : P2Mod) = ⟨0, 1⟩ :=
      P2Mod.ext (by simp [HSMul.hSMul, SMul.smul, e22]) (by simp [HSMul.hSMul, SMul.smul, e22])
    rw [hfix] at he
    have hrhs : e22 • φ ⟨0, 1⟩ = ⟨0, (φ ⟨0, 1⟩).snd⟩ :=
      P2Mod.ext (by simp [HSMul.hSMul, SMul.smul, e22]) (by simp [HSMul.hSMul, SMul.smul, e22])
    rw [hrhs] at he
    exact he
  have h10 : φ ⟨1, 0⟩ = ⟨c, 0⟩ := by
    have he := φ.map_smul e12 ⟨0, 1⟩
    have hfix : e12 • (⟨0, 1⟩ : P2Mod) = ⟨1, 0⟩ :=
      P2Mod.ext (by simp [HSMul.hSMul, SMul.smul, e12]) (by simp [HSMul.hSMul, SMul.smul, e12])
    rw [hfix, h01] at he
    have hrhs : e12 • (⟨0, c⟩ : P2Mod) = ⟨c, 0⟩ :=
      P2Mod.ext (by simp [HSMul.hSMul, SMul.smul, e12]) (by simp [HSMul.hSMul, SMul.smul, e12])
    rw [hrhs] at he
    exact he
  refine ⟨c, LinearMap.ext fun p => ?_⟩
  have hdecomp : p = scalR p.fst • (⟨1, 0⟩ : P2Mod) + scalR p.snd • (⟨0, 1⟩ : P2Mod) :=
    P2Mod.ext
      (by change p.fst = (scalR p.fst).1.val 0 0 * 1 + (scalR p.fst).1.val 0 1 * 0 + ((scalR p.snd).1.val 0 0 * 0 + (scalR p.snd).1.val 0 1 * 1); simp [scalR])
      (by change p.snd = (scalR p.fst).1.val 1 1 * 0 + (scalR p.snd).1.val 1 1 * 1; simp [scalR])
  rw [hdecomp, map_add, map_smul, map_smul, h10, h01]
  exact P2Mod.ext
    (by change (scalR p.fst).1.val 0 0 * c + (scalR p.fst).1.val 0 1 * 0 + ((scalR p.snd).1.val 0 0 * 0 + (scalR p.snd).1.val 0 1 * c) = c * ((scalR p.fst).1.val 0 0 * 1 + (scalR p.fst).1.val 0 1 * 0 + ((scalR p.snd).1.val 0 0 * 0 + (scalR p.snd).1.val 0 1 * 1)); simp [scalR]; ring)
    (by change (scalR p.fst).1.val 1 1 * 0 + (scalR p.snd).1.val 1 1 * c = c * ((scalR p.fst).1.val 1 1 * 0 + (scalR p.snd).1.val 1 1 * 1); simp [scalR]; ring)

private lemma hom_S1_P2_scalar (φ : S1Mod →ₗ[R] P2Mod) : ∃ c : ℂ, φ = c • iotaLin := by
  let c : ℂ := (φ ⟨1⟩).fst
  have h1 : φ ⟨1⟩ = ⟨c, 0⟩ := by
    have he := φ.map_smul e11 ⟨1⟩
    have hfix : e11 • (⟨1⟩ : S1Mod) = ⟨1⟩ := S1Mod.ext (by simp [HSMul.hSMul, SMul.smul, e11])
    rw [hfix] at he
    have hrhs : e11 • φ ⟨1⟩ = ⟨(φ ⟨1⟩).fst, 0⟩ :=
      P2Mod.ext (by simp [HSMul.hSMul, SMul.smul, e11]) (by simp [HSMul.hSMul, SMul.smul, e11])
    rw [hrhs] at he
    exact he
  refine ⟨c, LinearMap.ext fun x => ?_⟩
  have hx : x = scalR x.val • (⟨1⟩ : S1Mod) := S1Mod.ext (by simp [HSMul.hSMul, SMul.smul, scalR])
  rw [hx, map_smul, h1]
  exact P2Mod.ext (by simp [HSMul.hSMul, SMul.smul, scalR, iotaLin]; ring)
    (by simp [HSMul.hSMul, SMul.smul, scalR, iotaLin])

private lemma end_S1_scalar (φ : S1Mod →ₗ[R] S1Mod) :
    ∃ c : ℂ, φ = c • (LinearMap.id : S1Mod →ₗ[R] S1Mod) := by
  let c : ℂ := (φ ⟨1⟩).val
  refine ⟨c, LinearMap.ext fun x => ?_⟩
  have hx : x = scalR x.val • (⟨1⟩ : S1Mod) := S1Mod.ext (by simp [HSMul.hSMul, SMul.smul, scalR])
  rw [hx, map_smul]
  apply S1Mod.ext
  simp [HSMul.hSMul, SMul.smul, scalR]; ring

private lemma hom_S3_P2_zero (φ : S3Mod →ₗ[R] P2Mod) : φ = 0 := by
  apply LinearMap.ext; intro x
  have hx : x = ((0 : T2C), x.val) • (⟨1⟩ : S3Mod) :=
    S3Mod.ext (by change x.val = x.val * 1; ring)
  rw [hx, map_smul]
  exact P2Mod.ext (by change _ = 0; simp [HSMul.hSMul, SMul.smul])
    (by change _ = 0; simp [HSMul.hSMul, SMul.smul])

private lemma hom_S3_S1_zero (φ : S3Mod →ₗ[R] S1Mod) : φ = 0 := by
  apply LinearMap.ext; intro x
  have hx : x = ((0 : T2C), x.val) • (⟨1⟩ : S3Mod) :=
    S3Mod.ext (by change x.val = x.val * 1; ring)
  rw [hx, map_smul]
  apply S1Mod.ext
  change (0 : ℂ) * _ = 0; ring

private lemma hom_S3_S1_sub : Subsingleton (S3Mod →ₗ[R] S1Mod) :=
  ⟨fun a b => (hom_S3_S1_zero a).trans (hom_S3_S1_zero b).symm⟩

private lemma hom_S3_P2_sub : Subsingleton (S3Mod →ₗ[R] P2Mod) :=
  ⟨fun a b => (hom_S3_P2_zero a).trans (hom_S3_P2_zero b).symm⟩

private abbrev 𝒜 := ModuleCat.{0} R
private abbrev 𝒞 := HomotopyCategory 𝒜 (ComplexShape.up ℤ)
private noncomputable abbrev Q : CochainComplex 𝒜 ℤ ⥤ 𝒞 := HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)
private noncomputable def S1obj : 𝒜 := ModuleCat.of R S1Mod
private noncomputable def S3obj : 𝒜 := ModuleCat.of R S3Mod
private noncomputable def P2obj : 𝒜 := ModuleCat.of R P2Mod
private noncomputable def iotaHom : S1obj ⟶ P2obj := ModuleCat.ofHom iotaLin

private noncomputable def single0 (M : 𝒜) : CochainComplex 𝒜 ℤ := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj M
private noncomputable def OYc : CochainComplex 𝒜 ℤ := single0 P2obj
private noncomputable def Ic : CochainComplex 𝒜 ℤ := single0 S1obj
private noncomputable def S3c : CochainComplex 𝒜 ℤ := single0 S3obj
private noncomputable def Jc : CochainComplex 𝒜 ℤ := Ic ⊞ S3c⟦(-1 : ℤ)⟧
private noncomputable def fIc : Ic ⟶ OYc := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).map iotaHom
private lemma fIc_f_0_hom :
    fIc.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj).hom =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj).hom ≫ iotaHom := by
  let eS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj
  let eP := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj
  have h : fIc.f 0 = eS.hom ≫ iotaHom ≫ eP.inv :=
    HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 iotaHom
  exact (congrArg (· ≫ eP.hom) h).trans
    ((Category.assoc eS.hom (iotaHom ≫ eP.inv) eP.hom).trans
      (congrArg (eS.hom ≫ ·)
        ((Category.assoc iotaHom eP.inv eP.hom).trans
          ((congrArg (iotaHom ≫ ·) eP.inv_hom_id).trans (Category.comp_id iotaHom)))))
private lemma fIc_f_0_inv :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj).inv ≫ fIc.f 0 =
      iotaHom ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj).inv := by
  let eS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj
  let eP := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj
  have h : fIc.f 0 = eS.hom ≫ iotaHom ≫ eP.inv :=
    HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 iotaHom
  exact (congrArg (eS.inv ≫ ·) h).trans
    ((Category.assoc eS.inv eS.hom (iotaHom ≫ eP.inv)).symm.trans
      ((congrArg (· ≫ iotaHom ≫ eP.inv) eS.inv_hom_id).trans (Category.id_comp _)))
private noncomputable def fJc : Jc ⟶ OYc := biprod.desc fIc 0
private noncomputable def Fc : CochainComplex 𝒜 ℤ := CochainComplex.mappingCone fIc
private noncomputable def Gc : CochainComplex 𝒜 ℤ := CochainComplex.mappingCone fJc

private lemma single0_isZero_of_ne (M : 𝒜) (i : ℤ) (hi : i ≠ 0) : IsZero ((single0 M).X i) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi

private lemma single0_shift_isZero_of_ne (M : 𝒜) (k i : ℤ) (hi : i + k ≠ 0) :
    IsZero ((single0 M⟦k⟧).X i) := by
  have e : (single0 M⟦k⟧).X i ≅ (single0 M).X (i + k) :=
    CochainComplex.shiftFunctorObjXIso (single0 M) k i (i + k) rfl
  exact e.isZero_iff.mpr (single0_isZero_of_ne M (i + k) hi)

private lemma Jc_isZero_of_ne (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) : IsZero (Jc.X i) := by
  have hL : IsZero (Ic.X i) := single0_isZero_of_ne S1obj i h0
  have hR : IsZero ((S3c⟦(-1 : ℤ)⟧).X i) := single0_shift_isZero_of_ne S3obj (-1) i (by omega)
  have e : Jc.X i ≅ Ic.X i ⊞ (S3c⟦(-1 : ℤ)⟧).X i :=
    (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) i).mapBiprod Ic (S3c⟦(-1 : ℤ)⟧)
  exact e.isZero_iff.mpr ((biprod_isZero_iff _ _).mpr ⟨hL, hR⟩)

private lemma Fc_isZero_of_ne (i : ℤ) (h0 : i ≠ 0) (hm1 : i ≠ -1) : IsZero (Fc.X i) := by
  change IsZero ((CochainComplex.mappingCone fIc).X i)
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨single0_isZero_of_ne S1obj (i + 1) (by omega), single0_isZero_of_ne P2obj i h0⟩

private lemma Gc_isZero_of_ne (i : ℤ) (h0 : i ≠ 0) (hm1 : i ≠ -1) : IsZero (Gc.X i) := by
  change IsZero ((CochainComplex.mappingCone fJc).X i)
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨Jc_isZero_of_ne (i + 1) (by omega) (by omega), single0_isZero_of_ne P2obj i h0⟩

private lemma hom_of_isZero_X {X Y : CochainComplex 𝒜 ℤ} (f : X ⟶ Y)
    (h : ∀ i : ℤ, IsZero (X.X i) ∨ IsZero (Y.X i)) : f = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  rcases h i with hx | hy
  · exact hx.eq_of_src _ _
  · exact hy.eq_of_tgt _ _

private lemma S1_ne_zero : ¬ IsZero (Q.obj Ic) := by
  intro hz
  let H : Homotopy (𝟙 Ic) 0 :=
    HomotopyCategory.homotopyOfEq (𝟙 Ic) 0
      (by rw [Q.map_id, Q.map_zero]; exact hz.eq_of_src _ _)
  have hc := H.comm 0
  have hd1 : dNext 0 H.hom = 0 := by
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      (single0_isZero_of_ne S1obj 1 (by decide)).eq_of_tgt (Ic.d 0 1) 0]
    exact zero_comp
  have hd2 : prevD 0 H.hom = 0 := by
    rw [prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
      (single0_isZero_of_ne S1obj (-1) (by decide)).eq_of_src (Ic.d (-1) 0) 0]
    exact comp_zero
  rw [hd1, hd2, add_zero, zero_add] at hc
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj
  have h10 : 𝟙 S1obj = 0 := by
    have := congrArg (fun u => e.inv ≫ u ≫ e.hom) hc
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply,
      Category.id_comp, comp_zero, zero_comp, e.inv_hom_id] at this
    exact this
  have hpt : (ModuleCat.Hom.hom (𝟙 S1obj) (⟨1⟩ : S1Mod)).val =
      (ModuleCat.Hom.hom (0 : S1obj ⟶ S1obj) (⟨1⟩ : S1Mod)).val :=
    congrArg (fun u : S1obj ⟶ S1obj => (ModuleCat.Hom.hom u (⟨1⟩ : S1Mod)).val) h10
  exact (one_ne_zero : (1 : ℂ) ≠ 0) hpt

private lemma P2_ne_zero : ¬ IsZero (Q.obj OYc) := by
  intro hz
  let H : Homotopy (𝟙 OYc) 0 :=
    HomotopyCategory.homotopyOfEq (𝟙 OYc) 0
      (by rw [Q.map_id, Q.map_zero]; exact hz.eq_of_src _ _)
  have hc := H.comm 0
  have hd1 : dNext 0 H.hom = 0 := by
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      (single0_isZero_of_ne P2obj 1 (by decide)).eq_of_tgt (OYc.d 0 1) 0]
    exact zero_comp
  have hd2 : prevD 0 H.hom = 0 := by
    rw [prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
      (single0_isZero_of_ne P2obj (-1) (by decide)).eq_of_src (OYc.d (-1) 0) 0]
    exact comp_zero
  rw [hd1, hd2, add_zero, zero_add] at hc
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj
  have h10 : 𝟙 P2obj = 0 := by
    have := congrArg (fun u => e.inv ≫ u ≫ e.hom) hc
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply,
      Category.id_comp, comp_zero, zero_comp, e.inv_hom_id] at this
    exact this
  have hpt : (ModuleCat.Hom.hom (𝟙 P2obj) (⟨1, 0⟩ : P2Mod)).fst =
      (ModuleCat.Hom.hom (0 : P2obj ⟶ P2obj) (⟨1, 0⟩ : P2Mod)).fst :=
    congrArg (fun u : P2obj ⟶ P2obj => (ModuleCat.Hom.hom u (⟨1, 0⟩ : P2Mod)).fst) h10
  exact (one_ne_zero : (1 : ℂ) ≠ 0) hpt

private lemma S3_ne_zero : ¬ IsZero (Q.obj S3c) := by
  intro hz
  let H : Homotopy (𝟙 S3c) 0 :=
    HomotopyCategory.homotopyOfEq (𝟙 S3c) 0
      (by rw [Q.map_id, Q.map_zero]; exact hz.eq_of_src _ _)
  have hc := H.comm 0
  have hd1 : dNext 0 H.hom = 0 := by
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      (single0_isZero_of_ne S3obj 1 (by decide)).eq_of_tgt (S3c.d 0 1) 0]
    exact zero_comp
  have hd2 : prevD 0 H.hom = 0 := by
    rw [prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
      (single0_isZero_of_ne S3obj (-1) (by decide)).eq_of_src (S3c.d (-1) 0) 0]
    exact comp_zero
  rw [hd1, hd2, add_zero, zero_add] at hc
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S3obj
  have h10 : 𝟙 S3obj = 0 := by
    have := congrArg (fun u => e.inv ≫ u ≫ e.hom) hc
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply,
      Category.id_comp, comp_zero, zero_comp, e.inv_hom_id] at this
    exact this
  have hpt : (ModuleCat.Hom.hom (𝟙 S3obj) (⟨1⟩ : S3Mod)).val =
      (ModuleCat.Hom.hom (0 : S3obj ⟶ S3obj) (⟨1⟩ : S3Mod)).val :=
    congrArg (fun u : S3obj ⟶ S3obj => (ModuleCat.Hom.hom u (⟨1⟩ : S3Mod)).val) h10
  exact (one_ne_zero : (1 : ℂ) ≠ 0) hpt

private noncomputable def single0_shift_hom_eq (M : 𝒜) (k : ℤ) :
    (single0 M⟦k⟧).X (-k) ≅ M :=
  CochainComplex.shiftFunctorObjXIso (single0 M) k (-k) 0 (by omega) ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M

private lemma J_ne_zero : ¬ IsZero (Q.obj Jc) := by
  intro hz
  have hf0 : Q.map (biprod.fst : Jc ⟶ Ic) = 0 := hz.eq_of_src _ 0
  have h10 : 𝟙 (Q.obj Ic) = 0 := by
    calc 𝟙 (Q.obj Ic) = Q.map (biprod.inl ≫ biprod.fst : Ic ⟶ Ic) := by simp
      _ = Q.map (biprod.inl : Ic ⟶ Jc) ≫ Q.map (biprod.fst : Jc ⟶ Ic) := Q.map_comp _ _
      _ = Q.map (biprod.inl : Ic ⟶ Jc) ≫ 0 := congrArg (Q.map (biprod.inl : Ic ⟶ Jc) ≫ ·) hf0
      _ = 0 := comp_zero
  exact S1_ne_zero ((IsZero.iff_id_eq_zero _).mpr h10)

private lemma F_ne_zero : ¬ IsZero (Q.obj Fc) := by
  intro hz
  let H : Homotopy (𝟙 Fc) 0 :=
    HomotopyCategory.homotopyOfEq (𝟙 Fc) 0
      (by rw [Q.map_id, Q.map_zero]; exact hz.eq_of_src _ _)
  have hc := H.comm 0
  have hd1 : dNext 0 H.hom = 0 := by
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      (Fc_isZero_of_ne 1 (by decide) (by decide)).eq_of_tgt (Fc.d 0 1) 0]
    exact zero_comp
  rw [hd1, zero_add] at hc
  have hp : prevD 0 H.hom = H.hom 0 (-1) ≫ Fc.d (-1) 0 :=
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
  rw [hp] at hc
  have hcomp :
      HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫
        HomologicalComplex.homotopyCofiber.sndX fIc 0 =
      HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫
        H.hom 0 (-1) ≫ HomologicalComplex.homotopyCofiber.d fIc (-1) 0 ≫
        HomologicalComplex.homotopyCofiber.sndX fIc 0 := by
    have := congrArg (fun u =>
      HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫ u ≫
        HomologicalComplex.homotopyCofiber.sndX fIc 0) hc
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply,
      Category.id_comp, add_zero, Category.assoc] at this
    exact this
  have hOyD : OYc.d (-1) 0 = 0 :=
    (single0_isZero_of_ne P2obj (-1) (by decide)).eq_of_src _ _
  have hdsnd : HomologicalComplex.homotopyCofiber.d fIc (-1) 0 ≫
        HomologicalComplex.homotopyCofiber.sndX fIc 0 =
      HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ fIc.f 0 := by
    have := HomologicalComplex.homotopyCofiber.d_sndX fIc (-1) 0
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    rw [hOyD, comp_zero, add_zero] at this
    exact this
  let eP := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj
  let eS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj
  have h1eq : 𝟙 P2obj =
      (eP.inv ≫ HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫ H.hom 0 (-1) ≫
        HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ eS.hom) ≫ iotaHom := by
    have hstep := congrArg (fun v => HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫ H.hom 0 (-1) ≫ v) hdsnd
    have hcomp' : 𝟙 (OYc.X 0) =
        HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫ H.hom 0 (-1) ≫
          HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ fIc.f 0 := by
      have h0 : HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫
          HomologicalComplex.homotopyCofiber.sndX fIc 0 = 𝟙 (OYc.X 0) :=
        HomologicalComplex.homotopyCofiber.inrX_sndX fIc 0
      exact h0.symm.trans (hcomp.trans hstep)
    have hf0 : fIc.f 0 ≫ eP.hom = eS.hom ≫ iotaHom := fIc_f_0_hom
    let m : P2obj ⟶ S1obj :=
      eP.inv ≫ HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫ H.hom 0 (-1) ≫
        HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ eS.hom
    have hL : eP.inv ≫ 𝟙 (OYc.X 0) ≫ eP.hom = 𝟙 P2obj :=
      (congrArg (eP.inv ≫ ·) (Category.id_comp eP.hom)).trans eP.inv_hom_id
    have hR : eP.inv ≫ (HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫ H.hom 0 (-1) ≫
        HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ fIc.f 0) ≫ eP.hom = m ≫ iotaHom := by
      have s1 := congrArg (fun v => eP.inv ≫ HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫
        H.hom 0 (-1) ≫ HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ v) hf0
      dsimp only [m]
      simp only [Category.assoc] at s1 ⊢
      exact s1
    exact hL.symm.trans ((congrArg (fun u => eP.inv ≫ u ≫ eP.hom) hcomp').trans hR)
  have hpt := congrArg (fun u : P2obj ⟶ P2obj => (ModuleCat.Hom.hom u (⟨0, 1⟩ : P2Mod)).snd) h1eq
  change (1 : ℂ) = 0 at hpt
  exact (one_ne_zero : (1 : ℂ) ≠ 0) hpt

private lemma G_ne_zero : ¬ IsZero (Q.obj Gc) := by
  intro hz
  let H : Homotopy (𝟙 Gc) 0 :=
    HomotopyCategory.homotopyOfEq (𝟙 Gc) 0
      (by rw [Q.map_id, Q.map_zero]; exact hz.eq_of_src _ _)
  have hc := H.comm 0
  have hd1 : dNext 0 H.hom = 0 := by
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      (Gc_isZero_of_ne 1 (by decide) (by decide)).eq_of_tgt (Gc.d 0 1) 0]
    exact zero_comp
  rw [hd1, zero_add] at hc
  have hp : prevD 0 H.hom = H.hom 0 (-1) ≫ Gc.d (-1) 0 :=
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
  rw [hp] at hc
  have hcomp :
      HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫
        HomologicalComplex.homotopyCofiber.sndX fJc 0 =
      HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫
        H.hom 0 (-1) ≫ HomologicalComplex.homotopyCofiber.d fJc (-1) 0 ≫
        HomologicalComplex.homotopyCofiber.sndX fJc 0 := by
    have := congrArg (fun u =>
      HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ u ≫
        HomologicalComplex.homotopyCofiber.sndX fJc 0) hc
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply,
      Category.id_comp, add_zero, Category.assoc] at this
    exact this
  have hOyD : OYc.d (-1) 0 = 0 :=
    (single0_isZero_of_ne P2obj (-1) (by decide)).eq_of_src _ _
  have hdsnd : HomologicalComplex.homotopyCofiber.d fJc (-1) 0 ≫
        HomologicalComplex.homotopyCofiber.sndX fJc 0 =
      HomologicalComplex.homotopyCofiber.fstX fJc (-1) 0
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ fJc.f 0 := by
    have := HomologicalComplex.homotopyCofiber.d_sndX fJc (-1) 0
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    rw [hOyD, comp_zero, add_zero] at this
    exact this
  let eP := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj
  let eS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj
  let jfst : Jc.X 0 ⟶ Ic.X 0 := (biprod.fst : Jc ⟶ Ic).f 0
  let jinl : Ic.X 0 ⟶ Jc.X 0 := (biprod.inl : Ic ⟶ Jc).f 0
  let jsnd : Jc.X 0 ⟶ (S3c⟦(-1 : ℤ)⟧).X 0 := (biprod.snd : Jc ⟶ S3c⟦(-1 : ℤ)⟧).f 0
  let jinr : (S3c⟦(-1 : ℤ)⟧).X 0 ⟶ Jc.X 0 := (biprod.inr : S3c⟦(-1 : ℤ)⟧ ⟶ Jc).f 0
  have hS3z : IsZero ((S3c⟦(-1 : ℤ)⟧).X 0) := single0_shift_isZero_of_ne S3obj (-1) 0 (by decide)
  have hfJ_fact : fJc.f 0 ≫ eP.hom = jfst ≫ eS.hom ≫ iotaHom := by
    have htot : jfst ≫ jinl + jsnd ≫ jinr = 𝟙 (Jc.X 0) := by
      have := congrArg (fun u : Jc ⟶ Jc => u.f 0)
        (biprod.total : (biprod.fst : Jc ⟶ Ic) ≫ biprod.inl +
          (biprod.snd : Jc ⟶ S3c⟦(-1 : ℤ)⟧) ≫ biprod.inr = 𝟙 Jc)
      exact this
    have heq : jfst ≫ jinl = 𝟙 (Jc.X 0) := by
      rw [hS3z.eq_of_tgt jsnd 0, zero_comp, add_zero] at htot
      exact htot
    have h1 : fJc.f 0 = jfst ≫ fIc.f 0 := by
      calc fJc.f 0 = 𝟙 (Jc.X 0) ≫ fJc.f 0 := (Category.id_comp _).symm
        _ = (jfst ≫ jinl) ≫ fJc.f 0 := by rw [heq]
        _ = jfst ≫ (jinl ≫ fJc.f 0) := Category.assoc _ _ _
        _ = jfst ≫ fIc.f 0 := by
            congr 1
            have : (biprod.inl : Ic ⟶ Jc) ≫ fJc = fIc := biprod.inl_desc fIc 0
            exact congrArg (fun u : Ic ⟶ OYc => u.f 0) this
    have hfI : fIc.f 0 ≫ eP.hom = eS.hom ≫ iotaHom := fIc_f_0_hom
    exact (congrArg (· ≫ eP.hom) h1).trans
      ((Category.assoc jfst (fIc.f 0) eP.hom).trans (congrArg (jfst ≫ ·) hfI))
  have h1eq : 𝟙 P2obj =
      (eP.inv ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ H.hom 0 (-1) ≫
        HomologicalComplex.homotopyCofiber.fstX fJc (-1) 0
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫
        jfst ≫ eS.hom) ≫ iotaHom := by
    have hstep := congrArg (fun v => HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ H.hom 0 (-1) ≫ v) hdsnd
    have hcomp' : 𝟙 (OYc.X 0) =
        HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ H.hom 0 (-1) ≫
          HomologicalComplex.homotopyCofiber.fstX fJc (-1) 0
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ fJc.f 0 := by
      have h0 : HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫
          HomologicalComplex.homotopyCofiber.sndX fJc 0 = 𝟙 (OYc.X 0) :=
        HomologicalComplex.homotopyCofiber.inrX_sndX fJc 0
      exact h0.symm.trans (hcomp.trans hstep)
    have hL : eP.inv ≫ 𝟙 (OYc.X 0) ≫ eP.hom = 𝟙 P2obj :=
      (congrArg (eP.inv ≫ ·) (Category.id_comp eP.hom)).trans eP.inv_hom_id
    have hR : eP.inv ≫ (HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ H.hom 0 (-1) ≫
        HomologicalComplex.homotopyCofiber.fstX fJc (-1) 0
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ fJc.f 0) ≫ eP.hom =
        (eP.inv ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ H.hom 0 (-1) ≫
          HomologicalComplex.homotopyCofiber.fstX fJc (-1) 0
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ jfst ≫ eS.hom) ≫ iotaHom := by
      have s1 := congrArg (fun v => eP.inv ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫
        H.hom 0 (-1) ≫ HomologicalComplex.homotopyCofiber.fstX fJc (-1) 0
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ v) hfJ_fact
      simp only [Category.assoc] at s1 ⊢
      exact s1
    exact hL.symm.trans ((congrArg (fun u => eP.inv ≫ u ≫ eP.hom) hcomp').trans hR)
  have hpt := congrArg (fun u : P2obj ⟶ P2obj => (ModuleCat.Hom.hom u (⟨0, 1⟩ : P2Mod)).snd) h1eq
  change (1 : ℂ) = 0 at hpt
  exact (one_ne_zero : (1 : ℂ) ≠ 0) hpt

private lemma Jc_d_0_1 : Jc.d 0 1 = 0 := by
  let jInl : Ic ⟶ Jc := biprod.inl
  let jInr : S3c⟦(-1 : ℤ)⟧ ⟶ Jc := biprod.inr
  let jFst : Jc ⟶ Ic := biprod.fst
  let jSnd : Jc ⟶ S3c⟦(-1 : ℤ)⟧ := biprod.snd
  have h1 : jInl.f 0 ≫ Jc.d 0 1 = 0 := by
    have hc := jInl.comm 0 1
    have hI1 : Ic.d 0 1 = 0 := (single0_isZero_of_ne S1obj 1 (by decide)).eq_of_tgt _ _
    rw [hI1] at hc
    simpa [zero_comp] using hc
  have h2 : jInr.f 0 ≫ Jc.d 0 1 = 0 := by
    have hc := jInr.comm 0 1
    have hS0 : (S3c⟦(-1 : ℤ)⟧).d 0 1 = 0 :=
      (single0_shift_isZero_of_ne S3obj (-1) 0 (by decide)).eq_of_src _ _
    rw [hS0, zero_comp] at hc
    exact hc
  have htot : jFst.f 0 ≫ jInl.f 0 + jSnd.f 0 ≫ jInr.f 0 = 𝟙 (Jc.X 0) := by
    have h := congrArg (fun u : Jc ⟶ Jc => u.f 0)
      (show jFst ≫ jInl + jSnd ≫ jInr = 𝟙 Jc from biprod.total)
    exact h
  calc Jc.d 0 1 = 𝟙 (Jc.X 0) ≫ Jc.d 0 1 := (Category.id_comp _).symm
    _ = (jFst.f 0 ≫ jInl.f 0 + jSnd.f 0 ≫ jInr.f 0) ≫ Jc.d 0 1 := by rw [← htot]
    _ = jFst.f 0 ≫ (jInl.f 0 ≫ Jc.d 0 1) + jSnd.f 0 ≫ (jInr.f 0 ≫ Jc.d 0 1) := by
        rw [Preadditive.add_comp, Category.assoc, Category.assoc]
    _ = 0 := by rw [h1, h2, comp_zero, comp_zero, add_zero]

private lemma subsingleton_G_OY : Subsingleton (Q.obj Gc ⟶ Q.obj OYc) := by
  refine ⟨fun a b => sub_eq_zero.mp ?_⟩
  obtain ⟨f, hf⟩ := Q.map_surjective (a - b)
  rw [← hf]
  suffices f = 0 by rw [this, Q.map_zero]
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst hi
    let eP := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj
    let eS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj
    let jinl : Ic.X 0 ⟶ Jc.X 0 := (biprod.inl : Ic ⟶ Jc).f 0
    let g : P2obj ⟶ P2obj :=
      eP.inv ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ f.f 0 ≫ eP.hom
    obtain ⟨c, hc⟩ := end_P2_scalar g.hom
    have hcomm : HomologicalComplex.homotopyCofiber.d fJc (-1) 0 ≫ f.f 0 = 0 := by
      have hOyD : OYc.d (-1) 0 = 0 := (single0_isZero_of_ne P2obj (-1) (by decide)).eq_of_src _ _
      have hc : Gc.d (-1) 0 ≫ f.f 0 = 0 := by simpa [hOyD] using (f.comm (-1) 0).symm
      exact hc
    have hciota : iotaHom ≫ g = 0 := by
      have h1 := congrArg (fun u =>
        eS.inv ≫ jinl ≫
          HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫
          u ≫ eP.hom) hcomm
      have hinlD : HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫
            HomologicalComplex.homotopyCofiber.d fJc (-1) 0 =
          fJc.f 0 ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 := by
        have hd := HomologicalComplex.homotopyCofiber.inlX_d fJc (-1) 0 1
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
          (show (ComplexShape.up ℤ).Rel 0 1 by simp)
        rw [Jc_d_0_1] at hd
        simpa using hd
      have hinlJ : jinl ≫ fJc.f 0 = fIc.f 0 :=
        congrArg (fun u : Ic ⟶ OYc => u.f 0) (biprod.inl_desc fIc 0)
      have hfI_eq : eS.inv ≫ fIc.f 0 = iotaHom ≫ eP.inv := fIc_f_0_inv
      have hstep := congrArg (fun v => eS.inv ≫ jinl ≫ v ≫ f.f 0 ≫ eP.hom) hinlD
      have hR : eS.inv ≫ jinl ≫ (fJc.f 0 ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0) ≫ f.f 0 ≫ eP.hom =
          iotaHom ≫ g := by
        have s1 : eS.inv ≫ jinl ≫ (fJc.f 0 ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0) ≫ f.f 0 ≫ eP.hom =
            (eS.inv ≫ (jinl ≫ fJc.f 0)) ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ f.f 0 ≫ eP.hom :=
          (congrArg (fun v => eS.inv ≫ jinl ≫ v) (Category.assoc (fJc.f 0)
            (HomologicalComplex.homotopyCofiber.inrX fJc 0) (f.f 0 ≫ eP.hom))).trans
            ((congrArg (eS.inv ≫ ·) (Category.assoc jinl (fJc.f 0) _).symm).trans
              (Category.assoc eS.inv (jinl ≫ fJc.f 0) _).symm)
        have s2 := congrArg (fun v => (eS.inv ≫ v) ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ f.f 0 ≫ eP.hom) hinlJ
        have s3 := congrArg (fun v => v ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ f.f 0 ≫ eP.hom) hfI_eq
        exact s1.trans (s2.trans (s3.trans (Category.assoc iotaHom eP.inv _)))
      have h0' : eS.inv ≫ jinl ≫ (HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ HomologicalComplex.homotopyCofiber.d fJc (-1) 0) ≫
            f.f 0 ≫ eP.hom = 0 := by
        have h' := congrArg (fun v => eS.inv ≫ jinl ≫ HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ v ≫ eP.hom) hcomm
        simp only [Category.assoc, zero_comp, comp_zero] at h' ⊢
        exact h'
      exact hR.symm.trans (hstep.symm.trans h0')
    have hc0 : c = 0 := by
      have hpt := congrArg (fun u : S1obj ⟶ P2obj => (ModuleCat.Hom.hom u (⟨1⟩ : S1Mod)).fst) hciota
      change (g.hom ⟨1, 0⟩).fst = 0 at hpt
      rw [hc] at hpt
      change c * 1 = 0 at hpt
      simpa using hpt
    have hg0 : g = 0 := ModuleCat.hom_ext (by rw [hc, hc0, zero_smul]; rfl)
    have hinrf : HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ f.f 0 = 0 := by
      have h1 := congrArg (fun u => eP.hom ≫ u ≫ eP.inv) hg0
      dsimp only [g] at h1
      simp only [Category.assoc, Category.comp_id, Iso.hom_inv_id_assoc,
        zero_comp, comp_zero] at h1
      exact h1
    change f.f 0 = (0 : Gc.X 0 ⟶ OYc.X 0)
    apply HomologicalComplex.homotopyCofiber.ext_from_X fJc 1 0
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)
    · have hIz : IsZero (Ic.X 1) := single0_isZero_of_ne S1obj 1 (by decide)
      let e1 : (S3c⟦(-1 : ℤ)⟧).X 1 ≅ S3obj := single0_shift_hom_eq S3obj (-1)
      have htot := congrArg (fun u : Jc ⟶ Jc => u.f 1)
        (biprod.total : (biprod.fst : Jc ⟶ Ic) ≫ biprod.inl +
          (biprod.snd : Jc ⟶ S3c⟦(-1 : ℤ)⟧) ≫ biprod.inr = 𝟙 Jc)
      have h1 : (biprod.snd : Jc ⟶ S3c⟦(-1 : ℤ)⟧).f 1 ≫ (biprod.inr : S3c⟦(-1 : ℤ)⟧ ⟶ Jc).f 1 =
          𝟙 (Jc.X 1) := by
        have ht : (biprod.fst : Jc ⟶ Ic).f 1 ≫ (biprod.inl : Ic ⟶ Jc).f 1 +
            (biprod.snd : Jc ⟶ S3c⟦(-1 : ℤ)⟧).f 1 ≫ (biprod.inr : S3c⟦(-1 : ℤ)⟧ ⟶ Jc).f 1 =
            𝟙 (Jc.X 1) := htot
        rw [hIz.eq_of_tgt ((biprod.fst : Jc ⟶ Ic).f 1) 0, zero_comp, zero_add] at ht
        exact ht
      have hS3 : e1.inv ≫ (biprod.inr : S3c⟦(-1 : ℤ)⟧ ⟶ Jc).f 1 ≫
            HomologicalComplex.homotopyCofiber.inlX fJc 1 0
              (show (ComplexShape.up ℤ).Rel 0 1 by simp) ≫ f.f 0 ≫ eP.hom = 0 :=
        ModuleCat.hom_ext (hom_S3_P2_zero _)
      have hmid : (biprod.inr : S3c⟦(-1 : ℤ)⟧ ⟶ Jc).f 1 ≫
            HomologicalComplex.homotopyCofiber.inlX fJc 1 0
              (show (ComplexShape.up ℤ).Rel 0 1 by simp) ≫ f.f 0 = 0 := by
        have h' := congrArg (fun u => e1.hom ≫ u ≫ eP.inv) hS3
        simp only [Category.assoc, eP.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
          zero_comp, comp_zero] at h'
        exact h'
      have hLHS : HomologicalComplex.homotopyCofiber.inlX fJc 1 0
            (show (ComplexShape.up ℤ).Rel 0 1 by simp) ≫ f.f 0 = 0 := by
        have step1 := (Category.id_comp
          (HomologicalComplex.homotopyCofiber.inlX fJc 1 0
            (show (ComplexShape.up ℤ).Rel 0 1 by simp) ≫ f.f 0)).symm
        have step2 := congrArg (· ≫ HomologicalComplex.homotopyCofiber.inlX fJc 1 0
            (show (ComplexShape.up ℤ).Rel 0 1 by simp) ≫ f.f 0) h1.symm
        have step3 := Category.assoc
          ((biprod.snd : Jc ⟶ S3c⟦(-1 : ℤ)⟧).f 1)
          ((biprod.inr : S3c⟦(-1 : ℤ)⟧ ⟶ Jc).f 1)
          (HomologicalComplex.homotopyCofiber.inlX fJc 1 0
            (show (ComplexShape.up ℤ).Rel 0 1 by simp) ≫ f.f 0)
        have step4 := congrArg ((biprod.snd : Jc ⟶ S3c⟦(-1 : ℤ)⟧).f 1 ≫ ·) hmid
        exact step1.trans (step2.trans (step3.trans (step4.trans comp_zero)))
      exact hLHS.trans comp_zero.symm
    · exact hinrf.trans comp_zero.symm
  · exact (single0_isZero_of_ne P2obj i hi).eq_of_tgt _ _

private lemma subsingleton_G_OY1 : Subsingleton (Q.obj Gc ⟶ (Q.obj OYc)⟦(1 : ℤ)⟧) := by
  let eSh : (Q.obj OYc)⟦(1 : ℤ)⟧ ≅ Q.obj (OYc⟦(1 : ℤ)⟧) := ((Q.commShiftIso (1 : ℤ)).app OYc).symm
  haveI : Subsingleton (Q.obj Gc ⟶ Q.obj (OYc⟦(1 : ℤ)⟧)) := by
    refine ⟨fun a b => sub_eq_zero.mp ?_⟩
    obtain ⟨f, hf⟩ := Q.map_surjective (a - b)
    rw [← hf]
    have hnull : Nonempty (Homotopy f 0) := by
      let eP := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj
      let ePm1 : (OYc⟦(1 : ℤ)⟧).X (-1) ≅ P2obj := single0_shift_hom_eq P2obj 1
      let eS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj
      let jfst : Jc.X 0 ⟶ Ic.X 0 := (biprod.fst : Jc ⟶ Ic).f 0
      let jinl : Ic.X 0 ⟶ Jc.X 0 := (biprod.inl : Ic ⟶ Jc).f 0
      let jsnd : Jc.X 0 ⟶ (S3c⟦(-1 : ℤ)⟧).X 0 := (biprod.snd : Jc ⟶ S3c⟦(-1 : ℤ)⟧).f 0
      let jinr : (S3c⟦(-1 : ℤ)⟧).X 0 ⟶ Jc.X 0 := (biprod.inr : S3c⟦(-1 : ℤ)⟧ ⟶ Jc).f 0
      let α : S1obj ⟶ P2obj :=
        eS.inv ≫ jinl ≫
          HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫
          f.f (-1) ≫ ePm1.hom
      obtain ⟨c, hc⟩ := hom_S1_P2_scalar α.hom
      let h0m1 : Gc.X 0 ⟶ (OYc⟦(1 : ℤ)⟧).X (-1) :=
        HomologicalComplex.homotopyCofiber.sndX fJc 0 ≫ eP.hom ≫ (c • 𝟙 P2obj) ≫ ePm1.inv
      let Hfun : ∀ i j : ℤ, Gc.X i ⟶ (OYc⟦(1 : ℤ)⟧).X j := fun i j =>
        if hi : i = 0 then
          if hj : j = -1 then
            eqToHom (congrArg Gc.X hi) ≫ h0m1 ≫ eqToHom (congrArg (OYc⟦(1 : ℤ)⟧).X hj.symm)
          else 0
        else 0
      refine ⟨{
        hom := Hfun
        zero := fun i j hij => by
          dsimp only [Hfun]
          split_ifs with hi hj
          · subst hi; subst hj; exact absurd (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) hij
          · rfl
          · rfl
        comm := fun i => by
          by_cases hi : i = -1
          · subst hi
            have hprev : prevD (-1) Hfun = 0 := by
              rw [prevD_eq Hfun (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)]
              have h0 : Hfun (-1) (-2) = 0 := by
                dsimp only [Hfun]; split_ifs <;> first | rfl | omega
              rw [h0, zero_comp]
            have hdnext : dNext (-1) Hfun = Gc.d (-1) 0 ≫ h0m1 := by
              rw [dNext_eq Hfun (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)]
              have h0 : Hfun 0 (-1) = h0m1 := by
                dsimp only [Hfun]
                rw [dif_pos rfl, dif_pos rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
              rw [h0]
            rw [hdnext, hprev, add_zero, HomologicalComplex.zero_f_apply, add_zero]
            apply HomologicalComplex.homotopyCofiber.ext_from_X fJc 0 (-1)
              (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
            · have hS3z : IsZero ((S3c⟦(-1 : ℤ)⟧).X 0) :=
                single0_shift_isZero_of_ne S3obj (-1) 0 (by decide)
              have htot : jfst ≫ jinl + jsnd ≫ jinr = 𝟙 (Jc.X 0) := by
                have h := congrArg (fun u : Jc ⟶ Jc => u.f 0)
                  (biprod.total : (biprod.fst : Jc ⟶ Ic) ≫ biprod.inl +
                    (biprod.snd : Jc ⟶ S3c⟦(-1 : ℤ)⟧) ≫ biprod.inr = 𝟙 Jc)
                exact h
              have hji : jfst ≫ jinl = 𝟙 (Jc.X 0) := by
                rw [hS3z.eq_of_tgt jsnd 0, zero_comp, add_zero] at htot
                exact htot
              have hinlD : HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
                    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫
                    HomologicalComplex.homotopyCofiber.d fJc (-1) 0 =
                  fJc.f 0 ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 := by
                have hd := HomologicalComplex.homotopyCofiber.inlX_d fJc (-1) 0 1
                  (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
                  (show (ComplexShape.up ℤ).Rel 0 1 by simp)
                rw [Jc_d_0_1] at hd
                simpa using hd
              have h1 : jinl ≫
                    HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
                      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ f.f (-1) =
                  jinl ≫
                    HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
                      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫
                      Gc.d (-1) 0 ≫ h0m1 := by
                have hstep := congrArg (fun v => jinl ≫ v ≫ h0m1) hinlD
                have hR : jinl ≫
                      HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
                        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫
                        Gc.d (-1) 0 ≫ h0m1 =
                    jinl ≫ fJc.f 0 ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫ h0m1 := by
                  have hL := congrArg (jinl ≫ ·) (Category.assoc
                    (HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
                      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp))
                    (HomologicalComplex.homotopyCofiber.d fJc (-1) 0) h0m1).symm
                  have hR' := congrArg (jinl ≫ ·) (Category.assoc (fJc.f 0)
                    (HomologicalComplex.homotopyCofiber.inrX fJc 0) h0m1)
                  exact hL.trans (hstep.trans hR')
                rw [hR]
                simp only [h0m1, Category.assoc,
                  HomologicalComplex.homotopyCofiber.inrX_sndX_assoc]
                have hinlJ : jinl ≫ fJc.f 0 = fIc.f 0 :=
                  congrArg (fun u : Ic ⟶ OYc => u.f 0) (biprod.inl_desc fIc 0)
                rw [← Category.assoc jinl (fJc.f 0) _, hinlJ]
                have hinr_cancel :
                    fIc.f 0 ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫
                      HomologicalComplex.homotopyCofiber.sndX fJc 0 ≫ eP.hom ≫ (c • 𝟙 P2obj) ≫ ePm1.inv =
                    fIc.f 0 ≫ eP.hom ≫ (c • 𝟙 P2obj) ≫ ePm1.inv := by
                  have h := congrArg (fun v => fIc.f 0 ≫ v ≫ eP.hom ≫ (c • 𝟙 P2obj) ≫ ePm1.inv)
                    (HomologicalComplex.homotopyCofiber.inrX_sndX fJc 0)
                  have h2 := congrArg (fIc.f 0 ≫ ·) (Category.id_comp (eP.hom ≫ (c • 𝟙 P2obj) ≫ ePm1.inv))
                  have h1 : fIc.f 0 ≫ HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫
                        HomologicalComplex.homotopyCofiber.sndX fJc 0 ≫ eP.hom ≫ (c • 𝟙 P2obj) ≫ ePm1.inv =
                      fIc.f 0 ≫ (HomologicalComplex.homotopyCofiber.inrX fJc 0 ≫
                        HomologicalComplex.homotopyCofiber.sndX fJc 0) ≫ eP.hom ≫ (c • 𝟙 P2obj) ≫ ePm1.inv :=
                    congrArg (fIc.f 0 ≫ ·) (Category.assoc
                      (HomologicalComplex.homotopyCofiber.inrX fJc 0)
                      (HomologicalComplex.homotopyCofiber.sndX fJc 0) _).symm
                  exact h1.trans (h.trans h2)
                have hfI : fIc.f 0 ≫ eP.hom = eS.hom ≫ iotaHom := fIc_f_0_hom
                have hmid_step : fIc.f 0 ≫ eP.hom ≫ (c • 𝟙 P2obj) ≫ ePm1.inv =
                    eS.hom ≫ (iotaHom ≫ (c • 𝟙 P2obj)) ≫ ePm1.inv :=
                  (Category.assoc (fIc.f 0) eP.hom _).symm.trans
                    ((congrArg (· ≫ (c • 𝟙 P2obj) ≫ ePm1.inv) hfI).trans
                      (Category.assoc eS.hom iotaHom _))
                have hαeq : α = iotaHom ≫ (c • 𝟙 P2obj) := by
                  apply ModuleCat.hom_ext
                  rw [hc]
                  apply LinearMap.ext; intro x
                  exact P2Mod.ext (by change c * x.val = c * x.val + 0 * 0; ring)
                    (by change c * 0 = c * 0; ring)
                have hα' := congrArg (fun u => eS.hom ≫ u ≫ ePm1.inv) hαeq
                dsimp only [α] at hα'
                simp only [Category.assoc, ePm1.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at hα'
                exact hα'.trans (hmid_step.symm.trans hinr_cancel.symm)
              have hcomp_lhs := congrArg (fun v => jfst ≫ v) h1
              have hL0 : jfst ≫ jinl ≫ HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
                    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ f.f (-1) =
                  HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
                    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ f.f (-1) :=
                (Category.assoc jfst jinl _).symm.trans
                  ((congrArg (· ≫ _) hji).trans (Category.id_comp _))
              have hR0 : jfst ≫ jinl ≫ HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
                    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ Gc.d (-1) 0 ≫ h0m1 =
                  HomologicalComplex.homotopyCofiber.inlX fJc 0 (-1)
                    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ Gc.d (-1) 0 ≫ h0m1 :=
                (Category.assoc jfst jinl _).symm.trans
                  ((congrArg (· ≫ _) hji).trans (Category.id_comp _))
              exact hL0.symm.trans (hcomp_lhs.trans hR0)
            · exact (single0_isZero_of_ne P2obj (-1) (by decide)).eq_of_src _ _
          · exact (single0_shift_isZero_of_ne P2obj 1 i (by omega)).eq_of_tgt _ _ }⟩
    exact (HomotopyCategory.quotient_map_eq_zero_iff f).mpr hnull
  exact (Iso.homCongr (Iso.refl _) eSh).subsingleton

private lemma subsingleton_K_F : Subsingleton (Q.obj S3c ⟶ Q.obj Fc) := by
  refine ⟨fun a b => sub_eq_zero.mp ?_⟩
  obtain ⟨f, hf⟩ := Q.map_surjective (a - b)
  rw [← hf]
  suffices f = 0 by rw [this, Q.map_zero]
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst hi
    let eS3 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S3obj
    let eP := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj
    have h0 : eS3.inv ≫ f.f 0 ≫ HomologicalComplex.homotopyCofiber.sndX fIc 0 ≫ eP.hom = 0 :=
      ModuleCat.hom_ext (hom_S3_P2_zero _)
    have hsnd : f.f 0 ≫ HomologicalComplex.homotopyCofiber.sndX fIc 0 = 0 := by
      have h1 := congrArg (fun u => eS3.hom ≫ u ≫ eP.inv) h0
      simp only [Category.assoc, eP.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
        zero_comp, comp_zero] at h1
      exact h1
    apply HomologicalComplex.homotopyCofiber.ext_to_X fIc 0 1
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)
    · exact (single0_isZero_of_ne S1obj 1 (by decide)).eq_of_tgt _ _
    · exact hsnd.trans zero_comp.symm
  · exact (single0_isZero_of_ne S3obj i hi).eq_of_src _ _

private lemma subsingleton_ID_Fm1 : Subsingleton (Q.obj Ic ⟶ (Q.obj Fc)⟦(-1 : ℤ)⟧) := by
  let eSh : (Q.obj Fc)⟦(-1 : ℤ)⟧ ≅ Q.obj (Fc⟦(-1 : ℤ)⟧) := ((Q.commShiftIso (-1 : ℤ)).app Fc).symm
  have : Subsingleton (Q.obj Ic ⟶ Q.obj (Fc⟦(-1 : ℤ)⟧)) := by
    refine ⟨fun a b => sub_eq_zero.mp ?_⟩
    obtain ⟨f, hf⟩ := Q.map_surjective (a - b)
    rw [← hf]
    suffices f = 0 by rw [this, Q.map_zero]
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst hi
      have hcomm : f.f 0 ≫ (Fc⟦(-1 : ℤ)⟧).d 0 1 = 0 := by
        have hI1 : Ic.d 0 1 = 0 := (single0_isZero_of_ne S1obj 1 (by decide)).eq_of_tgt _ _
        have hc := f.comm 0 1
        rw [hI1, zero_comp] at hc
        exact hc
      let e0 : (Fc⟦(-1 : ℤ)⟧).X 0 ≅ Fc.X (-1) :=
        CochainComplex.shiftFunctorObjXIso Fc (-1) 0 (-1) (by omega)
      let e1 : (Fc⟦(-1 : ℤ)⟧).X 1 ≅ Fc.X 0 :=
        CochainComplex.shiftFunctorObjXIso Fc (-1) 1 0 (by omega)
      let eS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj
      let eP := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj
      have hFd : HomologicalComplex.homotopyCofiber.d fIc (-1) 0 =
          HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫
            fIc.f 0 ≫ HomologicalComplex.homotopyCofiber.inrX fIc 0 := by
        apply HomologicalComplex.homotopyCofiber.ext_from_X fIc 0 (-1)
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
        · have hI1 : IsZero (Ic.X 1) := single0_isZero_of_ne S1obj 1 (by decide)
          have hd := HomologicalComplex.homotopyCofiber.inlX_d fIc (-1) 0 1
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
            (show (ComplexShape.up ℤ).Rel 0 1 by simp)
          rw [hI1.eq_of_tgt (Ic.d 0 1) 0] at hd
          rw [hd]; simp
        · exact (single0_isZero_of_ne P2obj (-1) (by decide)).eq_of_src _ _
      have hd_shift : e0.inv ≫ (Fc⟦(-1 : ℤ)⟧).d 0 1 ≫ e1.hom = (-1 : ℤ).negOnePow • Fc.d (-1) 0 := by
        simp [e0, e1, CochainComplex.shiftFunctor_obj_d']
      let u : S1obj ⟶ S1obj :=
        eS.inv ≫ f.f 0 ≫ e0.hom ≫
          HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ eS.hom
      have huiota : u ≫ iotaHom = 0 := by
        have h1 : f.f 0 ≫ e0.hom ≫ HomologicalComplex.homotopyCofiber.d fIc (-1) 0 = 0 := by
          have hsmul : (-1 : ℤ).negOnePow • (f.f 0 ≫ e0.hom ≫ Fc.d (-1) 0) = 0 := by
            have h0 : f.f 0 ≫ (Fc⟦(-1 : ℤ)⟧).d 0 1 ≫ e1.hom = 0 := by
              rw [← Category.assoc, hcomm, zero_comp]
            have hneg1 : (-1 : ℤ).negOnePow = -1 := rfl
            rw [hneg1] at hd_shift ⊢
            have hd_shift' : e0.inv ≫ (Fc⟦(-1 : ℤ)⟧).d 0 1 ≫ e1.hom = -Fc.d (-1) 0 := by
              simpa [Units.smul_def] using hd_shift
            calc ((-1 : ℤˣ) • (f.f 0 ≫ e0.hom ≫ Fc.d (-1) 0))
                = -(f.f 0 ≫ e0.hom ≫ Fc.d (-1) 0) := by simp [Units.smul_def]
              _ = f.f 0 ≫ e0.hom ≫ (-Fc.d (-1) 0) := by
                    rw [← Preadditive.comp_neg, ← Preadditive.comp_neg]
              _ = f.f 0 ≫ e0.hom ≫ (e0.inv ≫ (Fc⟦(-1 : ℤ)⟧).d 0 1 ≫ e1.hom) := by rw [← hd_shift']
              _ = f.f 0 ≫ (e0.hom ≫ e0.inv) ≫ (Fc⟦(-1 : ℤ)⟧).d 0 1 ≫ e1.hom := by
                    simp only [Category.assoc]
              _ = f.f 0 ≫ (Fc⟦(-1 : ℤ)⟧).d 0 1 ≫ e1.hom := by rw [e0.hom_inv_id, Category.id_comp]
              _ = 0 := h0
          have hneg : (-1 : ℤ).negOnePow = -1 := rfl
          rw [hneg] at hsmul
          have hsmul' : -(f.f 0 ≫ e0.hom ≫ Fc.d (-1) 0) = 0 := by simpa [Units.smul_def] using hsmul
          exact neg_eq_zero.mp hsmul'
        have h2 := congrArg (fun v =>
          eS.inv ≫ v ≫ HomologicalComplex.homotopyCofiber.sndX fIc 0 ≫ eP.hom) h1
        rw [hFd] at h2
        have hfI : fIc.f 0 ≫ eP.hom = eS.hom ≫ iotaHom := fIc_f_0_hom
        have h2' : (eS.inv ≫ f.f 0 ≫ e0.hom ≫
              HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ eS.hom) ≫ iotaHom = 0 := by
          have s1 := Category.assoc eS.inv (f.f 0 ≫ e0.hom ≫
              HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ eS.hom) iotaHom
          have s1b := congrArg (eS.inv ≫ ·) (Category.assoc (f.f 0 ≫ e0.hom ≫
              HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)) eS.hom iotaHom)
          have s2 := congrArg (fun v => eS.inv ≫ f.f 0 ≫ e0.hom ≫
              HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ v) hfI.symm
          have s3 : eS.inv ≫ f.f 0 ≫ e0.hom ≫
                HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                  (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ (fIc.f 0 ≫ eP.hom) =
              eS.inv ≫ (f.f 0 ≫ e0.hom ≫
                HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                  (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫
                fIc.f 0 ≫ HomologicalComplex.homotopyCofiber.inrX fIc 0) ≫
                HomologicalComplex.homotopyCofiber.sndX fIc 0 ≫ eP.hom := by
            have hinr := HomologicalComplex.homotopyCofiber.inrX_sndX fIc 0
            have hstep := congrArg (fun v => eS.inv ≫ f.f 0 ≫ e0.hom ≫
              HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ fIc.f 0 ≫ v ≫ eP.hom) hinr.symm
            have hL1 := congrArg (fun v => eS.inv ≫ f.f 0 ≫ e0.hom ≫
              HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ fIc.f 0 ≫ v) (Category.id_comp eP.hom)
            have hA : eS.inv ≫ f.f 0 ≫ e0.hom ≫
                  HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫ fIc.f 0 ≫
                    (HomologicalComplex.homotopyCofiber.inrX fIc 0 ≫
                      HomologicalComplex.homotopyCofiber.sndX fIc 0) ≫ eP.hom =
                eS.inv ≫ (f.f 0 ≫ e0.hom ≫
                  HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ≫
                  fIc.f 0 ≫ HomologicalComplex.homotopyCofiber.inrX fIc 0) ≫
                  HomologicalComplex.homotopyCofiber.sndX fIc 0 ≫ eP.hom := by
              set fstM := HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
                (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
              set inrM := HomologicalComplex.homotopyCofiber.inrX fIc 0
              set sndM := HomologicalComplex.homotopyCofiber.sndX fIc 0
              have a1 := Category.assoc inrM sndM eP.hom
              have a2 := Category.assoc (fIc.f 0) inrM (sndM ≫ eP.hom)
              have a3 := Category.assoc fstM (fIc.f 0 ≫ inrM) (sndM ≫ eP.hom)
              have a4 := Category.assoc e0.hom (fstM ≫ fIc.f 0 ≫ inrM) (sndM ≫ eP.hom)
              have a5 := Category.assoc (f.f 0) (e0.hom ≫ fstM ≫ fIc.f 0 ≫ inrM) (sndM ≫ eP.hom)
              exact congrArg (eS.inv ≫ ·)
                ((congrArg (fun v => f.f 0 ≫ e0.hom ≫ fstM ≫ fIc.f 0 ≫ v) a1).trans
                  ((congrArg (fun v => f.f 0 ≫ e0.hom ≫ fstM ≫ v) a2.symm).trans
                    ((congrArg (fun v => f.f 0 ≫ e0.hom ≫ v) a3.symm).trans
                      ((congrArg (f.f 0 ≫ ·) a4.symm).trans a5.symm))))
            exact hL1.symm.trans (hstep.trans hA)
          have hz : eS.inv ≫ 0 ≫ HomologicalComplex.homotopyCofiber.sndX fIc 0 ≫ eP.hom = 0 := by
            rw [zero_comp, comp_zero]
          exact s1.trans (s1b.trans (s2.trans (s3.trans (h2.trans hz))))
        exact h2'
      have hu0 : u = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext; intro x
        apply iota_inj
        change (u ≫ iotaHom).hom x = 0
        rw [huiota]; rfl
      have hfst0 : f.f 0 ≫ e0.hom ≫
          HomologicalComplex.homotopyCofiber.fstX fIc (-1) 0
            (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) = 0 := by
        have h1 := congrArg (fun v => eS.hom ≫ v ≫ eS.inv) hu0
        dsimp only [u] at h1
        simp only [Category.assoc, eS.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
          zero_comp, comp_zero] at h1
        exact h1
      have hf0e0 : f.f 0 ≫ e0.hom = 0 := by
        apply HomologicalComplex.homotopyCofiber.ext_to_X fIc (-1) 0
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
        · exact (Category.assoc _ _ _).trans (hfst0.trans zero_comp.symm)
        · exact (single0_isZero_of_ne P2obj (-1) (by decide)).eq_of_tgt _ _
      have h1 := congrArg (fun v => v ≫ e0.inv) hf0e0
      simp only [Category.assoc, e0.hom_inv_id, Category.comp_id, zero_comp] at h1
      exact h1
    · exact (single0_isZero_of_ne S1obj i hi).eq_of_src _ _
  exact (Iso.homCongr (Iso.refl _) eSh).subsingleton

private lemma end_OY_scalar (β : Q.obj OYc ⟶ Q.obj OYc) : ∃ c : ℂ, β = c • 𝟙 (Q.obj OYc) := by
  obtain ⟨f, hf⟩ := Q.map_surjective β
  let eP := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P2obj
  obtain ⟨c, hc⟩ := end_P2_scalar (eP.inv ≫ f.f 0 ≫ eP.hom).hom
  refine ⟨c, ?_⟩
  rw [← hf, ← Q.map_id, ← Q.map_smul]
  congr 1
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst hi
    have hf0 : eP.inv ≫ f.f 0 ≫ eP.hom = c • 𝟙 P2obj := by
      apply ModuleCat.hom_ext
      rw [hc]
      apply LinearMap.ext; intro p
      exact P2Mod.ext (by change c * p.fst = c * p.fst + 0 * p.snd; ring)
        (by change c * p.snd = c * p.snd; ring)
    have h1 := congrArg (fun v => eP.hom ≫ v ≫ eP.inv) hf0
    simp only [Category.assoc, eP.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h1
    exact h1
  · exact (single0_isZero_of_ne P2obj i hi).eq_of_src _ _

private lemma end_I_scalar (φ : Q.obj Ic ⟶ Q.obj Ic) : ∃ c : ℂ, φ = c • 𝟙 (Q.obj Ic) := by
  obtain ⟨f, hf⟩ := Q.map_surjective φ
  let eS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S1obj
  obtain ⟨c, hc⟩ := end_S1_scalar (eS.inv ≫ f.f 0 ≫ eS.hom).hom
  refine ⟨c, ?_⟩
  rw [← hf, ← Q.map_id, ← Q.map_smul]
  congr 1
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst hi
    have hf0 : eS.inv ≫ f.f 0 ≫ eS.hom = c • 𝟙 S1obj :=
      ModuleCat.hom_ext (by rw [hc]; rfl)
    have h1 := congrArg (fun v => eS.hom ≫ v ≫ eS.inv) hf0
    simp only [Category.assoc, eS.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h1
    exact h1
  · exact (single0_isZero_of_ne S1obj i hi).eq_of_src _ _

private lemma subsingleton_I_OYi (i : ℤ) (hi : i ≤ -1) : Subsingleton (Q.obj Ic ⟶ (Q.obj OYc)⟦i⟧) := by
  let eSh : (Q.obj OYc)⟦i⟧ ≅ Q.obj (OYc⟦i⟧) := ((Q.commShiftIso i).app OYc).symm
  haveI : Subsingleton (Q.obj Ic ⟶ Q.obj (OYc⟦i⟧)) := by
    refine ⟨fun a b => sub_eq_zero.mp ?_⟩
    obtain ⟨f, hf⟩ := Q.map_surjective (a - b)
    rw [← hf]
    have : f = 0 := hom_of_isZero_X f fun p => by
      by_cases hp : p = 0
      · subst hp; right; exact single0_shift_isZero_of_ne P2obj i 0 (by omega)
      · left; exact single0_isZero_of_ne S1obj p hp
    rw [this, Q.map_zero]
  exact (Iso.homCongr (Iso.refl _) eSh).subsingleton

private lemma subsingleton_I_Fi (i : ℤ) (hi : i ≤ -1) : Subsingleton (Q.obj Ic ⟶ (Q.obj Fc)⟦i⟧) := by
  by_cases hm1 : i = -1
  · subst hm1; exact subsingleton_ID_Fm1
  · let eSh : (Q.obj Fc)⟦i⟧ ≅ Q.obj (Fc⟦i⟧) := ((Q.commShiftIso i).app Fc).symm
    haveI : Subsingleton (Q.obj Ic ⟶ Q.obj (Fc⟦i⟧)) := by
      refine ⟨fun a b => sub_eq_zero.mp ?_⟩
      obtain ⟨f, hf⟩ := Q.map_surjective (a - b)
      rw [← hf]
      have : f = 0 := hom_of_isZero_X f fun p => by
        by_cases hp : p = 0
        · subst hp; right
          have e : (Fc⟦i⟧).X 0 ≅ Fc.X i := CochainComplex.shiftFunctorObjXIso Fc i 0 i (by omega)
          exact e.isZero_iff.mpr (Fc_isZero_of_ne i (by omega) hm1)
        · left; exact single0_isZero_of_ne S1obj p hp
      rw [this, Q.map_zero]
    exact (Iso.homCongr (Iso.refl _) eSh).subsingleton

private lemma part3 :
    ∃ (O_Y F G I J I_D K : 𝒞)
      (T_I : Triangle 𝒞) (T_J : Triangle 𝒞) (T_D : Triangle 𝒞)
      (hI₁ : T_I.obj₁ = I) (hI₂ : T_I.obj₂ = O_Y) (_ : T_I.obj₃ = F)
      (hJ₁ : T_J.obj₁ = J) (hJ₂ : T_J.obj₂ = O_Y) (_ : T_J.obj₃ = G)
      (_ : T_D.obj₁ = I_D) (_ : T_D.obj₂ = J) (_ : T_D.obj₃ = K⟦(-1 : ℤ)⟧),
      ¬ IsZero O_Y ∧ ¬ IsZero F ∧ ¬ IsZero G ∧
      ¬ IsZero I ∧ ¬ IsZero J ∧ ¬ IsZero I_D ∧ ¬ IsZero K ∧
      T_I ∈ distTriang 𝒞 ∧ T_J ∈ distTriang 𝒞 ∧ T_D ∈ distTriang 𝒞 ∧
      Subsingleton (G ⟶ O_Y) ∧
      Subsingleton (G ⟶ O_Y⟦(1 : ℤ)⟧) ∧
      Subsingleton (K ⟶ F) ∧
      Subsingleton (I_D ⟶ F⟦(-1 : ℤ)⟧) ∧
      (∀ β : O_Y ⟶ O_Y, ∃ c : ℂ, β = c • 𝟙 O_Y) ∧
      Nontrivial (J ⟶ I) ∧
      (∀ i : ℤ, i ≤ -1 → Subsingleton (I ⟶ I⟦i⟧)) ∧
      (let fI : I ⟶ O_Y := eqToHom hI₁.symm ≫ T_I.mor₁ ≫ eqToHom hI₂
       let fJ : J ⟶ O_Y := eqToHom hJ₁.symm ≫ T_J.mor₁ ≫ eqToHom hJ₂
       ∃ natMap : (J ⟶ I) →+ (O_Y ⟶ O_Y),
         Function.Injective natMap ∧
         ∀ φ : J ⟶ I, fJ ≫ natMap φ = φ ≫ fI) ∧
      (∀ φ : I ⟶ I, ∃ c : ℂ, φ = c • 𝟙 I) := by
  let O_Y : 𝒞 := Q.obj OYc
  let F : 𝒞 := Q.obj Fc
  let G : 𝒞 := Q.obj Gc
  let I : 𝒞 := Q.obj Ic
  let J : 𝒞 := Q.obj Jc
  let I_D : 𝒞 := Q.obj Ic
  let K : 𝒞 := Q.obj S3c
  let T_I : Triangle 𝒞 := CochainComplex.mappingCone.triangleh fIc
  let T_J : Triangle 𝒞 := CochainComplex.mappingCone.triangleh fJc
  let eK : Q.obj (S3c⟦(-1 : ℤ)⟧) ≅ K⟦(-1 : ℤ)⟧ := (Q.commShiftIso (-1)).app S3c
  let T_D : Triangle 𝒞 := Triangle.mk (Q.map (biprod.inl : Ic ⟶ Jc)) (Q.map (biprod.snd : Jc ⟶ S3c⟦(-1 : ℤ)⟧) ≫ eK.hom) 0
  have hTI : T_I ∈ distTriang 𝒞 := HomotopyCategory.mappingCone_triangleh_distinguished fIc
  have hTJ : T_J ∈ distTriang 𝒞 := HomotopyCategory.mappingCone_triangleh_distinguished fJc
  have hTD : T_D ∈ distTriang 𝒞 := by
    let T0 := binaryBiproductTriangle I (Q.obj (S3c⟦(-1 : ℤ)⟧))
    let jInl : Ic ⟶ Jc := biprod.inl
    let jInr : S3c⟦(-1 : ℤ)⟧ ⟶ Jc := biprod.inr
    let jFst : Jc ⟶ Ic := biprod.fst
    let jSnd : Jc ⟶ S3c⟦(-1 : ℤ)⟧ := biprod.snd
    let eJ : I ⊞ Q.obj (S3c⟦(-1 : ℤ)⟧) ≅ J :=
      { hom := biprod.desc (Q.map jInl) (Q.map jInr)
        inv := biprod.lift (Q.map jFst) (Q.map jSnd)
        hom_inv_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                biprod.inl_fst, ← Q.map_comp, show jInl ≫ jFst = 𝟙 Ic from biprod.inl_fst, Q.map_id]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
                biprod.inl_snd, ← Q.map_comp, show jInl ≫ jSnd = 0 from biprod.inl_snd, Q.map_zero]
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                biprod.inr_fst, ← Q.map_comp, show jInr ≫ jFst = 0 from biprod.inr_fst, Q.map_zero]
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
                biprod.inr_snd, ← Q.map_comp, show jInr ≫ jSnd = 𝟙 _ from biprod.inr_snd, Q.map_id]
        inv_hom_id := by
          rw [biprod.lift_desc, ← Q.map_comp, ← Q.map_comp, ← Q.map_add,
            show jFst ≫ jInl + jSnd ≫ jInr = 𝟙 Jc from biprod.total, Q.map_id] }
    let iso : T_D ≅ T0 :=
      Triangle.isoMk T_D T0 (Iso.refl I) eJ.symm eK.symm
        (by
          change (Q.map jInl ≫ biprod.lift (Q.map jFst) (Q.map jSnd)) =
            𝟙 I ≫ biprod.inl
          rw [Category.id_comp]
          apply biprod.hom_ext
          · rw [Category.assoc, biprod.lift_fst, biprod.inl_fst, ← Q.map_comp,
              show jInl ≫ jFst = 𝟙 Ic from biprod.inl_fst, Q.map_id]
          · rw [Category.assoc, biprod.lift_snd, biprod.inl_snd, ← Q.map_comp,
              show jInl ≫ jSnd = 0 from biprod.inl_snd, Q.map_zero])
        (by
          change (Q.map jSnd ≫ eK.hom) ≫ eK.inv = biprod.lift (Q.map jFst) (Q.map jSnd) ≫ biprod.snd
          rw [Category.assoc, eK.hom_inv_id, Category.comp_id, biprod.lift_snd])
        (by change (0 : K⟦(-1 : ℤ)⟧ ⟶ I⟦(1 : ℤ)⟧) ≫ (shiftFunctor 𝒞 1).map (𝟙 I) = eK.inv ≫ 0; simp)
    exact isomorphic_distinguished T0 (binaryBiproductTriangle_distinguished _ _) T_D iso
  let Zobj : 𝒞 := 0
  have hZ : IsZero Zobj := isZero_zero 𝒞
  let T_C : Triangle 𝒞 := Triangle.mk (𝟙 I) (0 : I ⟶ Zobj⟦(-1 : ℤ)⟧) 0
  have hTC : T_C ∈ distTriang 𝒞 := by
    let T0 : Triangle 𝒞 := contractibleTriangle I
    let iso : T_C ≅ T0 :=
      Triangle.isoMk T_C T0 (Iso.refl I) (Iso.refl I)
        (((shiftFunctor 𝒞 (-1)).map_isZero hZ).iso (isZero_zero 𝒞))
        (by change 𝟙 I ≫ 𝟙 I = 𝟙 I ≫ 𝟙 I; rfl)
        (by exact (isZero_zero 𝒞).eq_of_tgt _ _)
        (by exact ((shiftFunctor 𝒞 (-1)).map_isZero hZ).eq_of_src _ _)
    exact isomorphic_distinguished T0 (contractible_distinguished I) T_C iso
  have hExt : ∀ i : ℤ, i ≤ -1 → Subsingleton (I ⟶ I⟦i⟧) := fun i hi =>
    part1 O_Y F I I Zobj T_I T_C
      hTI rfl rfl rfl hTC rfl rfl rfl
      (fun j _ => ⟨fun a b => hZ.eq_of_src a b⟩)
      subsingleton_I_OYi
      (fun j _ => ⟨fun a b => hZ.eq_of_src a b⟩)
      subsingleton_I_Fi
      i hi
  have hP2 := part2 O_Y F G I J I_D K T_I T_J T_D rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hTI hTJ hTD subsingleton_G_OY subsingleton_G_OY1 subsingleton_K_F subsingleton_ID_Fm1
  have hnt : Nontrivial (J ⟶ I) := by
    refine ⟨⟨Q.map (biprod.fst : Jc ⟶ Ic), 0, fun h => ?_⟩⟩
    have hf0 : Q.map (biprod.fst : Jc ⟶ Ic) = 0 := h
    have h10 : 𝟙 (Q.obj Ic) = 0 := by
      calc 𝟙 (Q.obj Ic) = Q.map (biprod.inl ≫ biprod.fst : Ic ⟶ Ic) := by simp
        _ = Q.map (biprod.inl : Ic ⟶ Jc) ≫ Q.map (biprod.fst : Jc ⟶ Ic) := Q.map_comp _ _
        _ = Q.map (biprod.inl : Ic ⟶ Jc) ≫ 0 := congrArg (Q.map (biprod.inl : Ic ⟶ Jc) ≫ ·) hf0
        _ = 0 := comp_zero
    exact S1_ne_zero ((IsZero.iff_id_eq_zero _).mpr h10)
  have hK_nz : ¬ IsZero K := S3_ne_zero
  obtain ⟨natMap, hnat_inj, hnat_compat, _⟩ := hP2.2.1
  refine ⟨O_Y, F, G, I, J, I_D, K, T_I, T_J, T_D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    P2_ne_zero, F_ne_zero, G_ne_zero, S1_ne_zero, J_ne_zero, S1_ne_zero, hK_nz,
    hTI, hTJ, hTD,
    subsingleton_G_OY, subsingleton_G_OY1, subsingleton_K_F, subsingleton_ID_Fm1,
    end_OY_scalar, hnt, hExt, ⟨natMap, hnat_inj, hnat_compat⟩, end_I_scalar⟩

end Arxiv211014561Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14561.main := by
  refine ⟨?_, ?_, Arxiv211014561Aux.part3⟩
  · intro 𝒞 _ _ _ _ _ _ O_Y F I I_C Q T_I T_C hTI hI₁ hI₂ hI₃ hTC hC₁ hC₂ hC₃ hQO hICO hQF hICF i hi
    exact Arxiv211014561Aux.part1 O_Y F I I_C Q T_I T_C hTI hI₁ hI₂ hI₃ hTC hC₁ hC₂ hC₃ hQO hICO hQF hICF i hi
  · intro 𝒞 _ _ _ _ _ _ _ O_Y F G I J I_D K T_I T_J T_D hI₁ hI₂ hI₃ hJ₁ hJ₂ hJ₃ hD₁ hD₂ hD₃ hTI hTJ hTD hGO hGO1 hKF hIDF
    exact Arxiv211014561Aux.part2 O_Y F G I J I_D K T_I T_J T_D hI₁ hI₂ hI₃ hJ₁ hJ₂ hJ₃ hD₁ hD₂ hD₃ hTI hTJ hTD hGO hGO1 hKF hIDF
