import OMAStatements.S_mo_127218

open OMA.S_mo_127218
open CategoryTheory Opposite AlgebraicGeometry Topology TopologicalSpace

namespace OMA.P_mo_127218

section SchemeHelpers

variable {X Y : Scheme.{0}}

lemma app_surjective_of_isAffineOpen (i : Y ⟶ X) [IsClosedImmersion i] (U : X.affineOpens) :
    Function.Surjective (i.app U.1) := by
  rw [← i.toImage_imageι, Scheme.Hom.comp_app]
  have h1 : Function.Surjective (i.imageι.app U.1) := i.ker.subschemeι_app_surjective U
  have h2 : Function.Surjective (i.toImage.app (i.imageι ⁻¹ᵁ U.1)) :=
    (ConcreteCategory.bijective_of_isIso (i.toImage.app (i.imageι ⁻¹ᵁ U.1))).2
  exact h2.comp h1

lemma isNoetherianRing_of_isAffineOpen (p : X ⟶ complexPoint) [LocallyOfFiniteType p]
    {U : Opens X} (hU : IsAffineOpen U) : IsNoetherianRing Γ(X, U) := by
  have hft : (p.appLE ⊤ U (by simp)).hom.FiniteType :=
    p.finiteType_appLE (isAffineOpen_top complexPoint) hU (by simp)
  haveI : IsNoetherianRing Γ(complexPoint, ⊤) :=
    isNoetherianRing_of_ringEquiv ℂ
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
  letI : Algebra Γ(complexPoint, ⊤) Γ(X, U) := (p.appLE ⊤ U (by simp)).hom.toAlgebra
  haveI : Algebra.FiniteType Γ(complexPoint, ⊤) Γ(X, U) := hft
  exact Algebra.FiniteType.isNoetherianRing Γ(complexPoint, ⊤) Γ(X, U)

lemma ker_stalkMap_eq_map_ker_app (i : Y ⟶ X) [IsClosedImmersion i]
    {U : Opens X} (hU : IsAffineOpen U) (y : Y) (hy : i y ∈ U) :
    RingHom.ker (i.stalkMap y).hom =
      Ideal.map (X.presheaf.germ U (i y) hy).hom (RingHom.ker (i.app U).hom) := by
  apply le_antisymm
  · intro s hs
    rw [RingHom.mem_ker] at hs
    letI : Algebra Γ(X, U) (X.presheaf.stalk (i y)) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨i y, hy⟩
    haveI hlocX : IsLocalization.AtPrime (X.presheaf.stalk (i y))
        (hU.primeIdealOf ⟨i y, hy⟩).asIdeal := hU.isLocalization_stalk ⟨i y, hy⟩
    obtain ⟨⟨a, ⟨u, hu⟩⟩, hsu⟩ :=
      IsLocalization.surj (hU.primeIdealOf ⟨i y, hy⟩).asIdeal.primeCompl s
    have hsu' : s * X.presheaf.germ U (i y) hy u = X.presheaf.germ U (i y) hy a := hsu
    have hia : Y.presheaf.germ (i ⁻¹ᵁ U) y hy (i.app U a) = 0 := by
      have h1 : i.stalkMap y (s * X.presheaf.germ U (i y) hy u) =
          i.stalkMap y (X.presheaf.germ U (i y) hy a) := congrArg (i.stalkMap y) hsu'
      rw [map_mul, show i.stalkMap y s = 0 from hs, zero_mul] at h1
      rw [← Scheme.Hom.germ_stalkMap_apply]
      exact h1.symm
    have hU' : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
    letI : Algebra Γ(Y, i ⁻¹ᵁ U) (Y.presheaf.stalk y) :=
      TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hy⟩
    haveI hlocY : IsLocalization.AtPrime (Y.presheaf.stalk y)
        (hU'.primeIdealOf ⟨y, hy⟩).asIdeal := hU'.isLocalization_stalk ⟨y, hy⟩
    obtain ⟨⟨v', hv'⟩, hva⟩ :=
      (IsLocalization.map_eq_zero_iff (hU'.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
        (Y.presheaf.stalk y) (i.app U a)).mp hia
    obtain ⟨v, hv⟩ := app_surjective_of_isAffineOpen i ⟨U, hU⟩ v'
    have hva_ker : v * a ∈ RingHom.ker (i.app U).hom := by
      rw [RingHom.mem_ker, map_mul, hv]
      exact hva
    have hv_unit : IsUnit (X.presheaf.germ U (i y) hy v) := by
      apply isUnit_of_map_unit (i.stalkMap y).hom
      rw [show (i.stalkMap y).hom (X.presheaf.germ U (i y) hy v) =
          Y.presheaf.germ (i ⁻¹ᵁ U) y hy v' by
        rw [← hv]; exact Scheme.Hom.germ_stalkMap_apply i U y hy v]
      exact IsLocalization.map_units (Y.presheaf.stalk y) ⟨v', hv'⟩
    have hu_unit : IsUnit (X.presheaf.germ U (i y) hy u) :=
      IsLocalization.map_units (X.presheaf.stalk (i y)) ⟨u, hu⟩
    obtain ⟨wu, hwu⟩ := hu_unit
    obtain ⟨wv, hwv⟩ := hv_unit
    have hmul : s = (↑wu⁻¹ * ↑wv⁻¹) * X.presheaf.germ U (i y) hy (v * a) := by
      rw [map_mul, ← hsu', ← hwu, ← hwv]
      calc s = s * (↑wu * ↑wu⁻¹) * (↑wv * ↑wv⁻¹) := by
            rw [Units.mul_inv, Units.mul_inv, mul_one, mul_one]
        _ = (↑wu⁻¹ * ↑wv⁻¹) * (↑wv * (s * ↑wu)) := by ring
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hva_ker)
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, RingHom.mem_ker]
    rw [RingHom.mem_ker] at hg
    change i.stalkMap y (X.presheaf.germ U (i y) hy g) = 0
    rw [Scheme.Hom.germ_stalkMap_apply, hg, map_zero]

lemma mem_range_of_ker_le_maximalIdeal (i : Y ⟶ X) [IsClosedImmersion i]
    {U : Opens X} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)
    (hker : ∀ g ∈ RingHom.ker (i.app U).hom,
      X.presheaf.germ U x hx g ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    x ∈ Set.range i.base := by
  let P : Ideal Γ(X, U) := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have hle : RingHom.ker (i.app U).hom ≤ P := by
    intro g hg
    have hm := hker g hg
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
    haveI hlocX : IsLocalization.AtPrime (X.presheaf.stalk x) P :=
      hU.isLocalization_stalk ⟨x, hx⟩
    by_contra hgP
    have hunit : IsUnit (X.presheaf.germ U x hx g) :=
      IsLocalization.map_units (X.presheaf.stalk x) (⟨g, hgP⟩ : P.primeCompl)
    exact (IsLocalRing.mem_maximalIdeal _).mp hm hunit
  have hsurj : Function.Surjective (i.app U).hom := app_surjective_of_isAffineOpen i ⟨U, hU⟩
  let Q : Ideal Γ(Y, i ⁻¹ᵁ U) := Ideal.map (i.app U).hom P
  have hcomap : Ideal.comap (i.app U).hom Q = P := by
    apply le_antisymm
    · intro g hg
      have hsub : ∀ y ∈ Q, ∀ x, (i.app U).hom x = y → x ∈ P := by
        intro y hy
        refine Submodule.span_induction (p := fun y _ ↦ ∀ x, (i.app U).hom x = y → x ∈ P)
          ?_ ?_ ?_ ?_ hy
        · intro y hy x hx
          obtain ⟨p, hp, rfl⟩ := hy
          have hd : x - p ∈ RingHom.ker (i.app U).hom := by
            rw [RingHom.mem_ker, map_sub, hx, sub_self]
          have : (x - p) + p ∈ P := P.add_mem (hle hd) hp
          simpa using this
        · intro x hx
          exact hle (RingHom.mem_ker.mpr hx)
        · intro y₁ y₂ _ _ ih₁ ih₂ x hx
          obtain ⟨a, ha⟩ := hsurj y₁
          obtain ⟨b, hb⟩ := hsurj y₂
          have haP : a ∈ P := ih₁ a ha
          have hbP : b ∈ P := ih₂ b hb
          have hd : x - (a + b) ∈ RingHom.ker (i.app U).hom := by
            rw [RingHom.mem_ker, map_sub, map_add, hx, ha, hb, sub_self]
          have : (x - (a + b)) + (a + b) ∈ P := P.add_mem (hle hd) (P.add_mem haP hbP)
          simpa using this
        · intro r y _ ih x hx
          obtain ⟨a, ha⟩ := hsurj r
          obtain ⟨b, hb⟩ := hsurj y
          have hbP : b ∈ P := ih b hb
          have habP : a * b ∈ P := P.mul_mem_left a hbP
          have hd : x - a * b ∈ RingHom.ker (i.app U).hom := by
            rw [RingHom.mem_ker, map_sub, map_mul, hx, ha, hb, smul_eq_mul, sub_self]
          have : (x - a * b) + a * b ∈ P := P.add_mem (hle hd) habP
          simpa using this
      exact hsub _ hg g rfl
    · exact Ideal.le_comap_map
  have hQprime : Q.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have : P = ⊤ := by rw [← hcomap, htop, Ideal.comap_top]
      exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top this
    · intro a b hab
      obtain ⟨a', rfl⟩ := hsurj a
      obtain ⟨b', rfl⟩ := hsurj b
      have hab' : a' * b' ∈ P := by
        rw [← hcomap, Ideal.mem_comap, map_mul]
        exact hab
      rcases (hU.primeIdealOf ⟨x, hx⟩).isPrime.mem_or_mem hab' with ha' | hb'
      · exact Or.inl (Ideal.mem_map_of_mem _ ha')
      · exact Or.inr (Ideal.mem_map_of_mem _ hb')
  have hU' : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  let y : Y := hU'.fromSpec ⟨Q, hQprime⟩
  refine ⟨y, ?_⟩
  have h1 : i.base y = hU.fromSpec.base (PrimeSpectrum.comap (i.app U).hom ⟨Q, hQprime⟩) := by
    have hsq := IsAffineOpen.SpecMap_appLE_fromSpec i hU hU' (le_refl _)
    rw [Scheme.Hom.appLE_eq_app] at hsq
    exact congrArg (fun φ : Spec Γ(Y, i ⁻¹ᵁ U) ⟶ X ↦ φ.base ⟨Q, hQprime⟩) hsq.symm
  rw [h1]
  have h2 : PrimeSpectrum.comap (i.app U).hom ⟨Q, hQprime⟩ = hU.primeIdealOf ⟨x, hx⟩ := by
    ext g
    simp [PrimeSpectrum.comap, hcomap, P]
  rw [h2]
  exact hU.fromSpec_primeIdealOf ⟨x, hx⟩

end SchemeHelpers

section HolomorphicHelpers

noncomputable def holomorphicEval (n : ℕ) (z : complexAffine n) :
    (holomorphicSpace n).presheaf.stalk z →+* ℂ :=
  (Limits.colimit.desc ((OpenNhds.inclusion z).op ⋙ (holomorphicSpace n).presheaf)
    { pt := CommRingCat.of ℂ
      ι :=
        { app := fun U ↦ CommRingCat.ofHom
            { toFun := fun f ↦ f.val ⟨z, U.unop.2⟩
              map_zero' := rfl
              map_one' := rfl
              map_add' := fun _ _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl }
          naturality := fun _ _ _ ↦ rfl } }).hom

lemma holomorphicEval_germ (n : ℕ) (U : Opens (complexAffine n)) (z : complexAffine n)
    (hz : z ∈ U) (f : holomorphicSections U) :
    holomorphicEval n z ((holomorphicSpace n).presheaf.germ U z hz f) = f.val ⟨z, hz⟩ := by
  change (Limits.colimit.ι ((OpenNhds.inclusion z).op ⋙ (holomorphicSpace n).presheaf)
    (op ⟨U, hz⟩) ≫ Limits.colimit.desc _ _) f = _
  rw [Limits.colimit.ι_desc]
  rfl

lemma isUnit_germ_of_eval_ne_zero (n : ℕ) (U : Opens (complexAffine n)) (z : complexAffine n)
    (hz : z ∈ U) (f : holomorphicSections U) (hf : f.val ⟨z, hz⟩ ≠ 0) :
    IsUnit ((holomorphicSpace n).presheaf.germ U z hz f) := by
  obtain ⟨F, hF, hFeq⟩ := f.property
  have hFz : F z ≠ 0 := by rwa [hFeq ⟨z, hz⟩]
  have hcont : ContinuousOn F (U : Set (complexAffine n)) := hF.continuousOn
  have hopen : IsOpen { w : complexAffine n | w ∈ (U : Set (complexAffine n)) ∧ F w ≠ 0 } := by
    have h1 : IsOpen ((U : Set (complexAffine n)) ∩ F ⁻¹' {0}ᶜ) :=
      hcont.isOpen_inter_preimage U.isOpen isOpen_compl_singleton
    exact h1
  let V : Opens (complexAffine n) :=
    ⟨{ w : complexAffine n | w ∈ (U : Set (complexAffine n)) ∧ F w ≠ 0 }, hopen⟩
  have hVU : V ≤ U := fun _ hw ↦ hw.1
  have hzV : z ∈ V := ⟨hz, hFz⟩
  have hFinv : AnalyticOnNhd ℂ (fun w ↦ (F w)⁻¹) (V : Set (complexAffine n)) :=
    (hF.mono hVU).inv (fun _ hw ↦ hw.2)
  let fV : holomorphicSections V := (holomorphicSpace n).presheaf.map (homOfLE hVU).op f
  let g : holomorphicSections V :=
    ⟨fun w ↦ (F w.1)⁻¹, ⟨fun w ↦ (F w)⁻¹, hFinv, fun _ ↦ rfl⟩⟩
  let φ : holomorphicSections V →+* (holomorphicSpace n).presheaf.stalk z :=
    ((holomorphicSpace n).presheaf.germ V z hzV).hom
  have hmul : (holomorphicSpace n).presheaf.germ U z hz f * φ g = 1 := by
    have hres : (holomorphicSpace n).presheaf.germ U z hz f = φ fV :=
      ((holomorphicSpace n).presheaf.germ_res_apply (homOfLE hVU) z hzV f).symm
    have hprod : fV * g = 1 := by
      apply Subtype.ext
      funext w
      change f.val ⟨w.1, hVU w.2⟩ * (F w.1)⁻¹ = 1
      rw [← hFeq ⟨w.1, hVU w.2⟩]
      exact mul_inv_cancel₀ w.2.2
    exact (congrArg (· * φ g) hres).trans
      ((map_mul φ fV g).symm.trans ((congrArg φ hprod).trans (map_one φ)))
  exact isUnit_iff_exists_inv.mpr ⟨φ g, hmul⟩

end HolomorphicHelpers

section ClosedAnalyticSubspace

noncomputable def stalkEqIso {Z : TopCat.{0}} (F : Z.Presheaf CommRingCat.{0}) {a b : Z}
    (h : a = b) : F.stalk a ≅ F.stalk b :=
  F.stalkCongr (by rw [h])

lemma stalkEqIso_hom_eq {Z : TopCat.{0}} (F : Z.Presheaf CommRingCat.{0}) {a b : Z}
    (h : a = b) : (stalkEqIso F h).hom = eqToHom (by rw [h]) := by
  subst h
  simp [stalkEqIso]

lemma stalkEqIso_hom_germ {Z : TopCat.{0}} (F : Z.Presheaf CommRingCat.{0}) (U : Opens Z)
    {a b : Z} (h : a = b) (ha : a ∈ U) (s : F.obj (op U)) :
    (stalkEqIso F h).hom (F.germ U a ha s) = F.germ U b (h ▸ ha) s := by
  subst h
  simp [stalkEqIso]

lemma stalkEqIso_inv_germ {Z : TopCat.{0}} (F : Z.Presheaf CommRingCat.{0}) (U : Opens Z)
    {a b : Z} (h : a = b) (hb : b ∈ U) (s : F.obj (op U)) :
    (stalkEqIso F h).inv (F.germ U b hb s) = F.germ U a (h.symm ▸ hb) s := by
  subst h
  simp [stalkEqIso]

variable {X Y : Scheme.{0}} (p : X ⟶ complexPoint) [LocallyOfFiniteType p]
  (i : Y ⟶ X) [IsClosedImmersion i]
  (A : Analytification X.toLocallyRingedSpace (schemeScalars p))

def closedSet : Set A.space := A.comparison.base ⁻¹' Set.range i.base

lemma isClosed_closedSet : IsClosed (closedSet p i A) :=
  i.isClosedEmbedding.isClosed_range.preimage A.comparison.base.hom.continuous

def closedTop : TopCat.{0} := TopCat.of (closedSet p i A)

def ιBase : closedTop p i A ⟶ A.space.toTopCat :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

lemma isEmbedding_ιBase : IsEmbedding (ιBase p i A) := IsEmbedding.subtypeVal

noncomputable def yOf (x : closedTop p i A) : Y := x.2.choose

lemma hyOf (x : closedTop p i A) : i.base (yOf p i A x) = A.comparison.base x.1 :=
  x.2.choose_spec

noncomputable def idealAt (x : closedTop p i A) : Ideal (A.space.presheaf.stalk x.1) :=
  Ideal.map (A.comparison.stalkMap x.1).hom
    (Ideal.comap (stalkEqIso X.presheaf (hyOf p i A x).symm).hom.hom
      (RingHom.ker (i.stalkMap (yOf p i A x)).hom))

lemma idealAt_eq_map_ker_app (x : closedTop p i A) {U : Opens X} (hU : IsAffineOpen U)
    (hxU : A.comparison.base x.1 ∈ U) :
    idealAt p i A x =
      Ideal.map
        ((A.comparison.c.app (op U) ≫
          A.space.presheaf.germ ((Opens.map A.comparison.base).obj U) x.1 hxU).hom)
        (RingHom.ker (i.app U).hom) := by
  have hyU : i (yOf p i A x) ∈ U := by
    change i.base (yOf p i A x) ∈ U
    rw [hyOf p i A x]
    exact hxU
  have hker := ker_stalkMap_eq_map_ker_app i hU (yOf p i A x) hyU
  have hcomap :
      Ideal.comap (stalkEqIso X.presheaf (hyOf p i A x).symm).hom.hom
        (RingHom.ker (i.stalkMap (yOf p i A x)).hom) =
      Ideal.map (X.presheaf.germ U (A.comparison.base x.1) hxU).hom
        (RingHom.ker (i.app U).hom) := by
    rw [hker]
    apply le_antisymm
    · intro s hs
      rw [Ideal.mem_comap] at hs
      have hinv := Ideal.mem_map_of_mem (stalkEqIso X.presheaf (hyOf p i A x).symm).inv.hom hs
      rw [Ideal.map_map] at hinv
      have heq : (stalkEqIso X.presheaf (hyOf p i A x).symm).inv.hom.comp
          (X.presheaf.germ U (i (yOf p i A x)) hyU).hom =
          (X.presheaf.germ U (A.comparison.base x.1) hxU).hom := by
        ext g
        exact stalkEqIso_inv_germ X.presheaf U (hyOf p i A x).symm hyU g
      rw [heq] at hinv
      have hs' : (stalkEqIso X.presheaf (hyOf p i A x).symm).inv.hom
          ((stalkEqIso X.presheaf (hyOf p i A x).symm).hom.hom s) = s := by
        change ((stalkEqIso X.presheaf (hyOf p i A x).symm).hom ≫
          (stalkEqIso X.presheaf (hyOf p i A x).symm).inv) s = s
        simp
      rwa [hs'] at hinv
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have hcomm : (stalkEqIso X.presheaf (hyOf p i A x).symm).hom.hom
          (X.presheaf.germ U (A.comparison.base x.1) hxU g) =
          X.presheaf.germ U (i (yOf p i A x)) hyU g :=
        stalkEqIso_hom_germ X.presheaf U (hyOf p i A x).symm hxU g
      rw [hcomm]
      exact Ideal.mem_map_of_mem _ hg
  unfold idealAt
  rw [hcomap, Ideal.map_map]
  congr 1
  ext g
  change (A.comparison.stalkMap x.1) (X.presheaf.germ U (A.comparison.base x.1) hxU g) =
    A.space.presheaf.germ ((Opens.map A.comparison.base).obj U) x.1 hxU
      (A.comparison.c.app (op U) g)
  exact PresheafedSpace.stalkMap_germ_apply A.comparison.toHom U x.1 hxU g

lemma idealAt_le_maximalIdeal (x : closedTop p i A) :
    idealAt p i A x ≤ IsLocalRing.maximalIdeal (A.space.presheaf.stalk x.1) := by
  unfold idealAt
  rw [Ideal.map_le_iff_le_comap]
  intro s hs
  rw [Ideal.mem_comap] at hs ⊢
  rw [RingHom.mem_ker] at hs
  rw [IsLocalRing.mem_maximalIdeal]
  intro hunit
  have hunit1 : IsUnit s := isUnit_of_map_unit (A.comparison.stalkMap x.1).hom s hunit
  have hunit2 : IsUnit ((stalkEqIso X.presheaf (hyOf p i A x).symm).hom.hom s) :=
    hunit1.map _
  have hunit3 : IsUnit ((i.stalkMap (yOf p i A x)).hom
      ((stalkEqIso X.presheaf (hyOf p i A x).symm).hom.hom s)) :=
    hunit2.map _
  rw [hs] at hunit3
  exact not_isUnit_zero hunit3

lemma idealAt_ne_top (x : closedTop p i A) : idealAt p i A x ≠ ⊤ := by
  intro htop
  have h := idealAt_le_maximalIdeal p i A x
  rw [htop] at h
  exact IsLocalRing.maximalIdeal.isMaximal _ |>.ne_top (top_le_iff.mp h)

instance (x : closedTop p i A) :
    Nontrivial (A.space.presheaf.stalk x.1 ⧸ idealAt p i A x) :=
  ⟨⟨0, 1, fun h ↦ idealAt_ne_top p i A x
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp h.symm) isUnit_one)⟩⟩

instance (x : closedTop p i A) :
    IsLocalRing (A.space.presheaf.stalk x.1 ⧸ idealAt p i A x) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk (idealAt p i A x)) Ideal.Quotient.mk_surjective

def subsheafSections (W : Opens (closedTop p i A)) :
    Subring (∀ x : W, A.space.presheaf.stalk x.1.1 ⧸ idealAt p i A x.1) where
  carrier := { s | ∀ x : W, ∃ (U : Opens A.space) (_hx : x.1.1 ∈ U)
    (hUW : (Opens.map (ιBase p i A)).obj U ≤ W) (f : A.space.presheaf.obj (op U)),
    ∀ (y : closedTop p i A) (hyU : y.1 ∈ U),
      s ⟨y, hUW hyU⟩ = Ideal.Quotient.mk (idealAt p i A y) (A.space.presheaf.germ U y.1 hyU f) }
  zero_mem' := by
    intro x
    obtain ⟨U, hUopen, hUW⟩ := isOpen_induced_iff.mp W.isOpen
    refine ⟨⟨U, hUopen⟩, (Set.ext_iff.mp hUW x.1).mpr x.2,
      fun y hy ↦ (Set.ext_iff.mp hUW y).mp hy, 0, fun y hyU ↦ by simp⟩
  one_mem' := by
    intro x
    obtain ⟨U, hUopen, hUW⟩ := isOpen_induced_iff.mp W.isOpen
    refine ⟨⟨U, hUopen⟩, (Set.ext_iff.mp hUW x.1).mpr x.2,
      fun y hy ↦ (Set.ext_iff.mp hUW y).mp hy, 1, fun y hyU ↦ by simp⟩
  add_mem' := by
    intro s₁ s₂ hs₁ hs₂ x
    obtain ⟨U₁, hx₁, hU₁W, f₁, hf₁⟩ := hs₁ x
    obtain ⟨U₂, hx₂, hU₂W, f₂, hf₂⟩ := hs₂ x
    let U := U₁ ⊓ U₂
    refine ⟨U, ⟨hx₁, hx₂⟩, le_trans (fun _ hy ↦ hy.1) hU₁W,
      A.space.presheaf.map (homOfLE inf_le_left).op f₁ +
      A.space.presheaf.map (homOfLE inf_le_right).op f₂, fun y hy ↦ ?_⟩
    change s₁ ⟨y, _⟩ + s₂ ⟨y, _⟩ = _
    rw [map_add, map_add, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      ← hf₁ y hy.1, ← hf₂ y hy.2]
  mul_mem' := by
    intro s₁ s₂ hs₁ hs₂ x
    obtain ⟨U₁, hx₁, hU₁W, f₁, hf₁⟩ := hs₁ x
    obtain ⟨U₂, hx₂, hU₂W, f₂, hf₂⟩ := hs₂ x
    let U := U₁ ⊓ U₂
    refine ⟨U, ⟨hx₁, hx₂⟩, le_trans (fun _ hy ↦ hy.1) hU₁W,
      A.space.presheaf.map (homOfLE inf_le_left).op f₁ *
      A.space.presheaf.map (homOfLE inf_le_right).op f₂, fun y hy ↦ ?_⟩
    change s₁ ⟨y, _⟩ * s₂ ⟨y, _⟩ = _
    rw [map_mul, map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      ← hf₁ y hy.1, ← hf₂ y hy.2]
  neg_mem' := by
    intro s hs x
    obtain ⟨U, hx, hUW, f, hf⟩ := hs x
    refine ⟨U, hx, hUW, -f, fun y hy ↦ ?_⟩
    change -s ⟨y, _⟩ = _
    rw [map_neg, map_neg, ← hf y hy]

def subsheafRestrict {W₁ W₂ : Opens (closedTop p i A)} (h : W₁ ≤ W₂) :
    subsheafSections p i A W₂ →+* subsheafSections p i A W₁ where
  toFun s := ⟨fun x ↦ s.val ⟨x.1, h x.2⟩, by
    intro x
    obtain ⟨U, hxU, hUW₂, f, hf⟩ := s.property ⟨x.1, h x.2⟩
    obtain ⟨V, hVopen, hVW₁⟩ := isOpen_induced_iff.mp W₁.isOpen
    let U' : Opens A.space := U ⊓ ⟨V, hVopen⟩
    refine ⟨U', ⟨hxU, (Set.ext_iff.mp hVW₁ x.1).mpr x.2⟩,
      fun y hy ↦ (Set.ext_iff.mp hVW₁ y).mp hy.2,
      A.space.presheaf.map (homOfLE inf_le_left).op f, fun y hy ↦ ?_⟩
    rw [TopCat.Presheaf.germ_res_apply]
    exact hf y hy.1⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def closedPresheaf : (closedTop p i A).Presheaf CommRingCat.{0} where
  obj W := CommRingCat.of (subsheafSections p i A W.unop)
  map f := CommRingCat.ofHom (subsheafRestrict p i A (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

lemma closedPresheaf_isSheaf : (closedPresheaf p i A).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hmem : ∀ x : (⨆ k, U k : Opens (closedTop p i A)), ∃ k, x.1 ∈ U k := fun x ↦
    Opens.mem_iSup.mp x.2
  let glFun : ∀ x : (⨆ k, U k : Opens (closedTop p i A)),
      A.space.presheaf.stalk x.1.1 ⧸ idealAt p i A x.1 :=
    fun x ↦ (sf (hmem x).choose).val ⟨x.1, (hmem x).choose_spec⟩
  have hgl_eq : ∀ k (x : closedTop p i A) (hx : x ∈ U k),
      glFun ⟨x, le_iSup U k hx⟩ = (sf k).val ⟨x, hx⟩ := by
    intro k x hx
    dsimp only [glFun]
    set k₀ := (hmem ⟨x, le_iSup U k hx⟩).choose
    have hx₀ : x ∈ U k₀ := (hmem ⟨x, le_iSup U k hx⟩).choose_spec
    have hcomp := hsf k₀ k
    have hval := congrArg (fun t : subsheafSections p i A (U k₀ ⊓ U k) ↦ t.val ⟨x, ⟨hx₀, hx⟩⟩) hcomp
    exact hval
  have hgl_prop : glFun ∈ (subsheafSections p i A (⨆ k, U k)).carrier := by
    intro x
    obtain ⟨k, hxk⟩ := hmem x
    obtain ⟨V, hxV, hVUk, f, hf⟩ := (sf k).property ⟨x.1, hxk⟩
    refine ⟨V, hxV, le_trans hVUk (le_iSup U k), f, fun y hyV ↦ ?_⟩
    rw [hgl_eq k y (hVUk hyV)]
    exact hf y hyV
  let gl : subsheafSections p i A (⨆ k, U k) := ⟨glFun, hgl_prop⟩
  refine ⟨gl, fun k ↦ ?_, fun gl' hgl' ↦ ?_⟩
  · apply Subtype.ext
    funext x
    exact hgl_eq k x.1 x.2
  · apply Subtype.ext
    funext x
    obtain ⟨k, hxk⟩ := hmem x
    have h1 := congrArg (fun t : subsheafSections p i A (U k) ↦ t.val ⟨x.1, hxk⟩) (hgl' k)
    have h2 := hgl_eq k x.1 hxk
    exact h1.trans h2.symm

noncomputable def closedSheafedSpace : SheafedSpace CommRingCat.{0} where
  carrier := closedTop p i A
  presheaf := closedPresheaf p i A
  IsSheaf := closedPresheaf_isSheaf p i A

noncomputable def ιC :
    A.space.presheaf ⟶ ιBase p i A _* closedPresheaf p i A where
  app U := CommRingCat.ofHom
    { toFun := fun f ↦
        ⟨fun y ↦ Ideal.Quotient.mk (idealAt p i A y.1) (A.space.presheaf.germ U.unop y.1.1 y.2 f),
          fun x ↦ ⟨U.unop, x.2, le_refl _, f, fun _ _ ↦ rfl⟩⟩
      map_zero' := by apply Subtype.ext; funext y; simp
      map_one' := by apply Subtype.ext; funext y; simp
      map_add' := fun f g ↦ by apply Subtype.ext; funext y; simp
      map_mul' := fun f g ↦ by apply Subtype.ext; funext y; simp }
  naturality U V f := by
    ext g
    apply Subtype.ext
    funext y
    exact congrArg (Ideal.Quotient.mk (idealAt p i A y.1))
      (TopCat.Presheaf.germ_res_apply A.space.presheaf f.unop y.1.1 y.2 g)

noncomputable def stalkToQuot (x : closedTop p i A) :
    (closedPresheaf p i A).stalk x ⟶
      CommRingCat.of (A.space.presheaf.stalk x.1 ⧸ idealAt p i A x) :=
  Limits.colimit.desc ((OpenNhds.inclusion x).op ⋙ closedPresheaf p i A)
    { pt := CommRingCat.of (A.space.presheaf.stalk x.1 ⧸ idealAt p i A x)
      ι :=
        { app := fun W ↦ CommRingCat.ofHom
            { toFun := fun s ↦ s.val ⟨x, W.unop.2⟩
              map_zero' := rfl
              map_one' := rfl
              map_add' := fun _ _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl }
          naturality := fun _ _ _ ↦ rfl } }

lemma stalkToQuot_germ (x : closedTop p i A) (W : Opens (closedTop p i A)) (hx : x ∈ W)
    (s : subsheafSections p i A W) :
    stalkToQuot p i A x ((closedPresheaf p i A).germ W x hx s) = s.val ⟨x, hx⟩ := by
  change (Limits.colimit.ι ((OpenNhds.inclusion x).op ⋙ closedPresheaf p i A)
    (op ⟨W, hx⟩) ≫ Limits.colimit.desc _ _) s = _
  rw [Limits.colimit.ι_desc]
  rfl

lemma stalkToQuot_bijective (x : closedTop p i A) :
    Function.Bijective (stalkToQuot p i A x) := by
  constructor
  · apply (RingHom.injective_iff_ker_eq_bot (f := (stalkToQuot p i A x).hom)).mpr
    refine (Submodule.eq_bot_iff _).mpr fun g hg ↦ ?_
    obtain ⟨W, hxW, s, rfl⟩ := (closedPresheaf p i A).exists_germ_eq g
    rw [RingHom.mem_ker] at hg
    have hsx : s.val ⟨x, hxW⟩ = 0 := by
      rwa [← stalkToQuot_germ p i A x W hxW s]
    obtain ⟨U, hxU, hUW, f, hf⟩ := s.property ⟨x, hxW⟩
    have hf_mem : A.space.presheaf.germ U x.1 hxU f ∈ idealAt p i A x := by
      have h1 := hf x hxU
      rw [hsx] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1.symm
    obtain ⟨_, ⟨V_X, hVX, rfl⟩, hxVX, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (A.comparison.base x.1)) isOpen_univ
    rw [idealAt_eq_map_ker_app p i A x hVX hxVX] at hf_mem
    have hspan : ∃ (U' : Opens A.space) (hxU' : x.1 ∈ U') (hU'U : U' ≤ U),
        ∀ (y : closedTop p i A) (hyU' : y.1 ∈ U'),
          A.space.presheaf.germ U y.1 (hU'U hyU') f ∈ idealAt p i A y := by
      refine Submodule.span_induction (p := fun r _ ↦
        ∀ (U₀ : Opens A.space) (hx₀ : x.1 ∈ U₀) (f₀ : A.space.presheaf.obj (op U₀)),
          A.space.presheaf.germ U₀ x.1 hx₀ f₀ = r →
          ∃ (U' : Opens A.space) (hxU' : x.1 ∈ U') (hU'U₀ : U' ≤ U₀),
            ∀ (y : closedTop p i A) (hyU' : y.1 ∈ U'),
              A.space.presheaf.germ U₀ y.1 (hU'U₀ hyU') f₀ ∈ idealAt p i A y)
        ?_ ?_ ?_ ?_ hf_mem U hxU f rfl
      · rintro _ ⟨g_ker, hg_ker, rfl⟩ U₀ hx₀ f₀ hf₀
        have heq : A.space.presheaf.germ U₀ x.1 hx₀ f₀ =
            A.space.presheaf.germ ((Opens.map A.comparison.base).obj V_X) x.1 hxVX
              (A.comparison.c.app (op V_X) g_ker) := hf₀
        obtain ⟨W₀, hxW₀, hW₀U₀, hW₀VX, hres⟩ :=
          A.space.presheaf.germ_eq x.1 hx₀ hxVX f₀ (A.comparison.c.app (op V_X) g_ker) heq
        refine ⟨W₀, hxW₀, leOfHom hW₀U₀, fun y hyW₀ ↦ ?_⟩
        rw [idealAt_eq_map_ker_app p i A y hVX (leOfHom hW₀VX hyW₀)]
        have hg1 : A.space.presheaf.germ U₀ y.1 (leOfHom hW₀U₀ hyW₀) f₀ =
            A.space.presheaf.germ W₀ y.1 hyW₀ (A.space.presheaf.map hW₀U₀.op f₀) := by
          rw [TopCat.Presheaf.germ_res_apply]
        rw [hg1, hres, TopCat.Presheaf.germ_res_apply]
        exact Ideal.mem_map_of_mem _ hg_ker
      · intro U₀ hx₀ f₀ hf₀
        have heq : A.space.presheaf.germ U₀ x.1 hx₀ f₀ =
            A.space.presheaf.germ U₀ x.1 hx₀ 0 := by simpa using hf₀
        obtain ⟨W₀, hxW₀, hW₀U₀, _, hres⟩ := A.space.presheaf.germ_eq x.1 hx₀ hx₀ f₀ 0 heq
        refine ⟨W₀, hxW₀, leOfHom hW₀U₀, fun y hyW₀ ↦ ?_⟩
        have hg1 : A.space.presheaf.germ U₀ y.1 (leOfHom hW₀U₀ hyW₀) f₀ =
            A.space.presheaf.germ W₀ y.1 hyW₀ (A.space.presheaf.map hW₀U₀.op f₀) := by
          rw [TopCat.Presheaf.germ_res_apply]
        rw [hg1, hres, map_zero, map_zero]
        exact Ideal.zero_mem _
      · intro r₁ r₂ _ _ ih₁ ih₂ U₀ hx₀ f₀ hf₀
        obtain ⟨U₁, hx₁, f₁, rfl⟩ := A.space.presheaf.exists_germ_eq r₁
        obtain ⟨U₂, hx₂, f₂, rfl⟩ := A.space.presheaf.exists_germ_eq r₂
        obtain ⟨W₁, hxW₁, hW₁, h₁⟩ := ih₁ U₁ hx₁ f₁ rfl
        obtain ⟨W₂, hxW₂, hW₂, h₂⟩ := ih₂ U₂ hx₂ f₂ rfl
        let W₁₂ := W₁ ⊓ W₂
        have hx₁₂ : x.1 ∈ W₁₂ := ⟨hxW₁, hxW₂⟩
        let f₁₂ := A.space.presheaf.map (homOfLE (le_trans inf_le_left hW₁)).op f₁ +
          A.space.presheaf.map (homOfLE (le_trans inf_le_right hW₂)).op f₂
        have heq : A.space.presheaf.germ U₀ x.1 hx₀ f₀ =
            A.space.presheaf.germ W₁₂ x.1 hx₁₂ f₁₂ := by
          rw [hf₀, map_add, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
        obtain ⟨W₀, hxW₀, hW₀U₀, hW₀₁₂, hres⟩ :=
          A.space.presheaf.germ_eq x.1 hx₀ hx₁₂ f₀ f₁₂ heq
        refine ⟨W₀, hxW₀, leOfHom hW₀U₀, fun y hyW₀ ↦ ?_⟩
        have hg1 : A.space.presheaf.germ U₀ y.1 (leOfHom hW₀U₀ hyW₀) f₀ =
            A.space.presheaf.germ W₀ y.1 hyW₀ (A.space.presheaf.map hW₀U₀.op f₀) := by
          rw [TopCat.Presheaf.germ_res_apply]
        rw [hg1, hres, TopCat.Presheaf.germ_res_apply, map_add,
          TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
        exact Ideal.add_mem _ (h₁ y (leOfHom hW₀₁₂ hyW₀).1) (h₂ y (leOfHom hW₀₁₂ hyW₀).2)
      · intro a r _ ih U₀ hx₀ f₀ hf₀
        obtain ⟨U₁, hx₁, f₁, rfl⟩ := A.space.presheaf.exists_germ_eq a
        obtain ⟨U₂, hx₂, f₂, rfl⟩ := A.space.presheaf.exists_germ_eq r
        obtain ⟨W₂, hxW₂, hW₂, h₂⟩ := ih U₂ hx₂ f₂ rfl
        let W₁₂ := U₁ ⊓ W₂
        have hx₁₂ : x.1 ∈ W₁₂ := ⟨hx₁, hxW₂⟩
        let f₁₂ := A.space.presheaf.map (homOfLE inf_le_left).op f₁ *
          A.space.presheaf.map (homOfLE (le_trans inf_le_right hW₂)).op f₂
        have heq : A.space.presheaf.germ U₀ x.1 hx₀ f₀ =
            A.space.presheaf.germ W₁₂ x.1 hx₁₂ f₁₂ := by
          rw [hf₀, map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
          rfl
        obtain ⟨W₀, hxW₀, hW₀U₀, hW₀₁₂, hres⟩ :=
          A.space.presheaf.germ_eq x.1 hx₀ hx₁₂ f₀ f₁₂ heq
        refine ⟨W₀, hxW₀, leOfHom hW₀U₀, fun y hyW₀ ↦ ?_⟩
        have hg1 : A.space.presheaf.germ U₀ y.1 (leOfHom hW₀U₀ hyW₀) f₀ =
            A.space.presheaf.germ W₀ y.1 hyW₀ (A.space.presheaf.map hW₀U₀.op f₀) := by
          rw [TopCat.Presheaf.germ_res_apply]
        rw [hg1, hres, TopCat.Presheaf.germ_res_apply, map_mul,
          TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
        exact Ideal.mul_mem_left _ _ (h₂ y (leOfHom hW₀₁₂ hyW₀).2)
    obtain ⟨U', hxU', hU'U, hmem'⟩ := hspan
    let W' : Opens (closedTop p i A) := (Opens.map (ιBase p i A)).obj U'
    have hxW' : x ∈ W' := hxU'
    have hW'W : W' ≤ W := le_trans (fun _ hy ↦ hU'U hy) hUW
    have hres_zero : (closedPresheaf p i A).map (homOfLE hW'W).op s = 0 := by
      apply Subtype.ext
      funext y
      change s.val ⟨y.1, hW'W y.2⟩ = 0
      rw [hf y.1 (hU'U y.2)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem' y.1 y.2)
    have hgerm_eq : (closedPresheaf p i A).germ W x hxW s =
        (closedPresheaf p i A).germ W' x hxW'
          ((closedPresheaf p i A).map (homOfLE hW'W).op s) := by
      rw [TopCat.Presheaf.germ_res_apply]
    rw [hgerm_eq, hres_zero, map_zero]
  · intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨U, hxU, f, rfl⟩ := A.space.presheaf.exists_germ_eq r
    refine ⟨(closedPresheaf p i A).germ ((Opens.map (ιBase p i A)).obj U) x hxU
      ((ιC p i A).app (op U) f), ?_⟩
    exact stalkToQuot_germ p i A x ((Opens.map (ιBase p i A)).obj U) hxU ((ιC p i A).app (op U) f)

noncomputable def stalkRingEquiv (x : closedTop p i A) :
    (closedPresheaf p i A).stalk x ≃+*
      (A.space.presheaf.stalk x.1 ⧸ idealAt p i A x) :=
  RingEquiv.ofBijective (stalkToQuot p i A x).hom (stalkToQuot_bijective p i A x)

noncomputable def closedSpace : LocallyRingedSpace.{0} where
  toSheafedSpace := closedSheafedSpace p i A
  isLocalRing x := by
    let x' : closedTop p i A := x
    letI : Nontrivial (A.space.presheaf.stalk x'.1 ⧸ idealAt p i A x') :=
      ⟨⟨0, 1, fun h ↦ idealAt_ne_top p i A x'
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp h.symm) isUnit_one)⟩⟩
    letI : IsLocalRing (A.space.presheaf.stalk x'.1 ⧸ idealAt p i A x') :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (idealAt p i A x')) Ideal.Quotient.mk_surjective
    exact (stalkRingEquiv p i A x').symm.isLocalRing

noncomputable def ιPresheafed :
    (closedSpace p i A).toPresheafedSpace ⟶ A.space.toPresheafedSpace where
  base := ιBase p i A
  c := ιC p i A

lemma stalkToQuot_comp_ιStalkMap (x : closedTop p i A) :
    ((ιPresheafed p i A).stalkMap x ≫ stalkToQuot p i A x).hom =
      Ideal.Quotient.mk (idealAt p i A x) := by
  ext r
  obtain ⟨U, hxU, f, rfl⟩ := A.space.presheaf.exists_germ_eq r
  exact (congrArg (stalkToQuot p i A x)
    (PresheafedSpace.stalkMap_germ_apply (ιPresheafed p i A) U x hxU f)).trans
    (stalkToQuot_germ p i A x ((Opens.map (ιBase p i A)).obj U) hxU ((ιC p i A).app (op U) f))

noncomputable def ι : closedSpace p i A ⟶ A.space where
  toHom := ιPresheafed p i A
  prop x := by
    refine ⟨fun a ha ↦ ?_⟩
    let a' : A.space.presheaf.stalk x.1 := a
    have ha' : IsUnit (Ideal.Quotient.mk (idealAt p i A x) a') := by
      rw [← stalkToQuot_comp_ιStalkMap p i A x]
      exact ha.map (stalkToQuot p i A x).hom
    by_contra hnot
    have hmem : a' ∈ IsLocalRing.maximalIdeal (A.space.presheaf.stalk x.1) :=
      (IsLocalRing.mem_maximalIdeal a').mpr hnot
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
      (↑ha'.unit⁻¹ : A.space.presheaf.stalk x.1 ⧸ idealAt p i A x)
    have h1 : Ideal.Quotient.mk (idealAt p i A x) (a' * b - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hb]
      simp
    have h2 : a' * b - 1 ∈ idealAt p i A x := Ideal.Quotient.eq_zero_iff_mem.mp h1
    have h3 : a' * b - 1 ∈ IsLocalRing.maximalIdeal (A.space.presheaf.stalk x.1) :=
      idealAt_le_maximalIdeal p i A x h2
    have h4 : a' * b ∈ IsLocalRing.maximalIdeal (A.space.presheaf.stalk x.1) :=
      Ideal.mul_mem_right b _ hmem
    have h5 : (1 : A.space.presheaf.stalk x.1) ∈
        IsLocalRing.maximalIdeal (A.space.presheaf.stalk x.1) := by
      have hsub := Ideal.sub_mem _ h4 h3
      rwa [sub_sub_cancel] at hsub
    exact (IsLocalRing.mem_maximalIdeal 1).mp h5 isUnit_one

lemma ι_stalkMap_surjective (x : closedTop p i A) :
    Function.Surjective ((ι p i A).stalkMap x) := by
  intro t
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((stalkToQuot p i A x) t)
  refine ⟨r, (stalkToQuot_bijective p i A x).1 ?_⟩
  change ((ιPresheafed p i A).stalkMap x ≫ stalkToQuot p i A x) r = stalkToQuot p i A x t
  rw [show ((ιPresheafed p i A).stalkMap x ≫ stalkToQuot p i A x) r =
      Ideal.Quotient.mk (idealAt p i A x) r from
    congrArg (fun φ : _ →+* _ ↦ φ r) (stalkToQuot_comp_ιStalkMap p i A x)]
  exact hr

lemma ker_ι_stalkMap (x : closedTop p i A) :
    RingHom.ker ((ι p i A).stalkMap x).hom = idealAt p i A x := by
  ext r
  let r' : A.space.presheaf.stalk x.1 := r
  constructor
  · intro hr
    have h0 : stalkToQuot p i A x ((ιPresheafed p i A).stalkMap x r') = 0 := by
      have hr' : (ιPresheafed p i A).stalkMap x r' = 0 := RingHom.mem_ker.mp hr
      rw [hr']
      exact map_zero (stalkToQuot p i A x).hom
    have hmk : Ideal.Quotient.mk (idealAt p i A x) r' = 0 :=
      (congrArg (fun φ : _ →+* _ ↦ φ r') (stalkToQuot_comp_ιStalkMap p i A x)).symm.trans h0
    have hmem : r' ∈ idealAt p i A x := Ideal.Quotient.eq_zero_iff_mem.mp hmk
    exact hmem
  · intro hr
    have hr' : r' ∈ idealAt p i A x := hr
    have hmk : Ideal.Quotient.mk (idealAt p i A x) r' = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hr'
    have h0 : stalkToQuot p i A x ((ιPresheafed p i A).stalkMap x r') = 0 :=
      (congrArg (fun φ : _ →+* _ ↦ φ r') (stalkToQuot_comp_ιStalkMap p i A x)).trans hmk
    exact RingHom.mem_ker.mpr
      ((stalkToQuot_bijective p i A x).1 (h0.trans (map_zero (stalkToQuot p i A x).hom).symm))

lemma analyticImmersion_ι : analyticImmersion (ι p i A) := by
  refine ⟨isEmbedding_ιBase p i A, ?_⟩
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U s x hxU
  by_cases hxS : x ∈ closedSet p i A
  · obtain ⟨U', hxU', hU'U, f, hf⟩ := s.property ⟨⟨x, hxS⟩, hxU⟩
    refine ⟨U' ⊓ U, inf_le_right, ⟨A.space.presheaf.map (homOfLE inf_le_left).op f, ?_⟩,
      ⟨hxU', hxU⟩⟩
    apply Subtype.ext
    funext y
    exact (congrArg (Ideal.Quotient.mk (idealAt p i A y.1))
      (TopCat.Presheaf.germ_res_apply A.space.presheaf (homOfLE inf_le_left) y.1.1 y.2 f)).trans
      (hf y.1 y.2.1).symm
  · let V : Opens A.space := U ⊓ ⟨(closedSet p i A)ᶜ, (isClosed_closedSet p i A).isOpen_compl⟩
    refine ⟨V, inf_le_left, ⟨0, ?_⟩, ⟨hxU, hxS⟩⟩
    apply Subtype.ext
    funext y
    exact False.elim (y.2.2 y.1.2)

noncomputable def closedConstants : Scalars (closedSpace p i A) :=
  A.constants ≫ LocallyRingedSpace.Γ.map (ι p i A).op

end ClosedAnalyticSubspace

section AnalyticStructure

variable {X Y : Scheme.{0}} (p : X ⟶ complexPoint) [LocallyOfFiniteType p]
  (i : Y ⟶ X) [IsClosedImmersion i]
  (A : Analytification X.toLocallyRingedSpace (schemeScalars p))

noncomputable def restrictMap {T₁ T₂ : LocallyRingedSpace.{0}} (f : T₁ ⟶ T₂)
    (V₁ : Opens T₁.toTopCat) (V₂ : Opens T₂.toTopCat) (hV : V₁ ≤ (Opens.map f.base).obj V₂) :
    (T₁.restrict (Opens.isOpenEmbedding V₁)).toPresheafedSpace ⟶
      (T₂.restrict (Opens.isOpenEmbedding V₂)).toPresheafedSpace where
  base := TopCat.ofHom ⟨fun x ↦ ⟨f.base x.1, hV x.2⟩,
    Continuous.subtype_mk (f.base.hom.continuous.comp continuous_subtype_val) _⟩
  c :=
    { app := fun W ↦
        f.c.app (op ((Opens.isOpenEmbedding V₂).functor.obj W.unop)) ≫
          T₁.presheaf.map (homOfLE (by
            intro x hx
            obtain ⟨y, hy, hyx⟩ := hx
            refine ⟨⟨f.base x, hV (by subst hyx; exact y.2)⟩, ?_, rfl⟩
            subst hyx
            exact hy)).op
      naturality := fun W₁ W₂ g ↦ by
        have hnat := f.c.naturality ((Opens.isOpenEmbedding V₂).functor.map g.unop).op
        change T₂.presheaf.map ((Opens.isOpenEmbedding V₂).functor.map g.unop).op ≫
            (f.c.app (op ((Opens.isOpenEmbedding V₂).functor.obj W₂.unop)) ≫
              T₁.presheaf.map (homOfLE _).op) =
          (f.c.app (op ((Opens.isOpenEmbedding V₂).functor.obj W₁.unop)) ≫
            T₁.presheaf.map (homOfLE _).op) ≫
            T₁.presheaf.map _
        rw [← Category.assoc, hnat, Category.assoc, Category.assoc,
          ← CategoryTheory.Functor.map_comp]
        exact congrArg (f.c.app (op ((Opens.isOpenEmbedding V₂).functor.obj W₁.unop)) ≫ ·)
          (T₁.presheaf.map_comp _ _).symm }

lemma restrictMap_comp_ofRestrict {T₁ T₂ : LocallyRingedSpace.{0}} (f : T₁ ⟶ T₂)
    (V₁ : Opens T₁.toTopCat) (V₂ : Opens T₂.toTopCat) (hV : V₁ ≤ (Opens.map f.base).obj V₂) :
    restrictMap f V₁ V₂ hV ≫ (T₂.ofRestrict (Opens.isOpenEmbedding V₂)).toHom =
      (T₁.ofRestrict (Opens.isOpenEmbedding V₁)).toHom ≫ f.toHom := by
  refine PresheafedSpace.ext _ _ (by ext x; rfl) ?_
  refine NatTrans.ext (funext fun W ↦ ?_)
  have hnat := f.c.naturality
    ((Opens.isOpenEmbedding V₂).isOpenMap.adjunction.counit.app W.unop).op
  dsimp only [Functor.comp_obj, Functor.id_obj] at hnat
  change (T₂.presheaf.map ((Opens.isOpenEmbedding V₂).isOpenMap.adjunction.counit.app W.unop).op ≫
      (f.c.app (op ((Opens.isOpenEmbedding V₂).functor.obj
        ((Opens.map (Opens.inclusion' V₂)).obj W.unop))) ≫
        T₁.presheaf.map (homOfLE _).op)) ≫
      T₁.presheaf.map _ =
    f.c.app W ≫ T₁.presheaf.map _
  rw [← Category.assoc (T₂.presheaf.map _)]
  refine (congrArg (· ≫ T₁.presheaf.map _)
    (congrArg (· ≫ T₁.presheaf.map _) hnat)).trans ?_
  rw [Category.assoc, Category.assoc]
  exact congrArg (f.c.app W ≫ ·)
    ((congrArg (_ ≫ ·) (T₁.presheaf.map_comp _ _).symm).trans (T₁.presheaf.map_comp _ _).symm)

def finInf {α : Type*} [TopologicalSpace α] {m : ℕ} (V : Fin m → Opens α) : Opens α :=
  ⟨⋂ l, (V l : Set α), isOpen_iInter_of_finite fun l ↦ (V l).isOpen⟩

lemma mem_finInf {α : Type*} [TopologicalSpace α] {m : ℕ} {V : Fin m → Opens α} {x : α} :
    x ∈ finInf V ↔ ∀ l, x ∈ V l :=
  Set.mem_iInter

lemma isComplexAnalytic_closedSpace :
    IsComplexAnalytic (closedSpace p i A) (closedConstants p i A) := by
  intro x
  obtain ⟨V_A, hxV_A, n, r, U, g, j, hj_emb, hj_range, hj_stalk, hj_const⟩ := A.analytic x.1
  obtain ⟨_, ⟨W_X, hWX, rfl⟩, hxWX, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (A.comparison.base x.1)) isOpen_univ
  haveI hnoeth : IsNoetherianRing Γ(X, W_X) := isNoetherianRing_of_isAffineOpen p hWX
  obtain ⟨s_fin, hs_fin⟩ :=
    (isNoetherianRing_iff_ideal_fg Γ(X, W_X)).mp hnoeth (RingHom.ker (i.app W_X).hom)
  let m := Fintype.card s_fin
  let e_fin : Fin m ≃ s_fin := (Fintype.equivFin s_fin).symm
  let f_gen : Fin m → Γ(X, W_X) := fun l ↦ (e_fin l).1
  have hker_span : RingHom.ker (i.app W_X).hom = Ideal.span (Set.range f_gen) := by
    rw [← hs_fin]
    congr 1
    ext a
    constructor
    · intro ha
      exact ⟨e_fin.symm ⟨a, ha⟩, by simp [f_gen]⟩
    · rintro ⟨l, rfl⟩
      exact (e_fin l).2
  let W_A : Opens A.space := (Opens.map A.comparison.base).obj W_X
  have hxWA : x.1 ∈ W_A := hxWX
  let h_sec : Fin m → A.space.presheaf.obj (op W_A) := fun l ↦
    A.comparison.c.app (op W_X) (f_gen l)
  -- Lift each h_sec l at x.1 through j.stalkMap ⟨x.1, hxV_A⟩
  have hlift : ∀ l : Fin m, ∃ (U_l : Opens (complexAffine n)) (hz_l : j.base ⟨x.1, hxV_A⟩ ∈ U_l)
      (q_l : holomorphicSections U_l) (V_l : Opens A.space) (hxV_l : x.1 ∈ V_l)
      (hV_l_A : V_l ≤ V_A) (hV_l_W : V_l ≤ W_A)
      (hV_l_U : ∀ y (hy : y ∈ V_l), j.base ⟨y, hV_l_A hy⟩ ∈ U_l),
      ∀ (y : A.space) (hy : y ∈ V_l),
        j.stalkMap ⟨y, hV_l_A hy⟩ ((holomorphicSpace n).presheaf.germ U_l (j.base ⟨y, hV_l_A hy⟩)
          (hV_l_U y hy) q_l) =
        (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).stalkMap ⟨y, hV_l_A hy⟩
          (A.space.presheaf.germ W_A y (hV_l_W hy) (h_sec l)) := by
    intro l
    obtain ⟨_, hj_surj, _⟩ := hj_stalk ⟨x.1, hxV_A⟩
    obtain ⟨germ_q, hgerm_q⟩ := hj_surj
      ((A.space.ofRestrict (Opens.isOpenEmbedding V_A)).stalkMap ⟨x.1, hxV_A⟩
        (A.space.presheaf.germ W_A x.1 hxWA (h_sec l)))
    obtain ⟨U_l, hz_l, q_l, rfl⟩ := (holomorphicSpace n).presheaf.exists_germ_eq germ_q
    -- Compare the two sections on V_A ∩ W_A ∩ j⁻¹ U_l
    let U_l_pre : Opens (A.space.restrict (Opens.isOpenEmbedding V_A)).toTopCat :=
      (Opens.map j.base).obj U_l
    let W_A_res : Opens (A.space.restrict (Opens.isOpenEmbedding V_A)).toTopCat :=
      (Opens.map (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).base).obj W_A
    have heq_stalk :
        (A.space.restrict (Opens.isOpenEmbedding V_A)).presheaf.germ U_l_pre ⟨x.1, hxV_A⟩ hz_l
          (j.c.app (op U_l) q_l) =
        (A.space.restrict (Opens.isOpenEmbedding V_A)).presheaf.germ W_A_res ⟨x.1, hxV_A⟩ hxWA
          ((A.space.ofRestrict (Opens.isOpenEmbedding V_A)).c.app (op W_A) (h_sec l)) := by
      rw [← PresheafedSpace.stalkMap_germ_apply j U_l ⟨x.1, hxV_A⟩ hz_l q_l,
        ← PresheafedSpace.stalkMap_germ_apply
          (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).toHom W_A ⟨x.1, hxV_A⟩ hxWA (h_sec l)]
      exact hgerm_q
    obtain ⟨W_0, hxW_0, hW_0_U, hW_0_W, hres_eq⟩ :=
      (A.space.restrict (Opens.isOpenEmbedding V_A)).presheaf.germ_eq ⟨x.1, hxV_A⟩ hz_l hxWA
        (j.c.app (op U_l) q_l)
        ((A.space.ofRestrict (Opens.isOpenEmbedding V_A)).c.app (op W_A) (h_sec l)) heq_stalk
    let V_l : Opens A.space := (Opens.isOpenEmbedding V_A).functor.obj W_0
    have hxV_l : x.1 ∈ V_l := ⟨⟨x.1, hxV_A⟩, hxW_0, rfl⟩
    have hV_l_A : V_l ≤ V_A := by
      rintro y ⟨⟨y', hy'⟩, _, rfl⟩
      exact hy'
    have hV_l_W : V_l ≤ W_A := by
      rintro y ⟨y', hy', rfl⟩
      exact leOfHom hW_0_W hy'
    have hV_l_U : ∀ y (hy : y ∈ V_l), j.base ⟨y, hV_l_A hy⟩ ∈ U_l := by
      rintro y ⟨y', hy', rfl⟩
      exact leOfHom hW_0_U hy'
    refine ⟨U_l, hz_l, q_l, V_l, hxV_l, hV_l_A, hV_l_W, hV_l_U, fun y hy ↦ ?_⟩
    let yV : (A.space.restrict (Opens.isOpenEmbedding V_A)).toPresheafedSpace := ⟨y, hV_l_A hy⟩
    have hyW_0 : yV ∈ W_0 := by
      obtain ⟨y', hy', rfl⟩ := hy
      exact hy'
    have hst1 := PresheafedSpace.stalkMap_germ_apply j U_l yV (hV_l_U y hy) q_l
    have hst2 := PresheafedSpace.stalkMap_germ_apply
      (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).toHom W_A yV (hV_l_W hy) (h_sec l)
    have h1 := (TopCat.Presheaf.germ_res_apply
      (A.space.restrict (Opens.isOpenEmbedding V_A)).presheaf hW_0_U yV hyW_0
      (j.c.app (op U_l) q_l)).symm
    have h2 := (TopCat.Presheaf.germ_res_apply
      (A.space.restrict (Opens.isOpenEmbedding V_A)).presheaf hW_0_W yV hyW_0
      ((A.space.ofRestrict (Opens.isOpenEmbedding V_A)).c.app (op W_A) (h_sec l))).symm
    exact ((hst1.trans h1).trans (congrArg _ hres_eq)).trans (h2.symm.trans hst2.symm)
  choose U_l hz_l q_l V_l hxV_l hV_l_A hV_l_W hV_l_U hV_l_eq using hlift
  let V'_A : Opens A.space := V_A ⊓ W_A ⊓ finInf V_l
  have hxV'_A : x.1 ∈ V'_A := ⟨⟨hxV_A, hxWA⟩, mem_finInf.mpr fun l ↦ hxV_l l⟩
  have hV'_A_VA : V'_A ≤ V_A := le_trans inf_le_left inf_le_left
  have hV'_A_WA : V'_A ≤ W_A := le_trans inf_le_left inf_le_right
  -- Express V'_A inside V_A as preimage of an open U_0 in complexAffine n
  let V'_sub : Set V_A := { y : V_A | y.1 ∈ V'_A }
  have hV'_sub_open : IsOpen V'_sub := V'_A.isOpen.preimage continuous_subtype_val
  obtain ⟨U_0_set, hU_0_open, hU_0_eq⟩ := hj_emb.isInducing.isOpen_iff.mp hV'_sub_open
  let U_0 : Opens (complexAffine n) := ⟨U_0_set, hU_0_open⟩
  let U' : Opens (complexAffine n) := U ⊓ U_0 ⊓ finInf U_l
  have hU'_U : U' ≤ U := le_trans inf_le_left inf_le_left
  have hU'_U0 : U' ≤ U_0 := le_trans inf_le_left inf_le_right
  have hU'_Ul : ∀ l : Fin m, U' ≤ U_l l := fun l _ hz ↦ mem_finInf.mp hz.2 l
  let V''_sub : Opens V_A := (Opens.map j.base).obj U'
  let V''_A : Opens A.space := (Opens.isOpenEmbedding V_A).functor.obj V''_sub
  have hV''_V' : V''_A ≤ V'_A := by
    rintro y ⟨y', hy', rfl⟩
    have hy0 : j.base y' ∈ U_0 := hU'_U0 hy'
    have : y' ∈ j.base ⁻¹' U_0_set := hy0
    rw [hU_0_eq] at this
    exact this
  have hxV''_A : x.1 ∈ V''_A := by
    refine ⟨⟨x.1, hxV_A⟩, ?_, rfl⟩
    refine ⟨⟨(hj_range (j.base ⟨x.1, hxV_A⟩)).mp ⟨⟨x.1, hxV_A⟩, rfl⟩ |>.1, ?_⟩, ?_⟩
    · change ⟨x.1, hxV_A⟩ ∈ j.base ⁻¹' U_0_set
      rw [hU_0_eq]
      exact hxV'_A
    · exact mem_finInf.mpr fun l ↦ hz_l l
  let V_Z : Opens (closedSpace p i A).toTopCat := (Opens.map (ι p i A).base).obj V''_A
  have hxV_Z : x ∈ V_Z := hxV''_A
  let g' : Fin (r + m) → holomorphicSections U' :=
    Fin.append (fun k ↦ holomorphicRestrict hU'_U (g k))
      (fun l ↦ holomorphicRestrict (hU'_Ul l) (q_l l))
  let res_ι : ((closedSpace p i A).restrict (Opens.isOpenEmbedding V_Z)).toPresheafedSpace ⟶
      (A.space.restrict (Opens.isOpenEmbedding V_A)).toPresheafedSpace :=
    restrictMap (ι p i A) V_Z V_A (fun y hy ↦ hV'_A_VA (hV''_V' hy))
  let j' : ((closedSpace p i A).restrict (Opens.isOpenEmbedding V_Z)).toPresheafedSpace ⟶
      holomorphicSpace n := res_ι ≫ j
  refine ⟨V_Z, hxV_Z, n, r + m, U', g', j', ?_, ?_, ?_, ?_⟩
  · -- IsEmbedding j'.base
    have h1 : IsEmbedding res_ι.base := by
      refine IsEmbedding.of_comp (f := res_ι.base) (g := (Subtype.val : V_A → A.space))
        res_ι.base.hom.continuous continuous_subtype_val ?_
      exact (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : closedSet p i A → A.space)).comp
        (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : V_Z → closedTop p i A))
    exact hj_emb.comp h1
  · -- Range of j'.base
    intro z
    constructor
    · rintro ⟨⟨y, hyVZ⟩, rfl⟩
      have hyU' : j.base ⟨y.1, hV'_A_VA (hV''_V' hyVZ)⟩ ∈ U' := by
        have hyVZ' := hyVZ
        obtain ⟨y', hy', hy'eq⟩ := hyVZ'
        have : y' = ⟨y.1, hV'_A_VA (hV''_V' hyVZ)⟩ := Subtype.ext hy'eq
        subst this
        exact hy'
      refine ⟨hyU', fun idx ↦ ?_⟩
      refine Fin.addCases (fun k ↦ ?_) (fun l ↦ ?_) idx
      · simp only [g', Fin.append_left]
        change (g k).val ⟨_, hU'_U hyU'⟩ = 0
        exact ((hj_range _).mp ⟨⟨y.1, hV'_A_VA (hV''_V' hyVZ)⟩, rfl⟩).2 k
      · simp only [g', Fin.append_right]
        change (q_l l).val ⟨_, hU'_Ul l hyU'⟩ = 0
        by_contra hne
        have hunit_q := isUnit_germ_of_eval_ne_zero n (U_l l) _ (hU'_Ul l hyU') (q_l l) hne
        have hyVl : y.1 ∈ V_l l := by
          have := (hV''_V' hyVZ).2
          exact mem_finInf.mp this l
        have hstalk_eq := hV_l_eq l y.1 hyVl
        have hunit_res : IsUnit
            ((A.space.ofRestrict (Opens.isOpenEmbedding V_A)).stalkMap ⟨y.1, hV_l_A l hyVl⟩
              (A.space.presheaf.germ W_A y.1 (hV_l_W l hyVl) (h_sec l))) := by
          rw [← hstalk_eq]
          exact hunit_q.map (j.stalkMap ⟨y.1, hV_l_A l hyVl⟩).hom
        have hunit_A : IsUnit (A.space.presheaf.germ W_A y.1 (hV_l_W l hyVl) (h_sec l)) :=
          ((A.space.ofRestrict (Opens.isOpenEmbedding V_A)).prop
            ⟨y.1, hV_l_A l hyVl⟩).map_nonunit _ hunit_res
        have hmem_ideal : A.space.presheaf.germ W_A y.1 (hV_l_W l hyVl) (h_sec l) ∈
            idealAt p i A y := by
          rw [idealAt_eq_map_ker_app p i A y hWX (hV_l_W l hyVl)]
          exact Ideal.mem_map_of_mem _ (by
            rw [hker_span]
            exact Ideal.subset_span ⟨l, rfl⟩)
        exact (IsLocalRing.mem_maximalIdeal _).mp (idealAt_le_maximalIdeal p i A y hmem_ideal)
          hunit_A
    · rintro ⟨hzU', hgz⟩
      have hzU : z ∈ U := hU'_U hzU'
      have hgk : ∀ k, (g k).val ⟨z, hzU⟩ = 0 := fun k ↦ by
        have := hgz (Fin.castAdd m k)
        simpa [g', Fin.append_left, holomorphicRestrict] using this
      obtain ⟨y_A, hy_A⟩ := (hj_range z).mpr ⟨hzU, hgk⟩
      have hy_V'' : y_A.1 ∈ V''_A := ⟨y_A, by change j.base y_A ∈ U'; rwa [hy_A], rfl⟩
      have hy_V' : y_A.1 ∈ V'_A := hV''_V' hy_V''
      have hy_WA : y_A.1 ∈ W_A := hV'_A_WA hy_V'
      -- Show y_A.1 ∈ closedSet p i A using mem_range_of_ker_le_maximalIdeal
      have hy_S : y_A.1 ∈ closedSet p i A := by
        apply mem_range_of_ker_le_maximalIdeal i hWX (A.comparison.base y_A.1) hy_WA
        intro s hs
        rw [hker_span] at hs
        -- It suffices to show each generator f_gen l maps into maximalIdeal
        have hgen_max : ∀ l : Fin m,
            X.presheaf.germ W_X (A.comparison.base y_A.1) hy_WA (f_gen l) ∈
              IsLocalRing.maximalIdeal (X.presheaf.stalk (A.comparison.base y_A.1)) := by
          intro l
          have hql_zero : (q_l l).val ⟨z, hU'_Ul l hzU'⟩ = 0 := by
            have := hgz (Fin.natAdd r l)
            simpa [g', Fin.append_right, holomorphicRestrict] using this
          have hyVl : y_A.1 ∈ V_l l := by
            have := hy_V'.2
            exact mem_finInf.mp this l
          -- Factor holomorphicEval n z through j.stalkMap y_A
          obtain ⟨hz_y, hj_surj, hj_ker⟩ := hj_stalk y_A
          have heval_ker : RingHom.ker (j.stalkMap y_A).hom ≤
              RingHom.ker (holomorphicEval n (j.base y_A)) := by
            rw [hj_ker]
            exact Ideal.span_le.mpr (by
              rintro _ ⟨k, rfl⟩
              exact RingHom.mem_ker.mpr ((holomorphicEval_germ n U (j.base y_A) hz_y (g k)).trans
                (by subst hy_A; exact hgk k)))
          -- Lift holomorphicEval to a ring hom into ℂ
          have hnot_unit_res : ¬ IsUnit
              (j.stalkMap y_A ((holomorphicSpace n).presheaf.germ (U_l l) (j.base y_A)
                (hV_l_U l y_A.1 hyVl) (q_l l))) := by
            rintro ⟨u, hu⟩
            obtain ⟨v, hv⟩ := hj_surj (↑u⁻¹)
            have h1 : j.stalkMap y_A
                (((holomorphicSpace n).presheaf.germ (U_l l) (j.base y_A)
                  (hV_l_U l y_A.1 hyVl) (q_l l)) * v - 1) = 0 := by
              rw [map_sub, map_mul, map_one, ← hu, hv]
              simp
            have h2 := heval_ker h1
            rw [RingHom.mem_ker, map_sub, map_mul, map_one] at h2
            have h3 : holomorphicEval n (j.base y_A)
                ((holomorphicSpace n).presheaf.germ (U_l l) (j.base y_A)
                  (hV_l_U l y_A.1 hyVl) (q_l l)) = 0 :=
              (holomorphicEval_germ n (U_l l) (j.base y_A) (hV_l_U l y_A.1 hyVl) (q_l l)).trans
                (by subst hy_A; exact hql_zero)
            rw [h3, zero_mul, zero_sub] at h2
            exact neg_ne_zero.mpr one_ne_zero h2
          have hnot_unit_A : ¬ IsUnit (A.space.presheaf.germ W_A y_A.1 hy_WA (h_sec l)) := by
            intro hunit
            have hst : j.stalkMap y_A ((holomorphicSpace n).presheaf.germ (U_l l) (j.base y_A)
                (hV_l_U l y_A.1 hyVl) (q_l l)) =
                (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).stalkMap y_A
                  (A.space.presheaf.germ W_A y_A.1 (hV_l_W l hyVl) (h_sec l)) :=
              hV_l_eq l y_A.1 hyVl
            apply hnot_unit_res
            rw [hst]
            exact hunit.map _
          rw [IsLocalRing.mem_maximalIdeal]
          intro hunitX
          apply hnot_unit_A
          have h1 := hunitX.map (A.comparison.stalkMap y_A.1).hom
          exact (PresheafedSpace.stalkMap_germ_apply A.comparison.toHom W_X y_A.1
            hy_WA (f_gen l)) ▸ h1
        have hle : Ideal.span (Set.range f_gen) ≤
            Ideal.comap (X.presheaf.germ W_X (A.comparison.base y_A.1) hy_WA).hom
              (IsLocalRing.maximalIdeal (X.presheaf.stalk (A.comparison.base y_A.1))) := by
          rw [Ideal.span_le]
          rintro _ ⟨l, rfl⟩
          exact hgen_max l
        exact hle hs
      refine ⟨⟨⟨y_A.1, hy_S⟩, hy_V''⟩, ?_⟩
      exact hy_A
  · -- Stalk map surjectivity and kernel
    intro y
    let y_A := res_ι.base y
    have hyV'' : y.1.1 ∈ V''_A := y.2
    have hyV' : y.1.1 ∈ V'_A := hV''_V' hyV''
    have hyU' : j'.base y ∈ U' := by
      obtain ⟨y', hy', hy'eq⟩ := hyV''
      have : y' = y_A := Subtype.ext hy'eq
      subst this
      exact hy'
    obtain ⟨_, hj_surj, hj_ker⟩ := hj_stalk y_A
    have hcomp_stalk : j'.stalkMap y = j.stalkMap y_A ≫ res_ι.stalkMap y := by
      exact PresheafedSpace.stalkMap.comp res_ι j y
    -- Relate res_ι.stalkMap y with ι.stalkMap y.1 via ofRestrict_stalkMap_isIso
    have hsq := restrictMap_comp_ofRestrict (ι p i A) V_Z V_A (fun z hz ↦ hV'_A_VA (hV''_V' hz))
    have hsq_stalk :
        (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).stalkMap y_A ≫ res_ι.stalkMap y =
        (ι p i A).stalkMap y.1 ≫
          ((closedSpace p i A).ofRestrict (Opens.isOpenEmbedding V_Z)).stalkMap y := by
      have h1 := PresheafedSpace.stalkMap.comp res_ι
        (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).toHom y
      have h2 := PresheafedSpace.stalkMap.comp
        ((closedSpace p i A).ofRestrict (Opens.isOpenEmbedding V_Z)).toHom (ι p i A).toHom y
      exact (h1.symm.trans ((PresheafedSpace.stalkMap.congr_hom _ _ hsq y).trans
        (Category.id_comp _))).trans h2
    have hres_surj : Function.Surjective (res_ι.stalkMap y) := by
      have h1 : Function.Surjective
          ((ι p i A).stalkMap y.1 ≫
            ((closedSpace p i A).ofRestrict (Opens.isOpenEmbedding V_Z)).stalkMap y) :=
        (ConcreteCategory.bijective_of_isIso
          (((closedSpace p i A).ofRestrict (Opens.isOpenEmbedding V_Z)).stalkMap y)).2.comp
          (ι_stalkMap_surjective p i A y.1)
      rw [← hsq_stalk] at h1
      exact Function.Surjective.of_comp h1
    refine ⟨hyU', ?_, ?_⟩
    · rw [hcomp_stalk]
      exact hres_surj.comp hj_surj
    · apply le_antisymm
      · intro s hs
        rw [RingHom.mem_ker] at hs
        rw [hcomp_stalk] at hs
        change res_ι.stalkMap y (j.stalkMap y_A s) = 0 at hs
        -- Pull back j.stalkMap y_A s along ofRestrict_stalkMap_isIso
        let isoA := asIso ((A.space.ofRestrict (Opens.isOpenEmbedding V_A)).stalkMap y_A)
        let s_A := isoA.inv (j.stalkMap y_A s)
        have hs_A_eq : (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).stalkMap y_A s_A =
            j.stalkMap y_A s := by
          change (isoA.inv ≫ isoA.hom) (j.stalkMap y_A s) = _
          simp
        let yZ : closedTop p i A := y.1
        have hs_A_ker : s_A ∈ RingHom.ker ((ι p i A).stalkMap yZ).hom :=
          RingHom.mem_ker.mpr ((ConcreteCategory.bijective_of_isIso
            (((closedSpace p i A).ofRestrict (Opens.isOpenEmbedding V_Z)).stalkMap y)).1
            (((congrArg (fun φ : A.space.presheaf.stalk
                ((A.space.ofRestrict (Opens.isOpenEmbedding V_A)).base y_A) ⟶
                ((closedSpace p i A).restrict (Opens.isOpenEmbedding V_Z)).presheaf.stalk y ↦
                φ s_A) hsq_stalk.symm).trans
              (congrArg (res_ι.stalkMap y) hs_A_eq)).trans hs |>.trans
              (map_zero (((closedSpace p i A).ofRestrict
                (Opens.isOpenEmbedding V_Z)).stalkMap y).hom).symm))
        rw [ker_ι_stalkMap p i A yZ, idealAt_eq_map_ker_app p i A yZ hWX (hV'_A_WA hyV'),
          hker_span, Ideal.map_span] at hs_A_ker
        -- Map s_A back via isoA.hom into (A.space.restrict V_A).stalk y_A
        have hs_res_mem : j.stalkMap y_A s ∈
            Ideal.span (Set.range fun l : Fin m ↦
              j.stalkMap y_A ((holomorphicSpace n).presheaf.germ U' (j.base y_A) hyU'
                (holomorphicRestrict (hU'_Ul l) (q_l l)))) := by
          rw [← hs_A_eq]
          have hle_map : Ideal.map isoA.hom.hom
              (Ideal.span
                ((A.comparison.c.app (op W_X) ≫
                  A.space.presheaf.germ ((Opens.map A.comparison.base).obj W_X) yZ.1
                    (hV'_A_WA hyV')).hom '' Set.range f_gen)) ≤
              Ideal.span (Set.range fun l : Fin m ↦
                j.stalkMap y_A ((holomorphicSpace n).presheaf.germ U' (j.base y_A) hyU'
                  (holomorphicRestrict (hU'_Ul l) (q_l l)))) :=
            Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr (by
              rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
              refine Ideal.subset_span ⟨l, ?_⟩
              have hyVl : y.1.1 ∈ V_l l := mem_finInf.mp hyV'.2 l
              have hst : j.stalkMap y_A ((holomorphicSpace n).presheaf.germ (U_l l) (j.base y_A)
                  (hV_l_U l y.1.1 hyVl) (q_l l)) =
                  (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).stalkMap y_A
                    (A.space.presheaf.germ W_A y.1.1 (hV_l_W l hyVl) (h_sec l)) :=
                hV_l_eq l y.1.1 hyVl
              have hgerm_res : (holomorphicSpace n).presheaf.germ U' (j.base y_A) hyU'
                  (holomorphicRestrict (hU'_Ul l) (q_l l)) =
                  (holomorphicSpace n).presheaf.germ (U_l l) (j.base y_A) (hV_l_U l y.1.1 hyVl)
                    (q_l l) :=
                TopCat.Presheaf.germ_res_apply (holomorphicSpace n).presheaf
                  (homOfLE (show (U' : Opens (holomorphicSpace n)) ≤ U_l l from hU'_Ul l))
                  (j.base y_A) hyU' (q_l l)
              exact (congrArg (j.stalkMap y_A) hgerm_res).trans hst))
          exact hle_map (Ideal.mem_map_of_mem isoA.hom.hom hs_A_ker)
        -- Lift the relation back along j.stalkMap y_A
        have hlift_span : ∃ t ∈ Ideal.span (Set.range fun l : Fin m ↦
            (holomorphicSpace n).presheaf.germ U' (j.base y_A) hyU'
              (holomorphicRestrict (hU'_Ul l) (q_l l))),
            j.stalkMap y_A t = j.stalkMap y_A s := by
          have hmem_map : j.stalkMap y_A s ∈ Ideal.map (j.stalkMap y_A).hom
              (Ideal.span (Set.range fun l : Fin m ↦
                (holomorphicSpace n).presheaf.germ U' (j.base y_A) hyU'
                  (holomorphicRestrict (hU'_Ul l) (q_l l)))) := by
            rw [Ideal.map_span]
            convert hs_res_mem using 2
            ext a
            simp
          exact (Ideal.mem_map_iff_of_surjective (j.stalkMap y_A).hom hj_surj).mp hmem_map
        obtain ⟨t, ht_mem, ht_eq⟩ := hlift_span
        let s₀ : (holomorphicSpace n).presheaf.stalk (j.base y_A) := s
        let t₀ : (holomorphicSpace n).presheaf.stalk (j.base y_A) := t
        have hdiff : s₀ - t₀ ∈ RingHom.ker (j.stalkMap y_A).hom :=
          RingHom.mem_ker.mpr ((map_sub (j.stalkMap y_A).hom s₀ t₀).trans (sub_eq_zero.mpr ht_eq.symm))
        rw [hj_ker] at hdiff
        have hsub1 : Ideal.span (Set.range fun k : Fin r ↦
            (holomorphicSpace n).presheaf.germ U (j.base y_A) (hU'_U hyU') (g k)) ≤
            Ideal.span (Set.range fun k : Fin (r + m) ↦
              (holomorphicSpace n).presheaf.germ U' (j'.base y) hyU' (g' k)) :=
          Ideal.span_le.mpr (by
            rintro _ ⟨k, rfl⟩
            refine Ideal.subset_span ⟨Fin.castAdd m k, ?_⟩
            have hres := TopCat.Presheaf.germ_res_apply (holomorphicSpace n).presheaf
              (homOfLE (show (U' : Opens (holomorphicSpace n)) ≤ U from hU'_U)) (j.base y_A) hyU'
              (g k)
            simp only [g', Fin.append_left]
            exact hres)
        have hsub2 : Ideal.span (Set.range fun l : Fin m ↦
            (holomorphicSpace n).presheaf.germ U' (j.base y_A) hyU'
              (holomorphicRestrict (hU'_Ul l) (q_l l))) ≤
            Ideal.span (Set.range fun k : Fin (r + m) ↦
              (holomorphicSpace n).presheaf.germ U' (j'.base y) hyU' (g' k)) :=
          Ideal.span_le.mpr (by
            rintro _ ⟨l, rfl⟩
            exact Ideal.subset_span ⟨Fin.natAdd r l, by simp only [g', Fin.append_right]; rfl⟩)
        have hst : s₀ = (s₀ - t₀) + t₀ := by ring
        have hmem_s₀ : s₀ ∈ Ideal.span (Set.range fun k : Fin (r + m) ↦
            (holomorphicSpace n).presheaf.germ U' (j'.base y) hyU' (g' k)) := by
          rw [hst]
          exact Ideal.add_mem _ (hsub1 hdiff) (hsub2 ht_mem)
        exact hmem_s₀
      · rw [Ideal.span_le]
        rintro _ ⟨idx, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, hcomp_stalk]
        refine Fin.addCases (fun k ↦ ?_) (fun l ↦ ?_) idx
        · have hgerm : (holomorphicSpace n).presheaf.germ U' (j'.base y) hyU'
              (g' (Fin.castAdd m k)) =
              (holomorphicSpace n).presheaf.germ U (j.base y_A) (hU'_U hyU') (g k) := by
            simp only [g', Fin.append_left]
            exact TopCat.Presheaf.germ_res_apply (holomorphicSpace n).presheaf
              (homOfLE hU'_U) (j.base y_A) hyU' (g k)
          dsimp only
          rw [hgerm]
          have h0 : j.stalkMap y_A ((holomorphicSpace n).presheaf.germ U (j.base y_A)
              (hU'_U hyU') (g k)) = 0 := by
            rw [← RingHom.mem_ker, hj_ker]
            exact Ideal.subset_span ⟨k, rfl⟩
          change res_ι.stalkMap y (j.stalkMap y_A _) = 0
          rw [h0, map_zero]
        · have hyVl : y.1.1 ∈ V_l l := by
            have := hyV'.2
            exact mem_finInf.mp this l
          have hst : j.stalkMap y_A ((holomorphicSpace n).presheaf.germ (U_l l) (j.base y_A)
              (hV_l_U l y.1.1 hyVl) (q_l l)) =
              (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).stalkMap y_A
                (A.space.presheaf.germ W_A y.1.1 (hV_l_W l hyVl) (h_sec l)) :=
            hV_l_eq l y.1.1 hyVl
          have hgerm : (holomorphicSpace n).presheaf.germ U' (j'.base y) hyU'
              (g' (Fin.natAdd r l)) =
              (holomorphicSpace n).presheaf.germ (U_l l) (j.base y_A) (hV_l_U l y.1.1 hyVl)
                (q_l l) := by
            simp only [g', Fin.append_right]
            exact TopCat.Presheaf.germ_res_apply (holomorphicSpace n).presheaf
              (homOfLE (hU'_Ul l)) (j.base y_A) hyU' (q_l l)
          dsimp only
          rw [hgerm]
          change res_ι.stalkMap y (j.stalkMap y_A _) = 0
          rw [hst]
          change ((A.space.ofRestrict (Opens.isOpenEmbedding V_A)).stalkMap y_A ≫
            res_ι.stalkMap y) (A.space.presheaf.germ W_A y.1.1 (hV_l_W l hyVl) (h_sec l)) = 0
          rw [hsq_stalk]
          change ((closedSpace p i A).ofRestrict (Opens.isOpenEmbedding V_Z)).stalkMap y
            ((ι p i A).stalkMap y.1 (A.space.presheaf.germ W_A y.1.1 (hV_l_W l hyVl)
              (h_sec l))) = 0
          let yZ : closedTop p i A := y.1
          have hker_y : A.space.presheaf.germ W_A yZ.1 (hV_l_W l hyVl) (h_sec l) ∈
              RingHom.ker ((ι p i A).stalkMap yZ).hom := by
            rw [ker_ι_stalkMap p i A yZ, idealAt_eq_map_ker_app p i A yZ hWX (hV_l_W l hyVl)]
            exact Ideal.mem_map_of_mem _ (by
              rw [hker_span]
              exact Ideal.subset_span ⟨l, rfl⟩)
          exact (congrArg
            (((closedSpace p i A).ofRestrict (Opens.isOpenEmbedding V_Z)).stalkMap y)
            (RingHom.mem_ker.mp hker_y)).trans (map_zero _)
  · -- Constants compatibility
    have hsq := restrictMap_comp_ofRestrict (ι p i A) V_Z V_A (fun z hz ↦ hV'_A_VA (hV''_V' hz))
    change holomorphicConstants n ≫ PresheafedSpace.Γ.map (res_ι ≫ j).op =
      A.constants ≫ LocallyRingedSpace.Γ.map (ι p i A).op ≫
        LocallyRingedSpace.Γ.map ((closedSpace p i A).ofRestrict (Opens.isOpenEmbedding V_Z)).op
    rw [op_comp, CategoryTheory.Functor.map_comp, ← Category.assoc, hj_const]
    let fA : (A.space.restrict (Opens.isOpenEmbedding V_A)).toPresheafedSpace ⟶
        A.space.toPresheafedSpace := (A.space.ofRestrict (Opens.isOpenEmbedding V_A)).toHom
    let fι : (closedSpace p i A).toPresheafedSpace ⟶ A.space.toPresheafedSpace :=
      (ι p i A).toHom
    let fZ : ((closedSpace p i A).restrict (Opens.isOpenEmbedding V_Z)).toPresheafedSpace ⟶
        (closedSpace p i A).toPresheafedSpace :=
      ((closedSpace p i A).ofRestrict (Opens.isOpenEmbedding V_Z)).toHom
    have h1 : PresheafedSpace.Γ.map fA.op ≫ PresheafedSpace.Γ.map res_ι.op =
        PresheafedSpace.Γ.map fι.op ≫ PresheafedSpace.Γ.map fZ.op := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        ← op_comp, ← op_comp]
      exact congrArg (fun φ ↦ PresheafedSpace.Γ.map φ.op) hsq
    exact (Category.assoc A.constants (PresheafedSpace.Γ.map fA.op)
      (PresheafedSpace.Γ.map res_ι.op)).trans (congrArg (A.constants ≫ ·) h1)

end AnalyticStructure

section UniversalProperty

variable {X Y : Scheme.{0}} (p : X ⟶ complexPoint) [LocallyOfFiniteType p]
  (i : Y ⟶ X) [IsClosedImmersion i]
  (A : Analytification X.toLocallyRingedSpace (schemeScalars p))

lemma ι_mono {T : LocallyRingedSpace.{0}} {h₁ h₂ : T ⟶ closedSpace p i A}
    (heq : h₁ ≫ ι p i A = h₂ ≫ ι p i A) : h₁ = h₂ := by
  have hbase : h₁.base = h₂.base := by
    ext x
    exact (isEmbedding_ιBase p i A).injective
      (congrArg (fun φ : T ⟶ A.space ↦ φ.base x) heq)
  rcases h₁ with ⟨⟨b₁, c₁⟩, p₁⟩
  rcases h₂ with ⟨⟨b₂, c₂⟩, p₂⟩
  dsimp only at hbase
  subst hbase
  apply LocallyRingedSpace.Hom.ext'
  refine PresheafedSpace.ext _ _ rfl ?_
  ext W s
  apply TopCat.Presheaf.section_ext T.sheaf
  intro x hx
  let f₁ : T.toPresheafedSpace ⟶ (closedSpace p i A).toPresheafedSpace := ⟨b₁, c₁⟩
  let f₂ : T.toPresheafedSpace ⟶ (closedSpace p i A).toPresheafedSpace := ⟨b₁, c₂⟩
  have h1 := PresheafedSpace.stalkMap_germ_apply f₁ W x hx s
  have h2 := PresheafedSpace.stalkMap_germ_apply f₂ W x hx s
  obtain ⟨r, hr⟩ := ι_stalkMap_surjective p i A (b₁ x) ((closedPresheaf p i A).germ W (b₁ x) hx s)
  have hst_eq : (ι p i A).toHom.stalkMap (b₁ x) ≫ f₁.stalkMap x =
      (ι p i A).toHom.stalkMap (b₁ x) ≫ f₂.stalkMap x := by
    rw [← PresheafedSpace.stalkMap.comp f₁ (ι p i A).toHom x,
      ← PresheafedSpace.stalkMap.comp f₂ (ι p i A).toHom x]
    have hpre : f₁ ≫ (ι p i A).toHom = f₂ ≫ (ι p i A).toHom :=
      congrArg (fun φ : T ⟶ A.space ↦ φ.toHom) heq
    exact (PresheafedSpace.stalkMap.congr_hom _ _ hpre x).trans (Category.id_comp _)
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  change T.presheaf.germ ((Opens.map b₁).obj W) x hx (c₁.app (op W) s) =
    T.presheaf.germ ((Opens.map b₁).obj W) x hx (c₂.app (op W) s)
  rw [← h1, ← h2]
  change f₁.stalkMap x ((closedPresheaf p i A).germ W (b₁ x) hx s) =
    f₂.stalkMap x ((closedPresheaf p i A).germ W (b₁ x) hx s)
  rw [← hr]
  exact congrArg (fun φ : A.space.presheaf.stalk ((ι p i A).base (b₁ x)) ⟶ T.presheaf.stalk x ↦
    φ r) hst_eq

noncomputable def liftThroughι {T : LocallyRingedSpace.{0}} (u : T ⟶ A.space)
    (hbase : ∀ x : T, u.base x ∈ closedSet p i A)
    (hker : ∀ x : T, idealAt p i A ⟨u.base x, hbase x⟩ ≤ RingHom.ker (u.stalkMap x).hom) :
    { h : T ⟶ closedSpace p i A // h ≫ ι p i A = u } := by
  let hBase : T.toTopCat ⟶ closedTop p i A :=
    TopCat.ofHom ⟨fun x ↦ ⟨u.base x, hbase x⟩,
      Continuous.subtype_mk u.base.hom.continuous _⟩
  have hBase_comp : hBase ≫ ιBase p i A = u.base := by ext x; rfl
  -- Construct hC.app (op W) s by unique gluing in T.sheaf
  have hex : ∀ (W : Opens (closedTop p i A)) (s : subsheafSections p i A W),
      ∃! t : T.presheaf.obj (op ((Opens.map hBase).obj W)),
        ∀ (U : Opens A.space) (hUW : (Opens.map (ιBase p i A)).obj U ≤ W)
          (f : A.space.presheaf.obj (op U))
          (_hf : ∀ (y : closedTop p i A) (hyU : y.1 ∈ U),
            s.val ⟨y, hUW hyU⟩ =
              Ideal.Quotient.mk (idealAt p i A y) (A.space.presheaf.germ U y.1 hyU f)),
          T.presheaf.map (homOfLE (show (Opens.map u.base).obj U ≤ (Opens.map hBase).obj W
            from fun x hx ↦ hUW hx)).op t = u.c.app (op U) f := by
    intro W s
    let I_cov := { p_cov : Σ (U : Opens A.space), A.space.presheaf.obj (op U) //
      ∃ hUW : (Opens.map (ιBase p i A)).obj p_cov.1 ≤ W,
        ∀ (y : closedTop p i A) (hyU : y.1 ∈ p_cov.1),
          s.val ⟨y, hUW hyU⟩ =
            Ideal.Quotient.mk (idealAt p i A y) (A.space.presheaf.germ p_cov.1 y.1 hyU p_cov.2) }
    let V_cov : I_cov → Opens T.toTopCat := fun c ↦ (Opens.map u.base).obj c.1.1
    have hsup : ⨆ c : I_cov, V_cov c = (Opens.map hBase).obj W := by
      apply le_antisymm
      · refine iSup_le fun c x hx ↦ c.2.1 hx
      · intro x hx
        obtain ⟨U, hxU, hUW, f, hf⟩ := s.property ⟨hBase x, hx⟩
        exact Opens.mem_iSup.mpr ⟨⟨⟨U, f⟩, hUW, hf⟩, hxU⟩
    let sf : ∀ c : I_cov, T.presheaf.obj (op (V_cov c)) := fun c ↦ u.c.app (op c.1.1) c.1.2
    have hcompat : TopCat.Presheaf.IsCompatible T.presheaf V_cov sf := by
      intro c₁ c₂
      apply TopCat.Presheaf.section_ext T.sheaf
      intro x hx
      change T.presheaf.germ (V_cov c₁ ⊓ V_cov c₂) x hx _ =
        T.presheaf.germ (V_cov c₁ ⊓ V_cov c₂) x hx _
      rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
      dsimp only [sf]
      rw [← PresheafedSpace.stalkMap_germ_apply u.toHom c₁.1.1 x hx.1 c₁.1.2,
        ← PresheafedSpace.stalkMap_germ_apply u.toHom c₂.1.1 x hx.2 c₂.1.2]
      have hdiff_mem : A.space.presheaf.germ c₁.1.1 (u.base x) hx.1 c₁.1.2 -
          A.space.presheaf.germ c₂.1.1 (u.base x) hx.2 c₂.1.2 ∈
          idealAt p i A ⟨u.base x, hbase x⟩ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          ← c₁.2.2 ⟨u.base x, hbase x⟩ hx.1, ← c₂.2.2 ⟨u.base x, hbase x⟩ hx.2, sub_self]
      have h0 : u.stalkMap x (A.space.presheaf.germ c₁.1.1 (u.base x) hx.1 c₁.1.2 -
          A.space.presheaf.germ c₂.1.1 (u.base x) hx.2 c₂.1.2) = 0 :=
        hker x hdiff_mem
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨t₀, ht₀, ht₀_uniq⟩ := T.IsSheaf.isSheafUniqueGluing V_cov sf hcompat
    let t : T.presheaf.obj (op ((Opens.map hBase).obj W)) :=
      T.presheaf.map (eqToHom hsup.symm).op t₀
    refine ⟨t, fun U hUW f hf ↦ ?_, fun t' ht' ↦ ?_⟩
    · let c : I_cov := ⟨⟨U, f⟩, hUW, hf⟩
      have h1 := ht₀ c
      dsimp only [t]
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
      exact h1
    · have ht'_eq : T.presheaf.map (eqToHom hsup).op t' = t₀ := by
        apply ht₀_uniq
        intro c
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
        exact ht' c.1.1 c.2.1 c.1.2 c.2.2
      dsimp only [t]
      rw [← ht'_eq, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
      simp
  let hApp (W : (Opens (closedTop p i A))ᵒᵖ) (s : subsheafSections p i A W.unop) :
      T.presheaf.obj (op ((Opens.map hBase).obj W.unop)) :=
    (hex W.unop s).exists.choose
  have hApp_spec : ∀ (W : Opens (closedTop p i A)) (s : subsheafSections p i A W)
      (U : Opens A.space) (hUW : (Opens.map (ιBase p i A)).obj U ≤ W)
      (f : A.space.presheaf.obj (op U))
      (_hf : ∀ (y : closedTop p i A) (hyU : y.1 ∈ U),
        s.val ⟨y, hUW hyU⟩ =
          Ideal.Quotient.mk (idealAt p i A y) (A.space.presheaf.germ U y.1 hyU f)),
      T.presheaf.map (homOfLE (show (Opens.map u.base).obj U ≤ (Opens.map hBase).obj W
        from fun x hx ↦ hUW hx)).op (hApp (op W) s) = u.c.app (op U) f :=
    fun W s ↦ (hex W s).exists.choose_spec
  have hApp_uniq : ∀ (W : Opens (closedTop p i A)) (s : subsheafSections p i A W)
      (t : T.presheaf.obj (op ((Opens.map hBase).obj W))),
      (∀ (U : Opens A.space) (hUW : (Opens.map (ιBase p i A)).obj U ≤ W)
        (f : A.space.presheaf.obj (op U))
        (_hf : ∀ (y : closedTop p i A) (hyU : y.1 ∈ U),
          s.val ⟨y, hUW hyU⟩ =
            Ideal.Quotient.mk (idealAt p i A y) (A.space.presheaf.germ U y.1 hyU f)),
        T.presheaf.map (homOfLE (show (Opens.map u.base).obj U ≤ (Opens.map hBase).obj W
          from fun x hx ↦ hUW hx)).op t = u.c.app (op U) f) →
      t = hApp (op W) s :=
    fun W s t ht ↦ (hex W s).unique ht (hApp_spec W s)
  let hC : closedPresheaf p i A ⟶ hBase _* T.presheaf :=
    { app := fun W ↦ CommRingCat.ofHom
        { toFun := hApp W
          map_zero' := (hApp_uniq W.unop 0 0 fun U hUW f hf ↦ by
            rw [map_zero]
            apply TopCat.Presheaf.section_ext T.sheaf
            intro x hx
            change T.presheaf.germ ((Opens.map u.base).obj U) x hx 0 =
              T.presheaf.germ ((Opens.map u.base).obj U) x hx (u.c.app (op U) f)
            rw [map_zero, ← PresheafedSpace.stalkMap_germ_apply u.toHom U x hx f]
            have hf0 : A.space.presheaf.germ U (u.base x) hx f ∈
                idealAt p i A ⟨u.base x, hbase x⟩ :=
              Ideal.Quotient.eq_zero_iff_mem.mp (hf ⟨u.base x, hbase x⟩ hx).symm
            exact (hker x hf0).symm).symm
          map_one' := (hApp_uniq W.unop 1 1 fun U hUW f hf ↦ by
            rw [map_one]
            apply TopCat.Presheaf.section_ext T.sheaf
            intro x hx
            change T.presheaf.germ ((Opens.map u.base).obj U) x hx 1 =
              T.presheaf.germ ((Opens.map u.base).obj U) x hx (u.c.app (op U) f)
            rw [map_one, ← PresheafedSpace.stalkMap_germ_apply u.toHom U x hx f]
            have hf1 : A.space.presheaf.germ U (u.base x) hx f - 1 ∈
                idealAt p i A ⟨u.base x, hbase x⟩ := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one,
                ← hf ⟨u.base x, hbase x⟩ hx]
              exact sub_self 1
            have h0 : u.stalkMap x (A.space.presheaf.germ U (u.base x) hx f - 1) = 0 :=
              hker x hf1
            rw [map_sub, map_one] at h0
            exact (sub_eq_zero.mp h0).symm).symm
          map_add' := fun s₁ s₂ ↦ (hApp_uniq W.unop (s₁ + s₂)
            (hApp W s₁ + hApp W s₂) fun U hUW f hf ↦ by
            rw [map_add]
            apply TopCat.Presheaf.section_ext T.sheaf
            intro x hx
            obtain ⟨U₁, hx₁, hU₁, f₁, hf₁⟩ := s₁.property ⟨hBase x, hUW hx⟩
            obtain ⟨U₂, hx₂, hU₂, f₂, hf₂⟩ := s₂.property ⟨hBase x, hUW hx⟩
            have hU_le : (Opens.map u.base).obj U ≤ (Opens.map hBase).obj W.unop :=
              fun z hz ↦ hUW hz
            have hg1 : T.presheaf.germ ((Opens.map u.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (hApp W s₁)) =
                u.stalkMap x (A.space.presheaf.germ U₁ (u.base x) hx₁ f₁) := by
              rw [TopCat.Presheaf.germ_res_apply,
                ← TopCat.Presheaf.germ_res_apply T.presheaf
                  (homOfLE (show (Opens.map u.base).obj U₁ ≤ (Opens.map hBase).obj W.unop
                    from fun z hz ↦ hU₁ hz)) x hx₁ (hApp W s₁),
                hApp_spec W.unop s₁ U₁ hU₁ f₁ hf₁,
                ← PresheafedSpace.stalkMap_germ_apply u.toHom U₁ x hx₁ f₁]
              rfl
            have hg2 : T.presheaf.germ ((Opens.map u.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (hApp W s₂)) =
                u.stalkMap x (A.space.presheaf.germ U₂ (u.base x) hx₂ f₂) := by
              rw [TopCat.Presheaf.germ_res_apply,
                ← TopCat.Presheaf.germ_res_apply T.presheaf
                  (homOfLE (show (Opens.map u.base).obj U₂ ≤ (Opens.map hBase).obj W.unop
                    from fun z hz ↦ hU₂ hz)) x hx₂ (hApp W s₂),
                hApp_spec W.unop s₂ U₂ hU₂ f₂ hf₂,
                ← PresheafedSpace.stalkMap_germ_apply u.toHom U₂ x hx₂ f₂]
              rfl
            change T.presheaf.germ ((Opens.map u.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (hApp W s₁) +
                  T.presheaf.map (homOfLE hU_le).op (hApp W s₂)) =
              T.presheaf.germ ((Opens.map u.base).obj U) x hx (u.c.app (op U) f)
            rw [map_add, hg1, hg2, ← map_add,
              ← PresheafedSpace.stalkMap_germ_apply u.toHom U x hx f]
            have hdiff : (A.space.presheaf.germ U₁ (u.base x) hx₁ f₁ +
                A.space.presheaf.germ U₂ (u.base x) hx₂ f₂) -
                A.space.presheaf.germ U (u.base x) hx f ∈
                idealAt p i A ⟨u.base x, hbase x⟩ := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add,
                ← hf₁ ⟨u.base x, hbase x⟩ hx₁, ← hf₂ ⟨u.base x, hbase x⟩ hx₂,
                ← hf ⟨u.base x, hbase x⟩ hx]
              exact sub_self _
            have h0 : u.stalkMap x ((A.space.presheaf.germ U₁ (u.base x) hx₁ f₁ +
                A.space.presheaf.germ U₂ (u.base x) hx₂ f₂) -
                A.space.presheaf.germ U (u.base x) hx f) = 0 := hker x hdiff
            rw [map_sub] at h0
            exact sub_eq_zero.mp h0).symm
          map_mul' := fun s₁ s₂ ↦ (hApp_uniq W.unop (s₁ * s₂)
            (hApp W s₁ * hApp W s₂) fun U hUW f hf ↦ by
            rw [map_mul]
            apply TopCat.Presheaf.section_ext T.sheaf
            intro x hx
            obtain ⟨U₁, hx₁, hU₁, f₁, hf₁⟩ := s₁.property ⟨hBase x, hUW hx⟩
            obtain ⟨U₂, hx₂, hU₂, f₂, hf₂⟩ := s₂.property ⟨hBase x, hUW hx⟩
            have hU_le : (Opens.map u.base).obj U ≤ (Opens.map hBase).obj W.unop :=
              fun z hz ↦ hUW hz
            have hg1 : T.presheaf.germ ((Opens.map u.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (hApp W s₁)) =
                u.stalkMap x (A.space.presheaf.germ U₁ (u.base x) hx₁ f₁) := by
              rw [TopCat.Presheaf.germ_res_apply,
                ← TopCat.Presheaf.germ_res_apply T.presheaf
                  (homOfLE (show (Opens.map u.base).obj U₁ ≤ (Opens.map hBase).obj W.unop
                    from fun z hz ↦ hU₁ hz)) x hx₁ (hApp W s₁),
                hApp_spec W.unop s₁ U₁ hU₁ f₁ hf₁,
                ← PresheafedSpace.stalkMap_germ_apply u.toHom U₁ x hx₁ f₁]
              rfl
            have hg2 : T.presheaf.germ ((Opens.map u.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (hApp W s₂)) =
                u.stalkMap x (A.space.presheaf.germ U₂ (u.base x) hx₂ f₂) := by
              rw [TopCat.Presheaf.germ_res_apply,
                ← TopCat.Presheaf.germ_res_apply T.presheaf
                  (homOfLE (show (Opens.map u.base).obj U₂ ≤ (Opens.map hBase).obj W.unop
                    from fun z hz ↦ hU₂ hz)) x hx₂ (hApp W s₂),
                hApp_spec W.unop s₂ U₂ hU₂ f₂ hf₂,
                ← PresheafedSpace.stalkMap_germ_apply u.toHom U₂ x hx₂ f₂]
              rfl
            change T.presheaf.germ ((Opens.map u.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (hApp W s₁) *
                  T.presheaf.map (homOfLE hU_le).op (hApp W s₂)) =
              T.presheaf.germ ((Opens.map u.base).obj U) x hx (u.c.app (op U) f)
            rw [map_mul, hg1, hg2, ← map_mul,
              ← PresheafedSpace.stalkMap_germ_apply u.toHom U x hx f]
            have hdiff : (A.space.presheaf.germ U₁ (u.base x) hx₁ f₁ *
                A.space.presheaf.germ U₂ (u.base x) hx₂ f₂) -
                A.space.presheaf.germ U (u.base x) hx f ∈
                idealAt p i A ⟨u.base x, hbase x⟩ := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
                ← hf₁ ⟨u.base x, hbase x⟩ hx₁, ← hf₂ ⟨u.base x, hbase x⟩ hx₂,
                ← hf ⟨u.base x, hbase x⟩ hx]
              exact sub_self _
            have h0 : u.stalkMap x ((A.space.presheaf.germ U₁ (u.base x) hx₁ f₁ *
                A.space.presheaf.germ U₂ (u.base x) hx₂ f₂) -
                A.space.presheaf.germ U (u.base x) hx f) = 0 := hker x hdiff
            rw [map_sub] at h0
            exact sub_eq_zero.mp h0).symm }
      naturality := fun W₁ W₂ g ↦ by
        ext s
        symm
        apply hApp_uniq W₂.unop ((closedPresheaf p i A).map g s)
        intro U hUW₂ f hf
        have hUW₁ : (Opens.map (ιBase p i A)).obj U ≤ W₁.unop := le_trans hUW₂ (leOfHom g.unop)
        change (T.presheaf.map ((Opens.map hBase).map g.unop).op ≫
          T.presheaf.map (homOfLE _).op) (hApp W₁ s) = u.c.app (op U) f
        rw [← CategoryTheory.Functor.map_comp, ← op_comp]
        exact hApp_spec W₁.unop s U hUW₁ f hf }
  let hPre : T.toPresheafedSpace ⟶ (closedSpace p i A).toPresheafedSpace :=
    ⟨hBase, hC⟩
  have hcomp_pre : hPre ≫ (ι p i A).toHom = u.toHom := by
    refine PresheafedSpace.ext _ _ hBase_comp ?_
    ext U f
    have h1 := hApp_spec ((Opens.map (ιBase p i A)).obj U) ((ιC p i A).app (op U) f)
      U (le_refl _) f (fun _ _ ↦ rfl)
    exact h1
  let h : T ⟶ closedSpace p i A :=
    { toHom := hPre
      prop := fun x ↦ by
        refine ⟨fun a ha ↦ ?_⟩
        obtain ⟨r, rfl⟩ := ι_stalkMap_surjective p i A (hBase x) a
        obtain ⟨U, hxU, b, rfl⟩ := A.space.presheaf.exists_germ_eq r
        have hfb : u.stalkMap x (A.space.presheaf.germ U (u.base x) hxU b) =
            hPre.stalkMap x ((ι p i A).stalkMap (hBase x)
              (A.space.presheaf.germ U (u.base x) hxU b)) := by
          have hstu : u.stalkMap x (A.space.presheaf.germ U (u.base x) hxU b) =
              T.presheaf.germ ((Opens.map u.base).obj U) x hxU (u.c.app (op U) b) :=
            PresheafedSpace.stalkMap_germ_apply u.toHom U x hxU b
          have hsti : (ι p i A).stalkMap (hBase x) (A.space.presheaf.germ U (u.base x) hxU b) =
              (closedPresheaf p i A).germ ((Opens.map (ιBase p i A)).obj U) (hBase x) hxU
                ((ιC p i A).app (op U) b) :=
            PresheafedSpace.stalkMap_germ_apply (ι p i A).toHom U (hBase x) hxU b
          have hsth : hPre.stalkMap x
              ((closedPresheaf p i A).germ ((Opens.map (ιBase p i A)).obj U) (hBase x) hxU
                ((ιC p i A).app (op U) b)) =
              T.presheaf.germ ((Opens.map hBase).obj ((Opens.map (ιBase p i A)).obj U)) x hxU
                (hApp (op ((Opens.map (ιBase p i A)).obj U)) ((ιC p i A).app (op U) b)) :=
            PresheafedSpace.stalkMap_germ_apply hPre ((Opens.map (ιBase p i A)).obj U) x hxU
              ((ιC p i A).app (op U) b)
          rw [hsti, hsth, hstu]
          have h1 := hApp_spec ((Opens.map (ιBase p i A)).obj U) ((ιC p i A).app (op U) b)
            U (le_refl _) b (fun _ _ ↦ rfl)
          rw [← h1]
          exact TopCat.Presheaf.germ_res_apply T.presheaf _ x hxU _
        have hr_unit : IsUnit (A.space.presheaf.germ U (u.base x) hxU b) := by
          apply isUnit_of_map_unit (u.stalkMap x).hom
          rw [hfb]
          exact ha
        exact hr_unit.map ((ι p i A).stalkMap (hBase x)).hom }
  exact ⟨h, LocallyRingedSpace.Hom.ext' hcomp_pre⟩

lemma i_mono {T : LocallyRingedSpace.{0}} {g₁ g₂ : T ⟶ Y.toLocallyRingedSpace}
    (heq : g₁ ≫ i.toLRSHom = g₂ ≫ i.toLRSHom) : g₁ = g₂ := by
  have hbase : g₁.base = g₂.base := by
    ext x
    exact i.isClosedEmbedding.injective
      (congrArg (fun φ : T ⟶ X.toLocallyRingedSpace ↦ φ.base x) heq)
  rcases g₁ with ⟨⟨b₁, c₁⟩, p₁⟩
  rcases g₂ with ⟨⟨b₂, c₂⟩, p₂⟩
  dsimp only at hbase
  subst hbase
  apply LocallyRingedSpace.Hom.ext'
  refine PresheafedSpace.ext _ _ rfl ?_
  ext W s
  apply TopCat.Presheaf.section_ext T.sheaf
  intro x hx
  let f₁ : T.toPresheafedSpace ⟶ Y.toPresheafedSpace := ⟨b₁, c₁⟩
  let f₂ : T.toPresheafedSpace ⟶ Y.toPresheafedSpace := ⟨b₁, c₂⟩
  have h1 := PresheafedSpace.stalkMap_germ_apply f₁ W x hx s
  have h2 := PresheafedSpace.stalkMap_germ_apply f₂ W x hx s
  obtain ⟨r, hr⟩ := i.stalkMap_surjective (b₁ x) (Y.presheaf.germ W (b₁ x) hx s)
  have hst_eq : i.toLRSHom.toHom.stalkMap (b₁ x) ≫ f₁.stalkMap x =
      i.toLRSHom.toHom.stalkMap (b₁ x) ≫ f₂.stalkMap x := by
    rw [← PresheafedSpace.stalkMap.comp f₁ i.toLRSHom.toHom x,
      ← PresheafedSpace.stalkMap.comp f₂ i.toLRSHom.toHom x]
    have hpre : f₁ ≫ i.toLRSHom.toHom = f₂ ≫ i.toLRSHom.toHom :=
      congrArg (fun φ : T ⟶ X.toLocallyRingedSpace ↦ φ.toHom) heq
    exact (PresheafedSpace.stalkMap.congr_hom _ _ hpre x).trans (Category.id_comp _)
  simp only [eqToHom_refl, Functor.whiskerRight_id', NatTrans.comp_app, NatTrans.id_app,
    Category.comp_id]
  change T.presheaf.germ ((Opens.map b₁).obj W) x hx (c₁.app (op W) s) =
    T.presheaf.germ ((Opens.map b₁).obj W) x hx (c₂.app (op W) s)
  rw [← h1, ← h2, ← hr]
  exact congrArg (fun φ : X.presheaf.stalk (i.base (b₁ x)) ⟶ T.presheaf.stalk x ↦ φ r) hst_eq

noncomputable def liftThroughi {T : LocallyRingedSpace.{0}} (f : T ⟶ X.toLocallyRingedSpace)
    (hbase : ∀ x : T, f.base x ∈ Set.range i.base)
    (hker : ∀ (x : T) (y : Y) (hy : i.base y = f.base x),
      Ideal.comap (stalkEqIso X.presheaf hy.symm).hom.hom (RingHom.ker (i.stalkMap y).hom) ≤
        RingHom.ker (f.stalkMap x).hom) :
    { g : T ⟶ Y.toLocallyRingedSpace // g ≫ i.toLRSHom = f } := by
  let gBase : T.toTopCat ⟶ Y.toTopCat :=
    TopCat.ofHom ⟨fun x ↦ (hbase x).choose,
      i.isClosedEmbedding.isInducing.continuous_iff.mpr (by
        have heq : (i.base ∘ fun x ↦ (hbase x).choose) = f.base :=
          funext fun x ↦ (hbase x).choose_spec
        change Continuous (i.base ∘ fun x ↦ (hbase x).choose)
        rw [heq]
        exact f.base.hom.continuous)⟩
  have hgBase_comp : gBase ≫ i.base = f.base := by
    ext x
    exact (hbase x).choose_spec
  have hex : ∀ (W : Opens Y) (s : Y.presheaf.obj (op W)),
      ∃! t : T.presheaf.obj (op ((Opens.map gBase).obj W)),
        ∀ (U : Opens X) (hUW : (Opens.map i.base).obj U ≤ W)
          (a : X.presheaf.obj (op U))
          (_ha : i.c.app (op U) a = Y.presheaf.map (homOfLE hUW).op s),
          T.presheaf.map (homOfLE (show (Opens.map f.base).obj U ≤ (Opens.map gBase).obj W
            from fun x hx ↦ hUW (by change i.base ((hbase x).choose) ∈ U; rw [(hbase x).choose_spec]; exact hx))).op t =
            f.c.app (op U) a := by
    intro W s
    let I_cov := { p_cov : Σ (U : Opens X), X.presheaf.obj (op U) //
      ∃ hUW : (Opens.map i.base).obj p_cov.1 ≤ W,
        i.c.app (op p_cov.1) p_cov.2 = Y.presheaf.map (homOfLE hUW).op s }
    let V_cov : I_cov → Opens T.toTopCat := fun c ↦ (Opens.map f.base).obj c.1.1
    have hsup : ⨆ c : I_cov, V_cov c = (Opens.map gBase).obj W := by
      apply le_antisymm
      · refine iSup_le fun c x hx ↦ c.2.1 (by
          change i.base ((hbase x).choose) ∈ c.1.1
          rw [(hbase x).choose_spec]
          exact hx)
      · intro x hx
        obtain ⟨U_open, hU_open, hUW_eq⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
        have hfx : f.base x ∈ U_open := by
          have : gBase x ∈ i.base ⁻¹' U_open := by rw [hUW_eq]; exact hx
          change i.base ((hbase x).choose) ∈ U_open at this
          rwa [(hbase x).choose_spec] at this
        obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUU⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open hfx hU_open
        have hUW : (Opens.map i.base).obj U ≤ W := by
          intro y hy
          have : y ∈ i.base ⁻¹' U_open := hUU hy
          rwa [hUW_eq] at this
        obtain ⟨a, ha⟩ := app_surjective_of_isAffineOpen i ⟨U, hU⟩
          (Y.presheaf.map (homOfLE hUW).op s)
        exact Opens.mem_iSup.mpr ⟨⟨⟨U, a⟩, hUW, ha⟩, hxU⟩
    let sf : ∀ c : I_cov, T.presheaf.obj (op (V_cov c)) := fun c ↦ f.c.app (op c.1.1) c.1.2
    have hcompat : TopCat.Presheaf.IsCompatible T.presheaf V_cov sf := by
      intro c₁ c₂
      apply TopCat.Presheaf.section_ext T.sheaf
      intro x hx
      change T.presheaf.germ (V_cov c₁ ⊓ V_cov c₂) x hx _ =
        T.presheaf.germ (V_cov c₁ ⊓ V_cov c₂) x hx _
      rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
      dsimp only [sf]
      rw [← PresheafedSpace.stalkMap_germ_apply f.toHom c₁.1.1 x hx.1 c₁.1.2,
        ← PresheafedSpace.stalkMap_germ_apply f.toHom c₂.1.1 x hx.2 c₂.1.2]
      have hy : i.base (gBase x) = f.base x := (hbase x).choose_spec
      have hdiff_ker : X.presheaf.germ c₁.1.1 (f.base x) hx.1 c₁.1.2 -
          X.presheaf.germ c₂.1.1 (f.base x) hx.2 c₂.1.2 ∈
          Ideal.comap (stalkEqIso X.presheaf hy.symm).hom.hom
            (RingHom.ker (i.stalkMap (gBase x)).hom) := by
        rw [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_sub]
        have hcomm1 : (stalkEqIso X.presheaf hy.symm).hom.hom
            (X.presheaf.germ c₁.1.1 (f.base x) hx.1 c₁.1.2) =
            X.presheaf.germ c₁.1.1 (i.base (gBase x)) (by rw [hy]; exact hx.1) c₁.1.2 :=
          stalkEqIso_hom_germ X.presheaf c₁.1.1 hy.symm hx.1 c₁.1.2
        have hcomm2 : (stalkEqIso X.presheaf hy.symm).hom.hom
            (X.presheaf.germ c₂.1.1 (f.base x) hx.2 c₂.1.2) =
            X.presheaf.germ c₂.1.1 (i.base (gBase x)) (by rw [hy]; exact hx.2) c₂.1.2 :=
          stalkEqIso_hom_germ X.presheaf c₂.1.1 hy.symm hx.2 c₂.1.2
        rw [hcomm1, hcomm2]
        change i.stalkMap (gBase x) _ - i.stalkMap (gBase x) _ = 0
        rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply, c₁.2.2, c₂.2.2]
        have hg1' : Y.presheaf.germ (i ⁻¹ᵁ c₁.1.1) (gBase x)
            (by change i.base (gBase x) ∈ c₁.1.1; rw [hy]; exact hx.1)
            (Y.presheaf.map (homOfLE c₁.2.1).op s) =
            Y.presheaf.germ W (gBase x)
              (c₁.2.1 (by change i.base (gBase x) ∈ c₁.1.1; rw [hy]; exact hx.1)) s :=
          TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE c₁.2.1) (gBase x) _ s
        have hg2' : Y.presheaf.germ (i ⁻¹ᵁ c₂.1.1) (gBase x)
            (by change i.base (gBase x) ∈ c₂.1.1; rw [hy]; exact hx.2)
            (Y.presheaf.map (homOfLE c₂.2.1).op s) =
            Y.presheaf.germ W (gBase x)
              (c₂.2.1 (by change i.base (gBase x) ∈ c₂.1.1; rw [hy]; exact hx.2)) s :=
          TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE c₂.2.1) (gBase x) _ s
        rw [hg1', hg2', sub_self]
      have h0 : f.stalkMap x (X.presheaf.germ c₁.1.1 (f.base x) hx.1 c₁.1.2 -
          X.presheaf.germ c₂.1.1 (f.base x) hx.2 c₂.1.2) = 0 :=
        hker x (gBase x) hy hdiff_ker
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨t₀, ht₀, ht₀_uniq⟩ := T.IsSheaf.isSheafUniqueGluing V_cov sf hcompat
    let t : T.presheaf.obj (op ((Opens.map gBase).obj W)) :=
      T.presheaf.map (eqToHom hsup.symm).op t₀
    refine ⟨t, fun U hUW a ha ↦ ?_, fun t' ht' ↦ ?_⟩
    · let c : I_cov := ⟨⟨U, a⟩, hUW, ha⟩
      have h1 := ht₀ c
      dsimp only [t]
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
      exact h1
    · have ht'_eq : T.presheaf.map (eqToHom hsup).op t' = t₀ := by
        apply ht₀_uniq
        intro c
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
        exact ht' c.1.1 c.2.1 c.1.2 c.2.2
      dsimp only [t]
      rw [← ht'_eq, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
      simp
  let gApp (W : (Opens Y)ᵒᵖ) (s : Y.presheaf.obj W) :
      T.presheaf.obj (op ((Opens.map gBase).obj W.unop)) :=
    (hex W.unop s).exists.choose
  have gApp_spec : ∀ (W : Opens Y) (s : Y.presheaf.obj (op W))
      (U : Opens X) (hUW : (Opens.map i.base).obj U ≤ W)
      (a : X.presheaf.obj (op U))
      (_ha : i.c.app (op U) a = Y.presheaf.map (homOfLE hUW).op s),
      T.presheaf.map (homOfLE (show (Opens.map f.base).obj U ≤ (Opens.map gBase).obj W
        from fun x hx ↦ hUW (by change i.base ((hbase x).choose) ∈ U; rw [(hbase x).choose_spec]; exact hx))).op
          (gApp (op W) s) = f.c.app (op U) a :=
    fun W s ↦ (hex W s).exists.choose_spec
  have gApp_uniq : ∀ (W : Opens Y) (s : Y.presheaf.obj (op W))
      (t : T.presheaf.obj (op ((Opens.map gBase).obj W))),
      (∀ (U : Opens X) (hUW : (Opens.map i.base).obj U ≤ W)
        (a : X.presheaf.obj (op U))
        (_ha : i.c.app (op U) a = Y.presheaf.map (homOfLE hUW).op s),
        T.presheaf.map (homOfLE (show (Opens.map f.base).obj U ≤ (Opens.map gBase).obj W
          from fun x hx ↦ hUW (by change i.base ((hbase x).choose) ∈ U; rw [(hbase x).choose_spec]; exact hx))).op
            t = f.c.app (op U) a) →
      t = gApp (op W) s :=
    fun W s t ht ↦ (hex W s).unique ht (gApp_spec W s)
  let gC : Y.presheaf ⟶ gBase _* T.presheaf :=
    { app := fun W ↦ CommRingCat.ofHom
        { toFun := gApp W
          map_zero' := (gApp_uniq W.unop 0 0 fun U hUW a ha ↦ by
            rw [map_zero]
            apply TopCat.Presheaf.section_ext T.sheaf
            intro x hx
            change T.presheaf.germ ((Opens.map f.base).obj U) x hx 0 =
              T.presheaf.germ ((Opens.map f.base).obj U) x hx (f.c.app (op U) a)
            rw [map_zero, ← PresheafedSpace.stalkMap_germ_apply f.toHom U x hx a]
            have hy : i.base (gBase x) = f.base x := (hbase x).choose_spec
            have ha0 : X.presheaf.germ U (f.base x) hx a ∈
                Ideal.comap (stalkEqIso X.presheaf hy.symm).hom.hom
                  (RingHom.ker (i.stalkMap (gBase x)).hom) := by
              rw [Ideal.mem_comap, RingHom.mem_ker]
              have hcomm : (stalkEqIso X.presheaf hy.symm).hom.hom
                  (X.presheaf.germ U (f.base x) (show f.base x ∈ U from hx) a) =
                  X.presheaf.germ U (i.base (gBase x)) (by rw [hy]; exact hx) a :=
                stalkEqIso_hom_germ X.presheaf U hy.symm (show f.base x ∈ U from hx) a
              rw [hcomm]
              change i.stalkMap (gBase x) _ = 0
              rw [Scheme.Hom.germ_stalkMap_apply, ha, map_zero, map_zero]
            exact (hker x (gBase x) hy ha0).symm).symm
          map_one' := (gApp_uniq W.unop 1 1 fun U hUW a ha ↦ by
            rw [map_one]
            apply TopCat.Presheaf.section_ext T.sheaf
            intro x hx
            change T.presheaf.germ ((Opens.map f.base).obj U) x hx 1 =
              T.presheaf.germ ((Opens.map f.base).obj U) x hx (f.c.app (op U) a)
            rw [map_one, ← PresheafedSpace.stalkMap_germ_apply f.toHom U x hx a]
            have hy : i.base (gBase x) = f.base x := (hbase x).choose_spec
            have ha1 : X.presheaf.germ U (f.base x) hx a - 1 ∈
                Ideal.comap (stalkEqIso X.presheaf hy.symm).hom.hom
                  (RingHom.ker (i.stalkMap (gBase x)).hom) := by
              rw [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_one, map_sub, map_one]
              have hcomm : (stalkEqIso X.presheaf hy.symm).hom.hom
                  (X.presheaf.germ U (f.base x) (show f.base x ∈ U from hx) a) =
                  X.presheaf.germ U (i.base (gBase x)) (by rw [hy]; exact hx) a :=
                stalkEqIso_hom_germ X.presheaf U hy.symm (show f.base x ∈ U from hx) a
              rw [hcomm]
              change i.stalkMap (gBase x) _ - 1 = 0
              rw [Scheme.Hom.germ_stalkMap_apply, ha, map_one, map_one, sub_self]
            have h0 : f.stalkMap x (X.presheaf.germ U (f.base x) hx a - 1) = 0 :=
              hker x (gBase x) hy ha1
            rw [map_sub, map_one] at h0
            exact (sub_eq_zero.mp h0).symm).symm
          map_add' := fun s₁ s₂ ↦ (gApp_uniq W.unop (s₁ + s₂)
            (gApp W s₁ + gApp W s₂) fun U hUW a ha ↦ by
            rw [map_add]
            apply TopCat.Presheaf.section_ext T.sheaf
            intro x hx
            have hy : i.base (gBase x) = f.base x := (hbase x).choose_spec
            obtain ⟨U_open, hU_open, hUW_eq⟩ :=
              i.isClosedEmbedding.isInducing.isOpen_iff.mp W.unop.isOpen
            have hfx : f.base x ∈ U_open := by
              have : gBase x ∈ i.base ⁻¹' U_open := by
                rw [hUW_eq]; exact hUW (by change i.base (gBase x) ∈ U; rw [hy]; exact hx)
              change i.base (gBase x) ∈ U_open at this
              rwa [hy] at this
            obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hx₁, hU₁U⟩ :=
              X.isBasis_affineOpens.exists_subset_of_mem_open hfx hU_open
            have hU₁W : (Opens.map i.base).obj U₁ ≤ W.unop := by
              intro z hz; have : z ∈ i.base ⁻¹' U_open := hU₁U hz; rwa [hUW_eq] at this
            obtain ⟨a₁, ha₁⟩ := app_surjective_of_isAffineOpen i ⟨U₁, hU₁⟩
              (Y.presheaf.map (homOfLE hU₁W).op s₁)
            obtain ⟨a₂, ha₂⟩ := app_surjective_of_isAffineOpen i ⟨U₁, hU₁⟩
              (Y.presheaf.map (homOfLE hU₁W).op s₂)
            have hU_le : (Opens.map f.base).obj U ≤ (Opens.map gBase).obj W.unop :=
              fun z hz ↦ hUW (by change i.base ((hbase z).choose) ∈ U; rw [(hbase z).choose_spec]; exact hz)
            have hg1 : T.presheaf.germ ((Opens.map f.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (gApp W s₁)) =
                f.stalkMap x (X.presheaf.germ U₁ (f.base x) hx₁ a₁) := by
              rw [TopCat.Presheaf.germ_res_apply,
                ← TopCat.Presheaf.germ_res_apply T.presheaf
                  (homOfLE (show (Opens.map f.base).obj U₁ ≤ (Opens.map gBase).obj W.unop
                    from fun z hz ↦ hU₁W (by change i.base ((hbase z).choose) ∈ U₁; rw [(hbase z).choose_spec]; exact hz)))
                  x hx₁ (gApp W s₁),
                gApp_spec W.unop s₁ U₁ hU₁W a₁ ha₁,
                ← PresheafedSpace.stalkMap_germ_apply f.toHom U₁ x hx₁ a₁]
              rfl
            have hg2 : T.presheaf.germ ((Opens.map f.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (gApp W s₂)) =
                f.stalkMap x (X.presheaf.germ U₁ (f.base x) hx₁ a₂) := by
              rw [TopCat.Presheaf.germ_res_apply,
                ← TopCat.Presheaf.germ_res_apply T.presheaf
                  (homOfLE (show (Opens.map f.base).obj U₁ ≤ (Opens.map gBase).obj W.unop
                    from fun z hz ↦ hU₁W (by change i.base ((hbase z).choose) ∈ U₁; rw [(hbase z).choose_spec]; exact hz)))
                  x hx₁ (gApp W s₂),
                gApp_spec W.unop s₂ U₁ hU₁W a₂ ha₂,
                ← PresheafedSpace.stalkMap_germ_apply f.toHom U₁ x hx₁ a₂]
              rfl
            change T.presheaf.germ ((Opens.map f.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (gApp W s₁) +
                  T.presheaf.map (homOfLE hU_le).op (gApp W s₂)) =
              T.presheaf.germ ((Opens.map f.base).obj U) x hx (f.c.app (op U) a)
            rw [map_add, hg1, hg2, ← map_add,
              ← PresheafedSpace.stalkMap_germ_apply f.toHom U x hx a]
            have hdiff : (X.presheaf.germ U₁ (f.base x) hx₁ a₁ +
                X.presheaf.germ U₁ (f.base x) hx₁ a₂) -
                X.presheaf.germ U (f.base x) hx a ∈
                Ideal.comap (stalkEqIso X.presheaf hy.symm).hom.hom
                  (RingHom.ker (i.stalkMap (gBase x)).hom) := by
              rw [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_add, map_sub, map_add]
              have hcomm : ∀ (V : Opens X) (hV : f.base x ∈ V) (b : X.presheaf.obj (op V)),
                  (stalkEqIso X.presheaf hy.symm).hom.hom (X.presheaf.germ V (f.base x) hV b) =
                  X.presheaf.germ V (i.base (gBase x)) (by rw [hy]; exact hV) b := fun V hV b ↦
                stalkEqIso_hom_germ X.presheaf V hy.symm hV b
              rw [hcomm U₁ hx₁ a₁, hcomm U₁ hx₁ a₂, hcomm U (show f.base x ∈ U from hx) a]
              change i.stalkMap (gBase x) _ + i.stalkMap (gBase x) _ - i.stalkMap (gBase x) _ = 0
              rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply,
                Scheme.Hom.germ_stalkMap_apply, ha₁, ha₂, ha]
              have hg1' : Y.presheaf.germ (i ⁻¹ᵁ U₁) (gBase x)
                  (by change i.base (gBase x) ∈ U₁; rw [hy]; exact hx₁)
                  (Y.presheaf.map (homOfLE hU₁W).op s₁) =
                  Y.presheaf.germ W.unop (gBase x)
                    (hU₁W (by change i.base (gBase x) ∈ U₁; rw [hy]; exact hx₁)) s₁ :=
                TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hU₁W) (gBase x) _ s₁
              have hg2' : Y.presheaf.germ (i ⁻¹ᵁ U₁) (gBase x)
                  (by change i.base (gBase x) ∈ U₁; rw [hy]; exact hx₁)
                  (Y.presheaf.map (homOfLE hU₁W).op s₂) =
                  Y.presheaf.germ W.unop (gBase x)
                    (hU₁W (by change i.base (gBase x) ∈ U₁; rw [hy]; exact hx₁)) s₂ :=
                TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hU₁W) (gBase x) _ s₂
              have hg3' : Y.presheaf.germ (i ⁻¹ᵁ U) (gBase x)
                  (by change i.base (gBase x) ∈ U; rw [hy]; exact hx)
                  (Y.presheaf.map (homOfLE hUW).op (s₁ + s₂)) =
                  Y.presheaf.germ W.unop (gBase x)
                    (hUW (by change i.base (gBase x) ∈ U; rw [hy]; exact hx)) (s₁ + s₂) :=
                TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hUW) (gBase x) _ (s₁ + s₂)
              rw [hg1', hg2', hg3', map_add, sub_self]
            have h0 : f.stalkMap x ((X.presheaf.germ U₁ (f.base x) hx₁ a₁ +
                X.presheaf.germ U₁ (f.base x) hx₁ a₂) -
                X.presheaf.germ U (f.base x) hx a) = 0 := hker x (gBase x) hy hdiff
            rw [map_sub] at h0
            exact sub_eq_zero.mp h0).symm
          map_mul' := fun s₁ s₂ ↦ (gApp_uniq W.unop (s₁ * s₂)
            (gApp W s₁ * gApp W s₂) fun U hUW a ha ↦ by
            rw [map_mul]
            apply TopCat.Presheaf.section_ext T.sheaf
            intro x hx
            have hy : i.base (gBase x) = f.base x := (hbase x).choose_spec
            obtain ⟨U_open, hU_open, hUW_eq⟩ :=
              i.isClosedEmbedding.isInducing.isOpen_iff.mp W.unop.isOpen
            have hfx : f.base x ∈ U_open := by
              have : gBase x ∈ i.base ⁻¹' U_open := by
                rw [hUW_eq]; exact hUW (by change i.base (gBase x) ∈ U; rw [hy]; exact hx)
              change i.base (gBase x) ∈ U_open at this
              rwa [hy] at this
            obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hx₁, hU₁U⟩ :=
              X.isBasis_affineOpens.exists_subset_of_mem_open hfx hU_open
            have hU₁W : (Opens.map i.base).obj U₁ ≤ W.unop := by
              intro z hz; have : z ∈ i.base ⁻¹' U_open := hU₁U hz; rwa [hUW_eq] at this
            obtain ⟨a₁, ha₁⟩ := app_surjective_of_isAffineOpen i ⟨U₁, hU₁⟩
              (Y.presheaf.map (homOfLE hU₁W).op s₁)
            obtain ⟨a₂, ha₂⟩ := app_surjective_of_isAffineOpen i ⟨U₁, hU₁⟩
              (Y.presheaf.map (homOfLE hU₁W).op s₂)
            have hU_le : (Opens.map f.base).obj U ≤ (Opens.map gBase).obj W.unop :=
              fun z hz ↦ hUW (by change i.base ((hbase z).choose) ∈ U; rw [(hbase z).choose_spec]; exact hz)
            have hg1 : T.presheaf.germ ((Opens.map f.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (gApp W s₁)) =
                f.stalkMap x (X.presheaf.germ U₁ (f.base x) hx₁ a₁) := by
              rw [TopCat.Presheaf.germ_res_apply,
                ← TopCat.Presheaf.germ_res_apply T.presheaf
                  (homOfLE (show (Opens.map f.base).obj U₁ ≤ (Opens.map gBase).obj W.unop
                    from fun z hz ↦ hU₁W (by change i.base ((hbase z).choose) ∈ U₁; rw [(hbase z).choose_spec]; exact hz)))
                  x hx₁ (gApp W s₁),
                gApp_spec W.unop s₁ U₁ hU₁W a₁ ha₁,
                ← PresheafedSpace.stalkMap_germ_apply f.toHom U₁ x hx₁ a₁]
              rfl
            have hg2 : T.presheaf.germ ((Opens.map f.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (gApp W s₂)) =
                f.stalkMap x (X.presheaf.germ U₁ (f.base x) hx₁ a₂) := by
              rw [TopCat.Presheaf.germ_res_apply,
                ← TopCat.Presheaf.germ_res_apply T.presheaf
                  (homOfLE (show (Opens.map f.base).obj U₁ ≤ (Opens.map gBase).obj W.unop
                    from fun z hz ↦ hU₁W (by change i.base ((hbase z).choose) ∈ U₁; rw [(hbase z).choose_spec]; exact hz)))
                  x hx₁ (gApp W s₂),
                gApp_spec W.unop s₂ U₁ hU₁W a₂ ha₂,
                ← PresheafedSpace.stalkMap_germ_apply f.toHom U₁ x hx₁ a₂]
              rfl
            change T.presheaf.germ ((Opens.map f.base).obj U) x hx
                (T.presheaf.map (homOfLE hU_le).op (gApp W s₁) *
                  T.presheaf.map (homOfLE hU_le).op (gApp W s₂)) =
              T.presheaf.germ ((Opens.map f.base).obj U) x hx (f.c.app (op U) a)
            rw [map_mul, hg1, hg2, ← map_mul,
              ← PresheafedSpace.stalkMap_germ_apply f.toHom U x hx a]
            have hdiff : (X.presheaf.germ U₁ (f.base x) hx₁ a₁ *
                X.presheaf.germ U₁ (f.base x) hx₁ a₂) -
                X.presheaf.germ U (f.base x) hx a ∈
                Ideal.comap (stalkEqIso X.presheaf hy.symm).hom.hom
                  (RingHom.ker (i.stalkMap (gBase x)).hom) := by
              rw [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_mul, map_sub, map_mul]
              have hcomm : ∀ (V : Opens X) (hV : f.base x ∈ V) (b : X.presheaf.obj (op V)),
                  (stalkEqIso X.presheaf hy.symm).hom.hom (X.presheaf.germ V (f.base x) hV b) =
                  X.presheaf.germ V (i.base (gBase x)) (by rw [hy]; exact hV) b := fun V hV b ↦
                stalkEqIso_hom_germ X.presheaf V hy.symm hV b
              rw [hcomm U₁ hx₁ a₁, hcomm U₁ hx₁ a₂, hcomm U (show f.base x ∈ U from hx) a]
              change i.stalkMap (gBase x) _ * i.stalkMap (gBase x) _ - i.stalkMap (gBase x) _ = 0
              rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply,
                Scheme.Hom.germ_stalkMap_apply, ha₁, ha₂, ha]
              have hg1' : Y.presheaf.germ (i ⁻¹ᵁ U₁) (gBase x)
                  (by change i.base (gBase x) ∈ U₁; rw [hy]; exact hx₁)
                  (Y.presheaf.map (homOfLE hU₁W).op s₁) =
                  Y.presheaf.germ W.unop (gBase x)
                    (hU₁W (by change i.base (gBase x) ∈ U₁; rw [hy]; exact hx₁)) s₁ :=
                TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hU₁W) (gBase x) _ s₁
              have hg2' : Y.presheaf.germ (i ⁻¹ᵁ U₁) (gBase x)
                  (by change i.base (gBase x) ∈ U₁; rw [hy]; exact hx₁)
                  (Y.presheaf.map (homOfLE hU₁W).op s₂) =
                  Y.presheaf.germ W.unop (gBase x)
                    (hU₁W (by change i.base (gBase x) ∈ U₁; rw [hy]; exact hx₁)) s₂ :=
                TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hU₁W) (gBase x) _ s₂
              have hg3' : Y.presheaf.germ (i ⁻¹ᵁ U) (gBase x)
                  (by change i.base (gBase x) ∈ U; rw [hy]; exact hx)
                  (Y.presheaf.map (homOfLE hUW).op (s₁ * s₂)) =
                  Y.presheaf.germ W.unop (gBase x)
                    (hUW (by change i.base (gBase x) ∈ U; rw [hy]; exact hx)) (s₁ * s₂) :=
                TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hUW) (gBase x) _ (s₁ * s₂)
              rw [hg1', hg2', hg3', map_mul, sub_self]
            have h0 : f.stalkMap x ((X.presheaf.germ U₁ (f.base x) hx₁ a₁ *
                X.presheaf.germ U₁ (f.base x) hx₁ a₂) -
                X.presheaf.germ U (f.base x) hx a) = 0 := hker x (gBase x) hy hdiff
            rw [map_sub] at h0
            exact sub_eq_zero.mp h0).symm }
      naturality := fun W₁ W₂ φ ↦ by
        ext s
        symm
        apply gApp_uniq W₂.unop (Y.presheaf.map φ s)
        intro U hUW₂ a ha
        have hUW₁ : (Opens.map i.base).obj U ≤ W₁.unop := le_trans hUW₂ (leOfHom φ.unop)
        change (T.presheaf.map ((Opens.map gBase).map φ.unop).op ≫
          T.presheaf.map (homOfLE _).op) (gApp W₁ s) = f.c.app (op U) a
        rw [← CategoryTheory.Functor.map_comp, ← op_comp]
        exact gApp_spec W₁.unop s U hUW₁ a (by
          rw [ha, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
          rfl) }
  let gPre : T.toPresheafedSpace ⟶ Y.toPresheafedSpace := ⟨gBase, gC⟩
  have hcomp_pre : gPre ≫ i.toLRSHom.toHom = f.toHom := by
    refine PresheafedSpace.ext _ _ hgBase_comp ?_
    ext U a
    have h1 := gApp_spec ((Opens.map i.base).obj U) (i.c.app (op U) a) U (le_refl _) a
      (by simp)
    exact h1
  let g : T ⟶ Y.toLocallyRingedSpace :=
    { toHom := gPre
      prop := fun x ↦ by
        refine ⟨fun a ha ↦ ?_⟩
        obtain ⟨r, rfl⟩ := i.stalkMap_surjective (gBase x) a
        have hyx : i.base (gBase x) = f.base x := (hbase x).choose_spec
        obtain ⟨U, hxU, b, rfl⟩ := X.presheaf.exists_germ_eq r
        have hxUf : f.base x ∈ U := by rwa [← hyx]
        have hfb : f.stalkMap x (X.presheaf.germ U (f.base x) hxUf b) =
            gPre.stalkMap x (i.stalkMap (gBase x) (X.presheaf.germ U (i.base (gBase x)) hxU b)) := by
          have hstf : f.stalkMap x (X.presheaf.germ U (f.base x) hxUf b) =
              T.presheaf.germ ((Opens.map f.base).obj U) x hxUf (f.c.app (op U) b) :=
            PresheafedSpace.stalkMap_germ_apply f.toHom U x hxUf b
          have hstg : gPre.stalkMap x (Y.presheaf.germ ((Opens.map i.base).obj U) (gBase x) hxU
              (i.c.app (op U) b)) =
              T.presheaf.germ ((Opens.map gBase).obj ((Opens.map i.base).obj U)) x hxU
                (gApp (op ((Opens.map i.base).obj U)) (i.c.app (op U) b)) :=
            PresheafedSpace.stalkMap_germ_apply gPre ((Opens.map i.base).obj U) x hxU
              (i.c.app (op U) b)
          rw [Scheme.Hom.germ_stalkMap_apply, hstg, hstf]
          have h1 := gApp_spec ((Opens.map i.base).obj U) (i.c.app (op U) b) U (le_refl _) b (by simp)
          rw [← h1]
          exact TopCat.Presheaf.germ_res_apply T.presheaf _ x hxUf _
        have hb_unit_f : IsUnit (X.presheaf.germ U (f.base x) hxUf b) := by
          apply isUnit_of_map_unit (f.stalkMap x).hom
          rw [hfb]
          exact ha
        have hb_unit : IsUnit (X.presheaf.germ U (i.base (gBase x)) hxU b) := by
          have h2 := hb_unit_f.map (stalkEqIso X.presheaf hyx.symm).hom.hom
          rwa [stalkEqIso_hom_germ X.presheaf U hyx.symm hxUf b] at h2
        exact hb_unit.map (i.stalkMap (gBase x)).hom }
  exact ⟨g, LocallyRingedSpace.Hom.ext' hcomp_pre⟩

noncomputable def closedComparisonLift :
    { g : closedSpace p i A ⟶ Y.toLocallyRingedSpace // g ≫ i.toLRSHom = ι p i A ≫ A.comparison } :=
  liftThroughi i (ι p i A ≫ A.comparison) (fun x ↦ x.2) (fun x y hy s hs ↦ by
    rw [RingHom.mem_ker]
    have hy_eq : y = yOf p i A x := i.isClosedEmbedding.injective (hy.trans (hyOf p i A x).symm)
    subst hy_eq
    have hmem : (A.comparison.stalkMap x.1) s ∈ idealAt p i A x :=
      Ideal.mem_map_of_mem _ hs
    have hmem' : (ι p i A).stalkMap x (A.comparison.stalkMap x.1 s) = 0 :=
      RingHom.mem_ker.mp ((ker_ι_stalkMap p i A x).symm ▸ hmem)
    have hcomp := PresheafedSpace.stalkMap.comp (α := (ι p i A).toHom) (β := A.comparison.toHom) x
    exact (congrArg (fun φ : X.presheaf.stalk ((ι p i A ≫ A.comparison).base x) ⟶
      (closedSpace p i A).presheaf.stalk x ↦ φ s) hcomp).trans hmem')

noncomputable def closedAnalytification :
    Analytification Y.toLocallyRingedSpace (schemeScalars (i ≫ p)) := by
  let compZ : closedSpace p i A ⟶ Y.toLocallyRingedSpace := (closedComparisonLift p i A).1
  have hcompZ : compZ ≫ i.toLRSHom = ι p i A ≫ A.comparison := (closedComparisonLift p i A).2
  have hoverZ : IsOverComplex (closedConstants p i A) (schemeScalars (i ≫ p)) compZ := by
    unfold IsOverComplex closedConstants schemeScalars
    have h1 : compZ ≫ (i ≫ p).toLRSHom = (ι p i A ≫ A.comparison) ≫ p.toLRSHom := by
      change compZ ≫ i.toLRSHom ≫ p.toLRSHom = _
      rw [← Category.assoc, hcompZ]
    have h2 : LocallyRingedSpace.Γ.map (i ≫ p).toLRSHom.op ≫ LocallyRingedSpace.Γ.map compZ.op =
        LocallyRingedSpace.Γ.map p.toLRSHom.op ≫
          LocallyRingedSpace.Γ.map A.comparison.op ≫ LocallyRingedSpace.Γ.map (ι p i A).op := by
      rw [← LocallyRingedSpace.Γ.map_comp, ← op_comp, h1, op_comp, op_comp,
        LocallyRingedSpace.Γ.map_comp, LocallyRingedSpace.Γ.map_comp]
    calc
      (toSpecΓ (CommRingCat.of ℂ) ≫ LocallyRingedSpace.Γ.map (i ≫ p).toLRSHom.op) ≫
          LocallyRingedSpace.Γ.map compZ.op
        = toSpecΓ (CommRingCat.of ℂ) ≫
            (LocallyRingedSpace.Γ.map (i ≫ p).toLRSHom.op ≫ LocallyRingedSpace.Γ.map compZ.op) :=
          Category.assoc _ _ _
      _ = toSpecΓ (CommRingCat.of ℂ) ≫
            (LocallyRingedSpace.Γ.map p.toLRSHom.op ≫
              LocallyRingedSpace.Γ.map A.comparison.op ≫ LocallyRingedSpace.Γ.map (ι p i A).op) :=
          congrArg (toSpecΓ (CommRingCat.of ℂ) ≫ ·) h2
      _ = ((toSpecΓ (CommRingCat.of ℂ) ≫ LocallyRingedSpace.Γ.map p.toLRSHom.op) ≫
            LocallyRingedSpace.Γ.map A.comparison.op) ≫ LocallyRingedSpace.Γ.map (ι p i A).op := by
          simp only [Category.assoc]
      _ = A.constants ≫ LocallyRingedSpace.Γ.map (ι p i A).op :=
          congrArg (· ≫ LocallyRingedSpace.Γ.map (ι p i A).op) A.overComplex
  refine
    { space := closedSpace p i A
      constants := closedConstants p i A
      analytic := isComplexAnalytic_closedSpace p i A
      comparison := compZ
      overComplex := hoverZ
      universal := fun T t hT f hf ↦ ?_ }
  have hfi : IsOverComplex t (schemeScalars p) (f ≫ i.toLRSHom) := by
    unfold IsOverComplex schemeScalars at hf ⊢
    rw [op_comp, LocallyRingedSpace.Γ.map_comp, ← Category.assoc]
    rw [Category.assoc, ← LocallyRingedSpace.Γ.map_comp, ← op_comp]
    exact hf
  obtain ⟨u, ⟨hu_over, hu_comp⟩, hu_uniq⟩ := A.universal T t hT (f ≫ i.toLRSHom) hfi
  have hu_base : ∀ x : T, u.base x ∈ closedSet p i A := fun x ↦ by
    change A.comparison.base (u.base x) ∈ Set.range i.base
    have h1 := congrArg (fun φ : T ⟶ X.toLocallyRingedSpace ↦ φ.base x) hu_comp
    exact ⟨f.base x, h1.symm⟩
  have hu_ker : ∀ x : T, idealAt p i A ⟨u.base x, hu_base x⟩ ≤ RingHom.ker (u.stalkMap x).hom := by
    intro x
    unfold idealAt
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, RingHom.mem_ker] at hs ⊢
    have hkey : ∀ (y : Y) (hy : i.base y = A.comparison.base (u.base x)),
        i.stalkMap y ((stalkEqIso X.presheaf hy.symm).hom s) = 0 →
        u.stalkMap x (A.comparison.stalkMap (u.base x) s) = 0 := by
      intro y hy hsy
      have hy_eq : y = f.base x := by
        apply i.isClosedEmbedding.injective
        exact hy.trans (congrArg (fun φ : T ⟶ X.toLocallyRingedSpace ↦ φ.base x) hu_comp)
      subst hy_eq
      obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq s
      have hcomm : (stalkEqIso X.presheaf hy.symm).hom (X.presheaf.germ U _ hxU a) =
          X.presheaf.germ U (i.base (f.base x)) (hy.symm ▸ hxU) a :=
        stalkEqIso_hom_germ X.presheaf U hy.symm hxU a
      rw [hcomm, Scheme.Hom.germ_stalkMap_apply] at hsy
      have hV : (Opens.map (u ≫ A.comparison).base).obj U =
          (Opens.map (f ≫ i.toLRSHom).base).obj U := by rw [hu_comp]
      have hgerm_eq : ∀ {V₁ V₂ : Opens T.toTopCat} (hV' : V₁ = V₂) (hx₁ : x ∈ V₁)
          (t₀ : T.presheaf.obj (op V₂)),
          T.presheaf.germ V₁ x hx₁ (T.presheaf.map (eqToHom (congrArg op hV'.symm)) t₀) =
            T.presheaf.germ V₂ x (hV' ▸ hx₁) t₀ := by
        intro V₁ V₂ hV' hx₁ t₀
        subst hV'
        simp
      have happ := PresheafedSpace.congr_app
        (congrArg LocallyRingedSpace.Hom.toHom hu_comp) (op U)
      have hst1 : A.comparison.stalkMap (u.base x)
          (X.presheaf.germ U (A.comparison.base (u.base x)) hxU a) =
          A.space.presheaf.germ ((Opens.map A.comparison.base).obj U) (u.base x) hxU
            (A.comparison.c.app (op U) a) :=
        PresheafedSpace.stalkMap_germ_apply A.comparison.toHom U (u.base x) hxU a
      have hst2 : u.stalkMap x
          (A.space.presheaf.germ ((Opens.map A.comparison.base).obj U) (u.base x) hxU
            (A.comparison.c.app (op U) a)) =
          T.presheaf.germ ((Opens.map (u ≫ A.comparison).base).obj U) x hxU
            ((u ≫ A.comparison).toHom.c.app (op U) a) :=
        PresheafedSpace.stalkMap_germ_apply u.toHom ((Opens.map A.comparison.base).obj U) x hxU
          (A.comparison.c.app (op U) a)
      have hlhs : T.presheaf.germ ((Opens.map (u ≫ A.comparison).base).obj U) x hxU
          ((u ≫ A.comparison).toHom.c.app (op U) a) =
          T.presheaf.germ ((Opens.map (f ≫ i.toLRSHom).base).obj U) x (hV ▸ hxU)
            ((f ≫ i.toLRSHom).toHom.c.app (op U) a) := by
        rw [congrArg (fun φ ↦ φ a) happ]
        exact hgerm_eq hV hxU ((f ≫ i.toLRSHom).toHom.c.app (op U) a)
      have hxU' : i.base (f.base x) ∈ U := by rw [hy]; exact hxU
      have hst3 : f.stalkMap x
          (Y.presheaf.germ ((Opens.map i.base).obj U) (f.base x) hxU'
            (i.c.app (op U) a)) =
          T.presheaf.germ ((Opens.map f.base).obj ((Opens.map i.base).obj U)) x hxU'
            (f.c.app (op ((Opens.map i.base).obj U)) (i.c.app (op U) a)) :=
        PresheafedSpace.stalkMap_germ_apply f.toHom ((Opens.map i.base).obj U) x hxU'
          (i.c.app (op U) a)
      dsimp only
      rw [hst1, hst2, hlhs]
      change T.presheaf.germ ((Opens.map f.base).obj ((Opens.map i.base).obj U)) x hxU'
        (f.c.app (op ((Opens.map i.base).obj U)) (i.c.app (op U) a)) = 0
      rw [← hst3, hsy, map_zero]
    exact hkey (yOf p i A ⟨u.base x, hu_base x⟩) (hyOf p i A ⟨u.base x, hu_base x⟩) hs
  obtain ⟨h, hh⟩ := liftThroughι p i A u hu_base hu_ker
  refine ⟨h, ⟨?_, ?_⟩, fun h' ⟨hh'_over, hh'_comp⟩ ↦ ?_⟩
  · unfold IsOverComplex closedConstants
    rw [Category.assoc, ← Functor.map_comp, ← op_comp, hh]
    exact hu_over
  · apply i_mono i
    rw [Category.assoc, hcompZ, ← Category.assoc, hh]
    exact hu_comp
  · apply ι_mono p i A
    rw [hh]
    apply hu_uniq (h' ≫ ι p i A)
    refine ⟨?_, ?_⟩
    · unfold IsOverComplex
      rw [op_comp, Functor.map_comp, ← Category.assoc]
      exact hh'_over
    · rw [Category.assoc, ← hcompZ, ← Category.assoc, hh'_comp]

lemma analyticImmersion_of_iso_comp {T₁ T₂ T₃ : LocallyRingedSpace.{0}}
    (e : T₁ ≅ T₂) (f : T₂ ⟶ T₃) (hf : analyticImmersion f) :
    analyticImmersion (e.hom ≫ f) := by
  refine ⟨?_, ?_⟩
  · have he : IsHomeomorph e.hom.base :=
      (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e)).isHomeomorph
    exact hf.1.comp he.isEmbedding
  · rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U t x hxU
    let W₁ : Opens T₁.toTopCat := (Opens.map (e.hom ≫ f).base).obj U
    let W₂ : Opens T₂.toTopCat := (Opens.map f.base).obj U
    have hW_eq : (Opens.map e.inv.base).obj W₁ = W₂ := by
      ext y
      change f.base (e.hom.base (e.inv.base y)) ∈ U ↔ f.base y ∈ U
      have hy : e.hom.base (e.inv.base y) = y := by
        have h := congrArg (fun φ : T₂ ⟶ T₂ ↦ φ.base y) e.inv_hom_id
        exact h
      rw [hy]
    let t' : (f.base _* T₂.presheaf).obj (op U) :=
      T₂.presheaf.map (eqToHom hW_eq.symm).op (e.inv.c.app (op W₁) t)
    obtain ⟨V, hVU, ⟨s, hs⟩, hxV⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff f.c).mp hf.2 U t' x hxU
    refine ⟨V, hVU, ⟨s, ?_⟩, hxV⟩
    have hcomp_app : (e.hom ≫ f).c.app (op V) s =
        e.hom.c.app (op ((Opens.map f.base).obj V)) (f.c.app (op V) s) := rfl
    rw [hcomp_app, hs]
    have hVU2 : (Opens.map f.base).obj V ≤ W₂ := (Opens.map f.base).monotone hVU
    have hnat := e.hom.c.naturality (homOfLE hVU2).op
    have hnat_eq := e.hom.c.naturality (eqToHom hW_eq.symm).op
    have hhi : e.hom.toHom ≫ e.inv.toHom = 𝟙 T₁.toPresheafedSpace :=
      congrArg LocallyRingedSpace.Hom.toHom e.hom_inv_id
    have happ := PresheafedSpace.congr_app hhi (op W₁)
    have h1 : e.hom.c.app (op ((Opens.map f.base).obj V))
        (T₂.presheaf.map (homOfLE hVU2).op t') =
        T₁.presheaf.map (homOfLE ((Opens.map (e.hom ≫ f).base).monotone hVU)).op
          (e.hom.c.app (op W₂) t') := by
      change (T₂.presheaf.map (homOfLE hVU2).op ≫
        e.hom.c.app (op ((Opens.map f.base).obj V))) t' = _
      rw [hnat]
      rfl
    have h2 : e.hom.c.app (op W₂) t' = t := by
      dsimp only [t']
      change (e.inv.c.app (op W₁) ≫ T₂.presheaf.map (eqToHom hW_eq.symm).op ≫
        e.hom.c.app (op W₂)) t = t
      rw [hnat_eq]
      have hW₁_eq : (Opens.map e.hom.base).obj ((Opens.map e.inv.base).obj W₁) = W₁ := by
        ext z
        change e.inv.base (e.hom.base z) ∈ W₁ ↔ z ∈ W₁
        have hz : e.inv.base (e.hom.base z) = z := by
          simpa using congrArg (fun φ : T₁ ⟶ T₁ ↦ φ.base z) e.hom_inv_id
        rw [hz]
      have happ' : e.inv.c.app (op W₁) ≫
          e.hom.c.app (op ((Opens.map e.inv.base).obj W₁)) =
          T₁.presheaf.map (eqToHom (congrArg op hW₁_eq.symm)) :=
        happ.trans (Category.id_comp _)
      have hpush : ((TopCat.Presheaf.pushforward CommRingCat e.hom.base).obj T₁.presheaf).map
          (eqToHom hW_eq.symm).op =
          T₁.presheaf.map (eqToHom (congrArg op hW₁_eq)) := by
        change T₁.presheaf.map ((Opens.map e.hom.base).map (eqToHom hW_eq.symm)).op = _
        rw [eqToHom_map, eqToHom_op]
        rfl
      have hid : T₁.presheaf.map (eqToHom (congrArg op hW₁_eq.symm)) ≫
          T₁.presheaf.map (eqToHom (congrArg op hW₁_eq)) = 𝟙 (T₁.presheaf.obj (op W₁)) := by
        rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl]
        exact T₁.presheaf.map_id (op W₁)
      rw [← Category.assoc, happ', hpush]
      exact congrArg (fun φ : T₁.presheaf.obj (op W₁) ⟶ T₁.presheaf.obj (op W₁) ↦ φ t) hid
    exact h1.trans (congrArg (T₁.presheaf.map (homOfLE ((Opens.map (e.hom ≫ f).base).monotone hVU)).op) h2)

end UniversalProperty

end OMA.P_mo_127218

theorem OMA.solution : type_of% @OMA.S_mo_127218.main := by
  intro X Y p _ _ i _ A B
  let Z_an := OMA.P_mo_127218.closedAnalytification p i A
  obtain ⟨e_hom, ⟨he_hom_over, he_hom_comp⟩, _⟩ :=
    Z_an.universal B.space B.constants B.analytic B.comparison B.overComplex
  obtain ⟨e_inv, ⟨he_inv_over, he_inv_comp⟩, _⟩ :=
    B.universal Z_an.space Z_an.constants Z_an.analytic Z_an.comparison Z_an.overComplex
  have h_hi : e_hom ≫ e_inv = 𝟙 B.space := by
    have h1 := (B.universal B.space B.constants B.analytic B.comparison B.overComplex).unique
      ⟨by
        unfold IsOverComplex
        rw [op_comp, Functor.map_comp, ← Category.assoc, he_inv_over]
        exact he_hom_over,
        by rw [Category.assoc, he_inv_comp, he_hom_comp]⟩
      ⟨by unfold IsOverComplex; simp; exact Category.comp_id _, Category.id_comp _⟩
    exact h1
  have h_ih : e_inv ≫ e_hom = 𝟙 Z_an.space := by
    have h1 := (Z_an.universal Z_an.space Z_an.constants Z_an.analytic
      Z_an.comparison Z_an.overComplex).unique
      ⟨by
        unfold IsOverComplex
        rw [op_comp, Functor.map_comp, ← Category.assoc, he_hom_over]
        exact he_inv_over,
        by rw [Category.assoc, he_hom_comp, he_inv_comp]⟩
      ⟨by unfold IsOverComplex; simp; exact Category.comp_id _, Category.id_comp _⟩
    exact h1
  let e : B.space ≅ OMA.P_mo_127218.closedSpace p i A :=
    { hom := e_hom
      inv := e_inv
      hom_inv_id := h_hi
      inv_hom_id := h_ih }
  have hmap_eq : B.map A i.toLRSHom (by
      exact (Category.assoc (toSpecΓ (CommRingCat.of ℂ)) _ _).trans
        (congrArg (toSpecΓ (CommRingCat.of ℂ) ≫ ·)
          (LocallyRingedSpace.Γ.map_comp p.toLRSHom.op i.toLRSHom.op).symm)) =
      e.hom ≫ OMA.P_mo_127218.ι p i A := by
    have hBmap := (A.universal B.space B.constants B.analytic (B.comparison ≫ i.toLRSHom) (by
      unfold IsOverComplex
      rw [op_comp, Functor.map_comp, ← Category.assoc]
      have hsc : schemeScalars p ≫ LocallyRingedSpace.Γ.map i.toLRSHom.op =
          schemeScalars (i ≫ p) :=
        (Category.assoc (toSpecΓ (CommRingCat.of ℂ)) _ _).trans
          (congrArg (toSpecΓ (CommRingCat.of ℂ) ≫ ·)
            (LocallyRingedSpace.Γ.map_comp p.toLRSHom.op i.toLRSHom.op).symm)
      rw [hsc]
      exact B.overComplex))
    have h1 := hBmap.exists.choose_spec
    have h2 : IsOverComplex B.constants A.constants (e.hom ≫ OMA.P_mo_127218.ι p i A) ∧
        (e.hom ≫ OMA.P_mo_127218.ι p i A) ≫ A.comparison = B.comparison ≫ i.toLRSHom := by
      refine ⟨?_, ?_⟩
      · unfold IsOverComplex
        rw [op_comp, Functor.map_comp, ← Category.assoc]
        exact he_hom_over
      · rw [Category.assoc]
        have hcompZ : Z_an.comparison ≫ i.toLRSHom =
            OMA.P_mo_127218.ι p i A ≫ A.comparison :=
          (OMA.P_mo_127218.closedComparisonLift p i A).2
        rw [← hcompZ]
        change e_hom ≫ Z_an.comparison ≫ i.toLRSHom = _
        rw [← Category.assoc, he_hom_comp]
    exact hBmap.unique h1 h2
  rw [hmap_eq]
  exact OMA.P_mo_127218.analyticImmersion_of_iso_comp e (OMA.P_mo_127218.ι p i A)
    (OMA.P_mo_127218.analyticImmersion_ι p i A)
