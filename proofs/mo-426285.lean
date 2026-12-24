import OMAStatements.S_mo_426285
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Disproof of blow-up universal property at a locally closed center (mo-426285)

We refute `OMA.S_mo_426285.main` using the affine 3-space `X = Spec ℚ[x, y, z]` and the punctured
`z`-axis `Z = {x = y = 0, z ≠ 0} = Spec ℚ[z, z⁻¹] ↪ D(z) ↪ X`, which is a smooth codimension-2
locally closed subscheme of `X`.

Suppose `π : B ⟶ X` satisfies `HasLocallyClosedBlowupUniversalProperty i π`:
1. Every morphism `Spec K ⟶ X` (with `K` a field) supported at the origin `(0, 0, 0)` has empty
   inverse image of `Z`, hence factors uniquely through `π` and maps to a single point `pt₀ ∈ B`.
2. Let `f : Y ⟶ X` be the classical blow-up of `X = 𝔸³_ℚ` along the full `z`-axis `V(x, y)`,
   obtained by gluing `Y₁ = Spec ℚ[x, v, z]` (`y = x v`) and `Y₂ = Spec ℚ[u, y, z]` (`x = u y`)
   along `D(v) ≅ D(u)` (`u = v⁻¹`). Over `f⁻¹(D(z))`, `f⁻¹(Z)` is cut out by the non-zerodivisor
   `x` on `D_{Y₁}(z)` and `y` on `D_{Y₂}(z)`, so `f⁻¹(Z) ⟶ Y` is a locally closed effective
   Cartier divisor. Thus `f` factors as `g ≫ π = f` for some `g : Y ⟶ B`.
3. By (1), `g` sends the entire central fiber `ℙ¹_ℚ × {0}` of the exceptional divisor
   `E ≅ ℙ¹_ℚ × 𝔸¹_ℚ` into any chosen affine open neighborhood `W₀ ⊆ B` of `pt₀`. Choosing a
   sufficiently small nonzero rational `zval ∈ ℚ`, the entire fiber `ℙ¹_ℚ × {zval}` also maps into
   the affine scheme `W₀`. Since `Γ(ℙ¹_ℚ, 𝒪) = ℚ`, the two points `e₁ = ([1 : 0], (0, 0, zval))`
   and `e₂ = ([0 : 1], (0, 0, zval))` have the same composite morphism `e₁ ≫ g = e₂ ≫ g`.
4. Near the common image `b₁ ∈ B` of `e₁` and `e₂` (lying over `(0, 0, zval) ∈ Z`), the hypothesis
   that `π⁻¹(Z) ⟶ B` is a locally closed effective Cartier divisor implies that on an affine open
   `Spec S` containing `b₁` inside `π⁻¹(D(z))`, the ideal `(x, y) S` equals `(s)` for a
   non-zerodivisor `s ∈ S`, yielding `x = a₁ s`, `y = a₂ s`, and `r₁ a₁ + r₂ a₂ = 1` in `S`.
   Evaluating along the lifted coordinate lines `t ↦ (t, 0, zval)` (through `e₁`) and
   `t ↦ (0, t, zval)` (through `e₂`) forces `a₂` and `a₁` both to vanish at `b₁`, giving
   `1 = 0` in `ℚ`.
-/

open AlgebraicGeometry CategoryTheory Limits
open scoped BigOperators

namespace OMA.P_mo_426285

open OMA.S_mo_426285

abbrev R3 : Type := MvPolynomial (Fin 3) ℚ
abbrev R2 : Type := MvPolynomial (Fin 2) ℚ
abbrev R1 : Type := Polynomial ℚ

noncomputable abbrev x3 : R3 := MvPolynomial.X 0
noncomputable abbrev y3 : R3 := MvPolynomial.X 1
noncomputable abbrev z3 : R3 := MvPolynomial.X 2

abbrev Rz : Type := Localization.Away z3
abbrev R1z : Type := Localization.Away (Polynomial.X : R1)

/-- The ring homomorphism `ℚ[x, y, z] →+* ℚ[z]` sending `x, y ↦ 0` and `z ↦ X`. -/
noncomputable def projZ : R3 →+* R1 :=
  MvPolynomial.eval₂Hom Polynomial.C ![0, 0, Polynomial.X]

/-- The ring homomorphism `ℚ[z] →+* ℚ[x, y, z]` sending `X ↦ z`. -/
noncomputable def inclZ : R1 →+* R3 :=
  Polynomial.eval₂RingHom MvPolynomial.C z3

lemma projZ_comp_inclZ : projZ.comp inclZ = RingHom.id R1 := by
  ext <;> simp [projZ, inclZ]

lemma mem_span_xy_sub_inclZ_projZ (p : R3) :
    p - inclZ (projZ p) ∈ Ideal.span ({x3, y3} : Set R3) := by
  let I : Ideal R3 := Ideal.span ({x3, y3} : Set R3)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have h : (Ideal.Quotient.mk I).comp (inclZ.comp projZ) = Ideal.Quotient.mk I := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [projZ, inclZ]
    · intro k
      fin_cases k
      · symm
        change Ideal.Quotient.mk I x3 = Ideal.Quotient.mk I (inclZ (projZ x3))
        have h0 : inclZ (projZ x3) = 0 := by simp [projZ, inclZ, x3]
        rw [h0, map_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Or.inl rfl)
      · symm
        change Ideal.Quotient.mk I y3 = Ideal.Quotient.mk I (inclZ (projZ y3))
        have h0 : inclZ (projZ y3) = 0 := by simp [projZ, inclZ, y3]
        rw [h0, map_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Or.inr rfl)
      · simp [projZ, inclZ, z3]
  exact (RingHom.congr_fun h p).symm

lemma ker_projZ : RingHom.ker projZ = Ideal.span ({x3, y3} : Set R3) := by
  apply le_antisymm
  · intro p hp
    have h := mem_span_xy_sub_inclZ_projZ p
    rw [RingHom.mem_ker] at hp
    rwa [hp, map_zero, sub_zero] at h
  · rw [Ideal.span_le]
    rintro a (rfl | rfl) <;> simp [RingHom.mem_ker, projZ, x3, y3]

/-- The surjective homomorphism `ℚ[x, y, z]_z →+* ℚ[z]_z` cutting out the punctured `z`-axis. -/
noncomputable def phiZ : Rz →+* R1z :=
  IsLocalization.Away.lift z3
    (by
      have h : ((algebraMap R1 R1z).comp projZ) z3 = algebraMap R1 R1z Polynomial.X := by
        simp [projZ, z3]
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit Polynomial.X)

@[simp] lemma phiZ_algebraMap (p : R3) :
    phiZ (algebraMap R3 Rz p) = algebraMap R1 R1z (projZ p) :=
  IsLocalization.Away.lift_eq z3 _ p

/-- The section `ℚ[z]_z →+* ℚ[x, y, z]_z` of `phiZ`. -/
noncomputable def secZ : R1z →+* Rz :=
  IsLocalization.Away.lift (Polynomial.X : R1)
    (by
      have h : ((algebraMap R3 Rz).comp inclZ) Polynomial.X = algebraMap R3 Rz z3 := by
        simp [inclZ]
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit z3)

lemma phiZ_comp_secZ : phiZ.comp secZ = RingHom.id R1z := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : R1))
  ext <;> simp [secZ, inclZ, projZ, z3]

lemma phiZ_surjective : Function.Surjective phiZ :=
  Function.RightInverse.surjective (RingHom.congr_fun phiZ_comp_secZ)

lemma ker_phiZ :
    RingHom.ker phiZ = Ideal.span ({algebraMap R3 Rz x3, algebraMap R3 Rz y3} : Set Rz) := by
  apply le_antisymm
  · intro w hw
    rw [RingHom.mem_ker] at hw
    obtain ⟨⟨p, _, k, rfl⟩, hmul⟩ := IsLocalization.surj (Submonoid.powers z3) w
    dsimp only at hmul
    have hunit : IsUnit (algebraMap R3 Rz (z3 ^ k)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit z3).pow k
    have hp0 : algebraMap R1 R1z (projZ p) = 0 := by
      rw [← phiZ_algebraMap, ← hmul, map_mul, hw, zero_mul]
    have hinj : Function.Injective (algebraMap R1 R1z) :=
      IsLocalization.injective R1z (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero
        Polynomial.X_ne_zero))
    have hp : p ∈ Ideal.span ({x3, y3} : Set R3) := by
      rw [← ker_projZ, RingHom.mem_ker]
      exact hinj (hp0.trans (map_zero _).symm)
    have hpmap : algebraMap R3 Rz p ∈
        Ideal.span ({algebraMap R3 Rz x3, algebraMap R3 Rz y3} : Set Rz) := by
      have := Ideal.mem_map_of_mem (algebraMap R3 Rz) hp
      rwa [Ideal.map_span, Set.image_pair] at this
    obtain ⟨u, hu⟩ := hunit
    have : w = algebraMap R3 Rz p * ↑u⁻¹ := by
      rw [← hmul, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ hpmap
  · rw [Ideal.span_le]
    rintro a (rfl | rfl) <;> simp [RingHom.mem_ker, projZ, x3, y3]

/-- Base scheme `X = 𝔸³_ℚ`, open `US = D(z)`, and locally closed center `iZ : ZS ⟶ XS`. -/
noncomputable abbrev XS : Scheme.{0} := Spec (.of R3)
noncomputable abbrev US : Scheme.{0} := Spec (.of Rz)
noncomputable abbrev ZS : Scheme.{0} := Spec (.of R1z)

noncomputable def jU : US ⟶ XS := Spec.map (CommRingCat.ofHom (algebraMap R3 Rz))
noncomputable def i0 : ZS ⟶ US := Spec.map (CommRingCat.ofHom phiZ)
noncomputable def iZ : ZS ⟶ XS := i0 ≫ jU

instance : IsOpenImmersion jU := IsOpenImmersion.of_isLocalization z3
instance : IsClosedImmersion i0 :=
  IsClosedImmersion.spec_of_surjective _ phiZ_surjective
instance : IsImmersion iZ := by unfold iZ; infer_instance

/-- Pushout square in `CommRingCat`: `R1z` and `A` over `Rz` have pushout `A ⧸ (β x, β y)`. -/
lemma isPushout_phiZ {A : Type} [CommRing A] (β : Rz →+* A) :
    let J : Ideal A := Ideal.span ({β (algebraMap R3 Rz x3), β (algebraMap R3 Rz y3)} : Set A)
    IsPushout (CommRingCat.ofHom phiZ) (CommRingCat.ofHom β)
      (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp (β.comp secZ)))
      (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
  intro J
  have hcomm_hom : ((Ideal.Quotient.mk J).comp (β.comp secZ)).comp phiZ =
      (Ideal.Quotient.mk J).comp β := by
    ext w
    simp only [RingHom.comp_apply]
    have hker : secZ (phiZ w) - w ∈ RingHom.ker phiZ := by
      rw [RingHom.mem_ker, map_sub,
        show phiZ (secZ (phiZ w)) = phiZ w from RingHom.congr_fun phiZ_comp_secZ (phiZ w),
        sub_self]
    rw [ker_phiZ] at hker
    have hJ : β (secZ (phiZ w) - w) ∈ J := by
      have := Ideal.mem_map_of_mem β hker
      rwa [Ideal.map_span, Set.image_pair] at this
    rw [← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hJ
  have hcomm : CommRingCat.ofHom phiZ ≫
      CommRingCat.ofHom ((Ideal.Quotient.mk J).comp (β.comp secZ)) =
      CommRingCat.ofHom β ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) :=
    CommRingCat.hom_ext hcomm_hom
  refine ⟨⟨hcomm⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s m _ hm2 => ?_)⟩⟩
  · refine CommRingCat.ofHom (Ideal.Quotient.lift J s.inr.hom (fun a ha => ?_))
    have hsc : s.inl.hom.comp phiZ = s.inr.hom.comp β :=
      congrArg CommRingCat.Hom.hom s.condition
    have hle : J ≤ RingHom.ker s.inr.hom := by
      rw [Ideal.span_le]
      rintro c (rfl | rfl)
      · have := (RingHom.congr_fun hsc (algebraMap R3 Rz x3)).symm
        simpa [RingHom.mem_ker, projZ, x3] using this
      · have := (RingHom.congr_fun hsc (algebraMap R3 Rz y3)).symm
        simpa [RingHom.mem_ker, projZ, y3] using this
    exact hle ha
  · ext t
    have hsc : s.inl.hom.comp phiZ = s.inr.hom.comp β :=
      congrArg CommRingCat.Hom.hom s.condition
    change s.inr.hom (β (secZ t)) = s.inl.hom t
    have ht := RingHom.congr_fun hsc (secZ t)
    simp only [RingHom.comp_apply] at ht
    rw [← ht, show phiZ (secZ t) = t from RingHom.congr_fun phiZ_comp_secZ t]
  · ext a; rfl
  · apply CommRingCat.hom_ext
    refine RingHom.ext fun q => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact congrArg (fun k => k.hom a) hm2

/-- Corresponding pullback square in `Scheme`. -/
lemma isPullback_i0 {A : Type} [CommRing A] (β : Rz →+* A) :
    let J : Ideal A := Ideal.span ({β (algebraMap R3 Rz x3), β (algebraMap R3 Rz y3)} : Set A)
    IsPullback
      (Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp (β.comp secZ))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
      i0 (Spec.map (CommRingCat.ofHom β)) := by
  intro J
  exact ((isPushout_phiZ β).op.map Scheme.Spec).flip

/-- Pulling back `iZ = i0 ≫ jU` along `h ≫ jU` reduces to pulling back `i0` along `h` since `jU`
is a monomorphism. -/
lemma isPullback_iZ_of_comp_jU {P T : Scheme.{0}} {p1 : P ⟶ ZS} {p2 : P ⟶ T} {h : T ⟶ US}
    (hp : IsPullback p1 p2 i0 h) :
    IsPullback p1 p2 iZ (h ≫ jU) := by
  refine ⟨⟨by simp only [iZ, ← Category.assoc, hp.w]⟩,
    ⟨PullbackCone.IsLimit.mk _
      (fun s => hp.lift s.fst s.snd
        ((cancel_mono jU).mp (by simpa [iZ, Category.assoc] using s.condition)))
      (fun s => hp.lift_fst _ _ _)
      (fun s => hp.lift_snd _ _ _)
      (fun s m hm1 hm2 => hp.hom_ext
        (hm1.trans (hp.lift_fst _ _ _).symm) (hm2.trans (hp.lift_snd _ _ _).symm))⟩⟩

/-- If `pullback iZ f` is empty, then `pullback.snd iZ f` is a locally closed effective Cartier
divisor. -/
lemma isLCECD_of_isEmpty {T : Scheme.{0}} (f : T ⟶ XS) [IsEmpty ↥(pullback iZ f)] :
    IsLocallyClosedEffectiveCartierDivisor (pullback.snd iZ f) := by
  have hsub : Set.range (pullback.snd iZ f) ⊆ Set.range (⊥ : T.Opens).ι := by
    rintro _ ⟨p, rfl⟩; exact (IsEmpty.false p).elim
  let i' : pullback iZ f ⟶ (⊥ : T.Opens).toScheme :=
    IsOpenImmersion.lift (⊥ : T.Opens).ι (pullback.snd iZ f) hsub
  have : IsEmpty ↥(⊥ : T.Opens).toScheme := ⟨fun x => x.2⟩
  have : IsIso i' := isIso_of_isEmpty i'
  exact ⟨⊥, i', IsOpenImmersion.lift_fac _ _ _, inferInstance, fun x => x.2.elim⟩

/-- Any morphism `Spec K ⟶ XS` from a ring `K` that sends `z3` to `0` has empty pullback with
`iZ`, hence satisfies `IsLocallyClosedEffectiveCartierDivisor`. -/
lemma isLCECD_spec_of_map_z_zero {K : Type} [CommRing K] (α : R3 →+* K) (hz : α z3 = 0) :
    IsLocallyClosedEffectiveCartierDivisor
      (pullback.snd iZ (Spec.map (CommRingCat.ofHom α))) := by
  have : IsEmpty ↥(pullback iZ (Spec.map (CommRingCat.ofHom α))) := by
    refine ⟨fun p => ?_⟩
    let qZ : ZS := (pullback.fst iZ (Spec.map (CommRingCat.ofHom α))) p
    let qK : Spec (.of K) := (pullback.snd iZ (Spec.map (CommRingCat.ofHom α))) p
    have heq : iZ qZ = Spec.map (CommRingCat.ofHom α) qK :=
      congrArg (fun k : pullback iZ (Spec.map (CommRingCat.ofHom α)) ⟶ XS => k p)
        pullback.condition
    have h1 : z3 ∉ (iZ qZ).asIdeal := by
      intro hmem
      have hu : IsUnit ((phiZ.comp (algebraMap R3 Rz)) z3) := by
        simpa [projZ, z3] using IsLocalization.Away.algebraMap_isUnit (Polynomial.X : R1)
      have hmem' : (phiZ.comp (algebraMap R3 Rz)) z3 ∈ qZ.asIdeal := by
        have hiz : iZ = Spec.map (CommRingCat.ofHom (phiZ.comp (algebraMap R3 Rz))) := by
          unfold iZ i0 jU
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rw [hiz] at hmem
        exact hmem
      exact qZ.isPrime.ne_top (qZ.asIdeal.eq_top_of_isUnit_mem hmem' hu)
    have h2 : z3 ∈ (Spec.map (CommRingCat.ofHom α) qK).asIdeal := by
      change α z3 ∈ qK.asIdeal
      rw [hz]
      exact qK.asIdeal.zero_mem
    exact h1 (heq.symm ▸ h2)
  exact isLCECD_of_isEmpty _

/-- Kernel of `Spec.map (ofHom q)` on `⊤` equals `RingHom.ker q` under `ΓSpecIso`. -/
lemma ker_spec_map_app_of_isPullback {D W : Scheme.{0}} (iW : D ⟶ W)
    {A : Type} [CommRing A] (ι : Spec (.of A) ⟶ W) [IsOpenImmersion ι]
    (J : Ideal A)
    (p1 : Spec (.of (A ⧸ J)) ⟶ D)
    (hp : IsPullback p1 (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) iW ι) :
    let UA : W.Opens := ι.opensRange
    ∃ e : Γ(W, UA) ≃+* A,
      RingHom.ker (iW.app UA).hom = J.comap e.toRingHom := by
  intro UA
  let isoU : Spec (.of A) ≅ UA.toScheme :=
    IsOpenImmersion.isoOfRangeEq ι UA.ι (Scheme.Opens.range_ι UA).symm
  have hisoU : isoU.hom ≫ UA.ι = ι := IsOpenImmersion.isoOfRangeEq_hom_fac ι UA.ι _
  let qHom : CommRingCat.of A ⟶ CommRingCat.of (A ⧸ J) :=
    CommRingCat.ofHom (Ideal.Quotient.mk J)
  have hpbU : IsPullback (iW ⁻¹ᵁ UA).ι (iW ∣_ UA) iW UA.ι :=
    (isPullback_morphismRestrict iW UA).flip
  let isoD : Spec (.of (A ⧸ J)) ≅ (iW ⁻¹ᵁ UA).toScheme :=
    let g1 := hpbU.lift p1 (Spec.map qHom ≫ isoU.hom) (by rw [Category.assoc, hisoU, hp.w])
    let g2 := hp.lift (iW ⁻¹ᵁ UA).ι ((iW ∣_ UA) ≫ isoU.inv)
      (by rw [hpbU.w, ← hisoU, Category.assoc, Iso.inv_hom_id_assoc])
    have hg12 : g2 ≫ Spec.map qHom = (iW ∣_ UA) ≫ isoU.inv := hp.lift_snd _ _ _
    have hg21 : g1 ≫ (iW ∣_ UA) = Spec.map qHom ≫ isoU.hom := hpbU.lift_snd _ _ _
    { hom := g1
      inv := g2
      hom_inv_id := hp.hom_ext (by simp [g1, g2])
        (by
          show (g1 ≫ g2) ≫ Spec.map qHom = 𝟙 _ ≫ Spec.map qHom
          rw [Category.assoc, hg12, ← Category.assoc, hg21, Category.assoc, Iso.hom_inv_id,
            Category.comp_id, Category.id_comp])
      inv_hom_id := hpbU.hom_ext (by simp [g1, g2])
        (by
          show (g2 ≫ g1) ≫ (iW ∣_ UA) = 𝟙 _ ≫ (iW ∣_ UA)
          rw [Category.assoc, hg21, ← Category.assoc, hg12, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, Category.id_comp]) }
  have hcommD : Spec.map qHom ≫ isoU.hom = isoD.hom ≫ (iW ∣_ UA) :=
    (hpbU.lift_snd _ _ _).symm
  let isoU_top : Γ(UA.toScheme, ⊤) ≅ Γ(Spec (.of A), ⊤) :=
    { hom := isoU.hom.appTop
      inv := isoU.inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop] }
  let isoD_top : Γ((iW ⁻¹ᵁ UA).toScheme, ⊤) ≅ Γ(Spec (.of (A ⧸ J)), ⊤) :=
    { hom := isoD.hom.appTop
      inv := isoD.inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop] }
  let e1 : Γ(W, UA) ≅ CommRingCat.of A :=
    UA.topIso.symm ≪≫ isoU_top ≪≫ Scheme.ΓSpecIso (.of A)
  let e2 : Γ(D, iW ⁻¹ᵁ UA) ≅ CommRingCat.of (A ⧸ J) :=
    (iW ⁻¹ᵁ UA).topIso.symm ≪≫ isoD_top ≪≫ Scheme.ΓSpecIso (.of (A ⧸ J))
  refine ⟨e1.commRingCatIsoToRingEquiv, ?_⟩
  have hnat : iW.app UA ≫ e2.hom = e1.hom ≫ qHom := by
    have h1 : isoU.hom.appTop ≫ (Spec.map qHom).appTop =
        (iW ∣_ UA).appTop ≫ isoD.hom.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hcommD]
    have h2 : (Spec.map qHom).appTop ≫ (Scheme.ΓSpecIso (.of (A ⧸ J))).hom =
        (Scheme.ΓSpecIso (.of A)).hom ≫ qHom :=
      Scheme.ΓSpecIso_naturality qHom
    have h3 : UA.topIso.inv ≫ (iW ∣_ UA).appTop =
        iW.app UA ≫ (iW ⁻¹ᵁ UA).topIso.inv := by
      have hnatU : W.presheaf.map (eqToHom UA.ι_image_top).op ≫ iW.app (UA.ι ''ᵁ ⊤) =
          iW.app UA ≫ D.presheaf.map (eqToHom (congrArg (iW ⁻¹ᵁ ·) UA.ι_image_top)).op :=
        iW.naturality (eqToHom UA.ι_image_top).op
      rw [Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv, morphismRestrict_appTop]
      calc W.presheaf.map (eqToHom UA.ι_image_top).op ≫
            (iW.app (UA.ι ''ᵁ ⊤) ≫ D.presheaf.map (eqToHom _).op)
          = (W.presheaf.map (eqToHom UA.ι_image_top).op ≫ iW.app (UA.ι ''ᵁ ⊤)) ≫
              D.presheaf.map (eqToHom _).op := (Category.assoc _ _ _).symm
        _ = iW.app UA ≫ (D.presheaf.map (eqToHom _).op ≫ D.presheaf.map (eqToHom _).op) := by
            rw [hnatU, Category.assoc]
        _ = iW.app UA ≫ D.presheaf.map (eqToHom _).op := by
            rw [← Functor.map_comp, ← op_comp, eqToHom_trans]
    have he2 : e2.hom = (iW ⁻¹ᵁ UA).topIso.inv ≫ isoD.hom.appTop ≫
        (Scheme.ΓSpecIso (.of (A ⧸ J))).hom := rfl
    have he1 : e1.hom = UA.topIso.inv ≫ isoU.hom.appTop ≫
        (Scheme.ΓSpecIso (.of A)).hom := rfl
    rw [he1, he2, ← Category.assoc (iW.app UA), ← h3, Category.assoc,
      ← Category.assoc (iW ∣_ UA).appTop, ← h1, Category.assoc, Category.assoc, h2]
    simp only [Category.assoc]
  ext s
  have hinj : Function.Injective e2.hom.hom :=
    e2.commRingCatIsoToRingEquiv.injective
  simp only [RingHom.mem_ker, Ideal.mem_comap]
  have hs : e2.hom.hom ((iW.app UA).hom s) = Ideal.Quotient.mk J (e1.hom.hom s) :=
    congrArg (fun k => k.hom s) hnat
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change (iW.app UA).hom s = 0 ↔ Ideal.Quotient.mk J (e1.hom.hom s) = 0
  rw [← hs]
  exact ⟨fun h => by rw [h, map_zero], fun h => hinj (h.trans (map_zero _).symm)⟩

/-- Helper to glue two schemes `U₀, U₁` along a common open `V₀₁` with `j₀ : V₀₁ ⟶ U₀` and
`j₁ : V₀₁ ⟶ U₁` both open immersions. -/
noncomputable def twoChartGlueData (U0 U1 V01 : Scheme.{0})
    (j0 : V01 ⟶ U0) (j1 : V01 ⟶ U1) [IsOpenImmersion j0] [IsOpenImmersion j1] :
    Scheme.GlueData.{0} where
  J := Bool
  U b := Bool.rec U0 U1 b
  V p := match p with
    | (false, false) => U0
    | (true, true) => U1
    | (false, true) => V01
    | (true, false) => V01
  f b1 b2 := match b1, b2 with
    | false, false => 𝟙 U0
    | true, true => 𝟙 U1
    | false, true => j0
    | true, false => j1
  f_mono b1 b2 := by cases b1 <;> cases b2 <;> dsimp <;> infer_instance
  f_hasPullback b1 b2 b3 := by cases b1 <;> cases b2 <;> cases b3 <;> infer_instance
  f_id b := by cases b <;> dsimp <;> infer_instance
  t b1 b2 := match b1, b2 with
    | false, false => 𝟙 U0
    | true, true => 𝟙 U1
    | false, true => 𝟙 V01
    | true, false => 𝟙 V01
  t_id b := by cases b <;> rfl
  t' b1 b2 b3 := match b1, b2, b3 with
    | false, false, false => 𝟙 _
    | true, true, true => 𝟙 _
    | false, false, true =>
        pullback.lift (pullback.snd (𝟙 U0) j0) (pullback.fst (𝟙 U0) j0)
          (by simpa using (pullback.condition (f := 𝟙 U0) (g := j0)).symm)
    | true, true, false =>
        pullback.lift (pullback.snd (𝟙 U1) j1) (pullback.fst (𝟙 U1) j1)
          (by simpa using (pullback.condition (f := 𝟙 U1) (g := j1)).symm)
    | false, true, false =>
        pullback.lift (pullback.fst j0 (𝟙 U0)) (pullback.fst j0 (𝟙 U0)) (by simp)
    | true, false, true =>
        pullback.lift (pullback.fst j1 (𝟙 U1)) (pullback.fst j1 (𝟙 U1)) (by simp)
    | false, true, true =>
        pullback.lift (pullback.fst j0 j0 ≫ j1) (pullback.fst j0 j0) (by simp)
    | true, false, false =>
        pullback.lift (pullback.fst j1 j1 ≫ j0) (pullback.fst j1 j1) (by simp)
  t_fac b1 b2 b3 := by
    cases b1 <;> cases b2 <;> cases b3 <;> dsimp
    · simpa using (pullback.condition (f := 𝟙 U0) (g := 𝟙 U0)).symm
    · exact pullback.lift_snd _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
    · exact pullback.lift_snd _ _ _
    · simpa using (pullback.condition (f := 𝟙 U1) (g := 𝟙 U1)).symm
  cocycle b1 b2 b3 := by
    cases b1 <;> cases b2 <;> cases b3 <;> dsimp
    · simp
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.id_comp, Category.assoc, Category.assoc, pullback.lift_fst,
          ← Category.assoc _ (pullback.fst j1 j1), pullback.lift_fst,
          ← Category.assoc, pullback.lift_fst]
        exact (pullback.condition (f := 𝟙 U0) (g := j0)).symm.trans (Category.comp_id _)
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
    · refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
      · simp only [Category.id_comp, Category.assoc, pullback.lift_fst, pullback.lift_snd]
        rw [← Category.assoc, pullback.lift_fst]
        exact (pullback.condition (f := j0) (g := 𝟙 U0)).trans (Category.comp_id _)
    · refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
      · apply (cancel_mono j0).mp
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        exact pullback.condition (f := j0) (g := j0)
    · refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
      · apply (cancel_mono j1).mp
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        exact pullback.condition (f := j1) (g := j1)
    · refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
      · simp only [Category.id_comp, Category.assoc, pullback.lift_fst, pullback.lift_snd]
        rw [← Category.assoc, pullback.lift_fst]
        exact (pullback.condition (f := j1) (g := 𝟙 U1)).trans (Category.comp_id _)
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.id_comp, Category.assoc, Category.assoc, pullback.lift_fst,
          ← Category.assoc _ (pullback.fst j0 j0), pullback.lift_fst,
          ← Category.assoc, pullback.lift_fst]
        exact (pullback.condition (f := 𝟙 U1) (g := j1)).symm.trans (Category.comp_id _)
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
    · simp
  f_open b1 b2 := by cases b1 <;> cases b2 <;> dsimp <;> infer_instance

lemma twoChartGlueData_glue_cond {U0 U1 V01 : Scheme.{0}}
    (j0 : V01 ⟶ U0) (j1 : V01 ⟶ U1) [IsOpenImmersion j0] [IsOpenImmersion j1] :
    let D := twoChartGlueData U0 U1 V01 j0 j1
    j0 ≫ D.ι false = j1 ≫ D.ι true := by
  intro D
  have hgc := (D.glue_condition false true).symm
  change j0 ≫ D.ι false = 𝟙 V01 ≫ j1 ≫ D.ι true at hgc
  exact hgc.trans (Category.id_comp _)

noncomputable def twoChartDesc {U0 U1 V01 T : Scheme.{0}}
    (j0 : V01 ⟶ U0) (j1 : V01 ⟶ U1) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (f0 : U0 ⟶ T) (f1 : U1 ⟶ T) (h : j0 ≫ f0 = j1 ≫ f1) :
    (twoChartGlueData U0 U1 V01 j0 j1).glued ⟶ T :=
  Multicoequalizer.desc (twoChartGlueData U0 U1 V01 j0 j1).diagram T
    (fun b => Bool.rec f0 f1 b) (by
      rintro ⟨b1, b2⟩
      cases b1 <;> cases b2
      · show 𝟙 U0 ≫ f0 = 𝟙 U0 ≫ 𝟙 U0 ≫ f0; exact (Category.id_comp _).symm
      · show j0 ≫ f0 = 𝟙 V01 ≫ j1 ≫ f1; exact h.trans (Category.id_comp _).symm
      · show j1 ≫ f1 = 𝟙 V01 ≫ j0 ≫ f0; exact h.symm.trans (Category.id_comp _).symm
      · show 𝟙 U1 ≫ f1 = 𝟙 U1 ≫ 𝟙 U1 ≫ f1; exact (Category.id_comp _).symm)

@[simp] lemma twoChartDesc_false {U0 U1 V01 T : Scheme.{0}}
    (j0 : V01 ⟶ U0) (j1 : V01 ⟶ U1) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (f0 : U0 ⟶ T) (f1 : U1 ⟶ T) (_h : j0 ≫ f0 = j1 ≫ f1) :
    (twoChartGlueData U0 U1 V01 j0 j1).ι false ≫ twoChartDesc j0 j1 f0 f1 _h = f0 :=
  Multicoequalizer.π_desc (twoChartGlueData U0 U1 V01 j0 j1).diagram T _ _ false

@[simp] lemma twoChartDesc_true {U0 U1 V01 T : Scheme.{0}}
    (j0 : V01 ⟶ U0) (j1 : V01 ⟶ U1) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (f0 : U0 ⟶ T) (f1 : U1 ⟶ T) (_h : j0 ≫ f0 = j1 ≫ f1) :
    (twoChartGlueData U0 U1 V01 j0 j1).ι true ≫ twoChartDesc j0 j1 f0 f1 _h = f1 :=
  Multicoequalizer.π_desc (twoChartGlueData U0 U1 V01 j0 j1).diagram T _ _ true

/-- Construction of the blow-up `fY : YS ⟶ XS` of `𝔸³_ℚ` along the full `z`-axis `V(x, y)`. -/
noncomputable def phi1 : R3 →+* R3 := MvPolynomial.eval₂Hom MvPolynomial.C ![x3, x3 * y3, z3]
noncomputable def phi2 : R3 →+* R3 := MvPolynomial.eval₂Hom MvPolynomial.C ![x3 * y3, y3, z3]

abbrev R12 : Type := Localization.Away y3
abbrev R21 : Type := Localization.Away x3

noncomputable def invY : R12 := ↑(IsLocalization.Away.algebraMap_isUnit (S := R12) y3).unit⁻¹
noncomputable def invX : R21 := ↑(IsLocalization.Away.algebraMap_isUnit (S := R21) x3).unit⁻¹

lemma mul_invY : algebraMap R3 R12 y3 * invY = 1 :=
  (IsLocalization.Away.algebraMap_isUnit (S := R12) y3).unit.val_inv

lemma mul_invX : algebraMap R3 R21 x3 * invX = 1 :=
  (IsLocalization.Away.algebraMap_isUnit (S := R21) x3).unit.val_inv

noncomputable def psi21Base : R3 →+* R12 :=
  MvPolynomial.eval₂Hom ((algebraMap R3 R12).comp MvPolynomial.C)
    ![invY, algebraMap R3 R12 (x3 * y3), algebraMap R3 R12 z3]

noncomputable def psi12Base : R3 →+* R21 :=
  MvPolynomial.eval₂Hom ((algebraMap R3 R21).comp MvPolynomial.C)
    ![algebraMap R3 R21 (x3 * y3), invX, algebraMap R3 R21 z3]

noncomputable def psi21 : R21 →+* R12 :=
  IsLocalization.Away.lift x3 (by
    have : psi21Base x3 = invY := by simp [psi21Base, x3]
    rw [this]
    exact (IsLocalization.Away.algebraMap_isUnit (S := R12) y3).unit⁻¹.isUnit)

noncomputable def psi12 : R12 →+* R21 :=
  IsLocalization.Away.lift y3 (by
    have : psi12Base y3 = invX := by simp [psi12Base, y3]
    rw [this]
    exact (IsLocalization.Away.algebraMap_isUnit (S := R21) x3).unit⁻¹.isUnit)

lemma psi12_comp_psi21 : psi12.comp psi21 = RingHom.id R21 := by
  apply IsLocalization.ringHom_ext (Submonoid.powers x3)
  apply MvPolynomial.ringHom_ext
  · intro q; simp [psi21, psi12, psi21Base, psi12Base]
  · intro k
    simp only [RingHom.comp_apply, RingHom.id_apply, psi21, IsLocalization.Away.lift_eq]
    fin_cases k
    · have h1 : psi21Base x3 = invY := by simp [psi21Base, x3]
      have h2 : psi12 (algebraMap R3 R12 y3) = invX := by
        change IsLocalization.Away.lift y3 _ (algebraMap R3 R12 y3) = invX
        rw [IsLocalization.Away.lift_eq]; simp [psi12Base, y3]
      have h : invX * psi12 invY = 1 := by
        rw [← h2, ← map_mul, mul_invY, map_one]
      change psi12 (psi21Base x3) = algebraMap R3 R21 x3
      rw [h1, ← one_mul (psi12 invY), ← mul_invX, mul_assoc, h, mul_one]
    · have h1 : psi21Base y3 = algebraMap R3 R12 x3 * algebraMap R3 R12 y3 := by
        simp [psi21Base, y3]
      have h2 : psi12 (algebraMap R3 R12 x3) = algebraMap R3 R21 x3 * algebraMap R3 R21 y3 := by
        change IsLocalization.Away.lift y3 _ (algebraMap R3 R12 x3) = _
        rw [IsLocalization.Away.lift_eq]; simp [psi12Base, x3]
      have h3 : psi12 (algebraMap R3 R12 y3) = invX := by
        change IsLocalization.Away.lift y3 _ (algebraMap R3 R12 y3) = invX
        rw [IsLocalization.Away.lift_eq]; simp [psi12Base, y3]
      change psi12 (psi21Base y3) = algebraMap R3 R21 y3
      rw [h1, map_mul, h2, h3, mul_right_comm, mul_invX, one_mul]
    · simp [psi21Base, psi12, psi12Base, z3]

lemma psi21_comp_psi12 : psi21.comp psi12 = RingHom.id R12 := by
  apply IsLocalization.ringHom_ext (Submonoid.powers y3)
  apply MvPolynomial.ringHom_ext
  · intro q; simp [psi21, psi12, psi21Base, psi12Base]
  · intro k
    simp only [RingHom.comp_apply, RingHom.id_apply, psi12, IsLocalization.Away.lift_eq]
    fin_cases k
    · have h1 : psi12Base x3 = algebraMap R3 R21 x3 * algebraMap R3 R21 y3 := by
        simp [psi12Base, x3]
      have h2 : psi21 (algebraMap R3 R21 x3) = invY := by
        change IsLocalization.Away.lift x3 _ (algebraMap R3 R21 x3) = invY
        rw [IsLocalization.Away.lift_eq]; simp [psi21Base, x3]
      have h3 : psi21 (algebraMap R3 R21 y3) = algebraMap R3 R12 x3 * algebraMap R3 R12 y3 := by
        change IsLocalization.Away.lift x3 _ (algebraMap R3 R21 y3) = _
        rw [IsLocalization.Away.lift_eq]; simp [psi21Base, y3]
      change psi21 (psi12Base x3) = algebraMap R3 R12 x3
      rw [h1, map_mul, h2, h3, mul_left_comm, mul_comm invY, mul_invY, mul_one]
    · have h1 : psi12Base y3 = invX := by simp [psi12Base, y3]
      have h2 : psi21 (algebraMap R3 R21 x3) = invY := by
        change IsLocalization.Away.lift x3 _ (algebraMap R3 R21 x3) = invY
        rw [IsLocalization.Away.lift_eq]; simp [psi21Base, x3]
      have h : invY * psi21 invX = 1 := by
        rw [← h2, ← map_mul, mul_invX, map_one]
      change psi21 (psi12Base y3) = algebraMap R3 R12 y3
      rw [h1, ← one_mul (psi21 invX), ← mul_invY, mul_assoc, h, mul_one]
    · simp [psi21Base, psi12Base, psi21, z3]

noncomputable def j0Y : Spec (.of R12) ⟶ XS :=
  Spec.map (CommRingCat.ofHom (algebraMap R3 R12))

noncomputable def j1Y : Spec (.of R12) ⟶ XS :=
  Spec.map (CommRingCat.ofHom psi21) ≫ Spec.map (CommRingCat.ofHom (algebraMap R3 R21))

instance : IsOpenImmersion j0Y := IsOpenImmersion.of_isLocalization y3

instance : IsIso (Spec.map (CommRingCat.ofHom psi21)) :=
  ⟨Spec.map (CommRingCat.ofHom psi12),
    by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, psi21_comp_psi12]; simp,
    by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, psi12_comp_psi21]; simp⟩

instance : IsOpenImmersion j1Y :=
  MorphismProperty.comp_mem IsOpenImmersion (Spec.map (CommRingCat.ofHom psi21))
    (Spec.map (CommRingCat.ofHom (algebraMap R3 R21)))
    inferInstance (IsOpenImmersion.of_isLocalization x3)

noncomputable def blowupGD : Scheme.GlueData.{0} := twoChartGlueData XS XS (Spec (.of R12)) j0Y j1Y
noncomputable def YS : Scheme.{0} := blowupGD.glued
noncomputable def inlY : XS ⟶ YS := blowupGD.ι false
noncomputable def inrY : XS ⟶ YS := blowupGD.ι true

instance : IsOpenImmersion inlY := blowupGD.ι_isOpenImmersion false
instance : IsOpenImmersion inrY := blowupGD.ι_isOpenImmersion true

lemma j0Y_inlY : j0Y ≫ inlY = j1Y ≫ inrY := twoChartGlueData_glue_cond j0Y j1Y

lemma blowup_comm :
    j0Y ≫ Spec.map (CommRingCat.ofHom phi1) = j1Y ≫ Spec.map (CommRingCat.ofHom phi2) := by
  unfold j0Y j1Y
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro q; simp [phi1, phi2, psi21, psi21Base]
  · intro k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, RingHom.comp_apply, phi1, phi2, x3, y3,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
        map_mul, psi21, IsLocalization.Away.lift_eq, psi21Base]
      change algebraMap R3 R12 x3 = invY * (algebraMap R3 R12 x3 * algebraMap R3 R12 y3)
      rw [mul_left_comm, mul_comm invY, mul_invY, mul_one]
    · simp [phi1, phi2, psi21, psi21Base, x3, y3]
    · simp [phi1, phi2, psi21, psi21Base, z3]

noncomputable def fY : YS ⟶ XS :=
  twoChartDesc j0Y j1Y (Spec.map (CommRingCat.ofHom phi1)) (Spec.map (CommRingCat.ofHom phi2))
    blowup_comm

@[simp] lemma inlY_fY : inlY ≫ fY = Spec.map (CommRingCat.ofHom phi1) :=
  twoChartDesc_false _ _ _ _ _

@[simp] lemma inrY_fY : inrY ≫ fY = Spec.map (CommRingCat.ofHom phi2) :=
  twoChartDesc_true _ _ _ _ _

noncomputable def phiLoc (φ : R3 →+* R3) (hφ : φ z3 = z3) : Rz →+* Rz :=
  IsLocalization.Away.lift (g := (algebraMap R3 Rz).comp φ) z3 (by
    rw [RingHom.comp_apply, hφ]
    exact IsLocalization.Away.algebraMap_isUnit z3)

@[simp] lemma phiLoc_algebraMap (φ : R3 →+* R3) (hφ : φ z3 = z3) (p : R3) :
    phiLoc φ hφ (algebraMap R3 Rz p) = algebraMap R3 Rz (φ p) :=
  IsLocalization.Away.lift_eq (g := (algebraMap R3 Rz).comp φ) z3 _ p

lemma phiLoc_span (b : Bool) :
    let φ : R3 →+* R3 := Bool.rec phi1 phi2 b
    let hφ : φ z3 = z3 := by cases b <;> simp [φ, phi1, phi2, z3]
    let r : R3 := Bool.rec x3 y3 b
    let β : Rz →+* Rz := phiLoc φ hφ
    Ideal.span ({β (algebraMap R3 Rz x3), β (algebraMap R3 Rz y3)} : Set Rz) =
      Ideal.span ({algebraMap R3 Rz r} : Set Rz) ∧
      algebraMap R3 Rz r ∈ nonZeroDivisors Rz := by
  have hinj : Function.Injective (algebraMap R3 Rz) :=
    IsLocalization.injective Rz (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 2)))
  cases b <;> dsimp
  · refine ⟨le_antisymm ?_ ?_, mem_nonZeroDivisors_of_ne_zero fun h =>
      MvPolynomial.X_ne_zero 0 (hinj (h.trans (map_zero _).symm))⟩
    · rw [Ideal.span_le]
      rintro a (rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr ⟨1, by simp [phi1, x3]⟩
      · exact Ideal.mem_span_singleton.mpr ⟨algebraMap R3 Rz y3, by simp [phi1, y3]⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      refine Set.mem_of_eq_of_mem ?_ (Ideal.subset_span (Or.inl rfl))
      simp [phi1, x3]
  · refine ⟨le_antisymm ?_ ?_, mem_nonZeroDivisors_of_ne_zero fun h =>
      MvPolynomial.X_ne_zero 1 (hinj (h.trans (map_zero _).symm))⟩
    · rw [Ideal.span_le]
      rintro a (rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr ⟨algebraMap R3 Rz x3, by simp [phi2, x3, mul_comm]⟩
      · exact Ideal.mem_span_singleton.mpr ⟨1, by simp [phi2, y3]⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      refine Set.mem_of_eq_of_mem ?_ (Ideal.subset_span (Or.inr rfl))
      simp [phi2, y3]

/-- Helper verifying the local Cartier divisor condition on a single chart of `YS`. -/
lemma isLCECD_fY_chart (fW : (fY ⁻¹ᵁ jU.opensRange).toScheme ⟶ US)
    (hfW : fW ≫ jU = (fY ⁻¹ᵁ jU.opensRange).ι ≫ fY)
    (iY : pullback iZ fY ⟶ (fY ⁻¹ᵁ jU.opensRange).toScheme)
    (hpb_iY : IsPullback (pullback.fst iZ fY) iY i0 fW)
    (b : Bool) (ιb : XS ⟶ YS) [IsOpenImmersion ιb]
    (hιb_f : ιb ≫ fY = Spec.map (CommRingCat.ofHom (Bool.rec phi1 phi2 b)))
    (w : (fY ⁻¹ᵁ jU.opensRange).toScheme) (y : PrimeSpectrum R3) (hy : ιb y = w.1) :
    let WY : YS.Opens := fY ⁻¹ᵁ jU.opensRange
    ∃ U : WY.toScheme.affineOpens, w ∈ (U : WY.toScheme.Opens) ∧
      ∃ r ∈ nonZeroDivisors Γ(WY.toScheme, (U : WY.toScheme.Opens)),
        RingHom.ker (iY.app (U : WY.toScheme.Opens)).hom = Ideal.span {r} := by
  intro WY
  let φ : R3 →+* R3 := Bool.rec phi1 phi2 b
  have hφz : φ z3 = z3 := by cases b <;> simp [φ, phi1, phi2, z3]
  let r : R3 := Bool.rec x3 y3 b
  let β : Rz →+* Rz := phiLoc φ hφz
  have hcommβ : jU ≫ ιb ≫ fY = Spec.map (CommRingCat.ofHom β) ≫ jU := by
    rw [hιb_f]
    unfold jU
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply MvPolynomial.ringHom_ext
    · intro q; simp [β, φ]
    · intro k; simp [β, φ]
  have hchart_sub : Set.range (jU ≫ ιb) ⊆ Set.range WY.ι := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    show fY ((jU ≫ ιb) u) ∈ Set.range jU
    have hmem : (jU ≫ ιb ≫ fY) u ∈ Set.range jU := by
      rw [hcommβ]; exact ⟨Spec.map (CommRingCat.ofHom β) u, rfl⟩
    exact hmem
  let ιW : US ⟶ WY.toScheme := IsOpenImmersion.lift WY.ι (jU ≫ ιb) hchart_sub
  have hιW : ιW ≫ WY.ι = jU ≫ ιb := IsOpenImmersion.lift_fac _ _ _
  have hιW_open : IsOpenImmersion ιW := by
    have : IsOpenImmersion (ιW ≫ WY.ι) := by rw [hιW]; infer_instance
    exact IsOpenImmersion.of_comp ιW WY.ι
  have hw_mem : w ∈ ιW.opensRange := by
    have hy_in : fY (ιb y) ∈ Set.range jU := by
      rw [hy]; exact w.2
    obtain ⟨u0, hu0⟩ := hy_in
    have hz_not : z3 ∉ y.asIdeal := by
      have hfy : (Spec.map (CommRingCat.ofHom φ)) y = jU u0 := by
        have : (Spec.map (CommRingCat.ofHom φ)) y = fY (ιb y) := by rw [← hιb_f]; rfl
        rw [this, hu0]
      intro hmem
      have hmem2 : z3 ∈ (jU u0).asIdeal := by
        rw [← hfy]; change φ z3 ∈ y.asIdeal; rwa [hφz]
      exact u0.isPrime.ne_top
        (u0.asIdeal.eq_top_of_isUnit_mem hmem2 (IsLocalization.Away.algebraMap_isUnit z3))
    have hy_range : y ∈ Set.range jU := by
      rw [show Set.range jU = (PrimeSpectrum.basicOpen z3 : Set (PrimeSpectrum R3)) from
        PrimeSpectrum.localization_away_comap_range Rz z3]
      exact hz_not
    obtain ⟨u, rfl⟩ := hy_range
    refine ⟨u, Subtype.ext ?_⟩
    change (ιW ≫ WY.ι) u = w.1
    rw [hιW]; exact hy
  have hιW_fW : ιW ≫ fW = Spec.map (CommRingCat.ofHom β) := by
    apply (cancel_mono jU).mp
    calc (ιW ≫ fW) ≫ jU = ιW ≫ (fW ≫ jU) := Category.assoc _ _ _
      _ = (ιW ≫ WY.ι) ≫ fY := by rw [hfW, Category.assoc]
      _ = jU ≫ ιb ≫ fY := by rw [hιW, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom β) ≫ jU := hcommβ
  let J : Ideal Rz := Ideal.span ({β (algebraMap R3 Rz x3), β (algebraMap R3 Rz y3)} : Set Rz)
  let q1 : Spec (.of (Rz ⧸ J)) ⟶ ZS :=
    Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp (β.comp secZ)))
  let q2 : Spec (.of (Rz ⧸ J)) ⟶ US := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hpb_chart : IsPullback q1 q2 i0 (ιW ≫ fW) := by
    rw [hιW_fW]; exact isPullback_i0 β
  let p1 : Spec (.of (Rz ⧸ J)) ⟶ pullback iZ fY :=
    hpb_iY.lift q1 (q2 ≫ ιW) (by rw [Category.assoc, hpb_chart.w])
  have hp1_fst : p1 ≫ pullback.fst iZ fY = q1 := hpb_iY.lift_fst _ _ _
  have hp1_snd : p1 ≫ iY = q2 ≫ ιW := hpb_iY.lift_snd _ _ _
  have hpb_local : IsPullback p1 q2 iY ιW :=
    IsPullback.of_right (by rwa [hp1_fst]) hp1_snd hpb_iY
  obtain ⟨e, hker⟩ := @ker_spec_map_app_of_isPullback _ _ iY _ _ ιW hιW_open J p1 hpb_local
  obtain ⟨hJeq, hr_nzd⟩ := phiLoc_span b
  have hJeq' : J = Ideal.span ({algebraMap R3 Rz r} : Set Rz) := hJeq
  refine ⟨⟨ιW.opensRange, isAffineOpen_opensRange ιW⟩, hw_mem,
    e.symm (algebraMap R3 Rz r), ?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    apply e.injective
    rw [map_zero]
    exact mem_nonZeroDivisors_iff_right.mp hr_nzd (e a) (by
      rw [← e.apply_symm_apply (algebraMap R3 Rz r), ← map_mul, ha, map_zero])
  · dsimp only
    rw [hker, hJeq']
    ext a
    simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨e.symm c, e.injective (by simpa [map_mul] using hc)⟩,
      fun ⟨c, hc⟩ => ⟨e c, by simpa [map_mul] using congrArg e hc⟩⟩

/-- `fY⁻¹(ZS) ⟶ YS` is a locally closed effective Cartier divisor. -/
lemma isLCECD_fY : IsLocallyClosedEffectiveCartierDivisor (pullback.snd iZ fY) := by
  let WY : YS.Opens := fY ⁻¹ᵁ jU.opensRange
  have hsubW : Set.range (WY.ι ≫ fY) ⊆ Set.range jU := by
    rintro _ ⟨w, rfl⟩; exact w.2
  let fW : WY.toScheme ⟶ US := IsOpenImmersion.lift jU (WY.ι ≫ fY) hsubW
  have hfW : fW ≫ jU = WY.ι ≫ fY := IsOpenImmersion.lift_fac jU (WY.ι ≫ fY) hsubW
  have hsubD : Set.range (pullback.snd iZ fY) ⊆ Set.range WY.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hp : fY ((pullback.snd iZ fY) p) = iZ ((pullback.fst iZ fY) p) :=
      congrArg (fun k : pullback iZ fY ⟶ XS => k p) pullback.condition.symm
    change fY ((pullback.snd iZ fY) p) ∈ Set.range jU
    rw [hp]
    exact ⟨i0 ((pullback.fst iZ fY) p), rfl⟩
  let iY : pullback iZ fY ⟶ WY.toScheme := IsOpenImmersion.lift WY.ι (pullback.snd iZ fY) hsubD
  have hiY : iY ≫ WY.ι = pullback.snd iZ fY := IsOpenImmersion.lift_fac _ _ _
  have hpb_iY : IsPullback (pullback.fst iZ fY) iY i0 fW := by
    have hcomm : pullback.fst iZ fY ≫ i0 = iY ≫ fW := by
      rw [← cancel_mono jU, Category.assoc, Category.assoc, hfW, ← Category.assoc iY, hiY]
      exact pullback.condition
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s =>
      pullback.lift s.fst (s.snd ≫ WY.ι) (by
        rw [Category.assoc, ← hfW, ← Category.assoc, ← s.condition, Category.assoc]; rfl))
      (fun s => pullback.lift_fst _ _ _)
      (fun s => (cancel_mono WY.ι).mp (by rw [Category.assoc, hiY, pullback.lift_snd]))
      (fun s m hm1 hm2 => pullback.hom_ext (hm1.trans (pullback.lift_fst _ _ _).symm)
        (by rw [pullback.lift_snd, ← hm2, Category.assoc, hiY]))⟩⟩
  have : IsClosedImmersion iY := by
    let isoP := hpb_iY.isoPullback
    have hfac : iY = isoP.hom ≫ pullback.snd i0 fW := (hpb_iY.isoPullback_hom_snd).symm
    rw [hfac]
    infer_instance
  refine ⟨WY, iY, hiY, inferInstance, fun w => ?_⟩
  obtain ⟨b, y, hy⟩ := blowupGD.ι_jointly_surjective w.1
  cases b
  · exact isLCECD_fY_chart fW hfW iY hpb_iY false inlY inlY_fY w y hy
  · exact isLCECD_fY_chart fW hfW iY hpb_iY true inrY inrY_fY w y hy

/-- Archimedean bound on `1 + zval * P(α, zval)` for `‖α‖ ≤ 1`. -/
lemma eval_one_add_z_mul_ne_zero (P : R2) (zval : ℚ) (hz0 : 0 ≤ zval) (hz1 : zval ≤ 1)
    (hbound : zval * (∑ m ∈ P.support, |P.coeff m|) < 1)
    (α : ℂ) (hα : ‖α‖ ≤ 1) :
    (1 : ℂ) + (zval : ℂ) * MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![α, (zval : ℂ)] P ≠ 0 := by
  have hzr0 : (0 : ℝ) ≤ (zval : ℝ) := by exact_mod_cast hz0
  have hzv : ‖(zval : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_ratCast, abs_of_nonneg hzr0]
    exact_mod_cast hz1
  have hsum : ‖(zval : ℂ) * MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![α, (zval : ℂ)] P‖ < 1 := by
    rw [norm_mul, Complex.norm_ratCast, abs_of_nonneg hzr0, MvPolynomial.eval₂_eq']
    have hle : ‖∑ m ∈ P.support, (algebraMap ℚ ℂ) (P.coeff m) *
        ∏ j : Fin 2, (![α, (zval : ℂ)] j) ^ m j‖ ≤
        ∑ m ∈ P.support, ((|P.coeff m| : ℚ) : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul, norm_prod]
      have hprod : ∏ j : Fin 2, ‖(![α, (zval : ℂ)] j) ^ m j‖ ≤ 1 := by
        refine Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => ?_)
        rw [norm_pow]
        fin_cases j
        · exact pow_le_one₀ (norm_nonneg _) hα
        · exact pow_le_one₀ (norm_nonneg _) hzv
      have hc : ‖(algebraMap ℚ ℂ) (P.coeff m)‖ = ((|P.coeff m| : ℚ) : ℝ) := by
        simp [Rat.cast_abs, Complex.norm_ratCast]
      rw [hc]
      exact mul_le_of_le_one_right (by positivity) hprod
    have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ zval by exact_mod_cast hz0)
    refine hmul.trans_lt ?_
    exact_mod_cast hbound
  intro heq
  have : ‖(zval : ℂ) * MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![α, (zval : ℂ)] P‖ = 1 := by
    have h2 : (zval : ℂ) * MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![α, (zval : ℂ)] P = -1 :=
      eq_neg_of_add_eq_zero_right heq
    rw [h2, norm_neg, norm_one]
  linarith

/-- Two complex polynomials without a common root are coprime. -/
lemma isCoprime_complex_of_no_common_root (p q : Polynomial ℂ)
    (h : ∀ α : ℂ, p.eval α ≠ 0 ∨ q.eval α ≠ 0) : IsCoprime p q := by
  refine EuclideanDomain.isCoprime_of_dvd
    (fun ⟨hp, hq⟩ => (h 0).elim (by simp [hp]) (by simp [hq])) ?_
  intro g hg_nu _ hgp hgq
  have hdeg : g.degree ≠ 0 := fun hd => hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root g hdeg
  have hp0 : p.eval α = 0 := by
    obtain ⟨c, rfl⟩ := hgp; simp [Polynomial.IsRoot.def.mp hα]
  have hq0 : q.eval α = 0 := by
    obtain ⟨c, rfl⟩ := hgq; simp [Polynomial.IsRoot.def.mp hα]
  exact (h α).elim (fun f => f hp0) (fun f => f hq0)

/-- Reversed polynomial `∑_{m ≤ d} b_m X^{d - m}` with `d = b.natDegree`. -/
noncomputable def revPoly (b : R1) : R1 :=
  ∑ m ∈ Finset.range (b.natDegree + 1), Polynomial.C (b.coeff m) * Polynomial.X ^ (b.natDegree - m)

lemma revPoly_mul_eq (b : R1) (invT : R1z)
    (hinvT : algebraMap R1 R1z Polynomial.X * invT = 1) :
    algebraMap R1 R1z (revPoly b) =
      algebraMap R1 R1z Polynomial.X ^ b.natDegree *
        Polynomial.eval₂ ((algebraMap R1 R1z).comp Polynomial.C) invT b := by
  rw [revPoly, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hle : m ≤ b.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [RingHom.comp_apply, map_mul, map_pow]
  have hpow : algebraMap R1 R1z Polynomial.X ^ b.natDegree * invT ^ m =
      algebraMap R1 R1z Polynomial.X ^ (b.natDegree - m) := by
    have hd : b.natDegree = (b.natDegree - m) + m := (Nat.sub_add_cancel hle).symm
    conv_lhs => rw [hd, pow_add, mul_assoc, ← mul_pow, hinvT, one_pow, mul_one]
  rw [mul_left_comm, hpow]

/-- Two rational polynomials `q1, q2` with `q1(α) ≠ 0` for `‖α‖ ≤ 1` and `q2(β) ≠ 0` for
`‖β‖ ≤ 1` satisfy `IsCoprime q1 X` and `IsCoprime q1 (revPoly q2)`. -/
lemma isCoprime_of_unit_disk (q1 q2 : R1)
    (hq1 : ∀ α : ℂ, ‖α‖ ≤ 1 → Polynomial.aeval α q1 ≠ 0)
    (hq2 : ∀ β : ℂ, ‖β‖ ≤ 1 → Polynomial.aeval β q2 ≠ 0) :
    IsCoprime q1 Polynomial.X ∧ IsCoprime q1 (revPoly q2) := by
  constructor
  · rw [← Polynomial.isCoprime_map (algebraMap ℚ ℂ)]
    refine isCoprime_complex_of_no_common_root _ _ (fun α => ?_)
    by_cases h0 : α = 0
    · left; subst h0
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hq1 0 (by simp)
    · right; simp [h0]
  · rw [← Polynomial.isCoprime_map (algebraMap ℚ ℂ)]
    refine isCoprime_complex_of_no_common_root _ _ (fun α => ?_)
    by_cases hle : ‖α‖ ≤ 1
    · left
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hq1 α hle
    · right
      have hlt : 1 < ‖α‖ := lt_of_not_ge hle
      have hα0 : α ≠ 0 := by rintro rfl; simp only [norm_zero] at hlt; linarith
      have hinv : ‖α⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hlt.le
      have hne := hq2 α⁻¹ hinv
      have hrev : Polynomial.eval α ((revPoly q2).map (algebraMap ℚ ℂ)) =
          α ^ q2.natDegree * Polynomial.aeval α⁻¹ q2 := by
        rw [Polynomial.eval_map, revPoly, Polynomial.eval₂_finsetSum,
          Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hle' : m ≤ q2.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
        have hpow : α ^ q2.natDegree * (α⁻¹) ^ m = α ^ (q2.natDegree - m) := by
          have hd : q2.natDegree = (q2.natDegree - m) + m := (Nat.sub_add_cancel hle').symm
          conv_lhs => rw [hd, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hα0, one_pow, mul_one]
        rw [mul_left_comm, hpow]
      rw [hrev]
      exact mul_ne_zero (pow_ne_zero _ hα0) hne

/-- Global sections of `ℙ¹_ℚ` are constant: if `a(X) = b(X⁻¹)` in `ℚ[X, X⁻¹]`, then
`a(0) = b(0)`. -/
lemma eval_zero_eq_of_inv_glue (a b : R1)
    (invT : R1z) (hinvT : algebraMap R1 R1z Polynomial.X * invT = 1)
    (heq : algebraMap R1 R1z a =
      Polynomial.eval₂ ((algebraMap R1 R1z).comp Polynomial.C) invT b) :
    a.eval 0 = b.eval 0 := by
  let d := b.natDegree
  have hmul : algebraMap R1 R1z (Polynomial.X ^ d * a) = algebraMap R1 R1z (revPoly b) := by
    rw [map_mul, map_pow, heq, revPoly_mul_eq b invT hinvT]
  have hinj : Function.Injective (algebraMap R1 R1z) :=
    IsLocalization.injective R1z (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  have hpoly : Polynomial.X ^ d * a = revPoly b := hinj hmul
  have hdeg_rev : (revPoly b).coeff d = b.coeff 0 := by
    simp only [revPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp [d]
    · intro m hm hm0
      have hne : d ≠ b.natDegree - m := by
        have := Finset.mem_range.mp hm; dsimp [d]; omega
      simp [hne]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos d))).elim
  have hcoeff : (Polynomial.X ^ d * a).coeff d = a.coeff 0 := by
    simp [Polynomial.coeff_X_pow_mul']
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    ← hcoeff, hpoly, hdeg_rev]

/-- Extracting `1 + z * P` from an open subset of `Spec ℚ[v, z]` containing `V(z)`. -/
lemma exists_one_add_z_mul_basicOpen_le (O : (Spec (.of R2)).Opens)
    (hO : ∀ p : PrimeSpectrum R2, MvPolynomial.X 1 ∈ p.asIdeal → p ∈ O) :
    ∃ P : R2, (PrimeSpectrum.basicOpen (1 + MvPolynomial.X 1 * P) : Set (PrimeSpectrum R2)) ⊆
      O.1 := by
  have hcl : IsClosed (O.1ᶜ : Set (PrimeSpectrum R2)) := O.2.isClosed_compl
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (O.1ᶜ : Set (PrimeSpectrum R2))).mp
    hcl
  have hdisj : PrimeSpectrum.zeroLocus ((I ⊔ Ideal.span {MvPolynomial.X 1} : Ideal R2) : Set R2) =
      ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    have hpI : p ∈ PrimeSpectrum.zeroLocus (I : Set R2) :=
      fun r hr => hp (Ideal.mem_sup_left hr)
    have hpZ : MvPolynomial.X 1 ∈ p.asIdeal :=
      hp (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    rw [← hI] at hpI
    exact hpI (hO p hpZ)
  have htop : I ⊔ Ideal.span {MvPolynomial.X 1} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have : (⟨m, hm.isPrime⟩ : PrimeSpectrum R2) ∈
        PrimeSpectrum.zeroLocus ((I ⊔ Ideal.span {MvPolynomial.X 1} : Ideal R2) : Set R2) := hle
    rw [hdisj] at this
    exact this
  have h1 : (1 : R2) ∈ I ⊔ Ideal.span {MvPolynomial.X 1} := htop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  rw [Ideal.mem_span_singleton] at hb
  obtain ⟨Q, rfl⟩ := hb
  refine ⟨-Q, fun p hp => ?_⟩
  have ha_eq : 1 + MvPolynomial.X 1 * (-Q) = a := by linear_combination -hab
  rw [ha_eq] at hp
  by_contra hnot
  have hpI : p ∈ PrimeSpectrum.zeroLocus (I : Set R2) := by rw [← hI]; exact hnot
  exact hp (hpI ha)

/-- Main refutation of `OMA.S_mo_426285.main`. -/
theorem refute_main : ¬ (type_of% @OMA.S_mo_426285.main) := by
  intro hmain
  obtain ⟨B, π, hπ_div, hπ_univ⟩ := hmain XS ZS iZ inferInstance
  -- Step 1: Origin morphism p0 : Spec ℚ ⟶ XS and its unique lift b0 : Spec ℚ ⟶ B.
  let α0 : R3 →+* ℚ := MvPolynomial.eval₂Hom (RingHom.id ℚ) ![0, 0, 0]
  let p0 : Spec (.of ℚ) ⟶ XS := Spec.map (CommRingCat.ofHom α0)
  have hp0 : IsLocallyClosedEffectiveCartierDivisor (pullback.snd iZ p0) :=
    isLCECD_spec_of_map_z_zero α0 (by simp [α0, z3])
  obtain ⟨b0, hb0, hb0_uniq⟩ := hπ_univ (Spec (.of ℚ)) p0 hp0
  let q0 : Spec (.of ℚ) := ⟨⊥, Ideal.isPrime_bot⟩
  let pt0 : B := b0 q0
  obtain ⟨V0, hV0_aff, hpt0_mem, _⟩ :=
    exists_isAffineOpen_mem_and_subset (x := pt0) (U := ⊤) trivial
  -- Step 2: Lift the blow-up fY : YS ⟶ XS to g : YS ⟶ B.
  obtain ⟨g, hg, _⟩ := hπ_univ YS fY isLCECD_fY
  -- Step 3: Restrict g to the exceptional divisor E ≅ ℙ¹_ℚ × 𝔸¹_ℚ.
  let ε1 : R3 →+* R2 := MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 0, MvPolynomial.X 1]
  let ε2 : R3 →+* R2 := MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
  let ιE1 : Spec (.of R2) ⟶ YS := Spec.map (CommRingCat.ofHom ε1) ≫ inlY
  let ιE2 : Spec (.of R2) ⟶ YS := Spec.map (CommRingCat.ofHom ε2) ≫ inrY
  have hfiber : ∀ (ιE : Spec (.of R2) ⟶ YS) (ε : R3 →+* R2) (φ : R3 →+* R3),
      ιE ≫ fY = Spec.map (CommRingCat.ofHom (ε.comp φ)) →
      ε (φ x3) = 0 → ε (φ y3) = 0 → ε (φ z3) = MvPolynomial.X 1 →
      ∀ p : PrimeSpectrum R2, MvPolynomial.X 1 ∈ p.asIdeal → (ιE ≫ g) p ∈ V0 := by
    intro ιE ε φ hEf hx hy hz p hp
    have := p.isPrime
    let Qp : Type := R2 ⧸ p.asIdeal
    let κ : Type := FractionRing Qp
    let ψhom : R2 →+* κ := (algebraMap Qp κ).comp (Ideal.Quotient.mk p.asIdeal)
    let rmap : Spec (.of κ) ⟶ Spec (.of R2) := Spec.map (CommRingCat.ofHom ψhom)
    let toQ : Spec (.of κ) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ κ))
    have hX1 : ψhom (MvPolynomial.X 1) = 0 := by
      simp [ψhom, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    have hmap_eq : rmap ≫ ιE ≫ fY = toQ ≫ p0 := by
      rw [hEf]
      simp only [rmap, toQ, p0, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      apply MvPolynomial.ringHom_ext
      · intro q
        have hrat : (ψhom.comp (ε.comp φ)).comp MvPolynomial.C = algebraMap ℚ κ :=
          RingHom.ext_rat _ _
        simp only [RingHom.comp_apply, α0, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
        exact RingHom.congr_fun hrat q
      · intro k
        fin_cases k
        · simp [hx, α0]
        · simp [hy, α0]
        · simp [hz, hX1, α0]
    have hκ_div : IsLocallyClosedEffectiveCartierDivisor (pullback.snd iZ (toQ ≫ p0)) := by
      have htp : toQ ≫ p0 = Spec.map (CommRingCat.ofHom ((algebraMap ℚ κ).comp α0)) := by
        dsimp [toQ, p0]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [htp]
      exact isLCECD_spec_of_map_z_zero _ (by simp [α0, z3])
    obtain ⟨_, _, huniqκ⟩ := hπ_univ (Spec (.of κ)) (toQ ≫ p0) hκ_div
    have h1 : (rmap ≫ ιE ≫ g) ≫ π = toQ ≫ p0 := by
      rw [Category.assoc, Category.assoc, hg, hmap_eq]
    have h2 : (toQ ≫ b0) ≫ π = toQ ≫ p0 := by rw [Category.assoc, hb0]
    have hlift_eq : rmap ≫ ιE ≫ g = toQ ≫ b0 := (huniqκ _ h1).trans (huniqκ _ h2).symm
    let kp : Spec (.of κ) := ⟨⊥, Ideal.isPrime_bot⟩
    have hpt := congrArg (fun k : Spec (.of κ) ⟶ B => k kp) hlift_eq
    have hkp : rmap kp = p := by
      apply PrimeSpectrum.ext
      ext r
      change ψhom r ∈ (⊥ : Ideal κ) ↔ r ∈ p.asIdeal
      simp only [Ideal.mem_bot, ψhom, RingHom.comp_apply]
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun h => IsFractionRing.injective Qp κ (h.trans (map_zero _).symm),
        fun h => by rw [h, map_zero]⟩
    have htoQ : toQ kp = q0 := Subsingleton.elim _ _
    have hpt' : (ιE ≫ g) p = pt0 := by
      rw [← hkp]
      change (rmap ≫ ιE ≫ g) kp = pt0
      rw [hpt]; change b0 (toQ kp) = b0 q0; rw [htoQ]
    rw [hpt']; exact hpt0_mem
  obtain ⟨P1, hP1⟩ := exists_one_add_z_mul_basicOpen_le ((ιE1 ≫ g) ⁻¹ᵁ V0)
    (hfiber ιE1 ε1 phi1 (by simp [ιE1, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
      (by simp [ε1, phi1, x3]) (by simp [ε1, phi1, x3, y3]) (by simp [ε1, phi1, z3]))
  obtain ⟨P2, hP2⟩ := exists_one_add_z_mul_basicOpen_le ((ιE2 ≫ g) ⁻¹ᵁ V0)
    (hfiber ιE2 ε2 phi2 (by simp [ιE2, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
      (by simp [ε2, phi2, x3, y3]) (by simp [ε2, phi2, y3]) (by simp [ε2, phi2, z3]))
  -- Choose small positive rational zval so the entire fiber ℙ¹_ℚ × {zval} lands in V0.
  let S1 : ℚ := ∑ m ∈ P1.support, |P1.coeff m|
  let S2 : ℚ := ∑ m ∈ P2.support, |P2.coeff m|
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M : ℚ := 1 + S1 + S2
  have hM : 1 ≤ M := by linarith
  let zval : ℚ := (2 * M)⁻¹
  have hz_pos : 0 < zval := inv_pos.mpr (by linarith)
  have hz_ne : zval ≠ 0 := ne_of_gt hz_pos
  have hz_le1 : zval ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hb1 : zval * S1 < 1 := by
    have : S1 < 2 * M := by linarith
    exact (inv_mul_lt_iff₀ (by linarith : (0 : ℚ) < 2 * M)).mpr (by linarith)
  have hb2 : zval * S2 < 1 := by
    have : S2 < 2 * M := by linarith
    exact (inv_mul_lt_iff₀ (by linarith : (0 : ℚ) < 2 * M)).mpr (by linarith)
  let σz : R2 →+* R1 := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C zval]
  let jL1 : Spec (.of R1) ⟶ YS := Spec.map (CommRingCat.ofHom σz) ≫ ιE1
  let jL2 : Spec (.of R1) ⟶ YS := Spec.map (CommRingCat.ofHom σz) ≫ ιE2
  let invT : R1z := ↑(IsLocalization.Away.algebraMap_isUnit (S := R1z) (Polynomial.X : R1)).unit⁻¹
  have hinvT : algebraMap R1 R1z Polynomial.X * invT = 1 :=
    (IsLocalization.Away.algebraMap_isUnit (S := R1z) (Polynomial.X : R1)).unit.val_inv
  let swapT : R1 →+* R1z := Polynomial.eval₂RingHom ((algebraMap R1 R1z).comp Polynomial.C) invT
  have hL_glue : Spec.map (CommRingCat.ofHom (algebraMap R1 R1z)) ≫ jL1 =
      Spec.map (CommRingCat.ofHom swapT) ≫ jL2 := by
    let liftL : R12 →+* R1z := IsLocalization.Away.lift
      (g := (algebraMap R1 R1z).comp (σz.comp ε1)) y3 (by
        have hy : ((algebraMap R1 R1z).comp (σz.comp ε1)) y3 =
            algebraMap R1 R1z Polynomial.X := by simp [σz, ε1, y3]
        rw [hy]; exact IsLocalization.Away.algebraMap_isUnit (Polynomial.X : R1))
    have hliftL : ∀ p : R3, liftL (algebraMap R3 R12 p) =
        algebraMap R1 R1z (σz (ε1 p)) :=
      IsLocalization.Away.lift_eq (g := (algebraMap R1 R1z).comp (σz.comp ε1)) y3 _
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap R1 R1z)) ≫ jL1 =
        Spec.map (CommRingCat.ofHom liftL) ≫ j0Y ≫ inlY := by
      dsimp only [jL1, ιE1, j0Y]
      simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3; exact RingHom.ext fun p => (hliftL p).symm
    rw [h1, j0Y_inlY]
    dsimp only [jL2, ιE2, j1Y]
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    apply MvPolynomial.ringHom_ext
    · intro q; simp [swapT, σz, ε2, psi21, psi21Base, hliftL, ε1]
    · intro k
      fin_cases k
      · have hlhs : liftL (psi21 (algebraMap R3 R21 x3)) = liftL invY := by
          congr 1; simp [psi21, psi21Base, x3]
        have hrhs : swapT (σz (ε2 x3)) = invT := by simp [swapT, σz, ε2, x3]
        have hmul1 : algebraMap R1 R1z Polynomial.X * liftL invY = 1 := by
          have : liftL (algebraMap R3 R12 y3) = algebraMap R1 R1z Polynomial.X := by
            rw [hliftL]; simp [σz, ε1, y3]
          rw [← this, ← map_mul, mul_invY, map_one]
        change liftL (psi21 (algebraMap R3 R21 x3)) = swapT (σz (ε2 x3))
        rw [hlhs, hrhs, ← one_mul (liftL invY), ← hinvT, mul_comm (algebraMap R1 R1z Polynomial.X),
          mul_assoc, hmul1, mul_one]
      · change liftL (psi21 (algebraMap R3 R21 y3)) = swapT (σz (ε2 y3))
        have h2 : psi21 (algebraMap R3 R21 y3) = algebraMap R3 R12 (x3 * y3) := by
          simp [psi21, psi21Base, y3]
        rw [h2, hliftL]; simp [swapT, σz, ε1, ε2, x3, y3]
      · change liftL (psi21 (algebraMap R3 R21 z3)) = swapT (σz (ε2 z3))
        have h2 : psi21 (algebraMap R3 R21 z3) = algebraMap R3 R12 z3 := by
          simp [psi21, psi21Base, z3]
        rw [h2, hliftL]; simp [swapT, σz, ε1, ε2, z3]
  let q1 : R1 := σz (1 + MvPolynomial.X 1 * P1)
  let q2 : R1 := σz (1 + MvPolynomial.X 1 * P2)
  have hq_disk : ∀ (P : R2), zval * (∑ m ∈ P.support, |P.coeff m|) < 1 →
      ∀ α : ℂ, ‖α‖ ≤ 1 → Polynomial.aeval α (σz (1 + MvPolynomial.X 1 * P)) ≠ 0 := by
    intro P hP α hα
    have hev : Polynomial.aeval α (σz (1 + MvPolynomial.X 1 * P)) =
        (1 : ℂ) + (zval : ℂ) * MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![α, (zval : ℂ)] P := by
      have hcomp : (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) α).comp σz =
          MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![α, (zval : ℂ)] := by
        apply MvPolynomial.ringHom_ext
        · intro q; simp [σz]
        · intro k; fin_cases k <;> simp [σz]
      have hPev : Polynomial.aeval α (σz P) =
          MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![α, (zval : ℂ)] P :=
        RingHom.congr_fun hcomp P
      have hX1ev : Polynomial.aeval α (σz (MvPolynomial.X 1)) = (zval : ℂ) := by simp [σz]
      rw [map_add, map_one, map_mul, map_add, map_one, map_mul, hX1ev, hPev]
    rw [hev]
    exact eval_one_add_z_mul_ne_zero P zval hz_pos.le hz_le1 hP α hα
  have hq1_ne := hq_disk P1 hb1
  have hq2_ne := hq_disk P2 hb2
  have hL_in_V0 : ∀ (jLa jLb : Spec (.of R1) ⟶ YS) (qa qb : R1),
      (∀ p : PrimeSpectrum R1, qa ∉ p.asIdeal → (jLa ≫ g) p ∈ V0) →
      (∀ p : PrimeSpectrum R1, qb ∉ p.asIdeal → (jLb ≫ g) p ∈ V0) →
      IsCoprime qa Polynomial.X → IsCoprime qa (revPoly qb) →
      Spec.map (CommRingCat.ofHom (algebraMap R1 R1z)) ≫ jLa =
        Spec.map (CommRingCat.ofHom swapT) ≫ jLb →
      Set.range (jLa ≫ g) ⊆ Set.range V0.ι := by
    intro jLa jLb qa qb hqa hqb hcopX hcopR hgl
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    by_cases hpa : qa ∉ p.asIdeal
    · exact hqa p hpa
    · have hpa' : qa ∈ p.asIdeal := not_not.mp hpa
      have hpX : Polynomial.X ∉ p.asIdeal := by
        intro hX
        obtain ⟨u, v, huv⟩ := hcopX
        exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem
          (huv ▸ p.asIdeal.add_mem (p.asIdeal.mul_mem_left u hpa') (p.asIdeal.mul_mem_left v hX))
          isUnit_one)
      have hpR : revPoly qb ∉ p.asIdeal := by
        intro hR
        obtain ⟨u, v, huv⟩ := hcopR
        exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem
          (huv ▸ p.asIdeal.add_mem (p.asIdeal.mul_mem_left u hpa') (p.asIdeal.mul_mem_left v hR))
          isUnit_one)
      have hp_loc : p ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R1 R1z))) := by
        rw [show Set.range (Spec.map (CommRingCat.ofHom (algebraMap R1 R1z))) =
          (PrimeSpectrum.basicOpen (Polynomial.X : R1) : Set (PrimeSpectrum R1)) from
          PrimeSpectrum.localization_away_comap_range R1z (Polynomial.X : R1)]
        exact hpX
      obtain ⟨p', rfl⟩ := hp_loc
      have hpt_eq : (jLa ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap R1 R1z)) p') =
          (jLb ≫ g) (Spec.map (CommRingCat.ofHom swapT) p') := by
        change (Spec.map _ ≫ jLa ≫ g) p' = (Spec.map _ ≫ jLb ≫ g) p'
        rw [← Category.assoc, ← Category.assoc, hgl]
      rw [hpt_eq]
      refine hqb _ (fun hqb_mem => hpR ?_)
      change algebraMap R1 R1z (revPoly qb) ∈ p'.asIdeal
      rw [revPoly_mul_eq qb invT hinvT]
      exact p'.asIdeal.mul_mem_left _ hqb_mem
  have hL_glue_sym : Spec.map (CommRingCat.ofHom (algebraMap R1 R1z)) ≫ jL2 =
      Spec.map (CommRingCat.ofHom swapT) ≫ jL1 := by
    let swapAut : R1z →+* R1z := IsLocalization.Away.lift (g := swapT) (Polynomial.X : R1) (by
      have hX : swapT Polynomial.X = invT := by simp [swapT]
      rw [hX]
      exact (IsLocalization.Away.algebraMap_isUnit (S := R1z) (Polynomial.X : R1)).unit⁻¹.isUnit)
    have hswap_eq : ∀ p : R1, swapAut (algebraMap R1 R1z p) = swapT p :=
      IsLocalization.Away.lift_eq (g := swapT) (Polynomial.X : R1) _
    have hinv_aut : swapAut.comp swapT = algebraMap R1 R1z := by
      apply Polynomial.ringHom_ext
      · intro q; simp [swapT, hswap_eq]
      · have hX : swapAut (algebraMap R1 R1z Polynomial.X) = invT := by
          rw [hswap_eq]; simp [swapT]
        have h : invT * swapAut invT = 1 := by
          have hm := congrArg swapAut hinvT
          rwa [map_mul, map_one, hX] at hm
        change swapAut (swapT Polynomial.X) = algebraMap R1 R1z Polynomial.X
        have hsX : swapT Polynomial.X = invT := by simp [swapT]
        rw [hsX, ← one_mul (swapAut invT), ← hinvT, mul_assoc, h, mul_one]
    have hcomp2 : swapAut.comp (algebraMap R1 R1z) = swapT := RingHom.ext hswap_eq
    have hcomp :
        (Spec.map (CommRingCat.ofHom swapAut) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R1 R1z))) ≫ jL1 =
        (Spec.map (CommRingCat.ofHom swapAut) ≫
          Spec.map (CommRingCat.ofHom swapT)) ≫ jL2 := by
      rw [Category.assoc, Category.assoc, hL_glue]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hcomp2, hinv_aut] at hcomp
    exact hcomp.symm
  obtain ⟨hcop1X, hcop12⟩ := isCoprime_of_unit_disk q1 q2 hq1_ne hq2_ne
  obtain ⟨hcop2X, hcop21⟩ := isCoprime_of_unit_disk q2 q1 hq2_ne hq1_ne
  have hsub1 : Set.range (jL1 ≫ g) ⊆ Set.range V0.ι :=
    hL_in_V0 jL1 jL2 q1 q2
      (fun p hp => hP1 (show 1 + MvPolynomial.X 1 * P1 ∉ (Spec.map (CommRingCat.ofHom σz) p).asIdeal
        from hp))
      (fun p hp => hP2 (show 1 + MvPolynomial.X 1 * P2 ∉ (Spec.map (CommRingCat.ofHom σz) p).asIdeal
        from hp))
      hcop1X hcop12 hL_glue
  have hsub2 : Set.range (jL2 ≫ g) ⊆ Set.range V0.ι :=
    hL_in_V0 jL2 jL1 q2 q1
      (fun p hp => hP2 (show 1 + MvPolynomial.X 1 * P2 ∉ (Spec.map (CommRingCat.ofHom σz) p).asIdeal
        from hp))
      (fun p hp => hP1 (show 1 + MvPolynomial.X 1 * P1 ∉ (Spec.map (CommRingCat.ofHom σz) p).asIdeal
        from hp))
      hcop2X hcop21 hL_glue_sym
  -- Both jL1 ≫ g and jL2 ≫ g factor through V0 ≅ Spec Γ(B, V0), so evaluation at 0 agrees!
  let l1 : Spec (.of R1) ⟶ Spec Γ(B, V0) :=
    IsOpenImmersion.lift V0.ι (jL1 ≫ g) hsub1 ≫ hV0_aff.isoSpec.hom
  let l2 : Spec (.of R1) ⟶ Spec Γ(B, V0) :=
    IsOpenImmersion.lift V0.ι (jL2 ≫ g) hsub2 ≫ hV0_aff.isoSpec.hom
  have hl1_fac : l1 ≫ hV0_aff.isoSpec.inv ≫ V0.ι = jL1 ≫ g := by
    simp [l1, Category.assoc, IsOpenImmersion.lift_fac]
  have hl2_fac : l2 ≫ hV0_aff.isoSpec.inv ≫ V0.ι = jL2 ≫ g := by
    simp [l2, Category.assoc, IsOpenImmersion.lift_fac]
  have hl_glue : Spec.map (CommRingCat.ofHom (algebraMap R1 R1z)) ≫ l1 =
      Spec.map (CommRingCat.ofHom swapT) ≫ l2 := by
    apply (cancel_mono (hV0_aff.isoSpec.inv ≫ V0.ι)).mp
    calc (Spec.map (CommRingCat.ofHom (algebraMap R1 R1z)) ≫ l1) ≫ (hV0_aff.isoSpec.inv ≫ V0.ι)
        = Spec.map (CommRingCat.ofHom (algebraMap R1 R1z)) ≫ (jL1 ≫ g) := by
            rw [Category.assoc, hl1_fac]
      _ = (Spec.map (CommRingCat.ofHom swapT) ≫ jL2) ≫ g := by
            rw [← Category.assoc, hL_glue]
      _ = (Spec.map (CommRingCat.ofHom swapT) ≫ l2) ≫ (hV0_aff.isoSpec.inv ≫ V0.ι) := by
            rw [Category.assoc, ← hl2_fac, ← Category.assoc]
  obtain ⟨α1op, hα1⟩ := Spec.fullyFaithful.map_surjective l1
  obtain ⟨α2op, hα2⟩ := Spec.fullyFaithful.map_surjective l2
  let α1 : Γ(B, V0) ⟶ CommRingCat.of R1 := α1op.unop
  let α2 : Γ(B, V0) ⟶ CommRingCat.of R1 := α2op.unop
  have hl1_eq : l1 = Spec.map α1 := hα1.symm
  have hl2_eq : l2 = Spec.map α2 := hα2.symm
  have hα_glue : (algebraMap R1 R1z).comp α1.hom = swapT.comp α2.hom := by
    have hsp : Spec.map (α1 ≫ CommRingCat.ofHom (algebraMap R1 R1z)) =
        Spec.map (α2 ≫ CommRingCat.ofHom swapT) := by
      rw [Spec.map_comp, Spec.map_comp, ← hl1_eq, ← hl2_eq, hl_glue]
    exact congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Spec.fullyFaithful.map_injective hsp))
  let ev0 : Spec (.of ℚ) ⟶ Spec (.of R1) := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
  have hev_eq : ev0 ≫ l1 = ev0 ≫ l2 := by
    dsimp only [ev0]
    rw [hl1_eq, hl2_eq, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext s
    exact eval_zero_eq_of_inv_glue (α1.hom s) (α2.hom s) invT hinvT
      (RingHom.congr_fun hα_glue s)
  have he12 : ev0 ≫ jL1 ≫ g = ev0 ≫ jL2 ≫ g := by
    have hcomp := hev_eq =≫ (hV0_aff.isoSpec.inv ≫ V0.ι)
    simpa only [l1, l2, Category.assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac] using hcomp
  -- Step 4: Contradiction via the locally closed effective Cartier divisor π⁻¹(ZS) ⟶ B
  -- and the two coordinate curves c1, c2 : 𝔸¹_ℚ ⟶ YS through e1 and e2.
  let b1 : Spec (.of ℚ) ⟶ B := ev0 ≫ jL1 ≫ g
  have hb1_eq : ev0 ≫ jL2 ≫ g = b1 := he12.symm
  let qz : R1z →+* ℚ := IsLocalization.Away.lift (g := Polynomial.evalRingHom zval)
    (Polynomial.X : R1) (by
      have hX : Polynomial.evalRingHom zval Polynomial.X = zval := by simp
      rw [hX]; exact hz_ne.isUnit)
  have hqz_eq : ∀ p : R1, qz (algebraMap R1 R1z p) = Polynomial.eval zval p :=
    IsLocalization.Away.lift_eq (g := Polynomial.evalRingHom zval) (Polynomial.X : R1) _
  have hb1_π : b1 ≫ π = Spec.map (CommRingCat.ofHom qz) ≫ iZ := by
    dsimp only [b1, ev0, jL1, ιE1, iZ, i0, jU]
    simp only [Category.assoc, hg, inlY_fY, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply MvPolynomial.ringHom_ext
    · intro q
      exact RingHom.congr_fun (RingHom.ext_rat
        (((Polynomial.evalRingHom 0).comp (σz.comp (ε1.comp phi1))).comp MvPolynomial.C)
        ((qz.comp (phiZ.comp (algebraMap R3 Rz))).comp MvPolynomial.C)) q
    · intro k
      fin_cases k
      · simp [phiZ_algebraMap, σz, ε1, phi1, projZ, x3]
      · simp [phiZ_algebraMap, σz, ε1, phi1, projZ, x3, y3]
      · simp [phiZ_algebraMap, hqz_eq, σz, ε1, phi1, projZ, z3]
  let d0 : Spec (.of ℚ) ⟶ pullback iZ π :=
    pullback.lift (Spec.map (CommRingCat.ofHom qz)) b1 hb1_π.symm
  obtain ⟨WB, iB, hiB, hiB_closed, hiB_cart⟩ := hπ_div
  let w1 : WB.toScheme := iB (d0 q0)
  have hw1_B : w1.1 = b1 q0 := by
    have hd : d0 ≫ pullback.snd iZ π = b1 := pullback.lift_snd _ _ _
    calc (iB (d0 q0)).1 = (iB ≫ WB.ι) (d0 q0) := rfl
      _ = (d0 ≫ pullback.snd iZ π) q0 := by rw [hiB]; rfl
      _ = b1 q0 := by rw [hd]
  obtain ⟨VB, hw1_VB, s0, hs0_nzd, hker_VB⟩ := hiB_cart w1
  -- Shrink VB to a basic open VBs inside WB ∩ π⁻¹(jU.opensRange) containing w1.
  let WBU : WB.toScheme.Opens := (WB.ι ≫ π) ⁻¹ᵁ jU.opensRange
  have hw1_WBU : w1 ∈ WBU := by
    change π w1.1 ∈ Set.range jU
    rw [hw1_B]
    change (b1 ≫ π) q0 ∈ Set.range jU
    rw [hb1_π]
    exact ⟨(Spec.map (CommRingCat.ofHom qz) ≫ i0) q0, rfl⟩
  obtain ⟨t0, ht0_le, hw1_t0⟩ := VB.2.exists_basicOpen_le (⟨w1, hw1_WBU⟩ : WBU) hw1_VB
  let VBs : WB.toScheme.Opens := WB.toScheme.basicOpen t0
  have hVBs_aff : IsAffineOpen VBs := VB.2.basicOpen t0
  have hVBs_le_VB : VBs ≤ VB.1 := WB.toScheme.basicOpen_le t0
  let resS : Γ(WB.toScheme, VB.1) →+* Γ(WB.toScheme, VBs) :=
    (WB.toScheme.presheaf.map (homOfLE hVBs_le_VB).op).hom
  let _ : Algebra Γ(WB.toScheme, VB.1) Γ(WB.toScheme, VBs) := resS.toAlgebra
  have : IsLocalization.Away t0 Γ(WB.toScheme, VBs) := VB.2.isLocalization_basicOpen t0
  let S := Γ(WB.toScheme, VBs)
  let s : S := resS s0
  have hs_nzd : s ∈ nonZeroDivisors S := by
    rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    obtain ⟨⟨a0, _, m, rfl⟩, hmul⟩ := IsLocalization.surj (Submonoid.powers t0) a
    dsimp only at hmul
    have h0 : algebraMap Γ(WB.toScheme, VB.1) S (a0 * s0) = 0 := by
      rw [map_mul, ← hmul, mul_right_comm, show algebraMap _ S s0 = s from rfl, ha, zero_mul]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t0) S _).mp h0
    dsimp only at hn
    have hta : t0 ^ n * a0 = 0 :=
      mem_nonZeroDivisors_iff_right.mp hs0_nzd (t0 ^ n * a0) (by simpa [mul_assoc] using hn)
    have hunit : IsUnit (algebraMap Γ(WB.toScheme, VB.1) S (t0 ^ (m + n))) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := S) t0).pow (m + n)
    refine hunit.mul_right_eq_zero.mp ?_
    calc algebraMap Γ(WB.toScheme, VB.1) S (t0 ^ (m + n)) * a
        = algebraMap Γ(WB.toScheme, VB.1) S (t0 ^ n) *
            (a * algebraMap Γ(WB.toScheme, VB.1) S (t0 ^ m)) := by
            rw [pow_add, map_mul]; ring
      _ = algebraMap Γ(WB.toScheme, VB.1) S (t0 ^ n * a0) := by rw [hmul, map_mul]
      _ = 0 := by rw [hta, map_zero]
  have hker_VBs : RingHom.ker (iB.app VBs).hom = Ideal.span ({s} : Set S) := by
    let VBs_a : WB.toScheme.affineOpens := ⟨VBs, hVBs_aff⟩
    have h1 := iB.ker_apply VBs_a
    have h2 := iB.ker_apply VB
    have h3 := iB.ker.map_ideal (U := VBs_a) (V := VB) hVBs_le_VB
    rw [← h1, ← h3, h2, hker_VB, Ideal.map_span, Set.image_singleton]
    rfl
  -- Identify RingHom.ker (iB.app VBs).hom with Ideal.span {γ x3, γ y3} in S!
  let ιSW : Spec (.of S) ⟶ WB.toScheme := hVBs_aff.fromSpec
  have hιSW_open : IsOpenImmersion ιSW := inferInstance
  let ιSB : Spec (.of S) ⟶ B := ιSW ≫ WB.ι
  have : IsOpenImmersion ιSB := inferInstance
  have hsub_jU : Set.range (ιSB ≫ π) ⊆ Set.range jU := by
    rintro _ ⟨p, rfl⟩
    have hp : hVBs_aff.fromSpec p ∈ VBs := by
      have hmem : hVBs_aff.fromSpec p ∈ Set.range hVBs_aff.fromSpec := ⟨p, rfl⟩
      rwa [IsAffineOpen.range_fromSpec] at hmem
    exact ht0_le hp
  let πU : Spec (.of S) ⟶ US := IsOpenImmersion.lift jU (ιSB ≫ π) hsub_jU
  have hπU : πU ≫ jU = ιSB ≫ π := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨βSop, hβS⟩ := Spec.fullyFaithful.map_surjective πU
  let βS : Rz →+* S := βSop.unop.hom
  have hπU_eq : πU = Spec.map (CommRingCat.ofHom βS) := hβS.symm
  let JS : Ideal S := Ideal.span ({βS (algebraMap R3 Rz x3), βS (algebraMap R3 Rz y3)} : Set S)
  let qS1 : Spec (.of (S ⧸ JS)) ⟶ ZS :=
    Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk JS).comp (βS.comp secZ)))
  let qS2 : Spec (.of (S ⧸ JS)) ⟶ Spec (.of S) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JS))
  have hpbS : IsPullback qS1 qS2 iZ (ιSB ≫ π) := by
    rw [← hπU, hπU_eq]
    exact isPullback_iZ_of_comp_jU (isPullback_i0 βS)
  let pS1 : Spec (.of (S ⧸ JS)) ⟶ pullback iZ π :=
    pullback.lift qS1 (qS2 ≫ ιSB) (by rw [Category.assoc, hpbS.w])
  have hpS1_fst : pS1 ≫ pullback.fst iZ π = qS1 := pullback.lift_fst _ _ _
  have hpS1_snd : pS1 ≫ pullback.snd iZ π = qS2 ≫ ιSB := pullback.lift_snd _ _ _
  have hpbS_B : IsPullback pS1 qS2 (pullback.snd iZ π) ιSB :=
    IsPullback.of_right (by rwa [hpS1_fst]) hpS1_snd (IsPullback.of_hasPullback iZ π)
  have hpbS_WB : IsPullback pS1 qS2 iB ιSW := by
    have hcomm : pS1 ≫ iB = qS2 ≫ ιSW := by
      apply (cancel_mono WB.ι).mp
      rw [Category.assoc, hiB, Category.assoc]
      exact hpbS_B.w
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _ (fun sc =>
      hpbS_B.lift sc.fst sc.snd
        (by rw [← hiB, ← Category.assoc, sc.condition, Category.assoc]))
      (fun sc => hpbS_B.lift_fst _ _ _)
      (fun sc => hpbS_B.lift_snd _ _ _)
      (fun sc m hm1 hm2 => hpbS_B.hom_ext
        (hm1.trans (hpbS_B.lift_fst _ _ _).symm) (hm2.trans (hpbS_B.lift_snd _ _ _).symm))⟩⟩
  have hrange_fromSpec : ιSW.opensRange = VBs := by
    ext u
    show u ∈ Set.range hVBs_aff.fromSpec ↔ u ∈ VBs
    exact Set.ext_iff.mp hVBs_aff.range_fromSpec u
  obtain ⟨eS, hker_eS⟩ := @ker_spec_map_app_of_isPullback _ _ iB _ _ ιSW hιSW_open JS pS1 hpbS_WB
  let eW := (WB.toScheme.presheaf.mapIso (eqToIso hrange_fromSpec).op).commRingCatIsoToRingEquiv
  let eS' : S ≃+* S := eW.trans eS
  let s' : S := eS' s
  have hs'_nzd : s' ∈ nonZeroDivisors S := by
    rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    apply eS'.symm.injective
    rw [map_zero]
    exact mem_nonZeroDivisors_iff_right.mp hs_nzd (eS'.symm a) (by
      apply eS'.injective; simpa [map_mul, s'] using ha)
  have hJS_eq : Ideal.span ({s'} : Set S) = JS := by
    have hker3 : RingHom.ker (iB.app VBs).hom = JS.comap eS'.toRingHom := by
      have hnat_eq := iB.naturality (eqToHom hrange_fromSpec).op
      let eD := ((pullback iZ π).presheaf.mapIso
        (eqToIso (congrArg (iB ⁻¹ᵁ ·) hrange_fromSpec)).op).commRingCatIsoToRingEquiv
      ext x
      have hx : (iB.app ιSW.opensRange).hom (eW x) = eD ((iB.app VBs).hom x) := by
        have h := congrArg (fun k => k.hom x) hnat_eq
        have hD : ((TopologicalSpace.Opens.map iB.base).map (eqToHom hrange_fromSpec)) =
            eqToHom (congrArg (iB ⁻¹ᵁ ·) hrange_fromSpec) := Subsingleton.elim _ _
        change (iB.app ιSW.opensRange).hom (eW x) =
          ((pullback iZ π).presheaf.map
            ((TopologicalSpace.Opens.map iB.base).map (eqToHom hrange_fromSpec)).op).hom
            ((iB.app VBs).hom x) at h
        rw [hD] at h
        exact h
      have hmem : eW x ∈ RingHom.ker (iB.app ιSW.opensRange).hom ↔ x ∈ JS.comap eS'.toRingHom := by
        rw [hker_eS]; rfl
      rw [← hmem, RingHom.mem_ker, RingHom.mem_ker, hx]
      exact ⟨fun h => by rw [h, map_zero], fun h => eD.injective (h.trans (map_zero _).symm)⟩
    rw [hker_VBs] at hker3
    ext u
    have hiff := SetLike.ext_iff.mp hker3 (eS'.symm u)
    simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply, Ideal.mem_span_singleton] at hiff ⊢
    exact ⟨fun ⟨c, hc⟩ => hiff.mp ⟨eS'.symm c, eS'.injective (by simpa [map_mul, s'] using hc)⟩,
      fun hu => let ⟨c, hc⟩ := hiff.mpr hu; ⟨eS' c, by simpa [map_mul, s'] using congrArg eS' hc⟩⟩
  let xS : S := βS (algebraMap R3 Rz x3)
  let yS : S := βS (algebraMap R3 Rz y3)
  have hxS : xS ∈ Ideal.span ({s'} : Set S) := by
    rw [hJS_eq]; exact Ideal.subset_span (Or.inl rfl)
  have hyS : yS ∈ Ideal.span ({s'} : Set S) := by
    rw [hJS_eq]; exact Ideal.subset_span (Or.inr rfl)
  obtain ⟨a1, ha1⟩ := Ideal.mem_span_singleton.mp hxS
  obtain ⟨a2, ha2⟩ := Ideal.mem_span_singleton.mp hyS
  have hs'_mem : s' ∈ Ideal.span ({xS, yS} : Set S) := by
    show s' ∈ JS
    rw [← hJS_eq]; exact Ideal.mem_span_singleton_self s'
  rw [Ideal.mem_span_pair] at hs'_mem
  obtain ⟨r1, r2, hr12⟩ := hs'_mem
  have hbezout : r1 * a1 + r2 * a2 = 1 := by
    have : (r1 * a1 + r2 * a2 - 1) * s' = 0 := by
      calc (r1 * a1 + r2 * a2 - 1) * s'
          = r1 * (s' * a1) + r2 * (s' * a2) - s' := by ring
        _ = r1 * xS + r2 * yS - s' := by rw [← ha1, ← ha2]
        _ = 0 := sub_eq_zero.mpr hr12
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hs'_nzd _ this)
  -- Point b1 factors through ιSB : Spec S ⟶ B, giving φ_pt : S →+* ℚ.
  have hb1_sub : Set.range b1 ⊆ Set.range ιSB := by
    rintro _ ⟨q, rfl⟩
    have hq : q = q0 := Subsingleton.elim q q0
    rw [hq, ← hw1_B]
    have hw1_rng : w1 ∈ Set.range hVBs_aff.fromSpec :=
      (Set.ext_iff.mp hVBs_aff.range_fromSpec w1).mpr hw1_t0
    obtain ⟨ps, hps⟩ := hw1_rng
    exact ⟨ps, by change WB.ι (hVBs_aff.fromSpec ps) = w1.1; rw [hps]; rfl⟩
  let b1S : Spec (.of ℚ) ⟶ Spec (.of S) := IsOpenImmersion.lift ιSB b1 hb1_sub
  have hb1S : b1S ≫ ιSB = b1 := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φpt_op, hφpt⟩ := Spec.fullyFaithful.map_surjective b1S
  let φpt : S →+* ℚ := φpt_op.unop.hom
  have hb1S_eq : b1S = Spec.map (CommRingCat.ofHom φpt) := hφpt.symm
  -- Evaluate along coordinate curves c1 (x=T, y=0, z=zval) and c2 (x=0, y=T, z=zval) to show
  -- φpt a2 = 0 and φpt a1 = 0!
  have hvanish : ∀ (cY : Spec (.of R1) ⟶ YS) (γc : R3 →+* R1),
      cY ≫ fY = Spec.map (CommRingCat.ofHom γc) →
      ev0 ≫ cY ≫ g = b1 →
      γc z3 = Polynomial.C zval →
      (γc x3 = Polynomial.X ∧ γc y3 = 0 → φpt a2 = 0) ∧
      (γc x3 = 0 ∧ γc y3 = Polynomial.X → φpt a1 = 0) := by
    intro cY γc hcY_f hev_c hγz
    let pT : PrimeSpectrum R1 := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) q0
    let OC : (Spec (.of R1)).Opens := (cY ≫ g) ⁻¹ᵁ ιSB.opensRange
    have hpT_in : pT ∈ (OC.1 : Set (PrimeSpectrum R1)) := by
      change (ev0 ≫ cY ≫ g) q0 ∈ Set.range ιSB
      rw [hev_c]
      exact hb1_sub ⟨q0, rfl⟩
    obtain ⟨_, ⟨_, ⟨hpoly, rfl⟩, rfl⟩, hpT_bo, hh_le⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpT_in OC.2
    have hh0 : hpoly.eval 0 ≠ 0 := fun he0 => hpT_bo he0
    let Rh := Localization.Away hpoly
    let jh : Spec (.of Rh) ⟶ Spec (.of R1) := Spec.map (CommRingCat.ofHom (algebraMap R1 Rh))
    have hjh_sub : Set.range (jh ≫ cY ≫ g) ⊆ Set.range ιSB := by
      rintro _ ⟨ph, rfl⟩
      have hph : jh ph ∈ (PrimeSpectrum.basicOpen hpoly : Set (PrimeSpectrum R1)) := by
        rw [← PrimeSpectrum.localization_away_comap_range Rh hpoly]
        exact ⟨ph, rfl⟩
      exact hh_le hph
    let chS : Spec (.of Rh) ⟶ Spec (.of S) := IsOpenImmersion.lift ιSB (jh ≫ cY ≫ g) hjh_sub
    have hchS : chS ≫ ιSB = jh ≫ cY ≫ g := IsOpenImmersion.lift_fac _ _ _
    obtain ⟨ψop, hψ⟩ := Spec.fullyFaithful.map_surjective chS
    let ψ : S →+* Rh := ψop.unop.hom
    have hchS_eq : chS = Spec.map (CommRingCat.ofHom ψ) := hψ.symm
    let evh : Rh →+* ℚ := IsLocalization.Away.lift (g := Polynomial.evalRingHom 0) hpoly
      (show IsUnit (Polynomial.evalRingHom 0 hpoly) from hh0.isUnit)
    have hevh_comp : evh.comp ψ = φpt := by
      have hspec : Spec.map (CommRingCat.ofHom evh) ≫ chS = b1S := by
        have hj : Spec.map (CommRingCat.ofHom evh) ≫ jh = ev0 := by
          dsimp only [jh, ev0]
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          congr 2
          exact RingHom.ext fun p =>
            IsLocalization.Away.lift_eq (g := Polynomial.evalRingHom 0) hpoly
              (show IsUnit (Polynomial.evalRingHom 0 hpoly) from hh0.isUnit) p
        apply (cancel_mono ιSB).mp
        rw [Category.assoc, hchS, hb1S, ← hev_c, ← Category.assoc, hj]
      have hsp : Spec.map (CommRingCat.ofHom (evh.comp ψ)) =
          Spec.map (CommRingCat.ofHom φpt) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hchS_eq, ← hb1S_eq, hspec]
      exact congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Spec.fullyFaithful.map_injective hsp))
    have hψ_coord : ψ.comp (βS.comp (algebraMap R3 Rz)) = (algebraMap R1 Rh).comp γc := by
      have hspec : chS ≫ ιSB ≫ π = jh ≫ Spec.map (CommRingCat.ofHom γc) := by
        rw [← Category.assoc, hchS, Category.assoc, Category.assoc, hg, hcY_f]
      rw [← hπU, hπU_eq, hchS_eq] at hspec
      have hsp : Spec.map (CommRingCat.ofHom (ψ.comp (βS.comp (algebraMap R3 Rz)))) =
          Spec.map (CommRingCat.ofHom ((algebraMap R1 Rh).comp γc)) := by
        simpa only [jU, jh, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using hspec
      exact congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Spec.fullyFaithful.map_injective hsp))
    have hh_nzd : Submonoid.powers hpoly ≤ nonZeroDivisors R1 :=
      Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_of_ne_zero (fun hh => hh0 (by rw [hh, Polynomial.eval_zero])))
    have hX_ne : algebraMap R1 Rh Polynomial.X ≠ 0 := by
      intro h0
      exact Polynomial.X_ne_zero
        (IsLocalization.injective Rh hh_nzd (h0.trans (map_zero _).symm))
    have : IsDomain Rh := IsLocalization.isDomain_localization hh_nzd
    have hψx : ψ xS = algebraMap R1 Rh (γc x3) := RingHom.congr_fun hψ_coord x3
    have hψy : ψ yS = algebraMap R1 Rh (γc y3) := RingHom.congr_fun hψ_coord y3
    constructor
    · rintro ⟨hx, hy⟩
      have hs_ne : ψ s' ≠ 0 := by
        intro hs0
        apply hX_ne
        rw [← hx, ← hψx, ha1, map_mul, hs0, zero_mul]
      have ha2_0 : ψ a2 = 0 := by
        have : ψ s' * ψ a2 = 0 := by rw [← map_mul, ← ha2, hψy, hy, map_zero]
        exact (mul_eq_zero.mp this).resolve_left hs_ne
      rw [← hevh_comp, RingHom.comp_apply, ha2_0, map_zero]
    · rintro ⟨hx, hy⟩
      have hs_ne : ψ s' ≠ 0 := by
        intro hs0
        apply hX_ne
        rw [← hy, ← hψy, ha2, map_mul, hs0, zero_mul]
      have ha1_0 : ψ a1 = 0 := by
        have : ψ s' * ψ a1 = 0 := by rw [← map_mul, ← ha1, hψx, hx, map_zero]
        exact (mul_eq_zero.mp this).resolve_left hs_ne
      rw [← hevh_comp, RingHom.comp_apply, ha1_0, map_zero]
  let κ1 : R3 →+* R1 := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, Polynomial.C zval]
  let κ2 : R3 →+* R1 := MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X, Polynomial.C zval]
  let c1 : Spec (.of R1) ⟶ YS := Spec.map (CommRingCat.ofHom κ1) ≫ inlY
  let c2 : Spec (.of R1) ⟶ YS := Spec.map (CommRingCat.ofHom κ2) ≫ inrY
  have hev_c1 : ev0 ≫ c1 = ev0 ≫ jL1 := by
    simp only [ev0, c1, jL1, ιE1, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    apply MvPolynomial.ringHom_ext
    · intro q; simp [κ1, σz, ε1]
    · intro k; fin_cases k <;> simp [κ1, σz, ε1]
  have hev_c2 : ev0 ≫ c2 = ev0 ≫ jL2 := by
    simp only [ev0, c2, jL2, ιE2, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    apply MvPolynomial.ringHom_ext
    · intro q; simp [κ2, σz, ε2]
    · intro k; fin_cases k <;> simp [κ2, σz, ε2]
  have ha2_zero : φpt a2 = 0 :=
    (hvanish c1 (κ1.comp phi1) (by simp [c1, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
      (by rw [← Category.assoc, hev_c1, Category.assoc])
      (by simp [κ1, phi1, z3])).1 ⟨by simp [κ1, phi1, x3], by simp [κ1, phi1, x3, y3]⟩
  have ha1_zero : φpt a1 = 0 :=
    (hvanish c2 (κ2.comp phi2) (by simp [c2, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
      (by rw [← Category.assoc, hev_c2, Category.assoc, hb1_eq])
      (by simp [κ2, phi2, z3])).2 ⟨by simp [κ2, phi2, x3, y3], by simp [κ2, phi2, y3]⟩
  have h10 : (1 : ℚ) = 0 := by
    calc (1 : ℚ) = φpt 1 := (map_one φpt).symm
      _ = φpt (r1 * a1 + r2 * a2) := by rw [← hbezout]
      _ = φpt r1 * φpt a1 + φpt r2 * φpt a2 := by simp
      _ = 0 := by rw [ha1_zero, ha2_zero]; ring
  exact one_ne_zero h10

end OMA.P_mo_426285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426285.main) :=
  OMA.P_mo_426285.refute_main
