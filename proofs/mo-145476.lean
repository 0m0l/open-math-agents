/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by @evnsnclr (statement commit 4f06a6d173db106bf5f26915c2949f7f318e6a7c), based on the MathOverflow question by Jana https://mathoverflow.net/questions/145476.
Proof adapted from @evnsnclr, lefttosolve2/open-math-agents PR #225543.
Source: https://github.com/evnsnclr/open-math-agents/blob/27422a73016169c3d763e044f81cb80fc1689375/proofs/mo-145476.lean
Source commit: 27422a73016169c3d763e044f81cb80fc1689375
PR commit credit: evnsnclr (@evnsnclr).
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_145476
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-
Crux for the pencil of lines. For every v, t, w, b, c : DualNumber
(Polynomial ℂ), a : ℂ, and v', b' : Polynomial ℂ, suppose
  v.fst = 1, t.fst = Polynomial.X, w.fst = Polynomial.X,
  b.fst = Polynomial.C a, c.fst = Polynomial.C a,
  v.snd.toLaurent = LaurentPolynomial.T 1 *
    v'.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)),
  (b.snd - c.snd).toLaurent = LaurentPolynomial.T 1 *
    b'.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)).
Then 1 - v ^ 4 + t ^ 4 - w ^ 4 + b ^ 4 - c ^ 4 +
  DualNumber.eps * v * t * w ≠ 0.
The hypotheses express reduction and overlap for lifts of
(u : u : v : v : a*u : a*u) in the perturbed diagonal quartic.
-/

section

open Polynomial
open scoped Polynomial

private lemma reverseCoeff (a : ℂ[X]) (n m : ℤ) (h : n < m) :
    ((LaurentPolynomial.T n : LaurentPolynomial ℂ) *
      a.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1))).coeff m = 0 := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, mul_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq, add_zero]
  | monomial k c =>
    rw [Polynomial.eval₂_monomial, LaurentPolynomial.T_pow]
    rw [← mul_assoc, mul_comm (LaurentPolynomial.T n), LaurentPolynomial.mul_T_assoc,
      ← LaurentPolynomial.single_eq_C_mul_T]
    exact Finsupp.single_eq_of_ne (by omega)

private lemma toLaurentCoeff (a : ℂ[X]) (n : ℕ) :
    a.toLaurent.coeff (n : ℤ) = a.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  change (Finsupp.mapDomain Nat.castEmbedding a.toFinsupp.coeff) (Nat.castEmbedding n) = _
  rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
  rfl

private theorem lineObstruction (a b a' : ℂ[X])
    (hglue : a.toLaurent = LaurentPolynomial.T 1 *
      a'.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)))
    (hquartic : Polynomial.C 4 * a + Polynomial.X ^ 3 * (Polynomial.C 4 * b) =
      Polynomial.X ^ 2) : False := by
  have ha : a.coeff 2 = 0 := by
    rw [← toLaurentCoeff, hglue]
    exact reverseCoeff a' 1 2 (by decide)
  have hc := congrArg (fun p : ℂ[X] => p.coeff 2) hquartic
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, ha, mul_zero, zero_add] at hc
  rw [mul_comm, Polynomial.coeff_mul_X_pow'] at hc
  norm_num [Polynomial.coeff_X_pow] at hc

private theorem quarticNoLift (v t w : DualNumber (ℂ[X])) (a' : ℂ[X])
    (hv : v.fst = 1) (ht : t.fst = Polynomial.X) (hw : w.fst = Polynomial.X)
    (hglue : v.snd.toLaurent = LaurentPolynomial.T 1 *
      a'.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)))
    (hquartic : 1 - v ^ 4 + t ^ 4 - w ^ 4 + DualNumber.eps * v * t * w = 0) :
    False := by
  apply lineObstruction v.snd (w.snd - t.snd) a' hglue
  have h := congrArg TrivSqZeroExt.snd hquartic
  simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
    TrivSqZeroExt.snd_zero, pow_succ, pow_zero, one_mul, DualNumber.snd_mul,
    TrivSqZeroExt.fst_mul, hv, ht, hw, DualNumber.fst_eps, DualNumber.snd_eps,
    mul_one, zero_mul, one_mul, zero_add] at h
  rw [show (Polynomial.C 4 : ℂ[X]) = 4 by exact map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 4]
  linear_combination -h

end

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_145476

private lemma specialPoint_dualProjection :
    specialPoint ≫ dualProjection = 𝟙 ComplexBase := by
  rw [specialPoint, dualProjection, ← Spec.map_comp, ← Spec.map_id]
  congr 1

private theorem existsLiftOfTrivialOn {X P : Scheme.{0}} {p : P ⟶ ComplexBase}
    {j : X ⟶ P} (D : EmbeddedDeformation p j) (U : D.total.Opens)
    (h : D.trivialOn U) :
    let V := D.specialFiber ⁻¹ᵁ U
    let v := V.ι ≫ j ≫ p
    let i := pullback.lift (𝟙 V.toScheme) (v ≫ specialPoint)
      (by simp [specialPoint_dualProjection])
    ∃ f : pullback v dualProjection ⟶ D.total,
      f ≫ D.toBase = pullback.snd v dualProjection ∧
      i ≫ f = V.ι ≫ D.specialFiber := by
  dsimp only
  let V := D.specialFiber ⁻¹ᵁ U
  let v := V.ι ≫ j ≫ p
  let i : V.toScheme ⟶ pullback v dualProjection :=
    pullback.lift (𝟙 V.toScheme) (v ≫ specialPoint)
      (by simp [specialPoint_dualProjection])
  change ∃ f : pullback v dualProjection ⟶ D.total,
    f ≫ D.toBase = pullback.snd v dualProjection ∧ i ≫ f = V.ι ≫ D.specialFiber
  obtain ⟨e, he⟩ := h
  change U.toScheme ≅ pullback v dualProjection at e
  change e.hom ≫ pullback.snd v dualProjection = U.ι ≫ D.toBase at he
  let d : V.toScheme ⟶ pullback v dualProjection :=
    (D.specialFiber ∣_ U) ≫ e.hom
  have hd : d ≫ pullback.snd v dualProjection = v ≫ specialPoint := by
    dsimp only [d]
    rw [Category.assoc, he, morphismRestrict_ι_assoc]
    change V.ι ≫ D.specialFiber ≫ D.toBase = V.ι ≫ (j ≫ p) ≫ specialPoint
    rw [D.fiberSquare.w]
  let a : V.toScheme ⟶ V.toScheme := d ≫ pullback.fst v dualProjection
  have ha : a ≫ v = v := by
    dsimp only [a]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hd,
      Category.assoc, specialPoint_dualProjection, Category.comp_id]
  let g : pullback v dualProjection ⟶ pullback v dualProjection :=
    pullback.lift (pullback.fst v dualProjection ≫ a) (pullback.snd v dualProjection)
      (by rw [Category.assoc, ha, pullback.condition])
  have hg : i ≫ g = d := by
    apply pullback.hom_ext
    · dsimp only [g, i, a]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.id_comp]
    · dsimp only [g, i]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hd]
  have hei : e.inv ≫ U.ι ≫ D.toBase = pullback.snd v dualProjection :=
    (Iso.inv_comp_eq e).2 he.symm
  refine ⟨g ≫ e.inv ≫ U.ι, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hei]
    exact pullback.lift_snd _ _ _
  · rw [← Category.assoc, hg]
    dsimp only [d]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact morphismRestrict_ι D.specialFiber U

private theorem finiteComplementOfProper {X : Scheme.{0}} (f : X ⟶ ComplexBase)
    [IsProper f] (A V : X.Opens) (hA : IsAffineOpen A)
    (h : (V : Set X)ᶜ ⊆ A) : ((V : Set X)ᶜ).Finite := by
  let Z : TopologicalSpace.Closeds X := ⟨(V : Set X)ᶜ, V.2.isClosed_compl⟩
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hr : Set.range I.subschemeι = (V : Set X)ᶜ := by
    rw [I.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  have hl : Set.range I.subschemeι ⊆ Set.range A.ι := by
    rwa [hr, Scheme.Opens.range_ι]
  let g := IsOpenImmersion.lift A.ι I.subschemeι hl
  have hg : g ≫ A.ι = I.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have : IsClosedImmersion (g ≫ A.ι) := by rw [hg]; infer_instance
  have : IsClosedImmersion g := IsClosedImmersion.of_comp g A.ι
  have : IsAffine A.toScheme := hA
  have : IsAffine I.subscheme := isAffine_of_isAffineHom g
  have : IsAffineHom (I.subschemeι ≫ f) := isAffineHom_of_isAffine _
  have : IsFinite (I.subschemeι ≫ f) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hf := Scheme.Hom.finite_preimage_singleton (I.subschemeι ≫ f) (default : ComplexBase)
  have hu : (I.subschemeι ≫ f) ⁻¹' {default} = Set.univ := by
    ext x
    exact iff_true_intro (Subsingleton.elim _ _)
  rw [hu] at hf
  rw [← hr, ← Set.image_univ]
  exact hf.image _

open DirectSum
open scoped DirectSum

section

variable {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable (I : Ideal A)

private def quotientGrading (i : ℕ) : AddSubgroup (A ⧸ I) :=
  (AddSubgroup.ofClass (𝒜 i)).map (Ideal.Quotient.mk I).toAddMonoidHom

private def quotientComponent (i : ℕ) : 𝒜 i →+ quotientGrading 𝒜 I i :=
  ((Ideal.Quotient.mk I).toAddMonoidHom.comp (AddSubgroup.ofClass (𝒜 i)).subtype).codRestrict _
    (fun x ↦ ⟨x, x.property, rfl⟩)

omit [GradedRing 𝒜] in
private lemma quotientComponent_surjective (i : ℕ) :
    Function.Surjective (quotientComponent 𝒜 I i) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

omit [GradedRing 𝒜] in
private lemma quotientRecompose :
    (DirectSum.coeAddMonoidHom (quotientGrading 𝒜 I)).comp
        (DFinsupp.mapRange.addMonoidHom (quotientComponent 𝒜 I)) =
      (Ideal.Quotient.mk I).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom 𝒜) := by
  apply DirectSum.addHom_ext
  intro i x
  simp only [AddMonoidHom.comp_apply]
  rw [DFinsupp.mapRange.addMonoidHom_apply]
  change DirectSum.coeAddMonoidHom _ (DFinsupp.mapRange
    (fun i x ↦ quotientComponent 𝒜 I i x) _ (DFinsupp.single (β := fun j ↦ 𝒜 j) i x)) = _
  rw [DFinsupp.mapRange_single]
  change DirectSum.coeAddMonoidHom _ (DirectSum.of _ i (quotientComponent 𝒜 I i x)) = _
  rw [DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
  rfl

private lemma quotientGrading_internal (hI : I.IsHomogeneous 𝒜) :
    DirectSum.IsInternal (quotientGrading 𝒜 I) := by
  let q := DFinsupp.mapRange.addMonoidHom (quotientComponent 𝒜 I)
  have hq : Function.Surjective q :=
    (DFinsupp.mapRange_surjective _ (fun i ↦ (quotientComponent 𝒜 I i).map_zero)).2
      (quotientComponent_surjective 𝒜 I)
  have hcomp (x : ⨁ i, 𝒜 i) :
      DirectSum.coeAddMonoidHom (quotientGrading 𝒜 I) (q x) =
        Ideal.Quotient.mk I (DirectSum.coeAddMonoidHom 𝒜 x) :=
    DFunLike.congr_fun (quotientRecompose 𝒜 I) x
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hq y
    have hx : DirectSum.coeAddMonoidHom 𝒜 x ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((hcomp x).symm.trans hy)
    have hp (i : ℕ) : (x i : A) ∈ I := by
      have hp := hI i hx
      change (DirectSum.decompose 𝒜 ((DirectSum.decompose 𝒜).symm x) i : A) ∈ I at hp
      simpa only [Equiv.apply_symm_apply] using hp
    ext i
    change Ideal.Quotient.mk I (x i : A) = (↑((0 : ⨁ i, quotientGrading 𝒜 I i) i) : A ⧸ I)
    rw [DFinsupp.zero_apply, ZeroMemClass.coe_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp i)
  · intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨q (DirectSum.decompose 𝒜 a), (hcomp _).trans (congrArg (Ideal.Quotient.mk I) ((DirectSum.decompose 𝒜).left_inv a))⟩

private noncomputable abbrev quotientGradedRing (hI : I.IsHomogeneous 𝒜) :
    GradedRing (quotientGrading 𝒜 I) where
  __ := (quotientGrading_internal 𝒜 I hI).chooseDecomposition
  one_mem := ⟨1, SetLike.GradedOne.one_mem, (Ideal.Quotient.mk I).map_one⟩
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.mul_mem_graded ha hb, map_mul (Ideal.Quotient.mk I) a b⟩

private def quotientGradedHom : 𝒜 →+*ᵍ quotientGrading 𝒜 I where
  __ := Ideal.Quotient.mk I
  map_mem := fun h ↦ ⟨_, h, rfl⟩

end

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Graded

section

variable {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)

private theorem irrelevant_le_of_component_surjective
    (hf : ∀ (i : ℕ) (b : B), b ∈ ℬ i → ∃ a ∈ 𝒜 i, f a = b) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  refine (HomogeneousIdeal.irrelevant_le ℬ).mpr fun i hi b hb ↦ ?_
  obtain ⟨a, ha, rfl⟩ := hf i b hb
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi ha)

private theorem away_surjective_of_component_surjective
    (hf : ∀ (i : ℕ) (b : B), b ∈ ℬ i → ∃ a ∈ 𝒜 i, f a = b)
    {i : ℕ} {s : A} (hs : s ∈ 𝒜 i) :
    Function.Surjective (Away.map f s) := by
  intro x
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (map_mem f hs) x
  obtain ⟨a, ha, he⟩ := hf (n • i) b hb
  refine ⟨Away.mk 𝒜 hs n a ha, ?_⟩
  rw [Away.map_mk]
  subst b
  rfl

private theorem val_away_map_mk {i : ℕ} {s : A} (hs : s ∈ 𝒜 i)
    (n : ℕ) (p : A) (hp : p ∈ 𝒜 (n • i)) :
    (Away.map f s (Away.mk 𝒜 hs n p hp)).val =
      Localization.mk (f p) (⟨f s ^ n, n, rfl⟩ : Submonoid.powers (f s)) := by
  rw [Away.map_mk]
  rfl

private theorem projMap_isClosedImmersion_of_component_surjective
    (hf : ∀ (i : ℕ) (b : B), b ∈ ℬ i → ∃ a ∈ 𝒜 i, f a = b) :
    IsClosedImmersion (Proj.map f (irrelevant_le_of_component_surjective f hf)) := by
  let g := Proj.map f (irrelevant_le_of_component_surjective f hf)
  let C := Proj.affineOpenCover 𝒜
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun i ↦ (C.f i).opensRange) C.openCover.iSup_opensRange
  intro i
  have hs := i.2.2
  have hi := i.1.2
  let s : A := i.2
  change IsClosedImmersion (g ∣_ ((Proj.affineOpenCover 𝒜).f i).opensRange)
  have hU : ((Proj.affineOpenCover 𝒜).f i).opensRange = Proj.basicOpen 𝒜 s :=
    Proj.opensRange_awayι 𝒜 s hs hi
  rw [hU]
  let eA := Proj.basicOpenIsoSpec 𝒜 s hs hi
  let eB := Proj.basicOpenIsoSpec ℬ (f s) (map_mem f hs) hi
  have he : eB.inv ≫ (g ∣_ Proj.basicOpen 𝒜 s) =
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ eA.inv := by
    apply (cancel_mono (Proj.basicOpen 𝒜 s).ι).mp
    calc
      (eB.inv ≫ (g ∣_ Proj.basicOpen 𝒜 s)) ≫ (Proj.basicOpen 𝒜 s).ι =
          eB.inv ≫ ((g ∣_ Proj.basicOpen 𝒜 s) ≫ (Proj.basicOpen 𝒜 s).ι) :=
        Category.assoc _ _ _
      _ = eB.inv ≫ ((g ⁻¹ᵁ Proj.basicOpen 𝒜 s).ι ≫ g) :=
        congrArg (fun k ↦ eB.inv ≫ k) (morphismRestrict_ι g (Proj.basicOpen 𝒜 s))
      _ = (eB.inv ≫ (g ⁻¹ᵁ Proj.basicOpen 𝒜 s).ι) ≫ g :=
        (Category.assoc _ _ _).symm
      _ = Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ (eA.inv ≫ (Proj.basicOpen 𝒜 s).ι) :=
        Proj.awayι_comp_map f (irrelevant_le_of_component_surjective f hf) hi s hs
      _ = _ := (Category.assoc _ _ _).symm
  have hg : (g ∣_ Proj.basicOpen 𝒜 s) =
      eB.hom ≫ Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ eA.inv :=
    (Iso.inv_comp_eq eB).mp he
  rw [hg]
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Away.map f s))
    (away_surjective_of_component_surjective f hf hs)
  have : IsIso eB.hom := eB.isIso_hom
  have : IsIso eA.inv := eA.isIso_inv
  exact IsClosedImmersion.comp eB.hom _

end


section

open MvPolynomial

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private noncomputable def equationIdeal {R σ : Type} [CommRing R] (F : MvPolynomial σ R) :
    Ideal (MvPolynomial σ R) := Ideal.span {F}

private lemma equationIdeal_homogeneous {R σ : Type} [CommRing R]
    {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (equationIdeal F).IsHomogeneous (homogeneousSubmodule σ R) := by
  apply Ideal.homogeneous_span
  intro x hx
  obtain rfl : x = F := hx
  exact ⟨d, hF⟩

private noncomputable def hypersurface {R σ : Type} [CommRing R]
    {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) : Scheme.{0} :=
  letI := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F)
    (equationIdeal_homogeneous hF)
  Proj (quotientGrading (homogeneousSubmodule σ R) (equationIdeal F))

private noncomputable def hypersurfaceEmbedding {R σ : Type} [CommRing R]
    {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) :
    hypersurface hF ⟶ Proj (homogeneousSubmodule σ R) :=
  letI := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F)
    (equationIdeal_homogeneous hF)
  let q := quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal F)
  Proj.map q (irrelevant_le_of_component_surjective q fun _ _ hb ↦ hb)

private theorem hypersurfaceEmbedding_closed {R σ : Type} [CommRing R]
    {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) :
    IsClosedImmersion (hypersurfaceEmbedding hF) := by
  let := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F)
    (equationIdeal_homogeneous hF)
  let q := quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal F)
  exact projMap_isClosedImmersion_of_component_surjective q fun i b hb ↦ hb

private noncomputable def diagonalQuartic (R : Type) [CommRing R] : MvPolynomial (Fin 4) R :=
  X 0 ^ 4 - X 1 ^ 4 + X 2 ^ 4 - X 3 ^ 4

private theorem diagonalQuartic_homogeneous (R : Type) [CommRing R] :
    (diagonalQuartic R).IsHomogeneous 4 :=
  (((isHomogeneous_X_pow 0 4).sub (isHomogeneous_X_pow 1 4)).add
    (isHomogeneous_X_pow 2 4)).sub (isHomogeneous_X_pow 3 4)

private noncomputable def perturbedQuartic : MvPolynomial (Fin 4) (DualNumber ℂ) :=
  diagonalQuartic (DualNumber ℂ) + MvPolynomial.C DualNumber.eps * (X 0 * X 1 * X 2 * X 3)

private theorem perturbedQuartic_homogeneous : perturbedQuartic.IsHomogeneous 4 := by
  have h : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 :
      MvPolynomial (Fin 4) (DualNumber ℂ)).IsHomogeneous 4 :=
    (((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul
      (isHomogeneous_X _ 2)).mul (isHomogeneous_X _ 3)
  exact (diagonalQuartic_homogeneous _).add (h.C_mul DualNumber.eps)

end

private theorem ext_of_schemeDominant {W X Y S : Scheme.{0}} {f g : X ⟶ Y}
    (s : Y ⟶ S) [IsSeparated s] (h : f ≫ s = g ≫ s)
    (ι : W ⟶ X) [IsSchemeTheoreticallyDominant ι] (hι : ι ≫ f = ι ≫ g) : f = g := by
  let X' := Over.mk (f ≫ s)
  let Y' := Over.mk s
  let W' := Over.mk (ι ≫ (f ≫ s))
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g h.symm
  let ι' : W' ⟶ X' := Over.homMk ι
  have : IsSeparated Y'.hom := ‹_›
  have hy : ι' ≫ f' = ι' ≫ g' := by
    ext1
    exact hι
  let e := (equalizer.ι f' g').left
  let k := (equalizer.lift ι' hy).left
  have hk : k ≫ e = ι := congrArg (fun a : W' ⟶ X' ↦ a.left) (equalizer.lift_ι ι' hy)
  have : IsClosedImmersion e := isClosedImmersion_equalizer_ι_left _ _
  have he : e.ker = ⊥ := by
    have hh : (k.ker).map e = ⊥ := by rw [← Scheme.Hom.ker_comp, hk, ι.ker_eq_bot]
    have hle : (⊥ : (equalizer f' g').left.IdealSheafData).map e ≤ k.ker.map e :=
      Scheme.IdealSheafData.map_mono e bot_le
    simpa only [Scheme.IdealSheafData.map_bot, hh, le_bot_iff] using hle
  have : IsIso e := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr he
  apply (cancel_epi e).mp
  exact congrArg (fun a : equalizer f' g' ⟶ Y' ↦ a.left) (equalizer.condition f' g')

private lemma fstDual_surjective :
    Function.Surjective (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom :=
  fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩

private theorem specialPoint_closed : IsClosedImmersion specialPoint :=
  IsClosedImmersion.spec_of_surjective _ fstDual_surjective

private theorem specialPoint_surjective : Surjective specialPoint := by
  constructor
  apply Set.range_eq_univ.mp
  change Set.range (PrimeSpectrum.comap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) = Set.univ
  rw [_root_.range_comap_of_surjective _ _ fstDual_surjective,
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro x hx
  have hh : x = TrivSqZeroExt.inr x.snd :=
    (TrivSqZeroExt.mem_kerIdeal_iff_inr ℂ ℂ x).mp hx
  change IsNilpotent x
  exact ⟨2, by rw [hh, pow_two, TrivSqZeroExt.inr_mul_inr]⟩

private theorem fiberHomeomorph {X T : Scheme.{0}} {v : X ⟶ ComplexBase}
    {f : T ⟶ DualBase} {i : X ⟶ T} (h : IsPullback i v f specialPoint) :
    IsHomeomorph i := by
  have : IsClosedImmersion i :=
    MorphismProperty.of_isPullback h.flip specialPoint_closed
  have : Surjective i :=
    MorphismProperty.of_isPullback h.flip specialPoint_surjective
  exact isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isClosedEmbedding.isEmbedding, i.surjective⟩

open MvPolynomial in
private theorem projectiveProjection_proper (n : ℕ) : IsProper (projectiveProjection n) := by
  let 𝒜 := homogeneousSubmodule (Fin (n + 1)) ℂ
  let : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
  let c : ℂ →+* 𝒜 0 :=
    { toFun := fun r ↦ ⟨C r, isHomogeneous_C _ r⟩
      map_one' := Subtype.ext (map_one C)
      map_mul' a b := Subtype.ext (map_mul C a b)
      map_zero' := Subtype.ext (map_zero C)
      map_add' a b := Subtype.ext (map_add C a b) }
  have hc : Function.Bijective c := by
    constructor
    · intro a b h
      have h' := congrArg
        (fun p : 𝒜 0 ↦ (p : MvPolynomial (Fin (n + 1)) ℂ).constantCoeff) h
      change (C a : MvPolynomial (Fin (n + 1)) ℂ).constantCoeff = (C b).constantCoeff at h'
      simpa only [constantCoeff_C] using h' 
    · intro p
      have h := p.property
      change (p : MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous 0 at h
      have h' := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (p := (p : MvPolynomial (Fin (n + 1)) ℂ))).mpr h)
      exact ⟨_, Subtype.ext h'.symm⟩
  let e := RingEquiv.ofBijective c hc
  let g := algebraMap (𝒜 0) (MvPolynomial (Fin (n + 1)) ℂ)
  have hcomp : g.comp c = algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ) := rfl
  have hft : g.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := c)
    rw [hcomp, RingHom.finiteType_algebraMap]
    infer_instance
  have : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (n + 1)) ℂ) :=
    (RingHom.finiteType_algebraMap.mp hft)
  change IsProper (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom c))
  have : IsIso (CommRingCat.ofHom c) := by exact e.toCommRingCatIso.isIso_hom
  infer_instance


private theorem proj_isIntegral_of_domain {A σ : Type} [CommRing A] [IsDomain A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {d : ℕ} (hd : 0 < d) {s : A} (hs : s ∈ 𝒜 d) (hns : s ≠ 0) : IsIntegral (Proj 𝒜) := by
  let x : ProjectiveSpectrum 𝒜 := ⟨⊥, Ideal.isPrime_bot, fun h ↦ hns (by
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hs)
    change s ∈ (⊥ : Ideal A) at hm
    exact Ideal.mem_bot.mp hm)⟩
  have hcl : closure ({x} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    apply (ProjectiveSpectrum.le_iff_mem_closure 𝒜 x y).mp
    change ⊥ ≤ y.asHomogeneousIdeal
    exact bot_le
  have hi : IrreducibleSpace (Proj 𝒜) := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum 𝒜))
    rw [← hcl]
    exact isIrreducible_singleton.closure
  let C := Proj.affineOpenCover 𝒜
  have hr : IsReduced (Proj 𝒜) := by
    apply (IsReduced.iff_of_openCover _ C.openCover).mpr
    intro i
    let a : A := i.2
    change IsReduced (Spec (CommRingCat.of (Away 𝒜 a)))
    apply (affine_isReduced_iff _).mpr
    by_cases ha : a = 0
    · have : Subsingleton (Away 𝒜 a) :=
        HomogeneousLocalization.subsingleton 𝒜 (show (0 : A) ∈ Submonoid.powers a by
          rw [← ha]
          exact Submonoid.mem_powers _)
      infer_instance
    · have : IsDomain (Localization.Away a) := Localization.Away.isDomain ha
      exact isReduced_of_injective (algebraMap (Away 𝒜 a) (Localization.Away a))
        (HomogeneousLocalization.val_injective _)
  exact isIntegral_of_irreducibleSpace_of_isReduced _


section

open IsLocalization IsLocalization.Away

private lemma injective_algebraMap_away_of_basis {ι R A : Type*}
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    (B : Module.Basis ι R A) {r : R} (hr : r ≠ 0)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away (algebraMap R A r) S] :
    Function.Injective (algebraMap A S) := by
  apply IsLocalization.injective (M := Submonoid.powers (algebraMap R A r))
  rintro _ ⟨n, rfl⟩
  change (algebraMap R A r) ^ n ∈ nonZeroDivisors A
  rw [← map_pow, mem_nonZeroDivisors_iff_left]
  intro x hx
  rw [← Algebra.smul_def] at hx
  apply B.repr.injective
  ext i
  have hi := DFunLike.congr_fun (congrArg B.repr hx) i
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hi ⊢
  exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ hr)

private theorem existsUnique_free_away_glue {ι R A : Type*}
    [CommRing R] [IsDomain R] [DecompositionMonoid R] [CommRing A] [Algebra R A]
    [Fintype ι] (B : Module.Basis ι R A) {r s : R} (hr : r ≠ 0) (hs : s ≠ 0)
    (hrel : IsRelPrime r s)
    (x : Localization.Away (algebraMap R A r)) (y : Localization.Away (algebraMap R A s))
    (hxy : awayToAwayRight (P := Localization.Away ((algebraMap R A r) * (algebraMap R A s)))
        (algebraMap R A r) (algebraMap R A s) x =
      awayToAwayLeft (algebraMap R A s) (algebraMap R A r) y) :
    ∃! c : A, algebraMap A _ c = x ∧ algebraMap A _ c = y := by
  let f := algebraMap R A r
  let g := algebraMap R A s
  let X := Localization.Away f
  let Y := Localization.Away g
  let W := Localization.Away (f * g)
  let ρ := awayToAwayRight (S := X) (P := W) f g
  let σ := awayToAwayLeft (S := Y) (P := W) g f
  change ρ x = σ y at hxy
  let := Classical.decEq ι
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f (S := X) x
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj g (S := Y) y
  rw [← map_pow] at ha hb
  have hW : Function.Injective (algebraMap A W) := by
    have : IsLocalization.Away (algebraMap R A (r * s)) W := by
      rw [map_mul]
      exact inferInstanceAs (IsLocalization.Away (f * g) W)
    exact injective_algebraMap_away_of_basis B (mul_ne_zero hr hs) W
  have hcross : g ^ m * a = f ^ n * b := by
    apply hW
    have ha' : ρ x * algebraMap A W (f ^ n) = algebraMap A W a := by
      simpa only [map_mul, ρ, awayToAwayRight_eq] using congrArg ρ ha
    have hb' : σ y * algebraMap A W (g ^ m) = algebraMap A W b := by
      simpa only [map_mul, σ, awayToAwayLeft_eq] using congrArg σ hb
    rw [map_mul, map_mul, ← ha', ← hb', hxy]
    ac_rfl
  have hcoeff (i : ι) : r ^ n ∣ B.repr a i := by
    have h := DFunLike.congr_fun (congrArg B.repr hcross) i
    change B.repr (algebraMap R A s ^ m * a) i =
      B.repr (algebraMap R A r ^ n * b) i at h
    rw [← map_pow, ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def] at h
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    exact (hrel.pow (m := n) (n := m)).dvd_of_dvd_mul_left ⟨B.repr b i, h⟩
  choose c hc using hcoeff
  let d := B.equivFun.symm c
  have had : a = f ^ n * d := by
    apply B.equivFun.injective
    funext i
    change B.repr a i = B.repr (algebraMap R A r ^ n * d) i
    rw [← map_pow, ← Algebra.smul_def]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hd : B.repr d i = c i := by
      change B.equivFun (B.equivFun.symm c) i = c i
      rw [B.equivFun.apply_symm_apply]
    rw [hd]
    exact hc i
  have hbd : b = g ^ m * d := by
    have h : g ^ m * d * f ^ n = b * f ^ n := calc
      _ = g ^ m * (f ^ n * d) := by ac_rfl
      _ = f ^ n * b := by rw [← had, hcross]
      _ = _ := mul_comm _ _
    apply injective_algebraMap_away_of_basis B hr X
    apply (IsLocalization.map_units X (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)).mul_right_cancel
    simpa only [map_mul] using congrArg (algebraMap A X) h.symm
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · apply (IsLocalization.map_units X (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)).mul_right_cancel
    simpa only [had, map_mul, mul_comm (algebraMap A X (f ^ n))] using ha.symm
  · apply (IsLocalization.map_units Y (⟨g ^ m, m, rfl⟩ : Submonoid.powers g)).mul_right_cancel
    simpa only [hbd, map_mul, mul_comm (algebraMap A Y (g ^ m))] using hb.symm
  · intro e he
    exact injective_algebraMap_away_of_basis B hr X (he.1.trans (by
      apply (IsLocalization.map_units X (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)).mul_right_cancel
      simpa only [had, map_mul, mul_comm (algebraMap A X (f ^ n))] using ha))

end

section

open MvPolynomial

private lemma eval₂_scaled_homogeneous {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (g : σ → S) (u : S) {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    eval₂Hom f (fun j ↦ g j * u) p = eval₂Hom f g p * u ^ n := by
  simp only [coe_eval₂Hom, eval₂_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hp.degree_eq_sum_deg_support hd, mul_assoc]

section

variable (R σ : Type*) [CommRing R] [DecidableEq σ] (i : σ)


noncomputable local instance : GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private noncomputable def dehomEval : (MvPolynomial σ R) →+* (MvPolynomial {j : σ // j ≠ i} R) :=
  eval₂Hom C (fun j ↦ if h : j = i then 1 else X ⟨j, h⟩)

private lemma dehomEval_X_self : dehomEval R σ i (X i) = 1 := by
  simp [dehomEval]

private noncomputable def dehomFrom : Away (homogeneousSubmodule σ R) (X i) →+* (MvPolynomial {j : σ // j ≠ i} R) :=
  (Localization.awayLift (dehomEval R σ i) (X i)
    (isUnit_iff_exists_inv.mpr ⟨1, by rw [dehomEval_X_self, mul_one]⟩)).comp
      (algebraMap (Away (homogeneousSubmodule σ R) (X i)) (Localization.Away (X i : MvPolynomial σ R)))

private lemma dehomFrom_mk (n : ℕ) (p : (MvPolynomial σ R)) (hp : p.IsHomogeneous n) :
    dehomFrom R σ i (Away.mk (homogeneousSubmodule σ R) (isHomogeneous_X R i) n p (by simpa using hp)) =
      dehomEval R σ i p := by
  have hx : dehomEval R σ i (X i) * 1 = 1 := by
    rw [dehomEval_X_self, mul_one]
  change Localization.awayLift (dehomEval R σ i) (X i)
    (isUnit_iff_exists_inv.mpr ⟨1, hx⟩)
      (Localization.mk p ⟨X i ^ n, n, rfl⟩) = dehomEval R σ i p
  rw [Localization.awayLift_mk _ _ p 1 hx n, one_pow, mul_one]

private noncomputable def dehomConstant : R →+* (homogeneousSubmodule σ R) 0 where
  toFun r := ⟨C r, isHomogeneous_C σ r⟩
  map_one' := Subtype.ext (map_one C)
  map_mul' a b := Subtype.ext (map_mul C a b)
  map_zero' := Subtype.ext (map_zero C)
  map_add' a b := Subtype.ext (map_add C a b)

private noncomputable def dehomTo : (MvPolynomial {j : σ // j ≠ i} R) →+* Away (homogeneousSubmodule σ R) (X i) :=
  eval₂Hom ((fromZeroRingHom (homogeneousSubmodule σ R) _).comp (dehomConstant R σ))
    (fun j ↦ Away.mk (homogeneousSubmodule σ R) (isHomogeneous_X R i) 1 (X j.val)
      (by simpa using isHomogeneous_X R j.val))

private lemma dehomLeft : Function.LeftInverse (dehomFrom R σ i) (dehomTo R σ i) := by
  suffices h : (dehomFrom R σ i).comp (dehomTo R σ i) = RingHom.id (MvPolynomial {j : σ // j ≠ i} R) from
    fun q ↦ DFunLike.congr_fun h q
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, dehomTo, eval₂Hom_C, RingHom.id_apply]
    change dehomFrom R σ i (Away.mk (homogeneousSubmodule σ R) (isHomogeneous_X R i) 0 (C r)
      (isHomogeneous_C σ r)) = C r
    rw [dehomFrom_mk R σ i 0 _ (isHomogeneous_C σ r)]
    simp [dehomEval]
  · intro j
    simp only [RingHom.comp_apply, dehomTo, eval₂Hom_X', RingHom.id_apply]
    rw [dehomFrom_mk R σ i 1 _ (isHomogeneous_X R j.val)]
    simp [dehomEval, j.property]

private lemma dehomRight : Function.RightInverse (dehomFrom R σ i) (dehomTo R σ i) := by
  intro z
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (homogeneousSubmodule σ R) (isHomogeneous_X R i) z
  rw [dehomFrom_mk R σ i n p (by simpa using hp)]
  apply HomogeneousLocalization.val_injective
  let α : (MvPolynomial σ R) →+* (Localization.Away (X i : MvPolynomial σ R)) := algebraMap (MvPolynomial σ R) (Localization.Away (X i : MvPolynomial σ R))
  let x : Submonoid.powers (X i : (MvPolynomial σ R)) := ⟨X i, Submonoid.mem_powers _⟩
  let u : (Localization.Away (X i : MvPolynomial σ R)) := IsLocalization.mk' (Localization.Away (X i : MvPolynomial σ R)) 1 x
  have hx : u * α (X i) = 1 := by
    dsimp [u, α, x]
    rw [IsLocalization.mk'_spec, map_one]
  have hconstant (r : R) :
      ((fromZeroRingHom (homogeneousSubmodule σ R) (Submonoid.powers (X i : (MvPolynomial σ R)))) (dehomConstant R σ r)).val =
        α (C r) := by
    change Localization.mk (C r) 1 = _
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    change α (C r) = α (C r) * α 1
    rw [map_one, mul_one]
  have hvar (j : {j : σ // j ≠ i}) :
      (Away.mk (homogeneousSubmodule σ R) (isHomogeneous_X R i) 1 (X j.val)
        (by simpa using isHomogeneous_X R j.val)).val =
        α (X j.val) * u := by
    change Localization.mk (X j.val) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : (MvPolynomial σ R))) =
      α (X j.val) * u
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    change α (X j.val) = α (X j.val) * u * α (X i ^ 1)
    rw [pow_one, mul_assoc, hx, mul_one]
  let k : (MvPolynomial σ R) →+* (Localization.Away (X i : MvPolynomial σ R)) := eval₂Hom (α.comp C) (fun j ↦ α (X j) * u)
  have hcomp : (algebraMap (Away (homogeneousSubmodule σ R) (X i)) (Localization.Away (X i : MvPolynomial σ R))).comp
      ((dehomTo R σ i).comp (dehomEval R σ i)) = k := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [k, dehomEval, dehomTo, hconstant]
    · intro j
      by_cases h : j = i
      · subst j
        simp [k, dehomEval, mul_comm (α (X i)) u, hx]
      · simp [k, dehomEval, dehomTo, h]
        exact hvar ⟨j, h⟩
  have hk : eval₂Hom (α.comp C) (fun j ↦ α (X j)) = α := by
    apply MvPolynomial.ringHom_ext <;> intro t <;> simp
  change ((algebraMap (Away (homogeneousSubmodule σ R) (X i)) (Localization.Away (X i : MvPolynomial σ R))).comp
    ((dehomTo R σ i).comp (dehomEval R σ i))) p = _
  rw [hcomp]
  calc
    k p = α p * u ^ n := by
      dsimp only [k]
      rw [eval₂_scaled_homogeneous _ _ _ (by simpa using hp), hk]
    _ = _ := by
      change α p * u ^ n = Localization.mk p (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : (MvPolynomial σ R)))
      rw [Localization.mk_eq_mk', IsLocalization.eq_mk'_iff_mul_eq]
      change α p * u ^ n * α (X i ^ n) = α p
      rw [map_pow, mul_assoc, ← mul_pow, hx, one_pow, mul_one]

private noncomputable def dehomEquiv : Away (homogeneousSubmodule σ R) (X i) ≃+* (MvPolynomial {j : σ // j ≠ i} R) :=
  RingEquiv.ofRingHom (dehomFrom R σ i) (dehomTo R σ i)
    (RingHom.ext (dehomLeft R σ i)) (RingHom.ext (dehomRight R σ i))

end

end

section

open MvPolynomial HomogeneousLocalization

section

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

variable (R σ : Type) [CommRing R] [DecidableEq σ] (i : σ)

variable (F : MvPolynomial σ R) {d : ℕ} (hF : F.IsHomogeneous d)

private theorem quotientChart_ker :
    letI := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
    RingHom.ker ((Away.map (quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal (R := R) (σ := σ) F)) (X i : MvPolynomial σ R)).comp (dehomTo R σ i)) =
      Ideal.span {dehomEval R σ i F} := by
  let := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
  apply le_antisymm
  · intro b hb
    change Away.map (quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal (R := R) (σ := σ) F)) (X i) (dehomTo R σ i b) = 0 at hb
    obtain ⟨n, p, hp, he⟩ := Away.mk_surjective (homogeneousSubmodule σ R) (isHomogeneous_X R i) (dehomTo R σ i b)
    rw [← he] at hb
    have hval := (val_away_map_mk _ (isHomogeneous_X R i) n p hp).symm.trans
      ((congrArg HomogeneousLocalization.val hb).trans HomogeneousLocalization.val_zero)
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hval
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hval
    change Ideal.Quotient.mk (equationIdeal F) (X i) ^ k * Ideal.Quotient.mk (equationIdeal F) p = 0 at hk
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hk
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hk
    have h := congrArg (dehomEval R σ i) hr
    rw [map_mul, map_pow, dehomEval_X_self, one_pow, one_mul, map_mul] at h
    have hb' : b = dehomEval R σ i p := by
      rw [← dehomLeft R σ i b, ← he, dehomFrom_mk R σ i n p (by simpa using hp)]
    rw [hb']
    exact Ideal.mem_span_singleton.mpr ⟨_, h⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    change Away.map (quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal (R := R) (σ := σ) F)) (X i) (dehomTo R σ i (dehomEval R σ i F)) = 0
    let w := Away.mk (homogeneousSubmodule σ R) (isHomogeneous_X R i) d F (by simpa using hF)
    have hw : dehomFrom R σ i w = dehomEval R σ i F := dehomFrom_mk R σ i d F hF
    rw [← hw, dehomRight R σ i w]
    have hzero : (quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal (R := R) (σ := σ) F)) F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)
    change Away.map (quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal (R := R) (σ := σ) F)) (X i) (Away.mk (homogeneousSubmodule σ R) (isHomogeneous_X R i) d F (by simpa using hF)) = 0
    apply HomogeneousLocalization.val_injective
    refine (val_away_map_mk _ (isHomogeneous_X R i) d F (by simpa using hF)).trans ?_
    rw [HomogeneousLocalization.val_zero, hzero, Localization.mk_zero]

private noncomputable abbrev quotientChartEquiv :
    letI := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
    (MvPolynomial {j : σ // j ≠ i} R ⧸ Ideal.span {dehomEval R σ i F}) ≃+* Away (quotientGrading (homogeneousSubmodule σ R) (equationIdeal F)) ((quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal (R := R) (σ := σ) F)) (X i)) := by
  letI := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
  exact (Ideal.quotEquivOfEq (quotientChart_ker R σ i F hF).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      ((away_surjective_of_component_surjective (quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal (R := R) (σ := σ) F)) (fun _ _ hb ↦ hb) (isHomogeneous_X R i)).comp
        (dehomRight R σ i).surjective))

end

end

section

open Polynomial
open scoped Polynomial

private theorem pencilNoLift (v t w b c : DualNumber (ℂ[X])) (a : ℂ)
    (v' b' : ℂ[X])
    (hv : v.fst = 1) (ht : t.fst = X) (hw : w.fst = X)
    (hb : b.fst = C a) (hc : c.fst = C a)
    (hvg : v.snd.toLaurent = LaurentPolynomial.T 1 *
      v'.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)))
    (hbg : (b.snd - c.snd).toLaurent = LaurentPolynomial.T 1 *
      b'.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)))
    (hF : 1 - v ^ 4 + t ^ 4 - w ^ 4 + b ^ 4 - c ^ 4 +
      DualNumber.eps * v * t * w = 0) : False := by
  have hv₂ : v.snd.coeff 2 = 0 := by
    rw [← toLaurentCoeff, hvg]
    exact reverseCoeff v' 1 2 (by decide)
  have hb₂ : (b.snd - c.snd).coeff 2 = 0 := by
    rw [← toLaurentCoeff, hbg]
    exact reverseCoeff b' 1 2 (by decide)
  have h := congrArg TrivSqZeroExt.snd hF
  simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
    TrivSqZeroExt.snd_zero, pow_succ, pow_zero, one_mul, DualNumber.snd_mul,
    TrivSqZeroExt.fst_mul, hv, ht, hw, hb, hc, DualNumber.fst_eps, DualNumber.snd_eps,
    mul_one, zero_mul, one_mul, zero_add] at h
  have he : C 4 * v.snd + X ^ 3 * (C 4 * (w.snd - t.snd)) -
      C (4 * a ^ 3) * (b.snd - c.snd) = X ^ 2 := by
    rw [map_mul, map_pow, show (C 4 : ℂ[X]) = 4 by exact map_ofNat (C : ℂ →+* ℂ[X]) 4]
    linear_combination -h
  have h₂ := congrArg (fun p : ℂ[X] ↦ p.coeff 2) he
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    hv₂, hb₂, mul_zero, zero_add, sub_zero] at h₂
  rw [mul_comm, Polynomial.coeff_mul_X_pow'] at h₂
  norm_num [Polynomial.coeff_X_pow] at h₂

end

section

open MvPolynomial HomogeneousLocalization TopologicalSpace.Opens

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private theorem varMem (R : Type) [CommRing R] {σ : Type} (i : σ) :
    X i ∈ homogeneousSubmodule σ R 1 := isHomogeneous_X R i

private theorem irrelevant_le_vars (R σ : Type) [CommRing R] :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)).toIdeal ≤
      Ideal.span (Set.range (X : σ → MvPolynomial σ R)) := by
  refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun n hn p hp ↦ ?_
  change p.IsHomogeneous n at hp
  change p ∈ idealOfVars σ R
  rw [← pow_one (idealOfVars σ R), mem_pow_idealOfVars_iff]
  intro m hm
  have hmdegree : Finsupp.degree m = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hm)
  rw [hmdegree]
  exact hn

private theorem vars_cover (R σ : Type) [CommRing R] :
    ⨆ i : σ, Proj.basicOpen (homogeneousSubmodule σ R) (X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ (irrelevant_le_vars R σ)

private noncomputable def polynomialProjection (R σ : Type) [CommRing R] :
    Proj (homogeneousSubmodule σ R) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (dehomConstant R σ))

variable {R σ : Type} [CommRing R] [DecidableEq σ]

private abbrev chartRing (R σ : Type) [CommRing R] (i : σ) :=
  MvPolynomial {j : σ // j ≠ i} R

private noncomputable abbrev polynomialChart (i : σ) :
    Spec (CommRingCat.of (chartRing R σ i)) ⟶ Proj (homogeneousSubmodule σ R) :=
  Spec.map (CommRingCat.ofHom (dehomFrom R σ i)) ≫
    Proj.awayι (homogeneousSubmodule σ R) (X i) (varMem R i) (by decide)

private theorem polynomialChart_open (i : σ) :
    IsOpenImmersion (polynomialChart (R := R) i) := by
  have : IsIso (CommRingCat.ofHom (dehomFrom R σ i)) := (dehomEquiv R σ i).toCommRingCatIso.isIso_hom
  let : IsIso (Spec.map (CommRingCat.ofHom (dehomFrom R σ i))) := inferInstance
  exact IsOpenImmersion.comp (Spec.map (CommRingCat.ofHom (dehomFrom R σ i)))
    (Proj.awayι _ (X i) (varMem R i) (by decide))

private theorem polynomialChart_range (i : σ) :
    letI := polynomialChart_open (R := R) i
    (polynomialChart (R := R) i).opensRange = Proj.basicOpen (homogeneousSubmodule σ R) (X i) := by
  have : IsIso (CommRingCat.ofHom (dehomFrom R σ i)) := (dehomEquiv R σ i).toCommRingCatIso.isIso_hom
  change (Spec.map (CommRingCat.ofHom (dehomFrom R σ i)) ≫ _).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

private theorem polynomialChart_proj (i : σ) :
    polynomialChart (R := R) i ≫ polynomialProjection R σ =
      Spec.map (CommRingCat.ofHom (C : R →+* chartRing R σ i)) := by
  change (Spec.map (CommRingCat.ofHom (dehomFrom R σ i)) ≫ Proj.awayι _ _ _ _) ≫ (Proj.toSpecZero _ ≫ _) = _
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc _ _ (varMem R i) (by decide), ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change dehomFrom R σ i ((fromZeroRingHom _ _) (dehomConstant R σ a)) = C a
  rw [show (fromZeroRingHom _ _) (dehomConstant R σ a) =
      Away.mk (homogeneousSubmodule σ R) (varMem R i) 0 (C a)
        (isHomogeneous_C σ a) by rfl]
  rw [dehomFrom_mk R σ i 0 _ (isHomogeneous_C σ a)]
  simp [dehomEval]

variable {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d)

private noncomputable abbrev hypersurfaceChart (i : σ) :
    Spec (CommRingCat.of (chartRing R σ i ⧸ Ideal.span {dehomEval R σ i F})) ⟶ hypersurface hF :=
  letI := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
  let q := quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal F)
  Spec.map (CommRingCat.ofHom (quotientChartEquiv R σ i F hF).symm.toRingHom) ≫
    Proj.awayι (quotientGrading (homogeneousSubmodule σ R) (equationIdeal F))
      (q (X i)) (q.map_mem (varMem R i)) (by decide)

private theorem hypersurfaceChart_open (i : σ) :
    IsOpenImmersion (hypersurfaceChart hF i) := by
  let := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
  let : IsIso (CommRingCat.ofHom (quotientChartEquiv R σ i F hF).symm.toRingHom) :=
    (quotientChartEquiv R σ i F hF).symm.toCommRingCatIso.isIso_hom
  let : IsIso (Spec.map (CommRingCat.ofHom (quotientChartEquiv R σ i F hF).symm.toRingHom)) := inferInstance
  let q := quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal F)
  exact IsOpenImmersion.comp (Spec.map (CommRingCat.ofHom (quotientChartEquiv R σ i F hF).symm.toRingHom))
    (Proj.awayι _ (q (X i)) (q.map_mem (varMem R i)) (by decide))

private theorem hypersurfaceChart_range (i : σ) :
    letI := hypersurfaceChart_open hF i
    letI := polynomialChart_open (R := R) i
    (hypersurfaceChart hF i).opensRange =
      hypersurfaceEmbedding hF ⁻¹ᵁ (polynomialChart (R := R) i).opensRange := by
  let := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
  let : IsIso (CommRingCat.ofHom (quotientChartEquiv R σ i F hF).symm.toRingHom) :=
    (quotientChartEquiv R σ i F hF).symm.toCommRingCatIso.isIso_hom
  rw [polynomialChart_range]
  let q := quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal F)
  change (Spec.map (CommRingCat.ofHom (quotientChartEquiv R σ i F hF).symm.toRingHom) ≫
    Proj.awayι _ (q (X i)) (q.map_mem (varMem R i)) (by decide)).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
  rfl

private theorem hypersurfaceChart_embedding (i : σ) :
    hypersurfaceChart hF i ≫ hypersurfaceEmbedding hF =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {dehomEval R σ i F}))) ≫
        polynomialChart (R := R) i := by
  let := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
  change (Spec.map (CommRingCat.ofHom (quotientChartEquiv R σ i F hF).symm.toRingHom) ≫ Proj.awayι _ _ _ _) ≫ Proj.map _ _ = _ ≫ (Spec.map (CommRingCat.ofHom (dehomFrom R σ i)) ≫ Proj.awayι _ _ _ _)
  rw [Category.assoc, Proj.awayι_comp_map, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  case hs => exact varMem R i
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (quotientChartEquiv R σ i F hF).symm (Away.map _ _ a) =
    Ideal.Quotient.mk _ (dehomFrom R σ i a)
  apply (quotientChartEquiv R σ i F hF).injective
  rw [RingEquiv.apply_symm_apply]
  have h := (dehomRight R σ i) a
  conv_lhs => rw [← h]
  rfl

private noncomputable abbrev hypersurfaceChartCover : (hypersurface hF).OpenCover where
  I₀ := σ
  X i := Spec (CommRingCat.of (chartRing R σ i ⧸ Ideal.span {dehomEval R σ i F}))
  f i := hypersurfaceChart hF i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, hypersurfaceChart_open hF⟩
    intro x
    have hx : hypersurfaceEmbedding hF x ∈ (⊤ : (Proj (homogeneousSubmodule σ R)).Opens) := trivial
    rw [← vars_cover R σ, mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, ?_⟩
    let := hypersurfaceChart_open hF i
    change x ∈ (hypersurfaceChart hF i).opensRange
    rw [hypersurfaceChart_range, polynomialChart_range]
    exact hi

end

section

open MvPolynomial

private noncomputable def polyQuotMap {R S σ : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (F : MvPolynomial σ R) :
    (MvPolynomial σ R ⧸ Ideal.span {F}) →+* (MvPolynomial σ S ⧸ Ideal.span {map f F}) :=
  Ideal.quotientMap _ (map f) (by rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span rfl)

private noncomputable def polyQuotC {R σ : Type} [CommRing R] (F : MvPolynomial σ R) :
    R →+* (MvPolynomial σ R ⧸ Ideal.span {F}) :=
  (Ideal.Quotient.mk _).comp C

private theorem isPushout_polyQuotMap {R S σ : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (F : MvPolynomial σ R) :
    IsPushout (CommRingCat.ofHom (polyQuotC F)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (polyQuotMap f F)) (CommRingCat.ofHom (polyQuotC (map f F))) := by
  let I : Ideal (MvPolynomial σ R) := Ideal.span {F}
  let J : Ideal (MvPolynomial σ S) := Ideal.span {map f F}
  have w : CommRingCat.ofHom (polyQuotC F) ≫ CommRingCat.ofHom (polyQuotMap f F) =
      CommRingCat.ofHom f ≫ CommRingCat.ofHom (polyQuotC (map f F)) := by
    ext r
    simp [polyQuotC, polyQuotMap]
  let descend (T : PushoutCocone (CommRingCat.ofHom (polyQuotC F)) (CommRingCat.ofHom f)) :
      CommRingCat.of (MvPolynomial σ S ⧸ J) ⟶ T.pt := by
    let h := eval₂Hom T.inr.hom (fun i ↦ T.inl.hom (Ideal.Quotient.mk I (X i)))
    have hF : h (map f F) = 0 := by
      have hh : h.comp (map f) = T.inl.hom.comp (Ideal.Quotient.mk I) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          have H := congrArg (fun m : CommRingCat.of R ⟶ T.pt ↦ m.hom r) T.condition
          simpa [h, polyQuotC] using H.symm
        · intro i
          simp [h]
      change (h.comp (map f)) F = 0
      have hz : Ideal.Quotient.mk I F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hh, RingHom.comp_apply, hz, map_zero]
    have hk : J ≤ RingHom.ker h := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hF
    exact CommRingCat.ofHom (Ideal.Quotient.lift J h (fun _ hp ↦ hk hp))
  have hdesc (T : PushoutCocone (CommRingCat.ofHom (polyQuotC F)) (CommRingCat.ofHom f))
      (p : MvPolynomial σ S) :
      (descend T).hom (Ideal.Quotient.mk J p) =
        eval₂Hom T.inr.hom (fun i ↦ T.inl.hom (Ideal.Quotient.mk I (X i))) p := rfl
  have hmap (p : MvPolynomial σ R) :
      polyQuotMap f F (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J (map f p) := rfl
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _ descend ?_ ?_ ?_⟩⟩
  · intro T
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change (descend T).hom (polyQuotMap f F (Ideal.Quotient.mk I (C r))) = _
      rw [hmap, map_C, hdesc, eval₂Hom_C]
      exact (congrArg (fun m : CommRingCat.of R ⟶ T.pt ↦ m.hom r) T.condition).symm
    · intro i
      change (descend T).hom (polyQuotMap f F (Ideal.Quotient.mk I (X i))) = _
      rw [hmap, map_X, hdesc, eval₂Hom_X']
      rfl
  · intro T
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    change (descend T).hom (Ideal.Quotient.mk J (C t)) = T.inr.hom t
    rw [hdesc, eval₂Hom_C]
  · intro T m hl hr
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro t
      change m.hom (Ideal.Quotient.mk J (C t)) = (descend T).hom (Ideal.Quotient.mk J (C t))
      rw [hdesc, eval₂Hom_C]
      exact congrArg (fun m : CommRingCat.of S ⟶ T.pt ↦ m.hom t) hr
    · intro i
      have H := congrArg (fun m : CommRingCat.of (MvPolynomial σ R ⧸ I) ⟶ T.pt ↦
        m.hom (Ideal.Quotient.mk I (X i))) hl
      change m.hom (polyQuotMap f F (Ideal.Quotient.mk I (X i))) = _ at H
      rw [hmap, map_X] at H
      change m.hom (Ideal.Quotient.mk J (X i)) = (descend T).hom (Ideal.Quotient.mk J (X i))
      rw [hdesc, eval₂Hom_X']
      exact H


end

section

open MvPolynomial

private lemma one_sub_pow_of_sq_zero {B : Type*} [CommRing B] {x : B}
    (hx : x ^ 2 = 0) (n : ℕ) : (1 - x) ^ n = 1 - (n : B) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (n : B) * hx

private theorem smooth_scaled_hypersurface {R σ : Type*} [CommRing R] [Finite σ]
    (a e : R) (ha : IsUnit (4 * a)) (he : IsNilpotent e)
    (H K : MvPolynomial σ R) {n : ℕ} (hH : H.IsHomogeneous 4) (hK : K.IsHomogeneous n) :
    Algebra.Smooth R (MvPolynomial σ R ⧸ Ideal.span {C a + H + C e * K}) := by
  classical
  let P := MvPolynomial σ R
  let F : P := C a + H + C e * K
  let I : Ideal P := Ideal.span {F}
  let f := Ideal.Quotient.mkₐ R I
  change Algebra.Smooth R (P ⧸ I)
  refine ⟨?_, Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_singleton F))⟩
  apply (Algebra.FormallySmooth.iff_split_surjection f Ideal.Quotient.mk_surjective).mpr
  let B := P ⧸ (RingHom.ker f.toRingHom) ^ 2
  let q : P →ₐ[R] B := Ideal.Quotient.mkₐ R _
  let g : B →ₐ[R] P ⧸ I := f.kerSquareLift
  have hq (p : P) : g (q p) = f p := rfl
  have hqF : (q F) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (show F ∈ RingHom.ker f.toRingHom from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)) 2
  have hF : f F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let D : B := 4 * q H + (n : B) * (q (C e) * q K)
  have hD : D = - q (C (4 * a)) + (4 * q F + ((n : B) - 4) * q (C e) * q K) := by
    simp only [D, F, map_add, map_mul, map_ofNat]
    ring
  have hDunit : IsUnit D := by
    rw [hD]
    have hnq : IsNilpotent (q F) := ⟨2, hqF⟩
    have hne : IsNilpotent (q (C e)) := (he.map C).map q
    have hn : IsNilpotent (4 * q F + ((n : B) - 4) * q (C e) * q K) :=
      (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_left hnq)
        ((Commute.all _ _).isNilpotent_mul_right ((Commute.all _ _).isNilpotent_mul_left hne))
    exact hn.isUnit_add_left_of_commute ((ha.map (q.toRingHom.comp C)).neg) (Commute.all _ _)
  obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.mp hDunit
  let x := q F * d
  have hx : x ^ 2 = 0 := by rw [mul_pow, hqF, zero_mul]
  have hxD : D * x = q F := by
    dsimp [x]
    rw [mul_left_comm, hd, mul_one]
  let r : P →ₐ[R] B := aeval (fun i ↦ q (X i) * (1 - x))
  have hscale (p : P) (m : ℕ) (hp : p.IsHomogeneous m) :
      r p = q p * (1 - x) ^ m := by
    change eval₂Hom (algebraMap R B) (fun i ↦ q (X i) * (1 - x)) p = _
    rw [eval₂_scaled_homogeneous _ _ _ hp]
    congr 1
    suffices hh : eval₂Hom (algebraMap R B) (fun i ↦ q (X i)) = q.toRingHom from
      DFunLike.congr_fun hh p
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [eval₂Hom_C]
      exact (q.commutes c).symm
    · intro i
      simp
  have hrF : r F = 0 := by
    have hc (c : R) : r (C c) = q (C c) := (r.commutes c).trans (q.commutes c).symm
    simp only [F, map_add, map_mul, hc, hscale H 4 hH, hscale K n hK,
      one_sub_pow_of_sq_zero hx, Nat.cast_ofNat]
    have hp : q F = q (C a) + q H + q (C e) * q K := by simp [F]
    rw [show q (C a) + q H * (1 - 4 * x) + q (C e) * (q K * (1 - (n : B) * x)) =
      q F - D * x by dsimp [D]; linear_combination -hp]
    rw [hxD, sub_self]
  have hker : I ≤ RingHom.ker r.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact hrF
  let s := Ideal.Quotient.liftₐ I r (fun _ hp ↦ hker hp)
  refine ⟨s, Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ ?_)⟩
  change g (r (X i)) = f (X i)
  have hx' : g x = 0 := by simp [x, hq, hF]
  rw [show r (X i) = q (X i) * (1 - x) from MvPolynomial.aeval_X _ _]
  simp [hq, hx']

end

open MvPolynomial in
private theorem isPushout_polyMap {R S σ : Type} [CommRing R] [CommRing S]
    (f : R →+* S) :
    IsPushout (CommRingCat.ofHom (C : R →+* MvPolynomial σ R)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (map f : MvPolynomial σ R →+* MvPolynomial σ S))
      (CommRingCat.ofHom (C : S →+* MvPolynomial σ S)) := by
  have h : CommRingCat.ofHom (C : R →+* MvPolynomial σ R) ≫ CommRingCat.ofHom (map f) =
      CommRingCat.ofHom f ≫ CommRingCat.ofHom (C : S →+* MvPolynomial σ S) := by
    ext r
    simp
  let descend (T : PushoutCocone (CommRingCat.ofHom (C : R →+* MvPolynomial σ R))
      (CommRingCat.ofHom f)) : CommRingCat.of (MvPolynomial σ S) ⟶ T.pt :=
    CommRingCat.ofHom (eval₂Hom T.inr.hom (fun i ↦ T.inl.hom (X i)))
  refine ⟨⟨h⟩, ⟨PushoutCocone.IsColimit.mk _ descend ?_ ?_ ?_⟩⟩
  · intro T
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change eval₂Hom T.inr.hom (fun i ↦ T.inl.hom (X i)) (map f (C a)) = _
      rw [map_C, eval₂Hom_C]
      exact (congrArg (fun m : CommRingCat.of R ⟶ T.pt ↦ m.hom a) T.condition).symm
    · intro i
      change eval₂Hom T.inr.hom (fun j ↦ T.inl.hom (X j)) (map f (X i)) = _
      rw [map_X, eval₂Hom_X']
  · intro T
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    exact eval₂Hom_C _ _ _
  · intro T m hl hr
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro s
      change m.hom (C s) = eval₂Hom T.inr.hom (fun j ↦ T.inl.hom (X j)) (C s)
      rw [eval₂Hom_C]
      exact congrArg (fun k : CommRingCat.of S ⟶ T.pt ↦ k.hom s) hr
    · intro i
      change m.hom (X i) = eval₂Hom T.inr.hom (fun j ↦ T.inl.hom (X j)) (X i)
      rw [eval₂Hom_X']
      simpa using congrArg (fun k : CommRingCat.of (MvPolynomial σ R) ⟶ T.pt ↦ k.hom (X i)) hl

section

private theorem isPullback_of_chart_squares {W X Y Z : Scheme.{0}}
    (f : W ⟶ X) (g : W ⟶ Y) (p : X ⟶ Z) (q : Y ⟶ Z)
    (C : X.OpenCover) (V : C.I₀ → Scheme.{0})
    (v : ∀ i, V i ⟶ W) (u : ∀ i, V i ⟶ C.X i)
    (h : ∀ i, IsPullback (u i) (v i) (C.f i) f)
    (h' : ∀ i, IsPullback (u i) (v i ≫ g) (C.f i ≫ p) q) :
    IsPullback f g p q := by
  apply Scheme.isPullback_of_openCover f g p q C
  intro i
  let e := (h i).flip.isoPullback
  refine (h' i).of_iso e (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · change u i = e.hom ≫ pullback.snd f (C.f i)
    exact (h i).flip.isoPullback_hom_snd.symm
  · change v i ≫ g = e.hom ≫ pullback.fst f (C.f i) ≫ g
    rw [← Category.assoc]
    exact congrArg (fun k ↦ k ≫ g) (h i).flip.isoPullback_hom_fst.symm
  · simp
  · simp

open MvPolynomial HomogeneousLocalization TopologicalSpace.Opens

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

variable {R S σ : Type} [CommRing R] [CommRing S]

private noncomputable def gradedPolyMap (f : R →+* S) :
    homogeneousSubmodule σ R →+*ᵍ homogeneousSubmodule σ S where
  __ := MvPolynomial.map f
  map_mem := fun hp ↦ (MvPolynomial.IsHomogeneous.map (by exact hp) f)

private theorem gradedPolyMap_irrelevant (f : R →+* S) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule σ S) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)).map (gradedPolyMap f) := by
  apply toIdeal_le_toIdeal_iff.mpr
  refine (irrelevant_le_vars S σ).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have h := Ideal.mem_map_of_mem (gradedPolyMap (σ := σ) f)
    (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule σ R)
      (Nat.zero_lt_succ 0) (varMem R i))
  exact (MvPolynomial.map_X f i) ▸ h

private noncomputable abbrev polynomialMap (f : R →+* S) :
    Proj (homogeneousSubmodule σ S) ⟶ Proj (homogeneousSubmodule σ R) :=
  Proj.map (gradedPolyMap f) (gradedPolyMap_irrelevant f)

variable [DecidableEq σ]

private theorem dehomEval_natural (f : R →+* S) (i : σ) :
    (dehomEval S σ i).comp (MvPolynomial.map f) =
      (MvPolynomial.map f).comp (dehomEval R σ i) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [dehomEval]
  · intro j
    by_cases h : j = i <;> simp [dehomEval, h]

omit [DecidableEq σ] in
private theorem awayPolyMap_transport (f : R →+* S) (i : σ)
    {x : MvPolynomial σ S} (hx : (gradedPolyMap f) (X i) = x)
    (hx₁ : x ∈ homogeneousSubmodule σ S 1) :
    ∃ k : Away (homogeneousSubmodule σ R) (X i) →+* Away (homogeneousSubmodule σ S) x,
      (∀ (n : ℕ) (p : MvPolynomial σ R) (hp : p ∈ homogeneousSubmodule σ R (n • 1)),
        k (Away.mk _ (varMem R i) n p hp) =
          Away.mk _ hx₁ n (MvPolynomial.map f p) ((gradedPolyMap f).map_mem hp)) ∧
      Proj.awayι _ x hx₁ (by decide) ≫ polynomialMap f =
        Spec.map (CommRingCat.ofHom k) ≫ Proj.awayι _ (X i) (varMem R i) (by decide) := by
  subst x
  exact ⟨Away.map (gradedPolyMap f) (X i),
    fun n p hp ↦ Away.map_mk (gradedPolyMap f) (X i) (varMem R i) n p hp,
    Proj.awayι_comp_map (gradedPolyMap f) (gradedPolyMap_irrelevant f)
      (Nat.zero_lt_succ 0) (X i) (varMem R i)⟩

private theorem polynomialChart_map (f : R →+* S) (i : σ) :
    polynomialChart (R := S) i ≫ polynomialMap f =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map f)) ≫ polynomialChart (R := R) i := by
  obtain ⟨k, hk, h⟩ := awayPolyMap_transport f i (MvPolynomial.map_X _ _) (varMem S i)
  have hring : (dehomFrom S σ i).comp k = (MvPolynomial.map f).comp (dehomFrom R σ i) := by
    apply RingHom.ext
    intro a
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (homogeneousSubmodule σ R) (varMem R i) a
    simp only [RingHom.comp_apply]
    have hpR : p.IsHomogeneous n := by simpa using hp
    rw [hk n p hp, dehomFrom_mk S σ i n _ (hpR.map f), dehomFrom_mk R σ i n _ hpR]
    exact DFunLike.congr_fun (dehomEval_natural f i) p
  change (Spec.map (CommRingCat.ofHom (dehomFrom S σ i)) ≫ Proj.awayι _ (X i) (varMem S i) (by decide)) ≫
      Proj.map _ _ = Spec.map _ ≫ (Spec.map (CommRingCat.ofHom (dehomFrom R σ i)) ≫
        Proj.awayι _ (X i) (varMem R i) (by decide))
  rw [Category.assoc, h, ← Category.assoc, ← Spec.map_comp,
    ← Category.assoc (Spec.map (CommRingCat.ofHom (MvPolynomial.map f))) _ _, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext hring

private noncomputable abbrev polynomialChartCover (R σ : Type) [CommRing R] [DecidableEq σ] :
    (Proj (homogeneousSubmodule σ R)).OpenCover where
  I₀ := σ
  X i := Spec (CommRingCat.of (chartRing R σ i))
  f i := polynomialChart i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, polynomialChart_open⟩
    intro x
    have hx : x ∈ (⊤ : (Proj (homogeneousSubmodule σ R)).Opens) := trivial
    rw [← vars_cover R σ, mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, ?_⟩
    let := polynomialChart_open (R := R) i
    change x ∈ (polynomialChart (R := R) i).opensRange
    rw [polynomialChart_range]
    exact hi

set_option maxHeartbeats 400000 in
private theorem polynomialMap_isPullback (f : R →+* S) :
    IsPullback (polynomialMap (σ := σ) f) (polynomialProjection S σ)
      (polynomialProjection R σ) (Spec.map (CommRingCat.ofHom f)) := by
  let A (i : σ) := Spec (CommRingCat.of (chartRing S σ i))
  let k (i : σ) : A i ⟶ (polynomialChartCover R σ).X i := Spec.map (CommRingCat.ofHom (MvPolynomial.map f))
  refine isPullback_of_chart_squares _ _ _ _ (polynomialChartCover R σ) A (fun i : σ ↦ polynomialChart (R := S) i) k ?_ ?_
  · intro i
    let := polynomialChart_open (R := R) i
    let := polynomialChart_open (R := S) i
    refine @IsOpenImmersion.isPullback _ _ _ _ (k i) (polynomialChart (R := S) i)
      (polynomialChart (R := R) i) (polynomialMap f) (polynomialChart_open i) (polynomialChart_open i)
      (polynomialChart_map f i) ?_
    rw [polynomialChart_range (R := R) i, polynomialChart_range (R := S) i]
    rw [Proj.map_preimage_basicOpen]
    exact congrArg (Proj.basicOpen (homogeneousSubmodule σ S)) (MvPolynomial.map_X f i)
  · intro i
    change IsPullback (k i) (polynomialChart (R := S) i ≫ polynomialProjection S σ)
      (polynomialChart (R := R) i ≫ polynomialProjection R σ) _
    rw [polynomialChart_proj (R := S) i, polynomialChart_proj (R := R) i]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_polyMap f)

end
section

open MvPolynomial HomogeneousLocalization

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

variable {R S σ : Type} [CommRing R] [CommRing S]
  {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) (f : R →+* S)

private noncomputable def gradedHypersurfaceMap :
    quotientGrading (homogeneousSubmodule σ R) (equationIdeal F) →+*ᵍ
      quotientGrading (homogeneousSubmodule σ S) (equationIdeal (MvPolynomial.map f F)) where
  __ := polyQuotMap f F
  map_mem := by
    rintro n _ ⟨p, hp, rfl⟩
    refine ⟨MvPolynomial.map f p, ?_, rfl⟩
    exact MvPolynomial.IsHomogeneous.map (by exact hp) f

private theorem gradedHypersurfaceMap_comp :
    (gradedHypersurfaceMap (F := F) f).comp
        (quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal F)) =
      (quotientGradedHom (homogeneousSubmodule σ S) (equationIdeal (MvPolynomial.map f F))).comp
        (gradedPolyMap f) := by
  ext p
  rfl

private theorem gradedHypersurfaceMap_irrelevant :
    letI := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
    letI := quotientGradedRing (homogeneousSubmodule σ S) (equationIdeal (MvPolynomial.map f F))
      (equationIdeal_homogeneous (hF.map f))
    HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant _).map (gradedHypersurfaceMap (F := F) f) := by
  let := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
  let := quotientGradedRing (homogeneousSubmodule σ S) (equationIdeal (MvPolynomial.map f F))
    (equationIdeal_homogeneous (hF.map f))
  let qR := quotientGradedHom (homogeneousSubmodule σ R) (equationIdeal F)
  let qS := quotientGradedHom (homogeneousSubmodule σ S) (equationIdeal (MvPolynomial.map f F))
  have h₁ : (HomogeneousIdeal.irrelevant _).map qR ≤ HomogeneousIdeal.irrelevant _ :=
    (HomogeneousIdeal.map_le_iff_le_comap qR).mpr
      ((HomogeneousIdeal.irrelevant_le _).mpr fun _ hi _ hm ↦
        HomogeneousIdeal.mem_irrelevant_of_mem _ hi (qR.map_mem hm))
  have h₂ := irrelevant_le_of_component_surjective qS (fun _ _ h ↦ h)
  have h₃ := HomogeneousIdeal.irrelevant_le_map_comp (gradedPolyMap_irrelevant (σ := σ) f) h₂
  have hh := (HomogeneousIdeal.map_mono (gradedHypersurfaceMap (F := F) f)) h₁
  rw [← HomogeneousIdeal.map_comp, gradedHypersurfaceMap_comp, HomogeneousIdeal.map_comp] at hh
  rw [HomogeneousIdeal.map_comp] at h₃
  exact h₃.trans hh

private noncomputable abbrev hypersurfaceMap : hypersurface (hF.map f) ⟶ hypersurface hF :=
  letI := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
  letI := quotientGradedRing (homogeneousSubmodule σ S) (equationIdeal (MvPolynomial.map f F))
    (equationIdeal_homogeneous (hF.map f))
  Proj.map (gradedHypersurfaceMap (F := F) f) (gradedHypersurfaceMap_irrelevant hF f)

private theorem hypersurfaceMap_embedding :
    hypersurfaceMap hF f ≫ hypersurfaceEmbedding hF =
      hypersurfaceEmbedding (hF.map f) ≫ polynomialMap f := by
  let := quotientGradedRing (homogeneousSubmodule σ R) (equationIdeal F) (equationIdeal_homogeneous hF)
  let := quotientGradedRing (homogeneousSubmodule σ S) (equationIdeal (MvPolynomial.map f F))
    (equationIdeal_homogeneous (hF.map f))
  change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _ ≫ Proj.map _ _
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1

private noncomputable abbrev hypersurfaceProjection (hF : F.IsHomogeneous d) :
    hypersurface hF ⟶ Spec (CommRingCat.of R) :=
  hypersurfaceEmbedding hF ≫ polynomialProjection R σ

variable [DecidableEq σ]

private theorem hypersurfaceChart_proj (i : σ) :
    hypersurfaceChart hF i ≫ hypersurfaceProjection hF =
      Spec.map (CommRingCat.ofHom (polyQuotC (dehomEval R σ i F))) := by
  change hypersurfaceChart hF i ≫ hypersurfaceEmbedding hF ≫ polynomialProjection R σ = _
  rw [← Category.assoc, hypersurfaceChart_embedding, Category.assoc, polynomialChart_proj, ← Spec.map_comp]
  rfl

private noncomputable def polyQuotMap' {τ : Type} (f : R →+* S) (F : MvPolynomial τ R)
    (E : MvPolynomial τ S) (h : MvPolynomial.map f F = E) :
    (MvPolynomial τ R ⧸ Ideal.span {F}) →+* (MvPolynomial τ S ⧸ Ideal.span {E}) :=
  Ideal.quotientMap _ (MvPolynomial.map f) (by
    rw [Ideal.span_singleton_le_iff_mem]
    change MvPolynomial.map f F ∈ Ideal.span {E}
    rw [h]
    exact Ideal.subset_span rfl)

private theorem isPushout_polyQuotMap' {τ : Type} (f : R →+* S) (F : MvPolynomial τ R)
    (E : MvPolynomial τ S) (h : MvPolynomial.map f F = E) :
    IsPushout (CommRingCat.ofHom (polyQuotC F)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (polyQuotMap' f F E h)) (CommRingCat.ofHom (polyQuotC E)) := by
  subst E
  exact isPushout_polyQuotMap f F

private noncomputable abbrev hypersurfaceChartMap (i : σ) :
    (chartRing R σ i ⧸ Ideal.span {dehomEval R σ i F}) →+*
      (chartRing S σ i ⧸ Ideal.span {dehomEval S σ i (MvPolynomial.map f F)}) :=
  polyQuotMap' f _ _ (DFunLike.congr_fun (dehomEval_natural f i) F).symm

private theorem hypersurfaceChartMap_isPushout (i : σ) :
    IsPushout (CommRingCat.ofHom (polyQuotC (dehomEval R σ i F))) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (hypersurfaceChartMap (F := F) f i))
      (CommRingCat.ofHom (polyQuotC (dehomEval S σ i (MvPolynomial.map f F)))) :=
  isPushout_polyQuotMap' f _ _ _

private theorem hypersurfaceChart_map (i : σ) :
    hypersurfaceChart (hF.map f) i ≫ hypersurfaceMap hF f =
      Spec.map (CommRingCat.ofHom (hypersurfaceChartMap (F := F) f i)) ≫ hypersurfaceChart hF i := by
  let := hypersurfaceEmbedding_closed hF
  apply (cancel_mono (hypersurfaceEmbedding hF)).mp
  let qR := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {dehomEval R σ i F})))
  let qS := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {dehomEval S σ i (MvPolynomial.map f F)})))
  let k := Spec.map (CommRingCat.ofHom (hypersurfaceChartMap (F := F) f i))
  let l := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := {j : σ // j ≠ i}) f))
  have hq : qS ≫ l = k ≫ qR := by
    dsimp [qS, qR, k, l]
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  calc
    _ = qS ≫ (polynomialChart (R := S) i ≫ polynomialMap f) := by
      rw [Category.assoc, hypersurfaceMap_embedding, ← Category.assoc (hypersurfaceChart (hF.map f) i),
        hypersurfaceChart_embedding, Category.assoc]
    _ = (qS ≫ l) ≫ polynomialChart (R := R) i := by rw [polynomialChart_map, Category.assoc]
    _ = _ := by rw [hq, Category.assoc, Category.assoc k, hypersurfaceChart_embedding]

private theorem hypersurfaceMap_isPullback :
    IsPullback (hypersurfaceMap hF f) (hypersurfaceProjection (hF.map f))
      (hypersurfaceProjection hF) (Spec.map (CommRingCat.ofHom f)) := by
  let A (i : σ) := Spec (CommRingCat.of (chartRing S σ i ⧸ Ideal.span {dehomEval S σ i (MvPolynomial.map f F)}))
  let k (i : σ) : A i ⟶ (hypersurfaceChartCover hF).X i := Spec.map (CommRingCat.ofHom (hypersurfaceChartMap (F := F) f i))
  refine isPullback_of_chart_squares _ _ _ _ (hypersurfaceChartCover hF) A (fun i : σ ↦ hypersurfaceChart (hF.map f) i) k ?_ ?_
  · intro i
    refine @IsOpenImmersion.isPullback _ _ _ _ (k i) (hypersurfaceChart (hF.map f) i)
      (hypersurfaceChart hF i) (hypersurfaceMap hF f) (hypersurfaceChart_open _ _) (hypersurfaceChart_open _ _)
      (hypersurfaceChart_map hF f i) ?_
    let := hypersurfaceChart_open hF i
    let := hypersurfaceChart_open (hF.map f) i
    let := polynomialChart_open (R := R) i
    let := polynomialChart_open (R := S) i
    rw [hypersurfaceChart_range, hypersurfaceChart_range, ← Scheme.Hom.comp_preimage,
      hypersurfaceMap_embedding, Scheme.Hom.comp_preimage, polynomialChart_range, polynomialChart_range,
      Proj.map_preimage_basicOpen]
    exact congrArg (fun z ↦ hypersurfaceEmbedding (hF.map f) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule σ S) z) (MvPolynomial.map_X f i)
  · intro i
    change IsPullback (k i) (hypersurfaceChart (hF.map f) i ≫ hypersurfaceProjection (hF.map f))
      (hypersurfaceChart hF i ≫ hypersurfaceProjection hF) _
    rw [hypersurfaceChart_proj (hF.map f) i, hypersurfaceChart_proj hF i]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (hypersurfaceChartMap_isPushout (F := F) f i)

end

section

open Polynomial

private lemma irreducible_quartic_of_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {c : R} (hc : Squarefree c) (hn : ¬ IsUnit c) :
    Irreducible (X ^ 4 - C c) := by
  obtain ⟨p, hp, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hn hc.ne_zero
  have hprime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp)
  have hmonic : (X ^ 4 - C c).Monic := monic_X_pow_sub_C _ (by decide)
  have hdegree : (X ^ 4 - C c).natDegree = 4 := natDegree_X_pow_sub_C
  have he : (X ^ 4 - C c).IsEisensteinAt (Ideal.span {p}) := by
    apply hmonic.isEisensteinAt_of_mem_of_notMem hprime.ne_top
    · intro j hj
      rw [hdegree] at hj
      rw [coeff_sub, coeff_X_pow, if_neg (by omega : j ≠ 4), zero_sub, Ideal.neg_mem_iff,
        coeff_C]
      split
      · exact Ideal.mem_span_singleton.mpr hdvd
      · exact Ideal.zero_mem _
    · rw [coeff_sub, coeff_X_pow, if_neg (by decide : 0 ≠ 4), zero_sub, Ideal.neg_mem_iff,
        coeff_C_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two]
      exact fun h ↦ hp.not_isUnit (hc p h)
  exact he.irreducible hprime hmonic.isPrimitive (by rw [hdegree]; decide)

private noncomputable def pencilQuartic (R : Type) [CommRing R] : MvPolynomial (Fin 6) R :=
  MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 - MvPolynomial.X 3 ^ 4 +
    MvPolynomial.X 4 ^ 4 - MvPolynomial.X 5 ^ 4

private theorem pencilQuartic_irreducible : Irreducible (pencilQuartic ℂ) := by
  let A := MvPolynomial (Fin 4) ℂ
  let K := FractionRing A
  let a : A := MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4 +
    MvPolynomial.X 2 ^ 4 - MvPolynomial.X 3 ^ 4
  have ha : a ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (fun i : Fin 4 ↦ if i = 0 then (1 : ℂ) else 0)) h
    norm_num [a, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide] at he
  have haK : algebraMap A K a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A K).ne ha
  let R := MvPolynomial (Fin 5) ℂ
  let F : R := MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 -
    MvPolynomial.X 3 ^ 4 + MvPolynomial.X 4 ^ 4
  let e : R ≃ₐ[ℂ] A[X] := MvPolynomial.finSuccEquiv ℂ 4
  let m : R →+* K[X] := (Polynomial.mapRingHom (algebraMap A K)).comp e.toRingHom
  have he : e F = X ^ 4 - C a := by
    have h1 : MvPolynomial.X (R := ℂ) (1 : Fin 5) = MvPolynomial.X (0 : Fin 4).succ := rfl
    have h2 : MvPolynomial.X (R := ℂ) (2 : Fin 5) = MvPolynomial.X (1 : Fin 4).succ := rfl
    have h3 : MvPolynomial.X (R := ℂ) (3 : Fin 5) = MvPolynomial.X (2 : Fin 4).succ := rfl
    have h4 : MvPolynomial.X (R := ℂ) (4 : Fin 5) = MvPolynomial.X (3 : Fin 4).succ := rfl
    have e0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have es (j : Fin 4) : e (MvPolynomial.X j.succ) = C (MvPolynomial.X j) :=
      MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (n := 4)
    simp only [F, h1, h2, h3, h4, map_add, map_sub, map_pow, e0, es]
    simp only [a, map_sub, map_add, map_pow]
    ring
  have hm : m F = X ^ 4 - C (algebraMap A K a) := by
    change Polynomial.map (algebraMap A K) (e F) = _
    rw [he]
    simp
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  have hsq : Squarefree (m F) := by
    rw [hm]
    exact (separable_X_pow_sub_C _ (n := 4) (by norm_num) haK).squarefree
  have hn : ¬ IsUnit (m F) := by
    intro h
    have hh := natDegree_eq_zero_of_isUnit h
    rw [hm, natDegree_X_pow_sub_C] at hh
    omega
  let E := MvPolynomial.finSuccEquiv ℂ 5
  have hE : E (pencilQuartic ℂ) = X ^ 4 - C F := by
    have h1 : MvPolynomial.X (R := ℂ) (1 : Fin 6) = MvPolynomial.X (0 : Fin 5).succ := rfl
    have h2 : MvPolynomial.X (R := ℂ) (2 : Fin 6) = MvPolynomial.X (1 : Fin 5).succ := rfl
    have h3 : MvPolynomial.X (R := ℂ) (3 : Fin 6) = MvPolynomial.X (2 : Fin 5).succ := rfl
    have h4 : MvPolynomial.X (R := ℂ) (4 : Fin 6) = MvPolynomial.X (3 : Fin 5).succ := rfl
    have h5 : MvPolynomial.X (R := ℂ) (5 : Fin 6) = MvPolynomial.X (4 : Fin 5).succ := rfl
    have e0 : E (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have es (j : Fin 5) : E (MvPolynomial.X j.succ) = C (MvPolynomial.X j) :=
      MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (n := 5)
    simp only [pencilQuartic, h1, h2, h3, h4, h5, map_add, map_sub, map_pow, e0, es]
    simp only [F, map_sub, map_add, map_pow]
    ring
  apply (MulEquiv.irreducible_iff E.toRingEquiv.toMulEquiv).mp
  change Irreducible (E (pencilQuartic ℂ))
  rw [hE]
  have hmonic : (X ^ 4 - C F).Monic := monic_X_pow_sub_C _ (by decide)
  have hm_inj : Function.Injective m :=
    (Polynomial.map_injective _ (IsFractionRing.injective A K)).comp e.injective
  apply hmonic.isPrimitive.irreducible_of_irreducible_map_of_injective hm_inj
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    using irreducible_quartic_of_squarefree hsq hn

open MvPolynomial in
private theorem pencilQuartic_homogeneous (R : Type) [CommRing R] :
    (pencilQuartic R).IsHomogeneous 4 :=
  (((((isHomogeneous_X_pow 0 4).sub (isHomogeneous_X_pow 1 4)).add
    (isHomogeneous_X_pow 2 4)).sub (isHomogeneous_X_pow 3 4)).add
    (isHomogeneous_X_pow 4 4)).sub (isHomogeneous_X_pow 5 4)

private noncomputable def pencilPerturbation {R : Type} [CommRing R] : MvPolynomial (Fin 6) R :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3

open MvPolynomial in
private theorem pencilPerturbation_homogeneous {R : Type} [CommRing R] :
    (pencilPerturbation : MvPolynomial (Fin 6) R).IsHomogeneous 4 :=
  (((isHomogeneous_X R 0).mul (isHomogeneous_X R 1)).mul
    (isHomogeneous_X R 2)).mul (isHomogeneous_X R 3)

private noncomputable def pencilDeformed : MvPolynomial (Fin 6) (DualNumber ℂ) :=
  pencilQuartic (DualNumber ℂ) + MvPolynomial.C DualNumber.eps * pencilPerturbation

private theorem pencilDeformed_homogeneous : pencilDeformed.IsHomogeneous 4 :=
  (pencilQuartic_homogeneous _).add (pencilPerturbation_homogeneous.C_mul _)

open MvPolynomial in
private theorem pencilDeformed_reduce :
    map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom pencilDeformed = pencilQuartic ℂ := by
  simp [pencilDeformed, pencilQuartic, pencilPerturbation]

end


section

open TensorProduct

private theorem eps_exact {R : Type*} [CommRing R] :
    Function.Exact
      ((DualNumber.eps : DualNumber R) • (LinearMap.id : DualNumber R →ₗ[DualNumber R] DualNumber R))
      ((DualNumber.eps : DualNumber R) • (LinearMap.id : DualNumber R →ₗ[DualNumber R] DualNumber R)) := by
  intro x
  change (DualNumber.eps : DualNumber R) * x = 0 ↔ ∃ y : DualNumber R, DualNumber.eps * y = x
  constructor
  · intro hx
    have h : x.fst = 0 := by
      simpa using congrArg TrivSqZeroExt.snd hx
    refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
    apply TrivSqZeroExt.ext <;> simp [h]
  · rintro ⟨y, rfl⟩
    rw [← mul_assoc, DualNumber.eps_mul_eps, zero_mul]

private theorem eps_exact_smul {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module (DualNumber R) M] [Module.Flat (DualNumber R) M] (x : M) :
    (DualNumber.eps : DualNumber R) • x = 0 ↔
      ∃ y : M, (DualNumber.eps : DualNumber R) • y = x := by
  let e := TensorProduct.lid (DualNumber R) M
  have h := Module.Flat.rTensor_exact M (eps_exact (R := R))
  have hl : (DualNumber.eps : DualNumber R) • (LinearMap.id : DualNumber R →ₗ[DualNumber R] DualNumber R) =
      DistribSMul.toLinearMap (DualNumber R) (DualNumber R) (DualNumber.eps : DualNumber R) := by
    apply LinearMap.ext
    intro y
    rfl
  rw [hl, LinearMap.rTensor_smul_action] at h
  constructor
  · intro hx
    have ht : (DualNumber.eps : DualNumber R) • e.symm x = 0 := by
      rw [← e.symm.map_smul, hx, e.symm.map_zero]
    obtain ⟨y, hy⟩ := (h (e.symm x)).mp (by simpa using ht)
    refine ⟨e y, ?_⟩
    rw [← e.map_smul]
    simpa using congrArg e hy
  · rintro ⟨y, rfl⟩
    simp [smul_smul]

private theorem eps_exact_mul {R A : Type*} [CommRing R] [CommRing A]
    [Algebra (DualNumber R) A] [Module.Flat (DualNumber R) A] (x : A) :
    algebraMap (DualNumber R) A DualNumber.eps * x = 0 ↔
      ∃ y : A, algebraMap (DualNumber R) A DualNumber.eps * y = x := by
  simpa only [Algebra.smul_def] using eps_exact_smul (R := R) x

section

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  (u : A →+* B) (r : B →+* C) (e : B)
  (hker : ∀ b, r b = 0 ↔ ∃ c, e * c = b)
  (hflat : ∀ b, e * b = 0 → r b = 0)

include hflat in
private theorem reduction_mul_unique {b c : B} (h : e * b = e * c) : r b = r c := by
  have h₀ : e * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp (by simpa only [map_sub] using hflat _ h₀)

private noncomputable def normalLift (a : RingHom.ker (r.comp u)) : B :=
  Classical.choose ((hker (u a)).mp a.property)

include hker in
private theorem normalLift_spec (a : RingHom.ker (r.comp u)) :
    e * normalLift u r e hker a = u a :=
  Classical.choose_spec ((hker (u a)).mp a.property)

private noncomputable def canonicalNormal :
    letI := (r.comp u).toAlgebra
    RingHom.ker (r.comp u) →ₗ[A] C := by
  letI := (r.comp u).toAlgebra
  refine
    { toFun := fun a ↦ r (normalLift u r e hker a)
      map_add' := ?_
      map_smul' := ?_ }
  · intro a b
    rw [← map_add]
    apply reduction_mul_unique r e hflat
    rw [normalLift_spec u r e hker, mul_add, normalLift_spec u r e hker,
      normalLift_spec u r e hker]
    exact map_add u _ _
  · intro a b
    change r (normalLift u r e hker (a • b)) = r (u a) * r (normalLift u r e hker b)
    rw [← map_mul]
    apply reduction_mul_unique r e hflat
    rw [normalLift_spec u r e hker, mul_left_comm, normalLift_spec u r e hker]
    change u (a * (b : A)) = u a * u (b : A)
    exact map_mul u _ _

end

open CategoryTheory CategoryTheory.Limits

private theorem isPushout_quotient_singleton {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f a})))
      (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {f a}) f
        (by rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span rfl))) := by
  let I : Ideal A := Ideal.span {a}
  let J : Ideal B := Ideal.span {f a}
  let q : A ⧸ I →+* B ⧸ J := Ideal.quotientMap J f
    (by rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span rfl)
  let m := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let φ := CommRingCat.ofHom f
  let ψ := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let χ := CommRingCat.ofHom q
  change IsPushout φ m ψ χ
  have w : φ ≫ ψ = m ≫ χ := rfl
  let descend (T : PushoutCocone φ m) : CommRingCat.of (B ⧸ J) ⟶ T.pt := by
    have h := congrArg (fun k : CommRingCat.of A ⟶ T.pt ↦ k.hom a) T.condition
    have h0 : Ideal.Quotient.mk I a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    change T.inl.hom (f a) = T.inr.hom (Ideal.Quotient.mk I a) at h
    rw [h0, map_zero] at h
    have hj : J ≤ RingHom.ker T.inl.hom := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact h
    exact CommRingCat.ofHom (Ideal.Quotient.lift J T.inl.hom (fun _ hp ↦ hj hp))
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _ descend ?_ ?_ ?_⟩⟩
  · intro T
    rfl
  · intro T
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact congrArg CommRingCat.Hom.hom T.condition
  · intro T k hl hr
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact congrArg CommRingCat.Hom.hom hl

private theorem reduction_kernel_of_pushout {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
    (α : DualNumber R →+* B) (β : R →+* C) (r : B →+* C)
    (h : IsPushout (CommRingCat.ofHom α) (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)
      (CommRingCat.ofHom r) (CommRingCat.ofHom β)) (b : B) :
    r b = 0 ↔ ∃ c, α DualNumber.eps * c = b := by
  let d := (TrivSqZeroExt.fstHom R R R).toRingHom
  have hd : Function.Surjective d := fun a ↦ ⟨TrivSqZeroExt.inl a, rfl⟩
  have hker : RingHom.ker d = Ideal.span {DualNumber.eps} := by
    ext x
    change x.fst = 0 ↔ _
    rw [Ideal.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      apply TrivSqZeroExt.ext <;> simp [hx]
    · rintro ⟨c, rfl⟩
      simp
  let e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hd)
  have he (x : DualNumber R) : e (Ideal.Quotient.mk (Ideal.span {DualNumber.eps}) x) = d x := rfl
  let hq := isPushout_quotient_singleton α DualNumber.eps
  let I : Ideal (DualNumber R) := Ideal.span {DualNumber.eps}
  let J : Ideal B := Ideal.span {α DualNumber.eps}
  let q : B →+* B ⧸ J := Ideal.Quotient.mk J
  let m : DualNumber R ⧸ I →+* B ⧸ J := Ideal.quotientMap J α
    (by rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span rfl)
  let βq := CommRingCat.ofHom (m.comp e.symm.toRingHom)
  have hq' : IsPushout (CommRingCat.ofHom α) (CommRingCat.ofHom d) (CommRingCat.ofHom q) βq := by
    refine hq.of_iso (.refl _) (.refl _) e.toCommRingCatIso (.refl _) ?_ ?_ ?_ ?_
    · simp
    · apply CommRingCat.hom_ext
      exact RingHom.ext he
    · simp
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change m a = m (e.symm (e a))
      rw [RingEquiv.symm_apply_apply]
  let E := hq'.isoIsPushout _ _ h
  have hE : CommRingCat.ofHom q ≫ E.hom = CommRingCat.ofHom r :=
    IsPushout.inl_isoIsPushout_hom _ _ hq' h
  have hEb := congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of C ↦ k.hom b) hE
  change E.hom.hom (Ideal.Quotient.mk J b) = r b at hEb
  have hEinj := (ConcreteCategory.bijective_of_isIso (C := CommRingCat) E.hom).1
  have hb : r b = 0 ↔ Ideal.Quotient.mk J b = 0 := by
    rw [← hEb]
    exact ⟨fun he ↦ hEinj (he.trans E.hom.hom.map_zero.symm), fun he ↦ he ▸ E.hom.hom.map_zero⟩
  rw [hb, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact exists_congr (fun c ↦ eq_comm)

end

section

open MvPolynomial

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private theorem smooth_of_chart_equation {R σ : Type} [CommRing R] [Finite σ] [DecidableEq σ]
    {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d)
    (h : ∀ i : σ, ∃ (a e : R) (H K : chartRing R σ i) (n : ℕ),
      IsUnit (4 * a) ∧ IsNilpotent e ∧ H.IsHomogeneous 4 ∧ K.IsHomogeneous n ∧
        dehomEval R σ i F = C a + H + C e * K) :
    Smooth (hypersurfaceEmbedding hF ≫ polynomialProjection R σ) := by
  refine HasRingHomProperty.of_source_openCover (P := @Smooth.{0}) (hypersurfaceChartCover hF) ?_
  intro i
  change σ at i
  change RingHom.Smooth ((hypersurfaceChart hF i ≫ hypersurfaceProjection hF).appTop.hom)
  rw [hypersurfaceChart_proj]
  let m := CommRingCat.ofHom (polyQuotC (dehomEval R σ i F))
  have hm : m.hom.Smooth := by
    obtain ⟨a, e, H, K, n, ha, he, hH, hK, heq⟩ := h i
    change RingHom.Smooth (polyQuotC (dehomEval R σ i F))
    rw [heq]
    exact RingHom.smooth_algebraMap.mpr (smooth_scaled_hypersurface a e ha he H K hH hK)
  let : Smooth (Spec.map m) := (HasRingHomProperty.Spec_iff (P := @Smooth.{0})).mpr hm
  have hs := (Spec.map m).smooth_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_top
  change RingHom.Smooth ((Spec.map m).app ⊤).hom
  rw [Scheme.Hom.app_eq_appLE]
  exact hs

private def pencilSign (R : Type) [CommRing R] (i : Fin 6) : R :=
  if i.val % 2 = 0 then 1 else -1

private theorem pencilQuartic_sum (R : Type) [CommRing R] :
    pencilQuartic R = ∑ j : Fin 6, C (pencilSign R j) * X j ^ 4 := by
  simp [pencilQuartic, pencilSign, Fin.sum_univ_succ]
  ring

private theorem dehom_pencilQuartic (R : Type) [CommRing R] (i : Fin 6) :
    ∃ H : chartRing R (Fin 6) i, H.IsHomogeneous 4 ∧
      dehomEval R (Fin 6) i (pencilQuartic R) = C (pencilSign R i) + H := by
  let H : chartRing R (Fin 6) i :=
    ∑ j ∈ Finset.univ.erase i, dehomEval R (Fin 6) i (C (pencilSign R j) * X j ^ 4)
  refine ⟨H, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    simpa [dehomEval, hji] using
      (isHomogeneous_C_mul_X_pow (pencilSign R j) (⟨j, hji⟩ : {j : Fin 6 // j ≠ i}) 4)
  · rw [pencilQuartic_sum, map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [map_mul, map_pow, dehomEval_X_self, one_pow, mul_one, add_comm]
    simp [dehomEval, H]

private theorem dehom_pencilPerturbation (R : Type) [CommRing R] (i : Fin 6) :
    ∃ n, (dehomEval R (Fin 6) i pencilPerturbation).IsHomogeneous n := by
  have hfactor (j : Fin 6) : ∃ n, (dehomEval R (Fin 6) i (X j)).IsHomogeneous n := by
    by_cases h : j = i
    · subst j
      exact ⟨0, by simpa [dehomEval_X_self] using (isHomogeneous_C {j : Fin 6 // j ≠ i} (1 : R))⟩
    · exact ⟨1, by simpa [dehomEval, h] using (isHomogeneous_X R (⟨j, h⟩ : {j : Fin 6 // j ≠ i}))⟩
  obtain ⟨n₀, h₀⟩ := hfactor 0
  obtain ⟨n₁, h₁⟩ := hfactor 1
  obtain ⟨n₂, h₂⟩ := hfactor 2
  obtain ⟨n₃, h₃⟩ := hfactor 3
  exact ⟨_, by simpa only [pencilPerturbation, map_mul] using ((h₀.mul h₁).mul h₂).mul h₃⟩

private theorem pencil_smooth :
    Smooth (hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) ≫ polynomialProjection ℂ (Fin 6)) := by
  apply smooth_of_chart_equation
  intro i
  obtain ⟨H, hH, hEq⟩ := dehom_pencilQuartic ℂ i
  refine ⟨pencilSign ℂ i, 0, H, 0, 0, ?_, ⟨1, by simp⟩, hH, isHomogeneous_zero _ _ _, by simpa using hEq⟩
  unfold pencilSign
  split <;> apply IsUnit.mk0 <;> norm_num

private theorem pencilDeformed_smooth :
    Smooth (hypersurfaceEmbedding pencilDeformed_homogeneous ≫ polynomialProjection (DualNumber ℂ) (Fin 6)) := by
  apply smooth_of_chart_equation
  intro i
  obtain ⟨H, hH, hEq⟩ := dehom_pencilQuartic (DualNumber ℂ) i
  obtain ⟨n, hK⟩ := dehom_pencilPerturbation (DualNumber ℂ) i
  refine ⟨pencilSign _ i, DualNumber.eps, H, _, n, ?_, ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩,
    hH, hK, ?_⟩
  · apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    unfold pencilSign
    have h4 : (4 : DualNumber ℂ).fst = 4 := TrivSqZeroExt.fst_natCast 4
    split <;> simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_neg, h4] <;>
      apply IsUnit.mk0 <;> norm_num
  · rw [pencilDeformed, map_add, map_mul, hEq]
    simp [dehomEval]

private theorem pencil_isIntegral : IsIntegral (hypersurface (pencilQuartic_homogeneous ℂ)) := by
  let F := pencilQuartic ℂ
  let G := homogeneousSubmodule (Fin 6) ℂ
  let I := equationIdeal F
  let q := quotientGradedHom G I
  let := quotientGradedRing G I (equationIdeal_homogeneous (pencilQuartic_homogeneous ℂ))
  have : I.IsPrime := (Ideal.span_singleton_prime pencilQuartic_irreducible.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp pencilQuartic_irreducible)
  let ev : MvPolynomial (Fin 6) ℂ →+* ℂ := MvPolynomial.eval (fun _ ↦ 1)
  have hne : q (X 0) ≠ 0 := by
    intro h
    have hm : X 0 ∈ Ideal.span {F} := Ideal.Quotient.eq_zero_iff_mem.mp h
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hm
    have hv := congrArg ev hg
    simp [ev, F, pencilQuartic] at hv
  exact proj_isIntegral_of_domain (quotientGrading G I) (Nat.zero_lt_succ 0)
    (q.map_mem (varMem ℂ (0 : Fin 6))) hne

end



section

open MvPolynomial

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private noncomputable abbrev pencilFst : DualNumber ℂ →+* ℂ :=
  (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

private noncomputable abbrev pencilInl : ℂ →+* DualNumber ℂ := algebraMap ℂ (DualNumber ℂ)

private theorem polynomialMap_reduce (σ : Type) :
    polynomialMap (σ := σ) pencilFst ≫ polynomialMap (σ := σ) pencilInl =
      𝟙 (Proj (homogeneousSubmodule σ ℂ)) := by
  change Proj.map _ _ ≫ Proj.map _ _ = _
  rw [← Proj.map_comp, ← Proj.map_id]
  congr 1
  apply GradedRingHom.ext
  intro x
  change ((MvPolynomial.map pencilFst).comp (MvPolynomial.map pencilInl)) x = x
  rw [RingHom.comp_apply, MvPolynomial.map_map]
  exact MvPolynomial.map_id x

private noncomputable def hypersurfaceEmbeddedDeformation {σ : Type} [DecidableEq σ]
    {F : MvPolynomial σ (DualNumber ℂ)} {d : ℕ} (hF : F.IsHomogeneous d)
    (hf : Flat (hypersurfaceProjection hF)) :
    EmbeddedDeformation (polynomialProjection ℂ σ) (hypersurfaceEmbedding (hF.map pencilFst)) := by
  let p := polynomialProjection ℂ σ
  let t := polynomialProjection (DualNumber ℂ) σ
  let g := polynomialMap (σ := σ) pencilInl
  let j := hypersurfaceEmbedding hF
  have hp : IsPullback g t p dualProjection := polynomialMap_isPullback pencilInl
  have hw : (j ≫ g) ≫ p = (j ≫ t) ≫ dualProjection := by
    simpa only [Category.assoc] using congrArg (fun h ↦ j ≫ h) hp.w
  refine
    { total := hypersurface hF
      toAmbient := j ≫ g
      toBase := j ≫ t
      overBase := hw
      closedImmersion := ?_
      flat := hf
      specialFiber := hypersurfaceMap hF pencilFst
      fiberSquare := hypersurfaceMap_isPullback hF pencilFst
      liftsEmbedding := ?_ }
  · have he : pullback.lift (j ≫ g) (j ≫ t) hw = j ≫ hp.isoPullback.hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, hp.isoPullback_hom_fst]
      · rw [pullback.lift_snd, Category.assoc, hp.isoPullback_hom_snd]
    rw [he]
    let : IsClosedImmersion j := hypersurfaceEmbedding_closed hF
    infer_instance
  · rw [← Category.assoc, hypersurfaceMap_embedding, Category.assoc]
    change hypersurfaceEmbedding (hF.map pencilFst) ≫
      (polynomialMap (σ := σ) pencilFst ≫ polynomialMap (σ := σ) pencilInl) = _
    rw [polynomialMap_reduce, Category.comp_id]

private noncomputable def transportHypersurfaceDeformation {σ : Type}
    {F G : MvPolynomial σ ℂ} (h : F = G) {d : ℕ}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d)
    (D : EmbeddedDeformation (polynomialProjection ℂ σ) (hypersurfaceEmbedding hF)) :
    EmbeddedDeformation (polynomialProjection ℂ σ) (hypersurfaceEmbedding hG) := by
  subst G
  exact D

private noncomputable def pencilEmbeddedDeformation
    (hf : Flat (hypersurfaceProjection pencilDeformed_homogeneous)) :
    EmbeddedDeformation (projectiveProjection 5) (hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ)) :=
  transportHypersurfaceDeformation pencilDeformed_reduce _ _
    (hypersurfaceEmbeddedDeformation pencilDeformed_homogeneous hf)

end



open OMA.S_mo_145476 AlgebraicGeometry Opposite

section

variable {T X : Scheme.{0}} (f : T ⟶ DualBase) (s : X ⟶ T) (p : X ⟶ ComplexBase)
  (h : IsPullback s p f specialPoint) (U : T.Opens) (V : X.Opens)
  (hV : V = s ⁻¹ᵁ U)

include h in
private lemma resLE_fiber_square :
    IsPullback (s.resLE U V hV.le) (V.ι ≫ p) (U.ι ≫ f) specialPoint := by
  have hp : IsPullback (s.resLE U V hV.le) V.ι U.ι s := by
    refine IsOpenImmersion.isPullback _ _ _ _ (Scheme.Hom.resLE_comp_ι s _).symm ?_
    simpa using hV.symm
  exact hp.paste_vert h

private lemma restrict_appTop_eq (f : T ⟶ DualBase) (U : T.Opens) :
    (U.ι ≫ f).appTop = f.appLE ⊤ U le_top ≫ U.topIso.inv := by
  change f.app (⊤ : DualBase.Opens) ≫ U.ι.appTop = _
  rw [Scheme.Opens.ι_appTop]
  change _ = (f.app ⊤ ≫ T.presheaf.map _) ≫ T.presheaf.map _
  rw [Category.assoc, ← Functor.map_comp]
  rfl

include h in
private theorem restriction_reduction_kernel (hU : IsAffineOpen U) (b : Γ(T, U)) :
    s.appLE U V hV.le b = 0 ↔ ∃ c : Γ(T, U), parameter f U * c = b := by
  let : IsAffine U.toScheme := hU
  let α := (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv ≫ f.appLE ⊤ U le_top
  let β := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (V.ι ≫ p).appTop ≫ V.topIso.hom
  let r := s.appLE U V hV.le
  have hs := isPushout_appTop_of_isPullback (resLE_fiber_square f s p h U V hV)
  have hp : IsPushout α (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) r β := by
    refine hs.of_iso (Scheme.ΓSpecIso _) U.topIso (Scheme.ΓSpecIso _) V.topIso ?_ ?_ ?_ ?_
    · rw [restrict_appTop_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
    · exact (Scheme.ΓSpecIso_naturality _)
    · change (s.resLE U V hV.le).app ⊤ ≫ V.topIso.hom = U.topIso.hom ≫ r
      have hh := Scheme.Hom.resLE_app_top s hV.le
      change (s.resLE U V hV.le).appTop = U.topIso.hom ≫ r ≫ V.topIso.inv at hh
      change (s.resLE U V hV.le).appTop ≫ V.topIso.hom = _
      calc
        _ = (U.topIso.hom ≫ r ≫ V.topIso.inv) ≫ V.topIso.hom :=
          congrArg (fun k : Γ(U.toScheme, ⊤) ⟶ Γ(V.toScheme, ⊤) ↦ k ≫ V.topIso.hom) hh
        _ = _ := by rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · simp [β]
  exact reduction_kernel_of_pushout α.hom β.hom r.hom hp b

private theorem parameter_annihilator [Flat f] (hU : IsAffineOpen U) (b : Γ(T,U)) :
    parameter f U * b = 0 ↔ ∃ c : Γ(T,U), parameter f U * c = b := by
  let α := (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv ≫ f.appLE ⊤ U le_top
  let := α.hom.toAlgebra
  have hα : α.hom.Flat := RingHom.Flat.comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (C := CommRingCat)
      (Scheme.ΓSpecIso _).inv)) (f.flat_appLE (isAffineOpen_top _) hU le_top)
  let := RingHom.flat_algebraMap_iff.mp hα
  exact eps_exact_mul (R := ℂ) b

end


section

variable {X P : Scheme.{0}} {p : P ⟶ ComplexBase} {j : X ⟶ P}
  (D : EmbeddedDeformation p j)

private theorem deformedAmbient_affine [IsAffineHom dualProjection] : IsAffineHom D.toAmbient := by
  have := D.closedImmersion
  have : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom.{0}) :=
    isAffineHom_isStableUnderBaseChange
  have : IsAffineHom (pullback.fst p dualProjection) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsAffineHom.{0}) (IsPullback.of_hasPullback p dualProjection).flip ‹_›
  have : IsAffineHom (pullback.lift D.toAmbient D.toBase D.overBase ≫ pullback.fst p dualProjection) :=
    inferInstance
  rwa [pullback.lift_fst] at this

private lemma parameter_map {T : Scheme.{0}} (f : T ⟶ DualBase) {U V : T.Opens} (h : V ≤ U) :
    T.presheaf.map (homOfLE h).op (parameter f U) = parameter f V := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv DualNumber.eps
  change T.presheaf.map (homOfLE h).op (f.appLE ⊤ U (by simp) e) =
    f.appLE ⊤ V (by simp) e
  exact congrArg (fun k : Γ(DualBase, ⊤) ⟶ Γ(T, V) ↦ k e)
    (f.appLE_map (by simp) (homOfLE h).op)

private lemma parameter_appLE {S T : Scheme.{0}} (f : T ⟶ DualBase) (g : S ⟶ T)
    (U : T.Opens) (V : S.Opens) (h : V ≤ g ⁻¹ᵁ U) :
    g.appLE U V h (parameter f U) = parameter (g ≫ f) V := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv DualNumber.eps
  change g.appLE U V h (f.appLE ⊤ U (by simp) e) = (g ≫ f).appLE ⊤ V (by simp) e
  exact congrArg (fun k : Γ(DualBase, ⊤) ⟶ Γ(S, V) ↦ k e)
    (Scheme.Hom.appLE_comp_appLE g f ⊤ U V (by simp) h)

private theorem appLE_congr_hom {X Y : Scheme.{0}} {f g : X ⟶ Y} (e : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private abbrev specialReduce (U : P.Opens) :=
  D.specialFiber.appLE (D.toAmbient ⁻¹ᵁ U) (j ⁻¹ᵁ U)
    (by rw [← Scheme.Hom.comp_preimage, D.liftsEmbedding])

private theorem specialReduce_comp (U : P.Opens) :
    D.toAmbient.app U ≫ specialReduce D U = j.app U := by
  calc
    _ = (D.specialFiber ≫ D.toAmbient).appLE U (j ⁻¹ᵁ U) _ :=
      (Scheme.Hom.comp_appLE D.specialFiber D.toAmbient U _ _).symm
    _ = j.appLE U (j ⁻¹ᵁ U) le_rfl := appLE_congr_hom D.liftsEmbedding U _ _ _
    _ = j.app U := Scheme.Hom.appLE_eq_app j

private theorem specialReduce_ker (U : P.affineOpens)
    (b : Γ(D.total, D.toAmbient ⁻¹ᵁ U.val)) :
    specialReduce D U.val b = 0 ↔
      ∃ c, parameter D.toBase (D.toAmbient ⁻¹ᵁ U.val) * c = b := by
  have : IsAffineHom dualProjection := by unfold dualProjection; infer_instance
  have := deformedAmbient_affine D
  exact restriction_reduction_kernel D.toBase D.specialFiber (j ≫ p) D.fiberSquare _ _
    (by rw [← Scheme.Hom.comp_preimage, D.liftsEmbedding]) (U.2.preimage _) b

private theorem specialReduce_unique (U : P.affineOpens)
    {b c : Γ(D.total, D.toAmbient ⁻¹ᵁ U.val)}
    (h : parameter D.toBase (D.toAmbient ⁻¹ᵁ U.val) * b =
      parameter D.toBase (D.toAmbient ⁻¹ᵁ U.val) * c) :
    specialReduce D U.val b = specialReduce D U.val c := by
  have : IsAffineHom dualProjection := by unfold dualProjection; infer_instance
  have := deformedAmbient_affine D
  have := D.flat
  apply reduction_mul_unique (specialReduce D U.val).hom (parameter D.toBase _)
    (fun b hb ↦ (specialReduce_ker D U b).mpr
      ((parameter_annihilator D.toBase _ (U.2.preimage _) b).mp hb)) h

private theorem normalWitness_exists (U : P.affineOpens) (a : equations j U.val) :
    ∃ b, parameter D.toBase (D.toAmbient ⁻¹ᵁ U.val) * b = D.toAmbient.app U.val a.val := by
  apply (specialReduce_ker D U _).mp
  rw [← CommRingCat.comp_apply, specialReduce_comp]
  exact a.property

private noncomputable def normalWitness (U : P.affineOpens) (a : equations j U.val) :=
  Classical.choose (normalWitness_exists D U a)

private theorem normalWitness_spec (U : P.affineOpens) (a : equations j U.val) :
    parameter D.toBase (D.toAmbient ⁻¹ᵁ U.val) * normalWitness D U a = D.toAmbient.app U.val a.val :=
  Classical.choose_spec (normalWitness_exists D U a)

private theorem specialReduce_natural (U V : P.Opens) (h : V ≤ U) :
    specialReduce D U ≫ X.presheaf.map (homOfLE (j.preimage_mono h)).op =
      D.total.presheaf.map (homOfLE (D.toAmbient.preimage_mono h)).op ≫ specialReduce D V := by
  unfold specialReduce
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

private noncomputable def embeddedNormal : NormalSection j where
  app U := by
    letI := (j.app U.val).hom.toAlgebra
    refine
      { toFun := fun a ↦ specialReduce D U.val (normalWitness D U a)
        map_add' := ?_
        map_smul' := ?_ }
    · intro a b
      rw [← map_add]
      apply specialReduce_unique D U
      rw [mul_add, normalWitness_spec, normalWitness_spec, normalWitness_spec]
      exact map_add (D.toAmbient.app U.val).hom a.val b.val
    · intro a b
      change specialReduce D U.val (normalWitness D U (a • b)) =
        j.app U.val a * specialReduce D U.val (normalWitness D U b)
      rw [← specialReduce_comp D U.val, CommRingCat.comp_apply, ← map_mul]
      apply specialReduce_unique D U
      rw [normalWitness_spec, mul_left_comm, normalWitness_spec]
      exact map_mul (D.toAmbient.app U.val).hom a b.val
  compatible U V h a := by
    change X.presheaf.map (homOfLE (j.preimage_mono h)).op
        (specialReduce D U.val (normalWitness D U a)) =
      specialReduce D V.val (normalWitness D V (restrictEquation j h a))
    rw [← CommRingCat.comp_apply, specialReduce_natural D U.val V.val h, CommRingCat.comp_apply]
    apply specialReduce_unique D V
    rw [normalWitness_spec, ← parameter_map D.toBase (D.toAmbient.preimage_mono h), ← map_mul,
      normalWitness_spec]
    exact congrArg (fun k : Γ(P, U.val) ⟶ Γ(D.total, D.toAmbient ⁻¹ᵁ V.val) ↦ k a.val)
      (D.toAmbient.naturality (homOfLE h).op).symm

private theorem embeddedNormal_corresponds : D.corresponds (embeddedNormal D) := by
  intro U a
  exact ⟨normalWitness D U a, rfl, (normalWitness_spec D U a).symm⟩

end


section

open MvPolynomial HomogeneousLocalization

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

variable {R σ τ : Type} [CommRing R] (g : σ → MvPolynomial τ R)
  (hg : ∀ i, (g i).IsHomogeneous 1)

private noncomputable def gradedSubstitution :
    homogeneousSubmodule σ R →+*ᵍ homogeneousSubmodule τ R where
  __ := (MvPolynomial.aeval g).toRingHom
  map_mem := by
    intro n p hp
    change p.IsHomogeneous n at hp
    change ((MvPolynomial.aeval g) p).IsHomogeneous n
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => simpa only [map_zero] using (isHomogeneous_zero τ R n)
    | add p q _ _ hp hq => simpa only [map_add] using hp.add hq
    | monomial m r hm =>
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      have h := IsHomogeneous.prod m.support (fun i ↦ g i ^ m i) (fun i ↦ m i)
        (fun i _ ↦ by simpa using (hg i).pow (m i))
      have hdeg : ∑ i ∈ m.support, m i = n := by
        rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
        exact hm
      exact hdeg ▸ h.C_mul r

private theorem gradedSubstitution_component (s : τ → σ) (hs : ∀ i, g (s i) = X i)
    (n : ℕ) (p : homogeneousSubmodule τ R n) :
    ∃ q ∈ homogeneousSubmodule σ R n, gradedSubstitution g hg q = p := by
  refine ⟨rename s p.val, (show p.val.IsHomogeneous n from p.property).rename_isHomogeneous, ?_⟩
  change aeval g (rename s p.val) = p.val
  have he : (aeval g).comp (rename s) = AlgHom.id R _ := by
    ext i
    simp [hs]
  exact DFunLike.congr_fun he p.val

variable {F : MvPolynomial σ R} {G : MvPolynomial τ R} {d k : ℕ}
  (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous k)
  (hEq : aeval g F ∈ Ideal.span {G})

private noncomputable def gradedSubstitutionQuot :
    quotientGrading (homogeneousSubmodule σ R) (equationIdeal F) →+*ᵍ
      quotientGrading (homogeneousSubmodule τ R) (equationIdeal G) where
  __ := Ideal.quotientMap (equationIdeal G) (aeval g).toRingHom (by
    rw [equationIdeal, Ideal.span_singleton_le_iff_mem]
    exact hEq)
  map_mem := by
    rintro n _ ⟨p, hp, rfl⟩
    exact ⟨aeval g p, (gradedSubstitution g hg).map_mem hp, rfl⟩

private theorem gradedSubstitutionQuot_component (s : τ → σ) (hs : ∀ i, g (s i) = X i)
    (n : ℕ) (p : quotientGrading (homogeneousSubmodule τ R) (equationIdeal G) n) :
    ∃ q ∈ quotientGrading (homogeneousSubmodule σ R) (equationIdeal F) n,
      gradedSubstitutionQuot g hg hEq q = p := by
  obtain ⟨p, ⟨p, hp, rfl⟩⟩ := p
  obtain ⟨q, hq, he⟩ := gradedSubstitution_component g hg s hs n ⟨p, hp⟩
  refine ⟨Ideal.Quotient.mk _ q, ⟨q, hq, rfl⟩, ?_⟩
  exact congrArg (Ideal.Quotient.mk (equationIdeal G)) he

private noncomputable abbrev hypersurfaceSubstitution (s : τ → σ) (hs : ∀ i, g (s i) = X i) :
    hypersurface hG ⟶ hypersurface hF :=
  letI := quotientGradedRing _ _ (equationIdeal_homogeneous hF)
  letI := quotientGradedRing _ _ (equationIdeal_homogeneous hG)
  Proj.map (gradedSubstitutionQuot g hg hEq)
    (irrelevant_le_of_component_surjective _ (fun n p hp ↦ gradedSubstitutionQuot_component g hg hEq s hs n ⟨p, hp⟩))

private theorem hypersurfaceSubstitution_closed (s : τ → σ) (hs : ∀ i, g (s i) = X i) :
    IsClosedImmersion (hypersurfaceSubstitution g hg hF hG hEq s hs) := by
  let := quotientGradedRing _ _ (equationIdeal_homogeneous hF)
  let := quotientGradedRing _ _ (equationIdeal_homogeneous hG)
  exact projMap_isClosedImmersion_of_component_surjective _
    (fun n p hp ↦ gradedSubstitutionQuot_component g hg hEq s hs n ⟨p, hp⟩)

private noncomputable abbrev polynomialSubstitution (s : τ → σ) (hs : ∀ i, g (s i) = X i) :
    Proj (homogeneousSubmodule τ R) ⟶ Proj (homogeneousSubmodule σ R) :=
  Proj.map (gradedSubstitution g hg)
    (irrelevant_le_of_component_surjective _ (fun n p hp ↦ gradedSubstitution_component g hg s hs n ⟨p, hp⟩))

private theorem hypersurfaceSubstitution_embedding (s : τ → σ) (hs : ∀ i, g (s i) = X i) :
    hypersurfaceSubstitution g hg hF hG hEq s hs ≫ hypersurfaceEmbedding hF =
      hypersurfaceEmbedding hG ≫ polynomialSubstitution g hg s hs := by
  let := quotientGradedRing _ _ (equationIdeal_homogeneous hF)
  let := quotientGradedRing _ _ (equationIdeal_homogeneous hG)
  change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _ ≫ Proj.map _ _
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1

private noncomputable def gradedSubstitutionZero (h0 : aeval g F = 0) :
    quotientGrading (homogeneousSubmodule σ R) (equationIdeal F) →+*ᵍ
      homogeneousSubmodule τ R where
  __ := Ideal.Quotient.lift (equationIdeal F) (aeval g).toRingHom (by
    change Ideal.span {F} ≤ RingHom.ker (aeval g).toRingHom
    rwa [Ideal.span_singleton_le_iff_mem])
  map_mem := by
    rintro n _ ⟨p, hp, rfl⟩
    exact (gradedSubstitution g hg).map_mem hp

private noncomputable abbrev hypersurfaceLine (h0 : aeval g F = 0)
    (s : τ → σ) (hs : ∀ i, g (s i) = X i) :
    Proj (homogeneousSubmodule τ R) ⟶ hypersurface hF :=
  letI := quotientGradedRing _ _ (equationIdeal_homogeneous hF)
  Proj.map (gradedSubstitutionZero g hg h0)
    (irrelevant_le_of_component_surjective _ (by
      intro n p hp
      obtain ⟨q, hq, he⟩ := gradedSubstitution_component g hg s hs n ⟨p, hp⟩
      exact ⟨Ideal.Quotient.mk _ q, ⟨q, hq, rfl⟩, he⟩))

private theorem hypersurfaceLine_embedding (h0 : aeval g F = 0)
    (s : τ → σ) (hs : ∀ i, g (s i) = X i) :
    hypersurfaceLine g hg hF h0 s hs ≫ hypersurfaceEmbedding hF =
      polynomialSubstitution g hg s hs := by
  let := quotientGradedRing _ _ (equationIdeal_homogeneous hF)
  change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _
  rw [← Proj.map_comp]
  congr 1

end


section

open MvPolynomial HomogeneousLocalization

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

variable {R S σ : Type} [CommRing R] [CommRing S] [DecidableEq σ]

private noncomputable abbrev evalChart (f : R →+* S) (i : σ) (u : σ → S) :
    chartRing R σ i →+* S :=
  eval₂Hom f (fun j ↦ u j.val)

private theorem evalChart_dehom (f : R →+* S) (i : σ) (u : σ → S) (hi : u i = 1) :
    (evalChart f i u).comp (dehomEval R σ i) = eval₂Hom f u := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [evalChart, dehomEval]
  · intro k
    by_cases h : k = i
    · subst k
      simp [dehomEval_X_self, hi]
    · simp [evalChart, dehomEval, h]

private theorem chart_transition (f : R →+* S) (i j : σ) (u v : σ → S)
    (hi : u i = 1) (hj : v j = 1) (h : ∀ k, v k * u j = u k) :
    Spec.map (CommRingCat.ofHom (evalChart f i u)) ≫ polynomialChart i =
      Spec.map (CommRingCat.ofHom (evalChart f j v)) ≫ polynomialChart j := by
  let G := homogeneousSubmodule σ R
  let x : MvPolynomial σ R := X i * X j
  let F := eval₂Hom f u
  have hu : u j * v i = 1 := (mul_comm _ _).trans ((h i).trans hi)
  have hx : F x * v i = 1 := by simpa [F, x, hi] using hu
  let m := Localization.awayLift F x (isUnit_iff_exists_inv.mpr ⟨v i, hx⟩)
  let k := m.comp (algebraMap (Away G x) (Localization.Away x))
  have h₀ : k.comp (awayMap G (f := X i) (varMem R j) (rfl : x = _)) =
      (evalChart f i u).comp (dehomFrom R σ i) := by
    apply RingHom.ext
    intro a
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective G (varMem R i) a
    have hp' : p.IsHomogeneous n := by simpa [G] using hp
    change m (awayMap G (f := X i) (varMem R j) (rfl : x = _)
      (Away.mk G (varMem R i) n p hp)).val = _
    rw [awayMap_mk, Away.val_mk]
    change (Localization.awayLift F x _) (Localization.mk (p * X j ^ n) ⟨x ^ n, n, rfl⟩) = _
    rw [Localization.awayLift_mk F x _ (v i) hx n, RingHom.comp_apply, dehomFrom_mk R σ i n _ hp']
    have hh := DFunLike.congr_fun (evalChart_dehom f i u hi) p
    change evalChart f i u (dehomEval R σ i p) = F p at hh
    rw [hh, map_mul, map_pow, eval₂Hom_X', mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  have h₁ : k.comp (awayMap G (f := X j) (varMem R i) (mul_comm _ _ : x = _)) =
      (evalChart f j v).comp (dehomFrom R σ j) := by
    apply RingHom.ext
    intro a
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective G (varMem R j) a
    have hp' : p.IsHomogeneous n := by simpa [G] using hp
    change m (awayMap G (f := X j) (varMem R i) (mul_comm _ _ : x = _)
      (Away.mk G (varMem R j) n p hp)).val = _
    rw [awayMap_mk, Away.val_mk]
    change (Localization.awayLift F x _) (Localization.mk (p * X i ^ n) ⟨x ^ n, n, rfl⟩) = _
    rw [Localization.awayLift_mk F x _ (v i) hx n, RingHom.comp_apply, dehomFrom_mk R σ j n _ hp']
    have hh := DFunLike.congr_fun (evalChart_dehom f j v hj) p
    change evalChart f j v (dehomEval R σ j p) = eval₂Hom f v p at hh
    have hs : F p = eval₂Hom f v p * u j ^ n := by
      simpa only [F, funext h] using eval₂_scaled_homogeneous f v (u j) hp'
    rw [hh, map_mul, map_pow, eval₂Hom_X', hi, one_pow, mul_one, hs, mul_assoc,
      ← mul_pow, hu, one_pow, mul_one]
  change _ ≫ (Spec.map (CommRingCat.ofHom (dehomFrom R σ i)) ≫ _) =
    _ ≫ (Spec.map (CommRingCat.ofHom (dehomFrom R σ j)) ≫ _)
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((evalChart f i u).comp (dehomFrom R σ i))) ≫ _ =
    Spec.map (CommRingCat.ofHom ((evalChart f j v).comp (dehomFrom R σ j))) ≫ _
  rw [← h₀, ← h₁]
  change Spec.map (CommRingCat.ofHom (awayMap G (varMem R j) (rfl : x = _)) ≫ CommRingCat.ofHom k) ≫ _ =
    Spec.map (CommRingCat.ofHom (awayMap G (varMem R i) (mul_comm _ _ : x = _)) ≫ CommRingCat.ofHom k) ≫ _
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

private theorem chart_transition_eq (f : R →+* S) (i j : σ) (u v : σ → S)
    (hi : u i = 1) (hj : v j = 1) (ht : IsUnit (u j))
    (h : Spec.map (CommRingCat.ofHom (evalChart f i u)) ≫ polynomialChart i =
      Spec.map (CommRingCat.ofHom (evalChart f j v)) ≫ polynomialChart j) :
    ∀ k, v k * u j = u k := by
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp ht
  let w : σ → S := fun k ↦ u k * t
  have hw (k : σ) : w k * u j = u k := by
    change (u k * t) * u j = u k
    rw [mul_assoc, mul_comm t, ht, mul_one]
  have h' := chart_transition f i j u w hi ht hw
  have := polynomialChart_open (R := R) j
  have he := (cancel_mono (polynomialChart (R := R) j)).mp (h.symm.trans h')
  have he' : CommRingCat.ofHom (evalChart f j v) = CommRingCat.ofHom (evalChart f j w) :=
    Spec.map_injective he
  intro k
  by_cases hk : k = j
  · subst k
    rw [hj, one_mul]
  · have hkw := congrArg (fun r : CommRingCat.of (chartRing R σ j) ⟶ CommRingCat.of S ↦
      r.hom (X ⟨k, hk⟩)) he'
    change evalChart f j v (X ⟨k, hk⟩) = evalChart f j w (X ⟨k, hk⟩) at hkw
    have hvw : v k = w k := by simpa only [evalChart, eval₂Hom_X'] using hkw
    rw [hvw]
    exact hw k

end


section

open MvPolynomial Polynomial
open scoped Polynomial

private noncomputable def sectionQuartic (R : Type) [CommRing R] : MvPolynomial (Fin 5) R :=
  MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 -
    MvPolynomial.X 3 ^ 4 + MvPolynomial.X 4 ^ 4

private theorem sectionQuartic_irreducible : Irreducible (sectionQuartic ℂ) := by
  let A := MvPolynomial (Fin 3) ℂ
  let K := FractionRing A
  let a : A := MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4
  have ha : a ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (fun i : Fin 3 ↦ if i = 0 then (1 : ℂ) else 0)) h
    norm_num [a, show (2 : Fin 3) ≠ 0 by decide] at he
  have haK : algebraMap A K a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A K).ne ha
  let R := MvPolynomial (Fin 4) ℂ
  let F : R := MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 -
    MvPolynomial.X 3 ^ 4
  let e : R ≃ₐ[ℂ] A[X] := MvPolynomial.finSuccEquiv ℂ 3
  let m : R →+* K[X] := (Polynomial.mapRingHom (algebraMap A K)).comp e.toRingHom
  have he : e F = Polynomial.X ^ 4 - Polynomial.C a := by
    have h1 : MvPolynomial.X (R := ℂ) (1 : Fin 4) = MvPolynomial.X (0 : Fin 3).succ := rfl
    have h2 : MvPolynomial.X (R := ℂ) (2 : Fin 4) = MvPolynomial.X (1 : Fin 3).succ := rfl
    have h3 : MvPolynomial.X (R := ℂ) (3 : Fin 4) = MvPolynomial.X (2 : Fin 3).succ := rfl
    have e0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have es (j : Fin 3) : e (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) :=
      MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (n := 3)
    simp only [F, h1, h2, h3, map_add, map_sub, map_pow, e0, es]
    simp only [a, map_sub, map_add, map_pow]
    ring
  have hm : m F = Polynomial.X ^ 4 - Polynomial.C (algebraMap A K a) := by
    change Polynomial.map (algebraMap A K) (e F) = _
    rw [he]
    simp
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  have hsq : Squarefree (m F) := by
    rw [hm]
    exact (separable_X_pow_sub_C _ (n := 4) (by norm_num) haK).squarefree
  have hn : ¬ IsUnit (m F) := by
    intro h
    have hh := natDegree_eq_zero_of_isUnit h
    rw [hm, natDegree_X_pow_sub_C] at hh
    omega
  let E := MvPolynomial.finSuccEquiv ℂ 4
  have hE : E (sectionQuartic ℂ) = Polynomial.X ^ 4 - Polynomial.C F := by
    have h1 : MvPolynomial.X (R := ℂ) (1 : Fin 5) = MvPolynomial.X (0 : Fin 4).succ := rfl
    have h2 : MvPolynomial.X (R := ℂ) (2 : Fin 5) = MvPolynomial.X (1 : Fin 4).succ := rfl
    have h3 : MvPolynomial.X (R := ℂ) (3 : Fin 5) = MvPolynomial.X (2 : Fin 4).succ := rfl
    have h4 : MvPolynomial.X (R := ℂ) (4 : Fin 5) = MvPolynomial.X (3 : Fin 4).succ := rfl
    have e0 : E (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have es (j : Fin 4) : E (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) :=
      MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (n := 4)
    simp only [sectionQuartic, h1, h2, h3, h4, map_add, map_sub, map_pow, e0, es]
    simp only [F, map_sub, map_add, map_pow]
    ring
  apply (MulEquiv.irreducible_iff E.toRingEquiv.toMulEquiv).mp
  change Irreducible (E (sectionQuartic ℂ))
  rw [hE]
  have hmonic : (Polynomial.X ^ 4 - Polynomial.C F).Monic := monic_X_pow_sub_C _ (by decide)
  have hm_inj : Function.Injective m :=
    (Polynomial.map_injective _ (IsFractionRing.injective A K)).comp e.injective
  apply hmonic.isPrimitive.irreducible_of_irreducible_map_of_injective hm_inj
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    using irreducible_quartic_of_squarefree hsq hn

end

section

open MvPolynomial

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private theorem sectionQuartic_homogeneous (R : Type) [CommRing R] :
    (sectionQuartic R).IsHomogeneous 4 :=
  ((((isHomogeneous_X_pow (R := R) (0 : Fin 5) 4).sub (isHomogeneous_X_pow 1 4)).add
    (isHomogeneous_X_pow 2 4)).sub (isHomogeneous_X_pow 3 4)).add (isHomogeneous_X_pow 4 4)

private theorem sectionQuartic_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (sectionQuartic R) = sectionQuartic S := by
  simp [sectionQuartic]

private noncomputable def sectionVars (R : Type) [CommRing R] : Fin 6 → MvPolynomial (Fin 5) R :=
  Fin.cases 0 X

private theorem sectionVars_homogeneous (R : Type) [CommRing R] (i : Fin 6) :
    (sectionVars R i).IsHomogeneous 1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X R j

private theorem sectionVars_quartic (R : Type) [CommRing R] :
    aeval (sectionVars R) (pencilQuartic R) = -sectionQuartic R := by
  rw [pencilQuartic]
  simp only [map_sub, map_add, map_pow, aeval_X]
  change 0 ^ 4 - X 0 ^ 4 + X 1 ^ 4 - X 2 ^ 4 + X 3 ^ 4 - X 4 ^ 4 = _
  simp only [sectionQuartic, zero_pow (by decide : (4 : ℕ) ≠ 0)]
  ring

private theorem sectionVars_deformed :
    aeval (sectionVars (DualNumber ℂ)) pencilDeformed = -sectionQuartic (DualNumber ℂ) := by
  have h0 : sectionVars (DualNumber ℂ) 0 = 0 := rfl
  simpa [pencilDeformed, pencilPerturbation, h0] using sectionVars_quartic (DualNumber ℂ)

private theorem section_isIntegral : IsIntegral (hypersurface (sectionQuartic_homogeneous ℂ)) := by
  let F := sectionQuartic ℂ
  let G := homogeneousSubmodule (Fin 5) ℂ
  let I := equationIdeal F
  let q := quotientGradedHom G I
  let := quotientGradedRing G I (equationIdeal_homogeneous (sectionQuartic_homogeneous ℂ))
  have : I.IsPrime := (Ideal.span_singleton_prime sectionQuartic_irreducible.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp sectionQuartic_irreducible)
  let ev : MvPolynomial (Fin 5) ℂ →+* ℂ :=
    MvPolynomial.eval (fun i ↦ if i = 0 ∨ i = 1 then 1 else 0)
  have hne : q (X 0) ≠ 0 := by
    intro h
    have hm : X 0 ∈ Ideal.span {F} := Ideal.Quotient.eq_zero_iff_mem.mp h
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hm
    have hv := congrArg ev hg
    norm_num [ev, F, sectionQuartic, show (2 : Fin 5) ≠ 0 by decide,
      show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 1 by decide, show (4 : Fin 5) ≠ 0 by decide,
      show (4 : Fin 5) ≠ 1 by decide] at hv
  exact proj_isIntegral_of_domain (quotientGrading G I) (Nat.zero_lt_succ 0)
    (q.map_mem (varMem ℂ (0 : Fin 5))) hne

private theorem sectionVars_quartic_mem (R : Type) [CommRing R] :
    aeval (sectionVars R) (pencilQuartic R) ∈ Ideal.span {sectionQuartic R} := by
  rw [sectionVars_quartic, Ideal.neg_mem_iff]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem sectionVars_deformed_mem :
    aeval (sectionVars (DualNumber ℂ)) pencilDeformed ∈
      Ideal.span {sectionQuartic (DualNumber ℂ)} := by
  rw [sectionVars_deformed, Ideal.neg_mem_iff]
  exact Ideal.subset_span (Set.mem_singleton _)

private noncomputable abbrev pencilSection :=
  hypersurfaceSubstitution (sectionVars ℂ) (sectionVars_homogeneous ℂ)
    (pencilQuartic_homogeneous ℂ) (sectionQuartic_homogeneous ℂ)
    (sectionVars_quartic_mem ℂ) Fin.succ (fun _ ↦ rfl)

private noncomputable abbrev pencilDeformedSection :=
  hypersurfaceSubstitution (sectionVars (DualNumber ℂ)) (sectionVars_homogeneous (DualNumber ℂ))
    pencilDeformed_homogeneous (sectionQuartic_homogeneous (DualNumber ℂ))
    sectionVars_deformed_mem Fin.succ (fun _ ↦ rfl)

private theorem pencilSection_closed : IsClosedImmersion pencilSection :=
  hypersurfaceSubstitution_closed _ _ _ _ _ _ _

private theorem pencilDeformedSection_closed : IsClosedImmersion pencilDeformedSection :=
  hypersurfaceSubstitution_closed _ _ _ _ _ _ _

end


section

open MvPolynomial HomogeneousLocalization

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private theorem extractChart {R S σ : Type} [CommRing R] [CommRing S] [DecidableEq σ]
    {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d)
    (f : R →+* S) (i : σ) (φ : Spec (CommRingCat.of S) ⟶ hypersurface hF)
    (hf : φ ≫ hypersurfaceProjection hF = Spec.map (CommRingCat.ofHom f))
    (hi : Set.range (φ ≫ hypersurfaceEmbedding hF) ⊆ Set.range (polynomialChart (R := R) i)) :
    ∃ u : σ → S, u i = 1 ∧ eval₂Hom f u F = 0 ∧
      φ ≫ hypersurfaceEmbedding hF =
        Spec.map (CommRingCat.ofHom (evalChart f i u)) ≫ polynomialChart i := by
  classical
  have := hypersurfaceChart_open hF i
  have := polynomialChart_open (R := R) i
  have h : Set.range φ ⊆ Set.range (hypersurfaceChart hF i) := by
    rw [← Scheme.Hom.coe_opensRange (hypersurfaceChart hF i), hypersurfaceChart_range]
    rintro x ⟨y, rfl⟩
    exact hi ⟨y, rfl⟩
  let v := IsOpenImmersion.lift (hypersurfaceChart hF i) φ h
  have hv : v ≫ hypersurfaceChart hF i = φ := IsOpenImmersion.lift_fac _ _ _
  let r := Spec.preimage v
  have hr : Spec.map r = v := Spec.map_preimage _
  have hb : Spec.map r ≫ hypersurfaceChart hF i ≫ hypersurfaceProjection hF =
      Spec.map (CommRingCat.ofHom f) := by rw [← Category.assoc, hr, hv, hf]
  rw [hypersurfaceChart_proj, ← Spec.map_comp] at hb
  have hb' := Spec.map_injective hb
  let q := Ideal.Quotient.mk (Ideal.span {dehomEval R σ i F})
  let u : σ → S := fun k ↦ if hk : k = i then 1 else r.hom (q (X ⟨k, hk⟩))
  have hui : u i = 1 := by simp [u]
  have he : evalChart f i u = r.hom.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, eval₂Hom_C]
      exact (congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of S ↦ k.hom c) hb').symm
    · intro k
      rw [RingHom.comp_apply, eval₂Hom_X']
      simp [u, k.property]
  refine ⟨u, hui, ?_, ?_⟩
  · rw [← DFunLike.congr_fun (evalChart_dehom f i u hui) F]
    change (evalChart f i u) (dehomEval R σ i F) = 0
    rw [he, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  · rw [← hv, ← hr, Category.assoc, hypersurfaceChart_embedding, ← Category.assoc,
      ← Spec.map_comp, he]
    rfl

private theorem equalChartCoords {R S σ : Type} [CommRing R] [CommRing S] [DecidableEq σ]
    (f : R →+* S) (i : σ) {u v : σ → S} (hu : u i = 1) (hv : v i = 1)
    (h : Spec.map (CommRingCat.ofHom (evalChart f i u)) ≫ polynomialChart i =
      Spec.map (CommRingCat.ofHom (evalChart f i v)) ≫ polynomialChart i) :
    u = v := by
  have e := chart_transition_eq f i i u v hu hv (by rw [hu]; exact isUnit_one) h
  funext k
  simpa [hu] using (e k).symm

private theorem polynomialSubstitution_chart {R S σ τ : Type} [CommRing R] [CommRing S]
    [DecidableEq σ] [DecidableEq τ] (g : σ → MvPolynomial τ R)
    (hg : ∀ k, (g k).IsHomogeneous 1) (s : τ → σ) (hs : ∀ k, g (s k) = X k)
    (f : R →+* S) (j : τ) (u : τ → S) (hu : u j = 1) (i : σ) (hij : g i = X j) :
    Spec.map (CommRingCat.ofHom (evalChart f j u)) ≫ polynomialChart j ≫
        polynomialSubstitution g hg s hs =
      Spec.map (CommRingCat.ofHom (evalChart f i (fun k ↦ eval₂Hom f u (g k)))) ≫
        polynomialChart i := by
  let G := gradedSubstitution g hg
  let hG := irrelevant_le_of_component_surjective G
    (fun n p hp ↦ gradedSubstitution_component g hg s hs n ⟨p, hp⟩)
  have hi : G (X i) = X j := by
    change aeval g (X i) = X j
    rw [aeval_X, hij]
  have H (q : MvPolynomial τ R) (hq : q ∈ homogeneousSubmodule τ R 1)
      (he : G (X i) = q) :
      ∃ k : Away (homogeneousSubmodule σ R) (X i) →+*
        Away (homogeneousSubmodule τ R) q,
      (∀ n p (hp : p ∈ homogeneousSubmodule σ R (n • 1)),
        k (Away.mk (homogeneousSubmodule σ R) (varMem R i) n p hp) =
          Away.mk (homogeneousSubmodule τ R) hq n (G p) (G.map_mem hp)) ∧
      Proj.awayι _ q hq (by decide) ≫ Proj.map G hG =
        Spec.map (CommRingCat.ofHom k) ≫ Proj.awayι _ (X i) (varMem R i) (by decide) := by
    subst q
    exact ⟨Away.map G (X i),
      fun n p hp ↦ Away.map_mk G (X i) (varMem R i) n p hp,
      Proj.awayι_comp_map G hG (Nat.zero_lt_succ 0) (X i) (varMem R i)⟩
  obtain ⟨k, hk, h⟩ := H (X j) (varMem R j) hi
  let v : σ → S := fun a ↦ eval₂Hom f u (g a)
  have hv : v i = 1 := by
    change eval₂Hom f u (g i) = 1
    rw [hij, eval₂Hom_X', hu]
  have heval : (eval₂Hom f u).comp (aeval g).toRingHom = eval₂Hom f v := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro a
      simp [v]
  have hring : (evalChart f j u).comp ((dehomFrom R τ j).comp k) =
      (evalChart f i v).comp (dehomFrom R σ i) := by
    ext x
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (homogeneousSubmodule σ R) (varMem R i) x
    simp only [RingHom.comp_apply]
    have hp' : p.IsHomogeneous n := by simpa using hp
    have hGp : (G p).IsHomogeneous n := by simpa using G.map_mem hp
    rw [hk n p hp, dehomFrom_mk R τ j n _ hGp, dehomFrom_mk R σ i n _ hp']
    exact (DFunLike.congr_fun (evalChart_dehom f j u hu) (G p)).trans
      ((DFunLike.congr_fun heval p).trans (DFunLike.congr_fun (evalChart_dehom f i v hv) p).symm)
  change Spec.map (CommRingCat.ofHom (evalChart f j u)) ≫
      (Spec.map (CommRingCat.ofHom (dehomFrom R τ j)) ≫ Proj.awayι _ (X j) (varMem R j) _) ≫ Proj.map G hG =
    Spec.map (CommRingCat.ofHom (evalChart f i v)) ≫
      (Spec.map (CommRingCat.ofHom (dehomFrom R σ i)) ≫ Proj.awayι _ (X i) (varMem R i) _)
  rw [Category.assoc, h]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext hring

end


section

open MvPolynomial

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private noncomputable def lineVars (a : ℂ) : Fin 6 → MvPolynomial (Fin 2) ℂ :=
  ![X 0, X 0, X 1, X 1, C a * X 0, C a * X 0]

private def lineIndices : Fin 2 → Fin 6 := ![0, 2]

private theorem lineVars_homogeneous (a : ℂ) (i : Fin 6) : (lineVars a i).IsHomogeneous 1 := by
  fin_cases i <;> first | exact isHomogeneous_X ℂ _ | exact (isHomogeneous_X ℂ _).C_mul a

private theorem lineVars_right (a : ℂ) (i : Fin 2) : lineVars a (lineIndices i) = X i := by
  fin_cases i <;> rfl

private theorem lineVars_quartic (a : ℂ) : aeval (lineVars a) (pencilQuartic ℂ) = 0 := by
  simp only [pencilQuartic, map_sub, map_add, map_pow, aeval_X]
  change X 0 ^ 4 - X 0 ^ 4 + X 1 ^ 4 - X 1 ^ 4 + (C a * X 0)^4 - (C a * X 0)^4 = 0
  ring

private noncomputable abbrev pencilLine (a : ℂ) :=
  hypersurfaceLine (lineVars a) (lineVars_homogeneous a) (pencilQuartic_homogeneous ℂ)
    (lineVars_quartic a) lineIndices (lineVars_right a)

private noncomputable abbrev pencilLineAmbient (a : ℂ) :=
  polynomialSubstitution (lineVars a) (lineVars_homogeneous a) lineIndices (lineVars_right a)

private theorem pencilLine_embedding (a : ℂ) :
    pencilLine a ≫ hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) = pencilLineAmbient a :=
  hypersurfaceLine_embedding _ _ _ _ _ _

private noncomputable abbrev pencilAffine :=
  hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) ⁻¹ᵁ
    Proj.basicOpen (homogeneousSubmodule (Fin 6) ℂ) (X 0)

private theorem pencilAffine_affine : IsAffineOpen pencilAffine := by
  have := hypersurfaceEmbedding_closed (pencilQuartic_homogeneous ℂ)
  exact (Proj.isAffineOpen_basicOpen _ (X (0 : Fin 6)) (varMem ℂ _) (by decide : 0 < 1)).preimage _

private theorem pencilLine_intersection {a b : ℂ} {x : hypersurface (pencilQuartic_homogeneous ℂ)}
    (hx : x ∈ pencilAffine) (ha : x ∈ Set.range (pencilLine a))
    (hb : x ∈ Set.range (pencilLine b)) : a = b := by
  let y := hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) x
  let q := y.asHomogeneousIdeal.toIdeal
  have : q.IsPrime := y.isPrime
  have hy : X (0 : Fin 6) ∉ q := hx
  have hz (c : ℂ) (hc : x ∈ Set.range (pencilLine c)) : X 4 - C c * X 0 ∈ q := by
    obtain ⟨t, ht⟩ := hc
    have he : pencilLineAmbient c t = y := by
      rw [← pencilLine_embedding]
      change hypersurfaceEmbedding _ (pencilLine c t) = y
      rw [ht]
    change X 4 - C c * X 0 ∈ y.asHomogeneousIdeal.toIdeal
    rw [← he]
    change aeval (lineVars c) (X 4 - C c * X 0) ∈ t.asHomogeneousIdeal.toIdeal
    rw [map_sub, map_mul, aeval_X, aeval_C, aeval_X]
    change C c * X 0 - C c * X 0 ∈ _
    rw [sub_self]
    exact Ideal.zero_mem _
  have hd := q.sub_mem (hz b hb) (hz a ha)
  have he : C (a - b) * X 0 ∈ q := by
    rw [map_sub, sub_mul]
    convert hd using 1
    ring
  have hu : C (a - b) ∈ q := ((Ideal.IsPrime.mem_or_mem (show q.IsPrime from inferInstance)) he).resolve_right hy
  by_contra hne
  exact (Ideal.IsPrime.ne_top (show q.IsPrime from inferInstance))
    (q.eq_top_of_isUnit_mem hu ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map C))

private theorem exists_pencilLine_in_open (V : (hypersurface (pencilQuartic_homogeneous ℂ)).Opens)
    (hV : ((V : Set (hypersurface (pencilQuartic_homogeneous ℂ)))ᶜ) ⊆ pencilAffine) :
    ∃ a : ℂ, Set.range (pencilLine a) ⊆ V := by
  classical
  have := hypersurfaceEmbedding_closed (pencilQuartic_homogeneous ℂ)
  have : IsProper (projectiveProjection 5) := projectiveProjection_proper 5
  have : IsProper (hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) ≫
      projectiveProjection 5) := inferInstance
  have hfin := finiteComplementOfProper
    (hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) ≫ projectiveProjection 5)
    pencilAffine V pencilAffine_affine hV
  by_contra hn
  have H (a : ℂ) : ∃ x, x ∈ Set.range (pencilLine a) ∧ x ∉ V := by
    by_contra h
    apply hn
    exact ⟨a, fun x hx ↦ by_contra (fun hv ↦ h ⟨x, hx, hv⟩)⟩
  choose x hx hxV using H
  have : Finite ↥((V : Set (hypersurface (pencilQuartic_homogeneous ℂ)))ᶜ) := hfin.to_subtype
  let g (a : ℂ) : ↥((V : Set (hypersurface (pencilQuartic_homogeneous ℂ)))ᶜ) := ⟨x a, hxV a⟩
  have hg : Function.Injective g := by
    intro a b hab
    have e : x a = x b := congrArg Subtype.val hab
    exact pencilLine_intersection (hV (hxV a)) (hx a) (e ▸ hx b)
  let : Finite ℂ := Finite.of_injective g hg
  exact not_finite ℂ

end


section

open MvPolynomial HomogeneousIdeal

private theorem proj_mem_range_of_ker_le {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f)
    (hs : Function.Surjective f) (x : Proj 𝒜)
    (hk : RingHom.ker f.toRingHom ≤ x.asHomogeneousIdeal.toIdeal) :
    x ∈ Set.range (Proj.map f hf) := by
  let I := x.asHomogeneousIdeal
  let K := I.map f
  have : I.toIdeal.IsPrime := x.isPrime
  have he : K.comap f = I := by
    apply toIdeal_injective
    change Ideal.comap f.toRingHom (Ideal.map f.toRingHom I.toIdeal) = I.toIdeal
    rw [Ideal.comap_map_of_surjective f.toRingHom hs, ← RingHom.ker_eq_comap_bot, sup_eq_left]
    exact hk
  have hK : K.toIdeal.IsPrime := Ideal.map_isPrime_of_surjective hs hk
  have hn : ¬ irrelevant ℬ ≤ K := by
    intro h
    apply x.not_irrelevant_le
    have hmap : (irrelevant 𝒜).map f ≤ irrelevant ℬ := by
      apply map_le_of_le_comap
      apply toIdeal_le_toIdeal_iff.mp
      apply (toIdeal_irrelevant_le _).mpr
      intro n hn g hg
      exact mem_irrelevant_of_mem ℬ hn (f.map_mem hg)
    have hh : irrelevant 𝒜 ≤ K.comap f := le_comap_of_map_le f (hmap.trans h)
    simpa only [he] using hh
  let y : Proj ℬ := ⟨K, hK, hn⟩
  refine ⟨y, ?_⟩
  apply ProjectiveSpectrum.ext
  exact he

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private theorem pencilSection_range_contains (x : hypersurface (pencilQuartic_homogeneous ℂ))
    (hx : x ∉ pencilAffine) : x ∈ Set.range pencilSection := by
  classical
  let F := pencilQuartic ℂ
  let G := sectionQuartic ℂ
  let A := MvPolynomial (Fin 6) ℂ
  let := quotientGradedRing _ _ (equationIdeal_homogeneous (pencilQuartic_homogeneous ℂ))
  let := quotientGradedRing _ _ (equationIdeal_homogeneous (sectionQuartic_homogeneous ℂ))
  let q := Ideal.Quotient.mk (equationIdeal F)
  let I := x.asHomogeneousIdeal.toIdeal
  let e := (Ideal.Quotient.mk I).comp q
  let α := e.comp (rename Fin.succ).toRingHom
  have h0 : e (X 0 : A) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    by_contra hn
    exact hx hn
  have he : e = α.comp (aeval (sectionVars ℂ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [α]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [sectionVars] using h0
      · change e (X j.succ) = α (aeval (sectionVars ℂ) (X j.succ))
        rw [aeval_X]
        change e (X j.succ) = e (rename Fin.succ (X j))
        rw [rename_X]
  have hG : α G = 0 := by
    have hF : e F = 0 := by
      change Ideal.Quotient.mk I (q F) = 0
      have hz : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
      rw [hz, map_zero]
    have hh := DFunLike.congr_fun he F
    change e F = α (aeval (sectionVars ℂ) (pencilQuartic ℂ)) at hh
    rwa [sectionVars_quartic, map_neg, hF, zero_eq_neg] at hh
  let f := gradedSubstitutionQuot (sectionVars ℂ) (sectionVars_homogeneous ℂ) (sectionVars_quartic_mem ℂ)
  have H (n : ℕ) (p) (hp : p ∈ quotientGrading (homogeneousSubmodule (Fin 5) ℂ) (equationIdeal G) n) :
      ∃ q ∈ quotientGrading (homogeneousSubmodule (Fin 6) ℂ) (equationIdeal F) n, f q = p :=
    gradedSubstitutionQuot_component _ _ _ Fin.succ (fun _ ↦ rfl) n ⟨p, hp⟩
  refine proj_mem_range_of_ker_le f (irrelevant_le_of_component_surjective f H) ?_ x ?_
  · intro p
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    refine ⟨q (rename Fin.succ P), ?_⟩
    change Ideal.Quotient.mk _ (aeval (sectionVars ℂ) (rename Fin.succ P)) = Ideal.Quotient.mk _ P
    congr 1
    have E : (aeval (sectionVars ℂ)).comp (rename Fin.succ) = AlgHom.id ℂ _ := by
      ext j
      simp [sectionVars]
    exact DFunLike.congr_fun E P
  · intro p hp
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    change Ideal.Quotient.mk (equationIdeal G) (aeval (sectionVars ℂ) P) = 0 at hp
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hp
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change e P = 0
    rw [he, RingHom.comp_apply]
    change α (aeval (sectionVars ℂ) P) = 0
    rw [hr, map_mul, hG, zero_mul]

end


section

open Polynomial
open scoped Polynomial

private def dualMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    DualNumber R →+* DualNumber S where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add f _ _
    · exact map_add f _ _
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul f _ _
    · let a : DualNumber S := ⟨f x.fst, f x.snd⟩
      let b : DualNumber S := ⟨f y.fst, f y.snd⟩
      change f (x * y).snd = (a * b).snd
      calc
        _ = f (x.fst * y.snd + x.snd * y.fst) := congrArg f (DualNumber.snd_mul x y)
        _ = a.fst * b.snd + a.snd * b.fst :=
          (map_add f _ _).trans (congrArg₂ (· + ·) (map_mul f _ _) (map_mul f _ _))
        _ = _ := (DualNumber.snd_mul a b).symm

private theorem dualMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    (dualMap g).comp (dualMap f) = dualMap (g.comp f) := rfl

private theorem dualFst_spec_surj (R : Type) [CommRing R] :
    Function.Surjective (Spec.map
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)) := by
  intro q
  let I := q.asIdeal
  have : I.IsPrime := q.isPrime
  let f := (TrivSqZeroExt.fstHom R R R).toRingHom
  have fs : Function.Surjective f := fun x ↦ ⟨⟨x, 0⟩, rfl⟩
  have hk : RingHom.ker f ≤ I := by
    intro x hx
    have h0 : x.fst = 0 := hx
    have hsq : x ^ 2 = 0 := by
      rw [pow_two]
      ext <;> simp [h0]
    exact (Ideal.IsPrime.mem_or_mem (show I.IsPrime from inferInstance)
      (by rw [← pow_two, hsq]; exact Ideal.zero_mem I)).elim id id
  let p : PrimeSpectrum R := ⟨Ideal.map f I, Ideal.map_isPrime_of_surjective fs hk⟩
  refine ⟨p, PrimeSpectrum.ext ?_⟩
  change Ideal.comap f (Ideal.map f I) = I
  rw [Ideal.comap_map_of_surjective _ fs, ← RingHom.ker_eq_comap_bot, sup_eq_left]
  exact hk

private noncomputable abbrev revLaurent : ℂ[X] →+* LaurentPolynomial ℂ :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

private noncomputable abbrev forwardLaurent : ℂ[X] →+* LaurentPolynomial ℂ :=
  Polynomial.toLaurent

private theorem laurentCoords_obstruction (a : ℂ)
    (u v : Fin 6 → DualNumber (ℂ[X]))
    (hu0 : u 0 = 1) (_hv2 : v 2 = 1)
    (huf : ∀ i, (u i).fst = (![1, 1, X, X, C a, C a] : Fin 6 → ℂ[X]) i)
    (hvf : ∀ i, (v i).fst = (![X, X, 1, 1, C a * X, C a * X] : Fin 6 → ℂ[X]) i)
    (hrel : ∀ i, dualMap revLaurent (v i) * dualMap forwardLaurent (u 2) =
      dualMap forwardLaurent (u i))
    (hF : 1 - u 1 ^ 4 + u 2 ^ 4 - u 3 ^ 4 + u 4 ^ 4 - u 5 ^ 4 +
      DualNumber.eps * u 1 * u 2 * u 3 = 0) : False := by
  have hU2 : (u 2).fst = X := huf 2
  have hs (i j : Fin 6) (hij : (v i).fst = (v j).fst) :
      ((u i).snd - (u j).snd).toLaurent =
        LaurentPolynomial.T 1 * ((v i).snd - (v j).snd).eval₂ LaurentPolynomial.C
          (LaurentPolynomial.T (-1)) := by
    have h : dualMap revLaurent (v i - v j) * dualMap forwardLaurent (u 2) =
        dualMap forwardLaurent (u i - u j) := by
      rw [map_sub, map_sub, sub_mul, hrel, hrel]
    have e := congrArg TrivSqZeroExt.snd h
    change revLaurent ((v i).fst - (v j).fst) * forwardLaurent (u 2).snd +
      revLaurent ((v i).snd - (v j).snd) * forwardLaurent (u 2).fst =
      forwardLaurent ((u i).snd - (u j).snd) at e
    rw [hij, sub_self, map_zero, zero_mul, zero_add, hU2, Polynomial.toLaurent_X,
      mul_comm] at e
    exact e.symm
  apply pencilNoLift (u 1) (u 2) (u 3) (u 4) (u 5) a
    ((v 1).snd - (v 0).snd) ((v 4).snd - (v 5).snd)
    (huf 1) (huf 2) (huf 3) (huf 4) (huf 5) _ (hs 4 5 ((hvf 4).trans (hvf 5).symm)) hF
  simpa only [hu0, TrivSqZeroExt.snd_one, sub_zero] using hs 1 0 ((hvf 1).trans (hvf 0).symm)

end


section

open MvPolynomial

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private noncomputable def hypersurfaceCast {R σ : Type} [CommRing R]
    {F G : MvPolynomial σ R} (e : F = G) {d : ℕ}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d) :
    hypersurface hF ≅ hypersurface hG := by
  subst G
  exact Iso.refl _

private theorem hypersurfaceCast_embedding {R σ : Type} [CommRing R]
    {F G : MvPolynomial σ R} (e : F = G) {d : ℕ}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d) :
    (hypersurfaceCast e hF hG).hom ≫ hypersurfaceEmbedding hG =
      hypersurfaceEmbedding hF := by
  subst G
  exact Category.id_comp _

private noncomputable abbrev castEmbeddedDeformation {σ : Type} [DecidableEq σ]
    {F : MvPolynomial σ (DualNumber ℂ)} {G : MvPolynomial σ ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d) (e : G = map pencilFst F)
    (hf : Flat (hypersurfaceProjection hF)) :
    EmbeddedDeformation (polynomialProjection ℂ σ) (hypersurfaceEmbedding hG) := by
  let D := hypersurfaceEmbeddedDeformation hF hf
  let C := hypersurfaceCast e hG (hF.map pencilFst)
  have hc := hypersurfaceCast_embedding e hG (hF.map pencilFst)
  refine
    { total := hypersurface hF
      toAmbient := hypersurfaceEmbedding hF ≫ polynomialMap pencilInl
      toBase := hypersurfaceProjection hF
      overBase := D.overBase
      closedImmersion := D.closedImmersion
      flat := D.flat
      specialFiber := C.hom ≫ hypersurfaceMap hF pencilFst
      fiberSquare := ?_
      liftsEmbedding := ?_ }
  · apply D.fiberSquare.of_iso' C (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · change C.hom ≫ hypersurfaceMap hF pencilFst = (C.hom ≫ hypersurfaceMap hF pencilFst) ≫ 𝟙 _
      exact (Category.comp_id _).symm
    · simpa only [Iso.refl_hom, Category.comp_id, ← Category.assoc] using
        congrArg (fun g ↦ g ≫ polynomialProjection ℂ σ) hc
    · change hypersurfaceProjection hF = hypersurfaceProjection hF ≫ 𝟙 _
      exact (Category.comp_id _).symm
    · simp
  · change (C.hom ≫ D.specialFiber) ≫ D.toAmbient = _
    rw [Category.assoc, D.liftsEmbedding, hc]

private theorem polynomialSubstitution_natural {R S σ τ : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : σ → MvPolynomial τ R) (g' : σ → MvPolynomial τ S)
    (h : ∀ i, map f (g i) = g' i)
    (hg : ∀ i, (g i).IsHomogeneous 1) (hg' : ∀ i, (g' i).IsHomogeneous 1)
    (s : τ → σ) (hs : ∀ i, g (s i) = X i) (hs' : ∀ i, g' (s i) = X i) :
    polynomialSubstitution g' hg' s hs' ≫ polynomialMap f =
      polynomialMap f ≫ polynomialSubstitution g hg s hs := by
  change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _ ≫ Proj.map _ _
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  apply GradedRingHom.ext
  have he : (aeval g').toRingHom.comp (map f) = (map f).comp (aeval g).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simpa using (h i).symm
  intro x
  exact DFunLike.congr_fun he x

private theorem sectionProjection_flat :
    Flat (hypersurfaceProjection (sectionQuartic_homogeneous (DualNumber ℂ))) := by
  let hh := sectionQuartic_homogeneous ℂ
  let e := hypersurfaceCast (sectionQuartic_map pencilInl).symm
    (sectionQuartic_homogeneous (DualNumber ℂ)) (hh.map pencilInl)
  have ht := hypersurfaceMap_isPullback hh pencilInl
  let : Flat (hypersurfaceProjection hh) := inferInstance
  have h := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) ht
    (show Flat (hypersurfaceProjection hh) from inferInstance)
  have : Flat (hypersurfaceProjection (hh.map pencilInl)) := h
  have hC : e.hom ≫ hypersurfaceProjection (hh.map pencilInl) =
      hypersurfaceProjection (sectionQuartic_homogeneous (DualNumber ℂ)) := by
    change e.hom ≫ hypersurfaceEmbedding (hh.map pencilInl) ≫ _ = _
    rw [← Category.assoc, hypersurfaceCast_embedding]
  rw [← hC]
  infer_instance

private noncomputable abbrev pencilSectionReduction :=
  (hypersurfaceCast (sectionQuartic_map pencilFst).symm
    (sectionQuartic_homogeneous ℂ)
    ((sectionQuartic_homogeneous (DualNumber ℂ)).map pencilFst)).hom ≫
    hypersurfaceMap (sectionQuartic_homogeneous (DualNumber ℂ)) pencilFst

private theorem pencilSection_reduction_pullback :
    IsPullback pencilSectionReduction (hypersurfaceProjection (sectionQuartic_homogeneous ℂ))
      (hypersurfaceProjection (sectionQuartic_homogeneous (DualNumber ℂ))) specialPoint := by
  let h := sectionQuartic_homogeneous (DualNumber ℂ)
  let e := hypersurfaceCast (sectionQuartic_map pencilFst).symm (sectionQuartic_homogeneous ℂ) (h.map pencilFst)
  apply (hypersurfaceMap_isPullback h pencilFst).of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp [pencilSectionReduction, e]
  · simp only [Iso.refl_hom, Category.comp_id]
    change e.hom ≫ hypersurfaceEmbedding (h.map pencilFst) ≫ _ = _
    rw [← Category.assoc, hypersurfaceCast_embedding]
  · simp
  · rfl

end


section

variable {X P Z T : Scheme.{0}} {p : P ⟶ ComplexBase} {j : X ⟶ P}
  (D : EmbeddedDeformation p j) (z : Z ⟶ X) (k : T ⟶ D.total)
  (r : Z ⟶ T) (pr : T ⟶ Z) (g : Z ⟶ ComplexBase)

private theorem vanishes_of_flat_subfamily [IsAffineHom k] [Flat (k ≫ D.toBase)]
    (h : IsPullback r g (k ≫ D.toBase) specialPoint)
    (hk : k ≫ D.toAmbient = pr ≫ z ≫ j) (hr : r ≫ k = z ≫ D.specialFiber) :
    (embeddedNormal D).vanishesOn z := by
  have : IsAffineHom dualProjection := by unfold dualProjection; infer_instance
  have := deformedAmbient_affine D
  intro U a
  let A := D.toAmbient ⁻¹ᵁ U.val
  let B := j ⁻¹ᵁ U.val
  let W := k ⁻¹ᵁ A
  let V := z ⁻¹ᵁ B
  have hW : IsAffineOpen W := (U.2.preimage D.toAmbient).preimage k
  have hV : V = r ⁻¹ᵁ W := by
    dsimp only [V, B, W, A]
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
      ← Scheme.Hom.comp_preimage, hr, Category.assoc, D.liftsEmbedding]
  let L := k.appLE A W le_rfl
  let M := r.appLE W V (by rw [hV])
  let N := specialReduce D U.val
  have hp : W ≤ pr ⁻¹ᵁ V := by
    dsimp only [W, A, V, B]
    rw [← Scheme.Hom.comp_preimage, hk, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
  have hp' : W ≤ (pr ≫ z ≫ j) ⁻¹ᵁ U.val := by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
    exact hp
  have hp'' : V ≤ (z ≫ j) ⁻¹ᵁ U.val := by rw [Scheme.Hom.comp_preimage]
  have hL : D.toAmbient.app U.val ≫ L =
      j.app U.val ≫ z.app B ≫ pr.appLE V W hp := by
    calc
      _ = (k ≫ D.toAmbient).appLE U.val W (by
        dsimp only [W]; rw [Scheme.Hom.comp_preimage]) := by
          rw [← Scheme.Hom.appLE_eq_app D.toAmbient]
          exact Scheme.Hom.appLE_comp_appLE k D.toAmbient U.val A W le_rfl le_rfl
      _ = (pr ≫ z ≫ j).appLE U.val W hp' := appLE_congr_hom hk _ _ _ _
      _ = (z ≫ j).appLE U.val V hp'' ≫ pr.appLE V W hp :=
        (Scheme.Hom.appLE_comp_appLE pr (z ≫ j) U.val V W hp'' hp).symm
      _ = _ := by
        have e : (z ≫ j).appLE U.val V hp'' = j.app U.val ≫ z.app B := by
          rw [← Scheme.Hom.appLE_eq_app j, ← Scheme.Hom.appLE_eq_app z]
          exact (Scheme.Hom.appLE_comp_appLE z j U.val B V le_rfl le_rfl).symm
        rw [e, Category.assoc]
  have hM : L ≫ M = N ≫ z.app B := by
    calc
      _ = (r ≫ k).appLE A V (by rw [Scheme.Hom.comp_preimage, ← hV]) :=
        (Scheme.Hom.appLE_comp_appLE r k A W V le_rfl _ )
      _ = (z ≫ D.specialFiber).appLE A V _ := appLE_congr_hom hr _ _ _ _
      _ = _ := by
        rw [← Scheme.Hom.appLE_eq_app z]
        exact (Scheme.Hom.appLE_comp_appLE z D.specialFiber A B V _ le_rfl).symm
  let b := normalWitness D U a
  have hb : L (D.toAmbient.app U.val a.val) = 0 := by
    rw [← CommRingCat.comp_apply, hL, CommRingCat.comp_apply,
      show j.app U.val a.val = 0 from a.property, map_zero]
  have he : parameter (k ≫ D.toBase) W * L b = 0 := by
    have e := congrArg (fun x : Γ(D.total, A) ↦ L x) (normalWitness_spec D U a)
    change L (parameter D.toBase A * b) = _ at e
    rw [map_mul] at e
    have hparam : L (parameter D.toBase A) = parameter (k ≫ D.toBase) W :=
      parameter_appLE D.toBase k _ _ le_rfl
    rw [hparam, hb] at e
    exact e
  have hz : M (L b) = 0 :=
    (restriction_reduction_kernel (k ≫ D.toBase) r g h W V hV hW (L b)).mpr
      ((parameter_annihilator (k ≫ D.toBase) W hW (L b)).mp he)
  change z.app B (N b) = 0
  rwa [← CommRingCat.comp_apply, ← hM, CommRingCat.comp_apply]

end


section

open scoped Polynomial
open MvPolynomial

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private noncomputable abbrev dualC : DualNumber ℂ →+* DualNumber (ℂ[X]) :=
  dualMap Polynomial.C

private noncomputable abbrev polyFst : DualNumber (ℂ[X]) →+* ℂ[X] :=
  (TrivSqZeroExt.fstHom (ℂ[X]) (ℂ[X]) (ℂ[X])).toRingHom

private noncomputable abbrev lineChart {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin 2) (t : S) : Spec (CommRingCat.of S) ⟶
      Proj (homogeneousSubmodule (Fin 2) R) :=
  Spec.map (CommRingCat.ofHom (evalChart f i (fun j ↦ if j = i then 1 else t))) ≫ polynomialChart i

private theorem lineChart_projection {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin 2) (t : S) :
    lineChart f i t ≫ polynomialProjection R (Fin 2) = Spec.map (CommRingCat.ofHom f) := by
  rw [Category.assoc, polynomialChart_proj, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext c
  exact eval₂Hom_C _ _ _

private theorem evalChart_map {R R' S S' σ : Type} [CommRing R] [CommRing R'] [CommRing S]
    [CommRing S'] [DecidableEq σ] (f : R →+* R') (g : S →+* S')
    (a : R →+* S) (b : R' →+* S') (h : b.comp f = g.comp a)
    (i : σ) (u : σ → S) (v : σ → S') (huv : ∀ k, g (u k) = v k) :
    Spec.map (CommRingCat.ofHom (evalChart b i v)) ≫ polynomialChart i ≫ polynomialMap f =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (evalChart a i u)) ≫
        polynomialChart i := by
  have e : (evalChart b i v).comp (map f) = g.comp (evalChart a i u) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change evalChart b i v (map f (C c)) = g (evalChart a i u (C c))
      simp only [map_C, evalChart, eval₂Hom_C]
      exact DFunLike.congr_fun h c
    · intro k
      change evalChart b i v (map f (X k)) = g (evalChart a i u (X k))
      simp only [map_X, evalChart, eval₂Hom_X', huv]
  calc
    _ = Spec.map (CommRingCat.ofHom ((evalChart b i v).comp (map f))) ≫ polynomialChart i := by
      rw [polynomialChart_map, ← Spec.map_comp_assoc]
      rfl
    _ = Spec.map (CommRingCat.ofHom (g.comp (evalChart a i u))) ≫ polynomialChart i := by rw [e]
    _ = _ := by
      rw [← Spec.map_comp_assoc (CommRingCat.ofHom (evalChart a i u)) (CommRingCat.ofHom g)]
      rfl

private theorem evalChart_post {R S T σ : Type} [CommRing R] [CommRing S] [CommRing T]
    [DecidableEq σ] (a : R →+* S) (g : S →+* T) (i : σ) (u : σ → S) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (evalChart a i u)) ≫
        polynomialChart i =
      Spec.map (CommRingCat.ofHom (evalChart (g.comp a) i (fun k ↦ g (u k)))) ≫
        polynomialChart i := by
  have e : g.comp (evalChart a i u) = evalChart (g.comp a) i (fun k ↦ g (u k)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change g (evalChart a i u (C c)) = evalChart (g.comp a) i _ (C c)
      simp [evalChart]
    · intro k
      change g (evalChart a i u (X k)) = evalChart (g.comp a) i _ (X k)
      simp [evalChart]
  calc
    _ = Spec.map (CommRingCat.ofHom (g.comp (evalChart a i u))) ≫ polynomialChart i := by
      rw [← Spec.map_comp_assoc]
      rfl
    _ = _ := by rw [e]

private noncomputable abbrev dualLineChart (i : Fin 2) :=
  lineChart dualC i (TrivSqZeroExt.inl Polynomial.X)

private noncomputable abbrev redLineChart (i : Fin 2) :=
  lineChart (Polynomial.C : ℂ →+* ℂ[X]) i Polynomial.X

private theorem dualLineChart_reduce (i : Fin 2) :
    Spec.map (CommRingCat.ofHom polyFst) ≫ dualLineChart i =
      redLineChart i ≫ polynomialMap pencilFst := by
  symm
  unfold dualLineChart redLineChart lineChart
  rw [Category.assoc]
  apply evalChart_map
  · apply RingHom.ext
    intro c
    rfl
  · intro k
    split <;> rfl

private theorem dualLineChart_overlap :
    Spec.map (CommRingCat.ofHom (dualMap forwardLaurent)) ≫ dualLineChart 0 =
      Spec.map (CommRingCat.ofHom (dualMap revLaurent)) ≫ dualLineChart 1 := by
  unfold dualLineChart lineChart
  rw [evalChart_post, evalChart_post]
  let f := dualMap (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  have h₀ : (dualMap forwardLaurent).comp dualC = f := by
    rw [dualMap_comp]
    congr 1
    apply RingHom.ext
    intro c
    exact Polynomial.toLaurent_C c
  have h₁ : (dualMap revLaurent).comp dualC = f := by
    rw [dualMap_comp]
    congr 1
    apply RingHom.ext
    intro c
    exact Polynomial.eval₂_C _ _
  rw [h₀, h₁]
  apply chart_transition
  · exact map_one _
  · exact map_one _
  · intro k
    fin_cases k
    · change dualMap revLaurent (if (0 : Fin 2) = 1 then 1 else TrivSqZeroExt.inl Polynomial.X) *
        dualMap forwardLaurent (if (1 : Fin 2) = 0 then 1 else TrivSqZeroExt.inl Polynomial.X) =
        dualMap forwardLaurent (if (0 : Fin 2) = 0 then 1 else TrivSqZeroExt.inl Polynomial.X)
      rw [if_neg (by decide : (0 : Fin 2) ≠ 1), if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos rfl, map_one]
      apply TrivSqZeroExt.ext
      · change revLaurent Polynomial.X * forwardLaurent Polynomial.X = 1
        change Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) Polynomial.X *
          Polynomial.toLaurent Polynomial.X = 1
        rw [Polynomial.eval₂_X, Polynomial.toLaurent_X, ← LaurentPolynomial.T_add]
        norm_num
      · rw [DualNumber.snd_mul]
        change revLaurent Polynomial.X * forwardLaurent 0 +
          revLaurent (0 : ℂ[X]) * forwardLaurent Polynomial.X = 0
        simp
    · change dualMap revLaurent (if (1 : Fin 2) = 1 then 1 else TrivSqZeroExt.inl Polynomial.X) *
        dualMap forwardLaurent (if (1 : Fin 2) = 0 then 1 else TrivSqZeroExt.inl Polynomial.X) =
        dualMap forwardLaurent (if (1 : Fin 2) = 0 then 1 else TrivSqZeroExt.inl Polynomial.X)
      rw [if_pos rfl, map_one, one_mul]

end

section

open scoped Polynomial
open MvPolynomial

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private noncomputable abbrev pencilDeformation :=
  castEmbeddedDeformation pencilDeformed_homogeneous (pencilQuartic_homogeneous ℂ)
    pencilDeformed_reduce.symm (by
      have : Smooth (hypersurfaceProjection pencilDeformed_homogeneous) := pencilDeformed_smooth
      infer_instance)

private theorem pencilDeformation_special_embedding :
    pencilDeformation.specialFiber ≫ hypersurfaceEmbedding pencilDeformed_homogeneous =
      hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) ≫ polynomialMap pencilFst := by
  change (_ ≫ hypersurfaceMap pencilDeformed_homogeneous pencilFst) ≫ _ = _
  rw [Category.assoc, hypersurfaceMap_embedding, ← Category.assoc, hypersurfaceCast_embedding]

private noncomputable abbrev lineChartCoords (a : ℂ) (i : Fin 2) (k : Fin 6) : ℂ[X] :=
  eval₂Hom Polynomial.C (fun j : Fin 2 ↦ if j = i then 1 else Polynomial.X) (lineVars a k)

private theorem lineChartCoords_zero (a : ℂ) (k : Fin 6) :
    lineChartCoords a 0 k = (![1, 1, Polynomial.X, Polynomial.X, Polynomial.C a, Polynomial.C a] :
      Fin 6 → ℂ[X]) k := by
  fin_cases k <;> simp [lineChartCoords, lineVars, Matrix.cons_val_zero]

private theorem lineChartCoords_one (a : ℂ) (k : Fin 6) :
    lineChartCoords a 1 k =
      (![Polynomial.X, Polynomial.X, 1, 1, Polynomial.C a * Polynomial.X, Polynomial.C a * Polynomial.X] :
        Fin 6 → ℂ[X]) k := by
  fin_cases k <;> simp [lineChartCoords, lineVars, Matrix.cons_val_zero]

private theorem redLineChart_embedding (a : ℂ) (i : Fin 2) :
    redLineChart i ≫ pencilLineAmbient a =
      Spec.map (CommRingCat.ofHom (evalChart Polynomial.C (lineIndices i) (lineChartCoords a i))) ≫
        polynomialChart (lineIndices i) := by
  exact polynomialSubstitution_chart (lineVars a) (lineVars_homogeneous a) lineIndices
    (lineVars_right a) Polynomial.C i _ (if_pos rfl) _ (lineVars_right a i)

private theorem pencilLine_over (a : ℂ) :
    pencilLine a ≫ hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) ≫ projectiveProjection 5 =
      polynomialProjection ℂ (Fin 2) := by
  rw [← Category.assoc, pencilLine_embedding]
  apply (polynomialChartCover ℂ (Fin 2)).hom_ext
  intro i
  let f := (MvPolynomial.C : ℂ →+* chartRing ℂ (Fin 2) i)
  let u : Fin 2 → chartRing ℂ (Fin 2) i := fun k ↦ dehomEval ℂ (Fin 2) i (X k)
  have hu : u i = 1 := dehomEval_X_self ℂ (Fin 2) i
  have he : evalChart f i u = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact eval₂Hom_C _ _ _
    · intro k
      change evalChart f i u (X k) = X k
      rw [eval₂Hom_X']
      simp [u, dehomEval, k.property]
  have H := polynomialSubstitution_chart (lineVars a) (lineVars_homogeneous a) lineIndices
    (lineVars_right a) f i u hu (lineIndices i) (lineVars_right a i)
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id (chartRing ℂ (Fin 2) i))) =
      𝟙 (Spec (CommRingCat.of (chartRing ℂ (Fin 2) i))) := Spec.map_id _
  rw [he, hid, Category.id_comp] at H
  change polynomialChart i ≫ pencilLineAmbient a ≫ polynomialProjection ℂ (Fin 6) = _
  rw [← Category.assoc, H, Category.assoc, polynomialChart_proj, polynomialChart_proj, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact eval₂Hom_C _ _ _

private theorem extract_pencil_coords (a : ℂ) (i : Fin 2)
    (φ : Proj (homogeneousSubmodule (Fin 2) (DualNumber ℂ)) ⟶ pencilDeformation.total)
    (hbase : φ ≫ pencilDeformation.toBase = polynomialProjection (DualNumber ℂ) (Fin 2))
    (hred : polynomialMap pencilFst ≫ φ = pencilLine a ≫ pencilDeformation.specialFiber) :
    ∃ u : Fin 6 → DualNumber (ℂ[X]),
      u (lineIndices i) = 1 ∧ eval₂Hom dualC u pencilDeformed = 0 ∧
      (∀ k, (u k).fst = lineChartCoords a i k) ∧
      dualLineChart i ≫ φ ≫ hypersurfaceEmbedding pencilDeformed_homogeneous =
        Spec.map (CommRingCat.ofHom (evalChart dualC (lineIndices i) u)) ≫
          polynomialChart (lineIndices i) := by
  let j := lineIndices i
  let φ' := dualLineChart i ≫ φ
  have hred' : Spec.map (CommRingCat.ofHom polyFst) ≫ φ' ≫
      hypersurfaceEmbedding pencilDeformed_homogeneous =
        Spec.map (CommRingCat.ofHom (evalChart Polynomial.C j (lineChartCoords a i))) ≫
          polynomialChart j ≫ polynomialMap pencilFst := by
    have H : pencilLine a ≫ (pencilDeformation.specialFiber ≫
        hypersurfaceEmbedding pencilDeformed_homogeneous) = pencilLineAmbient a ≫ polynomialMap pencilFst := by
      rw [pencilDeformation_special_embedding, ← Category.assoc, pencilLine_embedding]
    calc
      _ = (Spec.map (CommRingCat.ofHom polyFst) ≫ dualLineChart i) ≫
          φ ≫ hypersurfaceEmbedding pencilDeformed_homogeneous := by
        exact (Category.assoc _ _ _).symm
      _ = redLineChart i ≫ (polynomialMap pencilFst ≫ φ) ≫
          hypersurfaceEmbedding pencilDeformed_homogeneous := by
        rw [dualLineChart_reduce]
        exact (Category.assoc _ _ _).trans (congrArg (fun g ↦ redLineChart i ≫ g) (Category.assoc _ _ _).symm)
      _ = (redLineChart i ≫ pencilLineAmbient a) ≫ polynomialMap pencilFst := by
        rw [hred, Category.assoc (pencilLine a), H]
        exact (Category.assoc _ _ _).symm
      _ = _ := by rw [redLineChart_embedding, Category.assoc]
  have hrange : Set.range (φ' ≫ hypersurfaceEmbedding pencilDeformed_homogeneous) ⊆
      Set.range (polynomialChart (R := DualNumber ℂ) j) := by
    rintro x ⟨y, rfl⟩
    obtain ⟨t, rfl⟩ := dualFst_spec_surj (ℂ[X]) y
    have H := congrArg (fun f : Spec (CommRingCat.of (ℂ[X])) ⟶
      Proj (homogeneousSubmodule (Fin 6) (DualNumber ℂ)) ↦ f t) hred'
    change (φ' ≫ hypersurfaceEmbedding pencilDeformed_homogeneous) ((Spec.map (CommRingCat.ofHom polyFst)) t) = _ at H
    rw [H]
    rw [polynomialChart_map, ← Category.assoc]
    exact ⟨_, rfl⟩
  have hb : φ' ≫ hypersurfaceProjection pencilDeformed_homogeneous =
      Spec.map (CommRingCat.ofHom dualC) := by
    change (dualLineChart i ≫ φ) ≫ pencilDeformation.toBase = _
    rw [Category.assoc, hbase, lineChart_projection]
  obtain ⟨u, hu, heq, hφ⟩ := extractChart pencilDeformed_homogeneous dualC j φ' hb hrange
  have hφ' : dualLineChart i ≫ φ ≫ hypersurfaceEmbedding pencilDeformed_homogeneous = _ :=
    (Category.assoc _ _ _).symm.trans hφ
  refine ⟨u, hu, heq, ?_, hφ'⟩
  have e : Spec.map (CommRingCat.ofHom (evalChart Polynomial.C j (fun k ↦ (u k).fst))) ≫
      polynomialChart j ≫ polynomialMap pencilFst =
        Spec.map (CommRingCat.ofHom (evalChart Polynomial.C j (lineChartCoords a i))) ≫
          polynomialChart j ≫ polynomialMap pencilFst := by
    have H := evalChart_map pencilFst polyFst dualC Polynomial.C (by apply RingHom.ext; intro c; rfl)
      j u (fun k ↦ (u k).fst) (fun _ ↦ rfl)
    exact H.trans ((congrArg (fun g ↦ Spec.map (CommRingCat.ofHom polyFst) ≫ g) hφ.symm).trans hred')
  have : IsClosedImmersion (polynomialMap (σ := Fin 6) pencilFst) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      (polynomialMap_isPullback (σ := Fin 6) pencilFst).flip specialPoint_closed
  have ec := (cancel_mono (polynomialMap (σ := Fin 6) pencilFst)).mp
    ((Category.assoc _ _ _).trans (e.trans (Category.assoc _ _ _).symm))
  have hc : lineChartCoords a i j = 1 := by
    change eval₂Hom _ _ (lineVars a (lineIndices i)) = _
    rw [lineVars_right, eval₂Hom_X', if_pos rfl]
  have ee := equalChartCoords Polynomial.C j (show (u j).fst = 1 by rw [hu]; rfl) hc ec
  exact congrFun ee

private theorem pencilLift_impossible (a : ℂ)
    (φ : Proj (homogeneousSubmodule (Fin 2) (DualNumber ℂ)) ⟶ pencilDeformation.total)
    (hbase : φ ≫ pencilDeformation.toBase = polynomialProjection (DualNumber ℂ) (Fin 2))
    (hred : polynomialMap pencilFst ≫ φ = pencilLine a ≫ pencilDeformation.specialFiber) : False := by
  obtain ⟨u, hu, hF, huf, hφ⟩ := extract_pencil_coords a 0 φ hbase hred
  obtain ⟨v, hv, _, hvf, hψ⟩ := extract_pencil_coords a 1 φ hbase hred
  change u 0 = 1 at hu
  change v 2 = 1 at hv
  have e : Spec.map (CommRingCat.ofHom (dualMap forwardLaurent)) ≫
      (Spec.map (CommRingCat.ofHom (evalChart dualC 0 u)) ≫ polynomialChart 0) =
      Spec.map (CommRingCat.ofHom (dualMap revLaurent)) ≫
      (Spec.map (CommRingCat.ofHom (evalChart dualC 2 v)) ≫ polynomialChart 2) := by
    change dualLineChart 0 ≫ φ ≫ hypersurfaceEmbedding pencilDeformed_homogeneous =
      Spec.map (CommRingCat.ofHom (evalChart dualC 0 u)) ≫ polynomialChart 0 at hφ
    change dualLineChart 1 ≫ φ ≫ hypersurfaceEmbedding pencilDeformed_homogeneous =
      Spec.map (CommRingCat.ofHom (evalChart dualC 2 v)) ≫ polynomialChart 2 at hψ
    rw [← hφ, ← hψ]
    simpa only [Category.assoc] using congrArg
      (fun f : _ ⟶ _ ↦ f ≫ φ ≫ hypersurfaceEmbedding pencilDeformed_homogeneous)
      dualLineChart_overlap
  rw [evalChart_post, evalChart_post] at e
  have hcompat : (dualMap revLaurent).comp dualC = (dualMap forwardLaurent).comp dualC := by
    rw [dualMap_comp, dualMap_comp]
    congr 1
    apply RingHom.ext
    intro c
    exact (Polynomial.eval₂_C _ _).trans (Polynomial.toLaurent_C c).symm
  rw [hcompat] at e
  have hU : (u 2).fst = Polynomial.X := (huf 2).trans (lineChartCoords_zero a 2)
  have hunit : IsUnit (dualMap forwardLaurent (u 2)) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    change IsUnit (forwardLaurent (u 2).fst)
    rw [hU, Polynomial.toLaurent_X]
    exact LaurentPolynomial.isUnit_T 1
  have er := chart_transition_eq _ 0 2 _ _ (by rw [hu, map_one]) (by rw [hv, map_one]) hunit e
  apply laurentCoords_obstruction a u v hu hv
    (fun k ↦ (huf k).trans (lineChartCoords_zero a k))
    (fun k ↦ (hvf k).trans (lineChartCoords_one a k)) er
  have heps : dualC DualNumber.eps = DualNumber.eps := by
    apply TrivSqZeroExt.ext
    · exact map_zero Polynomial.C
    · exact map_one Polynomial.C
  simp only [pencilDeformed, pencilQuartic, pencilPerturbation, map_add, map_sub, map_mul,
    map_pow, eval₂Hom_X', eval₂Hom_C, hu, heps, one_pow] at hF
  simpa only [one_mul, mul_assoc] using hF

end

section

open MvPolynomial

noncomputable local instance {R σ : Type} [CommRing R] :
    GradedRing (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

private noncomputable abbrev pencilSectionProjection :=
  (hypersurfaceCast (sectionQuartic_map pencilInl).symm
    (sectionQuartic_homogeneous (DualNumber ℂ))
    ((sectionQuartic_homogeneous ℂ).map pencilInl)).hom ≫
    hypersurfaceMap (sectionQuartic_homogeneous ℂ) pencilInl

private noncomputable abbrev sectionAmbient (R : Type) [CommRing R] :=
  polynomialSubstitution (sectionVars R) (sectionVars_homogeneous R) Fin.succ (fun _ ↦ rfl)

private theorem sectionAmbient_natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    sectionAmbient S ≫ polynomialMap f = polynomialMap f ≫ sectionAmbient R := by
  apply polynomialSubstitution_natural
  intro i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · change map f 0 = 0
    exact map_zero _
  · change map f (X k) = X k
    exact map_X _ _

private theorem pencilSectionProjection_embedding :
    pencilSectionProjection ≫ hypersurfaceEmbedding (sectionQuartic_homogeneous ℂ) =
      hypersurfaceEmbedding (sectionQuartic_homogeneous (DualNumber ℂ)) ≫ polynomialMap pencilInl := by
  dsimp only [pencilSectionProjection]
  rw [Category.assoc, hypersurfaceMap_embedding, ← Category.assoc, hypersurfaceCast_embedding]

private theorem pencilSectionReduction_embedding :
    pencilSectionReduction ≫ hypersurfaceEmbedding (sectionQuartic_homogeneous (DualNumber ℂ)) =
      hypersurfaceEmbedding (sectionQuartic_homogeneous ℂ) ≫ polynomialMap pencilFst := by
  dsimp only [pencilSectionReduction]
  rw [Category.assoc, hypersurfaceMap_embedding, ← Category.assoc, hypersurfaceCast_embedding]

private theorem pencilDeformedSection_embedding :
    pencilDeformedSection ≫ hypersurfaceEmbedding pencilDeformed_homogeneous =
      hypersurfaceEmbedding (sectionQuartic_homogeneous (DualNumber ℂ)) ≫ sectionAmbient (DualNumber ℂ) :=
  hypersurfaceSubstitution_embedding _ _ _ _ _ _ _

private theorem pencilSection_embedding :
    pencilSection ≫ hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) =
      hypersurfaceEmbedding (sectionQuartic_homogeneous ℂ) ≫ sectionAmbient ℂ :=
  hypersurfaceSubstitution_embedding _ _ _ _ _ _ _

private theorem pencilSection_toAmbient :
    pencilDeformedSection ≫ pencilDeformation.toAmbient =
      pencilSectionProjection ≫ pencilSection ≫ hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) := by
  change pencilDeformedSection ≫ hypersurfaceEmbedding pencilDeformed_homogeneous ≫ polynomialMap pencilInl = _
  rw [← Category.assoc, pencilDeformedSection_embedding, Category.assoc, sectionAmbient_natural,
    ← Category.assoc, ← pencilSectionProjection_embedding, Category.assoc, pencilSection_embedding]

private theorem pencilSection_compatible :
    pencilSectionReduction ≫ pencilDeformedSection = pencilSection ≫ pencilDeformation.specialFiber := by
  have := hypersurfaceEmbedding_closed pencilDeformed_homogeneous
  apply (cancel_mono (hypersurfaceEmbedding pencilDeformed_homogeneous)).mp
  calc
    _ = pencilSectionReduction ≫ (hypersurfaceEmbedding (sectionQuartic_homogeneous (DualNumber ℂ)) ≫ sectionAmbient (DualNumber ℂ)) := by
      rw [Category.assoc, pencilDeformedSection_embedding]
    _ = hypersurfaceEmbedding (sectionQuartic_homogeneous ℂ) ≫ polynomialMap pencilFst ≫ sectionAmbient (DualNumber ℂ) := by
      rw [← Category.assoc, pencilSectionReduction_embedding, Category.assoc]
    _ = _ := by
      rw [← sectionAmbient_natural, ← Category.assoc, ← pencilSection_embedding]
      exact (congrArg (fun f ↦ pencilSection ≫ f) pencilDeformation_special_embedding).symm.trans
        (Category.assoc pencilSection pencilDeformation.specialFiber
          (hypersurfaceEmbedding pencilDeformed_homogeneous)).symm

private theorem sectionAmbient_over {R : Type} [CommRing R] :
    sectionAmbient R ≫ polynomialProjection R (Fin 6) = polynomialProjection R (Fin 5) := by
  apply (polynomialChartCover R (Fin 5)).hom_ext
  intro i
  let f := (MvPolynomial.C : R →+* chartRing R (Fin 5) i)
  let u : Fin 5 → chartRing R (Fin 5) i := fun k ↦ dehomEval R (Fin 5) i (X k)
  have hu : u i = 1 := dehomEval_X_self R (Fin 5) i
  have he : evalChart f i u = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact eval₂Hom_C _ _ _
    · intro k
      change evalChart f i u (X k) = X k
      rw [eval₂Hom_X']
      simp [u, dehomEval, k.property]
  have H := polynomialSubstitution_chart (sectionVars R) (sectionVars_homogeneous R)
    Fin.succ (fun _ ↦ rfl) f i u hu i.succ rfl
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id (chartRing R (Fin 5) i))) =
      𝟙 (Spec (CommRingCat.of (chartRing R (Fin 5) i))) := Spec.map_id _
  rw [he, hid, Category.id_comp] at H
  change polynomialChart i ≫ sectionAmbient R ≫ polynomialProjection R (Fin 6) = _
  rw [← Category.assoc, H, Category.assoc, polynomialChart_proj, polynomialChart_proj, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact eval₂Hom_C _ _ _

private theorem pencilSection_toBase :
    pencilDeformedSection ≫ pencilDeformation.toBase =
      hypersurfaceProjection (sectionQuartic_homogeneous (DualNumber ℂ)) := by
  change pencilDeformedSection ≫ hypersurfaceEmbedding pencilDeformed_homogeneous ≫
    polynomialProjection (DualNumber ℂ) (Fin 6) = _
  rw [← Category.assoc, pencilDeformedSection_embedding, Category.assoc, sectionAmbient_over]

private theorem pencilNormal_vanishes :
    (embeddedNormal pencilDeformation).vanishesOn pencilSection := by
  have : IsClosedImmersion (show _ ⟶ pencilDeformation.total from pencilDeformedSection) := pencilDeformedSection_closed
  have : IsAffineHom (show _ ⟶ pencilDeformation.total from pencilDeformedSection) := inferInstance
  have : Flat (pencilDeformedSection ≫ pencilDeformation.toBase) := by
    rw [pencilSection_toBase]
    exact sectionProjection_flat
  apply vanishes_of_flat_subfamily pencilDeformation pencilSection pencilDeformedSection pencilSectionReduction pencilSectionProjection
    (hypersurfaceProjection (sectionQuartic_homogeneous ℂ))
  · rw [pencilSection_toBase]
    exact pencilSection_reduction_pullback
  · exact pencilSection_toAmbient
  · exact pencilSection_compatible

private theorem pencilLift_exists (U : pencilDeformation.total.Opens)
    (ht : pencilDeformation.trivialOn U) (a : ℂ)
    (ha : Set.range (pencilLine a) ⊆ pencilDeformation.specialFiber ⁻¹ᵁ U) :
    ∃ φ : Proj (homogeneousSubmodule (Fin 2) (DualNumber ℂ)) ⟶ pencilDeformation.total,
      φ ≫ pencilDeformation.toBase = polynomialProjection (DualNumber ℂ) (Fin 2) ∧
      polynomialMap pencilFst ≫ φ = pencilLine a ≫ pencilDeformation.specialFiber := by
  let D := pencilDeformation
  let V := D.specialFiber ⁻¹ᵁ U
  let v := V.ι ≫ hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) ≫ polynomialProjection ℂ (Fin 6)
  let i : V.toScheme ⟶ pullback v dualProjection :=
    pullback.lift (𝟙 V.toScheme) (v ≫ specialPoint) (by simp [specialPoint_dualProjection])
  obtain ⟨f, hf, hs⟩ := existsLiftOfTrivialOn D U ht
  change pullback v dualProjection ⟶ D.total at f
  change f ≫ D.toBase = pullback.snd v dualProjection at hf
  change i ≫ f = V.ι ≫ D.specialFiber at hs
  let l := IsOpenImmersion.lift V.ι (pencilLine a) (by
    rw [Scheme.Opens.range_ι]
    exact ha)
  have hl : l ≫ V.ι = pencilLine a := IsOpenImmersion.lift_fac _ _ _
  have hv : l ≫ v = polynomialProjection ℂ (Fin 2) := by
    dsimp only [v]
    rw [← Category.assoc, hl]
    exact pencilLine_over a
  let pr := polynomialMap (σ := Fin 2) pencilInl
  let red := polynomialMap (σ := Fin 2) pencilFst
  let q := polynomialProjection (DualNumber ℂ) (Fin 2)
  let g : Proj (homogeneousSubmodule (Fin 2) (DualNumber ℂ)) ⟶ pullback v dualProjection :=
    pullback.lift (pr ≫ l) q (by
    rw [Category.assoc, hv]
    exact (polynomialMap_isPullback (σ := Fin 2) pencilInl).w)
  have hgf : g ≫ pullback.fst v dualProjection = pr ≫ l := pullback.lift_fst _ _ _
  have hgs : g ≫ pullback.snd v dualProjection = q := pullback.lift_snd _ _ _
  have hif : i ≫ pullback.fst v dualProjection = 𝟙 _ := pullback.lift_fst _ _ _
  have his : i ≫ pullback.snd v dualProjection = v ≫ specialPoint := pullback.lift_snd _ _ _
  have hredPr : red ≫ pr = 𝟙 _ := polynomialMap_reduce (Fin 2)
  have hg : red ≫ g = l ≫ i := by
    apply pullback.hom_ext
    · rw [Category.assoc red, Category.assoc l, hgf, hif, ← Category.assoc red, hredPr,
        Category.id_comp, Category.comp_id]
    · rw [Category.assoc red, Category.assoc l, hgs, his, ← Category.assoc l, hv]
      exact (polynomialMap_isPullback (σ := Fin 2) pencilFst).w
  refine ⟨g ≫ f, ?_, ?_⟩
  · change (g ≫ f) ≫ D.toBase = q
    exact (Category.assoc _ _ _).trans ((congrArg (fun k ↦ g ≫ k) hf).trans hgs)
  · change red ≫ (g ≫ f) = _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k ↦ k ≫ f) hg).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun k ↦ l ≫ k) hs).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ D.specialFiber) hl)))))

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145476.main) := by
  intro h
  have := pencil_isIntegral
  have := section_isIntegral
  have := hypersurfaceEmbedding_closed (pencilQuartic_homogeneous ℂ)
  have : Smooth (hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ) ≫ projectiveProjection 5) := pencil_smooth
  have := pencilSection_closed
  let D : EmbeddedDeformation (projectiveProjection 5) (hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ)) := pencilDeformation
  obtain ⟨U, hU, hT⟩ := h 5 _ _ (hypersurfaceEmbedding (pencilQuartic_homogeneous ℂ))
    pencilSection D (embeddedNormal D) (embeddedNormal_corresponds D) pencilNormal_vanishes
  let V := D.specialFiber ⁻¹ᵁ U
  have hV : ((V : Set (hypersurface (pencilQuartic_homogeneous ℂ)))ᶜ) ⊆ pencilAffine := by
    intro x hx
    by_contra hn
    obtain ⟨y, rfl⟩ := pencilSection_range_contains x hn
    exact hx (hU y)
  obtain ⟨a, ha⟩ := exists_pencilLine_in_open V hV
  obtain ⟨φ, hp, hr⟩ := pencilLift_exists U hT a ha
  exact pencilLift_impossible a φ hp hr
