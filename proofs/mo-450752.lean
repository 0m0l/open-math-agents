import OMAStatements.S_mo_450752
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

namespace Mo450752Proof

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace OMA.S_mo_450752

open Polynomial

/-- The maximal ideal of `R` is generated modulo `𝔪²` by at most two elements. -/
private def CotangentTwoGen (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  let m := IsLocalRing.maximalIdeal R
  ∃ a b : R, a ∈ m ∧ b ∈ m ∧ ∀ z ∈ m, ∃ r s : R, z - (r * a + s * b) ∈ m * m

private lemma cotangentTwoGen_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R →+* S) (hbij : Function.Bijective e) (hR : CotangentTwoGen R) :
    CotangentTwoGen S := by
  let eq := RingEquiv.ofBijective e hbij
  have hmax : ∀ x : R, x ∈ IsLocalRing.maximalIdeal R ↔ eq x ∈ IsLocalRing.maximalIdeal S :=
    fun x => not_congr ⟨fun h => h.map eq.toRingHom, fun h => by
      have := h.map eq.symm.toRingHom; exact eq.symm_apply_apply x ▸ this⟩
  obtain ⟨a, b, ha, hb, hgen⟩ := hR
  refine ⟨eq a, eq b, (hmax a).mp ha, (hmax b).mp hb, fun z hz => ?_⟩
  obtain ⟨r, s, hrs⟩ := hgen (eq.symm z) ((hmax _).mpr (by rwa [eq.apply_symm_apply]))
  refine ⟨eq r, eq s, ?_⟩
  have himg : eq (eq.symm z - (r * a + s * b)) ∈
      IsLocalRing.maximalIdeal S * IsLocalRing.maximalIdeal S :=
    Submodule.smul_induction_on hrs
      (fun u hu v hv => by
        rw [smul_eq_mul, map_mul]
        exact Ideal.mul_mem_mul ((hmax u).mp hu) ((hmax v).mp hv))
      (fun u v hu hv => by rw [map_add]; exact add_mem hu hv)
  simpa only [map_sub, map_add, map_mul, eq.apply_symm_apply] using himg

private lemma poly_poly_cotangentTwoGen (Q : Ideal (Polynomial (Polynomial ℂ))) [Q.IsPrime] :
    CotangentTwoGen (Localization.AtPrime Q) := by
  classical
  have hnum : ∀ (f : Polynomial (Polynomial ℂ)) (s : Q.primeCompl),
      IsLocalization.mk' (Localization.AtPrime Q) f s ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) → f ∈ Q := fun f s hz => by
    have h1 : algebraMap _ (Localization.AtPrime Q) f =
        algebraMap _ _ s.1 * IsLocalization.mk' _ f s := (IsLocalization.mk'_spec' _ f s).symm
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q f).mp
      (h1 ▸ Ideal.mul_mem_left _ _ hz)
  let q0 : Ideal (Polynomial ℂ) := Q.comap Polynomial.C
  have _ : q0.IsPrime := Ideal.IsPrime.comap Polynomial.C
  by_cases hq0 : q0 = ⊥
  · let K := FractionRing (Polynomial ℂ)
    let _ : Field K := inferInstance
    let φ : Polynomial (Polynomial ℂ) →+* Polynomial K :=
      Polynomial.mapRingHom (algebraMap (Polynomial ℂ) K)
    have hC : ∀ p : Polynomial ℂ, φ (Polynomial.C p) = Polynomial.C (algebraMap _ K p) :=
      fun p => by simp [φ]
    have hdisj : ∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.C p ∈ Q.primeCompl :=
      fun p hp hm => hp (Ideal.mem_bot.mp (hq0 ▸ hm))
    have hclear : ∀ h : Polynomial K, ∃ d : Polynomial ℂ, d ≠ 0 ∧
        ∃ f : Polynomial (Polynomial ℂ),
          Polynomial.C (algebraMap (Polynomial ℂ) K d) * h = φ f := fun h => by
      induction h using Polynomial.induction_on' with
      | add u v hu hv =>
        obtain ⟨du, hdu, fu, hfu⟩ := hu; obtain ⟨dv, hdv, fv, hfv⟩ := hv
        exact ⟨du * dv, mul_ne_zero hdu hdv, Polynomial.C dv * fu + Polynomial.C du * fv, by
          simp only [map_add, map_mul, hC]; rw [ show C ((algebraMap ℂ[X] K) du) * C ((algebraMap ℂ[X] K) dv) * (u + v) = C ((algebraMap ℂ[X] K) dv) * (C ((algebraMap ℂ[X] K) du) * u) + C ((algebraMap ℂ[X] K) du) * (C ((algebraMap ℂ[X] K) dv) * v) by ring, hfu, hfv]⟩
      | monomial n a =>
        obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℂ)) a
        change IsLocalization.mk' K num den = a at hnd; subst hnd
        exact ⟨den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, Polynomial.monomial n num, by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul,
            IsLocalization.mk'_spec', ← Polynomial.C_mul_X_pow_eq_monomial]; simp [φ]⟩
    let QK : Ideal (Polynomial K) := Ideal.map φ Q
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal QK).principal
    have hgQ : g ∈ QK := by rw [hg]; exact Ideal.subset_span rfl
    obtain ⟨d0, hd0, f0, hf0, hdf0⟩ : ∃ d : Polynomial ℂ, d ≠ 0 ∧ ∃ f ∈ Q,
        Polynomial.C (algebraMap (Polynomial ℂ) K d) * g = φ f :=
      Submodule.span_induction
        (fun _ ⟨f, hf, hfe⟩ => ⟨1, one_ne_zero, f, hf, by subst hfe; simp⟩)
        ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩
        (fun _ _ _ _ ⟨du, hdu, fu, hfu, hu⟩ ⟨dv, hdv, fv, hfv, hv⟩ =>
          ⟨du * dv, mul_ne_zero hdu hdv, Polynomial.C dv * fu + Polynomial.C du * fv,
            add_mem (Q.mul_mem_left _ hfu) (Q.mul_mem_left _ hfv), by
              simp only [map_add, map_mul, hC, ← hu, ← hv]; ring⟩)
        (fun r _ _ ⟨du, hdu, fu, hfu, hu⟩ => by
          obtain ⟨dr, hdr, fr, hfr⟩ := hclear r
          exact ⟨dr * du, mul_ne_zero hdr hdu, fr * fu, Q.mul_mem_left _ hfu, by
            simp only [smul_eq_mul, map_mul, ← hfr, ← hu]; ring⟩) hgQ
    have hφ_inj : Function.Injective φ :=
      Polynomial.map_injective _ (IsFractionRing.injective (Polynomial ℂ) K)
    let x0 : Localization.AtPrime Q := algebraMap _ _ f0
    have hx0 : x0 ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q f0).mpr hf0
    refine ⟨x0, 0, hx0, zero_mem _, fun z hz => ?_⟩
    obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    change IsLocalization.mk' _ f s = z at hfs; subst hfs
    have hφf : φ f ∈ QK := Ideal.mem_map_of_mem φ (hnum f s hz)
    rw [hg, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hφf
    obtain ⟨q, hq⟩ := hφf
    obtain ⟨dq, hdq, fq, hfq⟩ := hclear q
    have heq : Polynomial.C (d0 * dq) * f = f0 * fq := hφ_inj <| by
      simp only [map_mul, hC, hq]; rw [
        show Polynomial.C (algebraMap _ K d0) * Polynomial.C (algebraMap _ K dq) * (g * q) =
          (Polynomial.C (algebraMap _ K d0) * g) *
          (Polynomial.C (algebraMap _ K dq) * q) by ring, hdf0, hfq]
    let sd : Q.primeCompl := ⟨Polynomial.C (d0 * dq) * s.1,
      Q.primeCompl.mul_mem (hdisj _ (mul_ne_zero hd0 hdq)) s.2⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime Q) fq sd, 0, ?_⟩
    have hzeq : IsLocalization.mk' (Localization.AtPrime Q) f s =
        IsLocalization.mk' (Localization.AtPrime Q) fq sd * x0 := by
      symm
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul]
      have hsd : algebraMap _ (Localization.AtPrime Q) sd.1 = algebraMap _ _ (Polynomial.C (d0 * dq)) * algebraMap _ _ s.1 := map_mul _ _ _
      rw [hsd, ← mul_assoc, mul_right_comm, IsLocalization.mk'_spec, ← map_mul, mul_comm f, heq]
    rw [mul_zero, add_zero, hzeq, sub_self]; exact zero_mem _
  · have _ : q0.IsMaximal := ⟨⟨Ideal.IsPrime.ne_top inferInstance, fun J hJ => by
      obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal q0).principal
      obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal J).principal
      have hpJ : p ∈ J := hJ.le (hp ▸ Ideal.subset_span rfl)
      rw [hq, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hpJ
      obtain ⟨r, hr⟩ := hpJ
      have hqr : q * r ∈ q0 := hr ▸ (hp ▸ Ideal.subset_span rfl)
      rcases (inferInstance : q0.IsPrime).mem_or_mem hqr with hq0' | hr0
      · exfalso; exact hJ.not_ge (hq ▸ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq0')))
      · rw [hp, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hr0
        obtain ⟨u, hu⟩ := hr0
        have hp_ne : p ≠ 0 := fun h => hq0 (by rw [hp, h]; simp)
        have h1 : q * u = 1 := mul_left_cancel₀ hp_ne (by linear_combination hr.symm + q * hu.symm)
        have hqJ : q ∈ J := by rw [hq]; exact Ideal.subset_span rfl
        exact Ideal.eq_top_of_isUnit_mem J hqJ ⟨⟨q, u, h1, mul_comm u q ▸ h1⟩, rfl⟩⟩⟩
    let k0 := Polynomial ℂ ⧸ q0
    let _ : Field k0 := Ideal.Quotient.field q0
    obtain ⟨p0, hp0⟩ := (IsPrincipalIdealRing.principal q0).principal
    have hp0_mem : ∀ r : Polynomial ℂ, r ∈ q0 ↔ p0 ∣ r := fun r => by
      rw [hp0, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    let ψ : Polynomial (Polynomial ℂ) →+* Polynomial k0 :=
      Polynomial.mapRingHom (Ideal.Quotient.mk q0)
    have hψ_surj : Function.Surjective ψ :=
      Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨g1, hg1⟩ := (IsPrincipalIdealRing.principal (Ideal.map ψ Q)).principal
    have hg1_in : g1 ∈ Ideal.map ψ Q := by rw [hg1]; exact Ideal.subset_span rfl
    obtain ⟨f2, hf2Q, hf2eq⟩ : ∃ f2 ∈ Q, ψ f2 = g1 :=
      Submodule.span_induction
        (fun _ ⟨w, hw, hwe⟩ => ⟨w, hw, hwe⟩)
        ⟨0, zero_mem _, map_zero ψ⟩
        (fun _ _ _ _ ⟨w1, hw1, h1⟩ ⟨w2, hw2, h2⟩ =>
          ⟨w1 + w2, add_mem hw1 hw2, by rw [map_add, h1, h2]⟩)
        (fun r _ _ ⟨w, hw, h1⟩ => by
          obtain ⟨fr, rfl⟩ := hψ_surj r
          exact ⟨fr * w, Q.mul_mem_left _ hw, by rw [smul_eq_mul, map_mul, h1]⟩) hg1_in
    have hker : ∀ h : Polynomial (Polynomial ℂ), ψ h = 0 → Polynomial.C p0 ∣ h := fun h hh => by
      have hdiv : ∀ n : ℕ, p0 ∣ h.coeff n := fun n =>
        (hp0_mem _).mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
          simpa [ψ] using congrArg (fun q => q.coeff n) hh))
      refine ⟨h.sum fun n _ => Polynomial.monomial n (Classical.choose (hdiv n)), ?_⟩
      ext n
      simp only [Polynomial.coeff_C_mul, Polynomial.sum_def, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
      by_cases hn : h.coeff n = 0
      · simp [hn]
      · rw [if_pos hn, ← Classical.choose_spec (hdiv n)]
    have hp0Q : Polynomial.C p0 ∈ Q := (hp0_mem p0).mpr dvd_rfl
    let a0 : Localization.AtPrime Q := algebraMap _ _ (Polynomial.C p0)
    let a1 : Localization.AtPrime Q := algebraMap _ _ f2
    refine ⟨a0, a1,
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).mpr hp0Q,
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).mpr hf2Q, fun z hz => ?_⟩
    obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    change IsLocalization.mk' _ f s = z at hfs; subst hfs
    have hψf : ψ f ∈ Ideal.map ψ Q := Ideal.mem_map_of_mem ψ (hnum f s hz)
    rw [hg1, Ideal.submodule_span_eq, Ideal.mem_span_singleton, ← hf2eq] at hψf
    obtain ⟨q, hq⟩ := hψf
    obtain ⟨fq, rfl⟩ := hψ_surj q
    obtain ⟨r, hr⟩ := hker (f - f2 * fq) (by rw [map_sub, map_mul, hq, sub_self])
    refine ⟨IsLocalization.mk' _ r s, IsLocalization.mk' _ fq s, ?_⟩
    have hf_eq : f = r * Polynomial.C p0 + fq * f2 := by
      rw [eq_add_of_sub_eq hr]; ring
    have hzeq : IsLocalization.mk' (Localization.AtPrime Q) f s =
        IsLocalization.mk' _ r s * a0 + IsLocalization.mk' _ fq s * a1 := by
      have h1 : IsLocalization.mk' (Localization.AtPrime Q) r s * a0 =
          IsLocalization.mk' _ (Polynomial.C p0 * r) s := by
        rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul]
      have h2 : IsLocalization.mk' (Localization.AtPrime Q) fq s * a1 =
          IsLocalization.mk' _ (f2 * fq) s := by
        rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul]
      have hadd : IsLocalization.mk' (Localization.AtPrime Q) (C p0 * r) s + IsLocalization.mk' _ (f2 * fq) s = IsLocalization.mk' _ (C p0 * r + f2 * fq) s := by
        rw [← IsLocalization.mk'_add, IsLocalization.mk'_eq_iff_eq_mul]
        simp only [Submonoid.coe_mul, map_add, map_mul, ← mul_assoc, IsLocalization.mk'_spec]; ring
      rw [h1, h2, hadd]; congr 1; rw [hf_eq]; ring
    rw [hzeq, sub_self]; exact zero_mem _

private lemma poly_poly_cotangentTwoGen_transfer (P : Ideal (MvPolynomial (Fin 2) ℂ)) [P.IsPrime]
    (e : MvPolynomial (Fin 2) ℂ ≃+* Polynomial (Polynomial ℂ))
    (Q : Ideal (Polynomial (Polynomial ℂ))) [Q.IsPrime]
    (hPQ : ∀ x, e x ∈ Q ↔ x ∈ P)
    (hQ : CotangentTwoGen (Localization.AtPrime Q)) :
    CotangentTwoGen (Localization.AtPrime P) := by
  let f1 : Localization.AtPrime P →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := P.primeCompl)
      (g := (algebraMap _ (Localization.AtPrime Q)).comp e.toRingHom)
      fun s => IsLocalization.map_units (Localization.AtPrime Q)
        (⟨e s.1, fun h => s.2 ((hPQ s.1).mp h)⟩ : Q.primeCompl)
  let f2 : Localization.AtPrime Q →+* Localization.AtPrime P :=
    IsLocalization.lift (M := Q.primeCompl)
      (g := (algebraMap _ (Localization.AtPrime P)).comp e.symm.toRingHom)
      fun s => IsLocalization.map_units (Localization.AtPrime P)
        (⟨e.symm s.1, fun h => s.2 (by have := (hPQ _).mpr h; rwa [e.apply_symm_apply] at this)⟩ : P.primeCompl)
  have hf1 : ∀ x, f1 (algebraMap _ _ x) = algebraMap _ (Localization.AtPrime Q) (e x) :=
    fun x => IsLocalization.lift_eq (M := P.primeCompl) _ x
  have hf2 : ∀ y, f2 (algebraMap _ _ y) = algebraMap _ (Localization.AtPrime P) (e.symm y) :=
    fun y => IsLocalization.lift_eq (M := Q.primeCompl) _ y
  have h12 : ∀ z, f1 (f2 z) = z := RingHom.congr_fun <|
    (IsLocalization.ringHom_ext Q.primeCompl (j := f1.comp f2) (k := RingHom.id _) <| RingHom.ext fun y => by
      change f1 (f2 (algebraMap _ _ y)) = algebraMap _ _ y
      rw [hf2, hf1, e.apply_symm_apply])
  have h21 : ∀ z, f2 (f1 z) = z := RingHom.congr_fun <|
    (IsLocalization.ringHom_ext P.primeCompl (j := f2.comp f1) (k := RingHom.id _) <| RingHom.ext fun x => by
      change f2 (f1 (algebraMap _ _ x)) = algebraMap _ _ x
      rw [hf1, hf2, e.symm_apply_apply])
  exact cotangentTwoGen_of_ringEquiv f2
    ⟨fun a b h => by rw [← h12 a, ← h12 b, h], fun x => ⟨f1 x, h21 x⟩⟩ hQ

private lemma poly2_cotangentTwoGen (P : Ideal (MvPolynomial (Fin 2) ℂ)) [P.IsPrime] :
    CotangentTwoGen (Localization.AtPrime P) := by
  classical
  let e0 : MvPolynomial (Fin 1) ℂ ≃+* Polynomial ℂ :=
    (MvPolynomial.finSuccEquiv ℂ 0).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toRingEquiv)
  let e : MvPolynomial (Fin 2) ℂ ≃+* Polynomial (Polynomial ℂ) :=
    (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv.trans (Polynomial.mapEquiv e0)
  let Q : Ideal (Polynomial (Polynomial ℂ)) := Ideal.map e.toRingHom P
  have _ : Q.IsPrime := Ideal.map_isPrime_of_equiv e
  have hQmem : ∀ x : MvPolynomial (Fin 2) ℂ, e x ∈ Q ↔ x ∈ P := fun x =>
    ⟨fun hx => by
      have : e.symm (e x) ∈ P := Submodule.span_induction
        (fun _ ⟨w, hw, hwe⟩ => by rw [← hwe]; change e.symm (e w) ∈ P; rwa [e.symm_apply_apply])
        (by rw [map_zero]; exact zero_mem P)
        (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
        (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact P.mul_mem_left _ ha) hx
      rwa [e.symm_apply_apply] at this,
     fun hx => Ideal.mem_map_of_mem e.toRingHom hx⟩
  have hcomp : Q.primeCompl.map e.symm.toRingHom = P.primeCompl := by
    ext x; simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ => by
        subst hyx; intro hx; apply hy
        have := (hQmem (e.symm y)).mpr hx; rwa [e.apply_symm_apply] at this,
      fun hx => ⟨e x, fun h => hx ((hQmem x).mp h), e.symm_apply_apply x⟩⟩
  exact poly_poly_cotangentTwoGen_transfer P e Q hQmem (poly_poly_cotangentTwoGen Q)

private noncomputable def coneRel : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 1

private noncomputable abbrev QuadricCone : Type :=
  MvPolynomial (Fin 3) ℂ ⧸ Ideal.span ({coneRel} : Set (MvPolynomial (Fin 3) ℂ))

private noncomputable def coneOriginHom : QuadricCone →+* ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval (0 : Fin 3 → ℂ)) fun f hf => by
    rw [Ideal.mem_span_singleton] at hf; obtain ⟨g, rfl⟩ := hf; simp [coneRel]

private noncomputable def coneOriginIdeal : Ideal QuadricCone :=
  RingHom.ker coneOriginHom

private instance coneOriginIdeal_isPrime : coneOriginIdeal.IsPrime :=
  (RingHom.ker_isMaximal_of_surjective coneOriginHom fun c =>
    ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), by simp [coneOriginHom]⟩).isPrime

private lemma not_quadricCone_cotangentTwoGen :
    ¬ CotangentTwoGen (Localization.AtPrime coneOriginIdeal) := by
  let lin : Fin 3 → MvPolynomial (Fin 3) ℂ → ℂ := fun i f =>
    MvPolynomial.coeff (Finsupp.single i 1) f
  have hlin0 : ∀ (i : Fin 3) (f g : MvPolynomial (Fin 3) ℂ),
      MvPolynomial.eval 0 f = 0 → MvPolynomial.eval 0 g = 0 → lin i (f * g) = 0 := by
    intro i f g hf hg
    have hf0 : MvPolynomial.coeff 0 f = 0 := by rwa [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    have hg0 : MvPolynomial.coeff 0 g = 0 := by rwa [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    simp only [lin, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, hf0, zero_mul]
    · have hp2 : p.2 = 0 := by
        obtain ⟨l, hl⟩ : ∃ l : Fin 3, p.1 l ≠ 0 := by
          by_contra hall; exact hp1 (Finsupp.ext fun l => Classical.not_not.mp fun h => hall ⟨l, h⟩)
        have hli : l = i := by
          by_contra hne
          have := congrArg (fun u : Fin 3 →₀ ℕ => u l) hp
          simp [Finsupp.single_apply, if_neg (Ne.symm hne)] at this; exact hl this.1
        subst hli
        ext j
        have hj := congrArg (fun u : Fin 3 →₀ ℕ => u j) hp
        simp only [Finsupp.add_apply, Finsupp.single_apply] at hj
        change p.2 j = 0
        by_cases hjl : j = l
        · subst hjl; simp only [↓reduceIte] at hj; omega
        · simp only [if_neg (Ne.symm hjl)] at hj; omega
      rw [hp2, hg0, mul_zero]
  let dQ : Fin 3 → QuadricCone → ℂ := fun i =>
    Quotient.lift (lin i) fun a b hab => by
      have hm : a - b ∈ Ideal.span ({coneRel} : Set _) :=
        Ideal.Quotient.eq.mp (Quotient.sound hab)
      rw [Ideal.mem_span_singleton] at hm; obtain ⟨h, hh⟩ := hm
      have hsub : coneRel * h =
          MvPolynomial.X 0 * (MvPolynomial.X 2 * h) -
          MvPolynomial.X 1 * (MvPolynomial.X 1 * h) := by simp only [coneRel]; ring
      have h1 := hlin0 i (MvPolynomial.X 0) (MvPolynomial.X 2 * h) (by simp) (by simp)
      have h2 := hlin0 i (MvPolynomial.X 1) (MvPolynomial.X 1 * h) (by simp) (by simp)
      have hcs : ∀ u v : MvPolynomial (Fin 3) ℂ, lin i (u - v) = lin i u - lin i v := fun u v => by
        simp only [lin, sub_eq_add_neg, MvPolynomial.coeff_add, MvPolynomial.coeff_neg]
      have h3 : lin i (a - b) = 0 := by rw [hh, hsub, hcs, h1, h2, sub_self]
      rw [hcs] at h3
      exact sub_eq_zero.mp h3
  have hdQ_add : ∀ i a b, dQ i (a + b) = dQ i a + dQ i b := fun i a b => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact MvPolynomial.coeff_add _ f g
  have hdQ_mul : ∀ i a b,
      dQ i (a * b) = coneOriginHom a * dQ i b + coneOriginHom b * dQ i a := fun i a b => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    let a0 := MvPolynomial.eval 0 f; let b0 := MvPolynomial.eval 0 g
    have h0 := hlin0 i (f - MvPolynomial.C a0) (g - MvPolynomial.C b0)
      (by simp [a0]) (by simp [b0])
    have hexp : (f - MvPolynomial.C a0) * (g - MvPolynomial.C b0) =
        f * g - MvPolynomial.C a0 * g - MvPolynomial.C b0 * f +
        MvPolynomial.C a0 * MvPolynomial.C b0 := by ring
    rw [hexp, ← MvPolynomial.C_mul] at h0
    simp only [lin, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C] at h0
    have hne : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i (1 : ℕ) := fun h => by
      have := congrArg (fun u : Fin 3 →₀ ℕ => u i) h; simp at this
    rw [if_neg hne, add_zero] at h0
    change lin i (f * g) = a0 * lin i g + b0 * lin i f
    simp only [lin]; linear_combination h0
  let R := Localization.AtPrime coneOriginIdeal
  let mR := IsLocalRing.maximalIdeal R
  let evR : R →+* ℂ :=
    IsLocalization.lift (M := coneOriginIdeal.primeCompl) (g := coneOriginHom)
      fun s => Ne.isUnit s.2
  have hevR_zero : ∀ z ∈ mR, evR z = 0 := fun z hz => by
    by_contra hne
    have : ¬ IsUnit z := hz
    obtain ⟨⟨a, s⟩, h_mk_z⟩ := IsLocalization.mk'_surjective coneOriginIdeal.primeCompl z; dsimp only at h_mk_z; subst h_mk_z
    rw [IsLocalization.lift_mk'] at hne
    have ha : a ∈ coneOriginIdeal.primeCompl := fun h => hne (by
      change coneOriginHom a * _ = 0; rw [h, zero_mul])
    exact this ⟨⟨IsLocalization.mk' R a s, IsLocalization.mk' R s.1 ⟨a, ha⟩,
      by rw [IsLocalization.mk'_mul_mk'_eq_one' _ _ ha],
      by rw [mul_comm, IsLocalization.mk'_mul_mk'_eq_one' _ _ ha]⟩, rfl⟩
  let dR : Fin 3 → R → ℂ := fun i z =>
    let p := IsLocalization.sec coneOriginIdeal.primeCompl z
    (dQ i p.1 * coneOriginHom p.2.1 - coneOriginHom p.1 * dQ i p.2.1) /
      (coneOriginHom p.2.1) ^ 2
  have hdR_mk : ∀ (i : Fin 3) (a : QuadricCone) (s : coneOriginIdeal.primeCompl),
      dR i (IsLocalization.mk' R a s) =
        (dQ i a * coneOriginHom s.1 - coneOriginHom a * dQ i s.1) /
          (coneOriginHom s.1) ^ 2 := fun i a s => by
    let p := IsLocalization.sec coneOriginIdeal.primeCompl (IsLocalization.mk' R a s)
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists coneOriginIdeal.primeCompl R).mp
      ((IsLocalization.mk'_eq_iff_eq).mp (IsLocalization.mk'_sec R (IsLocalization.mk' R a s)))
    have hd := congrArg (dQ i) ht
    have he := congrArg coneOriginHom ht
    simp only [map_mul, hdQ_mul] at hd he
    have ht0 : coneOriginHom t.1 ≠ 0 := t.2
    have hs0 : coneOriginHom s.1 ≠ 0 := s.2
    have hp0 : coneOriginHom p.2.1 ≠ 0 := p.2.2
    have he' : coneOriginHom s.1 * coneOriginHom p.1 = coneOriginHom p.2.1 * coneOriginHom a :=
      mul_left_cancel₀ ht0 (by linear_combination he)
    change (dQ i p.1 * coneOriginHom p.2.1 - coneOriginHom p.1 * dQ i p.2.1) /
        (coneOriginHom p.2.1) ^ 2 = _
    rw [div_eq_div_iff (pow_ne_zero 2 hp0) (pow_ne_zero 2 hs0)]
    apply mul_left_cancel₀ ht0
    have hd' : coneOriginHom t.1 * (coneOriginHom s.1 * dQ i p.1 + coneOriginHom p.1 * dQ i s.1) +
        coneOriginHom s.1 * coneOriginHom p.1 * dQ i t.1 =
        coneOriginHom t.1 * (coneOriginHom p.2.1 * dQ i a + coneOriginHom a * dQ i p.2.1) +
        coneOriginHom p.2.1 * coneOriginHom a * dQ i t.1 := hd
    linear_combination
      (coneOriginHom p.2.1 * coneOriginHom s.1) * hd' +
      (-coneOriginHom t.1 * (dQ i s.1 * coneOriginHom p.2.1 + coneOriginHom s.1 * dQ i p.2.1) -
        dQ i t.1 * coneOriginHom p.2.1 * coneOriginHom s.1) * he'
  have hdR_add : ∀ i u v, dR i (u + v) = dR i u + dR i v := fun i u v => by
    obtain ⟨⟨a, s⟩, h_mk_u⟩ := IsLocalization.mk'_surjective coneOriginIdeal.primeCompl u; dsimp only at h_mk_u; subst h_mk_u
    obtain ⟨⟨b, t⟩, h_mk_v⟩ := IsLocalization.mk'_surjective coneOriginIdeal.primeCompl v; dsimp only at h_mk_v; subst h_mk_v
    have hs0 : coneOriginHom s.1 ≠ 0 := s.2; have ht0 : coneOriginHom t.1 ≠ 0 := t.2
    rw [← IsLocalization.mk'_add, hdR_mk, hdR_mk, hdR_mk]
    simp only [Submonoid.coe_mul, map_add, map_mul, hdQ_add, hdQ_mul]
    field_simp [hs0, ht0]; ring
  have hdR_sub : ∀ i u v, dR i (u - v) = dR i u - dR i v := fun i u v =>
    eq_sub_of_add_eq (by rw [← hdR_add, sub_add_cancel])
  have hdR_mul : ∀ i u v, dR i (u * v) = evR u * dR i v + evR v * dR i u := fun i u v => by
    obtain ⟨⟨a, s⟩, h_mk_u⟩ := IsLocalization.mk'_surjective coneOriginIdeal.primeCompl u; dsimp only at h_mk_u; subst h_mk_u
    obtain ⟨⟨b, t⟩, h_mk_v⟩ := IsLocalization.mk'_surjective coneOriginIdeal.primeCompl v; dsimp only at h_mk_v; subst h_mk_v
    have hs0 : coneOriginHom s.1 ≠ 0 := s.2; have ht0 : coneOriginHom t.1 ≠ 0 := t.2
    have heva : evR (IsLocalization.mk' R a s) = coneOriginHom a / coneOriginHom s.1 := by
      apply eq_div_of_mul_eq hs0; rw [show evR (IsLocalization.mk' R a s) * coneOriginHom s.1 = evR (IsLocalization.mk' R a s * algebraMap QuadricCone R s.1) by rw [map_mul, IsLocalization.lift_eq], IsLocalization.mk'_spec, IsLocalization.lift_eq]
    have hevb : evR (IsLocalization.mk' R b t) = coneOriginHom b / coneOriginHom t.1 := by
      apply eq_div_of_mul_eq ht0; rw [show evR (IsLocalization.mk' R b t) * coneOriginHom t.1 = evR (IsLocalization.mk' R b t * algebraMap QuadricCone R t.1) by rw [map_mul, IsLocalization.lift_eq], IsLocalization.mk'_spec, IsLocalization.lift_eq]
    rw [← IsLocalization.mk'_mul, hdR_mk, hdR_mk, hdR_mk, heva, hevb]
    simp only [Submonoid.coe_mul, map_mul, hdQ_mul]
    field_simp [hs0, ht0]; ring
  have hdR_sq : ∀ i z, z ∈ mR * mR → dR i z = 0 := fun i z hz =>
    Submodule.smul_induction_on hz
      (fun u hu v hv => by
        rw [smul_eq_mul, hdR_mul, hevR_zero u hu, hevR_zero v hv, zero_mul, zero_mul, add_zero])
      (fun u v hu hv => by rw [hdR_add, hu, hv, add_zero])
  rintro ⟨a, b, ha, hb, hgen⟩
  let T : (Fin 2 → ℂ) → (Fin 3 → ℂ) := fun v i => v 0 * dR i a + v 1 * dR i b
  have hbasis : ∀ j : Fin 3, ∃ v : Fin 2 → ℂ, T v = (Pi.single j (1 : ℂ) : Fin 3 → ℂ) := fun j => by
    let xj : R := algebraMap QuadricCone R (Ideal.Quotient.mk _ (MvPolynomial.X j))
    have hxj : xj ∈ mR :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R coneOriginIdeal _).mpr
        (by change MvPolynomial.eval 0 (MvPolynomial.X j) = 0; simp)
    obtain ⟨r, s, hrs⟩ := hgen xj hxj
    refine ⟨![evR r, evR s], funext fun i => ?_⟩
    have h0 := hdR_sq i _ hrs
    rw [hdR_sub, hdR_add, hdR_mul, hdR_mul, hevR_zero a ha, hevR_zero b hb] at h0
    simp only [zero_mul, add_zero] at h0
    have hdx : dR i xj = (Pi.single j (1 : ℂ) : Fin 3 → ℂ) i := by
      rw [show xj = IsLocalization.mk' R (Ideal.Quotient.mk _ (MvPolynomial.X j)) 1 from
        (IsLocalization.mk'_one (M := coneOriginIdeal.primeCompl) R _).symm, hdR_mk]
      have h1 : coneOriginHom (1 : coneOriginIdeal.primeCompl).1 = 1 := map_one _
      have h2 : coneOriginHom (Ideal.Quotient.mk _ (MvPolynomial.X j)) = 0 := by
        change MvPolynomial.eval 0 (MvPolynomial.X j) = 0; simp
      rw [h1, h2, mul_one, zero_mul, sub_zero, one_pow, div_one]
      change MvPolynomial.coeff (Finsupp.single i 1) (MvPolynomial.X j) = _
      simp only [MvPolynomial.coeff_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h =>
          hij (by
            have := congrArg (fun u : Fin 3 →₀ ℕ => u i) h
            simp [Finsupp.single_apply, if_neg (Ne.symm hij)] at this)
        rw [if_neg hne, if_neg hij]
    rw [hdx] at h0
    change evR r * dR i a + evR s * dR i b = (Pi.single j (1 : ℂ) : Fin 3 → ℂ) i
    exact (sub_eq_zero.mp h0).symm
  choose v hv using hbasis
  have e : ∀ j i : Fin 3, v j 0 * dR i a + v j 1 * dR i b = if i = j then 1 else 0 :=
    fun j i => by simpa [T, Pi.single_apply] using congrArg (fun f : Fin 3 → ℂ => f i) (hv j)
  have c00 := e 0 0; have c01 := e 0 1; have c02 := e 0 2
  have c10 := e 1 0; have c11 := e 1 1; have c12 := e 1 2
  have c20 := e 2 0; have c21 := e 2 1; have c22 := e 2 2
  simp only [↓reduceIte, Fin.reduceEq] at c00 c01 c02 c10 c11 c12 c20 c21 c22
  have hdet : (1 : ℂ) = 0 := by
    have d1 : (v 0 0 * dR 0 a + v 0 1 * dR 0 b) *
        ((v 1 0 * dR 1 a + v 1 1 * dR 1 b) * (v 2 0 * dR 2 a + v 2 1 * dR 2 b) -
         (v 1 0 * dR 2 a + v 1 1 * dR 2 b) * (v 2 0 * dR 1 a + v 2 1 * dR 1 b)) -
        (v 0 0 * dR 1 a + v 0 1 * dR 1 b) *
        ((v 1 0 * dR 0 a + v 1 1 * dR 0 b) * (v 2 0 * dR 2 a + v 2 1 * dR 2 b) -
         (v 1 0 * dR 2 a + v 1 1 * dR 2 b) * (v 2 0 * dR 0 a + v 2 1 * dR 0 b)) +
        (v 0 0 * dR 2 a + v 0 1 * dR 2 b) *
        ((v 1 0 * dR 0 a + v 1 1 * dR 0 b) * (v 2 0 * dR 1 a + v 2 1 * dR 1 b) -
         (v 1 0 * dR 1 a + v 1 1 * dR 1 b) * (v 2 0 * dR 0 a + v 2 1 * dR 0 b)) = 0 := by ring
    rw [c00, c01, c02, c10, c11, c12, c20, c21, c22] at d1
    linear_combination d1
  exact absurd hdet one_ne_zero

/-- Weight lattice index `{(b, c) ∈ ℕ × ℕ : b + 2c ≤ n}` parametrizing `H^0(X, L^n)`. -/
private def monomFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun p => p.1 + 2 * p.2 ≤ n

private lemma mem_monomFinset {n : ℕ} {p : ℕ × ℕ} :
    p ∈ monomFinset n ↔ p.1 + 2 * p.2 ≤ n := by
  simp only [monomFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩

/-- For any ring `R` and units `s, t ∈ Rˣ`, the monomial `s^b * t^c` for `b, c : ℤ`. -/
private noncomputable def zmonom {R : Type} [CommRing R] (s t : Rˣ) (b c : ℤ) : R :=
  ((s ^ b : Rˣ) : R) * ((t ^ c : Rˣ) : R)

/-- Evaluate `s := X 0, t := X 1` in `K2 = FractionRing (MvPolynomial (Fin 2) ℂ)`. -/
private noncomputable abbrev Poly2 : Type := MvPolynomial (Fin 2) ℂ
private noncomputable abbrev Frac2 : Type := FractionRing Poly2

private lemma poly2_X_ne_zero (i : Fin 2) : (MvPolynomial.X i : Poly2) ≠ 0 :=
  MvPolynomial.X_ne_zero i

private noncomputable def fracUnit (i : Fin 2) : Frac2ˣ :=
  Units.mk0 (algebraMap Poly2 Frac2 (MvPolynomial.X i))
    (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective Poly2 Frac2)
      (mem_nonZeroDivisors_of_ne_zero (poly2_X_ne_zero i)))

private noncomputable def chartRatio (p0 p : ℕ × ℕ) : Frac2 :=
  zmonom (fracUnit 0) (fracUnit 1) ((p.1 : ℤ) - p0.1) ((p.2 : ℤ) - p0.2)

private noncomputable def chartSubring (n : ℕ) (p0 : ℕ × ℕ) : Subring Frac2 :=
  (Algebra.adjoin ℂ (Set.range fun p : monomFinset n => chartRatio p0 p.1)).toSubring

/-- Any subring of `Frac2` generated over `ℂ` by two elements `(u, v)` matching `(s^a t^b, s^c t^d)`
with `a * d - b * c = ±1` is isomorphic to `MvPolynomial (Fin 2) ℂ`. -/
private lemma poly2_equiv_of_adjoin (u v : Frac2)
    (huv_indep : Function.Injective
      (MvPolynomial.aeval (R := ℂ) (![u, v] : Fin 2 → Frac2)))
    (n : ℕ) (p0 : ℕ × ℕ)
    (hu : u ∈ chartSubring n p0) (hv : v ∈ chartSubring n p0)
    (hgen : ∀ p : monomFinset n,
      chartRatio p0 p.1 ∈ Algebra.adjoin ℂ ({u, v} : Set Frac2)) :
    Nonempty (Poly2 ≃+* chartSubring n p0) := by
  have heq : Algebra.adjoin ℂ (Set.range fun p : monomFinset n => chartRatio p0 p.1) =
      Algebra.adjoin ℂ ({u, v} : Set Frac2) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]; rintro _ ⟨p, rfl⟩; exact hgen p
    · rw [Algebra.adjoin_le_iff]; rintro _ (rfl | rfl); exacts [hu, hv]
  let φ : Poly2 →ₐ[ℂ] Frac2 := MvPolynomial.aeval (![u, v] : Fin 2 → Frac2)
  have hrange : φ.range = Algebra.adjoin ℂ ({u, v} : Set Frac2) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      change φ f ∈ _
      induction f using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a i ih =>
        rw [map_mul]; refine mul_mem ih ?_
        fin_cases i
        · exact (show φ (MvPolynomial.X 0) = u from MvPolynomial.aeval_X _ 0).symm ▸
            Algebra.subset_adjoin (Set.mem_insert u {v})
        · exact (show φ (MvPolynomial.X 1) = v from MvPolynomial.aeval_X _ 1).symm ▸
            Algebra.subset_adjoin (Set.mem_insert_of_mem u rfl)
    · rw [Algebra.adjoin_le_iff]; rintro _ (rfl | rfl)
      · exact ⟨MvPolynomial.X 0, by simp [φ]⟩
      · exact ⟨MvPolynomial.X 1, by simp [φ]⟩
  let toSub : Poly2 →+* chartSubring n p0 :=
    { toFun := fun f => ⟨φ f, by
        change φ f ∈ Algebra.adjoin ℂ _; rw [heq, ← hrange]; exact ⟨f, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ a b) }
  refine ⟨RingEquiv.ofBijective toSub
    ⟨fun a b h => huv_indep (congrArg Subtype.val h), fun ⟨z, hz⟩ => by
      have hz' : z ∈ φ.range := by rw [hrange, ← heq]; exact hz
      obtain ⟨f, rfl⟩ := hz'; exact ⟨f, rfl⟩⟩⟩

private lemma zmonom_mul {R : Type} [CommRing R] (s t : Rˣ) (b1 c1 b2 c2 : ℤ) :
    zmonom s t b1 c1 * zmonom s t b2 c2 = zmonom s t (b1 + b2) (c1 + c2) := by
  simp only [zmonom, zpow_add, Units.val_mul]; ring

private lemma zmonom_pow {R : Type} [CommRing R] (s t : Rˣ) (b c : ℤ) (k : ℕ) :
    zmonom s t b c ^ k = zmonom s t (k * b) (k * c) := by
  induction k with
  | zero => simp [zmonom]
  | succ k ih =>
    rw [pow_succ, ih, zmonom_mul, Nat.cast_add, Nat.cast_one]; congr 1 <;> ring

private lemma aeval_zmonom_injective (a b c d : ℤ) (hdet : a * d - b * c ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := ℂ)
      (![zmonom (fracUnit 0) (fracUnit 1) a b,
         zmonom (fracUnit 0) (fracUnit 1) c d] : Fin 2 → Frac2)) := by
  intro f g hfg
  suffices h0 : ∀ h : Poly2,
      MvPolynomial.aeval (![zmonom (fracUnit 0) (fracUnit 1) a b,
        zmonom (fracUnit 0) (fracUnit 1) c d] : Fin 2 → Frac2) h = 0 → h = 0 by
    exact sub_eq_zero.mp (h0 (f - g) (by rw [map_sub, hfg, sub_self]))
  intro h hh
  have hmap_inj := IsFractionRing.injective Poly2 Frac2
  -- Multiply by (s^M * t^M) for sufficiently large M : ℕ to shift all exponents into ℕ!
  let B : ℕ := h.support.sup fun e => e 0 * (a.natAbs + b.natAbs) + e 1 * (c.natAbs + d.natAbs)
  have hval : MvPolynomial.aeval (![zmonom (fracUnit 0) (fracUnit 1) a b,
      zmonom (fracUnit 0) (fracUnit 1) c d] : Fin 2 → Frac2) h *
      zmonom (fracUnit 0) (fracUnit 1) B B =
      algebraMap Poly2 Frac2 (∑ e ∈ h.support, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm
          ![(e 0 * a + e 1 * c + B).toNat, (e 0 * b + e 1 * d + B).toNat])
        (MvPolynomial.coeff e h)) := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hleB : e 0 * (a.natAbs + b.natAbs) + e 1 * (c.natAbs + d.natAbs) ≤ B :=
      Finset.le_sup (f := fun e : Fin 2 →₀ ℕ =>
        e 0 * (a.natAbs + b.natAbs) + e 1 * (c.natAbs + d.natAbs)) he
    have ha_le : -(a.natAbs : ℤ) ≤ a := by omega
    have hb_le : -(b.natAbs : ℤ) ≤ b := by omega
    have hc_le : -(c.natAbs : ℤ) ≤ c := by omega
    have hd_le : -(d.natAbs : ℤ) ≤ d := by omega
    have h1_nn : 0 ≤ (e 0 : ℤ) * a + (e 1 : ℤ) * c + B := by
      have : (e 0 : ℤ) * (-(a.natAbs : ℤ)) ≤ (e 0 : ℤ) * a :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast ha_le) (Nat.cast_nonneg _)
      have : (e 1 : ℤ) * (-(c.natAbs : ℤ)) ≤ (e 1 : ℤ) * c :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hc_le) (Nat.cast_nonneg _)
      have hB : (e 0 : ℤ) * ((a.natAbs : ℤ) + (b.natAbs : ℤ)) +
          (e 1 : ℤ) * ((c.natAbs : ℤ) + (d.natAbs : ℤ)) ≤ B := by exact_mod_cast hleB
      have : 0 ≤ (e 0 : ℤ) * (a.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have : 0 ≤ (e 0 : ℤ) * (b.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have : 0 ≤ (e 1 : ℤ) * (c.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have : 0 ≤ (e 1 : ℤ) * (d.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have h2_nn : 0 ≤ (e 0 : ℤ) * b + (e 1 : ℤ) * d + B := by
      have : (e 0 : ℤ) * (-(b.natAbs : ℤ)) ≤ (e 0 : ℤ) * b :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hb_le) (Nat.cast_nonneg _)
      have : (e 1 : ℤ) * (-(d.natAbs : ℤ)) ≤ (e 1 : ℤ) * d :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hd_le) (Nat.cast_nonneg _)
      have hB : (e 0 : ℤ) * ((a.natAbs : ℤ) + (b.natAbs : ℤ)) +
          (e 1 : ℤ) * ((c.natAbs : ℤ) + (d.natAbs : ℤ)) ≤ B := by exact_mod_cast hleB
      have : 0 ≤ (e 0 : ℤ) * (a.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have : 0 ≤ (e 0 : ℤ) * (b.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have : 0 ≤ (e 1 : ℤ) * (c.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have : 0 ≤ (e 1 : ℤ) * (d.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    let n0 := ((e 0 : ℤ) * a + (e 1 : ℤ) * c + B).toNat
    let n1 := ((e 0 : ℤ) * b + (e 1 : ℤ) * d + B).toNat
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zmonom_pow, zmonom_mul, mul_assoc]
    have hzm : zmonom (fracUnit 0) (fracUnit 1)
        ((e 0 : ℤ) * a + (e 1 : ℤ) * c + B) ((e 0 : ℤ) * b + (e 1 : ℤ) * d + B) =
        algebraMap Poly2 Frac2 (MvPolynomial.X 0 ^ n0 * MvPolynomial.X 1 ^ n1) := by
      have hn0 : ((n0 : ℕ) : ℤ) = (e 0 : ℤ) * a + (e 1 : ℤ) * c + B := Int.toNat_of_nonneg h1_nn
      have hn1 : ((n1 : ℕ) : ℤ) = (e 0 : ℤ) * b + (e 1 : ℤ) * d + B := Int.toNat_of_nonneg h2_nn
      rw [← hn0, ← hn1]
      simp only [zmonom, zpow_natCast, Units.val_pow_eq_pow_val, fracUnit, Units.val_mk0,
        map_mul, map_pow]
    rw [hzm, show algebraMap ℂ Frac2 (MvPolynomial.coeff e h) =
      algebraMap Poly2 Frac2 (MvPolynomial.C (MvPolynomial.coeff e h)) from rfl, ← map_mul]
    congr 1
    rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ => pow_zero _), Fin.prod_univ_two]
    rfl
  rw [hh, zero_mul] at hval
  have hpoly0 := hmap_inj (hval.symm.trans (map_zero _).symm)
  ext e; rw [MvPolynomial.coeff_zero]
  by_contra hne
  have he : e ∈ h.support := MvPolynomial.mem_support_iff.mpr hne
  let idx : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun u =>
    Finsupp.equivFunOnFinite.symm
      ![((u 0 : ℤ) * a + (u 1 : ℤ) * c + B).toNat,
        ((u 0 : ℤ) * b + (u 1 : ℤ) * d + B).toNat]
  have hc0 := congrArg (MvPolynomial.coeff (idx e)) hpoly0
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hc0
  have hinj : ∀ u ∈ h.support, idx u = idx e → u = e := by
    intro u hu hiu
    have hnn : ∀ v ∈ h.support,
        0 ≤ (v 0 : ℤ) * a + (v 1 : ℤ) * c + B ∧
        0 ≤ (v 0 : ℤ) * b + (v 1 : ℤ) * d + B := fun v hv => by
      have hB : (v 0 : ℤ) * ((a.natAbs : ℤ) + (b.natAbs : ℤ)) +
          (v 1 : ℤ) * ((c.natAbs : ℤ) + (d.natAbs : ℤ)) ≤ B := by
        exact_mod_cast Finset.le_sup (f := fun v : Fin 2 →₀ ℕ =>
          v 0 * (a.natAbs + b.natAbs) + v 1 * (c.natAbs + d.natAbs)) hv
      have h1 : (v 0 : ℤ) * (-(a.natAbs : ℤ)) ≤ (v 0 : ℤ) * a :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
      have h2 : (v 1 : ℤ) * (-(c.natAbs : ℤ)) ≤ (v 1 : ℤ) * c :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
      have h3 : (v 0 : ℤ) * (-(b.natAbs : ℤ)) ≤ (v 0 : ℤ) * b :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
      have h4 : (v 1 : ℤ) * (-(d.natAbs : ℤ)) ≤ (v 1 : ℤ) * d :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
      have p1 : 0 ≤ (v 0 : ℤ) * (b.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have p2 : 0 ≤ (v 1 : ℤ) * (d.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have p3 : 0 ≤ (v 0 : ℤ) * (a.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have p4 : 0 ≤ (v 1 : ℤ) * (c.natAbs : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      constructor <;> linarith
    have eq0 : (u 0 : ℤ) * a + (u 1 : ℤ) * c = (e 0 : ℤ) * a + (e 1 : ℤ) * c := by
      have h0 : ((idx u 0 : ℕ) : ℤ) = ((idx e 0 : ℕ) : ℤ) := by rw [hiu]
      change ((((u 0 : ℤ) * a + (u 1 : ℤ) * c + B).toNat : ℕ) : ℤ) =
        ((((e 0 : ℤ) * a + (e 1 : ℤ) * c + B).toNat : ℕ) : ℤ) at h0
      rw [Int.toNat_of_nonneg (hnn u hu).1, Int.toNat_of_nonneg (hnn e he).1] at h0; linarith
    have eq1 : (u 0 : ℤ) * b + (u 1 : ℤ) * d = (e 0 : ℤ) * b + (e 1 : ℤ) * d := by
      have h1 : ((idx u 1 : ℕ) : ℤ) = ((idx e 1 : ℕ) : ℤ) := by rw [hiu]
      change ((((u 0 : ℤ) * b + (u 1 : ℤ) * d + B).toNat : ℕ) : ℤ) =
        ((((e 0 : ℤ) * b + (e 1 : ℤ) * d + B).toNat : ℕ) : ℤ) at h1
      rw [Int.toNat_of_nonneg (hnn u hu).2, Int.toNat_of_nonneg (hnn e he).2] at h1; linarith
    have hd0 : ((u 0 : ℤ) - e 0) * (a * d - b * c) = 0 := by
      linear_combination d * eq0 - c * eq1
    have hd1 : ((u 1 : ℤ) - e 1) * (a * d - b * c) = 0 := by
      linear_combination a * eq1 - b * eq0
    have hu0 : u 0 = e 0 := by
      have := sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_right hdet); exact_mod_cast this
    have hu1 : u 1 = e 1 := by
      have := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hdet); exact_mod_cast this
    ext i; fin_cases i; exacts [hu0, hu1]
  rw [Finset.sum_eq_single e
    (fun u hu hue => if_neg fun h => hue (hinj u hu h))
    (fun h => absurd he h), if_pos rfl] at hc0
  exact hne hc0

/-- All four odd charts `(0,0), (2m+1,0), (0,m), (1,m)` for `n = 2m+1` (`m ≥ 1`) have
coordinate ring isomorphic to `ℂ[X_0, X_1]`. -/
private lemma chart_equiv_poly2_of_gen (n : ℕ) (p0 : ℕ × ℕ)
    (a b c d : ℤ) (hdet : a * d - b * c ≠ 0)
    (x1 y1 : ℕ) (hp1 : x1 + 2 * y1 ≤ n) (x2 y2 : ℕ) (hp2 : x2 + 2 * y2 ≤ n)
    (he1 : ((x1 : ℤ) - p0.1) = a ∧ ((y1 : ℤ) - p0.2) = b)
    (he2 : ((x2 : ℤ) - p0.1) = c ∧ ((y2 : ℤ) - p0.2) = d)
    (hgen : ∀ (x y : ℕ), x + 2 * y ≤ n → ∃ e1 e2 : ℕ,
      (e1 : ℤ) * a + (e2 : ℤ) * c = (x : ℤ) - p0.1 ∧
      (e1 : ℤ) * b + (e2 : ℤ) * d = (y : ℤ) - p0.2) :
    Nonempty (Poly2 ≃+* chartSubring n p0) := by
  let u := zmonom (fracUnit 0) (fracUnit 1) a b
  let v := zmonom (fracUnit 0) (fracUnit 1) c d
  have hu : u ∈ chartSubring n p0 := by
    have : chartRatio p0 (x1, y1) = u := by simp only [chartRatio, u, he1.1, he1.2]
    exact this ▸ Algebra.subset_adjoin ⟨⟨(x1, y1), mem_monomFinset.mpr hp1⟩, rfl⟩
  have hv : v ∈ chartSubring n p0 := by
    have : chartRatio p0 (x2, y2) = v := by simp only [chartRatio, v, he2.1, he2.2]
    exact this ▸ Algebra.subset_adjoin ⟨⟨(x2, y2), mem_monomFinset.mpr hp2⟩, rfl⟩
  refine poly2_equiv_of_adjoin u v (aeval_zmonom_injective a b c d hdet) n p0 hu hv fun ⟨⟨x, y⟩, h⟩ => ?_
  obtain ⟨e1, e2, hx, hy⟩ := hgen x y (mem_monomFinset.mp h)
  have hrat : chartRatio p0 (x, y) = u ^ e1 * v ^ e2 := by
    simp only [chartRatio, u, v, zmonom_pow, zmonom_mul, hx, hy]
  rw [hrat]
  have huA : u ∈ Algebra.adjoin ℂ ({u, v} : Set Frac2) := Algebra.subset_adjoin (by simp)
  have hvA : v ∈ Algebra.adjoin ℂ ({u, v} : Set Frac2) := Algebra.subset_adjoin (by simp)
  exact mul_mem (pow_mem huA e1) (pow_mem hvA e2)

private lemma odd_charts_equiv_poly2 (m : ℕ) (hm : 1 ≤ m) (p0 : ℕ × ℕ)
    (hp0 : p0 = (0, 0) ∨ p0 = (2 * m + 1, 0) ∨ p0 = (0, m) ∨ p0 = (1, m)) :
    Nonempty (Poly2 ≃+* chartSubring (2 * m + 1) p0) := by
  rcases hp0 with rfl | rfl | rfl | rfl
  · exact chart_equiv_poly2_of_gen (2 * m + 1) (0, 0) 1 0 0 1 (by omega)
      1 0 (by omega) 0 1 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      fun x y _ => ⟨x, y, by simp, by simp⟩
  · exact chart_equiv_poly2_of_gen (2 * m + 1) (2 * m + 1, 0) (-1) 0 (-2) 1 (by omega)
      (2 * m) 0 (by omega) (2 * m - 1) 1 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      fun x y h => ⟨2 * m + 1 - x - 2 * y, y, by omega, by omega⟩
  · exact chart_equiv_poly2_of_gen (2 * m + 1) (0, m) 1 0 0 (-1) (by omega)
      1 m (by omega) 0 (m - 1) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      fun x y h => ⟨x, m - y, by omega, by omega⟩
  · exact chart_equiv_poly2_of_gen (2 * m + 1) (1, m) (-1) 0 2 (-1) (by omega)
      0 m (by omega) 3 (m - 1) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      fun x y h => ⟨2 * m + 1 - x - 2 * y, m - y, by omega, by omega⟩

private lemma poly_sq_ne_X_c_sq {R : Type} [CommRing R] [IsDomain R]
    (c : R) (hc : c ≠ 0) (p q : Polynomial R)
    (h : p * p = Polynomial.X * (Polynomial.C c * (q * q))) : q = 0 := by
  by_contra hq
  have hp : p ≠ 0 := fun hp0 => by
    rw [hp0, zero_mul] at h
    rcases mul_eq_zero.mp h.symm with h1 | h2
    · exact Polynomial.X_ne_zero h1
    · exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (mul_ne_zero hq hq) h2
  have d1 := Polynomial.natDegree_mul hp hp
  have d2 := Polynomial.natDegree_mul hq hq
  have d3 := Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc) (mul_ne_zero hq hq)
  have d4 := Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := R))
    (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (mul_ne_zero hq hq))
  have dc : (Polynomial.C c).natDegree = 0 := Polynomial.natDegree_C c
  have dx : (Polynomial.X : Polynomial R).natDegree = 1 := Polynomial.natDegree_X
  have deq := congrArg Polynomial.natDegree h
  omega

private lemma poly2_sq_eq_X0_X1_sq (g0 g1 : Poly2)
    (h : g0 ^ 2 = MvPolynomial.X 0 * MvPolynomial.X 1 * g1 ^ 2) : g1 = 0 := by
  let F : Poly2 →+* Polynomial (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.X, Polynomial.C Polynomial.X]
  have hF_inj : Function.Injective F := fun a b hab => by
    let G : Polynomial (Polynomial ℂ) →+* Poly2 :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1))
        (MvPolynomial.X 0)
    have hGF : ∀ p : Poly2, G (F p) = p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simp [F, G]
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | mul_X u i ih => rw [map_mul, map_mul, ih]; fin_cases i <;> simp [F, G]
    rw [← hGF a, ← hGF b, hab]
  have hq : F g1 = 0 := poly_sq_ne_X_c_sq Polynomial.X Polynomial.X_ne_zero (F g0) (F g1) <| by
    have h1 := congrArg F h
    have hx0 : F (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.eval₂_X _ _ 0
    have hx1 : F (MvPolynomial.X 1) = Polynomial.C Polynomial.X := MvPolynomial.eval₂_X _ _ 1
    simpa only [pow_two, map_mul, hx0, hx1, mul_assoc] using h1
  exact hF_inj (hq.trans (map_zero F).symm)

private lemma cone_ker_eq :
    let u0 := zmonom (fracUnit 0) (fracUnit 1) 0 (-1)
    let u1 := zmonom (fracUnit 0) (fracUnit 1) 1 (-1)
    let u2 := zmonom (fracUnit 0) (fracUnit 1) 2 (-1)
    RingHom.ker (MvPolynomial.aeval (![u0, u1, u2] : Fin 3 → Frac2)).toRingHom =
      Ideal.span ({coneRel} : Set (MvPolynomial (Fin 3) ℂ)) := by
  let u0 := zmonom (fracUnit 0) (fracUnit 1) 0 (-1)
  let u1 := zmonom (fracUnit 0) (fracUnit 1) 1 (-1)
  let u2 := zmonom (fracUnit 0) (fracUnit 1) 2 (-1)
  have hrel : u0 * u2 - u1 * u1 = 0 := by simp only [u0, u1, u2, zmonom_mul]; exact sub_self _
  let ψ0 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Frac2 := MvPolynomial.aeval (![u0, u1, u2] : Fin 3 → Frac2)
  have hdiv : ∀ f : MvPolynomial (Fin 3) ℂ, ∃ g0 g1 : Poly2,
      f - (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 2] : Fin 2 → MvPolynomial (Fin 3) ℂ) g0 +
        MvPolynomial.X 1 * MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 2] : Fin 2 → MvPolynomial (Fin 3) ℂ) g1) ∈
        Ideal.span ({coneRel} : Set _) := fun f => by
    let E : Poly2 →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 2] : Fin 2 → MvPolynomial (Fin 3) ℂ)
    have hE0 : E (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ 0
    have hE1 : E (MvPolynomial.X 1) = MvPolynomial.X 2 := MvPolynomial.aeval_X _ 1
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨MvPolynomial.C c, 0, by change MvPolynomial.C c - (E (MvPolynomial.C c) + MvPolynomial.X 1 * E 0) ∈ _; simp [E]⟩
    | add p q hp hq =>
      obtain ⟨p0, p1, hp'⟩ := hp; obtain ⟨q0, q1, hq'⟩ := hq
      refine ⟨p0 + q0, p1 + q1, ?_⟩
      convert add_mem hp' hq' using 1; change _ - (E _ + _ * E _) = _; rw [map_add, map_add]; ring
    | mul_X p i ih =>
      obtain ⟨p0, p1, hp'⟩ := ih
      fin_cases i
      · refine ⟨p0 * MvPolynomial.X 0, p1 * MvPolynomial.X 0, ?_⟩
        convert Ideal.mul_mem_right (MvPolynomial.X (0 : Fin 3)) _ hp' using 1
        change p * MvPolynomial.X 0 - (E _ + _ * E _) = _; rw [map_mul, map_mul, hE0]; ring
      · refine ⟨p1 * MvPolynomial.X 0 * MvPolynomial.X 1, p0, ?_⟩
        have hm1 := Ideal.mul_mem_right (MvPolynomial.X (1 : Fin 3)) _ hp'
        have hm2 : E p1 * coneRel ∈ Ideal.span ({coneRel} : Set _) :=
          Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
        convert sub_mem hm1 hm2 using 1
        change p * MvPolynomial.X 1 - (E _ + _ * E p0) = _ - E p1 * coneRel
        rw [map_mul, map_mul, hE0, hE1]; simp only [coneRel]; ring
      · refine ⟨p0 * MvPolynomial.X 1, p1 * MvPolynomial.X 1, ?_⟩
        convert Ideal.mul_mem_right (MvPolynomial.X (2 : Fin 3)) _ hp' using 1
        change p * MvPolynomial.X 2 - (E _ + _ * E _) = _; rw [map_mul, map_mul, hE1]; ring
  apply le_antisymm
  · intro f hf
    obtain ⟨g0, g1, hg⟩ := hdiv f
    have hψ_rel : ∀ q ∈ Ideal.span ({coneRel} : Set _), ψ0 q = 0 := fun q hq => by
      rw [Ideal.mem_span_singleton] at hq; obtain ⟨r, rfl⟩ := hq
      rw [map_mul]
      have hc : ψ0 coneRel = 0 := by
        simp only [coneRel, ψ0, map_sub, map_mul, MvPolynomial.aeval_X]; exact hrel
      rw [hc, zero_mul]
    have hcomp : ∀ g : Poly2,
        ψ0 (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 2] : Fin 2 → _) g) =
          MvPolynomial.aeval (![u0, u2] : Fin 2 → Frac2) g := fun g => by
      change (ψ0.comp (MvPolynomial.aeval _)) g = _
      congr 1; apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [ψ0]
    have hsum0 : MvPolynomial.aeval (![u0, u2] : Fin 2 → Frac2) g0 +
        u1 * MvPolynomial.aeval (![u0, u2] : Fin 2 → Frac2) g1 = 0 := by
      have h0 := hψ_rel _ hg
      rw [map_sub, show ψ0 f = 0 from hf, zero_sub, neg_eq_zero, map_add, map_mul, hcomp, hcomp, show ψ0 (MvPolynomial.X 1) = u1 from MvPolynomial.aeval_X _ 1] at h0
      exact h0
    have hsq : MvPolynomial.aeval (![u0, u2] : Fin 2 → Frac2)
        (g0 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 * g1 ^ 2) = 0 := by
      have hg0_eq := eq_neg_of_add_eq_zero_left hsum0
      have hu1sq : u1 * u1 = u0 * u2 := (sub_eq_zero.mp hrel).symm
      rw [map_sub, map_pow, map_mul, map_mul, map_pow, hg0_eq,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (MvPolynomial.aeval (![u0, u2] : Fin 2 → Frac2) g1) ^ 2 * hu1sq
    have hpoly_eq : g0 ^ 2 = MvPolynomial.X 0 * MvPolynomial.X 1 * g1 ^ 2 :=
      sub_eq_zero.mp (aeval_zmonom_injective 0 (-1) 2 (-1) (by omega)
        (hsq.trans (map_zero _).symm))
    have hg1_0 : g1 = 0 := poly2_sq_eq_X0_X1_sq g0 g1 hpoly_eq
    have hg0_0 : g0 = 0 := by rw [hg1_0] at hpoly_eq; simpa using hpoly_eq
    simpa [hg0_0, hg1_0] using hg
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change ψ0 coneRel = 0; simp only [coneRel, ψ0, map_sub, map_mul, MvPolynomial.aeval_X]; exact hrel

private lemma even_vertex_chart_equiv_cone (m : ℕ) (hm : 1 ≤ m) :
    Nonempty (QuadricCone ≃+* chartSubring (2 * m) (0, m)) := by
  let u0 := zmonom (fracUnit 0) (fracUnit 1) 0 (-1)
  let u1 := zmonom (fracUnit 0) (fracUnit 1) 1 (-1)
  let u2 := zmonom (fracUnit 0) (fracUnit 1) 2 (-1)
  let ψ0 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Frac2 := MvPolynomial.aeval (![u0, u1, u2] : Fin 3 → Frac2)
  have hker : RingHom.ker ψ0.toRingHom = Ideal.span ({coneRel} : Set _) := cone_ker_eq
  have hmem : ∀ (b c : ℕ) (h : b + 2 * c ≤ 2 * m),
      zmonom (fracUnit 0) (fracUnit 1) b ((c : ℤ) - m) ∈ chartSubring (2 * m) (0, m) :=
    fun b c h => by
      have : chartRatio (0, m) (b, c) = zmonom (fracUnit 0) (fracUnit 1) b ((c : ℤ) - m) := by simp [chartRatio]
      exact this ▸ Algebra.subset_adjoin ⟨⟨(b, c), mem_monomFinset.mpr h⟩, rfl⟩
  have hu0 : u0 ∈ chartSubring (2 * m) (0, m) := by
    convert hmem 0 (m - 1) (by omega) using 2 <;> omega
  have hu1 : u1 ∈ chartSubring (2 * m) (0, m) := by
    convert hmem 1 (m - 1) (by omega) using 2 <;> omega
  have hu2 : u2 ∈ chartSubring (2 * m) (0, m) := by
    convert hmem 2 (m - 1) (by omega) using 2 <;> omega
  have hrange : ∀ z : Frac2, z ∈ chartSubring (2 * m) (0, m) ↔ ∃ f, ψ0 f = z := by
    intro z; constructor
    · intro hz
      have hle : Algebra.adjoin ℂ (Set.range fun p : monomFinset (2 * m) =>
          chartRatio (0, m) p.1) ≤ ψ0.range := by
        rw [Algebra.adjoin_le_iff]; rintro _ ⟨⟨⟨b, c⟩, h⟩, rfl⟩; change ∃ f : MvPolynomial (Fin 3) ℂ, ψ0 f = chartRatio (0, m) (b, c)
        have hle' := mem_monomFinset.mp h
        by_cases hpar : Even b
        · obtain ⟨r, rfl⟩ := hpar
          refine ⟨MvPolynomial.X 0 ^ (m - c - r) * MvPolynomial.X 2 ^ r, ?_⟩
          have h0 : ψ0 (MvPolynomial.X 0) = u0 := MvPolynomial.aeval_X _ 0
          have h2 : ψ0 (MvPolynomial.X 2) = u2 := MvPolynomial.aeval_X _ 2
          rw [map_mul, map_pow, map_pow, h0, h2]
          simp only [u0, u2, zmonom_pow, zmonom_mul, chartRatio]; congr 1 <;> omega
        · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hpar
          refine ⟨MvPolynomial.X 1 * MvPolynomial.X 0 ^ (m - c - r - 1) * MvPolynomial.X 2 ^ r, ?_⟩
          have h0 : ψ0 (MvPolynomial.X 0) = u0 := MvPolynomial.aeval_X _ 0
          have h1 : ψ0 (MvPolynomial.X 1) = u1 := MvPolynomial.aeval_X _ 1
          have h2 : ψ0 (MvPolynomial.X 2) = u2 := MvPolynomial.aeval_X _ 2
          rw [map_mul, map_mul, map_pow, map_pow, h0, h1, h2]
          simp only [u0, u1, u2, zmonom_pow, zmonom_mul, chartRatio]; congr 1 <;> omega
      exact hle hz
    · rintro ⟨f, rfl⟩
      have hle : ψ0.range ≤
          Algebra.adjoin ℂ (Set.range fun p : monomFinset (2 * m) => chartRatio (0, m) p.1) := by
        rintro _ ⟨g, rfl⟩
        change ψ0 g ∈ _
        induction g using MvPolynomial.induction_on with
        | C c => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
        | mul_X a i ih =>
          rw [map_mul]; refine mul_mem ih ?_
          fin_cases i
          · exact (show ψ0 (MvPolynomial.X 0) = u0 from MvPolynomial.aeval_X _ 0).symm ▸ hu0
          · exact (show ψ0 (MvPolynomial.X 1) = u1 from MvPolynomial.aeval_X _ 1).symm ▸ hu1
          · exact (show ψ0 (MvPolynomial.X 2) = u2 from MvPolynomial.aeval_X _ 2).symm ▸ hu2
      exact hle ⟨f, rfl⟩
  let liftMap : MvPolynomial (Fin 3) ℂ →+* chartSubring (2 * m) (0, m) :=
    { toFun := fun f => ⟨ψ0 f, (hrange _).mpr ⟨f, rfl⟩⟩
      map_one' := Subtype.ext (map_one ψ0)
      map_mul' := fun a b => Subtype.ext (map_mul ψ0 a b)
      map_zero' := Subtype.ext (map_zero ψ0)
      map_add' := fun a b => Subtype.ext (map_add ψ0 a b) }
  let bar : QuadricCone →+* chartSubring (2 * m) (0, m) :=
    Ideal.Quotient.lift _ liftMap fun f hf => Subtype.ext (show ψ0 f = 0 by
      change f ∈ RingHom.ker ψ0.toRingHom; rwa [hker])
  refine ⟨RingEquiv.ofBijective bar ⟨fun a b hab => ?_, fun ⟨z, hz⟩ => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr; rw [← hker]
    change ψ0 (f - g) = 0; rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hab)
  · obtain ⟨f, rfl⟩ := (hrange z).mp hz
    exact ⟨Ideal.Quotient.mk _ f, rfl⟩

private lemma spec_stalk_atPrime (R : Type) [CommRing R] (x : Spec (CommRingCat.of R)) :
    ∃ (P : Ideal R) (_ : P.IsPrime),
      Nonempty (Localization.AtPrime P ≃+* (Spec (CommRingCat.of R)).presheaf.stalk x) := by
  let _ : Algebra R ((structurePresheafInCommRingCat R).stalk x) :=
    (StructureSheaf.toStalk R x).hom.toAlgebra
  exact ⟨x.asIdeal, x.isPrime, ⟨(StructureSheaf.stalkIso R x).toRingEquiv⟩⟩

private lemma spec_exists_point_stalk (R : Type) [CommRing R] (P : Ideal R) [hP : P.IsPrime] :
    ∃ x : Spec (CommRingCat.of R),
      Nonempty (Localization.AtPrime P ≃+* (Spec (CommRingCat.of R)).presheaf.stalk x) := by
  let x : PrimeSpectrum R := ⟨P, hP⟩
  let _ : Algebra R ((structurePresheafInCommRingCat R).stalk x) :=
    (StructureSheaf.toStalk R x).hom.toAlgebra
  exact ⟨x, ⟨(StructureSheaf.stalkIso R x).toRingEquiv⟩⟩

private lemma openImmersion_stalk_equiv {W Z : Scheme.{0}} (g : W ⟶ Z) [IsOpenImmersion g]
    (w : W) : Nonempty (W.presheaf.stalk w ≃+* Z.presheaf.stalk (g w)) :=
  ⟨(asIso (g.stalkMap w)).commRingCatIsoToRingEquiv.symm⟩

private noncomputable def imageChartIsoSpec {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    ((f.imageι ⁻¹ᵁ U : f.image.Opens) : Scheme.{0}) ≅
      Spec (CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (f.app U).hom)) := by
  have hAff : IsAffineOpen (f.imageι ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage (f := f.imageι) U hU
  have hker : f.ker.ideal ⟨U, hU⟩ = RingHom.ker (f.app U).hom := f.ker_apply ⟨U, hU⟩
  let e1 : CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (f.app U).hom) ≅
      CommRingCat.of (Γ(Y, U) ⧸ f.ker.ideal ⟨U, hU⟩) :=
    (Ideal.quotEquivOfEq hker.symm).toCommRingCatIso
  let e2 : CommRingCat.of (Γ(Y, U) ⧸ f.ker.ideal ⟨U, hU⟩) ≅ Γ(f.image, f.imageι ⁻¹ᵁ U) :=
    (f.ker.subschemeObjIso ⟨U, hU⟩).symm
  exact hAff.isoSpec ≪≫ Scheme.Spec.mapIso (e1 ≪≫ e2).op

private lemma image_mem_basicOpen_of_sub_mem_ker {X Y : Scheme.{0}} (f : X ⟶ Y)
    [QuasiCompact f] (U : Y.Opens) (hU : IsAffineOpen U) (y : f.image) (hy : f.imageι y ∈ U)
    (s r : Γ(Y, U)) (h : 1 - r * s ∈ RingHom.ker (f.app U).hom) :
    f.imageι y ∈ Y.basicOpen s := by
  have hs_unit : IsUnit (f.imageι.app U s) := by
    have h0 : f.imageι.app U (1 - r * s) = 0 := by
      rw [Scheme.IdealSheafData.subschemeι_app f.ker ⟨U, hU⟩]
      have hm : 1 - r * s ∈ f.ker.ideal ⟨U, hU⟩ := (f.ker_apply ⟨U, hU⟩).symm ▸ h
      have hq : Ideal.Quotient.mk (f.ker.ideal ⟨U, hU⟩) (1 - r * s) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hm
      change (f.ker.subschemeObjIso ⟨U, hU⟩).inv (Ideal.Quotient.mk _ (1 - r * s)) = 0
      rw [hq, map_zero]
    rw [map_sub, map_one, map_mul] at h0
    have h1 : f.imageι.app U r * f.imageι.app U s = 1 := (sub_eq_zero.mp h0).symm
    exact ⟨⟨f.imageι.app U s, f.imageι.app U r, (mul_comm _ _).trans h1, h1⟩, rfl⟩
  have hyb : y ∈ f.imageι ⁻¹ᵁ Y.basicOpen s := by
    rw [Scheme.preimage_basicOpen, f.image.basicOpen_of_isUnit hs_unit]; exact hy
  exact hyb

private lemma mem_polyGrading_X (d : ℕ) (i : Fin d) :
    (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ∈ polyGrading d 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i)).mpr
    (MvPolynomial.isHomogeneous_X ℂ i)

private lemma projBasicOpen_isAffine (d : ℕ) (i : Fin d) : IsAffineOpen (projBasicOpen d i) := by
  let _ : GradedAlgebra (polyGrading d) := MvPolynomial.gradedAlgebra
  let iso : ((projBasicOpen d i : (projSpace d).Opens) : Scheme.{0}) ≅
      Spec (CommRingCat.of (HomogeneousLocalization.Away (polyGrading d) (MvPolynomial.X i))) :=
    Proj.basicOpenIsoSpec (polyGrading d) (MvPolynomial.X i) (mem_polyGrading_X d i) Nat.one_pos
  exact .of_isIso iso.hom

private lemma projBasicOpen_cover (d : ℕ) (x : projSpace d) : ∃ i : Fin d, x ∈ projBasicOpen d i := by
  let _ : GradedAlgebra (polyGrading d) := MvPolynomial.gradedAlgebra
  by_contra hall
  have hmem : ∀ i : Fin d, MvPolynomial.X i ∈ x.asHomogeneousIdeal := fun i =>
    Classical.not_not.mp fun h => hall ⟨i, h⟩
  apply x.not_irrelevant_le
  intro f hf
  have h0 : MvPolynomial.coeff 0 f = 0 := by
    have hp0 : (DirectSum.decompose (polyGrading d) f 0 : MvPolynomial (Fin d) ℂ) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff (polyGrading d) f).mp hf
    have hsum : f = ∑ m ∈ (DirectSum.decompose (polyGrading d) f).support,
        ((DirectSum.decompose (polyGrading d) f m : polyGrading d m) : MvPolynomial (Fin d) ℂ) := by
      simpa using (DirectSum.sum_support_decompose (polyGrading d) f).symm
    have hc := congrArg (MvPolynomial.coeff 0) hsum
    rw [MvPolynomial.coeff_sum] at hc
    rw [hc]; refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = 0
    · subst hm; rw [hp0, MvPolynomial.coeff_zero]
    · let fm : MvPolynomial (Fin d) ℂ := DirectSum.decompose (polyGrading d) f m
      have hfm : fm ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℂ m :=
        (DirectSum.decompose (polyGrading d) f m).2
      have hhom : fm.IsHomogeneous m := (MvPolynomial.mem_homogeneousSubmodule m fm).mp hfm
      by_contra hne
      exact hm (by simpa using (hhom hne).symm)
  change f ∈ x.asHomogeneousIdeal.toIdeal
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hne : e ≠ 0 := by rintro rfl; exact MvPolynomial.mem_support_iff.mp he h0
  obtain ⟨i, hi⟩ : ∃ i : Fin d, 1 ≤ e i := by
    by_contra h; apply hne; ext i
    exact Nat.lt_one_iff.mp (Classical.not_not.mp fun h' => h ⟨i, by omega⟩)
  have hfac : MvPolynomial.monomial e (MvPolynomial.coeff e f) =
      MvPolynomial.X i *
        MvPolynomial.monomial (e - Finsupp.single i 1) (MvPolynomial.coeff e f) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    congr 2; apply Finsupp.ext; intro j
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases h : j = i
    · subst h; rw [if_pos rfl]; omega
    · rw [if_neg (Ne.symm h), zero_add, Nat.sub_zero]
  rw [hfac]; exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ (hmem i)

private noncomputable abbrev sCoord : Poly2 := MvPolynomial.X 0
private noncomputable abbrev tCoord : Poly2 := MvPolynomial.X 1
private noncomputable abbrev LocS : Type := Localization.Away sCoord

private lemma sCoord_ne_zero : sCoord ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h
  simp [sCoord, MvPolynomial.coeff_X] at this

private lemma locS_injective : Function.Injective (algebraMap Poly2 LocS) :=
  IsLocalization.injective LocS <| Submonoid.powers_le.mpr <|
    mem_nonZeroDivisors_of_ne_zero sCoord_ne_zero

private noncomputable def sUnit : LocSˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := LocS) sCoord).unit

private lemma sUnit_coe : (sUnit : LocS) = algebraMap Poly2 LocS sCoord := rfl

private noncomputable def swapBaseHom : Poly2 →ₐ[ℂ] LocS :=
  MvPolynomial.aeval
    (![(↑sUnit⁻¹ : LocS), (↑sUnit⁻¹ : LocS) ^ 2 * algebraMap Poly2 LocS tCoord] : Fin 2 → LocS)

private lemma swapBase_s : swapBaseHom sCoord = ↑sUnit⁻¹ := MvPolynomial.aeval_X _ 0
private lemma swapBase_t :
    swapBaseHom tCoord = (↑sUnit⁻¹ : LocS) ^ 2 * algebraMap Poly2 LocS tCoord :=
  MvPolynomial.aeval_X _ 1

private noncomputable def swapRingHom : LocS →+* LocS :=
  IsLocalization.lift (M := Submonoid.powers sCoord) (g := swapBaseHom.toRingHom) <| by
    rintro ⟨_, n, rfl⟩
    change IsUnit (swapBaseHom (sCoord ^ n))
    rw [map_pow, swapBase_s]; exact (Units.isUnit sUnit⁻¹).pow n

private lemma swapRingHom_map (p : Poly2) :
    swapRingHom (algebraMap Poly2 LocS p) = swapBaseHom p :=
  IsLocalization.lift_eq (M := Submonoid.powers sCoord) _ p

private lemma swapRingHom_sUnit : swapRingHom (sUnit : LocS) = ↑sUnit⁻¹ := by
  rw [sUnit_coe, swapRingHom_map, swapBase_s]

private lemma swapRingHom_sInv :
    swapRingHom (↑sUnit⁻¹ : LocS) = algebraMap Poly2 LocS sCoord := by
  have h1 : swapRingHom ((sUnit : LocS) * ↑sUnit⁻¹) = 1 := by rw [Units.mul_inv, map_one]
  rw [map_mul, swapRingHom_sUnit] at h1
  have h2 := congrArg ((sUnit : LocS) * ·) h1
  rwa [← mul_assoc, Units.mul_inv, one_mul, mul_one] at h2

private lemma swapRingHom_zpow_sUnit (k : ℤ) :
    swapRingHom ((sUnit ^ k : LocSˣ) : LocS) = ((sUnit ^ (-k) : LocSˣ) : LocS) := by
  have h1 : ((Units.map swapRingHom.toMonoidHom (sUnit ^ k) : LocSˣ) : LocS) =
      ((Units.map swapRingHom.toMonoidHom sUnit ^ k : LocSˣ) : LocS) := by rw [map_zpow]
  have hu : Units.map swapRingHom.toMonoidHom sUnit = sUnit⁻¹ := Units.ext swapRingHom_sUnit
  exact h1.trans (by rw [hu, inv_zpow', zpow_neg])

private lemma swapRingHom_C (c : ℂ) :
    swapRingHom (algebraMap Poly2 LocS (MvPolynomial.C c)) =
      algebraMap Poly2 LocS (MvPolynomial.C c) := by
  rw [swapRingHom_map]; exact MvPolynomial.aeval_C _ c

private lemma swapRingHom_invol : swapRingHom.comp swapRingHom = RingHom.id LocS := by
  refine IsLocalization.ringHom_ext (Submonoid.powers sCoord) (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply, RingHom.id_apply, swapRingHom_map]
  have hX : ∀ i : Fin 2,
      swapRingHom (swapBaseHom (MvPolynomial.X i)) = algebraMap Poly2 LocS (MvPolynomial.X i) := by
    intro i; fin_cases i
    · exact (congrArg swapRingHom swapBase_s).trans swapRingHom_sInv
    · show swapRingHom (swapBaseHom tCoord) = algebraMap Poly2 LocS tCoord
      rw [swapBase_t, map_mul, map_pow, swapRingHom_sInv, swapRingHom_map, swapBase_t, ← mul_assoc]
      change (sUnit : LocS) ^ 2 * (↑sUnit⁻¹) ^ 2 * _ = _
      rw [← mul_pow, Units.mul_inv, one_pow, one_mul]
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : swapBaseHom (MvPolynomial.C c) = algebraMap Poly2 LocS (MvPolynomial.C c) :=
      MvPolynomial.aeval_C _ c
    rw [hc, swapRingHom_C]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | mul_X a i ih => rw [map_mul, map_mul, ih, hX i, map_mul]

private lemma swapRingHom_apply_apply (q : LocS) : swapRingHom (swapRingHom q) = q :=
  RingHom.congr_fun swapRingHom_invol q

private noncomputable def swapCommIso : CommRingCat.of LocS ≅ CommRingCat.of LocS where
  hom := CommRingCat.ofHom swapRingHom
  inv := CommRingCat.ofHom swapRingHom
  hom_inv_id := CommRingCat.hom_ext swapRingHom_invol
  inv_hom_id := CommRingCat.hom_ext swapRingHom_invol

private noncomputable abbrev A2 : Scheme.{0} := Spec (CommRingCat.of Poly2)
private noncomputable def eTopA2 (p : Poly2) : Γ(A2, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv p
private noncomputable def eTopA2Equiv : Poly2 ≃+* Γ(A2, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of Poly2)).symm.commRingCatIsoToRingEquiv
private noncomputable def sTop : Γ(A2, ⊤) := eTopA2 sCoord
private noncomputable def Ds : A2.Opens := A2.basicOpen sTop
private lemma isAffineOpen_Ds : IsAffineOpen Ds := (isAffineOpen_top A2).basicOpen sTop

private noncomputable def dsRingEquivPair :
    { e : LocS ≃+* Γ(A2, Ds) // ∀ p : Poly2, e (algebraMap Poly2 LocS p) =
      A2.presheaf.map (homOfLE (le_top : Ds ≤ ⊤)).op (eTopA2 p) } := by
  letI : Algebra Γ(A2, ⊤) Γ(A2, Ds) :=
    (A2.presheaf.map (homOfLE (le_top : Ds ≤ ⊤)).op).hom.toAlgebra
  haveI : IsLocalization.Away sTop Γ(A2, Ds) :=
    (isAffineOpen_top A2).isLocalization_basicOpen sTop
  have hmap : (Submonoid.powers sCoord).map eTopA2Equiv.toRingHom = Submonoid.powers sTop := by
    ext y; simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, hy⟩ => ⟨n, by rw [← hy, map_pow]; rfl⟩,
           fun ⟨n, hy⟩ => ⟨sCoord ^ n, ⟨n, rfl⟩, by rw [← hy, map_pow]; rfl⟩⟩
  let hc := IsLocalization.ringEquivOfRingEquiv LocS Γ(A2, Ds) eTopA2Equiv hmap
  exact ⟨{ toFun := hc, invFun := hc.symm, left_inv := hc.left_inv, right_inv := hc.right_inv,
           map_mul' := map_mul hc, map_add' := map_add hc },
         fun p => IsLocalization.ringEquivOfRingEquiv_eq hmap p⟩

private noncomputable def locToDsTop : LocS ≃+* Γ(Ds.toScheme, ⊤) :=
  dsRingEquivPair.1.trans Ds.topIso.symm.commRingCatIsoToRingEquiv

private lemma locToDsTop_map (p : Poly2) :
    locToDsTop (algebraMap Poly2 LocS p) = Ds.ι.appTop (eTopA2 p) := by
  change Ds.topIso.inv (dsRingEquivPair.1 (algebraMap Poly2 LocS p)) = _
  rw [dsRingEquivPair.2 p]; rfl

private noncomputable def dsIsoSpec : (Ds : Scheme.{0}) ≅ Spec (CommRingCat.of LocS) :=
  isAffineOpen_Ds.isoSpec ≪≫ Scheme.Spec.mapIso dsRingEquivPair.1.toCommRingCatIso.op

private noncomputable def glueTrans : (Ds : Scheme.{0}) ≅ (Ds : Scheme.{0}) :=
  dsIsoSpec ≪≫ Scheme.Spec.mapIso swapCommIso.op ≪≫ dsIsoSpec.symm

private lemma gammaSpec_inv_toSpecΓ {X : Scheme.{0}} :
    (Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ X.toSpecΓ.appTop = 𝟙 Γ(X, ⊤) := by
  simp

private lemma glueTrans_appTop (q : LocS) :
    glueTrans.hom.appTop (locToDsTop q) = locToDsTop (swapRingHom q) := by
  have hiso : (Scheme.ΓSpecIso (CommRingCat.of LocS)).inv ≫ dsIsoSpec.hom.appTop =
      CommRingCat.ofHom locToDsTop.toRingHom := by
    have hcomp : dsIsoSpec.hom =
        isAffineOpen_Ds.isoSpec.hom ≫ Spec.map dsRingEquivPair.1.toCommRingCatIso.hom := rfl
    rw [hcomp, Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality dsRingEquivPair.1.toCommRingCatIso.hom, Category.assoc]
    have haff : (Scheme.ΓSpecIso (CommRingCat.of Γ(A2, Ds))).inv ≫
        isAffineOpen_Ds.isoSpec.hom.appTop = Ds.topIso.inv := by
      have hc2 : isAffineOpen_Ds.isoSpec.hom =
          Ds.toScheme.toSpecΓ ≫ Spec.map Ds.topIso.inv := rfl
      have hnat2 : (Scheme.ΓSpecIso (CommRingCat.of Γ(A2, Ds))).inv ≫
          (Spec.map Ds.topIso.inv).appTop =
          Ds.topIso.inv ≫ (Scheme.ΓSpecIso Γ(Ds.toScheme, ⊤)).inv :=
        (Scheme.ΓSpecIso_inv_naturality Ds.topIso.inv).symm
      rw [hc2, Scheme.Hom.comp_appTop, ← Category.assoc, hnat2]
      have hts := gammaSpec_inv_toSpecΓ (X := Ds.toScheme)
      rw [Category.assoc, hts, Category.comp_id]
    rw [haff]; rfl
  have hcomp_gt : glueTrans.hom ≫ dsIsoSpec.hom =
      dsIsoSpec.hom ≫ Spec.map swapCommIso.hom := by
    change (dsIsoSpec.hom ≫ Spec.map swapCommIso.hom ≫ dsIsoSpec.inv) ≫ dsIsoSpec.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hnat_sw : (Scheme.ΓSpecIso (CommRingCat.of LocS)).inv ≫
      (Spec.map swapCommIso.hom).appTop =
      swapCommIso.hom ≫ (Scheme.ΓSpecIso (CommRingCat.of LocS)).inv :=
    (Scheme.ΓSpecIso_inv_naturality swapCommIso.hom).symm
  have happ : CommRingCat.ofHom locToDsTop.toRingHom ≫ glueTrans.hom.appTop =
      swapCommIso.hom ≫ CommRingCat.ofHom locToDsTop.toRingHom := by
    calc CommRingCat.ofHom locToDsTop.toRingHom ≫ glueTrans.hom.appTop
        = (Scheme.ΓSpecIso (CommRingCat.of LocS)).inv ≫
            (dsIsoSpec.hom.appTop ≫ glueTrans.hom.appTop) := by rw [← hiso, Category.assoc]
      _ = (Scheme.ΓSpecIso (CommRingCat.of LocS)).inv ≫
            ((Spec.map swapCommIso.hom).appTop ≫ dsIsoSpec.hom.appTop) := by
          rw [← Scheme.Hom.comp_appTop, hcomp_gt, Scheme.Hom.comp_appTop]
      _ = swapCommIso.hom ≫ CommRingCat.ofHom locToDsTop.toRingHom := by
          rw [← Category.assoc, hnat_sw, Category.assoc, hiso]
  have hq := ConcreteCategory.congr_hom happ q
  exact hq

private lemma glueTrans_invol : glueTrans.hom ≫ glueTrans.hom = 𝟙 (Ds : Scheme.{0}) := by
  have hsp : Spec.map swapCommIso.hom ≫ Spec.map swapCommIso.hom = 𝟙 _ := by
    rw [← Spec.map_comp]; change Spec.map (swapCommIso.hom ≫ swapCommIso.inv) = _
    rw [swapCommIso.hom_inv_id, Spec.map_id]
  change (dsIsoSpec.hom ≫ Spec.map swapCommIso.hom ≫ dsIsoSpec.inv) ≫
    (dsIsoSpec.hom ≫ Spec.map swapCommIso.hom ≫ dsIsoSpec.inv) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hsp, Iso.hom_inv_id]

private noncomputable def surfV : Bool × Bool → A2.Opens
  | (false, false) => ⊤
  | (true, true) => ⊤
  | (false, true) => Ds
  | (true, false) => Ds

private noncomputable def surfT : (i j : Bool) →
    (surfV (i, j) : Scheme.{0}) ⟶ (surfV (j, i) : Scheme.{0})
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => glueTrans.hom
  | true, false => glueTrans.hom

private lemma lift_comp_fst {W X Y Z : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g) :
    Limits.pullback.lift a b w ≫ Limits.pullback.fst f g = a :=
  Limits.pullback.lift_fst a b w

private lemma lift_comp_snd {W X Y Z : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g) :
    Limits.pullback.lift a b w ≫ Limits.pullback.snd f g = b :=
  Limits.pullback.lift_snd a b w

private noncomputable def surfT' : (i j k : Bool) →
    Limits.pullback (surfV (i, j)).ι (surfV (i, k)).ι ⟶
      Limits.pullback (surfV (j, k)).ι (surfV (j, i)).ι
  | false, false, _ => Limits.pullback.lift (Limits.pullback.snd _ _) (Limits.pullback.fst _ _)
      Limits.pullback.condition.symm
  | true, true, _ => Limits.pullback.lift (Limits.pullback.snd _ _) (Limits.pullback.fst _ _)
      Limits.pullback.condition.symm
  | false, true, false => Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ glueTrans.hom) (Limits.pullback.fst _ _ ≫ glueTrans.hom) rfl
  | true, false, true => Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ glueTrans.hom) (Limits.pullback.fst _ _ ≫ glueTrans.hom) rfl
  | false, true, true => Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ glueTrans.hom ≫ Ds.ι ≫ A2.topIso.inv)
      (Limits.pullback.fst _ _ ≫ glueTrans.hom) (by simp [surfV])
  | true, false, false => Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ glueTrans.hom ≫ Ds.ι ≫ A2.topIso.inv)
      (Limits.pullback.fst _ _ ≫ glueTrans.hom) (by simp [surfV])

private lemma cocycle_aaa :
    let sw : Limits.pullback (⊤ : A2.Opens).ι (⊤ : A2.Opens).ι ⟶
        Limits.pullback (⊤ : A2.Opens).ι (⊤ : A2.Opens).ι :=
      Limits.pullback.lift (Limits.pullback.snd _ _) (Limits.pullback.fst _ _)
        Limits.pullback.condition.symm
    sw ≫ sw ≫ sw = 𝟙 _ := by
  intro sw
  refine Limits.pullback.hom_ext ?_ ?_ <;> apply (cancel_mono (⊤ : A2.Opens).ι).mp <;>
    dsimp only [sw] <;>
    simp only [Category.id_comp, Category.assoc, Limits.pullback.lift_fst_assoc,
      Limits.pullback.lift_snd_assoc]
  · exact Limits.pullback.condition.symm
  · exact Limits.pullback.condition

private lemma cocycle_aab :
    let f1 : Limits.pullback (⊤ : A2.Opens).ι Ds.ι ⟶ Limits.pullback Ds.ι (⊤ : A2.Opens).ι :=
      Limits.pullback.lift (Limits.pullback.snd _ _) (Limits.pullback.fst _ _)
        Limits.pullback.condition.symm
    let f2 : Limits.pullback Ds.ι (⊤ : A2.Opens).ι ⟶ Limits.pullback Ds.ι Ds.ι :=
      Limits.pullback.lift (Limits.pullback.fst _ _ ≫ glueTrans.hom)
        (Limits.pullback.fst _ _ ≫ glueTrans.hom) rfl
    let f3 : Limits.pullback Ds.ι Ds.ι ⟶ Limits.pullback (⊤ : A2.Opens).ι Ds.ι :=
      Limits.pullback.lift (Limits.pullback.fst _ _ ≫ glueTrans.hom ≫ Ds.ι ≫ A2.topIso.inv)
        (Limits.pullback.fst _ _ ≫ glueTrans.hom) (by simp)
    f1 ≫ f2 ≫ f3 = 𝟙 _ := by
  intro f1 f2 f3
  have hgi : glueTrans.hom ≫ glueTrans.hom = 𝟙 _ := glueTrans_invol
  have hti : A2.topIso.inv ≫ (⊤ : A2.Opens).ι = 𝟙 A2 := A2.topIso.inv_hom_id
  refine Limits.pullback.hom_ext ?_ ?_ <;> dsimp only [f1, f2, f3]
  · apply (cancel_mono (⊤ : A2.Opens).ι).mp
    simp only [Category.id_comp, Category.assoc, Limits.pullback.lift_fst_assoc,
      hti, Category.comp_id, reassoc_of% hgi]
    exact Limits.pullback.condition.symm
  · simp only [Category.id_comp, Category.assoc, Limits.pullback.lift_snd,
      Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc, hgi, Category.comp_id]

private lemma cocycle_aba :
    let f1 : Limits.pullback (⊤ : A2.Opens).ι Ds.ι ⟶ Limits.pullback Ds.ι (⊤ : A2.Opens).ι :=
      Limits.pullback.lift (Limits.pullback.snd _ _) (Limits.pullback.fst _ _)
        Limits.pullback.condition.symm
    let f2 : Limits.pullback Ds.ι (⊤ : A2.Opens).ι ⟶ Limits.pullback Ds.ι Ds.ι :=
      Limits.pullback.lift (Limits.pullback.fst _ _ ≫ glueTrans.hom)
        (Limits.pullback.fst _ _ ≫ glueTrans.hom) rfl
    let f3 : Limits.pullback Ds.ι Ds.ι ⟶ Limits.pullback (⊤ : A2.Opens).ι Ds.ι :=
      Limits.pullback.lift (Limits.pullback.fst _ _ ≫ glueTrans.hom ≫ Ds.ι ≫ A2.topIso.inv)
        (Limits.pullback.fst _ _ ≫ glueTrans.hom) (by simp)
    f2 ≫ f3 ≫ f1 = 𝟙 _ := by
  intro f1 f2 f3
  have hgi : glueTrans.hom ≫ glueTrans.hom = 𝟙 _ := glueTrans_invol
  have hti : A2.topIso.inv ≫ (⊤ : A2.Opens).ι = 𝟙 A2 := A2.topIso.inv_hom_id
  refine Limits.pullback.hom_ext ?_ ?_ <;> dsimp only [f1, f2, f3]
  · simp only [Category.id_comp, Category.assoc, Limits.pullback.lift_fst,
      Limits.pullback.lift_snd, Limits.pullback.lift_fst_assoc, hgi, Category.comp_id]
  · apply (cancel_mono (⊤ : A2.Opens).ι).mp
    simp only [Category.id_comp, Category.assoc, Limits.pullback.lift_fst_assoc,
      Limits.pullback.lift_snd_assoc, hti, Category.comp_id, reassoc_of% hgi]
    exact Limits.pullback.condition

private lemma cocycle_abb :
    let f1 : Limits.pullback (⊤ : A2.Opens).ι Ds.ι ⟶ Limits.pullback Ds.ι (⊤ : A2.Opens).ι :=
      Limits.pullback.lift (Limits.pullback.snd _ _) (Limits.pullback.fst _ _)
        Limits.pullback.condition.symm
    let f2 : Limits.pullback Ds.ι (⊤ : A2.Opens).ι ⟶ Limits.pullback Ds.ι Ds.ι :=
      Limits.pullback.lift (Limits.pullback.fst _ _ ≫ glueTrans.hom)
        (Limits.pullback.fst _ _ ≫ glueTrans.hom) rfl
    let f3 : Limits.pullback Ds.ι Ds.ι ⟶ Limits.pullback (⊤ : A2.Opens).ι Ds.ι :=
      Limits.pullback.lift (Limits.pullback.fst _ _ ≫ glueTrans.hom ≫ Ds.ι ≫ A2.topIso.inv)
        (Limits.pullback.fst _ _ ≫ glueTrans.hom) (by simp)
    f3 ≫ f1 ≫ f2 = 𝟙 _ := by
  intro f1 f2 f3
  have hgi : glueTrans.hom ≫ glueTrans.hom = 𝟙 _ := glueTrans_invol
  refine Limits.pullback.hom_ext ?_ ?_ <;> dsimp only [f1, f2, f3]
  · simp only [Category.id_comp, Category.assoc, Limits.pullback.lift_fst,
      Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd_assoc, hgi, Category.comp_id]
  · apply (cancel_mono Ds.ι).mp
    simp only [Category.id_comp, Category.assoc, Limits.pullback.lift_fst_assoc,
      Limits.pullback.lift_snd_assoc, reassoc_of% hgi]
    exact Limits.pullback.condition

private lemma surf_cocycle (i j k : Bool) :
    surfT' i j k ≫ surfT' j k i ≫ surfT' k i j = 𝟙 _ := by
  cases i <;> cases j <;> cases k
  · exact cocycle_aaa
  · exact cocycle_aab
  · exact cocycle_aba
  · exact cocycle_abb
  · exact cocycle_abb
  · exact cocycle_aba
  · exact cocycle_aab
  · exact cocycle_aaa

private noncomputable def surfGlue : Scheme.GlueData.{0} where
  J := Bool
  U _ := A2
  V p := (surfV p : Scheme.{0})
  f i j := (surfV (i, j)).ι
  f_id i := by cases i <;> exact (inferInstance : IsIso A2.topIso.hom)
  f_hasPullback := inferInstance
  f_open := inferInstance
  t := surfT
  t_id i := by cases i <;> rfl
  t' := surfT'
  t_fac i j k := by cases i <;> cases j <;> cases k <;> exact Limits.pullback.lift_snd _ _ _
  cocycle := surf_cocycle

private noncomputable abbrev surfX : Scheme.{0} := surfGlue.glued
private noncomputable def surfι (b : Bool) : A2 ⟶ surfX :=
  surfGlue.ι (show surfGlue.J from b)
private instance surfι_open (b : Bool) : IsOpenImmersion (surfι b) :=
  surfGlue.ι_isOpenImmersion (show surfGlue.J from b)
private noncomputable def chartOpen (b : Bool) : surfX.Opens := (surfι b).opensRange
private lemma chartOpen_isAffine (b : Bool) : IsAffineOpen (chartOpen b) :=
  isAffineOpen_opensRange (surfι b)

private lemma chartOpen_cover (x : surfX) : x ∈ chartOpen false ∨ x ∈ chartOpen true := by
  obtain ⟨i, y, rfl⟩ := surfGlue.ι_jointly_surjective x
  have h : ∀ (b : Bool) (z : A2), surfι b z ∈ chartOpen false ∨ surfι b z ∈ chartOpen true := by
    intro b z; cases b
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr ⟨z, rfl⟩
  exact h i y

private instance surfX_compact : CompactSpace surfX := by
  have hcov : (Set.univ : Set surfX) = (chartOpen false : Set surfX) ∪ chartOpen true := by
    ext x; simpa using chartOpen_cover x
  exact ⟨hcov ▸ (chartOpen_isAffine false).isCompact.union (chartOpen_isAffine true).isCompact⟩

private lemma glue_cond_ft : Ds.ι ≫ surfι false = glueTrans.hom ≫ Ds.ι ≫ surfι true :=
  (surfGlue.toGlueData.glue_condition (show surfGlue.J from false)
    (show surfGlue.J from true)).symm

private lemma glue_cond_tf : Ds.ι ≫ surfι true = glueTrans.hom ≫ Ds.ι ≫ surfι false :=
  (surfGlue.toGlueData.glue_condition (show surfGlue.J from true)
    (show surfGlue.J from false)).symm

private lemma preimage_chartOpen_self (b : Bool) : surfι b ⁻¹ᵁ chartOpen b = ⊤ :=
  top_le_iff.mp fun y _ => ⟨y, rfl⟩

private lemma preimage_chartOpen_ft : surfι false ⁻¹ᵁ chartOpen true = Ds := by
  ext y; constructor
  · rintro ⟨z, hz⟩
    change surfι true z = surfι false y at hz
    have hlim := surfGlue.vPullbackConeIsLimit (show surfGlue.J from false) (show surfGlue.J from true)
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := surfι false) (g := surfι true) y z hz.symm
    let c := Limits.PullbackCone.mk (Limits.pullback.fst (surfι false) (surfι true))
      (Limits.pullback.snd (surfι false) (surfι true)) Limits.pullback.condition
    let liftW := hlim.lift c
    have hfac : liftW ≫ Ds.ι = Limits.pullback.fst (surfι false) (surfι true) :=
      hlim.fac c Limits.WalkingCospan.left
    have hy : Ds.ι (liftW w) = y := by
      have : (liftW ≫ Ds.ι) w = y := hfac.symm ▸ hw
      exact this
    exact hy ▸ (liftW w).2
  · intro hy
    refine ⟨Ds.ι (glueTrans.hom ⟨y, hy⟩), ?_⟩
    change (glueTrans.hom ≫ Ds.ι ≫ surfι true) ⟨y, hy⟩ = (Ds.ι ≫ surfι false) ⟨y, hy⟩
    rw [glue_cond_ft]

private lemma preimage_chartOpen_tf : surfι true ⁻¹ᵁ chartOpen false = Ds := by
  ext y; constructor
  · rintro ⟨z, hz⟩
    change surfι false z = surfι true y at hz
    have hlim := surfGlue.vPullbackConeIsLimit (show surfGlue.J from true) (show surfGlue.J from false)
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := surfι true) (g := surfι false) y z hz.symm
    let c := Limits.PullbackCone.mk (Limits.pullback.fst (surfι true) (surfι false))
      (Limits.pullback.snd (surfι true) (surfι false)) Limits.pullback.condition
    let liftW := hlim.lift c
    have hfac : liftW ≫ Ds.ι = Limits.pullback.fst (surfι true) (surfι false) :=
      hlim.fac c Limits.WalkingCospan.left
    have hy : Ds.ι (liftW w) = y := by
      have : (liftW ≫ Ds.ι) w = y := hfac.symm ▸ hw
      exact this
    exact hy ▸ (liftW w).2
  · intro hy
    refine ⟨Ds.ι (glueTrans.hom ⟨y, hy⟩), ?_⟩
    change (glueTrans.hom ≫ Ds.ι ≫ surfι false) ⟨y, hy⟩ = (Ds.ι ≫ surfι true) ⟨y, hy⟩
    rw [glue_cond_tf]

private lemma dsIsoSpec_to_A2 :
    dsIsoSpec.inv ≫ Ds.ι = Spec.map (CommRingCat.ofHom (algebraMap Poly2 LocS)) := by
  rw [Iso.inv_comp_eq]
  have h3 : Ds.ι = isAffineOpen_Ds.isoSpec.hom ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv ≫
        A2.presheaf.map (homOfLE (le_top : Ds ≤ ⊤)).op) := by
    have hnat := (Scheme.toSpecΓ_naturality Ds.ι).symm
    have happ : ((Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv ≫
        A2.presheaf.map (homOfLE (le_top : Ds ≤ ⊤)).op) ≫ Ds.topIso.inv =
        (Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv ≫ Ds.ι.appTop := by
      rw [Category.assoc]; rfl
    have hspec : Spec.map Ds.topIso.inv ≫
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv ≫
          A2.presheaf.map (homOfLE (le_top : Ds ≤ ⊤)).op) =
        Spec.map Ds.ι.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv := by
      rw [← Spec.map_comp, ← Spec.map_comp, happ]
    calc Ds.ι = (Ds.ι ≫ A2.toSpecΓ) ≫
            Spec.map (Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv := by simp
      _ = (Ds.toScheme.toSpecΓ ≫ Spec.map Ds.ι.appTop) ≫ _ := by rw [hnat]
      _ = Ds.toScheme.toSpecΓ ≫ (Spec.map Ds.topIso.inv ≫ Spec.map _) := by
            rw [Category.assoc, ← hspec]
      _ = _ := by rw [← Category.assoc]; rfl
  symm
  change isAffineOpen_Ds.isoSpec.hom ≫ Spec.map dsRingEquivPair.1.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap Poly2 LocS)) = Ds.ι
  rw [h3, ← Spec.map_comp]; congr 2; apply CommRingCat.hom_ext; apply RingHom.ext
  exact dsRingEquivPair.2

private noncomputable def a2ToSpecC : A2 ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ Poly2))

private lemma glueTrans_over_C : glueTrans.hom ≫ Ds.ι ≫ a2ToSpecC = Ds.ι ≫ a2ToSpecC := by
  have hsw : Spec.map swapCommIso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ LocS)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ LocS)) := by
    rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext c; exact swapRingHom_C c
  have hds : Ds.ι ≫ a2ToSpecC =
      dsIsoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ LocS)) := by
    rw [← Iso.inv_comp_eq, reassoc_of% dsIsoSpec_to_A2, a2ToSpecC, ← Spec.map_comp]; rfl
  change (dsIsoSpec.hom ≫ Spec.map swapCommIso.hom ≫ dsIsoSpec.inv) ≫ (Ds.ι ≫ a2ToSpecC) = _
  rw [hds, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hsw]

private noncomputable def glueDesc {Y : Scheme.{0}} (f0 f1 : A2 ⟶ Y)
    (h : glueTrans.hom ≫ Ds.ι ≫ f1 = Ds.ι ≫ f0) : surfX ⟶ Y :=
  Limits.Multicoequalizer.desc surfGlue.diagram Y
    (fun b => if (show Bool from b) then f1 else f0) <| by
    intro p; let i : Bool := p.1; let j : Bool := p.2
    change (surfV (i, j)).ι ≫ (if i then f1 else f0) =
      surfT i j ≫ (surfV (j, i)).ι ≫ (if j then f1 else f0)
    symm
    cases i <;> cases j
    · change 𝟙 _ ≫ (⊤ : A2.Opens).ι ≫ f0 = (⊤ : A2.Opens).ι ≫ f0; simp
    · exact h
    · change glueTrans.hom ≫ Ds.ι ≫ f0 = Ds.ι ≫ f1
      rw [← h, ← Category.assoc, glueTrans_invol, Category.id_comp]
    · change 𝟙 _ ≫ (⊤ : A2.Opens).ι ≫ f1 = (⊤ : A2.Opens).ι ≫ f1; simp

private lemma ι_glueDesc_false {Y : Scheme.{0}} (f0 f1 : A2 ⟶ Y)
    (h : glueTrans.hom ≫ Ds.ι ≫ f1 = Ds.ι ≫ f0) :
    surfι false ≫ glueDesc f0 f1 h = f0 :=
  Limits.Multicoequalizer.π_desc surfGlue.diagram Y _ _ (show surfGlue.J from false)

private lemma ι_glueDesc_true {Y : Scheme.{0}} (f0 f1 : A2 ⟶ Y)
    (h : glueTrans.hom ≫ Ds.ι ≫ f1 = Ds.ι ≫ f0) :
    surfι true ≫ glueDesc f0 f1 h = f1 :=
  Limits.Multicoequalizer.π_desc surfGlue.diagram Y _ _ (show surfGlue.J from true)

private noncomputable def surfPi : surfX ⟶ Spec (CommRingCat.of ℂ) :=
  glueDesc a2ToSpecC a2ToSpecC glueTrans_over_C

private lemma surfι_structRingHom (b : Bool) (c : ℂ) :
    (surfι b).appTop (structRingHom surfPi ⊤ c) = eTopA2 (MvPolynomial.C c) := by
  have hpi : surfι b ≫ surfPi = a2ToSpecC := by
    cases b
    · exact ι_glueDesc_false _ _ _
    · exact ι_glueDesc_true _ _ _
  have hhom : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ surfPi.appTop ≫
      surfX.presheaf.map (homOfLE (le_top : (⊤ : surfX.Opens) ≤ ⊤)).op) ≫ (surfι b).appTop =
      CommRingCat.ofHom (algebraMap ℂ Poly2) ≫ (Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv := by
    have hid : surfX.presheaf.map (homOfLE (le_top : (⊤ : surfX.Opens) ≤ ⊤)).op = 𝟙 _ :=
      surfX.presheaf.map_id _
    rw [hid, Category.comp_id, Category.assoc, ← Scheme.Hom.comp_appTop, hpi, a2ToSpecC,
      ← Scheme.ΓSpecIso_inv_naturality]
  exact ConcreteCategory.congr_hom hhom c

-- Helper: open immersion f.app V is bijective when V ≤ f.opensRange
private lemma openImmersion_app_bijective {Z Y : Scheme.{0}} (f : Z ⟶ Y) [IsOpenImmersion f]
    (V : Y.Opens) (hV : V ≤ f.opensRange) : Function.Bijective (f.app V) := by
  have hrng : Set.range ((f ⁻¹ᵁ V).ι ≫ f) = Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    ext y; constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩; exact hz
    · intro hy; obtain ⟨z, rfl⟩ := hV hy; exact ⟨⟨z, hy⟩, rfl⟩
  let e : ((f ⁻¹ᵁ V : Z.Opens) : Scheme.{0}) ≅ (V : Scheme.{0}) :=
    IsOpenImmersion.isoOfRangeEq ((f ⁻¹ᵁ V).ι ≫ f) V.ι hrng
  have hcomp : e.hom ≫ V.ι = (f ⁻¹ᵁ V).ι ≫ f :=
    IsOpenImmersion.isoOfRangeEq_hom_fac ((f ⁻¹ᵁ V).ι ≫ f) V.ι hrng
  have eqMapBij : ∀ {S : Scheme.{0}} {A B : S.Opens} (h : A = B),
      Function.Bijective (S.presheaf.map (eqToHom h).op) := fun {S A B} h => by
    subst h; rw [eqToHom_refl, op_id, S.presheaf.map_id]; exact Function.bijective_id
  have hself : ∀ {S : Scheme.{0}} (O : S.Opens), Function.Bijective (O.ι.app O) := fun O => by
    rw [O.ι_app_self]; exact eqMapBij _
  have heBij : Function.Bijective (e.hom.app (V.ι ⁻¹ᵁ V)) := by
    have hsub1 : V.ι ⁻¹ᵁ V = ⊤ := top_le_iff.mp fun z _ => z.2
    have hsub2 : e.hom ⁻¹ᵁ (V.ι ⁻¹ᵁ V) = ⊤ := top_le_iff.mp fun z _ => (e.hom z).2
    let eTopIso : Γ(V.toScheme, ⊤) ≅ Γ((f ⁻¹ᵁ V).toScheme, ⊤) :=
      { hom := e.hom.appTop
        inv := e.inv.appTop
        hom_inv_id := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop]
        inv_hom_id := by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop] }
    have hnat := e.hom.naturality (eqToHom hsub1.symm).op
    have hbL : Function.Bijective
        (V.toScheme.presheaf.map (eqToHom hsub1.symm).op ≫ e.hom.app ⊤) :=
      eTopIso.commRingCatIsoToRingEquiv.bijective.comp (eqMapBij hsub1.symm)
    rw [hnat] at hbL
    have hmap : ((Opens.map e.hom.base).map (eqToHom hsub1.symm).op.unop) = eqToHom hsub2.symm :=
      Subsingleton.elim _ _
    have hb2 : Function.Bijective
        ((f ⁻¹ᵁ V).toScheme.presheaf.map ((Opens.map e.hom.base).map (eqToHom hsub1.symm).op.unop).op) := by
      rw [hmap]; exact eqMapBij hsub2.symm
    let m2 := (f ⁻¹ᵁ V).toScheme.presheaf.map
      ((Opens.map e.hom.base).map (eqToHom hsub1.symm).op.unop).op
    exact ⟨fun a b hab => hbL.1 (congrArg m2 hab),
      fun y => let ⟨x, hx⟩ := hbL.2 (m2 y); ⟨x, hb2.1 hx⟩⟩
  have hL0 : Function.Bijective ((e.hom ≫ V.ι).app V) := by
    rw [Scheme.Hom.comp_app]; exact heBij.comp (hself V)
  rw [Scheme.Hom.congr_app hcomp V] at hL0
  have heqB := eqMapBij (show (e.hom ≫ V.ι) ⁻¹ᵁ V = ((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ V by rw [hcomp])
  let eqM := (f ⁻¹ᵁ V).toScheme.presheaf.map
    (eqToHom (show (e.hom ≫ V.ι) ⁻¹ᵁ V = ((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ V by rw [hcomp])).op
  have hL : Function.Bijective (((f ⁻¹ᵁ V).ι ≫ f).app V) :=
    ⟨fun a b hab => hL0.1 (congrArg eqM hab),
     fun y => let ⟨x, hx⟩ := hL0.2 (eqM y); ⟨x, heqB.1 hx⟩⟩
  rw [Scheme.Hom.comp_app] at hL
  have hR := hself (f ⁻¹ᵁ V)
  refine ⟨fun a b hab => hL.1 (congrArg ((f ⁻¹ᵁ V).ι.app (f ⁻¹ᵁ V)) hab), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hL.2 ((f ⁻¹ᵁ V).ι.app (f ⁻¹ᵁ V) y)
  exact ⟨x, hR.1 hx⟩

-- Divisorial line bundles L_k (k : ℤ) on surfX:
private noncomputable abbrev w0 (W : surfX.Opens) : A2.Opens := surfι false ⁻¹ᵁ W
private noncomputable abbrev w1 (W : surfX.Opens) : A2.Opens := surfι true ⁻¹ᵁ W
private noncomputable def α01 : (Ds : Scheme.{0}) ⟶ surfX := Ds.ι ≫ surfι false
private noncomputable def β01 : (Ds : Scheme.{0}) ⟶ A2 := glueTrans.hom ≫ Ds.ι
private noncomputable abbrev w01 (W : surfX.Opens) : Ds.toScheme.Opens := Ds.ι ⁻¹ᵁ w0 W

private lemma β01_preimage (W : surfX.Opens) : β01 ⁻¹ᵁ w1 W = w01 W := by
  ext z
  change (β01 ≫ surfι true) z ∈ W ↔ (Ds.ι ≫ surfι false) z ∈ W
  rw [show β01 ≫ surfι true = Ds.ι ≫ surfι false from glue_cond_ft.symm]

private noncomputable def rho0 (W : surfX.Opens) : Γ(A2, w0 W) →+* Γ(Ds.toScheme, w01 W) :=
  (Ds.ι.app (w0 W)).hom

private noncomputable def rho1 (W : surfX.Opens) : Γ(A2, w1 W) →+* Γ(Ds.toScheme, w01 W) :=
  (β01.app (w1 W) ≫ Ds.toScheme.presheaf.map (eqToHom (β01_preimage W).symm).op).hom

private lemma rho0_surfι (W : surfX.Opens) (r : Γ(surfX, W)) :
    rho0 W ((surfι false).app W r) = α01.app W r := rfl

private lemma rho1_surfι (W : surfX.Opens) (r : Γ(surfX, W)) :
    rho1 W ((surfι true).app W r) = α01.app W r := by
  have heq : β01 ≫ surfι true = α01 := glue_cond_ft.symm
  have h5 := ConcreteCategory.congr_hom (Scheme.Hom.congr_app heq W) r
  have h6 : Ds.toScheme.presheaf.map (eqToHom (β01_preimage W).symm).op
      (β01.app (w1 W) ((surfι true).app W r)) =
      Ds.toScheme.presheaf.map (eqToHom (β01_preimage W).symm).op
        (Ds.toScheme.presheaf.map (eqToHom (β01_preimage W)).op (α01.app W r)) :=
    congrArg (Ds.toScheme.presheaf.map (eqToHom (β01_preimage W).symm).op) h5
  have hid : (eqToHom (β01_preimage W)).op ≫ (eqToHom (β01_preimage W).symm).op = 𝟙 _ :=
    Subsingleton.elim _ _
  have hcomp : Ds.toScheme.presheaf.map (eqToHom (β01_preimage W)).op ≫
      Ds.toScheme.presheaf.map (eqToHom (β01_preimage W).symm).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hid, CategoryTheory.Functor.map_id]
  exact h6.trans (ConcreteCategory.congr_hom hcomp (α01.app W r))

private lemma rho0_res {W W' : surfX.Opens} (h : W' ≤ W) (f : Γ(A2, w0 W)) :
    Ds.toScheme.presheaf.map (homOfLE ((fun _ hx => h hx))).op
      (rho0 W f) =
    rho0 W' (A2.presheaf.map (homOfLE ((fun _ hx => h hx))).op f) :=
  (ConcreteCategory.congr_hom (Ds.ι.naturality (homOfLE (fun _ hx => h hx)).op) f).symm

private lemma rho1_res {W W' : surfX.Opens} (h : W' ≤ W) (f : Γ(A2, w1 W)) :
    Ds.toScheme.presheaf.map (homOfLE ((fun _ hx => h hx))).op
      (rho1 W f) =
    rho1 W' (A2.presheaf.map (homOfLE ((fun _ hx => h hx))).op f) := by
  dsimp only [rho1, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
  have hmor : eqToHom (β01_preimage W').symm ≫
      homOfLE ((fun _ hx => h hx)) =
      homOfLE ((fun _ hx => h hx)) ≫
        eqToHom (β01_preimage W).symm := Subsingleton.elim _ _
  rw [← hmor, op_comp, Functor.map_comp, CommRingCat.comp_apply]
  congr 1
  exact (ConcreteCategory.congr_hom (β01.naturality (homOfLE (fun _ hx => h hx)).op) f).symm

private lemma rho0_bijective {W : surfX.Opens} (h : w0 W ≤ Ds) :
    Function.Bijective (rho0 W) :=
  openImmersion_app_bijective Ds.ι (w0 W) (fun y hy => ⟨⟨y, h hy⟩, rfl⟩)

private lemma rho1_bijective {W : surfX.Opens} (h : w1 W ≤ Ds) :
    Function.Bijective (rho1 W) := by
  have _ : IsOpenImmersion β01 := MorphismProperty.comp_mem _ glueTrans.hom Ds.ι inferInstance inferInstance
  have hrange : β01.opensRange = Ds := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩; exact (glueTrans.hom z).2
    · intro hy
      have hsurj : Function.Surjective glueTrans.hom.base :=
        (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso glueTrans)).surjective
      obtain ⟨z, hz⟩ := hsurj ⟨y, hy⟩
      exact ⟨z, congrArg Ds.ι hz⟩
  have hb := openImmersion_app_bijective β01 (w1 W) (by rwa [hrange])
  let eqIso := Ds.toScheme.presheaf.mapIso (eqToIso (β01_preimage W).symm).op
  exact eqIso.commRingCatIsoToRingEquiv.bijective.comp hb

private noncomputable def sUnitDsTop : (Γ(Ds.toScheme, ⊤))ˣ :=
  Units.map locToDsTop.toRingHom.toMonoidHom sUnit

private noncomputable def sUnit01 (W : surfX.Opens) : (Γ(Ds.toScheme, w01 W))ˣ :=
  Units.map (Ds.toScheme.presheaf.map (homOfLE (le_top : w01 W ≤ ⊤)).op).hom.toMonoidHom
    sUnitDsTop

private lemma sUnit01_zpow_res (k : ℤ) {W W' : surfX.Opens} (h : W' ≤ W) :
    Ds.toScheme.presheaf.map (homOfLE ((fun _ hx => h hx))).op
      (((sUnit01 W ^ k : _) : Γ(Ds.toScheme, w01 W))) =
    ((sUnit01 W' ^ k : _) : Γ(Ds.toScheme, w01 W')) := by
  let φ : Γ(Ds.toScheme, w01 W) →* Γ(Ds.toScheme, w01 W') :=
    (Ds.toScheme.presheaf.map
      (homOfLE ((fun _ hx => h hx))).op).hom.toMonoidHom
  have h1 : φ ((sUnit01 W ^ k : _) : _) = ((Units.map φ (sUnit01 W) ^ k : _) : _) :=
    congrArg Units.val (map_zpow (Units.map φ) (sUnit01 W) k)
  have hbase : Units.map φ (sUnit01 W) = sUnit01 W' := Units.ext
    (ConcreteCategory.congr_hom (Ds.toScheme.presheaf.map_comp
      (homOfLE (le_top : w01 W ≤ ⊤)).op
      (homOfLE (fun _ hx => h hx : w01 W' ≤ w01 W)).op) (sUnitDsTop : Γ(Ds.toScheme, ⊤))).symm
  rw [hbase] at h1; exact h1

private def LKSec (k : ℤ) (W : surfX.Opens) : Type :=
  { p : Γ(A2, w0 W) × Γ(A2, w1 W) //
    rho0 W p.1 = ((sUnit01 W ^ k : _) : Γ(Ds.toScheme, w01 W)) * rho1 W p.2 }

private noncomputable instance instZeroLKSec (k : ℤ) (W : surfX.Opens) : Zero (LKSec k W) :=
  ⟨⟨(0, 0), by simp⟩⟩

private noncomputable instance instAddLKSec (k : ℤ) (W : surfX.Opens) : Add (LKSec k W) :=
  ⟨fun a b => ⟨a.1 + b.1, by
    change rho0 W (a.1.1 + b.1.1) = _ * rho1 W (a.1.2 + b.1.2)
    rw [map_add, map_add, a.2, b.2, mul_add]⟩⟩

private noncomputable instance instNegLKSec (k : ℤ) (W : surfX.Opens) : Neg (LKSec k W) :=
  ⟨fun a => ⟨-a.1, by
    change rho0 W (-a.1.1) = _ * rho1 W (-a.1.2)
    rw [map_neg, map_neg, a.2, mul_neg]⟩⟩

private noncomputable instance instSubLKSec (k : ℤ) (W : surfX.Opens) : Sub (LKSec k W) :=
  ⟨fun a b => ⟨a.1 - b.1, by
    change rho0 W (a.1.1 - b.1.1) = _ * rho1 W (a.1.2 - b.1.2)
    rw [map_sub, map_sub, a.2, b.2, mul_sub]⟩⟩

private noncomputable instance instNSMulLKSec (k : ℤ) (W : surfX.Opens) : SMul ℕ (LKSec k W) :=
  ⟨fun n a => ⟨n • a.1, by
    change rho0 W (n • a.1.1) = _ * rho1 W (n • a.1.2)
    simp only [nsmul_eq_mul, map_mul, map_natCast, a.2]; ring⟩⟩

private noncomputable instance instZSMulLKSec (k : ℤ) (W : surfX.Opens) : SMul ℤ (LKSec k W) :=
  ⟨fun n a => ⟨n • a.1, by
    change rho0 W (n • a.1.1) = _ * rho1 W (n • a.1.2)
    simp only [zsmul_eq_mul, map_mul, map_intCast, a.2]; ring⟩⟩

private noncomputable instance instAddCommGroupLKSec (k : ℤ) (W : surfX.Opens) :
    AddCommGroup (LKSec k W) :=
  Function.Injective.addCommGroup Subtype.val Subtype.val_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private noncomputable instance instModuleLKSec (k : ℤ) (W : surfX.Opens) :
    Module (surfX.ringCatSheaf.obj.obj (op W)) (LKSec k W) where
  smul r a := ⟨((surfι false).app W r * a.1.1, (surfι true).app W r * a.1.2), by
    dsimp only; rw [map_mul, map_mul, rho0_surfι W r, rho1_surfι W r, a.2]
    exact mul_left_comm (α01.app W r) _ _⟩
  one_smul a := Subtype.ext <| Prod.ext
    (by change (surfι false).app W 1 * _ = _; rw [map_one, one_mul])
    (by change (surfι true).app W 1 * _ = _; rw [map_one, one_mul])
  mul_smul r s a :=
    let r' : Γ(surfX, W) := r; let s' : Γ(surfX, W) := s
    Subtype.ext <| Prod.ext
      (by change (surfι false).app W (r' * s') * _ = _; rw [map_mul, mul_assoc]; rfl)
      (by change (surfι true).app W (r' * s') * _ = _; rw [map_mul, mul_assoc]; rfl)
  smul_zero _ := Subtype.ext <| Prod.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := Subtype.ext <| Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul r s a :=
    let r' : Γ(surfX, W) := r; let s' : Γ(surfX, W) := s
    Subtype.ext <| Prod.ext
      (by change (surfι false).app W (r' + s') * _ = _; rw [map_add, add_mul]; rfl)
      (by change (surfι true).app W (r' + s') * _ = _; rw [map_add, add_mul]; rfl)
  zero_smul a := Subtype.ext <| Prod.ext
    (by change ((surfι false).app W).hom 0 * _ = 0; rw [map_zero, zero_mul])
    (by change ((surfι true).app W).hom 0 * _ = 0; rw [map_zero, zero_mul])

private noncomputable def lkResFun (k : ℤ) {W W' : surfX.Opens} (h : W' ≤ W)
    (a : LKSec k W) : LKSec k W' :=
  ⟨(A2.presheaf.map (homOfLE ((fun _ hx => h hx))).op a.1.1,
    A2.presheaf.map (homOfLE ((fun _ hx => h hx))).op a.1.2), by
    dsimp only
    have h0 := rho0_res h a.1.1
    have h1 := rho1_res h a.1.2
    rw [← h0, a.2, map_mul, sUnit01_zpow_res k h, h1]⟩

private noncomputable def lkAbPresheaf (k : ℤ) : TopCat.Presheaf AddCommGrpCat.{0} surfX where
  obj W := AddCommGrpCat.of (LKSec k (unop W))
  map f := AddCommGrpCat.ofHom
    { toFun := lkResFun k (leOfHom f.unop)
      map_zero' := Subtype.ext <| Prod.ext (map_zero _) (map_zero _)
      map_add' := fun _ _ => Subtype.ext <| Prod.ext (map_add _ _ _) (map_add _ _ _) }
  map_id W := AddCommGrpCat.ext fun (a : LKSec k (unop W)) => Subtype.ext <| Prod.ext
    (ConcreteCategory.congr_hom (A2.presheaf.map_id (op (w0 (unop W)))) a.1.1)
    (ConcreteCategory.congr_hom (A2.presheaf.map_id (op (w1 (unop W)))) a.1.2)
  map_comp {W1 W2 W3} f g := AddCommGrpCat.ext fun (a : LKSec k (unop W1)) =>
    Subtype.ext <| Prod.ext
      (ConcreteCategory.congr_hom (A2.presheaf.map_comp
        (homOfLE (fun _ hx => leOfHom f.unop hx : w0 (unop W2) ≤ w0 (unop W1))).op
        (homOfLE (fun _ hx => leOfHom g.unop hx : w0 (unop W3) ≤ w0 (unop W2))).op) a.1.1)
      (ConcreteCategory.congr_hom (A2.presheaf.map_comp
        (homOfLE (fun _ hx => leOfHom f.unop hx : w1 (unop W2) ≤ w1 (unop W1))).op
        (homOfLE (fun _ hx => leOfHom g.unop hx : w1 (unop W3) ≤ w1 (unop W2))).op) a.1.2)

private noncomputable instance instModuleLKSecRing (k : ℤ) (W : (surfX.Opens)ᵒᵖ) :
    Module (surfX.ringCatSheaf.obj.obj W) (LKSec k (unop W)) :=
  instModuleLKSec k (unop W)

private noncomputable def lkMapHom (k : ℤ) {W W' : (surfX.Opens)ᵒᵖ} (f : W ⟶ W') :
    LKSec k (unop W) →ₛₗ[(surfX.ringCatSheaf.obj.map f).hom] LKSec k (unop W') where
  toFun a := lkResFun k (leOfHom f.unop) a
  map_add' a b := Subtype.ext <| Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' r a := Subtype.ext <| Prod.ext
    (by
      change A2.presheaf.map _ (((surfι false).app (unop W)).hom r * a.1.1) =
        ((surfι false).app (unop W')).hom (surfX.presheaf.map f r) * A2.presheaf.map _ a.1.1
      rw [map_mul]; congr 1
      exact (ConcreteCategory.congr_hom ((surfι false).naturality f) r).symm)
    (by
      change A2.presheaf.map _ (((surfι true).app (unop W)).hom r * a.1.2) =
        ((surfι true).app (unop W')).hom (surfX.presheaf.map f r) * A2.presheaf.map _ a.1.2
      rw [map_mul]; congr 1
      exact (ConcreteCategory.congr_hom ((surfι true).naturality f) r).symm)

private noncomputable def lkPresheaf (k : ℤ) : PresheafOfModules surfX.ringCatSheaf.obj :=
  letI : ∀ X : (surfX.Opens)ᵒᵖ, Module (surfX.ringCatSheaf.obj.obj X) ((lkAbPresheaf k).obj X) :=
    fun X => instModuleLKSec k (unop X)
  PresheafOfModules.ofPresheaf (lkAbPresheaf k)
    (fun _ _ f r a => (lkMapHom k f).map_smul' r a)

private lemma lkAbPresheaf_isSheaf (k : ℤ) : TopCat.Presheaf.IsSheaf (lkAbPresheaf k) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι V sf hcompat
  let V0 : ι → A2.Opens := fun i => w0 (V i)
  let V1 : ι → A2.Opens := fun i => w1 (V i)
  have hsup0 : w0 (⨆ i, V i) = ⨆ i, V0 i := by ext y; simp [V0]
  have hsup1 : w1 (⨆ i, V i) = ⨆ i, V1 i := by ext y; simp [V1]
  have hc0 : TopCat.Presheaf.IsCompatible A2.presheaf V0
      (fun i => (show LKSec k (V i) from sf i).1.1) := fun i j =>
    congrArg (fun x : LKSec k (V i ⊓ V j) => x.1.1) (hcompat i j)
  have hc1 : TopCat.Presheaf.IsCompatible A2.presheaf V1
      (fun i => (show LKSec k (V i) from sf i).1.2) := fun i j =>
    congrArg (fun x : LKSec k (V i ⊓ V j) => x.1.2) (hcompat i j)
  obtain ⟨g0', hg0', huniq0⟩ := A2.sheaf.existsUnique_gluing V0 _ hc0
  obtain ⟨g1', hg1', huniq1⟩ := A2.sheaf.existsUnique_gluing V1 _ hc1
  let g0 : Γ(A2, w0 (⨆ i, V i)) := A2.presheaf.map (eqToHom hsup0).op g0'
  let g1 : Γ(A2, w1 (⨆ i, V i)) := A2.presheaf.map (eqToHom hsup1).op g1'
  have hg0 : ∀ i, A2.presheaf.map (homOfLE (fun _ hx => le_iSup V i hx)).op g0 =
      (show LKSec k (V i) from sf i).1.1 := fun i =>
    (ConcreteCategory.congr_hom (A2.presheaf.map_comp _ _) g0').symm.trans (hg0' i)
  have hg1 : ∀ i, A2.presheaf.map (homOfLE (fun _ hx => le_iSup V i hx)).op g1 =
      (show LKSec k (V i) from sf i).1.2 := fun i =>
    (ConcreteCategory.congr_hom (A2.presheaf.map_comp _ _) g1').symm.trans (hg1' i)
  have hgl : rho0 (⨆ i, V i) g0 =
      ((sUnit01 (⨆ i, V i) ^ k : _) : _) * rho1 (⨆ i, V i) g1 := by
    let V01 : ι → Ds.toScheme.Opens := fun i => w01 (V i)
    have hsup01 : ⨆ i, V01 i = w01 (⨆ i, V i) := by ext z; simp [V01]
    let lhs := Ds.toScheme.presheaf.map (eqToHom hsup01).op (rho0 (⨆ i, V i) g0)
    let rhs := Ds.toScheme.presheaf.map (eqToHom hsup01).op
      (((sUnit01 (⨆ i, V i) ^ k : _) : _) * rho1 (⨆ i, V i) g1)
    have heq : lhs = rhs := TopCat.Sheaf.eq_of_locally_eq Ds.toScheme.sheaf V01 lhs rhs fun i => by
      have hm : ∀ z, Ds.toScheme.presheaf.map (Opens.leSupr V01 i).op
          (Ds.toScheme.presheaf.map (eqToHom hsup01).op z) =
          Ds.toScheme.presheaf.map (homOfLE (fun _ hx => le_iSup V i hx)).op z := fun z =>
        (ConcreteCategory.congr_hom (Ds.toScheme.presheaf.map_comp _ _) z).symm
      change Ds.toScheme.presheaf.map (Opens.leSupr V01 i).op lhs =
        Ds.toScheme.presheaf.map (Opens.leSupr V01 i).op rhs
      rw [hm, hm, rho0_res (le_iSup V i), map_mul, sUnit01_zpow_res k (le_iSup V i),
        rho1_res (le_iSup V i), hg0 i, hg1 i, (show LKSec k (V i) from sf i).2]
    have hback := congrArg (Ds.toScheme.presheaf.map (eqToHom hsup01.symm).op) heq
    have hid : (eqToHom hsup01).op ≫ (eqToHom hsup01.symm).op = 𝟙 _ := Subsingleton.elim _ _
    have hcan : ∀ z, Ds.toScheme.presheaf.map (eqToHom hsup01.symm).op
        (Ds.toScheme.presheaf.map (eqToHom hsup01).op z) = z := fun z => by
      rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, hid]
      exact ConcreteCategory.congr_hom (Ds.toScheme.presheaf.map_id _) z
    exact (hcan _).symm.trans (hback.trans (hcan _))
  refine ⟨(⟨(g0, g1), hgl⟩ : LKSec k (⨆ i, V i)),
    fun i => Subtype.ext (Prod.ext (hg0 i) (hg1 i)), fun (y : LKSec k (⨆ i, V i)) hy => ?_⟩
  have hy0 : A2.presheaf.map (eqToHom hsup0.symm).op y.1.1 = g0' := huniq0 _ fun i =>
    (ConcreteCategory.congr_hom (A2.presheaf.map_comp _ _) y.1.1).symm.trans
      (congrArg (fun x : LKSec k (V i) => x.1.1) (hy i))
  have hy1 : A2.presheaf.map (eqToHom hsup1.symm).op y.1.2 = g1' := huniq1 _ fun i =>
    (ConcreteCategory.congr_hom (A2.presheaf.map_comp _ _) y.1.2).symm.trans
      (congrArg (fun x : LKSec k (V i) => x.1.2) (hy i))
  have hid0 : (eqToHom hsup0.symm).op ≫ (eqToHom hsup0).op = 𝟙 _ := Subsingleton.elim _ _
  have hid1 : (eqToHom hsup1.symm).op ≫ (eqToHom hsup1).op = 𝟙 _ := Subsingleton.elim _ _
  refine Subtype.ext (Prod.ext ?_ ?_)
  · dsimp only [g0]; rw [← hy0, ← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, hid0]
    exact ConcreteCategory.congr_hom (A2.presheaf.map_id _) y.1.1
  · dsimp only [g1]; rw [← hy1, ← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, hid1]
    exact ConcreteCategory.congr_hom (A2.presheaf.map_id _) y.1.2

private noncomputable def lineBundleK (k : ℤ) : surfX.Modules where
  val := lkPresheaf k
  isSheaf := lkAbPresheaf_isSheaf k

private def lkGet {k : ℤ} {W : surfX.Opens}
    (x : (lineBundleK k).val.obj (op W)) : LKSec k W := x

private def lkMk {k : ℤ} {W : surfX.Opens} (x : LKSec k W) :
    (lineBundleK k).val.obj (op W) := x

private lemma lk_ext {k : ℤ} {W : surfX.Opens}
    {a b : (lineBundleK k).val.obj (op W)}
    (h1 : (lkGet a).1.1 = (lkGet b).1.1) (h2 : (lkGet a).1.2 = (lkGet b).1.2) :
    a = b := Subtype.ext (Prod.ext h1 h2)

private lemma lkGet_secSmul_fst (k : ℤ) (W : surfX.Opens) (r : Γ(surfX, W))
    (m : (lineBundleK k).val.obj (op W)) :
    (lkGet (secSmul (lineBundleK k) W r m)).1.1 = (surfι false).app W r * (lkGet m).1.1 := rfl

private lemma lkGet_secSmul_snd (k : ℤ) (W : surfX.Opens) (r : Γ(surfX, W))
    (m : (lineBundleK k).val.obj (op W)) :
    (lkGet (secSmul (lineBundleK k) W r m)).1.2 = (surfι true).app W r * (lkGet m).1.2 := rfl

private lemma lkGet_res_fst (k : ℤ) {W W' : surfX.Opens} (h : W' ≤ W)
    (m : (lineBundleK k).val.obj (op W)) :
    (lkGet ((lineBundleK k).val.map (homOfLE h).op m)).1.1 =
      A2.presheaf.map (homOfLE (fun _ hx => h hx)).op (lkGet m).1.1 := rfl

private lemma lkGet_res_snd (k : ℤ) {W W' : surfX.Opens} (h : W' ≤ W)
    (m : (lineBundleK k).val.obj (op W)) :
    (lkGet ((lineBundleK k).val.map (homOfLE h).op m)).1.2 =
      A2.presheaf.map (homOfLE (fun _ hx => h hx)).op (lkGet m).1.2 := rfl

-- Local frames of lineBundleK k on chartOpen false and chartOpen true:
private noncomputable def sUnitDsA2 : (Γ(A2, Ds))ˣ :=
  Units.map dsRingEquivPair.1.toRingHom.toMonoidHom sUnit

private lemma ds_app_sUnitDsA2 (k : ℤ) (V : A2.Opens) (hV : V ≤ Ds) :
    Ds.ι.app V (A2.presheaf.map (homOfLE hV).op ((sUnitDsA2 ^ k : _) : Γ(A2, Ds))) =
      Ds.toScheme.presheaf.map (homOfLE (le_top : Ds.ι ⁻¹ᵁ V ≤ ⊤)).op
        ((sUnitDsTop ^ k : _) : Γ(Ds.toScheme, ⊤)) := by
  have h1 : Ds.ι.app Ds ((sUnitDsA2 ^ k : _) : Γ(A2, Ds)) =
      Ds.toScheme.presheaf.map (homOfLE (le_top : Ds.ι ⁻¹ᵁ Ds ≤ ⊤)).op
        ((sUnitDsTop ^ k : _) : Γ(Ds.toScheme, ⊤)) := by
    have hbase : Ds.ι.app Ds (sUnitDsA2 : Γ(A2, Ds)) =
        Ds.toScheme.presheaf.map (homOfLE (le_top : Ds.ι ⁻¹ᵁ Ds ≤ ⊤)).op
          (sUnitDsTop : Γ(Ds.toScheme, ⊤)) := by
      exact ConcreteCategory.congr_hom Ds.ι_app_self (dsRingEquivPair.1 sUnit)
    let φ1 := (Ds.ι.app Ds).hom.toMonoidHom
    let φ2 := (Ds.toScheme.presheaf.map (homOfLE (le_top : Ds.ι ⁻¹ᵁ Ds ≤ ⊤)).op).hom.toMonoidHom
    have hu : Units.map φ1 sUnitDsA2 = Units.map φ2 sUnitDsTop := Units.ext hbase
    have e1 : φ1 ((sUnitDsA2 ^ k : _) : _) = ((Units.map φ1 sUnitDsA2 ^ k : _) : _) :=
      congrArg Units.val (map_zpow (Units.map φ1) sUnitDsA2 k)
    have e2 : φ2 ((sUnitDsTop ^ k : _) : _) = ((Units.map φ2 sUnitDsTop ^ k : _) : _) :=
      congrArg Units.val (map_zpow (Units.map φ2) sUnitDsTop k)
    rw [hu] at e1; exact e1.trans e2.symm
  have hnat : Ds.ι.app V (A2.presheaf.map (homOfLE hV).op ((sUnitDsA2 ^ k : _) : Γ(A2, Ds))) =
      Ds.toScheme.presheaf.map (homOfLE (fun _ hx => hV hx)).op
        (Ds.ι.app Ds ((sUnitDsA2 ^ k : _) : Γ(A2, Ds))) :=
    ConcreteCategory.congr_hom (Ds.ι.naturality (homOfLE hV).op) _
  rw [hnat, h1, ← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]; rfl

private lemma glueTrans_sUnitDsTop (k : ℤ) :
    glueTrans.hom.appTop ((sUnitDsTop ^ k : _) : Γ(Ds.toScheme, ⊤)) =
      ((sUnitDsTop ^ (-k) : _) : Γ(Ds.toScheme, ⊤)) := by
  have hl : ∀ m : ℤ, ((sUnitDsTop ^ m : _) : Γ(Ds.toScheme, ⊤)) =
      locToDsTop ((sUnit ^ m : LocSˣ) : LocS) := fun m =>
    (congrArg Units.val (map_zpow (Units.map locToDsTop.toRingHom.toMonoidHom) sUnit m)).symm
  rw [hl k, hl (-k), glueTrans_appTop, swapRingHom_zpow_sUnit]

private lemma rho1_sUnitDsA2 (k : ℤ) (W : surfX.Opens) (hW : w1 W ≤ Ds) :
    rho1 W (A2.presheaf.map (homOfLE hW).op ((sUnitDsA2 ^ k : _) : Γ(A2, Ds))) =
      ((sUnit01 W ^ (-k) : _) : Γ(Ds.toScheme, w01 W)) := by
  have hstep : β01.app (w1 W) (A2.presheaf.map (homOfLE hW).op ((sUnitDsA2 ^ k : _) : _)) =
      Ds.toScheme.presheaf.map (homOfLE (le_top : β01 ⁻¹ᵁ w1 W ≤ ⊤)).op
        ((sUnitDsTop ^ (-k) : _) : Γ(Ds.toScheme, ⊤)) := by
    have hca : β01.app (w1 W) (A2.presheaf.map (homOfLE hW).op ((sUnitDsA2 ^ k : _) : _)) =
        glueTrans.hom.app (Ds.ι ⁻¹ᵁ w1 W)
          (Ds.ι.app (w1 W) (A2.presheaf.map (homOfLE hW).op ((sUnitDsA2 ^ k : _) : _))) := rfl
    rw [hca, ds_app_sUnitDsA2 k (w1 W) hW]
    refine (ConcreteCategory.congr_hom
      (glueTrans.hom.naturality (homOfLE (le_top : Ds.ι ⁻¹ᵁ w1 W ≤ ⊤)).op)
      ((sUnitDsTop ^ k : _) : Γ(Ds.toScheme, ⊤))).trans ?_
    exact congrArg (Ds.toScheme.presheaf.map (homOfLE (le_top : β01 ⁻¹ᵁ w1 W ≤ ⊤)).op)
      (glueTrans_sUnitDsTop k)
  have h0 : rho1 W (A2.presheaf.map (homOfLE hW).op ((sUnitDsA2 ^ k : _) : _)) =
      Ds.toScheme.presheaf.map (eqToHom (β01_preimage W).symm).op
        (β01.app (w1 W) (A2.presheaf.map (homOfLE hW).op ((sUnitDsA2 ^ k : _) : _))) := rfl
  have hs : ((sUnit01 W ^ (-k) : _) : Γ(Ds.toScheme, w01 W)) =
      Ds.toScheme.presheaf.map (homOfLE (le_top : w01 W ≤ ⊤)).op
        ((sUnitDsTop ^ (-k) : _) : Γ(Ds.toScheme, ⊤)) :=
    (congrArg Units.val (map_zpow
      (Units.map (Ds.toScheme.presheaf.map (homOfLE (le_top : w01 W ≤ ⊤)).op).hom.toMonoidHom)
      sUnitDsTop (-k))).symm
  rw [h0, hstep, hs]
  exact (ConcreteCategory.congr_hom (Ds.toScheme.presheaf.map_comp
    (homOfLE (le_top : β01 ⁻¹ᵁ w1 W ≤ ⊤)).op (eqToHom (β01_preimage W).symm).op) _).symm

private noncomputable def frameFalse (k : ℤ) :
    (lineBundleK k).val.obj (op (chartOpen false)) :=
  lkMk ⟨(1, A2.presheaf.map (homOfLE (le_of_eq preimage_chartOpen_tf)).op
        ((sUnitDsA2 ^ k : _) : Γ(A2, Ds))), by
    dsimp only
    rw [map_one, rho1_sUnitDsA2 k (chartOpen false) (le_of_eq preimage_chartOpen_tf),
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]⟩

private noncomputable def frameTrue (k : ℤ) :
    (lineBundleK k).val.obj (op (chartOpen true)) :=
  lkMk ⟨(A2.presheaf.map (homOfLE (le_of_eq preimage_chartOpen_ft)).op
      ((sUnitDsA2 ^ k : _) : Γ(A2, Ds)), 1), by
    dsimp only
    rw [map_one, mul_one]
    refine (ds_app_sUnitDsA2 k (w0 (chartOpen true)) (le_of_eq preimage_chartOpen_ft)).trans ?_
    exact congrArg Units.val (map_zpow
      (Units.map (Ds.toScheme.presheaf.map (homOfLE (le_top : w01 _ ≤ ⊤)).op).hom.toMonoidHom)
      sUnitDsTop k)⟩

private lemma isLocalFrame_false (k : ℤ) :
    IsLocalFrame (lineBundleK k) (chartOpen false) (frameFalse k) := by
  intro V hV
  have hbij := openImmersion_app_bijective (surfι false) V hV
  have hw1 : w1 V ≤ Ds :=
    preimage_chartOpen_tf ▸ (fun _ hx => hV hx)
  have hrho1 := (rho1_bijective hw1).1
  refine ⟨fun r1 r2 hr => ?_, fun p => ?_⟩
  · have h1 : (surfι false).app V r1 *
        A2.presheaf.map (homOfLE (fun _ hx => hV hx)).op 1 =
        (surfι false).app V r2 *
        A2.presheaf.map (homOfLE (fun _ hx => hV hx)).op 1 :=
      congrArg (fun x => (lkGet x).1.1) hr
    rw [map_one, mul_one, mul_one] at h1
    exact hbij.1 h1
  · obtain ⟨r, hr⟩ := hbij.2 (lkGet p).1.1
    let lhs : (lineBundleK k).val.obj (op V) := secSmul (lineBundleK k) V r
      ((lineBundleK k).val.map (homOfLE hV).op (frameFalse k))
    have hfst : (lkGet lhs).1.1 = (lkGet p).1.1 := by
      change (surfι false).app V r * A2.presheaf.map _ 1 = _
      rw [map_one, mul_one, hr]
    refine ⟨r, lk_ext hfst ?_⟩
    apply hrho1; apply (sUnit01 V ^ k).mul_right_inj.mp
    rw [← (lkGet lhs).2, ← (lkGet p).2, hfst]

private lemma isLocalFrame_true (k : ℤ) :
    IsLocalFrame (lineBundleK k) (chartOpen true) (frameTrue k) := by
  intro V hV
  have hbij := openImmersion_app_bijective (surfι true) V hV
  have hw0 : w0 V ≤ Ds :=
    preimage_chartOpen_ft ▸ (fun _ hx => hV hx)
  have hrho0 := (rho0_bijective hw0).1
  refine ⟨fun r1 r2 hr => ?_, fun p => ?_⟩
  · have h2 : (surfι true).app V r1 *
        A2.presheaf.map (homOfLE (fun _ hx => hV hx)).op 1 =
        (surfι true).app V r2 *
        A2.presheaf.map (homOfLE (fun _ hx => hV hx)).op 1 :=
      congrArg (fun x => (lkGet x).1.2) hr
    rw [map_one, mul_one, mul_one] at h2
    exact hbij.1 h2
  · obtain ⟨r, hr⟩ := hbij.2 (lkGet p).1.2
    let lhs : (lineBundleK k).val.obj (op V) := secSmul (lineBundleK k) V r
      ((lineBundleK k).val.map (homOfLE hV).op (frameTrue k))
    have hsnd : (lkGet lhs).1.2 = (lkGet p).1.2 := by
      change (surfι true).app V r * A2.presheaf.map _ 1 = _
      rw [map_one, mul_one, hr]
    refine ⟨r, lk_ext ?_ hsnd⟩
    apply hrho0
    rw [(lkGet lhs).2, (lkGet p).2, hsnd]

private lemma surfL_isLineBundle : IsLineBundle (lineBundleK 1) := fun x =>
  (chartOpen_cover x).elim
    (fun hx => ⟨chartOpen false, frameFalse 1, hx, isLocalFrame_false 1⟩)
    (fun hx => ⟨chartOpen true, frameTrue 1, hx, isLocalFrame_true 1⟩)

private noncomputable def frameBool (k : ℤ) : (b : Bool) →
    (lineBundleK k).val.obj (op (chartOpen b))
  | false => frameFalse k
  | true => frameTrue k

private lemma isLocalFrame_bool (k : ℤ) (b : Bool) :
    IsLocalFrame (lineBundleK k) (chartOpen b) (frameBool k b) := by
  cases b
  · exact isLocalFrame_false k
  · exact isLocalFrame_true k

private noncomputable def transUnit01 :
    (Γ(surfX, chartOpen false ⊓ chartOpen true))ˣ := by
  let U01 := chartOpen false ⊓ chartOpen true
  let e := RingEquiv.ofBijective ((surfι false).app U01).hom
    (openImmersion_app_bijective (surfι false) U01 inf_le_left)
  have hw0 : w0 U01 ≤ Ds :=
    preimage_chartOpen_ft ▸ (fun _ hx => (inf_le_right : U01 ≤ _) hx)
  exact Units.map e.symm.toRingHom.toMonoidHom
    (Units.map (A2.presheaf.map (homOfLE hw0).op).hom.toMonoidHom sUnitDsA2)

private lemma frameBool_trans_ft (k : ℤ) :
    let U01 := chartOpen false ⊓ chartOpen true
    (lineBundleK k).val.map (homOfLE (inf_le_right : U01 ≤ _)).op (frameTrue k) =
      secSmul (lineBundleK k) U01 ((transUnit01 ^ k : _) : Γ(surfX, U01))
        ((lineBundleK k).val.map (homOfLE (inf_le_left : U01 ≤ _)).op (frameFalse k)) := by
  intro U01
  let e := RingEquiv.ofBijective ((surfι false).app U01).hom
    (openImmersion_app_bijective (surfι false) U01 inf_le_left)
  have hw0 : w0 U01 ≤ Ds :=
    preimage_chartOpen_ft ▸ (fun _ hx => (inf_le_right : U01 ≤ _) hx)
  have happ : (surfι false).app U01 ((transUnit01 ^ k : _) : Γ(surfX, U01)) =
      A2.presheaf.map (homOfLE hw0).op ((sUnitDsA2 ^ k : _) : Γ(A2, Ds)) := by
    have h1 : (surfι false).app U01 (transUnit01 : Γ(surfX, U01)) =
        A2.presheaf.map (homOfLE hw0).op (sUnitDsA2 : Γ(A2, Ds)) :=
      e.apply_symm_apply _
    let φ1 := ((surfι false).app U01).hom.toMonoidHom
    let φ2 := (A2.presheaf.map (homOfLE hw0).op).hom.toMonoidHom
    have hu : Units.map φ1 transUnit01 = Units.map φ2 sUnitDsA2 := Units.ext h1
    have e1 : φ1 ((transUnit01 ^ k : _) : _) = ((Units.map φ1 transUnit01 ^ k : _) : _) :=
      congrArg Units.val (map_zpow (Units.map φ1) transUnit01 k)
    have e2 : φ2 ((sUnitDsA2 ^ k : _) : _) = ((Units.map φ2 sUnitDsA2 ^ k : _) : _) :=
      congrArg Units.val (map_zpow (Units.map φ2) sUnitDsA2 k)
    rw [hu] at e1; exact e1.trans e2.symm
  have hfst : (lkGet ((lineBundleK k).val.map (homOfLE (inf_le_right : U01 ≤ _)).op (frameTrue k))).1.1 =
      (lkGet (secSmul (lineBundleK k) U01 ((transUnit01 ^ k : _) : Γ(surfX, U01))
        ((lineBundleK k).val.map (homOfLE (inf_le_left : U01 ≤ _)).op (frameFalse k)))).1.1 := by
    change A2.presheaf.map _ (A2.presheaf.map _ _) =
      (surfι false).app U01 ((transUnit01 ^ k : _) : Γ(surfX, U01)) * A2.presheaf.map _ 1
    rw [map_one, mul_one, happ]; exact (ConcreteCategory.congr_hom
      (A2.presheaf.map_comp (homOfLE (le_of_eq preimage_chartOpen_ft)).op
        (homOfLE (fun _ hx => (inf_le_right : U01 ≤ _) hx)).op)
      ((sUnitDsA2 ^ k : _) : Γ(A2, Ds))).symm
  refine lk_ext hfst ?_
  have hw1 : w1 U01 ≤ Ds :=
    preimage_chartOpen_tf ▸ (fun _ hx => (inf_le_left : U01 ≤ _) hx)
  apply (rho1_bijective hw1).1
  apply (sUnit01 U01 ^ k).mul_right_inj.mp
  rw [← (lkGet ((lineBundleK k).val.map (homOfLE (inf_le_right : U01 ≤ _)).op (frameTrue k))).2,
    ← (lkGet (secSmul (lineBundleK k) U01 ((transUnit01 ^ k : _) : Γ(surfX, U01))
        ((lineBundleK k).val.map (homOfLE (inf_le_left : U01 ≤ _)).op (frameFalse k)))).2, hfst]

private noncomputable def transUnitBool : (a b : Bool) →
    (Γ(surfX, chartOpen a ⊓ chartOpen b))ˣ
  | false, false => 1
  | true, true => 1
  | false, true => transUnit01
  | true, false =>
      Units.map (surfX.presheaf.map (eqToHom
        (inf_comm _ _ : chartOpen true ⊓ chartOpen false =
          chartOpen false ⊓ chartOpen true)).op).hom.toMonoidHom transUnit01⁻¹

private lemma frameBool_trans (k : ℤ) (a b : Bool) :
    (lineBundleK k).val.map (homOfLE (inf_le_right : chartOpen a ⊓ chartOpen b ≤ _)).op
      (frameBool k b) =
      secSmul (lineBundleK k) (chartOpen a ⊓ chartOpen b)
        ((transUnitBool a b ^ k : _) : Γ(surfX, chartOpen a ⊓ chartOpen b))
        ((lineBundleK k).val.map (homOfLE (inf_le_left : chartOpen a ⊓ chartOpen b ≤ _)).op
          (frameBool k a)) := by
  have smul_one_sec : ∀ (U : surfX.Opens) (m : (lineBundleK k).val.obj (op U)),
      secSmul (lineBundleK k) U 1 m = m := fun U m =>
    lk_ext (by rw [lkGet_secSmul_fst, map_one, one_mul])
      (by rw [lkGet_secSmul_snd, map_one, one_mul])
  have smul_mul_sec : ∀ (U : surfX.Opens) (r s : Γ(surfX, U))
      (m : (lineBundleK k).val.obj (op U)),
      secSmul (lineBundleK k) U r (secSmul (lineBundleK k) U s m) =
        secSmul (lineBundleK k) U (r * s) m := fun U r s m =>
    lk_ext (by simp only [lkGet_secSmul_fst, map_mul, mul_assoc])
      (by simp only [lkGet_secSmul_snd, map_mul, mul_assoc])
  have h1pow : ∀ (U : surfX.Opens), (((1 : (Γ(surfX, U))ˣ) ^ k : _) : Γ(surfX, U)) = 1 :=
    fun U => by rw [one_zpow, Units.val_one]
  cases a <;> cases b
  · dsimp only [frameBool, transUnitBool]; rw [h1pow]; exact (smul_one_sec _ _).symm
  · exact frameBool_trans_ft k
  · dsimp only [frameBool, transUnitBool]
    have hft := congrArg ((lineBundleK k).val.map (eqToHom
      (inf_comm _ _ : chartOpen true ⊓ chartOpen false = chartOpen false ⊓ chartOpen true)).op)
      (frameBool_trans_ft k)
    let hc : chartOpen true ⊓ chartOpen false = chartOpen false ⊓ chartOpen true := inf_comm _ _
    have hcomp_eq : ∀ {O1 O2 O3 : surfX.Opens} (f : O1 ⟶ O2) (g : O2 ⟶ O3)
        (x : (lineBundleK k).val.obj (op O3)),
        (lineBundleK k).val.map f.op ((lineBundleK k).val.map g.op x) =
          (lineBundleK k).val.map (f ≫ g).op x :=
      fun f g x => (ConcreteCategory.congr_hom
        ((lineBundleK k).val.presheaf.map_comp g.op f.op) x).symm
    have hft' : (lineBundleK k).val.map
        (homOfLE (inf_le_left : chartOpen true ⊓ chartOpen false ≤ _)).op (frameTrue k) =
        secSmul (lineBundleK k) (chartOpen true ⊓ chartOpen false)
          (surfX.presheaf.map (eqToHom hc).op ((transUnit01 ^ k : _) : _))
          ((lineBundleK k).val.map
            (homOfLE (inf_le_right : chartOpen true ⊓ chartOpen false ≤ _)).op (frameFalse k)) :=
      (hcomp_eq (eqToHom hc) (homOfLE inf_le_right) (frameTrue k)).symm.trans
        (hft.trans ((PresheafOfModules.map_smul (lineBundleK k).val (eqToHom hc).op
          ((transUnit01 ^ k : _) : Γ(surfX, chartOpen false ⊓ chartOpen true))
          ((lineBundleK k).val.map (homOfLE inf_le_left).op (frameFalse k))).trans
            (congrArg (secSmul (lineBundleK k) _ _)
              (hcomp_eq (eqToHom hc) (homOfLE inf_le_left) (frameFalse k)))))
    let U10 := chartOpen true ⊓ chartOpen false
    let φ := (surfX.presheaf.map (eqToHom hc).op).hom.toMonoidHom
    have hunit_cancel : ∀ {R S : Type} [CommRing R] [CommRing S] (ψ : R →* S)
        (w : Rˣ) (m : ℤ),
        ((Units.map ψ w⁻¹ ^ m : Sˣ) : S) * ψ ((w ^ m : Rˣ) : R) = 1 := fun ψ w m => by
      have hw : Units.map ψ w⁻¹ ^ m * Units.map ψ (w ^ m) = 1 := by
        rw [← map_zpow, ← map_mul, inv_zpow, inv_mul_cancel, map_one]
      exact congrArg Units.val hw
    have hprod : ((Units.map φ transUnit01⁻¹ ^ k : (Γ(surfX, U10))ˣ) : Γ(surfX, U10)) *
        surfX.presheaf.map (eqToHom hc).op ((transUnit01 ^ k : _) : _) = 1 :=
      hunit_cancel φ transUnit01 k
    let r1 : Γ(surfX, U10) := ((Units.map φ transUnit01⁻¹ ^ k : _) : Γ(surfX, U10))
    let r2 : Γ(surfX, U10) := surfX.presheaf.map (eqToHom hc).op ((transUnit01 ^ k : _) : _)
    let e0 : (lineBundleK k).val.obj (op U10) :=
      (lineBundleK k).val.map (homOfLE (inf_le_right : U10 ≤ _)).op (frameFalse k)
    have hmul : secSmul (lineBundleK k) U10 r1 (secSmul (lineBundleK k) U10 r2 e0) = e0 :=
      (smul_mul_sec U10 r1 r2 e0).trans
        ((congrArg (fun r => secSmul (lineBundleK k) U10 r e0) hprod).trans (smul_one_sec U10 e0))
    exact hmul.symm.trans (congrArg (secSmul (lineBundleK k) U10 r1) hft').symm
  · dsimp only [frameBool, transUnitBool]; rw [h1pow]; exact (smul_one_sec _ _).symm

private lemma surfL_isTensorPower (k : ℤ) :
    IsTensorPower (lineBundleK 1) k (lineBundleK k) :=
  ⟨Bool, chartOpen, frameBool 1, frameBool k,
   fun x => (chartOpen_cover x).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩),
   fun b => ⟨isLocalFrame_bool 1 b, isLocalFrame_bool k b⟩,
   fun a b => ⟨transUnitBool a b,
     by simpa only [zpow_one] using frameBool_trans 1 a b,
     frameBool_trans k a b⟩⟩

-- Global sections characterization & basis of H^0(surfX, lineBundleK k):
private lemma global_compat_iff (k : ℤ) (p0 p1 : Poly2) :
    rho0 ⊤ (eTopA2 p0) = ((sUnit01 ⊤ ^ k : _) : Γ(Ds.toScheme, w01 ⊤)) * rho1 ⊤ (eTopA2 p1) ↔
      algebraMap Poly2 LocS p0 = ((sUnit ^ k : LocSˣ) : LocS) * swapBaseHom p1 := by
  have hr0 : rho0 ⊤ (eTopA2 p0) = locToDsTop (algebraMap Poly2 LocS p0) :=
    (locToDsTop_map p0).symm
  have hr1 : rho1 ⊤ (eTopA2 p1) = locToDsTop (swapBaseHom p1) := by
    change Ds.toScheme.presheaf.map (eqToHom _).op
      (glueTrans.hom.appTop (Ds.ι.appTop (eTopA2 p1))) = _
    have hds : Ds.ι.appTop (eTopA2 p1) = locToDsTop (algebraMap Poly2 LocS p1) :=
      (locToDsTop_map p1).symm
    have hid : ∀ x, Ds.toScheme.presheaf.map (eqToHom (β01_preimage ⊤).symm).op x = x := fun x => by
      have hm : (eqToHom (β01_preimage ⊤).symm).op = 𝟙 _ := Subsingleton.elim _ _
      exact (congrArg (fun m => Ds.toScheme.presheaf.map m x) hm).trans
        (ConcreteCategory.congr_hom (Ds.toScheme.presheaf.map_id _) x)
    refine (hid _).trans ?_
    rw [hds, glueTrans_appTop, swapRingHom_map]
  have hu : ((sUnit01 ⊤ ^ k : _) : Γ(Ds.toScheme, w01 ⊤)) =
      locToDsTop ((sUnit ^ k : LocSˣ) : LocS) := by
    have h1 : (sUnit01 ⊤ : Γ(Ds.toScheme, w01 ⊤)) = locToDsTop (sUnit : LocS) := by
      change Ds.toScheme.presheaf.map (homOfLE le_top).op (locToDsTop sUnit) = _
      have hmor : (homOfLE (le_top : w01 ⊤ ≤ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
      rw [hmor]; exact ConcreteCategory.congr_hom (Ds.toScheme.presheaf.map_id _) _
    let φ := locToDsTop.toRingHom.toMonoidHom
    have hu' : sUnit01 ⊤ = Units.map φ sUnit := Units.ext h1
    rw [hu']; exact (congrArg Units.val (map_zpow (Units.map φ) sUnit k)).symm
  have hmul : locToDsTop ((sUnit ^ k : LocSˣ) : LocS) * locToDsTop (swapBaseHom p1) =
      locToDsTop (((sUnit ^ k : LocSˣ) : LocS) * swapBaseHom p1) := (map_mul locToDsTop _ _).symm
  rw [hr0, hr1, hu]
  exact ⟨fun h => locToDsTop.injective (h.trans hmul),
    fun h => (congrArg locToDsTop h).trans hmul.symm⟩

private noncomputable def flipExp (n : ℕ) (e : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (n - (e 0 + 2 * e 1)) + Finsupp.single 1 (e 1)

private noncomputable def flipPoly (n : ℕ) (p : Poly2) : Poly2 :=
  ∑ e ∈ p.support, MvPolynomial.monomial (flipExp n e) (MvPolynomial.coeff e p)

private lemma monomial_eq_s_t (e : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial e c = MvPolynomial.C c * sCoord ^ e 0 * tCoord ^ e 1 := by
  have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
    apply Finsupp.ext; intro i; fin_cases i <;> simp
  conv_lhs => rw [he]
  simp [sCoord, tCoord, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    MvPolynomial.C_mul_monomial]

private lemma swapBase_flipPoly (n : ℕ) (p : Poly2)
    (hp : ∀ e ∈ p.support, e 0 + 2 * e 1 ≤ n) :
    ((sUnit ^ (n : ℤ) : LocSˣ) : LocS) * swapBaseHom (flipPoly n p) =
      algebraMap Poly2 LocS p := by
  conv_rhs => rw [p.as_sum]
  simp only [flipPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hle := hp e he
  have hfe0 : flipExp n e 0 = n - (e 0 + 2 * e 1) := by simp [flipExp]
  have hfe1 : flipExp n e 1 = e 1 := by simp [flipExp]
  have hm1 : MvPolynomial.monomial (flipExp n e) (MvPolynomial.coeff e p) =
      MvPolynomial.C (MvPolynomial.coeff e p) * sCoord ^ (n - (e 0 + 2 * e 1)) *
        tCoord ^ e 1 := by
    rw [monomial_eq_s_t, hfe0, hfe1]
  have hm2 : MvPolynomial.monomial e (MvPolynomial.coeff e p) =
      MvPolynomial.C (MvPolynomial.coeff e p) * sCoord ^ e 0 * tCoord ^ e 1 :=
    monomial_eq_s_t e _
  have hC : swapBaseHom (MvPolynomial.C (MvPolynomial.coeff e p)) =
      algebraMap ℂ LocS (MvPolynomial.coeff e p) := MvPolynomial.aeval_C _ _
  rw [hm1, hm2, map_mul, map_mul, map_pow, map_pow, swapBase_s, swapBase_t, hC,
    map_mul, map_mul, map_pow, map_pow, mul_pow]
  have hc : (algebraMap ℂ LocS) (MvPolynomial.coeff e p) =
      algebraMap Poly2 LocS (MvPolynomial.C (MvPolynomial.coeff e p)) := rfl
  rw [hc, ← sUnit_coe]
  have hspow : ((sUnit ^ (n : ℤ) : LocSˣ) : LocS) *
      (↑sUnit⁻¹ : LocS) ^ (n - (e 0 + 2 * e 1)) * ((↑sUnit⁻¹ : LocS) ^ 2) ^ e 1 =
      (sUnit : LocS) ^ e 0 := by
    rw [zpow_natCast, ← pow_mul, mul_assoc, ← pow_add]
    have hexp : n = e 0 + (n - (e 0 + 2 * e 1) + 2 * e 1) := by omega
    let k0 := n - (e 0 + 2 * e 1) + 2 * e 1
    change (sUnit : LocS) ^ n * (↑sUnit⁻¹ : LocS) ^ k0 = (sUnit : LocS) ^ e 0
    have hexp' : n = e 0 + k0 := hexp
    rw [hexp', pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  calc ((sUnit ^ (n : ℤ) : LocSˣ) : LocS) *
        (algebraMap Poly2 LocS (MvPolynomial.C (MvPolynomial.coeff e p)) *
          (↑sUnit⁻¹) ^ (n - (e 0 + 2 * e 1)) *
          (((↑sUnit⁻¹) ^ 2) ^ e 1 * algebraMap Poly2 LocS tCoord ^ e 1))
      = algebraMap Poly2 LocS (MvPolynomial.C (MvPolynomial.coeff e p)) *
          (((sUnit ^ (n : ℤ) : LocSˣ) : LocS) *
            (↑sUnit⁻¹) ^ (n - (e 0 + 2 * e 1)) * ((↑sUnit⁻¹) ^ 2) ^ e 1) *
          algebraMap Poly2 LocS tCoord ^ e 1 := by ring
    _ = _ := by rw [hspow]

private lemma eq_of_coeff_monomial_ne_zero {d d' : Fin 2 →₀ ℕ} {c : ℂ}
    (h : MvPolynomial.coeff d' (MvPolynomial.monomial d c) ≠ 0) : d = d' := by
  rw [MvPolynomial.coeff_monomial] at h
  by_contra hne; rw [if_neg hne] at h; exact h rfl

private lemma flipPoly_invol (n : ℕ) (p : Poly2)
    (hp : ∀ e ∈ p.support, e 0 + 2 * e 1 ≤ n) :
    flipPoly n (flipPoly n p) = p := by
  have h1 := swapBase_flipPoly n p hp
  have hsupp : ∀ e' ∈ (flipPoly n p).support, e' 0 + 2 * e' 1 ≤ n := by
    intro e' he'
    rw [flipPoly] at he'
    have hne0 : ∑ e ∈ p.support,
        MvPolynomial.coeff e' (MvPolynomial.monomial (flipExp n e) (MvPolynomial.coeff e p)) ≠ 0 := by
      rw [← MvPolynomial.coeff_sum]; exact MvPolynomial.mem_support_iff.mp he'
    obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have h : flipExp n e = e' := eq_of_coeff_monomial_ne_zero hne
    subst h; have hle := hp e he
    simp only [flipExp, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
  have h2 := swapBase_flipPoly n (flipPoly n p) hsupp
  have h3 := congrArg swapRingHom h1
  rw [map_mul, swapRingHom_zpow_sUnit, ← swapRingHom_map,
    show swapRingHom (swapRingHom _) = _ from ConcreteCategory.congr_hom swapCommIso.hom_inv_id _,
    swapRingHom_map] at h3
  have h4 := congrArg (((sUnit ^ (n : ℤ) : LocSˣ) : LocS) * ·) h3
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
    one_mul] at h4
  have h5 : swapBaseHom (flipPoly n (flipPoly n p)) = swapBaseHom p :=
    (sUnit ^ (n : ℤ)).mul_right_inj.mp (h2.trans h4)
  apply locS_injective
  have h6 := congrArg swapRingHom h5
  rwa [← swapRingHom_map, ← swapRingHom_map,
    show swapRingHom (swapRingHom (algebraMap Poly2 LocS (flipPoly n (flipPoly n p)))) = _ from
      ConcreteCategory.congr_hom swapCommIso.hom_inv_id _,
    show swapRingHom (swapRingHom (algebraMap Poly2 LocS p)) = _ from
      ConcreteCategory.congr_hom swapCommIso.hom_inv_id _] at h6

private lemma coeff_sPow_mul (d : ℕ) (p : Poly2) (e : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff (e + Finsupp.single 0 d) (sCoord ^ d * p) = MvPolynomial.coeff e p := by
  rw [sCoord, MvPolynomial.X_pow_eq_monomial, add_comm e, MvPolynomial.coeff_monomial_mul, one_mul]

private lemma global_compat_bound (k : ℤ) (p0 p1 : Poly2)
    (h : algebraMap Poly2 LocS p0 = ((sUnit ^ k : LocSˣ) : LocS) * swapBaseHom p1) :
    (k < 0 → p0 = 0 ∧ p1 = 0) ∧
    (∀ n : ℕ, k = (n : ℤ) → (∀ e ∈ p0.support, e 0 + 2 * e 1 ≤ n) ∧ p1 = flipPoly n p0) := by
  let D : ℕ := p1.support.sup (fun e => e 0 + 2 * e 1)
  have hD : ∀ e ∈ p1.support, e 0 + 2 * e 1 ≤ D := fun e he =>
    Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + 2 * e 1) he
  constructor
  · intro hk
    have hp0 : p0 = 0 := by
      by_contra hne
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr
        (mt MvPolynomial.support_eq_empty.mp hne)
      let r : ℕ := (-k).toNat
      have hr : 1 ≤ r := by omega
      have hkr : k = -(r : ℤ) := by omega
      have hmul : sCoord ^ (r + D) * p0 = flipPoly D p1 := by
        apply locS_injective
        have hfl : ((sUnit ^ (D : ℤ) : LocSˣ) : LocS) * swapBaseHom p1 =
            algebraMap Poly2 LocS (flipPoly D p1) := by
          conv_lhs => rw [← flipPoly_invol D p1 hD]
          exact swapBase_flipPoly D (flipPoly D p1) (by
            intro e' he'
            have hne0 : ∑ e ∈ p1.support, MvPolynomial.coeff e'
                (MvPolynomial.monomial (flipExp D e) (MvPolynomial.coeff e p1)) ≠ 0 := by
              rw [← MvPolynomial.coeff_sum]; exact MvPolynomial.mem_support_iff.mp he'
            obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
            have hh : flipExp D e = e' := by
              exact eq_of_coeff_monomial_ne_zero hne
            subst hh; have _ := hD e he
            simp only [flipExp, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
)
        rw [map_mul, h, map_pow, ← sUnit_coe, hkr, ← hfl, ← mul_assoc]
        congr 1
        rw [pow_add, mul_comm ((sUnit : LocS) ^ r), mul_assoc]
        change (sUnit : LocS) ^ D * (((sUnit ^ (r : ℤ) * sUnit ^ (-(r : ℤ)) : LocSˣ) : LocS)) = _
        rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one, zpow_natCast]; rfl
      have hc : MvPolynomial.coeff (e + Finsupp.single 0 (r + D)) (flipPoly D p1) ≠ 0 := by
        rw [← hmul, coeff_sPow_mul]; exact MvPolynomial.mem_support_iff.mp he
      rw [flipPoly, MvPolynomial.coeff_sum] at hc
      obtain ⟨e', _, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have hfe : flipExp D e' = e + Finsupp.single 0 (r + D) := by
        exact eq_of_coeff_monomial_ne_zero hne'
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hfe
      simp only [flipExp, Finsupp.add_apply, Finsupp.single_apply] at h0
      norm_num at h0
      omega
    refine ⟨hp0, ?_⟩
    rw [hp0, map_zero] at h
    have hs0 : swapBaseHom p1 = 0 := by
      have := congrArg (((sUnit ^ (-k) : LocSˣ) : LocS) * ·) h.symm
      simpa [← mul_assoc, ← Units.val_mul, ← zpow_add] using this
    apply locS_injective
    have hinv : swapRingHom (swapRingHom (algebraMap Poly2 LocS p1)) =
        algebraMap Poly2 LocS p1 := ConcreteCategory.congr_hom swapCommIso.hom_inv_id _
    rw [← hinv, swapRingHom_map, hs0, map_zero, map_zero]
  · intro n hk; subst hk
    have hDn : ∀ e ∈ p1.support, e 0 + 2 * e 1 ≤ n + D := fun e he =>
      le_trans (hD e he) (Nat.le_add_left D n)
    have hmul : sCoord ^ D * p0 = flipPoly (n + D) p1 := by
      apply locS_injective
      have hfl : ((sUnit ^ ((n + D : ℕ) : ℤ) : LocSˣ) : LocS) * swapBaseHom p1 =
          algebraMap Poly2 LocS (flipPoly (n + D) p1) := by
        conv_lhs => rw [← flipPoly_invol (n + D) p1 hDn]
        exact swapBase_flipPoly (n + D) (flipPoly (n + D) p1) (by
          intro e' he'
          have hne0 : ∑ e ∈ p1.support, MvPolynomial.coeff e'
              (MvPolynomial.monomial (flipExp (n + D) e) (MvPolynomial.coeff e p1)) ≠ 0 := by
            rw [← MvPolynomial.coeff_sum]; exact MvPolynomial.mem_support_iff.mp he'
          obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
          have hh : flipExp (n + D) e = e' := by
            exact eq_of_coeff_monomial_ne_zero hne
          subst hh; have _ := hDn e he
          simp only [flipExp, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
)
      rw [map_mul, h, map_pow, ← sUnit_coe, ← hfl, ← mul_assoc]
      congr 1
      rw [Nat.cast_add, zpow_add, Units.val_mul, zpow_natCast, zpow_natCast, mul_comm]; rfl
    have hsupp0 : ∀ e ∈ p0.support, e 0 + 2 * e 1 ≤ n := by
      intro e he
      have hc : MvPolynomial.coeff (e + Finsupp.single 0 D) (flipPoly (n + D) p1) ≠ 0 := by
        rw [← hmul, coeff_sPow_mul]; exact MvPolynomial.mem_support_iff.mp he
      rw [flipPoly, MvPolynomial.coeff_sum] at hc
      obtain ⟨e', he', hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have hfe : flipExp (n + D) e' = e + Finsupp.single 0 D := by
        exact eq_of_coeff_monomial_ne_zero hne'
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hfe
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hfe
      have hle' := hDn e' he'
      simp only [flipExp, Finsupp.add_apply, Finsupp.single_apply] at h0 h1
      norm_num at h0 h1
      omega
    refine ⟨hsupp0, ?_⟩
    have heq : ((sUnit ^ (n : ℤ) : LocSˣ) : LocS) * swapBaseHom p1 =
        ((sUnit ^ (n : ℤ) : LocSˣ) : LocS) * swapBaseHom (flipPoly n p0) := by
      rw [← h, swapBase_flipPoly n p0 hsupp0]
    have hsb : swapBaseHom p1 = swapBaseHom (flipPoly n p0) :=
      (sUnit ^ (n : ℤ)).mul_right_inj.mp heq
    apply locS_injective
    have h6 := congrArg swapRingHom hsb
    rwa [← swapRingHom_map, ← swapRingHom_map,
      show swapRingHom (swapRingHom (algebraMap Poly2 LocS p1)) = _ from
        ConcreteCategory.congr_hom swapCommIso.hom_inv_id _,
      show swapRingHom (swapRingHom (algebraMap Poly2 LocS (flipPoly n p0))) = _ from
        ConcreteCategory.congr_hom swapCommIso.hom_inv_id _] at h6

private noncomputable def mkGlobalSec (n : ℕ) (p : Poly2)
    (hp : ∀ e ∈ p.support, e 0 + 2 * e 1 ≤ n) :
    GlobalSections surfPi (lineBundleK (n : ℤ)) :=
  lkMk (k := (n : ℤ)) (W := ⊤) ⟨(eTopA2 p, eTopA2 (flipPoly n p)),
    (global_compat_iff (n : ℤ) p (flipPoly n p)).mpr (swapBase_flipPoly n p hp).symm⟩

private noncomputable abbrev dimN (n : ℕ) : ℕ := (monomFinset n).card
private noncomputable def enumN (n : ℕ) : Fin (dimN n) ≃ monomFinset n :=
  (monomFinset n).equivFin.symm
private noncomputable def pairN (n : ℕ) (i : Fin (dimN n)) : ℕ × ℕ := (enumN n i).1
private def dualPair (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (n - (p.1 + 2 * p.2), p.2)
private noncomputable def pairExp (p : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 p.1 + Finsupp.single 1 p.2
private noncomputable def monomPoly (p : ℕ × ℕ) : Poly2 :=
  sCoord ^ p.1 * tCoord ^ p.2

private lemma monomPoly_eq_monomial (p : ℕ × ℕ) :
    monomPoly p = MvPolynomial.monomial (pairExp p) 1 := by
  rw [monomial_eq_s_t]; simp [pairExp, monomPoly]

private lemma flipPoly_monomPoly (n : ℕ) (p : ℕ × ℕ) :
    flipPoly n (monomPoly p) = monomPoly (dualPair n p) := by
  rw [monomPoly_eq_monomial p, monomPoly_eq_monomial (dualPair n p)]
  have hsupp : (MvPolynomial.monomial (pairExp p) (1 : ℂ)).support = {pairExp p} :=
    by rw [MvPolynomial.support_monomial, if_neg one_ne_zero]
  rw [flipPoly, hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]
  congr 2; apply Finsupp.ext; intro i; fin_cases i <;> simp [flipExp, pairExp, dualPair]

private lemma monomPoly_deg_le (n : ℕ) (p : ℕ × ℕ) (hp : p.1 + 2 * p.2 ≤ n) :
    ∀ e ∈ (monomPoly p).support, e 0 + 2 * e 1 ≤ n := by
  rw [monomPoly_eq_monomial]; intro e he
  have h1 : e = pairExp p := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp he
      (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
  subst h1; simpa [pairExp] using hp

private noncomputable def basisVec (n : ℕ) (i : Fin (dimN n)) :
    GlobalSections surfPi (lineBundleK (n : ℤ)) :=
  mkGlobalSec n (monomPoly (pairN n i))
    (monomPoly_deg_le n _ (mem_monomFinset.mp (enumN n i).2))

private noncomputable def basisEquiv (n : ℕ) :
    (Fin (dimN n) →₀ ℂ) ≃ₗ[ℂ] GlobalSections surfPi (lineBundleK (n : ℤ)) := by
  let getFst : GlobalSections surfPi (lineBundleK (n : ℤ)) →+ Γ(A2, ⊤) :=
    { toFun := fun σ => (lkGet (k := (n : ℤ)) (W := ⊤) σ).1.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have smulC : ∀ (c : ℂ) (σ : GlobalSections surfPi (lineBundleK (n : ℤ))),
      getFst (c • σ) = eTopA2 (MvPolynomial.C c) * getFst σ := fun c σ => by
    change (surfι false).appTop (structRingHom surfPi ⊤ c) * getFst σ = _
    rw [surfι_structRingHom]
  let toFun : (Fin (dimN n) →₀ ℂ) →ₗ[ℂ] GlobalSections surfPi (lineBundleK (n : ℤ)) :=
    Finsupp.linearCombination ℂ (basisVec n)
  have hfst : ∀ v : Fin (dimN n) →₀ ℂ,
      getFst (toFun v) = eTopA2 (∑ i ∈ v.support,
        MvPolynomial.monomial (pairExp (pairN n i)) (v i)) := by
    intro v
    have htv : toFun v = ∑ i ∈ v.support, v i • basisVec n i := rfl
    have hms : eTopA2 (∑ i ∈ v.support, MvPolynomial.monomial (pairExp (pairN n i)) (v i)) =
        ∑ i ∈ v.support, eTopA2 (MvPolynomial.monomial (pairExp (pairN n i)) (v i)) :=
      map_sum eTopA2Equiv _ _
    rw [htv, map_sum, hms]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smulC]
    change eTopA2 (MvPolynomial.C (v i)) * eTopA2 (monomPoly (pairN n i)) = _
    rw [show eTopA2 (MvPolynomial.C (v i)) * eTopA2 (monomPoly (pairN n i)) =
      eTopA2 (MvPolynomial.C (v i) * monomPoly (pairN n i)) from (map_mul eTopA2Equiv _ _).symm,
      monomPoly_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have hpair_inj : Function.Injective (fun i : Fin (dimN n) => pairExp (pairN n i)) := by
    intro i j hij
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hij
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hij
    simp only [pairExp, Finsupp.add_apply, Finsupp.single_apply] at h0 h1
    norm_num at h0 h1
    exact (enumN n).injective (Subtype.ext (Prod.ext h0 h1))
  refine LinearEquiv.ofBijective toFun ⟨fun v1 v2 hv => ?_, fun σ => ?_⟩
  · have hsub : toFun (v1 - v2) = 0 := by rw [map_sub, hv, sub_self]
    have hp0 : (∑ i ∈ (v1 - v2).support,
        MvPolynomial.monomial (pairExp (pairN n i)) ((v1 - v2) i)) = 0 :=
      eTopA2Equiv.injective (by
        change eTopA2 _ = eTopA2 0
        rw [← hfst (v1 - v2), hsub, map_zero]; exact (map_zero eTopA2Equiv).symm)
    ext j
    have hc := congrArg (MvPolynomial.coeff (pairExp (pairN n j))) hp0
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
    have hsum : (∑ i ∈ (v1 - v2).support,
        MvPolynomial.coeff (pairExp (pairN n j))
          (MvPolynomial.monomial (pairExp (pairN n i)) ((v1 - v2) i))) = (v1 - v2) j := by
      by_cases hj : j ∈ (v1 - v2).support
      · rw [Finset.sum_eq_single j]
        · simp [MvPolynomial.coeff_monomial]
        · intro i _ hij; rw [MvPolynomial.coeff_monomial, if_neg (fun h => hij (hpair_inj h))]
        · intro h; exact absurd hj h
      · rw [Finsupp.notMem_support_iff.mp hj]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hj (by rw [← hpair_inj h]; exact hi))]
    exact sub_eq_zero.mp (hsum.symm.trans hc)
  · let p0 : Poly2 := eTopA2Equiv.symm (lkGet σ).1.1
    let p1 : Poly2 := eTopA2Equiv.symm (lkGet σ).1.2
    have hp0_eq : eTopA2 p0 = (lkGet σ).1.1 := eTopA2Equiv.apply_symm_apply (lkGet σ).1.1
    have hp1_eq : eTopA2 p1 = (lkGet σ).1.2 := eTopA2Equiv.apply_symm_apply (lkGet σ).1.2
    have hcomp : algebraMap Poly2 LocS p0 =
        ((sUnit ^ (n : ℤ) : LocSˣ) : LocS) * swapBaseHom p1 :=
      (global_compat_iff (n : ℤ) p0 p1).mp (by rw [hp0_eq, hp1_eq]; exact (lkGet σ).2)
    obtain ⟨hdeg, hp1_flip⟩ := (global_compat_bound (n : ℤ) p0 p1 hcomp).2 n rfl
    let v : Fin (dimN n) →₀ ℂ :=
      Finsupp.onFinset Finset.univ
        (fun i => MvPolynomial.coeff (pairExp (pairN n i)) p0)
        (fun _ _ => Finset.mem_univ _)
    refine ⟨v, ?_⟩
    have hsum_p0 : (∑ i ∈ v.support, MvPolynomial.monomial (pairExp (pairN n i)) (v i)) = p0 := by
      ext e
      rw [MvPolynomial.coeff_sum]
      by_cases he : e ∈ p0.support
      · have hle := hdeg e he
        let j : Fin (dimN n) := (enumN n).symm ⟨(e 0, e 1), mem_monomFinset.mpr hle⟩
        have hje : pairExp (pairN n j) = e := by
          have hpj : pairN n j = (e 0, e 1) := congrArg Subtype.val ((enumN n).apply_symm_apply _)
          rw [hpj]; apply Finsupp.ext; intro a; fin_cases a <;> simp [pairExp]
        have hjv : j ∈ v.support := Finsupp.mem_support_iff.mpr (by
          change MvPolynomial.coeff (pairExp (pairN n j)) p0 ≠ 0
          rw [hje]; exact MvPolynomial.mem_support_iff.mp he)
        rw [Finset.sum_eq_single j]
        · change MvPolynomial.coeff e
            (MvPolynomial.monomial (pairExp (pairN n j))
              (MvPolynomial.coeff (pairExp (pairN n j)) p0)) = _
          rw [hje, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro i _ hij; rw [MvPolynomial.coeff_monomial,
            if_neg (fun (h : pairExp (pairN n i) = e) => hij (hpair_inj (h.trans hje.symm)))]
        · intro h; exact absurd hjv h
      · rw [MvPolynomial.notMem_support_iff.mp he]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [MvPolynomial.coeff_monomial]; split_ifs with h
        · exact MvPolynomial.notMem_support_iff.mp (h ▸ he)
        · rfl
    have h0eq : (lkGet (k := (n : ℤ)) (W := ⊤) (toFun v)).1.1 =
        (lkGet (k := (n : ℤ)) (W := ⊤) σ).1.1 := (hfst v).trans (by rw [hsum_p0, hp0_eq])
    refine lk_ext h0eq ?_
    let q1 : Poly2 := eTopA2Equiv.symm (lkGet (toFun v)).1.2
    have hq1_eq : eTopA2 q1 = (lkGet (toFun v)).1.2 := eTopA2Equiv.apply_symm_apply _
    have hcomp' : algebraMap Poly2 LocS p0 =
        ((sUnit ^ (n : ℤ) : LocSˣ) : LocS) * swapBaseHom q1 :=
      (global_compat_iff (n : ℤ) p0 q1).mp (by rw [hp0_eq, h0eq.symm, hq1_eq]; exact (lkGet (toFun v)).2)
    have hq1_flip := ((global_compat_bound (n : ℤ) p0 q1 hcomp').2 n rfl).2
    rw [← hq1_eq, ← hp1_eq, hq1_flip, hp1_flip]

private noncomputable def basisK (n : ℕ) :
    Module.Basis (Fin (dimN n)) ℂ (GlobalSections surfPi (lineBundleK (n : ℤ))) :=
  Module.Basis.ofRepr (basisEquiv n).symm

private lemma basisK_apply (n : ℕ) (i : Fin (dimN n)) :
    basisK n i = basisVec n i := by
  rw [basisK, Module.Basis.coe_ofRepr, LinearEquiv.symm_symm]
  change (Finsupp.linearCombination ℂ (basisVec n)) (Finsupp.single i 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private lemma lineBundleK_finite (k : ℤ) :
    Module.Finite ℂ (GlobalSections surfPi (lineBundleK k)) := by
  by_cases hk : k < 0
  · have hsub : Subsingleton (GlobalSections surfPi (lineBundleK k)) :=
      ⟨fun a b => by
        have hzero : ∀ σ : GlobalSections surfPi (lineBundleK k), σ = 0 := fun σ => by
          let p0 := eTopA2Equiv.symm (lkGet σ).1.1
          let p1 := eTopA2Equiv.symm (lkGet σ).1.2
          have hp0 : eTopA2 p0 = (lkGet σ).1.1 := eTopA2Equiv.apply_symm_apply _
          have hp1 : eTopA2 p1 = (lkGet σ).1.2 := eTopA2Equiv.apply_symm_apply _
          have hcomp := (global_compat_iff k p0 p1).mp (by rw [hp0, hp1]; exact (lkGet σ).2)
          obtain ⟨h0, h1⟩ := (global_compat_bound k p0 p1 hcomp).1 hk
          refine lk_ext ?_ ?_
          · rw [← hp0]; change eTopA2 p0 = 0; rw [h0]; exact map_zero eTopA2Equiv
          · rw [← hp1]; change eTopA2 p1 = 0; rw [h1]; exact map_zero eTopA2Equiv
        rw [hzero a, hzero b]⟩
    exact Module.Finite.of_surjective (0 : (Fin 0 → ℂ) →ₗ[ℂ] _) fun x => ⟨0, hsub.elim _ _⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, by omega⟩
    exact Module.Finite.of_basis (basisK n)

-- General local-frame helpers & transfer of Module.Finite to any M with IsTensorPower L k M:
private lemma secSmul_res {X : Scheme.{0}} (M : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (r : Γ(X, U)) (m : M.val.obj (op U)) :
    M.val.map (homOfLE h).op (secSmul M U r m) =
      secSmul M V (X.presheaf.map (homOfLE h).op r) (M.val.map (homOfLE h).op m) :=
  PresheafOfModules.map_smul M.val (homOfLE h).op r m

private lemma secSmul_add {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (r s : Γ(X, U)) (m : M.val.obj (op U)) :
    secSmul M U (r + s) m = secSmul M U r m + secSmul M U s m := by
  dsimp only [secSmul]; rw [map_add]; exact add_smul _ _ m

private lemma mod_map_comp {X : Scheme.{0}} (M : X.Modules) {O1 O2 O3 : X.Opens}
    (f : O1 ⟶ O2) (g : O2 ⟶ O3) (x : M.val.obj (op O3)) :
    M.val.map f.op (M.val.map g.op x) = M.val.map (f ≫ g).op x :=
  (ConcreteCategory.congr_hom (M.val.presheaf.map_comp g.op f.op) x).symm

private lemma mod_map_id {X : Scheme.{0}} (M : X.Modules) {O : X.Opens}
    (f : O ⟶ O) (x : M.val.obj (op O)) :
    M.val.map f.op x = x := by
  have hf : f.op = 𝟙 (op O) := Subsingleton.elim _ _
  rw [hf]; exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op O)) x

private lemma secSmul_one {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (m : M.val.obj (op U)) : secSmul M U 1 m = m := by
  dsimp only [secSmul]; rw [map_one]; exact one_smul _ m

private lemma secSmul_mul {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (r s : Γ(X, U)) (m : M.val.obj (op U)) :
    secSmul M U r (secSmul M U s m) = secSmul M U (r * s) m := by
  dsimp only [secSmul]; rw [map_mul]; exact (mul_smul _ _ m).symm

private lemma localFrame_ratio_unit {X : Scheme.{0}} (M : X.Modules) {U1 U2 : X.Opens}
    {e1 : M.val.obj (op U1)} {e2 : M.val.obj (op U2)}
    (h1 : IsLocalFrame M U1 e1) (h2 : IsLocalFrame M U2 e2)
    (W : X.Opens) (hW1 : W ≤ U1) (hW2 : W ≤ U2) :
    ∃ u : (Γ(X, W))ˣ,
      M.val.map (homOfLE hW2).op e2 =
        secSmul M W (u : Γ(X, W)) (M.val.map (homOfLE hW1).op e1) := by
  obtain ⟨r, hr⟩ := (h1 W hW1).2 (M.val.map (homOfLE hW2).op e2)
  obtain ⟨s, hs⟩ := (h2 W hW2).2 (M.val.map (homOfLE hW1).op e1)
  have hrs : s * r = 1 := (h1 W hW1).1 (by
    have hmul := (secSmul_mul M W s r (M.val.map (homOfLE hW1).op e1)).symm
    exact hmul.trans ((congrArg (secSmul M W s) hr).trans
      (hs.trans (secSmul_one M W _).symm)))
  exact ⟨⟨r, s, (mul_comm r s).trans hrs, hrs⟩, hr.symm⟩

private lemma mod_sections_ext {X : Scheme.{0}} (N : X.Modules) {J : Type} (V : J → X.Opens)
    (hVcov : (⨆ p : J, V p) = ⊤) (τ τ' : N.val.obj (op (⊤ : X.Opens)))
    (h : ∀ p : J, N.val.map (homOfLE (le_top : V p ≤ ⊤)).op τ =
      N.val.map (homOfLE (le_top : V p ≤ ⊤)).op τ') : τ = τ' := by
  have hsh : TopCat.Presheaf.IsSheafUniqueGluing N.val.presheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp N.isSheaf
  let f : ∀ p : J, N.val.obj (op (V p)) :=
    fun p => N.val.map (homOfLE (le_top : V p ≤ ⊤)).op τ
  have hc : TopCat.Presheaf.IsCompatible N.val.presheaf V f := fun p q =>
    (mod_map_comp N (Opens.infLELeft (V p) (V q)) (homOfLE le_top) τ).trans
      (mod_map_comp N (Opens.infLERight (V p) (V q)) (homOfLE le_top) τ).symm
  obtain ⟨g0, _, huniq⟩ := hsh V f hc
  have h1 : N.val.map (eqToHom hVcov).op τ = g0 := huniq _ fun p =>
    mod_map_comp N (Opens.leSupr V p) (eqToHom hVcov) τ
  have h2 : N.val.map (eqToHom hVcov).op τ' = g0 := huniq _ fun p =>
    (mod_map_comp N (Opens.leSupr V p) (eqToHom hVcov) τ').trans (h p).symm
  have h3 := congrArg (N.val.map (eqToHom hVcov.symm).op) (h1.trans h2.symm)
  rwa [mod_map_comp, mod_map_comp, mod_map_id, mod_map_id] at h3

private noncomputable def mod_glue_top {X : Scheme.{0}} (N : X.Modules) {J : Type}
    (V : J → X.Opens) (hVcov : (⨆ p : J, V p) = ⊤)
    (f : ∀ p : J, N.val.obj (op (V p)))
    (hc : TopCat.Presheaf.IsCompatible N.val.presheaf V f) :
    N.val.obj (op (⊤ : X.Opens)) :=
  have hsh : TopCat.Presheaf.IsSheafUniqueGluing N.val.presheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp N.isSheaf
  N.val.map (eqToHom hVcov.symm).op (Classical.choose (hsh V f hc))

private lemma mod_glue_top_res {X : Scheme.{0}} (N : X.Modules) {J : Type}
    (V : J → X.Opens) (hVcov : (⨆ p : J, V p) = ⊤)
    (f : ∀ p : J, N.val.obj (op (V p)))
    (hc : TopCat.Presheaf.IsCompatible N.val.presheaf V f) (p : J) :
    N.val.map (homOfLE (le_top : V p ≤ ⊤)).op (mod_glue_top N V hVcov f hc) = f p := by
  have hsh : TopCat.Presheaf.IsSheafUniqueGluing N.val.presheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp N.isSheaf
  refine (mod_map_comp N (homOfLE (le_top : V p ≤ ⊤)) (eqToHom hVcov.symm) _).trans ?_
  exact (Classical.choose_spec (hsh V f hc)).1 p

private lemma surfL_all_finite (k : ℤ) (M : surfX.Modules)
    (hM : IsTensorPower (lineBundleK 1) k M) :
    Module.Finite ℂ (GlobalSections surfPi M) := by
  obtain ⟨ι, U, eL, eM, hcov, hfr, htr⟩ := hM
  let J := ι × Bool
  let V : J → surfX.Opens := fun p => U p.1 ⊓ chartOpen p.2
  have hVcov : (⨆ p : J, V p) = ⊤ := top_le_iff.mp fun x _ => by
    obtain ⟨a, ha⟩ := hcov x
    refine Opens.mem_iSup.mpr ?_
    rcases chartOpen_cover x with hc | hc
    · exact ⟨(a, false), ha, hc⟩
    · exact ⟨(a, true), ha, hc⟩
  choose u hu using fun p : J =>
    localFrame_ratio_unit (lineBundleK 1) (isLocalFrame_bool 1 p.2) (hfr p.1).1
      (V p) inf_le_right inf_le_left
  choose g hgL hgM using htr
  let coord : GlobalSections surfPi M → ∀ p : J, Γ(surfX, V p) := fun σ p =>
    Classical.choose (((hfr p.1).2 (V p) inf_le_left).2
      (M.val.map (homOfLE (le_top : V p ≤ ⊤)).op σ))
  have hcoord : ∀ σ p, secSmul M (V p) (coord σ p)
      (M.val.map (homOfLE inf_le_left).op (eM p.1)) =
      M.val.map (homOfLE (le_top : V p ≤ ⊤)).op σ := fun σ p =>
    Classical.choose_spec (((hfr p.1).2 (V p) inf_le_left).2 _)
  let locSec : GlobalSections surfPi M → ∀ p : J, (lineBundleK k).val.obj (op (V p)) :=
    fun σ p => secSmul (lineBundleK k) (V p)
      (coord σ p * ((u p ^ k : _) : Γ(surfX, V p)))
      ((lineBundleK k).val.map (homOfLE inf_le_right).op (frameBool k p.2))
  have hcompat : ∀ σ, TopCat.Presheaf.IsCompatible (lineBundleK k).val.presheaf V (locSec σ) := by
    intro σ p q
    let W := V p ⊓ V q
    have hWpU : W ≤ U p.1 := le_trans inf_le_left inf_le_left
    have hWqU : W ≤ U q.1 := le_trans inf_le_right inf_le_left
    have hWpc : W ≤ chartOpen p.2 := le_trans inf_le_left inf_le_right
    have hWqc : W ≤ chartOpen q.2 := le_trans inf_le_right inf_le_right
    have hWpqU : W ≤ U p.1 ⊓ U q.1 := le_inf hWpU hWqU
    have hWpqc : W ≤ chartOpen p.2 ⊓ chartOpen q.2 := le_inf hWpc hWqc
    let rL := fun {O : surfX.Opens} (h : W ≤ O) =>
      (surfX.presheaf.map (homOfLE h).op).hom
    have hres_comp : ∀ {X0 : Scheme.{0}} (N : X0.Modules) {O1 O2 O3 : X0.Opens}
        (h1 : O1 ≤ O2) (h2 : O2 ≤ O3) (x : N.val.obj (op O3)),
        N.val.map (homOfLE h1).op (N.val.map (homOfLE h2).op x) =
          N.val.map (homOfLE (le_trans h1 h2)).op x :=
      fun {_} N {_ _ _} h1 h2 x => mod_map_comp N (homOfLE h1) (homOfLE h2) x
    -- Transition equality in L on W: u_q * t_{p.2, q.2} = g_{p.1, q.1} * u_p
    have hu_eq : Units.map (rL inf_le_right).toMonoidHom (u q) *
        Units.map (rL hWpqc).toMonoidHom (transUnitBool p.2 q.2) =
        Units.map (rL hWpqU).toMonoidHom (g p.1 q.1) *
        Units.map (rL inf_le_left).toMonoidHom (u p) := by
      apply Units.ext
      apply ((isLocalFrame_bool 1 p.2) W hWpc).1
      change secSmul (lineBundleK 1) W
        (rL inf_le_right (u q) * rL hWpqc (transUnitBool p.2 q.2)) _ =
        secSmul (lineBundleK 1) W
        (rL hWpqU (g p.1 q.1) * rL inf_le_left (u p)) _
      refine (secSmul_mul (lineBundleK 1) W _ _ _).symm.trans
        (Eq.trans ?_ (secSmul_mul (lineBundleK 1) W _ _ _))
      have ht0 := frameBool_trans 1 p.2 q.2
      rw [zpow_one] at ht0
      have ht1 : (lineBundleK 1).val.map (homOfLE (le_trans hWpqc inf_le_right)).op
          (frameBool 1 q.2) =
          secSmul (lineBundleK 1) W (rL hWpqc (transUnitBool p.2 q.2))
            ((lineBundleK 1).val.map (homOfLE (le_trans hWpqc inf_le_left)).op
              (frameBool 1 p.2)) := by
        have h := congrArg ((lineBundleK 1).val.map (homOfLE hWpqc).op) ht0
        rw [hres_comp] at h
        exact h.trans ((secSmul_res (lineBundleK 1) hWpqc _ _).trans
          (congrArg (secSmul (lineBundleK 1) W _) (hres_comp _ _ _ _)))
      have mapFrame : ∀ (N : surfX.Modules) {O1 O2 O3 : surfX.Opens}
          {h1 : O1 ≤ O2} {h2 : O1 ≤ O3} {e2 : N.val.obj (op O2)} {e3 : N.val.obj (op O3)}
          {r : Γ(surfX, O1)}
          (heq : N.val.map (homOfLE h1).op e2 = secSmul N O1 r (N.val.map (homOfLE h2).op e3))
          (hw : W ≤ O1),
          N.val.map (homOfLE (le_trans hw h1)).op e2 =
            secSmul N W (rL hw r) (N.val.map (homOfLE (le_trans hw h2)).op e3) :=
        fun N {_ _ _ h1 h2 e2 e3 r} heq hw => (hres_comp N hw h1 e2).symm.trans
          ((congrArg (N.val.map (homOfLE hw).op) heq).trans
            ((secSmul_res N hw r _).trans
              (congrArg (secSmul N W (rL hw r)) (hres_comp N hw h2 e3))))
      have huq := mapFrame (lineBundleK 1) (hu q) (inf_le_right : W ≤ V q)
      have hup := mapFrame (lineBundleK 1) (hu p) (inf_le_left : W ≤ V p)
      have hg1 := mapFrame (lineBundleK 1) (hgL p.1 q.1) hWpqU
      exact (congrArg (secSmul (lineBundleK 1) W (rL inf_le_right (u q))) ht1.symm).trans
        (huq.symm.trans (hg1.trans (congrArg (secSmul (lineBundleK 1) W (rL hWpqU (g p.1 q.1))) hup)))
    have huk_eq : rL inf_le_right ((u q ^ k : _) : _) *
        rL hWpqc ((transUnitBool p.2 q.2 ^ k : _) : _) =
        rL hWpqU ((g p.1 q.1 ^ k : _) : _) * rL inf_le_left ((u p ^ k : _) : _) := by
      have hk_pow := congrArg (fun w : (Γ(surfX, W))ˣ => ((w ^ k : _) : Γ(surfX, W))) hu_eq
      simp only [mul_zpow, Units.val_mul, ← map_zpow] at hk_pow
      exact hk_pow
    -- Coordinate equality in M on W: coord p = coord q * g^k
    have hc_eq : rL inf_le_left (coord σ p) =
        rL inf_le_right (coord σ q) * rL hWpqU ((g p.1 q.1 ^ k : _) : _) := by
      apply ((hfr p.1).2 W hWpU).1
      have hgk : M.val.map (homOfLE (le_trans hWpqU inf_le_right)).op (eM q.1) =
          secSmul M W (rL hWpqU ((g p.1 q.1 ^ k : _) : _))
            (M.val.map (homOfLE (le_trans hWpqU inf_le_left)).op (eM p.1)) := by
        have h := congrArg (M.val.map (homOfLE hWpqU).op) (hgM p.1 q.1)
        rw [hres_comp] at h
        exact h.trans ((secSmul_res M hWpqU _ _).trans
          (congrArg (secSmul M W _) (hres_comp _ _ _ _)))
      have mapCoord : ∀ (a : J) (hw : W ≤ V a),
          secSmul M W (rL hw (coord σ a))
            (M.val.map (homOfLE (le_trans hw inf_le_left)).op (eM a.1)) =
          M.val.map (homOfLE (le_top : W ≤ ⊤)).op σ := fun a hw =>
        (congrArg (secSmul M W (rL hw (coord σ a)))
          (hres_comp M hw (inf_le_left : V a ≤ U a.1) (eM a.1)).symm).trans
          ((secSmul_res M hw (coord σ a) _).symm.trans
            ((congrArg (M.val.map (homOfLE hw).op) (hcoord σ a)).trans
              (hres_comp M hw (le_top : V a ≤ ⊤) σ)))
      have hcp := mapCoord p (inf_le_left : W ≤ V p)
      have hcq := mapCoord q (inf_le_right : W ≤ V q)
      refine (hcp.trans hcq.symm).trans ?_
      exact (congrArg (secSmul M W (rL inf_le_right (coord σ q))) hgk).trans
        (secSmul_mul M W _ _ _)
    change (lineBundleK k).val.map (homOfLE (inf_le_left : W ≤ V p)).op (locSec σ p) =
      (lineBundleK k).val.map (homOfLE (inf_le_right : W ≤ V q)).op (locSec σ q)
    have hl1 := secSmul_res (lineBundleK k) (inf_le_left : W ≤ V p)
      (coord σ p * ((u p ^ k : _) : _))
      ((lineBundleK k).val.map (homOfLE inf_le_right).op (frameBool k p.2))
    have hl2 := secSmul_res (lineBundleK k) (inf_le_right : W ≤ V q)
      (coord σ q * ((u q ^ k : _) : _))
      ((lineBundleK k).val.map (homOfLE inf_le_right).op (frameBool k q.2))
    refine hl1.trans (Eq.trans ?_ hl2.symm)
    rw [hres_comp, hres_comp, map_mul, map_mul]
    have htk : (lineBundleK k).val.map (homOfLE (le_trans hWpqc inf_le_right)).op
        (frameBool k q.2) =
        secSmul (lineBundleK k) W (rL hWpqc ((transUnitBool p.2 q.2 ^ k : _) : _))
          ((lineBundleK k).val.map (homOfLE (le_trans hWpqc inf_le_left)).op
            (frameBool k p.2)) := by
      have h := congrArg ((lineBundleK k).val.map (homOfLE hWpqc).op)
        (frameBool_trans k p.2 q.2)
      rw [hres_comp] at h
      exact h.trans ((secSmul_res (lineBundleK k) hWpqc _ _).trans
        (congrArg (secSmul (lineBundleK k) W _) (hres_comp _ _ _ _)))
    refine Eq.trans ?_ ((congrArg (secSmul (lineBundleK k) W _) htk).trans
      (secSmul_mul (lineBundleK k) W _ _ _)).symm
    congr 1
    change rL inf_le_left (coord σ p) * rL inf_le_left ((u p ^ k : _) : _) =
      rL inf_le_right (coord σ q) * rL inf_le_right ((u q ^ k : _) : _) *
        rL hWpqc ((transUnitBool p.2 q.2 ^ k : _) : _)
    rw [mul_assoc, huk_eq, ← mul_assoc, ← hc_eq]
  let glueFun : GlobalSections surfPi M → GlobalSections surfPi (lineBundleK k) := fun σ =>
    mod_glue_top (lineBundleK k) V hVcov (locSec σ) (hcompat σ)
  have hglue_res : ∀ σ p,
      (lineBundleK k).val.map (homOfLE (le_top : V p ≤ ⊤)).op (glueFun σ) = locSec σ p :=
    fun σ p => mod_glue_top_res (lineBundleK k) V hVcov (locSec σ) (hcompat σ) p
  have hglue_eq : ∀ (τ : GlobalSections surfPi (lineBundleK k))
      (f : ∀ p, (lineBundleK k).val.obj (op (V p))),
      (∀ p, (lineBundleK k).val.map (homOfLE (le_top : V p ≤ ⊤)).op τ = f p) →
      ∀ τ', (∀ p, (lineBundleK k).val.map (homOfLE (le_top : V p ≤ ⊤)).op τ' = f p) →
      τ = τ' :=
    fun τ _ hτ τ' hτ' => mod_sections_ext (lineBundleK k) V hVcov τ τ'
      (fun p => (hτ p).trans (hτ' p).symm)
  have hcoord_add : ∀ σ1 σ2 p, coord (σ1 + σ2) p = coord σ1 p + coord σ2 p := fun σ1 σ2 p =>
    ((hfr p.1).2 (V p) inf_le_left).1 (by
      refine (hcoord (σ1 + σ2) p).trans ?_
      refine (map_add (M.val.map (homOfLE (le_top : V p ≤ ⊤)).op).hom σ1 σ2).trans ?_
      exact (congrArg₂ (· + ·) (hcoord σ1 p).symm (hcoord σ2 p).symm).trans
        (secSmul_add M (V p) _ _ _).symm)
  have hcoord_smul : ∀ (c : ℂ) σ p,
      coord (c • σ) p = structRingHom surfPi (V p) c * coord σ p := fun c σ p =>
    ((hfr p.1).2 (V p) inf_le_left).1 (by
      dsimp only
      have hms : M.val.map (homOfLE (le_top : V p ≤ ⊤)).op (c • σ) =
          secSmul M (V p) (structRingHom surfPi (V p) c)
            (M.val.map (homOfLE (le_top : V p ≤ ⊤)).op σ) := by
        refine (PresheafOfModules.map_smul M.val (homOfLE (le_top : V p ≤ ⊤)).op
          (toSheafRing surfX ⊤ (structRingHom surfPi ⊤ c)) σ).trans ?_
        have hsr : surfX.presheaf.map (homOfLE (le_top : V p ≤ ⊤)).op
            (structRingHom surfPi ⊤ c) = structRingHom surfPi (V p) c := by
          dsimp only [structRingHom, CommRingCat.hom_comp, RingHom.comp_apply]
          rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]; rfl
        change secSmul M (V p)
          (surfX.presheaf.map (homOfLE (le_top : V p ≤ ⊤)).op (structRingHom surfPi ⊤ c)) _ = _
        rw [hsr]
      exact (hcoord (c • σ) p).trans (hms.trans
        ((congrArg (secSmul M (V p) (structRingHom surfPi (V p) c)) (hcoord σ p).symm).trans
          (secSmul_mul M (V p) _ _ _))))
  let Φ : GlobalSections surfPi M →ₗ[ℂ] GlobalSections surfPi (lineBundleK k) :=
    { toFun := glueFun
      map_add' := fun σ1 σ2 => hglue_eq (glueFun (σ1 + σ2)) _ (hglue_res _)
        (glueFun σ1 + glueFun σ2) fun p => by
          have hma : (lineBundleK k).val.map (homOfLE (le_top : V p ≤ ⊤)).op
              (glueFun σ1 + glueFun σ2) =
              (lineBundleK k).val.map (homOfLE (le_top : V p ≤ ⊤)).op (glueFun σ1) +
              (lineBundleK k).val.map (homOfLE (le_top : V p ≤ ⊤)).op (glueFun σ2) :=
            map_add ((lineBundleK k).val.map (homOfLE (le_top : V p ≤ ⊤)).op).hom _ _
          rw [hma, hglue_res, hglue_res]
          dsimp only [locSec]
          rw [hcoord_add, add_mul]; exact (secSmul_add (lineBundleK k) (V p) _ _ _).symm
      map_smul' := fun c σ => hglue_eq (glueFun (c • σ)) _ (hglue_res _)
        (c • glueFun σ) fun p => by
          have hcs : (lineBundleK k).val.map (homOfLE (le_top : V p ≤ ⊤)).op (c • glueFun σ) =
              secSmul (lineBundleK k) (V p) (structRingHom surfPi (V p) c)
                ((lineBundleK k).val.map (homOfLE (le_top : V p ≤ ⊤)).op (glueFun σ)) := by
            refine (PresheafOfModules.map_smul (lineBundleK k).val (homOfLE (le_top : V p ≤ ⊤)).op
              (toSheafRing surfX ⊤ (structRingHom surfPi ⊤ c)) (glueFun σ)).trans ?_
            have hsr : surfX.presheaf.map (homOfLE (le_top : V p ≤ ⊤)).op
                (structRingHom surfPi ⊤ c) = structRingHom surfPi (V p) c := by
              dsimp only [structRingHom, CommRingCat.hom_comp, RingHom.comp_apply]
              rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]; rfl
            change secSmul (lineBundleK k) (V p)
              (surfX.presheaf.map (homOfLE (le_top : V p ≤ ⊤)).op (structRingHom surfPi ⊤ c)) _ = _
            rw [hsr]
          dsimp only [RingHom.id_apply]
          rw [hcs, hglue_res]
          dsimp only [locSec]
          rw [hcoord_smul, mul_assoc]; exact secSmul_mul (lineBundleK k) (V p) _ _ _ }
  have hΦ_inj : Function.Injective Φ := by
    intro σ1 σ2 h
    have h0 : Φ (σ1 - σ2) = 0 := by rw [map_sub, h, sub_self]
    have hloc0 : ∀ p : J, M.val.map (homOfLE (le_top : V p ≤ ⊤)).op (σ1 - σ2) = 0 := by
      intro p
      have hr : locSec (σ1 - σ2) p = 0 := by
        rw [← hglue_res (σ1 - σ2) p]
        change (lineBundleK k).val.map _ (Φ (σ1 - σ2)) = 0
        rw [h0]; exact map_zero ((lineBundleK k).val.map (homOfLE (le_top : V p ≤ ⊤)).op).hom
      have hc0 : coord (σ1 - σ2) p * ((u p ^ k : _) : _) = 0 :=
        ((isLocalFrame_bool k p.2) (V p) inf_le_right).1
          (hr.trans (zero_smul (surfX.ringCatSheaf.obj.obj (op (V p)))
            (show (lineBundleK k).val.obj (op (V p)) from
              (lineBundleK k).val.map (homOfLE inf_le_right).op (frameBool k p.2))).symm)
      have hc0' : coord (σ1 - σ2) p = 0 := by
        have := congrArg (· * ((u p ^ (-k) : _) : Γ(surfX, V p))) hc0
        simpa [mul_assoc, ← Units.val_mul, ← zpow_add] using this
      rw [← hcoord (σ1 - σ2) p, hc0']; dsimp only [secSmul]; rw [map_zero]; exact zero_smul _ _
    exact sub_eq_zero.mp (mod_sections_ext M V hVcov (σ1 - σ2) 0 fun p =>
      (hloc0 p).trans (show (0 : M.val.obj (op (V p))) =
        M.val.map (homOfLE (le_top : V p ≤ ⊤)).op (0 : M.val.obj (op ⊤)) from
        (map_zero (M.val.map (homOfLE (le_top : V p ≤ ⊤)).op).hom).symm))
  have _ : Module.Finite ℂ (GlobalSections surfPi (lineBundleK k)) := lineBundleK_finite k
  exact FiniteDimensional.of_injective Φ hΦ_inj

-- Nonvanishing locus & ampleness of lineBundleK 1:
private lemma nonvanishingSet_on_frame {X : Scheme.{0}} (M : X.Modules)
    (s : M.val.obj (op (⊤ : X.Opens))) (U : X.Opens) (e : M.val.obj (op U))
    (f : Γ(X, U)) (he : IsLocalFrame M U e)
    (hs : M.val.map (homOfLE (le_top : U ≤ ⊤)).op s = secSmul M U f e)
    {x : X} (hx : x ∈ U) :
    x ∈ nonvanishingSet M s ↔ x ∈ X.basicOpen f := by
  refine ⟨?_, fun h => ⟨U, e, f, he, hs, h⟩⟩
  rintro ⟨U', e', f', he', hs', hx'⟩
  have hx'U : x ∈ U' := X.basicOpen_le f' hx'
  let W : X.Opens := U ⊓ U'
  obtain ⟨u, hu⟩ := localFrame_ratio_unit M he he' W inf_le_left inf_le_right
  have hf_eq : X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op f =
      X.presheaf.map (homOfLE (inf_le_right : W ≤ U')).op f' * (u : Γ(X, W)) := by
    apply (he W inf_le_left).1
    have hL := congrArg (M.val.map (homOfLE (inf_le_left : W ≤ U)).op) hs
    have hR := congrArg (M.val.map (homOfLE (inf_le_right : W ≤ U')).op) hs'
    rw [secSmul_res, mod_map_comp] at hL
    rw [secSmul_res, hu, mod_map_comp] at hR
    exact (hL.symm.trans hR).trans (secSmul_mul M W _ _ _)
  have hxw : x ∈ X.basicOpen (X.presheaf.map (homOfLE (inf_le_right : W ≤ U')).op f') := by
    rw [X.basicOpen_res]; exact ⟨⟨hx, hx'U⟩, hx'⟩
  have hxu : x ∈ X.basicOpen (u : Γ(X, W)) := by
    rw [X.basicOpen_of_isUnit u.isUnit]; exact ⟨hx, hx'U⟩
  have hxfw : x ∈ X.basicOpen (X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op f) := by
    rw [hf_eq, X.basicOpen_mul]; exact ⟨hxw, hxu⟩
  rw [X.basicOpen_res] at hxfw
  exact hxfw.2

private lemma nonvanishingSet_mkGlobalSec (n : ℕ) (p : Poly2)
    (hp : ∀ e ∈ p.support, e 0 + 2 * e 1 ≤ n) :
    (∀ y : A2, surfι false y ∈ nonvanishingSet (lineBundleK (n : ℤ)) (mkGlobalSec n p hp) ↔
      y ∈ A2.basicOpen (eTopA2 p)) ∧
    (∀ y : A2, surfι true y ∈ nonvanishingSet (lineBundleK (n : ℤ)) (mkGlobalSec n p hp) ↔
      y ∈ A2.basicOpen (eTopA2 (flipPoly n p))) := by
  constructor
  · intro y
    obtain ⟨f0, hf0⟩ := (openImmersion_app_bijective (surfι false) (chartOpen false) le_rfl).2
      (A2.presheaf.map (homOfLE (le_top : w0 (chartOpen false) ≤ ⊤)).op (eTopA2 p))
    have hs0 : (lineBundleK (n : ℤ)).val.map (homOfLE le_top).op (mkGlobalSec n p hp) =
        secSmul (lineBundleK (n : ℤ)) (chartOpen false) f0 (frameFalse (n : ℤ)) := by
      have hfst : (lkGet (k := (n : ℤ)) (W := chartOpen false) ((lineBundleK (n : ℤ)).val.map
          (homOfLE (le_top : chartOpen false ≤ ⊤)).op (mkGlobalSec n p hp))).1.1 =
          (lkGet (secSmul (lineBundleK (n : ℤ)) (chartOpen false) f0
            (frameFalse (n : ℤ)))).1.1 := by
        change A2.presheaf.map _ (eTopA2 p) =
          (surfι false).app (chartOpen false) f0 *
            A2.presheaf.map (homOfLE (le_rfl : w0 (chartOpen false) ≤ _)).op 1
        rw [map_one (A2.presheaf.map _).hom, mul_one, hf0]; rfl
      refine lk_ext hfst ?_
      apply (rho1_bijective (le_of_eq preimage_chartOpen_tf)).1
      apply (sUnit01 (chartOpen false) ^ (n : ℤ)).mul_right_inj.mp
      rw [← (lkGet (k := (n : ℤ)) (W := chartOpen false) ((lineBundleK (n : ℤ)).val.map
            (homOfLE (le_top : chartOpen false ≤ ⊤)).op (mkGlobalSec n p hp))).2,
        ← (lkGet (secSmul (lineBundleK (n : ℤ)) (chartOpen false) f0
            (frameFalse (n : ℤ)))).2, hfst]
    rw [nonvanishingSet_on_frame _ _ (chartOpen false) _ f0 (isLocalFrame_false _) hs0 ⟨y, rfl⟩]
    change y ∈ surfι false ⁻¹ᵁ surfX.basicOpen f0 ↔ _
    rw [Scheme.preimage_basicOpen, hf0, A2.basicOpen_res]
    exact ⟨fun h => h.2, fun h => ⟨⟨y, rfl⟩, h⟩⟩
  · intro y
    obtain ⟨f1, hf1⟩ := (openImmersion_app_bijective (surfι true) (chartOpen true) le_rfl).2
      (A2.presheaf.map (homOfLE (le_top : w1 (chartOpen true) ≤ ⊤)).op
        (eTopA2 (flipPoly n p)))
    have hs1 : (lineBundleK (n : ℤ)).val.map (homOfLE le_top).op (mkGlobalSec n p hp) =
        secSmul (lineBundleK (n : ℤ)) (chartOpen true) f1 (frameTrue (n : ℤ)) := by
      have hsnd : (lkGet (k := (n : ℤ)) (W := chartOpen true) ((lineBundleK (n : ℤ)).val.map
          (homOfLE (le_top : chartOpen true ≤ ⊤)).op (mkGlobalSec n p hp))).1.2 =
          (lkGet (secSmul (lineBundleK (n : ℤ)) (chartOpen true) f1
            (frameTrue (n : ℤ)))).1.2 := by
        change A2.presheaf.map _ (eTopA2 (flipPoly n p)) =
          (surfι true).app (chartOpen true) f1 *
            A2.presheaf.map (homOfLE (le_rfl : w1 (chartOpen true) ≤ _)).op 1
        rw [map_one (A2.presheaf.map _).hom, mul_one, hf1]; rfl
      refine lk_ext ?_ hsnd
      apply (rho0_bijective (le_of_eq preimage_chartOpen_ft)).1
      rw [(lkGet (k := (n : ℤ)) (W := chartOpen true) ((lineBundleK (n : ℤ)).val.map
            (homOfLE (le_top : chartOpen true ≤ ⊤)).op (mkGlobalSec n p hp))).2,
        (lkGet (secSmul (lineBundleK (n : ℤ)) (chartOpen true) f1
            (frameTrue (n : ℤ)))).2, hsnd]
    rw [nonvanishingSet_on_frame _ _ (chartOpen true) _ f1 (isLocalFrame_true _) hs1 ⟨y, rfl⟩]
    change y ∈ surfι true ⁻¹ᵁ surfX.basicOpen f1 ↔ _
    rw [Scheme.preimage_basicOpen, hf1, A2.basicOpen_res]
    exact ⟨fun h => h.2, fun h => ⟨⟨y, rfl⟩, h⟩⟩

private lemma flipPoly_dvd_sCoord (n : ℕ) (p : Poly2)
    (hp : ∀ e ∈ p.support, e 0 + 2 * e 1 + 1 ≤ n) :
    ∃ q : Poly2, flipPoly n p = sCoord * q := by
  refine ⟨∑ e ∈ p.support, MvPolynomial.C (MvPolynomial.coeff e p) *
    sCoord ^ (n - (e 0 + 2 * e 1) - 1) * tCoord ^ e 1, ?_⟩
  rw [flipPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hle := hp e he
  rw [monomial_eq_s_t]
  have h0 : flipExp n e 0 = (n - (e 0 + 2 * e 1) - 1) + 1 := by
    simp only [flipExp, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
  have h1 : flipExp n e 1 = e 1 := by simp [flipExp]
  rw [h0, h1, pow_succ]; ring

private lemma chart_ring_noetherian (b : Bool) : IsNoetherianRing Γ(surfX, chartOpen b) := by
  let eIso : (chartOpen b : Scheme.{0}) ≅ A2 :=
    (IsOpenImmersion.isoOfRangeEq (surfι b) (chartOpen b).ι
      (by rw [Scheme.Opens.range_ι]; rfl)).symm
  let eRing : Poly2 ≃+* Γ(surfX, chartOpen b) :=
    (Scheme.ΓSpecIso (CommRingCat.of Poly2)).symm.commRingCatIsoToRingEquiv.trans
      ((Scheme.Γ.mapIso eIso.op).commRingCatIsoToRingEquiv.trans
        (chartOpen b).topIso.commRingCatIsoToRingEquiv)
  have _ : IsNoetherianRing Poly2 := MvPolynomial.isNoetherianRing
  exact isNoetherianRing_of_ringEquiv Poly2 eRing

private instance surfX_locallyNoetherian : IsLocallyNoetherian surfX :=
  isLocallyNoetherian_of_affine_cover
    (S := fun b : Bool => (⟨chartOpen b, chartOpen_isAffine b⟩ : surfX.affineOpens))
    (top_le_iff.mp fun x _ => Opens.mem_iSup.mpr <| (chartOpen_cover x).elim
      (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩))
    chart_ring_noetherian

private instance surfX_isNoetherian : IsNoetherian surfX := ⟨⟩

private lemma mem_a2_basicOpen (q : Poly2) (z : A2) :
    z ∈ A2.basicOpen (eTopA2 q) ↔ q ∉ z.asIdeal := by
  have hmb : z ∈ A2.basicOpen (eTopA2 q) ↔
      IsUnit (StructureSheaf.toStalk Poly2 z q) :=
    A2.toRingedSpace.mem_basicOpen (eTopA2 q) z trivial
  rw [hmb]
  let _ : z.asIdeal.IsPrime := z.isPrime
  let _ : Algebra Poly2 ((structurePresheafInCommRingCat Poly2).stalk z) :=
    (StructureSheaf.toStalk Poly2 z).hom.toAlgebra
  let e : Localization.AtPrime z.asIdeal ≃+* (structurePresheafInCommRingCat Poly2).stalk z :=
    (StructureSheaf.stalkIso Poly2 z).toRingEquiv
  have he : e (algebraMap Poly2 (Localization.AtPrime z.asIdeal) q) =
      StructureSheaf.toStalk Poly2 z q :=
    (StructureSheaf.stalkIso Poly2 z).commutes q
  have hiu : IsUnit (StructureSheaf.toStalk Poly2 z q) ↔
      IsUnit (algebraMap Poly2 (Localization.AtPrime z.asIdeal) q) :=
    ⟨fun h => by
      have h1 := h.map e.symm.toRingHom.toMonoidHom
      change IsUnit (e.symm _) at h1; rwa [← he, e.symm_apply_apply] at h1,
     fun h => by
      have h1 := h.map e.toRingHom.toMonoidHom
      change IsUnit (e _) at h1; rwa [he] at h1⟩
  rw [hiu]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime z.asIdeal) z.asIdeal q

private lemma surfL_isAmple : IsAmple (lineBundleK 1) := by
  refine ⟨surfL_isLineBundle, surfX_compact, fun U x hx => ?_⟩
  rcases chartOpen_cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · let s0 : Set (PrimeSpectrum Poly2) := {z : A2 | z ∈ w0 U}
    obtain ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, hyg, hgU⟩ :=
      (PrimeSpectrum.isBasis_basic_opens (R := Poly2)).exists_subset_of_mem_open
        (show y ∈ s0 from hx) (w0 U).2
    have hmem : ∀ z : A2, z ∈ A2.basicOpen (eTopA2 p) ↔
        z ∈ (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum Poly2)) :=
      fun z => mem_a2_basicOpen p z
    let n : ℕ := p.support.sup (fun e => e 0 + 2 * e 1) + 1
    have hn : 1 ≤ n := Nat.succ_pos _
    have hp1 : ∀ e ∈ p.support, e 0 + 2 * e 1 + 1 ≤ n := fun e he =>
      Nat.succ_le_succ (Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + 2 * e 1) he)
    have hp : ∀ e ∈ p.support, e 0 + 2 * e 1 ≤ n := fun e he => le_of_lt (hp1 e he)
    let σ := mkGlobalSec n p hp
    let V : surfX.Opens := surfι false ''ᵁ A2.basicOpen (eTopA2 p)
    have hVset : (V : Set surfX) = nonvanishingSet (lineBundleK (n : ℤ)) σ := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ((nonvanishingSet_mkGlobalSec n p hp).1 w).mpr hw
      · intro hz
        rcases chartOpen_cover z with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact ⟨w, ((nonvanishingSet_mkGlobalSec n p hp).1 w).mp hz, rfl⟩
        · have hw := ((nonvanishingSet_mkGlobalSec n p hp).2 w).mp hz
          obtain ⟨q, hq⟩ := flipPoly_dvd_sCoord n p hp1
          rw [hq, show eTopA2 (sCoord * q) = eTopA2 sCoord * eTopA2 q from map_mul eTopA2Equiv _ _, A2.basicOpen_mul] at hw
          have hwDs : w ∈ (surfι true ⁻¹ᵁ chartOpen false : A2.Opens) :=
            preimage_chartOpen_tf.symm ▸ hw.1
          obtain ⟨w', hw'⟩ := hwDs
          change surfι false w' = surfι true w at hw'
          rw [← hw'] at hz ⊢
          exact ⟨w', ((nonvanishingSet_mkGlobalSec n p hp).1 w').mp hz, rfl⟩
    refine ⟨n, lineBundleK (n : ℤ), σ, V, hn, surfL_isTensorPower (n : ℤ), hVset,
      ⟨y, (hmem y).mpr hyg, rfl⟩, ?_,
      ((isAffineOpen_top A2).basicOpen (eTopA2 p)).image_of_isOpenImmersion (surfι false)⟩
    rintro _ ⟨w, hw, rfl⟩; exact hgU ((hmem w).mp hw)
  · let s1 : Set (PrimeSpectrum Poly2) := {z : A2 | z ∈ w1 U}
    obtain ⟨_, ⟨_, ⟨p1, rfl⟩, rfl⟩, hyg, hgU⟩ :=
      (PrimeSpectrum.isBasis_basic_opens (R := Poly2)).exists_subset_of_mem_open
        (show y ∈ s1 from hx) (w1 U).2
    have hmem1 : ∀ z : A2, z ∈ A2.basicOpen (eTopA2 p1) ↔
        z ∈ (PrimeSpectrum.basicOpen p1 : Set (PrimeSpectrum Poly2)) :=
      fun z => mem_a2_basicOpen p1 z
    let n : ℕ := p1.support.sup (fun e => e 0 + 2 * e 1) + 1
    have hn : 1 ≤ n := Nat.succ_pos _
    have hp1_1 : ∀ e ∈ p1.support, e 0 + 2 * e 1 + 1 ≤ n := fun e he =>
      Nat.succ_le_succ (Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + 2 * e 1) he)
    have hp1_le : ∀ e ∈ p1.support, e 0 + 2 * e 1 ≤ n := fun e he => le_of_lt (hp1_1 e he)
    let p0 : Poly2 := flipPoly n p1
    have hp0_le : ∀ e' ∈ p0.support, e' 0 + 2 * e' 1 ≤ n := by
      intro e' he'
      have hne0 : ∑ e ∈ p1.support,
          MvPolynomial.coeff e' (MvPolynomial.monomial (flipExp n e) (MvPolynomial.coeff e p1)) ≠ 0 := by
        rw [← MvPolynomial.coeff_sum]; exact MvPolynomial.mem_support_iff.mp he'
      obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      have h : flipExp n e = e' := by
        exact eq_of_coeff_monomial_ne_zero hne
      subst h
      have hle := hp1_le e he
      simp only [flipExp, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
    have hflip0 : flipPoly n p0 = p1 := flipPoly_invol n p1 hp1_le
    let σ := mkGlobalSec n p0 hp0_le
    let V : surfX.Opens := surfι true ''ᵁ A2.basicOpen (eTopA2 p1)
    have hVset : (V : Set surfX) = nonvanishingSet (lineBundleK (n : ℤ)) σ := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ((nonvanishingSet_mkGlobalSec n p0 hp0_le).2 w).mpr (by rwa [hflip0])
      · intro hz
        rcases chartOpen_cover z with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · have hw := ((nonvanishingSet_mkGlobalSec n p0 hp0_le).1 w).mp hz
          obtain ⟨q, hq⟩ := flipPoly_dvd_sCoord n p1 hp1_1
          change w ∈ A2.basicOpen (eTopA2 (flipPoly n p1)) at hw
          rw [hq, show eTopA2 (sCoord * q) = eTopA2 sCoord * eTopA2 q from map_mul eTopA2Equiv _ _, A2.basicOpen_mul] at hw
          have hwDs : w ∈ (surfι false ⁻¹ᵁ chartOpen true : A2.Opens) :=
            preimage_chartOpen_ft.symm ▸ hw.1
          obtain ⟨w', hw'⟩ := hwDs
          change surfι true w' = surfι false w at hw'
          rw [← hw'] at hz ⊢
          have hw'' := ((nonvanishingSet_mkGlobalSec n p0 hp0_le).2 w').mp hz
          rw [hflip0] at hw''
          exact ⟨w', hw'', rfl⟩
        · have hw := ((nonvanishingSet_mkGlobalSec n p0 hp0_le).2 w).mp hz
          rw [hflip0] at hw
          exact ⟨w, hw, rfl⟩
    refine ⟨n, lineBundleK (n : ℤ), σ, V, hn, surfL_isTensorPower (n : ℤ), hVset,
      ⟨y, (hmem1 y).mpr hyg, rfl⟩, ?_,
      ((isAffineOpen_top A2).basicOpen (eTopA2 p1)).image_of_isOpenImmersion (surfι true)⟩
    rintro _ ⟨w, hw, rfl⟩; exact hgU ((hmem1 w).mp hw)

private noncomputable local instance instPolyGraded (d : ℕ) :
    GradedAlgebra (polyGrading d) :=
  MvPolynomial.gradedAlgebra

private noncomputable abbrev AwayX (d : ℕ) (i : Fin d) : Type :=
  HomogeneousLocalization.Away (polyGrading d) (MvPolynomial.X i)

private lemma mem_grad_X (d : ℕ) (i : Fin d) :
    (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ∈ polyGrading d 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i)).mpr
    (MvPolynomial.isHomogeneous_X ℂ i)

private lemma mem_grad_X_smul (d : ℕ) (j : Fin d) :
    (MvPolynomial.X j : MvPolynomial (Fin d) ℂ) ∈ polyGrading d (1 • 1) :=
  (one_smul ℕ (1 : ℕ)).symm ▸ mem_grad_X d j

private lemma mem_grad_C_smul (d : ℕ) (c : ℂ) :
    (MvPolynomial.C c : MvPolynomial (Fin d) ℂ) ∈ polyGrading d (0 • 1) :=
  (zero_smul ℕ (1 : ℕ)).symm ▸
    (MvPolynomial.mem_homogeneousSubmodule 0 (MvPolynomial.C c)).mpr
      (MvPolynomial.isHomogeneous_C (Fin d) c)

private noncomputable def ratioAway (d : ℕ) (i j : Fin d) : AwayX d i :=
  HomogeneousLocalization.Away.mk (polyGrading d) (mem_grad_X d i) 1
    (MvPolynomial.X j) (mem_grad_X_smul d j)

private noncomputable def constAway (d : ℕ) (i : Fin d) (c : ℂ) : AwayX d i :=
  HomogeneousLocalization.Away.mk (polyGrading d) (mem_grad_X d i) 0
    (MvPolynomial.C c) (mem_grad_C_smul d c)

private lemma mvX_ne_zero (d : ℕ) (i : Fin d) :
    (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h
  simp [MvPolynomial.coeff_X] at this

private lemma pow_X_eq_deg {d : ℕ} {i : Fin d} {m : ℕ}
    {g : MvPolynomial (Fin d) ℂ} (hg1 : g ∈ polyGrading d m)
    (hg2 : g ∈ Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin d) ℂ)) :
    g = MvPolynomial.X i ^ m := by
  obtain ⟨r, rfl⟩ := hg2
  have hhom : (MvPolynomial.X i ^ r : MvPolynomial (Fin d) ℂ).IsHomogeneous m :=
    (MvPolynomial.mem_homogeneousSubmodule m _).mp hg1
  have hr : (MvPolynomial.X i ^ r : MvPolynomial (Fin d) ℂ).IsHomogeneous r := by
    simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow r
  have hne : (MvPolynomial.X i ^ r : MvPolynomial (Fin d) ℂ) ≠ 0 :=
    pow_ne_zero r (mvX_ne_zero d i)
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne)
  have he' := MvPolynomial.mem_support_iff.mp he
  rw [(hr he').symm.trans (hhom he')]

private noncomputable def awayLocLift (d : ℕ) (i : Fin d) {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin d → R) (u : Rˣ) (hu : (u : R) = v i) :
    Localization.Away (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) →+* R :=
  IsLocalization.Away.lift (x := (MvPolynomial.X i : MvPolynomial (Fin d) ℂ))
    (g := (MvPolynomial.aeval (fun j : Fin d => v j * (↑u⁻¹ : R))).toRingHom)
    (by
      change IsUnit (MvPolynomial.aeval (fun j : Fin d => v j * (↑u⁻¹ : R)) (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, ← hu, Units.mul_inv]; exact isUnit_one)

private noncomputable abbrev powXSub (d : ℕ) (i : Fin d) :
    Submonoid (MvPolynomial (Fin d) ℂ) :=
  Submonoid.powers (MvPolynomial.X i)

private noncomputable def mkLocX {d : ℕ} {i : Fin d}
    (f : MvPolynomial (Fin d) ℂ) (t : powXSub d i) :
    Localization (powXSub d i) :=
  Localization.mk f t

private lemma awayLocLift_map (d : ℕ) (i : Fin d) {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin d → R) (u : Rˣ) (hu : (u : R) = v i) (p : MvPolynomial (Fin d) ℂ) :
    awayLocLift d i v u hu
      (algebraMap (MvPolynomial (Fin d) ℂ) (Localization (powXSub d i)) p) =
      MvPolynomial.aeval (fun j : Fin d => v j * (↑u⁻¹ : R)) p :=
  IsLocalization.lift_eq (M := powXSub d i) _ p

private lemma awayLocLift_mk (d : ℕ) (i : Fin d) {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin d → R) (u : Rˣ) (hu : (u : R) = v i)
    (f : MvPolynomial (Fin d) ℂ) (r : ℕ) :
    awayLocLift d i v u hu
      (Localization.mk f (⟨MvPolynomial.X i ^ r, r, rfl⟩ : powXSub d i)) =
      MvPolynomial.aeval (fun j : Fin d => v j * (↑u⁻¹ : R)) f := by
  have hcancel : mkLocX (d := d) (i := i) f ⟨MvPolynomial.X i ^ r, r, rfl⟩ *
      algebraMap (MvPolynomial (Fin d) ℂ) (Localization (powXSub d i)) (MvPolynomial.X i ^ r) =
      algebraMap (MvPolynomial (Fin d) ℂ) (Localization (powXSub d i)) f := by
    change mkLocX (d := d) (i := i) f ⟨MvPolynomial.X i ^ r, r, rfl⟩ *
      mkLocX (d := d) (i := i) (MvPolynomial.X i ^ r) 1 = mkLocX (d := d) (i := i) f 1
    dsimp only [mkLocX]
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by dsimp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, mul_one]; ring⟩
  have h1 := congrArg (awayLocLift d i v u hu) hcancel
  rw [map_mul, awayLocLift_map, awayLocLift_map, map_pow, MvPolynomial.aeval_X,
    ← hu, Units.mul_inv, one_pow, mul_one] at h1
  exact h1

private noncomputable def awayEval (d : ℕ) (i : Fin d) {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin d → R) (u : Rˣ) (hu : (u : R) = v i) : AwayX d i →+* R where
  toFun q := awayLocLift d i v u hu q.val
  map_one' := by rw [HomogeneousLocalization.val_one, map_one]
  map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
  map_mul' a b := by rw [HomogeneousLocalization.val_mul, map_mul]
  map_add' a b := by rw [HomogeneousLocalization.val_add, map_add]

private lemma awayEval_ratio (d : ℕ) (i j : Fin d) {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin d → R) (u : Rˣ) (hu : (u : R) = v i) :
    awayEval d i v u hu (ratioAway d i j) = v j * (↑u⁻¹ : R) := by
  change awayLocLift d i v u hu
    (Localization.mk (MvPolynomial.X j) (⟨MvPolynomial.X i ^ 1, 1, rfl⟩ : Submonoid.powers (MvPolynomial.X i))) = _
  rw [awayLocLift_mk, MvPolynomial.aeval_X]

private lemma awayEval_const (d : ℕ) (i : Fin d) (c : ℂ) {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin d → R) (u : Rˣ) (hu : (u : R) = v i) :
    awayEval d i v u hu (constAway d i c) = algebraMap ℂ R c := by
  change awayLocLift d i v u hu
    (Localization.mk (MvPolynomial.C c) (⟨MvPolynomial.X i ^ 0, 0, rfl⟩ : Submonoid.powers (MvPolynomial.X i))) = _
  rw [awayLocLift_mk, MvPolynomial.aeval_C]

private lemma constAway_val (d : ℕ) (i : Fin d) (c : ℂ) :
    (constAway d i c).val =
      Localization.mk (MvPolynomial.C c) (1 : Submonoid.powers (MvPolynomial.X i)) := by
  have hs : (⟨MvPolynomial.X i ^ 0, 0, rfl⟩ : powXSub d i) = 1 :=
    Subtype.ext (pow_zero _)
  exact congrArg (mkLocX (d := d) (i := i) (MvPolynomial.C c)) hs

private lemma ratioAway_val (d : ℕ) (i j : Fin d) :
    (ratioAway d i j).val =
      Localization.mk (MvPolynomial.X j)
        (⟨MvPolynomial.X i, 1, pow_one _⟩ : Submonoid.powers (MvPolynomial.X i)) := by
  have hs : (⟨MvPolynomial.X i ^ 1, 1, rfl⟩ : powXSub d i) =
      ⟨MvPolynomial.X i, 1, pow_one _⟩ := Subtype.ext (pow_one _)
  exact congrArg (mkLocX (d := d) (i := i) (MvPolynomial.X j)) hs

private lemma awayX_induction {d : ℕ} {i : Fin d} {P : AwayX d i → Prop}
    (hconst : ∀ c : ℂ, P (constAway d i c))
    (hratio : ∀ j : Fin d, P (ratioAway d i j))
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) :
    ∀ q : AwayX d i, P q := by
  have hc1 : constAway d i 1 = 1 := HomogeneousLocalization.val_injective _ <| by
    rw [constAway_val, map_one, HomogeneousLocalization.val_one, Localization.mk_one]
  have hc0 : constAway d i 0 = 0 := HomogeneousLocalization.val_injective _ <| by
    rw [constAway_val, map_zero, HomogeneousLocalization.val_zero, Localization.mk_zero]
  have hcm1 : constAway d i (-1) = -1 := eq_neg_of_add_eq_zero_left <|
    HomogeneousLocalization.val_injective _ <| by
      rw [HomogeneousLocalization.val_add, constAway_val, HomogeneousLocalization.val_one,
        HomogeneousLocalization.val_zero, ← Localization.mk_one, Localization.add_mk_self,
        map_neg, map_one, neg_add_cancel, Localization.mk_zero]
  let S : Subring (AwayX d i) :=
    { carrier := { q | P q }
      one_mem' := hc1 ▸ hconst 1
      zero_mem' := hc0 ▸ hconst 0
      mul_mem' := hmul _ _
      add_mem' := hadd _ _
      neg_mem' := fun {a} ha => by
        have heq : -a = -1 * a := (neg_one_mul a).symm; exact heq ▸ hmul (-1) a (hcm1 ▸ hconst (-1)) ha }
  intro q
  refine Quotient.inductionOn' q fun z => ?_
  have hzd : z.den.1 = MvPolynomial.X i ^ z.deg := pow_X_eq_deg z.den.2 z.den_mem
  have hhom : z.num.1.IsHomogeneous z.deg :=
    (MvPolynomial.mem_homogeneousSubmodule z.deg _).mp z.num.2
  have hq_eq : (HomogeneousLocalization.mk z : AwayX d i) =
      ∑ e ∈ z.num.1.support,
        constAway d i (MvPolynomial.coeff e z.num.1) *
          ∏ j : Fin d, ratioAway d i j ^ e j := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mk]
    let vr : AwayX d i →+* Localization.Away (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) :=
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_zero' := HomogeneousLocalization.val_zero
        map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
        map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
    change (HomogeneousLocalization.mk z : AwayX d i).val = vr _
    simp only [map_sum, map_mul, map_prod, map_pow]
    simp only [vr, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, constAway_val, ratioAway_val]
    have hterm : ∀ e ∈ z.num.1.support,
        Localization.mk (MvPolynomial.C (MvPolynomial.coeff e z.num.1))
          (1 : Submonoid.powers (MvPolynomial.X i)) *
          ∏ j : Fin d, (Localization.mk (MvPolynomial.X j)
            (⟨MvPolynomial.X i, 1, pow_one _⟩ : Submonoid.powers (MvPolynomial.X i))) ^ e j =
        Localization.mk (MvPolynomial.monomial e (MvPolynomial.coeff e z.num.1))
          ⟨z.den.1, z.den_mem⟩ := by
      intro e he
      have hdeg : ∑ j : Fin d, e j = z.deg := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
          hhom (MvPolynomial.mem_support_iff.mp he)
      have hprod : (∏ j : Fin d, (mkLocX (d := d) (i := i) (MvPolynomial.X j)
            ⟨MvPolynomial.X i, 1, pow_one _⟩) ^ e j) =
          mkLocX (d := d) (i := i) (∏ j : Fin d, MvPolynomial.X j ^ e j)
            ⟨MvPolynomial.X i ^ (∑ j : Fin d, e j), ∑ j : Fin d, e j, rfl⟩ := by
        dsimp only [mkLocX]
        simp only [Localization.mk_pow]
        have : ∀ (I : Finset (Fin d)),
            (∏ j ∈ I, mkLocX (d := d) (i := i) (MvPolynomial.X j ^ e j)
              (⟨MvPolynomial.X i, 1, pow_one _⟩ ^ e j : powXSub d i)) =
            mkLocX (d := d) (i := i) (∏ j ∈ I, MvPolynomial.X j ^ e j)
              ⟨MvPolynomial.X i ^ (∑ j ∈ I, e j), ∑ j ∈ I, e j, rfl⟩ := by
          dsimp only [mkLocX]
          intro I; induction I using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, ih, Localization.mk_mul, Finset.prod_insert ha]
            congr 1; apply Subtype.ext
            simp [Finset.sum_insert ha, pow_add]
        exact this Finset.univ
      dsimp only [mkLocX] at hprod; rw [hprod, Localization.mk_mul]
      congr 1
      · rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      · apply Subtype.ext; dsimp only; rw [one_mul, hdeg, hzd]
    rw [Finset.sum_congr rfl hterm]
    have hsum_mk : ∀ (I : Finset (Fin d →₀ ℕ)) (f : (Fin d →₀ ℕ) → MvPolynomial (Fin d) ℂ)
        (s : Submonoid.powers (MvPolynomial.X i)),
        (∑ e ∈ I, Localization.mk (f e) s) = Localization.mk (∑ e ∈ I, f e) s := by
      intro I f s; classical
      induction I using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, ih, Localization.add_mk_self, Finset.sum_insert ha]
    rw [hsum_mk, ← z.num.1.as_sum]; rfl
  change HomogeneousLocalization.mk z ∈ S
  rw [hq_eq]
  exact sum_mem fun e _ => S.mul_mem (hconst _)
    (prod_mem fun j _ => pow_mem (show ratioAway d i j ∈ S from hratio j) (e j))

private lemma awayX_ringHom_ext {d : ℕ} {i : Fin d} {R : Type} [CommRing R]
    {f g : AwayX d i →+* R}
    (hc : ∀ c : ℂ, f (constAway d i c) = g (constAway d i c))
    (hr : ∀ j : Fin d, f (ratioAway d i j) = g (ratioAway d i j)) :
    f = g :=
  RingHom.ext <| awayX_induction hc hr
    (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun a b ha hb => by rw [map_mul, map_mul, ha, hb])

-- Chart section ring iso & pointwise section value on ProjectiveSpectrum:
private noncomputable def projChartSectionIso (d : ℕ) (i : Fin d) :
    CommRingCat.of (AwayX d i) ≅ Γ(projSpace d, projBasicOpen d i) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AwayX d i))).symm ≪≫
    { hom := (projChartIso d i).hom.appTop
      inv := (projChartIso d i).inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop] } ≪≫
    (projBasicOpen d i).topIso

private noncomputable def projChartRingEquiv (d : ℕ) (i : Fin d) :
    AwayX d i ≃+* Γ(projSpace d, projBasicOpen d i) :=
  (projChartSectionIso d i).commRingCatIsoToRingEquiv

private lemma projChartRingEquiv_apply (d : ℕ) (i : Fin d) (q : AwayX d i) :
    projChartRingEquiv d i q = projChartSection d i q := rfl

private lemma projChartSection_val (d : ℕ) (i : Fin d) (q : AwayX d i)
    (x : projBasicOpen d i) :
    letI : x.1.asHomogeneousIdeal.toIdeal.IsPrime := x.1.isPrime
    ((projChartSection d i q).1 x).val =
      Localization.liftOn q.val
        (fun a b => Localization.mk a
          (⟨b.1, Submonoid.powers_le.mpr (show MvPolynomial.X i ∈
            x.1.asHomogeneousIdeal.toIdeal.primeCompl from x.2) b.2⟩ :
            x.1.asHomogeneousIdeal.toIdeal.primeCompl))
        (fun h => by
          rw [Localization.mk_eq_mk_iff]
          rw [Localization.r_iff_exists] at h ⊢
          obtain ⟨s, hs⟩ := h
          exact ⟨⟨s.1, Submonoid.powers_le.mpr (show MvPolynomial.X i ∈
            x.1.asHomogeneousIdeal.toIdeal.primeCompl from x.2) s.2⟩, hs⟩) := by
  let _ : x.1.asHomogeneousIdeal.toIdeal.IsPrime := x.1.isPrime
  have hsec : projChartSection d i q =
      ProjectiveSpectrum.Proj.awayToSection (polyGrading d) (MvPolynomial.X i) q := by
    have hts : ∀ {Y : Scheme.{0}} {A : CommRingCat.{0}} (β : A ⟶ Γ(Y, ⊤)),
        (Scheme.ΓSpecIso A).inv ≫ (Y.toSpecΓ ≫ Spec.map β).appTop = β := fun {Y A} β => by
      have hnat := (Scheme.ΓSpecIso_inv_naturality β).symm
      have hg : (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ Y.toSpecΓ.appTop = 𝟙 Γ(Y, ⊤) := by simp
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, hnat, Category.assoc, hg, Category.comp_id]
    let U := projBasicOpen d i
    let s := ProjectiveSpectrum.Proj.awayToSection (polyGrading d) (MvPolynomial.X i)
    have hhom : (projChartIso d i).hom =
        Proj.basicOpenToSpec (polyGrading d) (MvPolynomial.X i) := rfl
    have hts2 : ∀ {Y : Scheme.{0}} (O : Y.Opens) {A : CommRingCat.{0}} (β : A ⟶ Γ(Y, O)),
        (Scheme.ΓSpecIso A).inv ≫ (O.toSpecΓ ≫ Spec.map β).appTop ≫ O.topIso.hom = β :=
      fun {Y} O {A} β => by
        rw [Scheme.Opens.toSpecΓ, Category.assoc, ← Spec.map_comp, ← Category.assoc,
          hts (β ≫ O.topIso.inv), Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h1 := ConcreteCategory.congr_hom (hts2 U s) q
    exact h1
  rw [hsec]
  refine (ProjectiveSpectrum.Proj.awayToSection_apply (polyGrading d) (MvPolynomial.X i) q x).trans ?_
  refine Localization.induction_on q.val fun ⟨a, b⟩ => ?_
  rw [Localization.liftOn_mk, Localization.mk_eq_mk', IsLocalization.map_mk',
    ← Localization.mk_eq_mk']; rfl

private lemma projConstSection_compat (d : ℕ) (c : ℂ) (i j : Fin d) :
    (projSpace d).presheaf.map
        (homOfLE (inf_le_left : projBasicOpen d i ⊓ projBasicOpen d j ≤ _)).op
        (projConstSection d i c) =
    (projSpace d).presheaf.map
        (homOfLE (inf_le_right : projBasicOpen d i ⊓ projBasicOpen d j ≤ _)).op
        (projConstSection d j c) := by
  apply Subtype.ext; funext x
  have hval : ∀ (a : Fin d) (ha : x.1 ∈ projBasicOpen d a),
      ((projConstSection d a c).1 ⟨x.1, ha⟩).val =
        Localization.mk (MvPolynomial.C c) 1 := fun a ha => by
    change ((projChartSection d a (constAway d a c)).1 ⟨x.1, ha⟩).val = _
    exact (projChartSection_val d a (constAway d a c) ⟨x.1, ha⟩).trans (by rw [constAway_val, Localization.liftOn_mk]; rfl)
  exact HomogeneousLocalization.val_injective _
    ((hval i x.2.1).trans (hval j x.2.2).symm)

private lemma projCoordRatio_cocycle (d : ℕ) (i j l : Fin d) :
    (projSpace d).presheaf.map
        (homOfLE (inf_le_right : projBasicOpen d i ⊓ projBasicOpen d j ≤ _)).op
        (projCoordRatio d j l) *
      (projSpace d).presheaf.map
        (homOfLE (inf_le_left : projBasicOpen d i ⊓ projBasicOpen d j ≤ _)).op
        (projCoordRatio d i j) =
    (projSpace d).presheaf.map
        (homOfLE (inf_le_left : projBasicOpen d i ⊓ projBasicOpen d j ≤ _)).op
        (projCoordRatio d i l) := by
  apply Subtype.ext; funext x
  have hval : ∀ (a b : Fin d) (ha : x.1 ∈ projBasicOpen d a),
      ((projCoordRatio d a b).1 ⟨x.1, ha⟩).val =
        Localization.mk (MvPolynomial.X b)
          ⟨MvPolynomial.X a, (ProjectiveSpectrum.mem_basicOpen (polyGrading d)
            (MvPolynomial.X a) x.1).mp ha⟩ := fun a b ha => by
    change ((projChartSection d a (ratioAway d a b)).1 ⟨x.1, ha⟩).val = _
    exact (projChartSection_val d a (ratioAway d a b) ⟨x.1, ha⟩).trans (by rw [ratioAway_val, Localization.liftOn_mk])
  apply HomogeneousLocalization.val_injective
  change (((projCoordRatio d j l).1 ⟨x.1, x.2.2⟩) *
      ((projCoordRatio d i j).1 ⟨x.1, x.2.1⟩)).val =
    ((projCoordRatio d i l).1 ⟨x.1, x.2.1⟩).val
  rw [HomogeneousLocalization.val_mul]
  rw [hval j l x.2.2, hval i j x.2.1, hval i l x.2.1, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by dsimp only [OneMemClass.coe_one, Submonoid.coe_mul]; ring⟩

private lemma projCoordRatio_self (d : ℕ) (i : Fin d) :
    projCoordRatio d i i = 1 := by
  change projChartRingEquiv d i (ratioAway d i i) = 1
  rw [← map_one (projChartRingEquiv d i)]; congr 1
  apply HomogeneousLocalization.val_injective
  rw [ratioAway_val, HomogeneousLocalization.val_one]; exact Localization.mk_self (⟨MvPolynomial.X i, 1, pow_one _⟩ : powXSub d i)

private lemma basicOpen_projCoordRatio (d : ℕ) (i j : Fin d) :
    (projSpace d).basicOpen (projCoordRatio d i j) =
      projBasicOpen d i ⊓ projBasicOpen d j := by
  ext x; constructor
  · intro hx
    have _ : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have hxi : x ∈ projBasicOpen d i := (projSpace d).basicOpen_le _ hx
    refine ⟨hxi, ?_⟩
    have hu : IsUnit ((projSpace d).presheaf.germ (projBasicOpen d i) x hxi
        (projCoordRatio d i j)) :=
      ((projSpace d).mem_basicOpen (projCoordRatio d i j) x hxi).mp hx
    have hu' : IsUnit ((Proj.stalkIso' (polyGrading d) x)
        ((projSpace d).presheaf.germ (projBasicOpen d i) x hxi (projCoordRatio d i j))) :=
      hu.map (Proj.stalkIso' (polyGrading d) x).toRingHom.toMonoidHom
    have hgerm : (Proj.stalkIso' (polyGrading d) x)
        ((projSpace d).presheaf.germ (projBasicOpen d i) x hxi (projCoordRatio d i j)) =
        (projCoordRatio d i j).1 ⟨x, hxi⟩ :=
      Proj.stalkIso'_germ (polyGrading d) (projBasicOpen d i) x hxi (projCoordRatio d i j)
    rw [hgerm] at hu'
    obtain ⟨w, hw⟩ := hu'
    have hmul := congrArg HomogeneousLocalization.val (Units.mul_inv w)
    rw [hw, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one] at hmul
    have hr : ((projCoordRatio d i j).1 ⟨x, hxi⟩).val =
        Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i, hxi⟩ := by
      change ((projChartSection d i (ratioAway d i j)).1 ⟨x, hxi⟩).val = _
      exact (projChartSection_val d i (ratioAway d i j) ⟨x, hxi⟩).trans (by rw [ratioAway_val, Localization.liftOn_mk])
    rw [hr] at hmul
    obtain ⟨a, b, hb⟩ : ∃ (a : MvPolynomial (Fin d) ℂ)
        (b : x.asHomogeneousIdeal.toIdeal.primeCompl),
        (↑w⁻¹ : HomogeneousLocalization.AtPrime (polyGrading d)
          x.asHomogeneousIdeal.toIdeal).val = Localization.mk a b := by
      refine Quotient.inductionOn' (↑w⁻¹ : HomogeneousLocalization.AtPrime (polyGrading d)
        x.asHomogeneousIdeal.toIdeal) fun z => ⟨z.num.1, ⟨z.den.1, z.den_mem⟩, rfl⟩
    have hone : (1 : Localization x.asHomogeneousIdeal.toIdeal.primeCompl) = Localization.mk 1 1 := Localization.mk_one.symm
    rw [hb, Localization.mk_mul, hone, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists] at hmul
    obtain ⟨c, hc⟩ := hmul
    have hc' : (c : MvPolynomial (Fin d) ℂ) * (MvPolynomial.X i * b.1) =
        (c : MvPolynomial (Fin d) ℂ) * (MvPolynomial.X j * a) := by
      change (c : MvPolynomial (Fin d) ℂ) * (1 * (MvPolynomial.X j * a)) =
        (c : MvPolynomial (Fin d) ℂ) * (MvPolynomial.X i * b.1 * 1) at hc
      linear_combination -hc
    intro hxj
    change MvPolynomial.X j ∈ x.asHomogeneousIdeal.toIdeal at hxj
    have hmem : (c : MvPolynomial (Fin d) ℂ) * (MvPolynomial.X i * b.1) ∈
        x.asHomogeneousIdeal.toIdeal := by
      rw [hc']
      exact x.asHomogeneousIdeal.toIdeal.mul_mem_left c
        (x.asHomogeneousIdeal.toIdeal.mul_mem_right a hxj)
    exact (Submonoid.mul_mem _ c.2 (Submonoid.mul_mem _ hxi b.2)) hmem
  · rintro ⟨hxi, hxj⟩
    have hmul := projCoordRatio_cocycle d i j i
    rw [projCoordRatio_self, map_one] at hmul
    have hu : IsUnit ((projSpace d).presheaf.map
        (homOfLE (inf_le_left : projBasicOpen d i ⊓ projBasicOpen d j ≤ _)).op
        (projCoordRatio d i j)) :=
      ⟨⟨_, _, (mul_comm _ _).trans hmul, hmul⟩, rfl⟩
    have hxb : x ∈ (projSpace d).basicOpen ((projSpace d).presheaf.map
        (homOfLE (inf_le_left : projBasicOpen d i ⊓ projBasicOpen d j ≤ _)).op
        (projCoordRatio d i j)) := by
      rw [(projSpace d).basicOpen_of_isUnit hu]; exact ⟨hxi, hxj⟩
    rw [(projSpace d).basicOpen_res] at hxb
    exact hxb.2

private lemma projBasicOpen_iSup (d : ℕ) : (⨆ i : Fin d, projBasicOpen d i) = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hall
  have hmem : ∀ i : Fin d, MvPolynomial.X i ∈ x.asHomogeneousIdeal := fun i =>
    Classical.not_not.mp fun h => hall ⟨i, h⟩
  apply x.not_irrelevant_le
  intro f hf
  have h0 : MvPolynomial.coeff 0 f = 0 := by
    have hp0 : (DirectSum.decompose (polyGrading d) f 0 : MvPolynomial (Fin d) ℂ) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff (polyGrading d) f).mp hf
    have hsum : f = ∑ m ∈ (DirectSum.decompose (polyGrading d) f).support,
        ((DirectSum.decompose (polyGrading d) f m : polyGrading d m) :
          MvPolynomial (Fin d) ℂ) := by
      simpa using (DirectSum.sum_support_decompose (polyGrading d) f).symm
    have hc := congrArg (MvPolynomial.coeff 0) hsum
    rw [MvPolynomial.coeff_sum] at hc; rw [hc]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = 0
    · subst hm; rw [hp0, MvPolynomial.coeff_zero]
    · let fm : MvPolynomial (Fin d) ℂ := DirectSum.decompose (polyGrading d) f m
      have hfm : fm ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℂ m :=
        (DirectSum.decompose (polyGrading d) f m).2
      have hhom : fm.IsHomogeneous m := (MvPolynomial.mem_homogeneousSubmodule m fm).mp hfm
      by_contra hne; exact hm (by simpa using (hhom hne).symm)
  change f ∈ x.asHomogeneousIdeal.toIdeal
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hne : e ≠ 0 := by rintro rfl; exact MvPolynomial.mem_support_iff.mp he h0
  obtain ⟨i, hi⟩ : ∃ i : Fin d, 1 ≤ e i := by
    by_contra h; apply hne; ext i
    exact Nat.lt_one_iff.mp (Classical.not_not.mp fun h' => h ⟨i, by omega⟩)
  have hfac : MvPolynomial.monomial e (MvPolynomial.coeff e f) =
      MvPolynomial.X i *
        MvPolynomial.monomial (e - Finsupp.single i 1) (MvPolynomial.coeff e f) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    congr 2; apply Finsupp.ext; intro j
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases h : j = i
    · subst h; rw [if_pos rfl]; omega
    · rw [if_neg (Ne.symm h), zero_add, Nat.sub_zero]
  rw [hfac]; exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ (hmem i)

-- Canonical structure morphism projStruct d : projSpace d ⟶ Spec ℂ:
private noncomputable def projConstRingHom (d : ℕ) : ℂ →+* Γ(projSpace d, ⊤) := by
  let U := projBasicOpen d
  have hsup := projBasicOpen_iSup d
  let gl : ℂ → Γ(projSpace d, ⊤) := fun c =>
    (projSpace d).presheaf.map (eqToHom hsup.symm).op <|
      Classical.choose <| (projSpace d).sheaf.existsUnique_gluing U
        (fun i => projConstSection d i c) (projConstSection_compat d c)
  have hres : ∀ c i,
      (projSpace d).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op (gl c) =
        projConstSection d i c := fun c i => by
    dsimp only [gl]; rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]
    exact (Classical.choose_spec ((projSpace d).sheaf.existsUnique_gluing U
      (fun i => projConstSection d i c) (projConstSection_compat d c))).1 i
  have hext : ∀ a b : Γ(projSpace d, ⊤),
      (∀ i, (projSpace d).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op a =
            (projSpace d).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op b) → a = b := by
    intro a b hab
    have h := TopCat.Sheaf.eq_of_locally_eq (projSpace d).sheaf U
      ((projSpace d).presheaf.map (eqToHom hsup).op a)
      ((projSpace d).presheaf.map (eqToHom hsup).op b) fun i => by
        have hcomp : (projSpace d).presheaf.map (eqToHom hsup).op ≫
            (projSpace d).presheaf.map (Opens.leSupr U i).op =
            (projSpace d).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op := by
          rw [← CategoryTheory.Functor.map_comp]; rfl
        exact (ConcreteCategory.congr_hom hcomp a).trans
          ((hab i).trans (ConcreteCategory.congr_hom hcomp b).symm)
    have h' := congrArg ((projSpace d).presheaf.map (eqToHom hsup.symm).op) h
    simpa only [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans,
      eqToHom_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply] using h'
  have hc_hom : ∀ i : Fin d,
      projConstSection d i 1 = 1 ∧ projConstSection d i 0 = 0 ∧
      (∀ a b, projConstSection d i (a * b) = projConstSection d i a * projConstSection d i b) ∧
      (∀ a b, projConstSection d i (a + b) = projConstSection d i a + projConstSection d i b) := by
    intro i
    have hca : ∀ c, projConstSection d i c = projChartRingEquiv d i (constAway d i c) :=
      fun _ => rfl
    simp only [hca]
    have r1 : (1 : Γ(projSpace d, projBasicOpen d i)) = projChartRingEquiv d i 1 := (map_one _).symm
    have r0 : (0 : Γ(projSpace d, projBasicOpen d i)) = projChartRingEquiv d i 0 := (map_zero _).symm
    simp only [r1, r0, ← map_mul (projChartRingEquiv d i), ← map_add (projChartRingEquiv d i)]
    refine ⟨congrArg _ (HomogeneousLocalization.val_injective _ ?_),
      congrArg _ (HomogeneousLocalization.val_injective _ ?_),
      fun a b => congrArg _ (HomogeneousLocalization.val_injective _ ?_),
      fun a b => congrArg _ (HomogeneousLocalization.val_injective _ ?_)⟩
    · rw [constAway_val, map_one, HomogeneousLocalization.val_one, Localization.mk_one]
    · rw [constAway_val, map_zero, HomogeneousLocalization.val_zero, Localization.mk_zero]
    · rw [constAway_val, HomogeneousLocalization.val_mul, constAway_val, constAway_val,
        Localization.mk_mul, map_mul, mul_one]
    · rw [constAway_val, HomogeneousLocalization.val_add, constAway_val, constAway_val,
        Localization.add_mk_self, map_add]
  exact
    { toFun := gl
      map_one' := hext _ _ fun i => by rw [hres, map_one, (hc_hom i).1]
      map_zero' := hext _ _ fun i => by rw [hres, map_zero, (hc_hom i).2.1]
      map_mul' := fun a b => hext _ _ fun i => by
        rw [hres, map_mul, hres, hres, (hc_hom i).2.2.1]
      map_add' := fun a b => hext _ _ fun i => by
        rw [hres, map_add, hres, hres, (hc_hom i).2.2.2] }

private noncomputable def mkCHom {A : CommRingCat.{0}} (f : ℂ →+* A) :
    CommRingCat.of ℂ ⟶ A :=
  CommRingCat.ofHom f

private noncomputable def projConstHom (d : ℕ) :
    CommRingCat.of ℂ ⟶ Γ(projSpace d, ⊤) :=
  mkCHom (projConstRingHom d)

private noncomputable def projStruct (d : ℕ) : projSpace d ⟶ Spec (CommRingCat.of ℂ) :=
  (projSpace d).toSpecΓ ≫ Spec.map (projConstHom d)

private lemma isProjStructMap_projStruct (d : ℕ) : IsProjStructMap d (projStruct d) := by
  intro i c
  have heq : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (projStruct d).appTop =
      projConstHom d := by
    dsimp only [projStruct]
    have hnat := (Scheme.ΓSpecIso_inv_naturality (projConstHom d)).symm
    have hts := gammaSpec_inv_toSpecΓ (X := projSpace d)
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, hnat, Category.assoc, hts, Category.comp_id]
  have htop : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (projStruct d).appTop) c =
      projConstRingHom d c := (ConcreteCategory.congr_hom heq c).trans rfl
  change (projSpace d).presheaf.map (homOfLE (le_top : projBasicOpen d i ≤ ⊤)).op
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (projStruct d).appTop) c) = _
  rw [htop]
  let g := (projSpace d).sheaf.existsUnique_gluing (projBasicOpen d)
    (fun j => projConstSection d j c) (projConstSection_compat d c)
  change (projSpace d).presheaf.map (homOfLE (le_top : projBasicOpen d i ≤ ⊤)).op
    ((projSpace d).presheaf.map (eqToHom (projBasicOpen_iSup d).symm).op
      (Classical.choose g)) = _
  rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]
  exact (Classical.choose_spec g).1 i

-- Affine morphism into projSpace d via chart i:
private noncomputable def specToProjChart (d : ℕ) (i : Fin d) {R : Type} [CommRing R]
    (α : AwayX d i →+* R) : Spec (CommRingCat.of R) ⟶ (projBasicOpen d i : Scheme.{0}) :=
  Spec.map (CommRingCat.ofHom α) ≫ (projChartIso d i).inv

private noncomputable def specToProj (d : ℕ) (i : Fin d) {R : Type} [CommRing R]
    (α : AwayX d i →+* R) : Spec (CommRingCat.of R) ⟶ projSpace d :=
  specToProjChart d i α ≫ (projBasicOpen d i).ι

private lemma specToProj_mem_self (d : ℕ) (i : Fin d) {R : Type} [CommRing R]
    (α : AwayX d i →+* R) (x : Spec (CommRingCat.of R)) :
    x ∈ specToProj d i α ⁻¹ᵁ projBasicOpen d i :=
  ((specToProjChart d i α) x).2

private lemma topIso_comp_app_open {Z Y : Scheme.{0}} (O : Y.Opens)
    (g : Z ⟶ (O : Scheme.{0})) :
    O.topIso.hom ≫ (g ≫ O.ι).app O =
      g.appTop ≫ Z.presheaf.map (homOfLE (le_top : (g ≫ O.ι) ⁻¹ᵁ O ≤ ⊤)).op := by
  have hsub : O.ι ⁻¹ᵁ O = ⊤ := top_le_iff.mp fun z _ => z.2
  have h1 : ∀ x : Γ(O.toScheme, ⊤),
      O.ι.app O (O.topIso.hom x) = O.toScheme.presheaf.map (eqToHom hsub).op x := fun x => by
    rw [O.ι_app_self, O.topIso_hom]
    exact (ConcreteCategory.congr_hom (Y.presheaf.map_comp (eqToHom _).op (eqToHom _).op) x).symm.trans
      (congrArg (fun m => Y.presheaf.map m x) (Subsingleton.elim _ _))
  apply CommRingCat.hom_ext; ext x
  have ha : (g ≫ O.ι).app O (O.topIso.hom x) =
      g.app (O.ι ⁻¹ᵁ O) (O.toScheme.presheaf.map (eqToHom hsub).op x) :=
    congrArg (g.app (O.ι ⁻¹ᵁ O)) (h1 x)
  have hx := ConcreteCategory.congr_hom (g.naturality (eqToHom hsub).op) x
  exact ha.trans (hx.trans
    (congrArg (fun m => Z.presheaf.map m (g.app ⊤ x)) (Subsingleton.elim _ _)))

private lemma specToProj_app_chart (d : ℕ) (i : Fin d) {R : Type} [CommRing R]
    (α : AwayX d i →+* R) (q : AwayX d i) :
    (specToProj d i α).app (projBasicOpen d i) (projChartSection d i q) =
      (Spec (CommRingCat.of R)).presheaf.map
        (homOfLE (le_top : specToProj d i α ⁻¹ᵁ projBasicOpen d i ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (α q)) := by
  have hpre : specToProj d i α ⁻¹ᵁ projBasicOpen d i = ⊤ :=
    top_le_iff.mp fun x _ => specToProj_mem_self d i α x
  have h1 : (projBasicOpen d i).topIso.hom ≫ (specToProj d i α).app (projBasicOpen d i) =
      (specToProjChart d i α).appTop ≫
        (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre).op :=
    (topIso_comp_app_open (projBasicOpen d i) (specToProjChart d i α)).trans (by congr 2)
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of (AwayX d i))).inv ≫
      (projChartIso d i).hom.appTop ≫ (specToProjChart d i α).appTop =
      CommRingCat.ofHom α ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
    dsimp only [specToProjChart]
    rw [Scheme.Hom.comp_appTop, ← Category.assoc ((projChartIso d i).hom.appTop),
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.id_comp,
      ← Scheme.ΓSpecIso_inv_naturality]
  have hm : eqToHom hpre = homOfLE (le_top : specToProj d i α ⁻¹ᵁ projBasicOpen d i ≤ ⊤) :=
    Subsingleton.elim _ _
  rw [hm] at h1
  have h3 : ((Scheme.ΓSpecIso (CommRingCat.of (AwayX d i))).inv ≫
      (projChartIso d i).hom.appTop ≫ (projBasicOpen d i).topIso.hom) ≫
      (specToProj d i α).app (projBasicOpen d i) =
      (CommRingCat.ofHom α ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv) ≫
        (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op := by
    calc _ = (Scheme.ΓSpecIso _).inv ≫ (projChartIso d i).hom.appTop ≫
              ((projBasicOpen d i).topIso.hom ≫ (specToProj d i α).app _) := by
              simp only [Category.assoc]
      _ = ((Scheme.ΓSpecIso _).inv ≫ (projChartIso d i).hom.appTop ≫
              (specToProjChart d i α).appTop) ≫ (Spec _).presheaf.map (homOfLE le_top).op := by
              rw [h1]; simp only [Category.assoc]
      _ = _ := by rw [h2]
  have hq := ConcreteCategory.congr_hom h3 q
  change (specToProj d i α).app (projBasicOpen d i) (projChartSection d i q) = _ at hq
  exact hq

private lemma specToProj_preimage (d : ℕ) (i j : Fin d) {R : Type} [CommRing R]
    (α : AwayX d i →+* R) :
    specToProj d i α ⁻¹ᵁ projBasicOpen d j =
      (Spec (CommRingCat.of R)).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (α (ratioAway d i j))) := by
  have hpre_i : specToProj d i α ⁻¹ᵁ projBasicOpen d i = ⊤ :=
    top_le_iff.mp fun x _ => specToProj_mem_self d i α x
  have hinter : specToProj d i α ⁻¹ᵁ (projBasicOpen d i ⊓ projBasicOpen d j) =
      specToProj d i α ⁻¹ᵁ projBasicOpen d j := by
    ext x; exact ⟨fun h => h.2, fun h => ⟨specToProj_mem_self d i α x, h⟩⟩
  rw [← hinter, ← basicOpen_projCoordRatio, Scheme.preimage_basicOpen]
  change (Spec (CommRingCat.of R)).basicOpen
    ((specToProj d i α).app (projBasicOpen d i) (projChartSection d i (ratioAway d i j))) = _
  rw [specToProj_app_chart, (Spec (CommRingCat.of R)).basicOpen_res]
  ext x; exact ⟨fun h => h.2, fun h => ⟨specToProj_mem_self d i α x, h⟩⟩

private lemma hom_app_res_eq {A B : Scheme.{0}} (f : A ⟶ B) {U V : B.Opens}
    (h : V ≤ U) (s : Γ(B, U)) :
    f.app V (B.presheaf.map (homOfLE h).op s) =
      A.presheaf.map (homOfLE (fun _ hx => h hx : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U)).op (f.app U s) :=
  ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) s

private lemma presheaf_res_comp {A : Scheme.{0}} {U V W : A.Opens}
    (h1 : V ≤ U) (h2 : W ≤ V) (s : Γ(A, U)) :
    A.presheaf.map (homOfLE h2).op (A.presheaf.map (homOfLE h1).op s) =
      A.presheaf.map (homOfLE (le_trans h2 h1)).op s :=
  (ConcreteCategory.congr_hom (A.presheaf.map_comp (homOfLE h1).op (homOfLE h2).op) s).symm

private lemma presheaf_res_self {A : Scheme.{0}} {U : A.Opens} (h : U ≤ U) (s : Γ(A, U)) :
    A.presheaf.map (homOfLE h).op s = s := by
  have hid : (homOfLE h).op = 𝟙 (op U) := Subsingleton.elim _ _
  rw [hid]; exact ConcreteCategory.congr_hom (A.presheaf.map_id (op U)) s

private lemma specToProj_app_ratio_mul (d : ℕ) (i j l : Fin d) {R : Type} [CommRing R]
    (α : AwayX d i →+* R) :
    (specToProj d i α).app (projBasicOpen d j) (projCoordRatio d j l) *
      (Spec (CommRingCat.of R)).presheaf.map
        (homOfLE (le_top : specToProj d i α ⁻¹ᵁ projBasicOpen d j ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (α (ratioAway d i j))) =
    (Spec (CommRingCat.of R)).presheaf.map
      (homOfLE (le_top : specToProj d i α ⁻¹ᵁ projBasicOpen d j ≤ ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (α (ratioAway d i l))) := by
  let f := specToProj d i α
  let Uij := projBasicOpen d i ⊓ projBasicOpen d j
  have hle : f ⁻¹ᵁ projBasicOpen d j ≤ f ⁻¹ᵁ Uij :=
    fun x hx => ⟨specToProj_mem_self d i α x, hx⟩
  have hcoc := congrArg (f.app Uij) (projCoordRatio_cocycle d i j l)
  rw [map_mul, hom_app_res_eq, hom_app_res_eq, hom_app_res_eq] at hcoc
  have h1 : f.app (projBasicOpen d i) (projCoordRatio d i j) =
      (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (α (ratioAway d i j))) :=
    specToProj_app_chart d i α (ratioAway d i j)
  have h2 : f.app (projBasicOpen d i) (projCoordRatio d i l) =
      (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (α (ratioAway d i l))) :=
    specToProj_app_chart d i α (ratioAway d i l)
  have hli : f ⁻¹ᵁ Uij ≤ f ⁻¹ᵁ projBasicOpen d i := fun _ hx => hx.1
  have hlj : f ⁻¹ᵁ Uij ≤ f ⁻¹ᵁ projBasicOpen d j := fun _ hx => hx.2
  rw [h1, h2, presheaf_res_comp le_top hli, presheaf_res_comp le_top hli] at hcoc
  have hback := congrArg ((Spec (CommRingCat.of R)).presheaf.map (homOfLE hle).op) hcoc
  rwa [map_mul, presheaf_res_comp hlj hle, presheaf_res_self,
    presheaf_res_comp le_top hle, presheaf_res_comp le_top hle] at hback

private lemma specToProj_app_const (d : ℕ) (i j : Fin d) {R : Type} [CommRing R]
    (α : AwayX d i →+* R) (c : ℂ) :
    (specToProj d i α).app (projBasicOpen d j) (projConstSection d j c) =
      (Spec (CommRingCat.of R)).presheaf.map
        (homOfLE (le_top : specToProj d i α ⁻¹ᵁ projBasicOpen d j ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (α (constAway d i c))) := by
  let f := specToProj d i α
  let Uij := projBasicOpen d i ⊓ projBasicOpen d j
  have hle : f ⁻¹ᵁ projBasicOpen d j ≤ f ⁻¹ᵁ Uij :=
    fun x hx => ⟨specToProj_mem_self d i α x, hx⟩
  have hcc := congrArg (f.app Uij) (projConstSection_compat d c i j).symm
  rw [hom_app_res_eq, hom_app_res_eq] at hcc
  have h1 : f.app (projBasicOpen d i) (projConstSection d i c) =
      (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (α (constAway d i c))) :=
    specToProj_app_chart d i α (constAway d i c)
  have hli : f ⁻¹ᵁ Uij ≤ f ⁻¹ᵁ projBasicOpen d i := fun _ hx => hx.1
  have hlj : f ⁻¹ᵁ Uij ≤ f ⁻¹ᵁ projBasicOpen d j := fun _ hx => hx.2
  rw [h1, presheaf_res_comp le_top hli] at hcc
  have hback := congrArg ((Spec (CommRingCat.of R)).presheaf.map (homOfLE hle).op) hcc
  rwa [presheaf_res_comp hlj hle, presheaf_res_self, presheaf_res_comp le_top hle] at hback

private lemma specToProj_app_other (d : ℕ) (i j : Fin d) {R : Type} [CommRing R] [Algebra ℂ R]
    (α : AwayX d i →+* R) (hαC : ∀ c : ℂ, α (constAway d i c) = algebraMap ℂ R c) :
    let Vj := specToProj d i α ⁻¹ᵁ projBasicOpen d j
    let res : R →+* Γ(Spec (CommRingCat.of R), Vj) :=
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (Spec (CommRingCat.of R)).presheaf.map (homOfLE (le_top : Vj ≤ ⊤)).op).hom
    ∀ (u : (Γ(Spec (CommRingCat.of R), Vj))ˣ) (hu : (u : _) = res (α (ratioAway d i j)))
      (q : AwayX d j),
      letI : Algebra ℂ Γ(Spec (CommRingCat.of R), Vj) :=
        (res.comp (algebraMap ℂ R)).toAlgebra
      (specToProj d i α).app (projBasicOpen d j) (projChartSection d j q) =
        awayEval d j (fun l => res (α (ratioAway d i l))) u hu q := by
  intro Vj res u hu
  let _ : Algebra ℂ Γ(Spec (CommRingCat.of R), Vj) := (res.comp (algebraMap ℂ R)).toAlgebra
  have hfn := RingHom.congr_fun <| awayX_ringHom_ext
    (f := ((specToProj d i α).app (projBasicOpen d j)).hom.comp (projChartRingEquiv d j).toRingHom)
    (g := awayEval d j (fun l => res (α (ratioAway d i l))) u hu)
    (fun c => by
      dsimp only [RingHom.comp_apply, projChartRingEquiv_apply]
      exact (specToProj_app_const d i j α c).trans (by rw [hαC, awayEval_const]; rfl))
    (fun l => by
      dsimp only [RingHom.comp_apply, projChartRingEquiv_apply]
      rw [awayEval_ratio]
      have hm := specToProj_app_ratio_mul d i j l α
      change _ * res (α (ratioAway d i j)) = res (α (ratioAway d i l)) at hm
      rw [← hu] at hm
      have hm' := congrArg (· * (↑u⁻¹ : Γ(Spec (CommRingCat.of R), Vj))) hm
      rwa [mul_assoc, Units.mul_inv, mul_one] at hm')
  intro q; exact hfn q

private lemma specToProj_change_chart (d : ℕ) (i j : Fin d) {R : Type} [CommRing R]
    (α : AwayX d i →+* R) (α' : AwayX d j →+* R) (w : Rˣ)
    (hw : (w : R) = α (ratioAway d i j))
    (hc : ∀ c : ℂ, α' (constAway d j c) = α (constAway d i c))
    (hr : ∀ l : Fin d, α' (ratioAway d j l) = α (ratioAway d i l) * (↑w⁻¹ : R)) :
    specToProj d i α = specToProj d j α' := by
  have hpre : specToProj d i α ⁻¹ᵁ projBasicOpen d j = ⊤ := by
    rw [specToProj_preimage, ← hw]
    exact (Spec (CommRingCat.of R)).basicOpen_of_isUnit
      (w.isUnit.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.toMonoidHom))
  have hrng : Set.range (specToProj d i α) ⊆ Set.range (projBasicOpen d j).ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩
    have : x ∈ (⊤ : (Spec (CommRingCat.of R)).Opens) := trivial; rwa [← hpre] at this
  let g1 : Spec (CommRingCat.of R) ⟶ (projBasicOpen d j : Scheme.{0}) :=
    IsOpenImmersion.lift (projBasicOpen d j).ι (specToProj d i α) hrng
  have hg1 : g1 ≫ (projBasicOpen d j).ι = specToProj d i α :=
    IsOpenImmersion.lift_fac (projBasicOpen d j).ι (specToProj d i α) hrng
  suffices h : g1 ≫ (projChartIso d j).hom = Spec.map (CommRingCat.ofHom α') by
    have hg1' : g1 = Spec.map (CommRingCat.ofHom α') ≫ (projChartIso d j).inv := by rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← hg1, hg1']; rfl
  let fL := g1 ≫ (projChartIso d j).hom
  let fR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (AwayX d j)) :=
    Spec.map (CommRingCat.ofHom α')
  suffices happ : (Scheme.ΓSpecIso (CommRingCat.of (AwayX d j))).inv ≫ fL.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (AwayX d j))).inv ≫ fR.appTop by
    have h1 := (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (AwayX d j))).inv).mp happ
    have hn1 := Scheme.toSpecΓ_naturality fL
    have hn2 := Scheme.toSpecΓ_naturality fR
    rw [h1, ← hn2] at hn1
    exact (cancel_mono (Scheme.toSpecΓ (Spec (CommRingCat.of (AwayX d j))))).mp hn1
  have hfL : ∀ q : AwayX d j,
      ((Scheme.ΓSpecIso (CommRingCat.of (AwayX d j))).inv ≫ fL.appTop) q =
        (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op
          ((specToProj d i α).app (projBasicOpen d j) (projChartSection d j q)) := by
    intro q
    have htop' : (projBasicOpen d j).topIso.hom ≫
        (specToProj d i α).app (projBasicOpen d j) =
        g1.appTop ≫ (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre).op := by
      have hcongr := Scheme.Hom.congr_app hg1.symm (projBasicOpen d j)
      have ht := topIso_comp_app_open (projBasicOpen d j) g1
      rw [hcongr, ← Category.assoc, ht, Category.assoc, ← CategoryTheory.Functor.map_comp]
      congr 2
    have ha := ConcreteCategory.congr_hom htop'
      (((Scheme.ΓSpecIso (CommRingCat.of (AwayX d j))).inv ≫
        (projChartIso d j).hom.appTop) q)
    have hb := congrArg ((Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op) ha
    have hR : (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op
        ((g1.appTop ≫ (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre).op)
          (((Scheme.ΓSpecIso _).inv ≫ (projChartIso d j).hom.appTop) q)) =
        ((Scheme.ΓSpecIso _).inv ≫ fL.appTop) q := by
      have hid : (eqToHom hpre).op ≫ (eqToHom hpre.symm).op = 𝟙 _ := Subsingleton.elim _ _
      let y := g1.appTop (((Scheme.ΓSpecIso _).inv ≫ (projChartIso d j).hom.appTop) q)
      change (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op
        ((Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre).op y) = y
      rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, hid]
      exact ConcreteCategory.congr_hom ((Spec (CommRingCat.of R)).presheaf.map_id _) y
    exact hR.symm.trans hb.symm
  have hfR : ∀ q : AwayX d j,
      ((Scheme.ΓSpecIso (CommRingCat.of (AwayX d j))).inv ≫ fR.appTop) q =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv (α' q) := fun q => by
    dsimp only [fR]; rw [← Scheme.ΓSpecIso_inv_naturality]; rfl
  apply CommRingCat.hom_ext
  refine awayX_ringHom_ext (fun c => ?_) (fun l => ?_)
  · change ((Scheme.ΓSpecIso _).inv ≫ fL.appTop) (constAway d j c) =
      ((Scheme.ΓSpecIso _).inv ≫ fR.appTop) (constAway d j c)
    rw [hfL, hfR, hc]
    change (Spec _).presheaf.map (eqToHom hpre.symm).op
      ((specToProj d i α).app _ (projConstSection d j c)) = _
    rw [specToProj_app_const, ← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]
    have hid : (homOfLE (le_top : specToProj d i α ⁻¹ᵁ projBasicOpen d j ≤ ⊤)).op ≫
        (eqToHom hpre.symm).op = 𝟙 _ := Subsingleton.elim _ _
    rw [hid]
    exact ConcreteCategory.congr_hom ((Spec (CommRingCat.of R)).presheaf.map_id _) _
  · change ((Scheme.ΓSpecIso _).inv ≫ fL.appTop) (ratioAway d j l) =
      ((Scheme.ΓSpecIso _).inv ≫ fR.appTop) (ratioAway d j l)
    rw [hfL, hfR, hr, map_mul]
    have hm := congrArg ((Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op)
      (specToProj_app_ratio_mul d i j l α)
    have hsimp : ∀ r : R,
        (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op
          ((Spec (CommRingCat.of R)).presheaf.map
            (homOfLE (le_top : specToProj d i α ⁻¹ᵁ projBasicOpen d j ≤ ⊤)).op
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv r := fun r => by
      rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]
      have hid : (homOfLE (le_top : specToProj d i α ⁻¹ᵁ projBasicOpen d j ≤ ⊤)).op ≫
          (eqToHom hpre.symm).op = 𝟙 _ := Subsingleton.elim _ _
      rw [hid]; exact ConcreteCategory.congr_hom ((Spec (CommRingCat.of R)).presheaf.map_id _) _
    rw [map_mul, hsimp, hsimp, ← hw] at hm
    have hm' := congrArg
      (· * (Scheme.ΓSpecIso (CommRingCat.of R)).inv (↑w⁻¹ : R)) hm
    rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] at hm'
    exact hm'

private lemma specToProj_over_C (d : ℕ) (i : Fin d) {R : Type} [CommRing R] [Algebra ℂ R]
    (α : AwayX d i →+* R) (hαC : ∀ c : ℂ, α (constAway d i c) = algebraMap ℂ R c) :
    specToProj d i α ≫ projStruct d = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
  let f1 := specToProj d i α ≫ projStruct d
  let f2 : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  suffices happ : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f1.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f2.appTop by
    have h1 := (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).mp happ
    have hnat1 := Scheme.toSpecΓ_naturality f1
    have hnat2 := Scheme.toSpecΓ_naturality f2
    rw [h1, ← hnat2] at hnat1
    exact (cancel_mono (Scheme.toSpecΓ (Spec (CommRingCat.of ℂ)))).mp hnat1
  apply CommRingCat.hom_ext; ext c
  have hpre : specToProj d i α ⁻¹ᵁ projBasicOpen d i = ⊤ :=
    top_le_iff.mp fun x _ => specToProj_mem_self d i α x
  have hlhs : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f1.appTop) c =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (algebraMap ℂ R c)) := by
    have hst := isProjStructMap_projStruct d i c
    have ha := congrArg ((specToProj d i α).app (projBasicOpen d i)) hst
    change (specToProj d i α).app _ (structRingHom (projStruct d) _ c) =
      (specToProj d i α).app _ (projChartSection d i (constAway d i c)) at ha
    rw [specToProj_app_chart, hαC] at ha
    have hnat := ConcreteCategory.congr_hom
      ((specToProj d i α).naturality (homOfLE (le_top : projBasicOpen d i ≤ ⊤)).op)
      (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (projStruct d).appTop) c)
    dsimp only [structRingHom, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.comp_apply] at ha hnat
    rw [hnat] at ha
    have hback := congrArg ((Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op) ha
    have hL : (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op
        ((Spec (CommRingCat.of R)).presheaf.map
          ((Opens.map (specToProj d i α).base).map (homOfLE (le_top : projBasicOpen d i ≤ ⊤))).op
          (((specToProj d i α).app ⊤) (((projStruct d).appTop)
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)))) =
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f1.appTop) c := by
      let x0 := ((specToProj d i α).app ⊤) (((projStruct d).appTop)
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c))
      have hm := (ConcreteCategory.congr_hom ((Spec (CommRingCat.of R)).presheaf.map_comp
        ((Opens.map (specToProj d i α).base).map (homOfLE (le_top : projBasicOpen d i ≤ ⊤))).op
        (eqToHom hpre.symm).op) x0).symm
      have hsub : ((Opens.map (specToProj d i α).base).map
          (homOfLE (le_top : projBasicOpen d i ≤ ⊤))).op ≫ (eqToHom hpre.symm).op =
          (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤
            specToProj d i α ⁻¹ᵁ ⊤)).op := Subsingleton.elim _ _
      exact hm.trans (by rw [hsub]; rfl)
    have hR : (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op
        ((Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (algebraMap ℂ R c))) =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv (algebraMap ℂ R c) := by
      rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]
      have hid : (homOfLE (le_top : specToProj d i α ⁻¹ᵁ projBasicOpen d i ≤ ⊤)).op ≫
          (eqToHom hpre.symm).op = 𝟙 _ := Subsingleton.elim _ _
      rw [hid]; exact ConcreteCategory.congr_hom ((Spec (CommRingCat.of R)).presheaf.map_id _) _
    exact hL.symm.trans (hback.trans hR)
  have hrhs : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f2.appTop) c =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv (algebraMap ℂ R c) := by
    dsimp only [f2]; rw [← Scheme.ΓSpecIso_inv_naturality]; rfl
  exact hlhs.trans hrhs.symm

-- Two-chart immersion criterion:
private lemma res_comp_ι {A B : Scheme.{0}} (f : A ⟶ B) (O : B.Opens) :
    (f ∣_ O) ≫ O.ι = (f ⁻¹ᵁ O).ι ≫ f := by
  simp

private lemma isImmersion_of_two_affine_charts {X Y : Scheme.{0}} (φ : X ⟶ Y)
    (U0 U1 : X.Opens) (V0 V1 : Y.Opens)
    (hcov : ∀ x : X, x ∈ U0 ∨ x ∈ U1)
    (hpre0 : φ ⁻¹ᵁ V0 = U0) (hpre1 : φ ⁻¹ᵁ V1 = U1)
    (f0 : (U0 : Scheme.{0}) ⟶ (V0 : Scheme.{0})) [IsClosedImmersion f0]
    (f1 : (U1 : Scheme.{0}) ⟶ (V1 : Scheme.{0})) [IsClosedImmersion f1]
    (hf0 : U0.ι ≫ φ = f0 ≫ V0.ι) (hf1 : U1.ι ≫ φ = f1 ≫ V1.ι) :
    IsImmersion φ := by
  let W : Y.Opens := V0 ⊔ V1
  have hrng : Set.range φ ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩
    rcases hcov x with hx | hx
    · exact Or.inl (show x ∈ φ ⁻¹ᵁ V0 from hpre0.symm ▸ hx)
    · exact Or.inr (show x ∈ φ ⁻¹ᵁ V1 from hpre1.symm ▸ hx)
  let ψ : X ⟶ (W : Scheme.{0}) := IsOpenImmersion.lift W.ι φ hrng
  have hψ : ψ ≫ W.ι = φ := IsOpenImmersion.lift_fac W.ι φ hrng
  have hcl : IsClosedImmersion ψ := by
    let Wb : Bool → W.toScheme.Opens := fun b => if b then W.ι ⁻¹ᵁ V1 else W.ι ⁻¹ᵁ V0
    have hWcov : (⨆ b : Bool, Wb b) = ⊤ := top_le_iff.mp fun ⟨y, hy⟩ _ =>
      Opens.mem_iSup.mpr (hy.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩))
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion) Wb hWcov fun b => ?_
    have check : ∀ (U : X.Opens) (V : Y.Opens) (hV : V ≤ W) (hpre : φ ⁻¹ᵁ V = U)
        (g : (U : Scheme.{0}) ⟶ (V : Scheme.{0})) [IsClosedImmersion g]
        (hg : U.ι ≫ φ = g ≫ V.ι),
        IsClosedImmersion (ψ ∣_ (W.ι ⁻¹ᵁ V)) := by
      intro U V hV hpre g _ hg
      let WV : W.toScheme.Opens := W.ι ⁻¹ᵁ V
      have hpreψ : ψ ⁻¹ᵁ WV = U := by
        rw [← hpre]; ext x; change (ψ ≫ W.ι) x ∈ V ↔ φ x ∈ V; rw [hψ]
      let eSrc : ((ψ ⁻¹ᵁ WV : X.Opens) : Scheme.{0}) ≅ (U : Scheme.{0}) :=
        IsOpenImmersion.isoOfRangeEq (ψ ⁻¹ᵁ WV).ι U.ι (by
          rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, hpreψ])
      let eTgt : (WV : Scheme.{0}) ≅ (V : Scheme.{0}) :=
        IsOpenImmersion.isoOfRangeEq (WV.ι ≫ W.ι) V.ι (by
          rw [Scheme.Opens.range_ι]; ext y
          exact ⟨fun ⟨⟨_, hz⟩, hzy⟩ => hzy ▸ hz, fun hy => ⟨⟨⟨y, hV hy⟩, hy⟩, rfl⟩⟩)
      have hsq : (ψ ∣_ WV) = eSrc.hom ≫ g ≫ eTgt.inv := by
        have ht : eTgt.inv ≫ WV.ι ≫ W.ι = V.ι :=
          IsOpenImmersion.isoOfRangeEq_inv_fac (WV.ι ≫ W.ι) V.ι _
        have hs : eSrc.hom ≫ U.ι = (ψ ⁻¹ᵁ WV).ι :=
          IsOpenImmersion.isoOfRangeEq_hom_fac (ψ ⁻¹ᵁ WV).ι U.ι _
        have hres : (ψ ∣_ WV) ≫ WV.ι = (ψ ⁻¹ᵁ WV).ι ≫ ψ := res_comp_ι ψ WV
        have heq : (ψ ∣_ WV) ≫ (WV.ι ≫ W.ι) = (eSrc.hom ≫ g ≫ eTgt.inv) ≫ (WV.ι ≫ W.ι) := by
          rw [← Category.assoc, hres, Category.assoc, hψ,
            Category.assoc, Category.assoc, ht, ← hg, ← Category.assoc, hs]
        have _ : Mono (WV.ι ≫ W.ι) := mono_comp WV.ι W.ι
        exact (cancel_mono (WV.ι ≫ W.ι)).mp heq
      have _ : IsClosedImmersion (g ≫ eTgt.inv) := IsClosedImmersion.comp g eTgt.inv
      have hcl' : IsClosedImmersion (eSrc.hom ≫ g ≫ eTgt.inv) :=
        IsClosedImmersion.comp eSrc.hom (g ≫ eTgt.inv)
      exact hsq.symm ▸ hcl'
    cases b
    · exact check U0 V0 le_sup_left hpre0 f0 hf0
    · exact check U1 V1 le_sup_right hpre1 f1 hf1
  rw [← hψ]
  exact IsImmersion.comp ψ W.ι

-- ============================================================================
-- Section 5: Kodaira maps φ_n, closure affine charts, parity dichotomy, disproof
-- ============================================================================

private noncomputable def idxOf (n : ℕ) (p : ℕ × ℕ) (hp : p.1 + 2 * p.2 ≤ n) : Fin (dimN n) :=
  (enumN n).symm ⟨p, mem_monomFinset.mpr hp⟩

private lemma pairN_idxOf (n : ℕ) (p : ℕ × ℕ) (hp : p.1 + 2 * p.2 ≤ n) :
    pairN n (idxOf n p hp) = p :=
  congrArg Subtype.val ((enumN n).apply_symm_apply ⟨p, mem_monomFinset.mpr hp⟩)

private lemma pairN_le (n : ℕ) (j : Fin (dimN n)) :
    (pairN n j).1 + 2 * (pairN n j).2 ≤ n :=
  mem_monomFinset.mp (enumN n j).2

private noncomputable def idx0 (n : ℕ) : Fin (dimN n) := idxOf n (0, 0) (by omega)
private noncomputable def idx1 (n : ℕ) : Fin (dimN n) := idxOf n (n, 0) (by omega)

private lemma monomPoly_zero : monomPoly (0, 0) = 1 := by simp [monomPoly]

private noncomputable def phi0Ring (n : ℕ) : AwayX (dimN n) (idx0 n) →+* Poly2 :=
  awayEval (dimN n) (idx0 n) (fun j => monomPoly (pairN n j)) 1
    (by rw [Units.val_one, idx0, pairN_idxOf, monomPoly_zero])

private noncomputable def phi1Ring (n : ℕ) : AwayX (dimN n) (idx1 n) →+* Poly2 :=
  awayEval (dimN n) (idx1 n) (fun j => monomPoly (dualPair n (pairN n j))) 1
    (by rw [Units.val_one, idx1, pairN_idxOf]; simp [dualPair, monomPoly])

private lemma phi0Ring_const (n : ℕ) (c : ℂ) :
    phi0Ring n (constAway (dimN n) (idx0 n) c) = algebraMap ℂ Poly2 c :=
  awayEval_const _ _ c _ _ _

private lemma phi0Ring_ratio (n : ℕ) (j : Fin (dimN n)) :
    phi0Ring n (ratioAway (dimN n) (idx0 n) j) = monomPoly (pairN n j) := by
  dsimp only [phi0Ring]; rw [awayEval_ratio, inv_one, Units.val_one, mul_one]

private lemma phi1Ring_const (n : ℕ) (c : ℂ) :
    phi1Ring n (constAway (dimN n) (idx1 n) c) = algebraMap ℂ Poly2 c :=
  awayEval_const _ _ c _ _ _

private lemma phi1Ring_ratio (n : ℕ) (j : Fin (dimN n)) :
    phi1Ring n (ratioAway (dimN n) (idx1 n) j) = monomPoly (dualPair n (pairN n j)) := by
  dsimp only [phi1Ring]; rw [awayEval_ratio, inv_one, Units.val_one, mul_one]

private noncomputable def phi0Map (n : ℕ) : A2 ⟶ projSpace (dimN n) :=
  specToProj (dimN n) (idx0 n) (phi0Ring n)

private noncomputable def phi1Map (n : ℕ) : A2 ⟶ projSpace (dimN n) :=
  specToProj (dimN n) (idx1 n) (phi1Ring n)

private lemma spec_comp_specToProj (d : ℕ) (i : Fin d) {R S : Type} [CommRing R] [CommRing S]
    (β : R →+* S) (α : AwayX d i →+* R) :
    Spec.map (CommRingCat.ofHom β) ≫ specToProj d i α = specToProj d i (β.comp α) := by
  dsimp only [specToProj, specToProjChart]
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp]; rfl

private lemma phi01_glue (n : ℕ) :
    glueTrans.hom ≫ Ds.ι ≫ phi1Map n = Ds.ι ≫ phi0Map n := by
  apply (cancel_epi dsIsoSpec.inv).mp
  have hgt : dsIsoSpec.inv ≫ glueTrans.hom = Spec.map swapCommIso.hom ≫ dsIsoSpec.inv := by
    change dsIsoSpec.inv ≫ (dsIsoSpec.hom ≫ Spec.map swapCommIso.hom ≫ dsIsoSpec.inv) = _
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [← Category.assoc, hgt, Category.assoc, reassoc_of% dsIsoSpec_to_A2,
    reassoc_of% dsIsoSpec_to_A2, phi0Map, phi1Map, spec_comp_specToProj,
    spec_comp_specToProj, show swapCommIso.hom = CommRingCat.ofHom swapRingHom from rfl,
    spec_comp_specToProj]
  refine specToProj_change_chart (dimN n) (idx1 n) (idx0 n)
    (swapRingHom.comp ((algebraMap Poly2 LocS).comp (phi1Ring n)))
    ((algebraMap Poly2 LocS).comp (phi0Ring n))
    (sUnit ^ (-(n : ℤ))) ?_ ?_ ?_
  · dsimp only [RingHom.comp_apply]
    rw [phi1Ring_ratio, idx0, pairN_idxOf, swapRingHom_map]
    have hdp : monomPoly (dualPair n (0, 0)) = sCoord ^ n := by simp [dualPair, monomPoly]
    rw [hdp, map_pow, swapBase_s, zpow_neg, zpow_natCast, ← inv_pow]; rfl
  · intro c; dsimp only [RingHom.comp_apply]
    rw [phi0Ring_const, phi1Ring_const]
    exact (swapRingHom_C c).symm
  · intro l; dsimp only [RingHom.comp_apply]
    rw [phi0Ring_ratio, phi1Ring_ratio, swapRingHom_map, ← flipPoly_monomPoly n (pairN n l),
      ← zpow_neg, neg_neg, mul_comm]
    exact (swapBase_flipPoly n (monomPoly (pairN n l))
      (monomPoly_deg_le n _ (pairN_le n l))).symm

private noncomputable def kodairaMap (n : ℕ) : surfX ⟶ projSpace (dimN n) :=
  glueDesc (phi0Map n) (phi1Map n) (phi01_glue n)

private lemma ι_kodaira_false (n : ℕ) : surfι false ≫ kodairaMap n = phi0Map n :=
  ι_glueDesc_false (phi0Map n) (phi1Map n) (phi01_glue n)

private lemma ι_kodaira_true (n : ℕ) : surfι true ≫ kodairaMap n = phi1Map n :=
  ι_glueDesc_true (phi0Map n) (phi1Map n) (phi01_glue n)

private instance kodairaMap_quasiCompact (n : ℕ) : QuasiCompact (kodairaMap n) :=
  ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩

private lemma phi0Ring_surjective (n : ℕ) (hn : 2 ≤ n) :
    Function.Surjective (phi0Ring n) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨constAway _ _ c, phi0Ring_const n c⟩
  | add a b ha hb =>
    obtain ⟨qa, rfl⟩ := ha; obtain ⟨qb, rfl⟩ := hb
    exact ⟨qa + qb, map_add _ qa qb⟩
  | mul_X p k ih =>
    obtain ⟨qp, rfl⟩ := ih
    fin_cases k
    · refine ⟨qp * ratioAway _ (idx0 n) (idxOf n (1, 0) (by omega)), ?_⟩
      rw [map_mul, phi0Ring_ratio, pairN_idxOf]; simp [monomPoly, sCoord]
    · refine ⟨qp * ratioAway _ (idx0 n) (idxOf n (0, 1) (by omega)), ?_⟩
      rw [map_mul, phi0Ring_ratio, pairN_idxOf]; simp [monomPoly, tCoord]

private lemma phi1Ring_surjective (n : ℕ) (hn : 2 ≤ n) :
    Function.Surjective (phi1Ring n) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨constAway _ _ c, phi1Ring_const n c⟩
  | add a b ha hb =>
    obtain ⟨qa, rfl⟩ := ha; obtain ⟨qb, rfl⟩ := hb
    exact ⟨qa + qb, map_add _ qa qb⟩
  | mul_X p k ih =>
    obtain ⟨qp, rfl⟩ := ih
    fin_cases k
    · refine ⟨qp * ratioAway _ (idx1 n) (idxOf n (n - 1, 0) (by omega)), ?_⟩
      rw [map_mul, phi1Ring_ratio, pairN_idxOf]
      have hd : dualPair n (n - 1, 0) = (1, 0) := Prod.ext (by dsimp only [dualPair]; omega) rfl
      rw [hd]; simp [monomPoly, sCoord]
    · refine ⟨qp * ratioAway _ (idx1 n) (idxOf n (n - 2, 1) (by omega)), ?_⟩
      rw [map_mul, phi1Ring_ratio, pairN_idxOf]
      have hd : dualPair n (n - 2, 1) = (0, 1) := Prod.ext (by dsimp only [dualPair]; omega) rfl
      rw [hd]; simp [monomPoly, tCoord]

private lemma a2_basicOpen_sPow (n : ℕ) (hn : 1 ≤ n) :
    A2.basicOpen (eTopA2 (sCoord ^ n)) = Ds := by
  ext y
  change y ∈ A2.basicOpen (eTopA2 (sCoord ^ n)) ↔ y ∈ A2.basicOpen (eTopA2 sCoord)
  rw [mem_a2_basicOpen, mem_a2_basicOpen]
  exact ⟨fun h hs => h (y.asIdeal.pow_mem_of_mem hs n (by omega)),
    fun h hpow => h (y.isPrime.mem_of_pow_mem n hpow)⟩

private lemma kodairaMap_preimage_idx0 (n : ℕ) (hn : 1 ≤ n) :
    kodairaMap n ⁻¹ᵁ projBasicOpen (dimN n) (idx0 n) = chartOpen false := by
  ext x
  rcases chartOpen_cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · change y ∈ (surfι false ≫ kodairaMap n) ⁻¹ᵁ _ ↔ surfι false y ∈ chartOpen false
    rw [ι_kodaira_false, phi0Map, specToProj_preimage, phi0Ring_ratio, idx0, pairN_idxOf,
      monomPoly_zero, map_one, A2.basicOpen_one]
    exact ⟨fun _ => ⟨y, rfl⟩, fun _ => trivial⟩
  · change y ∈ (surfι true ≫ kodairaMap n) ⁻¹ᵁ _ ↔ y ∈ surfι true ⁻¹ᵁ chartOpen false
    rw [ι_kodaira_true, phi1Map, specToProj_preimage, phi1Ring_ratio, idx0, pairN_idxOf,
      preimage_chartOpen_tf]
    have hdp : monomPoly (dualPair n (0, 0)) = sCoord ^ n := by simp [dualPair, monomPoly]
    change y ∈ A2.basicOpen (eTopA2 (monomPoly (dualPair n (0, 0)))) ↔ y ∈ Ds
    rw [hdp, a2_basicOpen_sPow n hn]

private lemma kodairaMap_preimage_idx1 (n : ℕ) (hn : 1 ≤ n) :
    kodairaMap n ⁻¹ᵁ projBasicOpen (dimN n) (idx1 n) = chartOpen true := by
  ext x
  rcases chartOpen_cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · change y ∈ (surfι false ≫ kodairaMap n) ⁻¹ᵁ _ ↔ y ∈ surfι false ⁻¹ᵁ chartOpen true
    rw [ι_kodaira_false, phi0Map, specToProj_preimage, phi0Ring_ratio, idx1, pairN_idxOf,
      preimage_chartOpen_ft]
    have hmp : monomPoly (n, 0) = sCoord ^ n := by simp [monomPoly]
    change y ∈ A2.basicOpen (eTopA2 (monomPoly (n, 0))) ↔ y ∈ Ds
    rw [hmp, a2_basicOpen_sPow n hn]
  · change y ∈ (surfι true ≫ kodairaMap n) ⁻¹ᵁ _ ↔ surfι true y ∈ chartOpen true
    rw [ι_kodaira_true, phi1Map, specToProj_preimage, phi1Ring_ratio, idx1, pairN_idxOf]
    have hdp : monomPoly (dualPair n (n, 0)) = 1 := by simp [dualPair, monomPoly]
    change y ∈ A2.basicOpen (eTopA2 (monomPoly (dualPair n (n, 0)))) ↔ _
    rw [hdp, show eTopA2 1 = 1 from map_one eTopA2Equiv, A2.basicOpen_one]
    exact ⟨fun _ => ⟨y, rfl⟩, fun _ => trivial⟩

private lemma kodairaMap_isImmersion (n : ℕ) (hn : 2 ≤ n) :
    IsImmersion (kodairaMap n) := by
  have hr0 : Set.range (surfι false) = Set.range (chartOpen false).ι := by
    rw [Scheme.Opens.range_ι]; rfl
  have hr1 : Set.range (surfι true) = Set.range (chartOpen true).ι := by
    rw [Scheme.Opens.range_ι]; rfl
  let e0 : (chartOpen false : Scheme.{0}) ≅ A2 :=
    (IsOpenImmersion.isoOfRangeEq (surfι false) (chartOpen false).ι hr0).symm
  let e1 : (chartOpen true : Scheme.{0}) ≅ A2 :=
    (IsOpenImmersion.isoOfRangeEq (surfι true) (chartOpen true).ι hr1).symm
  have he0 : e0.hom ≫ surfι false = (chartOpen false).ι :=
    IsOpenImmersion.isoOfRangeEq_inv_fac (surfι false) (chartOpen false).ι hr0
  have he1 : e1.hom ≫ surfι true = (chartOpen true).ι :=
    IsOpenImmersion.isoOfRangeEq_inv_fac (surfι true) (chartOpen true).ι hr1
  let c0 := specToProjChart (dimN n) (idx0 n) (phi0Ring n)
  let c1 := specToProjChart (dimN n) (idx1 n) (phi1Ring n)
  have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (phi0Ring n))) :=
    IsClosedImmersion.spec_of_surjective _ (phi0Ring_surjective n hn)
  have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (phi1Ring n))) :=
    IsClosedImmersion.spec_of_surjective _ (phi1Ring_surjective n hn)
  have _ : IsClosedImmersion c0 :=
    IsClosedImmersion.comp (Spec.map (CommRingCat.ofHom (phi0Ring n))) (projChartIso _ _).inv
  have _ : IsClosedImmersion c1 :=
    IsClosedImmersion.comp (Spec.map (CommRingCat.ofHom (phi1Ring n))) (projChartIso _ _).inv
  have _ : IsClosedImmersion (e0.hom ≫ c0) := IsClosedImmersion.comp e0.hom c0
  have _ : IsClosedImmersion (e1.hom ≫ c1) := IsClosedImmersion.comp e1.hom c1
  refine isImmersion_of_two_affine_charts (kodairaMap n)
    (chartOpen false) (chartOpen true)
    (projBasicOpen (dimN n) (idx0 n)) (projBasicOpen (dimN n) (idx1 n))
    chartOpen_cover
    (kodairaMap_preimage_idx0 n (by omega))
    (kodairaMap_preimage_idx1 n (by omega))
    (e0.hom ≫ c0) (e1.hom ≫ c1)
    (by rw [← he0, Category.assoc, ι_kodaira_false, Category.assoc]; rfl)
    (by rw [← he1, Category.assoc, ι_kodaira_true, Category.assoc]; rfl)

private lemma kodairaMap_isCanonical (n : ℕ) :
    IsCanonicalProjMap surfPi (lineBundleK (n : ℤ)) (basisK n)
      (projStruct (dimN n)) (kodairaMap n) := by
  refine ⟨isProjStructMap_projStruct (dimN n), ?_, ?_, ?_⟩
  · refine Limits.Multicoequalizer.hom_ext surfGlue.diagram _ _ fun b => ?_
    cases (show Bool from b)
    · change (surfι false ≫ kodairaMap n) ≫ projStruct (dimN n) = surfι false ≫ surfPi
      rw [ι_kodaira_false, surfPi, ι_glueDesc_false, phi0Map,
        specToProj_over_C _ _ _ (phi0Ring_const n)]; rfl
    · change (surfι true ≫ kodairaMap n) ≫ projStruct (dimN n) = surfι true ≫ surfPi
      rw [ι_kodaira_true, surfPi, ι_glueDesc_true, phi1Map,
        specToProj_over_C _ _ _ (phi1Ring_const n)]; rfl
  · intro i; ext x
    rw [basisK_apply]; dsimp only [basisVec]
    rcases chartOpen_cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [(nonvanishingSet_mkGlobalSec n (monomPoly (pairN n i)) _).1 y]
      change y ∈ (surfι false ≫ kodairaMap n) ⁻¹ᵁ projBasicOpen (dimN n) i ↔ _
      rw [ι_kodaira_false, phi0Map, specToProj_preimage, phi0Ring_ratio]; rfl
    · rw [(nonvanishingSet_mkGlobalSec n (monomPoly (pairN n i)) _).2 y,
        flipPoly_monomPoly n (pairN n i)]
      change y ∈ (surfι true ≫ kodairaMap n) ⁻¹ᵁ projBasicOpen (dimN n) i ↔ _
      rw [ι_kodaira_true, phi1Map, specToProj_preimage, phi1Ring_ratio]; rfl
  · intro i j
    simp only [basisK_apply]
    let Vi : surfX.Opens := kodairaMap n ⁻¹ᵁ projBasicOpen (dimN n) i
    refine lk_ext (k := (n : ℤ)) (W := Vi) ?_ ?_
    · have h0 := (specToProj_app_ratio_mul (dimN n) (idx0 n) i j (phi0Ring n)).symm
      rw [phi0Ring_ratio, phi0Ring_ratio] at h0
      have heq : phi0Map n ⁻¹ᵁ projBasicOpen (dimN n) i = w0 Vi := by
        rw [← ι_kodaira_false]; rfl
      have happ : A2.presheaf.map (eqToHom heq.symm).op
          ((phi0Map n).app (projBasicOpen (dimN n) i) (projCoordRatio (dimN n) i j)) =
          (surfι false).app Vi
            ((kodairaMap n).app (projBasicOpen (dimN n) i) (projCoordRatio (dimN n) i j)) :=
        (ConcreteCategory.congr_hom
          (Scheme.Hom.congr_app (ι_kodaira_false n) (projBasicOpen (dimN n) i))
          (projCoordRatio (dimN n) i j)).symm
      change A2.presheaf.map (homOfLE (le_top : w0 Vi ≤ ⊤)).op (eTopA2 (monomPoly (pairN n j))) =
        (surfι false).app Vi
          ((kodairaMap n).app (projBasicOpen (dimN n) i) (projCoordRatio (dimN n) i j)) *
        A2.presheaf.map (homOfLE (le_top : w0 Vi ≤ ⊤)).op (eTopA2 (monomPoly (pairN n i)))
      let m0 := (A2.presheaf.map (eqToHom heq.symm).op).hom
      have h0' := (congrArg m0 h0).trans (map_mul m0 _ _)
      have hrc : ∀ p : Poly2, m0
          (A2.presheaf.map (homOfLE (le_top : phi0Map n ⁻¹ᵁ _ ≤ ⊤)).op (eTopA2 p)) =
          A2.presheaf.map (homOfLE (le_top : w0 Vi ≤ ⊤)).op (eTopA2 p) := fun p =>
        (ConcreteCategory.congr_hom (A2.presheaf.map_comp
          (homOfLE (le_top : phi0Map n ⁻¹ᵁ _ ≤ ⊤)).op (eqToHom heq.symm).op) (eTopA2 p)).symm
      exact (hrc _).symm.trans (h0'.trans (congrArg₂ (· * ·) happ (hrc _)))
    · have h1 := (specToProj_app_ratio_mul (dimN n) (idx1 n) i j (phi1Ring n)).symm
      rw [phi1Ring_ratio, phi1Ring_ratio] at h1
      have heq : phi1Map n ⁻¹ᵁ projBasicOpen (dimN n) i = w1 Vi := by
        rw [← ι_kodaira_true]; rfl
      have happ : A2.presheaf.map (eqToHom heq.symm).op
          ((phi1Map n).app (projBasicOpen (dimN n) i) (projCoordRatio (dimN n) i j)) =
          (surfι true).app Vi
            ((kodairaMap n).app (projBasicOpen (dimN n) i) (projCoordRatio (dimN n) i j)) :=
        (ConcreteCategory.congr_hom
          (Scheme.Hom.congr_app (ι_kodaira_true n) (projBasicOpen (dimN n) i))
          (projCoordRatio (dimN n) i j)).symm
      change A2.presheaf.map (homOfLE (le_top : w1 Vi ≤ ⊤)).op
          (eTopA2 (flipPoly n (monomPoly (pairN n j)))) =
        (surfι true).app Vi
          ((kodairaMap n).app (projBasicOpen (dimN n) i) (projCoordRatio (dimN n) i j)) *
        A2.presheaf.map (homOfLE (le_top : w1 Vi ≤ ⊤)).op
          (eTopA2 (flipPoly n (monomPoly (pairN n i))))
      rw [flipPoly_monomPoly, flipPoly_monomPoly]
      let m1 := (A2.presheaf.map (eqToHom heq.symm).op).hom
      have h1' := (congrArg m1 h1).trans (map_mul m1 _ _)
      have hrc : ∀ p : Poly2, m1
          (A2.presheaf.map (homOfLE (le_top : phi1Map n ⁻¹ᵁ _ ≤ ⊤)).op (eTopA2 p)) =
          A2.presheaf.map (homOfLE (le_top : w1 Vi ≤ ⊤)).op (eTopA2 p) := fun p =>
        (ConcreteCategory.congr_hom (A2.presheaf.map_comp
          (homOfLE (le_top : phi1Map n ⁻¹ᵁ _ ≤ ⊤)).op (eqToHom heq.symm).op) (eTopA2 p)).symm
      exact (hrc _).symm.trans (h1'.trans (congrArg₂ (· * ·) happ (hrc _)))

-- Closure affine coordinate rings = chartSubring n (pairN n i):
private lemma monomPoly_ne_zero (p : ℕ × ℕ) : monomPoly p ≠ 0 := by
  rw [monomPoly_eq_monomial]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero

private noncomputable def fracMonomUnit (p : ℕ × ℕ) : Frac2ˣ :=
  fracUnit 0 ^ p.1 * fracUnit 1 ^ p.2

private lemma fracMonomUnit_coe (p : ℕ × ℕ) :
    (fracMonomUnit p : Frac2) = algebraMap Poly2 Frac2 (monomPoly p) := by
  simp [fracMonomUnit, fracUnit, monomPoly, sCoord, tCoord]

private noncomputable def chartEv (n : ℕ) (i : Fin (dimN n)) :
    AwayX (dimN n) i →+* Frac2 :=
  awayEval (dimN n) i (fun l => algebraMap Poly2 Frac2 (monomPoly (pairN n l)))
    (fracMonomUnit (pairN n i)) (fracMonomUnit_coe (pairN n i))

private lemma chartEv_const (n : ℕ) (i : Fin (dimN n)) (c : ℂ) :
    chartEv n i (constAway (dimN n) i c) = algebraMap ℂ Frac2 c :=
  awayEval_const _ _ c _ _ _

private lemma chartEv_ratio (n : ℕ) (i l : Fin (dimN n)) :
    chartEv n i (ratioAway (dimN n) i l) = chartRatio (pairN n i) (pairN n l) := by
  dsimp only [chartEv]
  rw [awayEval_ratio, ← fracMonomUnit_coe, chartRatio, zmonom]
  dsimp only [fracMonomUnit]
  rw [mul_inv_rev, zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]; ring

private lemma chartEv_range (n : ℕ) (i : Fin (dimN n)) (z : Frac2) :
    z ∈ chartSubring n (pairN n i) ↔ ∃ q : AwayX (dimN n) i, chartEv n i q = z := by
  constructor
  · intro hz
    let rng : Subalgebra ℂ Frac2 :=
      { carrier := Set.range (chartEv n i)
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ a b⟩
        one_mem' := ⟨1, map_one _⟩
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
        zero_mem' := ⟨0, map_zero _⟩
        algebraMap_mem' := fun c => ⟨constAway _ i c, chartEv_const n i c⟩ }
    have hle : Algebra.adjoin ℂ
        (Set.range fun p : monomFinset n => chartRatio (pairN n i) p.1) ≤ rng := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨⟨p, hp⟩, rfl⟩
      let l : Fin (dimN n) := (enumN n).symm ⟨p, hp⟩
      have hl : pairN n l = p := congrArg Subtype.val ((enumN n).apply_symm_apply ⟨p, hp⟩)
      exact ⟨ratioAway _ i l, (chartEv_ratio n i l).trans (by rw [hl])⟩
    exact hle hz
  · rintro ⟨q, rfl⟩
    refine awayX_induction (P := fun q => chartEv n i q ∈ chartSubring n (pairN n i))
      (fun c => by rw [chartEv_const]; exact Subalgebra.algebraMap_mem _ c)
      (fun l => by rw [chartEv_ratio]; exact Algebra.subset_adjoin ⟨enumN n l, rfl⟩)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun a b ha hb => by rw [map_mul]; exact mul_mem ha hb) q

private lemma basicOpen_to_frac (p : Poly2) (hp : p ≠ 0) (V : A2.Opens)
    (hV : V = A2.basicOpen (eTopA2 p)) :
    ∃ ψ : Γ(A2, V) →+* Frac2, Function.Injective ψ ∧
      ∀ g : Poly2,
        ψ (A2.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (eTopA2 g)) =
          algebraMap Poly2 Frac2 g := by
  let U := A2.basicOpen (eTopA2 p)
  let _ : Algebra Γ(A2, ⊤) Γ(A2, U) :=
    (A2.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra
  have _ : IsLocalization.Away (eTopA2 p) Γ(A2, U) :=
    (isAffineOpen_top A2).isLocalization_basicOpen (eTopA2 p)
  let base : Γ(A2, ⊤) →+* Frac2 :=
    (algebraMap Poly2 Frac2).comp eTopA2Equiv.symm.toRingHom
  have hbase : ∀ g : Poly2, base (eTopA2 g) = algebraMap Poly2 Frac2 g := fun g =>
    congrArg (algebraMap Poly2 Frac2) (eTopA2Equiv.symm_apply_apply g)
  have hp_unit : IsUnit (base (eTopA2 p)) := by
    rw [hbase]; exact IsUnit.mk0 _ (fun h => hp
      (IsFractionRing.injective Poly2 Frac2 (h.trans (map_zero _).symm)))
  let _ : Algebra Poly2 Γ(A2, U) :=
    ((algebraMap Γ(A2, ⊤) Γ(A2, U)).comp eTopA2Equiv.toRingHom).toAlgebra
  let ψU : Γ(A2, U) →+* Frac2 := IsLocalization.Away.lift (S := Γ(A2, U)) (eTopA2 p) hp_unit
  have hψU_inj : Function.Injective ψU := by
    intro a b hab
    suffices h0 : ∀ x : Γ(A2, U), ψU x = 0 → x = 0 from
      sub_eq_zero.mp (h0 (a - b) (by rw [map_sub, hab, sub_self]))
    intro x hx
    obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj (Submonoid.powers (eTopA2 p)) x
    have hy0 : ψU (algebraMap Γ(A2, ⊤) Γ(A2, U) y) = 0 := by
      have := congrArg ψU hys
      rwa [map_mul, hx, zero_mul, eq_comm] at this
    rw [IsLocalization.Away.lift_eq] at hy0
    have hpy : eTopA2Equiv.symm y = 0 :=
      IsFractionRing.injective Poly2 Frac2 (hy0.trans (map_zero _).symm)
    have hy : y = 0 := eTopA2Equiv.symm.injective (hpy.trans (map_zero _).symm)
    have hxs : x * algebraMap Γ(A2, ⊤) Γ(A2, U) s.1 = 0 := by rw [hys, hy, map_zero]
    have hsu : IsUnit (algebraMap Γ(A2, ⊤) Γ(A2, U) s.1) :=
      IsLocalization.map_units Γ(A2, U) s
    exact hsu.mul_right_cancel (hxs.trans (zero_mul _).symm)
  let eqR : Γ(A2, V) →+* Γ(A2, U) := (A2.presheaf.map (eqToHom hV.symm).op).hom
  have heq_inj : Function.Injective eqR :=
    (A2.presheaf.mapIso (eqToIso hV.symm).op).commRingCatIsoToRingEquiv.injective
  refine ⟨ψU.comp eqR, hψU_inj.comp heq_inj, fun g => ?_⟩
  dsimp only [RingHom.comp_apply, eqR]
  rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp,
    show (homOfLE (le_top : V ≤ ⊤)).op ≫ (eqToHom hV.symm).op =
      (homOfLE (le_top : U ≤ ⊤)).op from Subsingleton.elim _ _]
  exact (IsLocalization.Away.lift_eq (S := Γ(A2, U)) (eTopA2 p) hp_unit (eTopA2 g)).trans
    (hbase g)

private noncomputable def swapFracBase : Poly2 →ₐ[ℂ] Frac2 :=
  MvPolynomial.aeval (![zmonom (fracUnit 0) (fracUnit 1) (-1) 0,
    zmonom (fracUnit 0) (fracUnit 1) (-2) 1] : Fin 2 → Frac2)

private lemma swapFracBase_injective : Function.Injective swapFracBase.toRingHom :=
  aeval_zmonom_injective (-1) 0 (-2) 1 (by omega)

private noncomputable def swapFrac : Frac2 →+* Frac2 :=
  IsFractionRing.lift (A := Poly2) (K := Frac2) (g := swapFracBase.toRingHom)
    swapFracBase_injective

private lemma swapFrac_algebraMap (f : Poly2) :
    swapFrac (algebraMap Poly2 Frac2 f) = swapFracBase f :=
  IsFractionRing.lift_algebraMap (A := Poly2) (K := Frac2) (g := swapFracBase.toRingHom)
    swapFracBase_injective f

private lemma swapFrac_chartRatio (n : ℕ) (p q : ℕ × ℕ)
    (hp_le : p.1 + 2 * p.2 ≤ n) (hq_le : q.1 + 2 * q.2 ≤ n) :
    swapFrac (chartRatio p q) = chartRatio (dualPair n p) (dualPair n q) := by
  have hunit : ∀ k : Fin 2, Units.map swapFrac.toMonoidHom (fracUnit k) =
      if k = 0 then (fracUnit 0)⁻¹ else (fracUnit 0)⁻¹ ^ 2 * fracUnit 1 := by
    intro k; apply Units.ext; fin_cases k
    · change swapFrac (algebraMap Poly2 Frac2 (MvPolynomial.X 0)) = _
      rw [swapFrac_algebraMap]; simp [swapFracBase, zmonom]
    · change swapFrac (algebraMap Poly2 Frac2 (MvPolynomial.X 1)) = _
      rw [swapFrac_algebraMap]; simp [swapFracBase, zmonom]
  have hzm : ∀ a b : ℤ, swapFrac (zmonom (fracUnit 0) (fracUnit 1) a b) =
      zmonom (fracUnit 0) (fracUnit 1) (-a - 2 * b) b := by
    intro a b
    let φ := swapFrac.toMonoidHom
    have h0 : swapFrac (((fracUnit 0 ^ a : Frac2ˣ) : Frac2)) =
        (((fracUnit 0 ^ (-a) : Frac2ˣ) : Frac2)) := by
      change (Units.map φ (fracUnit 0 ^ a) : Frac2) = _
      rw [map_zpow, hunit 0, if_pos rfl, inv_zpow', zpow_neg]
    have h1 : swapFrac (((fracUnit 1 ^ b : Frac2ˣ) : Frac2)) =
        (((fracUnit 0 ^ (-2 * b) : Frac2ˣ) : Frac2)) *
          (((fracUnit 1 ^ b : Frac2ˣ) : Frac2)) := by
      change (Units.map φ (fracUnit 1 ^ b) : Frac2) = _
      rw [map_zpow, hunit 1, if_neg one_ne_zero, mul_zpow, Units.val_mul, inv_pow,
        inv_zpow', ← zpow_natCast, ← zpow_mul]
      have he : ((2 : ℕ) : ℤ) * -b = -2 * b := by omega
      rw [he]
    dsimp only [zmonom]
    rw [map_mul, h0, h1, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    have he : -a + -2 * b = -a - 2 * b := by omega
    rw [he]
  have hp : p.1 + 2 * p.2 ≤ n → q.1 + 2 * q.2 ≤ n →
      (((n - (q.1 + 2 * q.2) : ℕ) : ℤ) - ((n - (p.1 + 2 * p.2) : ℕ) : ℤ)) =
        -((q.1 : ℤ) - p.1) - 2 * ((q.2 : ℤ) - p.2) := by intros; omega
  dsimp only [chartRatio, dualPair]; rw [hzm]; congr 1; exact (hp hp_le hq_le).symm

private lemma chartEv_ker (n : ℕ) (i : Fin (dimN n)) (q : AwayX (dimN n) i) :
    chartEv n i q = 0 ↔
      (kodairaMap n).app (projBasicOpen (dimN n) i)
        (projChartSection (dimN n) i q) = 0 := by
  let d := dimN n
  let Di := projBasicOpen d i
  let Vi : surfX.Opens := kodairaMap n ⁻¹ᵁ Di
  let V0 : A2.Opens := phi0Map n ⁻¹ᵁ Di
  let V1 : A2.Opens := phi1Map n ⁻¹ᵁ Di
  have hV0 : V0 = A2.basicOpen (eTopA2 (monomPoly (pairN n i))) := by
    dsimp only [V0, phi0Map]; rw [specToProj_preimage, phi0Ring_ratio]; rfl
  have hV1 : V1 = A2.basicOpen (eTopA2 (monomPoly (dualPair n (pairN n i)))) := by
    dsimp only [V1, phi1Map]; rw [specToProj_preimage, phi1Ring_ratio]; rfl
  obtain ⟨ψ0, hψ0_inj, hψ0⟩ := basicOpen_to_frac _ (monomPoly_ne_zero _) V0 hV0
  obtain ⟨ψ1, hψ1_inj, hψ1⟩ := basicOpen_to_frac _ (monomPoly_ne_zero _) V1 hV1
  have hint0 : ∀ q' : AwayX d i,
      ψ0 ((phi0Map n).app Di (projChartSection d i q')) = chartEv n i q' := by
    refine RingHom.congr_fun (awayX_ringHom_ext
      (f := ψ0.comp (((phi0Map n).app Di).hom.comp (projChartRingEquiv d i).toRingHom))
      (g := chartEv n i) (fun c => ?_) (fun l => ?_))
    · change ψ0 ((specToProj d (idx0 n) (phi0Ring n)).app Di (projConstSection d i c)) = _
      rw [specToProj_app_const, phi0Ring_const, chartEv_const]; exact hψ0 (MvPolynomial.C c)
    · change ψ0 ((phi0Map n).app Di (projCoordRatio d i l)) =
        chartEv n i (ratioAway d i l)
      have hm0 := (map_mul ψ0 _ _).symm.trans
        (congrArg ψ0 (specToProj_app_ratio_mul d (idx0 n) i l (phi0Ring n)))
      rw [phi0Ring_ratio, phi0Ring_ratio] at hm0
      have hi0 : ψ0 (A2.presheaf.map (homOfLE (le_top : V0 ≤ ⊤)).op
          (eTopA2 (monomPoly (pairN n i)))) = (fracMonomUnit (pairN n i) : Frac2) :=
        (hψ0 (monomPoly (pairN n i))).trans (fracMonomUnit_coe _).symm
      have hl0 : ψ0 (A2.presheaf.map (homOfLE (le_top : V0 ≤ ⊤)).op
          (eTopA2 (monomPoly (pairN n l)))) = (fracMonomUnit (pairN n l) : Frac2) :=
        (hψ0 (monomPoly (pairN n l))).trans (fracMonomUnit_coe _).symm
      have hm : ψ0 ((phi0Map n).app Di (projCoordRatio d i l)) *
          (fracMonomUnit (pairN n i) : Frac2) = (fracMonomUnit (pairN n l) : Frac2) := by
        rw [← hi0, ← hl0]; exact hm0
      have hm' := congrArg (· * (↑(fracMonomUnit (pairN n i))⁻¹ : Frac2)) hm
      rw [mul_assoc, Units.mul_inv, mul_one] at hm'
      rw [chartEv_ratio]; refine hm'.trans ?_
      dsimp only [chartRatio, zmonom, fracMonomUnit]
      rw [mul_inv_rev, zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]; ring
  have hint1 : ∀ q' : AwayX d i,
      ψ1 ((phi1Map n).app Di (projChartSection d i q')) = swapFrac (chartEv n i q') := by
    refine RingHom.congr_fun (awayX_ringHom_ext
      (f := ψ1.comp (((phi1Map n).app Di).hom.comp (projChartRingEquiv d i).toRingHom))
      (g := swapFrac.comp (chartEv n i)) (fun c => ?_) (fun l => ?_))
    · change ψ1 ((specToProj d (idx1 n) (phi1Ring n)).app Di (projConstSection d i c)) =
        swapFrac (chartEv n i (constAway d i c))
      rw [specToProj_app_const, phi1Ring_const, chartEv_const]
      refine (hψ1 (MvPolynomial.C c)).trans ?_
      change _ = swapFrac (algebraMap Poly2 Frac2 (MvPolynomial.C c))
      rw [swapFrac_algebraMap]; exact (MvPolynomial.aeval_C _ c).symm
    · change ψ1 ((phi1Map n).app Di (projCoordRatio d i l)) =
        swapFrac (chartEv n i (ratioAway d i l))
      have hm1 := (map_mul ψ1 _ _).symm.trans
        (congrArg ψ1 (specToProj_app_ratio_mul d (idx1 n) i l (phi1Ring n)))
      rw [phi1Ring_ratio, phi1Ring_ratio] at hm1
      have hi1 : ψ1 (A2.presheaf.map (homOfLE (le_top : V1 ≤ ⊤)).op
          (eTopA2 (monomPoly (dualPair n (pairN n i))))) =
          (fracMonomUnit (dualPair n (pairN n i)) : Frac2) :=
        (hψ1 _).trans (fracMonomUnit_coe _).symm
      have hl1 : ψ1 (A2.presheaf.map (homOfLE (le_top : V1 ≤ ⊤)).op
          (eTopA2 (monomPoly (dualPair n (pairN n l))))) =
          (fracMonomUnit (dualPair n (pairN n l)) : Frac2) :=
        (hψ1 _).trans (fracMonomUnit_coe _).symm
      have hm : ψ1 ((phi1Map n).app Di (projCoordRatio d i l)) *
          (fracMonomUnit (dualPair n (pairN n i)) : Frac2) =
          (fracMonomUnit (dualPair n (pairN n l)) : Frac2) := by
        rw [← hi1, ← hl1]; exact hm1
      have hm' := congrArg (· * (↑(fracMonomUnit (dualPair n (pairN n i)))⁻¹ : Frac2)) hm
      rw [mul_assoc, Units.mul_inv, mul_one] at hm'
      rw [chartEv_ratio, swapFrac_chartRatio n (pairN n i) (pairN n l) (pairN_le n i) (pairN_le n l)]
      refine hm'.trans ?_
      dsimp only [chartRatio, zmonom, fracMonomUnit]
      rw [mul_inv_rev, zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]; ring
  let s : Γ(surfX, Vi) := (kodairaMap n).app Di (projChartSection d i q)
  have hres0 : (phi0Map n).app Di (projChartSection d i q) =
      A2.presheaf.map (eqToHom (by rw [← ι_kodaira_false]; rfl)).op ((surfι false).app Vi s) :=
    ConcreteCategory.congr_hom (Scheme.Hom.congr_app (ι_kodaira_false n).symm Di) _
  have hres1 : (phi1Map n).app Di (projChartSection d i q) =
      A2.presheaf.map (eqToHom (by rw [← ι_kodaira_true]; rfl)).op ((surfι true).app Vi s) :=
    ConcreteCategory.congr_hom (Scheme.Hom.congr_app (ι_kodaira_true n).symm Di) _
  constructor
  · intro hq
    have hs0 : (surfι false).app Vi s = 0 := by
      have h0 : (phi0Map n).app Di (projChartSection d i q) = 0 :=
        hψ0_inj ((hint0 q).trans (hq.trans (map_zero ψ0).symm))
      rw [hres0] at h0
      exact (A2.presheaf.mapIso
        (eqToIso (by rw [← ι_kodaira_false]; rfl)).op).commRingCatIsoToRingEquiv.injective
        (h0.trans (map_zero _).symm)
    have hs1 : (surfι true).app Vi s = 0 := by
      have h1 : (phi1Map n).app Di (projChartSection d i q) = 0 :=
        hψ1_inj ((hint1 q).trans (by rw [hq, map_zero, map_zero]))
      rw [hres1] at h1
      exact (A2.presheaf.mapIso
        (eqToIso (by rw [← ι_kodaira_true]; rfl)).op).commRingCatIsoToRingEquiv.injective
        (h1.trans (map_zero _).symm)
    let Wb : Bool → surfX.Opens := fun b => Vi ⊓ chartOpen b
    have hle : Vi ≤ ⨆ b : Bool, Wb b := fun x hx => Opens.mem_iSup.mpr <|
      (chartOpen_cover x).elim (fun h => ⟨false, hx, h⟩) (fun h => ⟨true, hx, h⟩)
    have hcovW : Vi = ⨆ b : Bool, Wb b := le_antisymm hle (iSup_le fun _ => inf_le_left)
    obtain ⟨_, _, hsh⟩ := surfX.sheaf.existsUnique_gluing Wb (fun _ => 0) (fun _ _ => by simp)
    have check : ∀ b : Bool, surfX.presheaf.map (homOfLE (inf_le_left : Wb b ≤ Vi)).op s = 0 := by
      intro b
      apply (openImmersion_app_bijective (surfι b) (Wb b) inf_le_right).1
      rw [map_zero, hom_app_res_eq]
      cases b
      · rw [hs0, map_zero]
      · rw [hs1, map_zero]
    have h1 := hsh (surfX.presheaf.map (eqToHom hcovW.symm).op s) fun b =>
      (ConcreteCategory.congr_hom (surfX.presheaf.map_comp
        (eqToHom hcovW.symm).op (Opens.leSupr Wb b).op) s).symm.trans (check b)
    have h2 := hsh (surfX.presheaf.map (eqToHom hcovW.symm).op 0) fun b =>
      (ConcreteCategory.congr_hom (surfX.presheaf.map_comp
        (eqToHom hcovW.symm).op (Opens.leSupr Wb b).op) 0).symm.trans
        (map_zero (surfX.presheaf.map (homOfLE (inf_le_left : Wb b ≤ Vi)).op).hom)
    exact (surfX.presheaf.mapIso (eqToIso hcovW.symm).op).commRingCatIsoToRingEquiv.injective
      (h1.trans h2.symm)
  · intro hs
    change s = 0 at hs
    rw [← hint0 q, hres0, hs, map_zero, map_zero, map_zero]

private lemma chartQuotEquiv (n : ℕ) (i : Fin (dimN n)) :
    Nonempty ((Γ(projSpace (dimN n), projBasicOpen (dimN n) i) ⧸
      RingHom.ker ((kodairaMap n).app (projBasicOpen (dimN n) i)).hom) ≃+*
      chartSubring n (pairN n i)) := by
  let d := dimN n
  let Di := projBasicOpen d i
  let toSub : Γ(projSpace d, Di) →+* chartSubring n (pairN n i) :=
    { toFun := fun f =>
        ⟨chartEv n i ((projChartRingEquiv d i).symm f),
          (chartEv_range n i _).mpr ⟨_, rfl⟩⟩
      map_one' := Subtype.ext (show chartEv n i ((projChartRingEquiv d i).symm 1) = 1 by
        rw [map_one, map_one])
      map_mul' := fun a b => Subtype.ext
        (show chartEv n i ((projChartRingEquiv d i).symm (a * b)) = _ * _ by rw [map_mul, map_mul])
      map_zero' := Subtype.ext (show chartEv n i ((projChartRingEquiv d i).symm 0) = 0 by
        rw [map_zero, map_zero])
      map_add' := fun a b => Subtype.ext
        (show chartEv n i ((projChartRingEquiv d i).symm (a + b)) = _ + _ by rw [map_add, map_add]) }
  have hsurj : Function.Surjective toSub := fun ⟨z, hz⟩ => by
    obtain ⟨q, rfl⟩ := (chartEv_range n i z).mp hz
    exact ⟨projChartRingEquiv d i q, Subtype.ext (by
      change chartEv n i ((projChartRingEquiv d i).symm (projChartRingEquiv d i q)) = _
      rw [RingEquiv.symm_apply_apply])⟩
  have hker : RingHom.ker toSub = RingHom.ker ((kodairaMap n).app Di).hom := by
    ext f
    change toSub f = 0 ↔ (kodairaMap n).app Di f = 0
    rw [Subtype.ext_iff]
    change chartEv n i ((projChartRingEquiv d i).symm f) = 0 ↔ _
    rw [chartEv_ker]
    change (kodairaMap n).app Di (projChartRingEquiv d i ((projChartRingEquiv d i).symm f)) = 0 ↔ _
    rw [RingEquiv.apply_symm_apply]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

-- Factoring 1 - a^e0 * b^e1 * c^e2 = 0 into membership in one of the basic opens:
private lemma mem_of_prod3_ker (n : ℕ) (i k0 k1 k2 : Fin (dimN n))
    (e0 e1 e2 : ℕ) (hpos : 1 ≤ e0 + e1 + e2)
    (y : (kodairaMap n).image) (hy : (kodairaMap n).imageι y ∈ projBasicOpen (dimN n) i)
    (hev : chartRatio (pairN n i) (pairN n k0) ^ e0 *
      chartRatio (pairN n i) (pairN n k1) ^ e1 *
      chartRatio (pairN n i) (pairN n k2) ^ e2 = 1) :
    (kodairaMap n).imageι y ∈ projBasicOpen (dimN n) k0 ∨
    (kodairaMap n).imageι y ∈ projBasicOpen (dimN n) k1 ∨
    (kodairaMap n).imageι y ∈ projBasicOpen (dimN n) k2 := by
  let Di := projBasicOpen (dimN n) i
  have haff : IsAffineOpen Di := projBasicOpen_isAffine (dimN n) i
  let r0 := ratioAway (dimN n) i k0
  let r1 := ratioAway (dimN n) i k1
  let r2 := ratioAway (dimN n) i k2
  have hker : (kodairaMap n).app Di
      (projChartSection (dimN n) i (1 - r0 ^ e0 * r1 ^ e1 * r2 ^ e2)) = 0 :=
    (chartEv_ker n i _).mp (by
      simp only [map_sub, map_one, map_mul, map_pow, chartEv_ratio, r0, r1, r2, hev, sub_self])
  have mem_one : ∀ (k : Fin (dimN n)) (q : AwayX (dimN n) i),
      1 - r0 ^ e0 * r1 ^ e1 * r2 ^ e2 = 1 - q * ratioAway (dimN n) i k →
      (kodairaMap n).imageι y ∈ projBasicOpen (dimN n) k := fun k q hfac => by
    rw [hfac] at hker
    change (kodairaMap n).app Di (projChartRingEquiv (dimN n) i
      (1 - q * ratioAway (dimN n) i k)) = 0 at hker
    rw [map_sub, map_one, map_mul] at hker
    have hmem := image_mem_basicOpen_of_sub_mem_ker (kodairaMap n) Di haff y hy
      (projCoordRatio (dimN n) i k) (projChartSection (dimN n) i q) hker
    rw [basicOpen_projCoordRatio] at hmem
    exact hmem.2
  by_cases h0 : 1 ≤ e0
  · refine Or.inl (mem_one k0 (r0 ^ (e0 - 1) * r1 ^ e1 * r2 ^ e2) ?_)
    have he : e0 = (e0 - 1) + 1 := by omega
    conv_lhs => rw [he, pow_succ]
    ring
  · by_cases h1 : 1 ≤ e1
    · refine Or.inr (Or.inl (mem_one k1 (r0 ^ e0 * r1 ^ (e1 - 1) * r2 ^ e2) ?_))
      have he : e1 = (e1 - 1) + 1 := by omega
      conv_lhs => rw [he, pow_succ]
      ring
    · have h2 : 1 ≤ e2 := by omega
      refine Or.inr (Or.inr (mem_one k2 (r0 ^ e0 * r1 ^ e1 * r2 ^ (e2 - 1)) ?_))
      have he : e2 = (e2 - 1) + 1 := by omega
      conv_lhs => rw [he, pow_succ]
      ring

private lemma odd_image_four_charts (m : ℕ) (hm : 1 ≤ m)
    (y : (kodairaMap (2 * m + 1)).image) :
    ∃ p ∈ ({(0, 0), (2 * m + 1, 0), (0, m), (1, m)} : Set (ℕ × ℕ)),
      ∃ k : Fin (dimN (2 * m + 1)),
        pairN (2 * m + 1) k = p ∧
        (kodairaMap (2 * m + 1)).imageι y ∈ projBasicOpen (dimN (2 * m + 1)) k := by
  let n := 2 * m + 1
  obtain ⟨i, hi⟩ := projBasicOpen_cover (dimN n) ((kodairaMap n).imageι y)
  let b := (pairN n i).1
  let c := (pairN n i).2
  have hbc : b + 2 * c ≤ 2 * m + 1 := pairN_le n i
  have hpi : pairN n i = (b, c) := Prod.eta (pairN n i) |> Eq.symm
  let k0 := idxOf n (0, 0) (by omega)
  let k1 := idxOf n (2 * m + 1, 0) (by omega)
  let k2 := idxOf n (0, m) (by omega)
  let k3 := idxOf n (1, m) (by omega)
  have hk0 : pairN n k0 = (0, 0) := pairN_idxOf n (0, 0) _
  have hk1 : pairN n k1 = (2 * m + 1, 0) := pairN_idxOf n (2 * m + 1, 0) _
  have hk2 : pairN n k2 = (0, m) := pairN_idxOf n (0, m) _
  have hk3 : pairN n k3 = (1, m) := pairN_idxOf n (1, m) _
  have hc_le : c ≤ m := by omega
  by_cases ha : b + 2 * c ≤ 2 * m
  · let a := 2 * m + 1 - (b + 2 * c)
    let e0 := m * (a - 1) + (m - c)
    let e1 := m * b
    let e2 := (2 * m + 1) * c
    have hsum : e0 + e1 + e2 = m * (2 * m + 1) := by
      have ha1 : a - 1 = 2 * m - (b + 2 * c) := by omega
      have h1 : e0 = m * (2 * m - (b + 2 * c)) + (m - c) := by dsimp only [e0]; rw [ha1]
      have h2 : e1 = m * b := rfl
      have h3 : e2 = (2 * m + 1) * c := rfl
      rw [h1, h2, h3]; zify [ha, hc_le]; ring
    have hpos : 1 ≤ e0 + e1 + e2 := by rw [hsum]; nlinarith
    have hev : chartRatio (pairN n i) (pairN n k0) ^ e0 *
        chartRatio (pairN n i) (pairN n k1) ^ e1 *
        chartRatio (pairN n i) (pairN n k2) ^ e2 = 1 := by
      rw [hpi, hk0, hk1, hk2]
      simp only [chartRatio, zmonom_pow, zmonom_mul, Nat.cast_zero]
      have hfst : ↑e0 * ((0 : ℤ) - ↑b) + ↑e1 * (↑(2 * m + 1) - ↑b) + ↑e2 * ((0 : ℤ) - ↑b) = 0 := by
        have hs : (e0 : ℤ) + e1 + e2 = (m : ℤ) * (2 * m + 1) := by exact_mod_cast hsum
        have he1 : (e1 : ℤ) = (m : ℤ) * b := by push_cast [e1]; ring
        have h21 : (↑(2 * m + 1) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
        rw [h21]; linear_combination -(b : ℤ) * hs + (2 * (m : ℤ) + 1) * he1
      have hsnd : ↑e0 * ((0 : ℤ) - ↑c) + ↑e1 * ((0 : ℤ) - ↑c) + ↑e2 * ((m : ℤ) - ↑c) = 0 := by
        have hs : (e0 : ℤ) + e1 + e2 = (m : ℤ) * (2 * m + 1) := by exact_mod_cast hsum
        have he2 : (e2 : ℤ) = (2 * (m : ℤ) + 1) * c := by push_cast [e2]; ring
        linear_combination -(c : ℤ) * hs + (m : ℤ) * he2
      rw [hfst, hsnd]; simp [zmonom]
    rcases mem_of_prod3_ker n i k0 k1 k2 e0 e1 e2 hpos y hi hev with h | h | h
    · exact ⟨(0, 0), by simp, k0, hk0, h⟩
    · exact ⟨(2 * m + 1, 0), by simp, k1, hk1, h⟩
    · exact ⟨(0, m), by simp, k2, hk2, h⟩
  · have heq : b + 2 * c = 2 * m + 1 := by omega
    have hb1 : 1 ≤ b := by omega
    let e1 := m * (b - 1) + (m - c)
    let e3 := (2 * m + 1) * c
    have hsum : e1 + e3 + 0 = m * (2 * m + 1) := by
      have h1 : e1 = m * (b - 1) + (m - c) := rfl
      have h3 : e3 = (2 * m + 1) * c := rfl
      rw [h1, h3]; zify [hb1, hc_le]
      have hz : (b : ℤ) + 2 * c = 2 * m + 1 := by exact_mod_cast heq
      linear_combination (m : ℤ) * hz
    have hpos : 1 ≤ e1 + e3 + 0 := by rw [hsum]; nlinarith
    have hev : chartRatio (pairN n i) (pairN n k1) ^ e1 *
        chartRatio (pairN n i) (pairN n k3) ^ e3 *
        chartRatio (pairN n i) (pairN n k1) ^ 0 = 1 := by
      rw [hpi, hk1, hk3]
      simp only [chartRatio, zmonom_pow, zmonom_mul, Nat.cast_zero, Nat.cast_one]
      have hs : (e1 : ℤ) + e3 = (m : ℤ) * (2 * m + 1) := by
        have : e1 + e3 = m * (2 * m + 1) := by omega
        exact_mod_cast this
      have he3 : (e3 : ℤ) = (2 * (m : ℤ) + 1) * c := by push_cast [e3]; ring
      have hz : (b : ℤ) + 2 * c = 2 * m + 1 := by exact_mod_cast heq
      have h21 : (↑(2 * m + 1) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
      have hfst : ↑e1 * (↑(2 * m + 1) - ↑b) + ↑e3 * ((1 : ℤ) - ↑b) + 0 * (↑(2 * m + 1) - ↑b) = 0 := by
        rw [h21]
        linear_combination (2 * (m : ℤ) + 1 - b) * hs - 2 * (m : ℤ) * he3 -
          (m : ℤ) * (2 * (m : ℤ) + 1) * hz
      have hsnd : ↑e1 * ((0 : ℤ) - ↑c) + ↑e3 * ((m : ℤ) - ↑c) + 0 * ((0 : ℤ) - ↑c) = 0 := by
        linear_combination -(c : ℤ) * hs + (m : ℤ) * he3
      rw [hfst, hsnd]; simp [zmonom]
    rcases mem_of_prod3_ker n i k1 k3 k1 e1 e3 0 hpos y hi hev with h | h | h
    · exact ⟨(2 * m + 1, 0), by simp, k1, hk1, h⟩
    · exact ⟨(1, m), by simp, k3, hk3, h⟩
    · exact ⟨(2 * m + 1, 0), by simp, k1, hk1, h⟩

private lemma odd_image_all_smooth (m : ℕ) (hm : 1 ≤ m)
    (y : (kodairaMap (2 * m + 1)).image) :
    CotangentTwoGen ((kodairaMap (2 * m + 1)).image.presheaf.stalk y) := by
  let n := 2 * m + 1
  obtain ⟨p, hp, k, hk, hyk⟩ := odd_image_four_charts m hm y
  let Dk := projBasicOpen (dimN n) k
  let eChart := imageChartIsoSpec (kodairaMap n) Dk (projBasicOpen_isAffine (dimN n) k)
  obtain ⟨eQuot⟩ := chartQuotEquiv n k
  obtain ⟨ePoly⟩ := odd_charts_equiv_poly2 m hm p hp
  let eRing : Poly2 ≃+* (Γ(projSpace (dimN n), Dk) ⧸ RingHom.ker ((kodairaMap n).app Dk).hom) :=
    ePoly.trans ((show chartSubring n p ≃+* chartSubring n (pairN n k) from
      hk ▸ RingEquiv.refl _).trans eQuot.symm)
  let eSpec : ((kodairaMap n).imageι ⁻¹ᵁ Dk : Scheme.{0}) ≅ Spec (CommRingCat.of Poly2) :=
    eChart ≪≫ Scheme.Spec.mapIso eRing.toCommRingCatIso.op
  let w : ((kodairaMap n).imageι ⁻¹ᵁ Dk : (kodairaMap n).image.Opens) := ⟨y, hyk⟩
  obtain ⟨P, hP, ⟨eLoc⟩⟩ := spec_stalk_atPrime Poly2 (eSpec.hom w)
  let _ : P.IsPrime := hP
  obtain ⟨eSt1⟩ := openImmersion_stalk_equiv eSpec.hom w
  obtain ⟨eSt2⟩ := openImmersion_stalk_equiv ((kodairaMap n).imageι ⁻¹ᵁ Dk).ι w
  let eAll := eLoc.trans (eSt1.symm.trans eSt2)
  exact cotangentTwoGen_of_ringEquiv eAll.toRingHom eAll.bijective (poly2_cotangentTwoGen P)

private lemma even_image_has_singular (m : ℕ) (hm : 1 ≤ m) :
    ∃ y : (kodairaMap (2 * m)).image,
      ¬ CotangentTwoGen ((kodairaMap (2 * m)).image.presheaf.stalk y) := by
  let n := 2 * m
  let kv := idxOf n (0, m) (by omega)
  have hkv : pairN n kv = (0, m) := pairN_idxOf n (0, m) _
  let Dv := projBasicOpen (dimN n) kv
  let eChart := imageChartIsoSpec (kodairaMap n) Dv (projBasicOpen_isAffine (dimN n) kv)
  obtain ⟨eQuot⟩ := chartQuotEquiv n kv
  obtain ⟨eCone⟩ := even_vertex_chart_equiv_cone m hm
  let eRing : QuadricCone ≃+*
      (Γ(projSpace (dimN n), Dv) ⧸ RingHom.ker ((kodairaMap n).app Dv).hom) :=
    eCone.trans ((show chartSubring n (0, m) ≃+* chartSubring n (pairN n kv) from
      hkv ▸ RingEquiv.refl _).trans eQuot.symm)
  let eSpec : ((kodairaMap n).imageι ⁻¹ᵁ Dv : Scheme.{0}) ≅ Spec (CommRingCat.of QuadricCone) :=
    eChart ≪≫ Scheme.Spec.mapIso eRing.toCommRingCatIso.op
  let _ : coneOriginIdeal.IsPrime := coneOriginIdeal_isPrime
  obtain ⟨x0, ⟨eLoc⟩⟩ := spec_exists_point_stalk QuadricCone coneOriginIdeal
  let w : ((kodairaMap n).imageι ⁻¹ᵁ Dv : Scheme.{0}) := eSpec.inv x0
  obtain ⟨eSt1⟩ := openImmersion_stalk_equiv eSpec.inv x0
  obtain ⟨eSt2⟩ := openImmersion_stalk_equiv ((kodairaMap n).imageι ⁻¹ᵁ Dv).ι w
  refine ⟨((kodairaMap n).imageι ⁻¹ᵁ Dv).ι w, fun hcot => not_quadricCone_cotangentTwoGen ?_⟩
  let eAll := eSt2.symm.trans (eSt1.symm.trans eLoc.symm)
  exact cotangentTwoGen_of_ringEquiv eAll.toRingHom eAll.bijective hcot

end Mo450752Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450752.main) := by
  intro hmain
  obtain ⟨N, hN⟩ := hmain Mo450752Proof.surfX Mo450752Proof.surfPi
    (Mo450752Proof.lineBundleK 1) Mo450752Proof.surfL_isAmple Mo450752Proof.surfL_all_finite
  let m : ℕ := N + 1
  have hm : 1 ≤ m := Nat.succ_pos N
  obtain ⟨overIso⟩ := hN (2 * m) (by omega)
    (Mo450752Proof.lineBundleK ((2 * m : ℕ) : ℤ))
    (Mo450752Proof.lineBundleK ((2 * m + 1 : ℕ) : ℤ))
    (Mo450752Proof.dimN (2 * m))
    (Mo450752Proof.dimN (2 * m + 1))
    (Mo450752Proof.basisK (2 * m))
    (Mo450752Proof.basisK (2 * m + 1))
    (Mo450752Proof.projStruct (Mo450752Proof.dimN (2 * m)))
    (Mo450752Proof.projStruct (Mo450752Proof.dimN (2 * m + 1)))
    (Mo450752Proof.kodairaMap (2 * m))
    (Mo450752Proof.kodairaMap (2 * m + 1))
    (Mo450752Proof.surfL_isTensorPower _)
    (Mo450752Proof.surfL_isTensorPower _)
    (Mo450752Proof.kodairaMap_isCanonical (2 * m))
    (Mo450752Proof.kodairaMap_isCanonical (2 * m + 1))
    (Mo450752Proof.kodairaMap_isImmersion (2 * m) (by omega))
    (Mo450752Proof.kodairaMap_isImmersion (2 * m + 1) (by omega))
  let schemeIso : (Mo450752Proof.kodairaMap (2 * m)).image ≅
      (Mo450752Proof.kodairaMap (2 * m + 1)).image :=
    (CategoryTheory.Over.forget _).mapIso overIso
  obtain ⟨y, hy⟩ := Mo450752Proof.even_image_has_singular m hm
  obtain ⟨eSt⟩ := Mo450752Proof.openImmersion_stalk_equiv schemeIso.hom y
  exact hy (Mo450752Proof.cotangentTwoGen_of_ringEquiv eSt.symm.toRingHom eSt.symm.bijective
    (Mo450752Proof.odd_image_all_smooth m hm (schemeIso.hom y)))
