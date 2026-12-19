import OMAStatements.S_mo_419314
import Mathlib

/-!
# Proof of MathOverflow 419314: Quotient Cohen-Macaulay ring and associated primes

We construct the affine `ℚ`-algebra `R_aff = ℚ[x, y, z, w] / (x w - y z, y^3 - x^2 z)` and its
localization `R_loc` at the origin `m_0 = (x, y, z, w)`. Let `p_0 = ker(φ)` where
`φ : ℚ[x, y, z, w] → ℚ[s, t]` sends `x ↦ s^4, y ↦ s^3 t, z ↦ s t^3, w ↦ t^4`.
-/

namespace OMA.P_mo_419314

open OMA.S_mo_419314
open scoped Pointwise

/-! ### Section 1: General Cohen-Macaulay helper lemmas -/

lemma isCohenMacaulayLocalRing_of_ringEquiv {R R' : Type*} [CommRing R] [CommRing R']
    (e : R ≃+* R') (h : IsCohenMacaulayLocalRing R) : IsCohenMacaulayLocalRing R' := by
  rcases h with ⟨hN, hL, rs, hreg, hlen⟩
  refine ⟨isNoetherianRing_of_ringEquiv R e, e.isLocalRing, rs.map e, ?_, ?_⟩
  · refine (e.toAddEquiv.isRegular_congr ?_).mp hreg
    exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => by simp)
  · rw [List.length_map, hlen, ringKrullDim_eq_of_ringEquiv e]

lemma isCohenMacaulayLocalRing_of_isRegular_of_dim_le {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs)
    (hdim : ringKrullDim R ≤ (rs.length : WithBot ℕ∞)) :
    IsCohenMacaulayLocalRing R := by
  refine ⟨inferInstance, inferInstance, rs, hreg, le_antisymm ?_ hdim⟩
  have h1 := Module.supportDim_add_length_eq_supportDim_of_isRegular (R := R) (M := R) rs hreg
  rw [Module.supportDim_self_eq_ringKrullDim] at h1
  have hne : Nontrivial (R ⧸ (Ideal.ofList rs • (⊤ : Submodule R R))) :=
    Submodule.Quotient.nontrivial_iff.mpr hreg.top_ne_smul.symm
  have h0 : (0 : WithBot ℕ∞) ≤ Module.supportDim R (R ⧸ (Ideal.ofList rs • (⊤ : Submodule R R))) := by
    rw [Module.supportDim_quotient_eq_ringKrullDim]
    exact ringKrullDim_nonneg_of_nontrivial
  calc
    (rs.length : WithBot ℕ∞) = 0 + (rs.length : WithBot ℕ∞) := by simp
    _ ≤ Module.supportDim R (R ⧸ (Ideal.ofList rs • (⊤ : Submodule R R))) + rs.length := by gcongr
    _ = ringKrullDim R := h1

lemma isCohenMacaulayLocalRing_of_dim_zero {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hdim : ringKrullDim R ≤ 0) :
    IsCohenMacaulayLocalRing R := by
  refine isCohenMacaulayLocalRing_of_isRegular_of_dim_le [] ?_ (by simpa using hdim)
  exact ⟨⟨fun i hi => absurd hi (by simp)⟩, by simp [top_ne_bot]⟩

lemma isWeaklyRegular_singleton_iff {R : Type*} [CommRing R] (r : R) :
    RingTheory.Sequence.IsWeaklyRegular R [r] ↔ IsSMulRegular R r := by
  simp [RingTheory.Sequence.isWeaklyRegular_cons_iff]

lemma isWeaklyRegular_pair_iff {R : Type*} [CommRing R] (r₁ r₂ : R) :
    RingTheory.Sequence.IsWeaklyRegular R [r₁, r₂] ↔
      IsSMulRegular R r₁ ∧ IsSMulRegular (QuotSMulTop r₁ R) r₂ := by
  simp [RingTheory.Sequence.isWeaklyRegular_cons_iff]

lemma isSMulRegular_quotSMulTop_iff {R : Type*} [CommRing R] (r₁ r₂ : R) :
    IsSMulRegular (QuotSMulTop r₁ R) r₂ ↔
      IsSMulRegular (R ⧸ Ideal.span {r₁}) r₂ := by
  have h : Ideal.span {r₁} = r₁ • (⊤ : Submodule R R) := by
    ext x
    simp only [Ideal.mem_span_singleton, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and, smul_eq_mul, dvd_def]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  let e : (R ⧸ Ideal.span {r₁}) ≃ₗ[R] QuotSMulTop r₁ R :=
    Submodule.quotEquivOfEq _ _ h
  exact e.symm.isSMulRegular_congr r₂

lemma isSMulRegular_of_ne_zero {R : Type*} [CommRing R] [IsDomain R] {r : R} (hr : r ≠ 0) :
    IsSMulRegular R r :=
  fun _ _ h => mul_left_cancel₀ hr h

lemma isCohenMacaulayLocalRing_of_isDomain_of_dim_le_one {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [IsDomain R] (hdim : ringKrullDim R ≤ 1) :
    IsCohenMacaulayLocalRing R := by
  by_cases h0 : ringKrullDim R ≤ 0
  · exact isCohenMacaulayLocalRing_of_dim_zero h0
  · have hne : IsLocalRing.maximalIdeal R ≠ ⊥ := by
      intro hbot
      have hfield : IsField R := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot
      rw [ringKrullDim_eq_zero_of_isField hfield] at h0
      exact h0 le_rfl
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine isCohenMacaulayLocalRing_of_isRegular_of_dim_le [x] ?_ (by simpa using hdim)
    refine ⟨(isWeaklyRegular_singleton_iff x).mpr (isSMulRegular_of_ne_zero hx0), ?_⟩
    intro htop
    have hle : Ideal.ofList [x] ≤ IsLocalRing.maximalIdeal R := by
      rw [Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem]
      exact hxm
    have hspan : Ideal.ofList [x] = ⊤ := by
      simpa [Ideal.smul_eq_mul, Ideal.mul_top] using htop.symm
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (hspan ▸ hle))

lemma ringKrullDim_localization_le {R : Type*} [CommRing R] (S : Submonoid R)
    (R' : Type*) [CommRing R'] [Algebra R R'] [IsLocalization S R'] :
    ringKrullDim R' ≤ ringKrullDim R := by
  rw [ringKrullDim, ringKrullDim]
  exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R R'))
    (fun a b h => lt_of_le_of_ne (Ideal.comap_mono h.le) fun heq => h.ne <|
      PrimeSpectrum.ext <| by
        have h1 := IsLocalization.map_under S R' a.asIdeal
        have h2 := IsLocalization.map_under S R' b.asIdeal
        have h3 : a.asIdeal.under R = b.asIdeal.under R := congrArg PrimeSpectrum.asIdeal heq
        rw [← h1, ← h2, h3])

lemma ringKrullDim_atPrime_eq_height_gen {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (R' : Type*) [CommRing R'] [Algebra R R'] [IsLocalization.AtPrime R' P] :
    ringKrullDim R' = (P.height : WithBot ℕ∞) := by
  have : IsLocalRing R' := IsLocalization.AtPrime.isLocalRing R' P
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalization.height_under P.primeCompl (IsLocalRing.maximalIdeal R'),
    IsLocalization.AtPrime.under_maximalIdeal R' P]

lemma isCohenMacaulayLocalRing_atPrime_of_eq_bot {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsDomain R] (P : Ideal R) [P.IsPrime] (hP : P = ⊥)
    (R' : Type*) [CommRing R'] [Algebra R R'] [IsLocalization.AtPrime R' P] :
    IsCohenMacaulayLocalRing R' := by
  have : IsLocalRing R' := IsLocalization.AtPrime.isLocalRing R' P
  have : IsNoetherianRing R' := IsLocalization.isNoetherianRing P.primeCompl R' inferInstance
  have hmax : IsLocalRing.maximalIdeal R' = ⊥ := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R', hP, Ideal.map_bot]
  have hfield : IsField R' := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax
  exact isCohenMacaulayLocalRing_of_dim_zero (ringKrullDim_eq_zero_of_isField hfield).le

/-- Every localization of `k[X][Y]` at a prime ideal is a Cohen-Macaulay local ring. -/
lemma isCohenMacaulayLocalRing_localization_poly_poly {k : Type*} [Field k]
    (P : Ideal (Polynomial (Polynomial k))) [P.IsPrime] :
    IsCohenMacaulayLocalRing (Localization.AtPrime P) := by
  let A := Polynomial k
  let R := Polynomial A
  have hdimR : ringKrullDim R = 2 := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
    norm_num
  have hdimP : @ringKrullDim (Localization.AtPrime P) CommRing.toCommSemiring ≤ 2 :=
    (ringKrullDim_localization_le P.primeCompl (Localization.AtPrime P)).trans hdimR.le
  by_cases hPbot : P = ⊥
  · exact isCohenMacaulayLocalRing_atPrime_of_eq_bot P hPbot (Localization.AtPrime P)
  set P₀ : Ideal A := P.comap Polynomial.C
  have : P₀.IsPrime := Ideal.IsPrime.comap Polynomial.C
  by_cases hP0 : P₀ = ⊥
  · let K := FractionRing A
    let S := Polynomial K
    let f : R →+* S := Polynomial.mapRingHom (algebraMap A K)
    let M : Submonoid R := Submonoid.map Polynomial.C.toMonoidHom (nonZeroDivisors A)
    let : Algebra R S := f.toAlgebra
    have : IsLocalization M S := by
      change IsLocalization (Submonoid.map Polynomial.C.toMonoidHom (nonZeroDivisors A)) S
      exact Polynomial.isLocalization (nonZeroDivisors A) K
    have hdisj : Disjoint (M : Set R) (P : Set R) := by
      refine Set.disjoint_left.mpr fun r hrM hrP => ?_
      rcases hrM with ⟨a, ha, rfl⟩
      have ha0 : a ∈ P₀ := hrP
      rw [hP0, Ideal.mem_bot] at ha0
      exact nonZeroDivisors.ne_zero ha ha0
    let Q : Ideal S := P.map f
    have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S P inferInstance hdisj
    have hunder : Q.under R = P :=
      IsLocalization.under_map_of_isPrime_disjoint M S inferInstance hdisj
    have : IsLocalization.AtPrime (Localization.AtPrime Q) P := by
      convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
        (Localization.AtPrime Q) Q
      exact hunder.symm
    let e := (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime Q)
      (Localization.AtPrime P)).toRingEquiv
    have hdimS : ringKrullDim S = 1 := by
      rw [Polynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_isField (Field.toIsField K)]
      norm_num
    have hdimQ : @ringKrullDim (Localization.AtPrime Q) CommRing.toCommSemiring ≤ 1 :=
      (ringKrullDim_localization_le Q.primeCompl (Localization.AtPrime Q)).trans hdimS.le
    exact isCohenMacaulayLocalRing_of_ringEquiv e
      (isCohenMacaulayLocalRing_of_isDomain_of_dim_le_one (R := Localization.AtPrime Q) hdimQ)
  · have : P₀.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
    have hle : P₀.map Polynomial.C ≤ P := Ideal.map_comap_le
    by_cases heq : P = P₀.map Polynomial.C
    · have hht : P.height = P₀.height := by
        rw [heq]
        exact Polynomial.height_map_C P₀
      have hdim1 : @ringKrullDim (Localization.AtPrime P) CommRing.toCommSemiring ≤ 1 := by
        rw [ringKrullDim_atPrime_eq_height_gen P (Localization.AtPrime P), hht]
        have hP0le : (P₀.height : WithBot ℕ∞) ≤ ringKrullDim A :=
          Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top')
        have hdimA : ringKrullDim A = 1 := by
          rw [Polynomial.ringKrullDim_of_isNoetherianRing,
            ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
          norm_num
        exact hP0le.trans hdimA.le
      exact isCohenMacaulayLocalRing_of_isDomain_of_dim_le_one (R := Localization.AtPrime P) hdim1
    · have hlt : P₀.map Polynomial.C < P := lt_of_le_of_ne hle (Ne.symm heq)
      obtain ⟨h, hhP, hhnot⟩ := SetLike.exists_of_lt hlt
      obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal P₀
      have hg0 : g ≠ 0 := by
        intro h0
        apply hP0
        rw [hg, h0, Ideal.span_singleton_eq_bot]
      have hmap : Ideal.span {Polynomial.C g} = P₀.map Polynomial.C := by
        rw [hg, Ideal.map_span, Set.image_singleton]
      have hCgP : Polynomial.C g ∈ P := hle (hmap ▸ Ideal.subset_span rfl)
      have hwr : RingTheory.Sequence.IsWeaklyRegular R [Polynomial.C g, h] := by
        rw [isWeaklyRegular_pair_iff, isSMulRegular_quotSMulTop_iff]
        refine ⟨isSMulRegular_of_ne_zero (Polynomial.C_ne_zero.mpr hg0), ?_⟩
        let eQ : (R ⧸ Ideal.span {Polynomial.C g}) ≃+* Polynomial (A ⧸ P₀) :=
          (Ideal.quotEquivOfEq hmap).trans (Ideal.polynomialQuotientEquivQuotientPolynomial P₀).symm
        let : Field (A ⧸ P₀) := Ideal.Quotient.field P₀
        intro a b hab
        apply eQ.injective
        have hab' : eQ (Ideal.Quotient.mk _ h) * eQ a = eQ (Ideal.Quotient.mk _ h) * eQ b := by
          rw [← map_mul, ← map_mul]
          exact congrArg eQ hab
        have hhne : eQ (Ideal.Quotient.mk _ h) ≠ 0 := by
          intro h0
          have hm : Ideal.Quotient.mk (Ideal.span {Polynomial.C g}) h = 0 :=
            eQ.injective (h0.trans (map_zero eQ).symm)
          rw [Ideal.Quotient.eq_zero_iff_mem, hmap] at hm
          exact hhnot hm
        exact mul_left_cancel₀ hhne hab'
      have hreg := hwr.isRegular_of_isLocalization_of_mem (Localization.AtPrime P) P (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> assumption)
      exact isCohenMacaulayLocalRing_of_isRegular_of_dim_le _ hreg (by simpa using hdimP)

lemma isCohenMacaulayLocalRing_localization_mvPolynomial_fin2 {k : Type*} [Field k]
    (P : Ideal (MvPolynomial (Fin 2) k)) [P.IsPrime] :
    IsCohenMacaulayLocalRing (Localization.AtPrime P) := by
  let e1 : MvPolynomial (Fin 1) k ≃+* Polynomial k :=
    (MvPolynomial.finSuccEquiv k 0).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv k (Fin 0)))
  let e : MvPolynomial (Fin 2) k ≃+* Polynomial (Polynomial k) :=
    (MvPolynomial.finSuccEquiv k 1).toRingEquiv.trans (Polynomial.mapEquiv e1)
  let Q : Ideal (Polynomial (Polynomial k)) := P.map e.toRingHom
  have : Q.IsPrime := Ideal.map_isPrime_of_equiv e
  have hmap : P.primeCompl.map e.toMonoidHom = Q.primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Q]
    constructor
    · rintro ⟨x, hx, rfl⟩ hmem
      obtain ⟨x', hx', heq⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hmem
      exact hx (by rwa [← e.injective heq])
    · intro hy
      refine ⟨e.symm y, fun hmem => hy ?_, e.apply_symm_apply y⟩
      have hm := Ideal.mem_map_of_mem e.toRingHom hmem
      simpa [e.apply_symm_apply] using hm
  let eLoc : Localization.AtPrime P ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime Q) e hmap
  exact isCohenMacaulayLocalRing_of_ringEquiv eLoc.symm
    (isCohenMacaulayLocalRing_localization_poly_poly Q)

lemma isWeaklyRegular_prod {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (rs : List A) (hreg : RingTheory.Sequence.IsWeaklyRegular M rs) :
    RingTheory.Sequence.IsWeaklyRegular (M × M) rs := by
  induction rs generalizing M with
  | nil => simp
  | cons r rs ih =>
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg ⊢
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => Prod.ext (hreg.1 (congrArg Prod.fst h))
      (hreg.1 (congrArg Prod.snd h)), ?_⟩
    let f : (M × M) →ₗ[A] QuotSMulTop r M × QuotSMulTop r M :=
      LinearMap.prodMap (Submodule.mkQ (r • (⊤ : Submodule A M)))
        (Submodule.mkQ (r • (⊤ : Submodule A M)))
    have hker : (r • (⊤ : Submodule A (M × M))) = LinearMap.ker f := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        LinearMap.mem_ker, f, LinearMap.prodMap_apply, Prod.mk_eq_zero, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨⟨a', b'⟩, h⟩
        exact ⟨⟨a', congrArg Prod.fst h⟩, ⟨b', congrArg Prod.snd h⟩⟩
      · rintro ⟨⟨a', ha⟩, ⟨b', hb⟩⟩
        exact ⟨⟨a', b'⟩, Prod.ext ha hb⟩
    have hsurj : Function.Surjective f :=
      (Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _)
    let e : QuotSMulTop r (M × M) ≃ₗ[A] QuotSMulTop r M × QuotSMulTop r M :=
      (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj)
    exact (e.isWeaklyRegular_congr rs).mpr (ih hreg.2)

/-- Dual numbers `A[T] / (T^2)` over a Cohen-Macaulay local ring `A` are Cohen-Macaulay local. -/
lemma isCohenMacaulayLocalRing_dualNumbers {A : Type*} [CommRing A]
    (hA : IsCohenMacaulayLocalRing A) :
    IsCohenMacaulayLocalRing (Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ 2}) := by
  rcases hA with ⟨hNoeth, hLoc, rs, hreg, hlen⟩
  have : IsNoetherianRing A := hNoeth
  have : IsLocalRing A := hLoc
  let J : Ideal (Polynomial A) := Ideal.span {(Polynomial.X : Polynomial A) ^ 2}
  let D := Polynomial A ⧸ J
  let mk : Polynomial A →+* D := Ideal.Quotient.mk J
  let ι : A →+* D := mk.comp Polynomial.C
  have hπker : J ≤ RingHom.ker (Polynomial.evalRingHom (0 : A)) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp
  let π : D →+* A := Ideal.Quotient.lift J (Polynomial.evalRingHom 0) (fun p hp => hπker hp)
  have hπι : ∀ a : A, π (ι a) = a := fun a => by
    change Polynomial.eval 0 (Polynomial.C a) = a
    simp
  have hε2 : mk Polynomial.X ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hdecomp : ∀ x : D, ∃ a b : A, x = ι a + ι b * mk Polynomial.X := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨p.coeff 0, p.coeff 1, ?_⟩
    have hsub : p - (Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X) ∈ J := by
      rw [Ideal.mem_span_singleton]
      refine ⟨p.divX.divX, ?_⟩
      ext n
      match n with
      | 0 => simp [sq]
      | 1 =>
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C,
          Polynomial.coeff_C_mul_X, if_neg (by decide : (1 : ℕ) ≠ 0), zero_add, ite_true, sub_self]
        rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
      | n + 2 =>
        simp [sq, Polynomial.coeff_X_mul, Polynomial.coeff_divX, mul_assoc]
    have h0 : mk (p - (Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hsub
    rw [map_sub, map_add, map_mul, sub_eq_zero] at h0
    exact h0
  have hNontriv : Nontrivial D :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := A) (by simpa [map_zero, map_one] using congrArg π h)⟩⟩
  have hπX : π (mk Polynomial.X) = 0 := by
    change Polynomial.eval (0 : A) Polynomial.X = 0
    simp
  have hunit : ∀ x : D, IsUnit (π x) → IsUnit x := by
    intro x hu
    obtain ⟨a, b, rfl⟩ := hdecomp x
    have ha : π (ι a + ι b * mk Polynomial.X) = a := by
      simp [map_add, map_mul, hπι, hπX]
    rw [ha] at hu
    obtain ⟨u, rfl⟩ := hu
    let ui : A := ((u⁻¹ : Aˣ) : A)
    have hui : (u : A) * ui = 1 := Units.mul_inv u
    have hmul : (ι (u : A) + ι b * mk Polynomial.X) *
        (ι ui - ι (ui * ui * b) * mk Polynomial.X) = 1 := by
      have h1 : ι (u : A) * ι ui = 1 := by rw [← map_mul, hui, map_one]
      have h2 : ι (u : A) * ι (ui * ui * b) = ι ui * ι b := by
        rw [← map_mul, ← map_mul]; congr 1
        calc
          (u : A) * (ui * ui * b) = ((u : A) * ui) * (ui * b) := by ring
          _ = ui * b := by rw [hui, one_mul]
      calc
        (ι (u : A) + ι b * mk Polynomial.X) * (ι ui - ι (ui * ui * b) * mk Polynomial.X)
            = ι (u : A) * ι ui +
                (ι b * ι ui - ι (u : A) * ι (ui * ui * b)) * mk Polynomial.X -
                ι b * ι (ui * ui * b) * (mk Polynomial.X ^ 2) := by ring
        _ = 1 + (ι b * ι ui - ι ui * ι b) * mk Polynomial.X - 0 := by
            rw [h1, h2, hε2, mul_zero]
        _ = 1 := by ring
    exact ⟨⟨ι (u : A) + ι b * mk Polynomial.X,
      ι ui - ι (ui * ui * b) * mk Polynomial.X,
      hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  have : IsLocalRing D := IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {x y} hxy => by
    have h := IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := π x) (b := π y)
      (by rw [← map_add]; exact hxy.map π)
    exact h.imp (hunit x) (hunit y)
  have hnil : ∀ x : D, (x - ι (π x)) ^ 2 = 0 := by
    intro x
    obtain ⟨a, b, rfl⟩ := hdecomp x
    have ha : π (ι a + ι b * mk Polynomial.X) = a := by
      simp [map_add, map_mul, hπι, hπX]
    rw [ha, add_sub_cancel_left, mul_pow, hε2, mul_zero]
  have hspec : PrimeSpectrum D ≃o PrimeSpectrum A :=
    { toFun := PrimeSpectrum.comap ι
      invFun := PrimeSpectrum.comap π
      left_inv := fun P => PrimeSpectrum.ext <| by
        ext x
        simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
        constructor
        · intro hx
          have hsub : x - ι (π x) ∈ P.asIdeal :=
            P.isPrime.mem_of_pow_mem 2 (by rw [hnil]; exact P.asIdeal.zero_mem)
          simpa using P.asIdeal.add_mem hx hsub
        · intro hx
          have hsub : x - ι (π x) ∈ P.asIdeal :=
            P.isPrime.mem_of_pow_mem 2 (by rw [hnil]; exact P.asIdeal.zero_mem)
          simpa using P.asIdeal.sub_mem hx hsub
      right_inv := fun Q => PrimeSpectrum.ext <| by
        ext a
        simp [PrimeSpectrum.comap_asIdeal, hπι]
      map_rel_iff' := fun {P₁ P₂} => by
        constructor
        · intro h x hx
          have hsub1 : x - ι (π x) ∈ P₁.asIdeal :=
            P₁.isPrime.mem_of_pow_mem 2 (by rw [hnil]; exact P₁.asIdeal.zero_mem)
          have hsub2 : x - ι (π x) ∈ P₂.asIdeal :=
            P₂.isPrime.mem_of_pow_mem 2 (by rw [hnil]; exact P₂.asIdeal.zero_mem)
          have h1 : ι (π x) ∈ P₁.asIdeal := by simpa using P₁.asIdeal.sub_mem hx hsub1
          have h2 : ι (π x) ∈ P₂.asIdeal := h h1
          simpa using P₂.asIdeal.add_mem h2 hsub2
        · exact fun h => Ideal.comap_mono h }
  have hdimD : ringKrullDim D = ringKrullDim A := Order.krullDim_eq_of_orderIso hspec
  let fLin : Polynomial A →ₗ[A] A × A :=
    { toFun := fun p => (p.coeff 0, p.coeff 1)
      map_add' := fun p q => by simp
      map_smul' := fun a p => by simp }
  have hkerf : J.restrictScalars A ≤ LinearMap.ker fLin := by
    intro p hp
    change p ∈ J at hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    simp [fLin, sq, Polynomial.coeff_X_mul, mul_assoc]
  let eLin : (Polynomial A ⧸ J.restrictScalars A) ≃ₗ[A] A × A :=
    LinearEquiv.ofBijective (Submodule.liftQ (J.restrictScalars A) fLin hkerf)
      ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        have hx' : fLin p = 0 := hx
        have hp0 : p.coeff 0 = 0 := congrArg Prod.fst hx'
        have hp1 : p.coeff 1 = 0 := congrArg Prod.snd hx'
        rw [Submodule.Quotient.mk_eq_zero]
        change p ∈ J
        rw [Ideal.mem_span_singleton]
        refine ⟨p.divX.divX, ?_⟩
        ext n
        match n with
        | 0 => simp [sq, hp0]
        | 1 =>
          rw [hp1, sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
        | n + 2 =>
          simp [sq, Polynomial.coeff_X_mul, Polynomial.coeff_divX, mul_assoc],
       fun ⟨a, b⟩ => ⟨Submodule.Quotient.mk (Polynomial.C a + Polynomial.C b * Polynomial.X), by
        change fLin (Polynomial.C a + Polynomial.C b * Polynomial.X) = (a, b)
        simp [fLin, Polynomial.coeff_C, Polynomial.coeff_X]⟩⟩
  let eQuot : D ≃ₗ[A] (Polynomial A ⧸ J.restrictScalars A) :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }
  have hwrA : RingTheory.Sequence.IsWeaklyRegular D rs :=
    ((eQuot.trans eLin).isWeaklyRegular_congr rs).mpr (isWeaklyRegular_prod rs hreg.1)
  have hwrD : RingTheory.Sequence.IsWeaklyRegular D (rs.map ι) := by
    refine ((AddEquiv.refl D).isWeaklyRegular_congr ?_).mp hwrA
    refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => ?_)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J (r • p) = ι r * Ideal.Quotient.mk J p
    rw [Polynomial.smul_eq_C_mul, map_mul]
    rfl
  have hregD : RingTheory.Sequence.IsRegular D (rs.map ι) := by
    refine ⟨hwrD, ?_⟩
    intro htop
    have hspan : Ideal.ofList (rs.map ι) = ⊤ := by
      simpa [Ideal.smul_eq_mul, Ideal.mul_top] using htop.symm
    have hmap : Ideal.map π (Ideal.ofList (rs.map ι)) = ⊤ := by
      rw [hspan, Ideal.map_top]
    rw [Ideal.map_ofList, List.map_map] at hmap
    have hid : (π ∘ ι) = id := funext hπι
    rw [hid, List.map_id] at hmap
    apply hreg.top_ne_smul
    simpa [Ideal.smul_eq_mul, Ideal.mul_top] using hmap.symm
  refine ⟨inferInstance, inferInstance, rs.map ι, hregD, ?_⟩
  rw [List.length_map, hlen, hdimD]

/-! ### Section 2: The Macaulay quartic ring and its associated prime -/

abbrev S4 := MvPolynomial (Fin 4) ℚ
abbrev S2 := MvPolynomial (Fin 2) ℚ

noncomputable abbrev xVar : S4 := MvPolynomial.X 0
noncomputable abbrev yVar : S4 := MvPolynomial.X 1
noncomputable abbrev zVar : S4 := MvPolynomial.X 2
noncomputable abbrev wVar : S4 := MvPolynomial.X 3

noncomputable abbrev sVar : S2 := MvPolynomial.X 0
noncomputable abbrev tVar : S2 := MvPolynomial.X 1

noncomputable def f1 : S4 := xVar * wVar - yVar * zVar
noncomputable def f2 : S4 := yVar ^ 3 - xVar ^ 2 * zVar
noncomputable def g3 : S4 := xVar * zVar ^ 2 - yVar ^ 2 * wVar
noncomputable def g4 : S4 := zVar ^ 3 - yVar * wVar ^ 2

noncomputable def I0 : Ideal S4 := Ideal.span ({f1, f2} : Set S4)
noncomputable def J0 : Ideal S4 := Ideal.span ({f1, f2, g3, g4} : Set S4)

abbrev R_aff := S4 ⧸ I0

noncomputable def phi : S4 →ₐ[ℚ] S2 :=
  MvPolynomial.aeval ![sVar ^ 4, sVar ^ 3 * tVar, sVar * tVar ^ 3, tVar ^ 4]

@[simp] lemma phi_x : phi xVar = sVar ^ 4 := by simp [phi]
@[simp] lemma phi_y : phi yVar = sVar ^ 3 * tVar := by simp [phi]
@[simp] lemma phi_z : phi zVar = sVar * tVar ^ 3 := by simp [phi]
@[simp] lemma phi_w : phi wVar = tVar ^ 4 := by simp [phi]

noncomputable def p0 : Ideal S4 := RingHom.ker phi.toRingHom

instance p0_isPrime : p0.IsPrime := RingHom.ker_isPrime phi.toRingHom

lemma f1_mem_p0 : f1 ∈ p0 := by
  change phi f1 = 0
  simp only [f1, map_sub, map_mul, phi_x, phi_y, phi_z, phi_w]
  ring

lemma f2_mem_p0 : f2 ∈ p0 := by
  change phi f2 = 0
  simp only [f2, map_sub, map_mul, map_pow, phi_x, phi_y, phi_z]
  ring

lemma g3_mem_p0 : g3 ∈ p0 := by
  change phi g3 = 0
  simp only [g3, map_sub, map_mul, map_pow, phi_x, phi_y, phi_z, phi_w]
  ring

lemma g4_mem_p0 : g4 ∈ p0 := by
  change phi g4 = 0
  simp only [g4, map_sub, map_mul, map_pow, phi_y, phi_z, phi_w]
  ring

lemma I0_le_p0 : I0 ≤ p0 := by
  rw [I0, Ideal.span_le]
  intro h hh
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  rcases hh with rfl | rfl
  · exact f1_mem_p0
  · exact f2_mem_p0

lemma J0_le_p0 : J0 ≤ p0 := by
  rw [J0, Ideal.span_le]
  intro h hh
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact f1_mem_p0
  · exact f2_mem_p0
  · exact g3_mem_p0
  · exact g4_mem_p0

def IsReducedExp (e : Fin 4 →₀ ℕ) : Prop :=
  (e 2 = 0 ∧ e 1 ≤ 2) ∨ (e 2 = 1 ∧ e 1 = 0) ∨ (e 2 = 2 ∧ e 1 = 0 ∧ e 0 = 0)

noncomputable def phiExp (e : Fin 4 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (4 * e 0 + 3 * e 1 + e 2) + Finsupp.single 1 (e 1 + 3 * e 2 + 4 * e 3)

lemma phi_monomial (e : Fin 4 →₀ ℕ) (c : ℚ) :
    phi (MvPolynomial.monomial e c) = MvPolynomial.monomial (phiExp e) c := by
  have h1 : MvPolynomial.monomial e c =
      MvPolynomial.C c * (xVar ^ e 0 * (yVar ^ e 1 * (zVar ^ e 2 * wVar ^ e 3))) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
    ring
  rw [h1, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    phi_x, phi_y, phi_z, phi_w]
  have hC : phi (MvPolynomial.C c) = MvPolynomial.C c := by simp [phi]
  rw [hC, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  have hpow : (sVar ^ (4 * e 0)) * ((sVar ^ (3 * e 1) * tVar ^ e 1) *
      ((sVar ^ e 2 * tVar ^ (3 * e 2)) * tVar ^ (4 * e 3))) =
      sVar ^ (4 * e 0 + 3 * e 1 + e 2) * tVar ^ (e 1 + 3 * e 2 + 4 * e 3) := by
    simp only [pow_add]; ring
  rw [hpow, sVar, tVar, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial, mul_one, mul_one]
  rfl

lemma phiExp_inj_on_reduced {e₁ e₂ : Fin 4 →₀ ℕ}
    (h₁ : IsReducedExp e₁) (h₂ : IsReducedExp e₂) (heq : phiExp e₁ = phiExp e₂) :
    e₁ = e₂ := by
  have hs : 4 * e₁ 0 + 3 * e₁ 1 + e₁ 2 = 4 * e₂ 0 + 3 * e₂ 1 + e₂ 2 := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    simpa [phiExp] using this
  have ht : e₁ 1 + 3 * e₁ 2 + 4 * e₁ 3 = e₂ 1 + 3 * e₂ 2 + 4 * e₂ 3 := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    simpa [phiExp] using this
  ext i
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    rcases h₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b, h1c⟩ <;>
    rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c⟩ <;>
    omega

lemma exists_reduced_exp (e : Fin 4 →₀ ℕ) :
    ∃ e' : Fin 4 →₀ ℕ, IsReducedExp e' ∧
      MvPolynomial.monomial e (1 : ℚ) - MvPolynomial.monomial e' (1 : ℚ) ∈ J0 := by
  suffices ∀ n : ℕ, ∀ e : Fin 4 →₀ ℕ, e 1 + 2 * e 2 ≤ n →
      ∃ e' : Fin 4 →₀ ℕ, IsReducedExp e' ∧
        MvPolynomial.monomial e (1 : ℚ) - MvPolynomial.monomial e' (1 : ℚ) ∈ J0 from
    this (e 1 + 2 * e 2) e le_rfl
  intro n
  induction n with
  | zero =>
    intro e he
    refine ⟨e, Or.inl ⟨by omega, by omega⟩, by simp⟩
  | succ n ih =>
    intro e he
    by_cases h12 : 1 ≤ e 1 ∧ 1 ≤ e 2
    · let d : Fin 4 →₀ ℕ := e - Finsupp.single 1 1 - Finsupp.single 2 1
      let e₁ : Fin 4 →₀ ℕ := d + Finsupp.single 0 1 + Finsupp.single 3 1
      have he_eq : e = d + (Finsupp.single 1 1 + Finsupp.single 2 1) := by
        ext i; fin_cases i <;> simp [d] <;> omega
      have he1_eq : e₁ = d + (Finsupp.single 0 1 + Finsupp.single 3 1) := by
        simp [e₁, add_assoc]
      have hdrop : e₁ 1 + 2 * e₁ 2 ≤ n := by simp [e₁, d]; omega
      obtain ⟨e', hred, hmem⟩ := ih e₁ hdrop
      refine ⟨e', hred, ?_⟩
      have hstep : MvPolynomial.monomial e (1 : ℚ) - MvPolynomial.monomial e₁ (1 : ℚ) =
          MvPolynomial.monomial d (1 : ℚ) * (-f1) := by
        rw [f1, mul_neg, mul_sub, neg_sub, he_eq, he1_eq]
        simp only [xVar, yVar, zVar, wVar, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      have hstep_mem : MvPolynomial.monomial e (1 : ℚ) - MvPolynomial.monomial e₁ (1 : ℚ) ∈ J0 := by
        rw [hstep]
        exact Ideal.mul_mem_left J0 _ (J0.neg_mem (Ideal.subset_span (by simp)))
      have := Ideal.add_mem J0 hstep_mem hmem
      simpa using this
    · by_cases h1 : 3 ≤ e 1
      · let d : Fin 4 →₀ ℕ := e - Finsupp.single 1 3
        let e₁ : Fin 4 →₀ ℕ := d + Finsupp.single 0 2 + Finsupp.single 2 1
        have he_eq : e = d + Finsupp.single 1 3 := by
          ext i; fin_cases i <;> (simp [d]; try omega)
        have he1_eq : e₁ = d + (Finsupp.single 0 2 + Finsupp.single 2 1) := by
          simp [e₁, add_assoc]
        have hdrop : e₁ 1 + 2 * e₁ 2 ≤ n := by simp [e₁, d]; omega
        obtain ⟨e', hred, hmem⟩ := ih e₁ hdrop
        refine ⟨e', hred, ?_⟩
        have hstep : MvPolynomial.monomial e (1 : ℚ) - MvPolynomial.monomial e₁ (1 : ℚ) =
            MvPolynomial.monomial d (1 : ℚ) * f2 := by
          rw [f2, mul_sub, he_eq, he1_eq, xVar, yVar, zVar,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
          simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        have hstep_mem : MvPolynomial.monomial e (1 : ℚ) - MvPolynomial.monomial e₁ (1 : ℚ) ∈ J0 := by
          rw [hstep]
          exact Ideal.mul_mem_left J0 _ (Ideal.subset_span (by simp))
        have := Ideal.add_mem J0 hstep_mem hmem
        simpa using this
      · by_cases h2 : 3 ≤ e 2
        · let d : Fin 4 →₀ ℕ := e - Finsupp.single 2 3
          let e₁ : Fin 4 →₀ ℕ := d + Finsupp.single 1 1 + Finsupp.single 3 2
          have he_eq : e = d + Finsupp.single 2 3 := by
            ext i; fin_cases i <;> (simp [d]; try omega)
          have he1_eq : e₁ = d + (Finsupp.single 1 1 + Finsupp.single 3 2) := by
            simp [e₁, add_assoc]
          have hdrop : e₁ 1 + 2 * e₁ 2 ≤ n := by simp [e₁, d]; omega
          obtain ⟨e', hred, hmem⟩ := ih e₁ hdrop
          refine ⟨e', hred, ?_⟩
          have hstep : MvPolynomial.monomial e (1 : ℚ) - MvPolynomial.monomial e₁ (1 : ℚ) =
              MvPolynomial.monomial d (1 : ℚ) * g4 := by
            rw [g4, mul_sub, he_eq, he1_eq, yVar, zVar, wVar,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
          have hstep_mem : MvPolynomial.monomial e (1 : ℚ) - MvPolynomial.monomial e₁ (1 : ℚ) ∈ J0 := by
            rw [hstep]
            exact Ideal.mul_mem_left J0 _ (Ideal.subset_span (by simp))
          have := Ideal.add_mem J0 hstep_mem hmem
          simpa using this
        · by_cases h02 : e 2 = 2 ∧ 1 ≤ e 0
          · let d : Fin 4 →₀ ℕ := e - Finsupp.single 0 1 - Finsupp.single 2 2
            let e₁ : Fin 4 →₀ ℕ := d + Finsupp.single 1 2 + Finsupp.single 3 1
            have he_eq : e = d + (Finsupp.single 0 1 + Finsupp.single 2 2) := by
              ext i; fin_cases i <;> (simp [d]; try omega)
            have he1_eq : e₁ = d + (Finsupp.single 1 2 + Finsupp.single 3 1) := by
              simp [e₁, add_assoc]
            have hdrop : e₁ 1 + 2 * e₁ 2 ≤ n := by simp [e₁, d]; omega
            obtain ⟨e', hred, hmem⟩ := ih e₁ hdrop
            refine ⟨e', hred, ?_⟩
            have hstep : MvPolynomial.monomial e (1 : ℚ) - MvPolynomial.monomial e₁ (1 : ℚ) =
                MvPolynomial.monomial d (1 : ℚ) * g3 := by
              rw [g3, mul_sub, he_eq, he1_eq, xVar, yVar, zVar, wVar,
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
              simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
            have hstep_mem : MvPolynomial.monomial e (1 : ℚ) - MvPolynomial.monomial e₁ (1 : ℚ) ∈ J0 := by
              rw [hstep]
              exact Ideal.mul_mem_left J0 _ (Ideal.subset_span (by simp))
            have := Ideal.add_mem J0 hstep_mem hmem
            simpa using this
          · refine ⟨e, ?_, by simp⟩
            unfold IsReducedExp
            omega

lemma exists_reduced_poly (h : S4) :
    ∃ h' : S4, (∀ e ∈ h'.support, IsReducedExp e) ∧ h - h' ∈ J0 := by
  induction h using MvPolynomial.induction_on' with
  | monomial e c =>
    obtain ⟨e', hred, hmem⟩ := exists_reduced_exp e
    refine ⟨MvPolynomial.monomial e' c, ?_, ?_⟩
    · intro d hd
      have := MvPolynomial.support_monomial_subset hd
      simp only [Finset.mem_singleton] at this
      rwa [this]
    · have hmul : MvPolynomial.monomial e c - MvPolynomial.monomial e' c =
          MvPolynomial.C c * (MvPolynomial.monomial e 1 - MvPolynomial.monomial e' 1) := by
        simp [mul_sub, MvPolynomial.C_mul_monomial]
      rw [hmul]
      exact Ideal.mul_mem_left J0 _ hmem
  | add p q ihp ihq =>
    obtain ⟨p', hp'red, hp'mem⟩ := ihp
    obtain ⟨q', hq'red, hq'mem⟩ := ihq
    refine ⟨p' + q', ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hdp | hdq
      · exact hp'red d hdp
      · exact hq'red d hdq
    · have : p + q - (p' + q') = (p - p') + (q - q') := by ring
      rw [this]
      exact Ideal.add_mem J0 hp'mem hq'mem

lemma p0_eq_J0 : p0 = J0 := by
  apply le_antisymm _ J0_le_p0
  intro h hh
  obtain ⟨h', hred, hsub⟩ := exists_reduced_poly h
  have hh'p0 : h' ∈ p0 := by
    have : h' = h - (h - h') := by ring
    rw [this]
    exact Ideal.sub_mem p0 hh (J0_le_p0 hsub)
  have hphi0 : phi h' = 0 := hh'p0
  have hh'0 : h' = 0 := by
    by_contra hne
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
    have hcoeff : MvPolynomial.coeff (phiExp e) (phi h') = 0 := by rw [hphi0]; simp
    have hsum : phi h' = ∑ d ∈ h'.support, MvPolynomial.monomial (phiExp d) (h'.coeff d) := by
      conv_lhs => rw [h'.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => phi_monomial d (h'.coeff d)
    rw [hsum, MvPolynomial.coeff_sum] at hcoeff
    have heq : ∑ d ∈ h'.support, MvPolynomial.coeff (phiExp e)
        (MvPolynomial.monomial (phiExp d) (h'.coeff d)) = h'.coeff e := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro d hd hde
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq'
        exact hde (phiExp_inj_on_reduced (hred d hd) (hred e he) heq')
      · intro hnot; exact absurd he hnot
    rw [heq] at hcoeff
    exact MvPolynomial.mem_support_iff.mp he hcoeff
  rw [hh'0, sub_zero] at hsub
  exact hsub

noncomputable def pAff : Ideal R_aff := Ideal.map (Ideal.Quotient.mk I0) p0

instance pAff_isPrime : pAff.IsPrime := by
  refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker]
  exact I0_le_p0

lemma pAff_comap_eq_p0 : Ideal.comap (Ideal.Quotient.mk I0) pAff = p0 := by
  rw [pAff, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  have hker : Ideal.comap (Ideal.Quotient.mk I0) ⊥ = I0 := Ideal.mk_ker
  rw [hker]
  exact sup_eq_left.mpr I0_le_p0

lemma pAff_mem_associatedPrimes : pAff ∈ associatedPrimes R_aff R_aff := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  refine ⟨inferInstance, Ideal.Quotient.mk I0 (xVar ^ 2), ?_⟩
  ext r
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  have hmem_p : Ideal.Quotient.mk I0 h ∈ pAff ↔ h ∈ p0 := by
    change h ∈ Ideal.comap (Ideal.Quotient.mk I0) pAff ↔ h ∈ p0
    rw [pAff_comap_eq_p0]
  rw [hmem_p]
  constructor
  · intro hp
    rw [p0_eq_J0] at hp
    have hle : J0 ≤ Submodule.colon (I0 : Submodule S4 S4) {xVar ^ 2} := by
      rw [J0, Ideal.span_le]
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
      have hf1 : f1 ∈ I0 := Ideal.subset_span (by simp)
      have hf2 : f2 ∈ I0 := Ideal.subset_span (by simp)
      rcases hv with rfl | rfl | rfl | rfl
      · exact Ideal.mul_mem_right _ I0 hf1
      · exact Ideal.mul_mem_right _ I0 hf2
      · have hid : g3 * xVar ^ 2 = (-xVar * yVar ^ 2) * f1 + (-xVar * zVar) * f2 := by
          simp only [g3, f1, f2]; ring
        rw [hid]
        exact Ideal.add_mem I0 (Ideal.mul_mem_left I0 _ hf1) (Ideal.mul_mem_left I0 _ hf2)
      · have hid : g4 * xVar ^ 2 = (-(xVar * yVar * wVar + yVar ^ 2 * zVar)) * f1 + (-zVar ^ 2) * f2 := by
          simp only [g4, f1, f2]; ring
        rw [hid]
        exact Ideal.add_mem I0 (Ideal.mul_mem_left I0 _ hf1) (Ideal.mul_mem_left I0 _ hf2)
    have := hle hp
    rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this
  · intro hI
    have hp : h * xVar ^ 2 ∈ p0 := I0_le_p0 hI
    have hxnot : xVar ∉ p0 := by
      intro hx
      have h0 : sVar ^ 4 = (0 : S2) := by
        change phi xVar = 0 at hx
        simpa only [phi_x] using hx
      have h1 : MvPolynomial.coeff (Finsupp.single 0 4) (sVar ^ 4) = 0 := by rw [h0]; simp
      simp [sVar, MvPolynomial.X_pow_eq_monomial] at h1
    rcases p0_isPrime.mem_or_mem hp with hh | hx2
    · exact hh
    · exact absurd (p0_isPrime.mem_of_pow_mem 2 hx2) hxnot

/-! ### Local ring at the origin and its associated prime -/

noncomputable def m0 : Ideal S4 := RingHom.ker MvPolynomial.constantCoeff

instance m0_isMaximal : m0.IsMaximal := by
  have hsurj : Function.Surjective (MvPolynomial.constantCoeff (σ := Fin 4) (R := ℚ)) :=
    fun q => ⟨MvPolynomial.C q, by simp⟩
  let e : S4 ⧸ m0 ≃+* ℚ := RingHom.quotientKerEquivOfSurjective hsurj
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact e.toMulEquiv.isField (Field.toIsField ℚ)

lemma constantCoeff_phi (h : S4) :
    MvPolynomial.constantCoeff (phi h) = MvPolynomial.constantCoeff h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp [phi]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    fin_cases i <;> simp [map_mul, ih]

lemma p0_le_m0 : p0 ≤ m0 := by
  intro h hh
  have hphi : phi h = 0 := hh
  rw [m0, RingHom.mem_ker, ← constantCoeff_phi h, hphi, map_zero]

lemma I0_le_m0 : I0 ≤ m0 := I0_le_p0.trans p0_le_m0

noncomputable def mAff : Ideal R_aff := Ideal.map (Ideal.Quotient.mk I0) m0

instance mAff_isMaximal : mAff.IsMaximal := by
  refine Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker]
  exact I0_le_m0

lemma mAff_comap_eq_m0 : Ideal.comap (Ideal.Quotient.mk I0) mAff = m0 := by
  rw [mAff, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  have hker : Ideal.comap (Ideal.Quotient.mk I0) ⊥ = I0 := Ideal.mk_ker
  rw [hker]
  exact sup_eq_left.mpr I0_le_m0

lemma pAff_le_mAff : pAff ≤ mAff := Ideal.map_mono p0_le_m0

/-! ### Section 3: Non-Cohen-Macaulayness of `R_loc / pLoc` and `R_aff / pAff` -/

noncomputable abbrev A_ring : Subring S2 := phi.toRingHom.range

noncomputable def mA : Ideal A_ring := RingHom.ker (MvPolynomial.constantCoeff.comp A_ring.subtype)

instance mA_isMaximal : mA.IsMaximal := by
  have hsurj : Function.Surjective (MvPolynomial.constantCoeff.comp A_ring.subtype) := by
    intro q
    refine ⟨⟨MvPolynomial.C q, MvPolynomial.C q, by simp [phi]⟩, by simp⟩
  let e : A_ring ⧸ mA ≃+* ℚ := RingHom.quotientKerEquivOfSurjective hsurj
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact e.toMulEquiv.isField (Field.toIsField ℚ)

noncomputable def xA : A_ring := ⟨sVar ^ 4, xVar, phi_x⟩
noncomputable def yA : A_ring := ⟨sVar ^ 3 * tVar, yVar, phi_y⟩
noncomputable def zA : A_ring := ⟨sVar * tVar ^ 3, zVar, phi_z⟩
noncomputable def wA : A_ring := ⟨tVar ^ 4, wVar, phi_w⟩

lemma m0_eq_span : m0 = Ideal.span ({xVar, yVar, zVar, wVar} : Set S4) := by
  apply le_antisymm
  · intro h hh
    have h0 : MvPolynomial.constantCoeff h = 0 := hh
    rw [h.as_sum]
    refine Ideal.sum_mem _ fun e he => ?_
    by_cases he0 : e = 0
    · exfalso
      rw [he0] at he
      exact MvPolynomial.mem_support_iff.mp he (by rwa [← MvPolynomial.constantCoeff_eq])
    · have hex : ∃ i : Fin 4, 1 ≤ e i := by
        by_contra hall
        push Not at hall
        apply he0
        ext i
        exact Nat.lt_one_iff.mp (hall i)
      obtain ⟨i, hi⟩ := hex
      have hdiv : MvPolynomial.monomial e (h.coeff e) =
          MvPolynomial.monomial (e - Finsupp.single i 1) (h.coeff e) * MvPolynomial.X i := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        apply congrArg (fun f => MvPolynomial.monomial f (h.coeff e))
        ext j
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [hji]
      rw [hdiv]
      apply Ideal.mul_mem_left
      fin_cases i <;> exact Ideal.subset_span (by simp)
  · rw [Ideal.span_le]
    intro h hh
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> simp [m0]

lemma mA_eq_span : mA = Ideal.span ({xA, yA, zA, wA} : Set A_ring) := by
  apply le_antisymm
  · rintro ⟨a, h, rfl⟩ ha
    have hm0 : h ∈ m0 := by
      rw [m0, RingHom.mem_ker, ← constantCoeff_phi h]
      exact ha
    rw [m0_eq_span] at hm0
    have hmap : Ideal.map phi.toRingHom.rangeRestrict (Ideal.span ({xVar, yVar, zVar, wVar} : Set S4)) =
        Ideal.span ({xA, yA, zA, wA} : Set A_ring) := by
      rw [Ideal.map_span]
      congr 1
      ext u
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩
        · exact Or.inl (Subtype.ext phi_x)
        · exact Or.inr (Or.inl (Subtype.ext phi_y))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext phi_z)))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext phi_w)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨xVar, Or.inl rfl, Subtype.ext phi_x⟩
        · exact ⟨yVar, Or.inr (Or.inl rfl), Subtype.ext phi_y⟩
        · exact ⟨zVar, Or.inr (Or.inr (Or.inl rfl)), Subtype.ext phi_z⟩
        · exact ⟨wVar, Or.inr (Or.inr (Or.inr rfl)), Subtype.ext phi_w⟩
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hm0
  · rw [Ideal.span_le]
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl <;>
      simp [mA, xA, yA, zA, wA, sVar, tVar, map_pow, map_mul]

noncomputable def evalT0 : S2 →+* Polynomial ℚ :=
  (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℚ)]).toRingHom

@[simp] lemma evalT0_s : evalT0 sVar = Polynomial.X := by simp [evalT0, sVar]
@[simp] lemma evalT0_t : evalT0 tVar = 0 := by simp [evalT0, tVar]
@[simp] lemma evalT0_C (q : ℚ) : evalT0 (MvPolynomial.C q) = Polynomial.C q := by simp [evalT0]

lemma eval_zero_evalT0 (a : S2) : Polynomial.eval 0 (evalT0 a) = MvPolynomial.constantCoeff a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    fin_cases i
    · change Polynomial.eval 0 (evalT0 (p * sVar)) = _
      simp [map_mul]
    · change Polynomial.eval 0 (evalT0 (p * tVar)) = _
      simp [map_mul]

lemma mA_primeCompl_le_nzd : mA.primeCompl ≤ nonZeroDivisors A_ring :=
  le_nonZeroDivisors_of_noZeroDivisors (fun h0 => by simp at h0)

lemma two_le_ringKrullDim_B_gen (B : Type) [CommRing B] [Algebra A_ring B]
    [IsLocalization.AtPrime B mA] : (2 : WithBot ℕ∞) ≤ ringKrullDim B := by
  have : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B mA
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B mA_primeCompl_le_nzd
  let q1A : Ideal A_ring := RingHom.ker (evalT0.comp A_ring.subtype)
  have hq1_prime : q1A.IsPrime := RingHom.ker_isPrime _
  have hq1_le_mA : q1A ≤ mA := by
    rintro ⟨a, ha⟩ hq
    have hev : evalT0 a = 0 := hq
    rw [mA, RingHom.mem_ker, RingHom.comp_apply, Subring.coe_subtype, ← eval_zero_evalT0 a, hev,
      Polynomial.eval_zero]
  have hq1_ne_bot : q1A ≠ ⊥ := by
    intro hbot
    have hw : wA ∈ q1A := by
      rw [RingHom.mem_ker, RingHom.comp_apply, Subring.coe_subtype]
      have hwval : wA.1 = tVar ^ 4 := rfl
      rw [hwval, map_pow, evalT0_t, zero_pow (by decide)]
    rw [hbot, Ideal.mem_bot] at hw
    have h0 : (tVar ^ 4 : S2) = 0 := congrArg Subtype.val hw
    have h1 : MvPolynomial.coeff (Finsupp.single 1 4) (tVar ^ 4) = 0 := by rw [h0]; simp
    simp [tVar, MvPolynomial.X_pow_eq_monomial] at h1
  have hq1_lt_mA : q1A < mA := by
    refine lt_of_le_of_ne hq1_le_mA fun heq => ?_
    have hx : xA ∈ mA := by
      rw [mA_eq_span]; exact Ideal.subset_span (by simp)
    rw [← heq, RingHom.mem_ker, RingHom.comp_apply, Subring.coe_subtype] at hx
    have hxval : xA.1 = sVar ^ 4 := rfl
    rw [hxval, map_pow, evalT0_s] at hx
    have h1 : ((Polynomial.X : Polynomial ℚ) ^ 4).coeff 4 = 0 := by rw [hx]; simp
    simp at h1
  let q1B : Ideal B := Ideal.map (algebraMap A_ring B) q1A
  have hdisj : Disjoint (mA.primeCompl : Set A_ring) (q1A : Set A_ring) :=
    Set.disjoint_left.mpr fun a ha hq => ha (hq1_le_mA hq)
  have hq1B_prime : q1B.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint mA.primeCompl B q1A hq1_prime hdisj
  have hq1B_under : Ideal.comap (algebraMap A_ring B) q1B = q1A :=
    IsLocalization.under_map_of_isPrime_disjoint mA.primeCompl B hq1_prime hdisj
  have hbot_prime : (⊥ : Ideal B).IsPrime := Ideal.isPrime_bot
  have hinj : Function.Injective (algebraMap A_ring B) :=
    IsLocalization.injective B mA_primeCompl_le_nzd
  have hq1B_ne_bot : (⊥ : Ideal B) < q1B := by
    refine lt_of_le_of_ne bot_le fun heq => hq1_ne_bot ?_
    rw [← hq1B_under, ← heq]
    ext a
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  have hq1B_lt_max : q1B < IsLocalRing.maximalIdeal B := by
    have hle : q1B ≤ IsLocalRing.maximalIdeal B := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal mA B]
      exact Ideal.map_mono hq1_le_mA
    refine lt_of_le_of_ne hle fun heq => hq1_lt_mA.ne ?_
    rw [← hq1B_under, heq]
    exact IsLocalization.AtPrime.under_maximalIdeal B mA
  let l : LTSeries (PrimeSpectrum B) :=
    { length := 2
      toFun := ![⟨⊥, hbot_prime⟩, ⟨q1B, hq1B_prime⟩, ⟨IsLocalRing.maximalIdeal B, inferInstance⟩]
      step := fun i => by
        fin_cases i
        · exact hq1B_ne_bot
        · exact hq1B_lt_max }
  rw [ringKrullDim, Order.krullDim_eq_iSup_length]
  exact le_trans (by simp [l]) (WithBot.coe_le_coe.mpr (le_iSup (fun s : LTSeries (PrimeSpectrum B) => (s.length : ℕ∞)) l))

/-- Elementary depth `< 2` obstruction: if `B` is a local domain, `x ≠ 0`, and `y` is annihilated
modulo `x` by the maximal ideal `m`, yet `y ∉ x B`, then `B` admits no regular sequence of
length `2` in `m`. -/
lemma not_exists_isRegular_two_of_socle {B : Type*} [CommRing B] [IsLocalRing B] [IsDomain B]
    {r₁ r₂ x y : B} (hr₁ : r₁ ∈ IsLocalRing.maximalIdeal B)
    (hr₂ : r₂ ∈ IsLocalRing.maximalIdeal B)
    (hreg : RingTheory.Sequence.IsWeaklyRegular B [r₁, r₂])
    (hx : x ≠ 0)
    (hsoc : ∀ r ∈ IsLocalRing.maximalIdeal B, r * y ∈ Ideal.span ({x} : Set B))
    (hnot : y ∉ Ideal.span ({x} : Set B)) : False := by
  rw [isWeaklyRegular_pair_iff, isSMulRegular_quotSMulTop_iff] at hreg
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hsoc r₁ hr₁)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hsoc r₂ hr₂)
  have hrel : r₂ * u = r₁ * v := by
    apply mul_left_cancel₀ hx
    calc
      x * (r₂ * u) = r₂ * (x * u) := by ring
      _ = r₂ * (r₁ * y) := by rw [← hu]
      _ = r₁ * (r₂ * y) := by ring
      _ = r₁ * (x * v) := by rw [hv]
      _ = x * (r₁ * v) := by ring
  have hu_zero : Ideal.Quotient.mk (Ideal.span ({r₁} : Set B)) u = 0 := by
    apply hreg.2
    dsimp only
    rw [smul_zero]
    change Ideal.Quotient.mk (Ideal.span ({r₁} : Set B)) (r₂ * u) = 0
    rw [hrel, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hu_zero)
  have hy_eq : y = x * w := by
    apply hreg.1
    change r₁ * y = r₁ * (x * w)
    rw [hu, hw]
    ring
  exact hnot (Ideal.mem_span_singleton.mpr ⟨w, hy_eq⟩)

lemma not_isCohenMacaulayLocalRing_B_gen (B : Type) [CommRing B] [Algebra A_ring B]
    [IsLocalization.AtPrime B mA] : ¬ IsCohenMacaulayLocalRing B := by
  rintro ⟨hNoeth, hLoc, rs, hreg, hlen⟩
  have : IsNoetherianRing B := hNoeth
  have : IsLocalRing B := hLoc
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B mA_primeCompl_le_nzd
  have h2le : 2 ≤ rs.length := by
    have h2 : (2 : WithBot ℕ∞) ≤ (rs.length : WithBot ℕ∞) := by
      rw [hlen]
      exact two_le_ringKrullDim_B_gen B
    exact_mod_cast h2
  rcases rs with _ | ⟨r₁, _ | ⟨r₂, rs'⟩⟩
  · simp at h2le
  · simp at h2le
  have hwr2 : RingTheory.Sequence.IsWeaklyRegular B [r₁, r₂] := by
    have h1 := hreg.1
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_cons_iff] at h1
    rw [isWeaklyRegular_pair_iff]
    exact ⟨h1.1, h1.2.1⟩
  have hne_top : Ideal.ofList (r₁ :: r₂ :: rs') ≠ ⊤ := by
    intro htop
    apply hreg.top_ne_smul
    simpa [Ideal.smul_eq_mul, Ideal.mul_top] using htop.symm
  have hr₁_mem : r₁ ∈ IsLocalRing.maximalIdeal B :=
    IsLocalRing.le_maximalIdeal hne_top (Ideal.subset_span (by simp))
  have hr₂_mem : r₂ ∈ IsLocalRing.maximalIdeal B :=
    IsLocalRing.le_maximalIdeal hne_top (Ideal.subset_span (by simp))
  let mB : Ideal B := IsLocalRing.maximalIdeal B
  let xB : B := algebraMap A_ring B xA
  let yB : B := algebraMap A_ring B yA
  let zB : B := algebraMap A_ring B zA
  let wB : B := algebraMap A_ring B wA
  have hinj : Function.Injective (algebraMap A_ring B) :=
    IsLocalization.injective B mA_primeCompl_le_nzd
  have hxB_ne : xB ≠ 0 := by
    intro h0
    have hx0 : xA = 0 := hinj (h0.trans (map_zero _).symm)
    have hs0 : (sVar ^ 4 : S2) = 0 := congrArg Subtype.val hx0
    have h1 : MvPolynomial.coeff (Finsupp.single 0 4) (sVar ^ 4) = 0 := by rw [hs0]; simp
    simp [sVar, MvPolynomial.X_pow_eq_monomial] at h1
  have hmB_span : mB = Ideal.span ({xB, yB, zB, wB} : Set B) := by
    rw [show mB = IsLocalRing.maximalIdeal B from rfl,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal mA B, mA_eq_span, Ideal.map_span]
    congr 1
    ext u
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [xB, yB, zB, wB]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨xA, Or.inl rfl, rfl⟩
      · exact ⟨yA, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨zA, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨wA, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  have hsoc : ∀ r ∈ IsLocalRing.maximalIdeal B, r * yB ^ 2 ∈ Ideal.span ({xB} : Set B) := by
    have hle : mB ≤ Submodule.colon (Ideal.span ({xB} : Set B) : Submodule B B) {yB ^ 2} := by
      rw [hmB_span, Ideal.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨yB ^ 2, rfl⟩
      · refine ⟨xB * zB, ?_⟩
        change algebraMap A_ring B yA * algebraMap A_ring B yA ^ 2 =
          algebraMap A_ring B xA * (algebraMap A_ring B xA * algebraMap A_ring B zA)
        rw [← map_pow, ← map_mul, ← map_mul, ← map_mul]
        congr 1; apply Subtype.ext; simp only [xA, yA, zA, Subring.coe_mul, SubmonoidClass.coe_pow]; ring
      · refine ⟨yB * wB, ?_⟩
        change algebraMap A_ring B zA * algebraMap A_ring B yA ^ 2 =
          algebraMap A_ring B xA * (algebraMap A_ring B yA * algebraMap A_ring B wA)
        rw [← map_pow, ← map_mul, ← map_mul, ← map_mul]
        congr 1; apply Subtype.ext; simp only [xA, yA, zA, wA, Subring.coe_mul, SubmonoidClass.coe_pow]; ring
      · refine ⟨zB ^ 2, ?_⟩
        change algebraMap A_ring B wA * algebraMap A_ring B yA ^ 2 =
          algebraMap A_ring B xA * algebraMap A_ring B zA ^ 2
        rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
        congr 1; apply Subtype.ext; simp only [xA, yA, zA, wA, Subring.coe_mul, SubmonoidClass.coe_pow]; ring
    intro r hr
    have := hle hr
    rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this
  have hnot : yB ^ 2 ∉ Ideal.span ({xB} : Set B) := by
    intro hy2_mem
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hy2_mem
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective mA.primeCompl u
    have hmul : algebraMap A_ring B (b.1 * yA ^ 2) = algebraMap A_ring B (xA * a) := by
      have h1 : algebraMap A_ring B b.1 * yB ^ 2 =
          algebraMap A_ring B b.1 * (xB * IsLocalization.mk' B a b) :=
        congrArg (algebraMap A_ring B b.1 * ·) hu
      have h2 : algebraMap A_ring B b.1 * IsLocalization.mk' B a b = algebraMap A_ring B a :=
        IsLocalization.mk'_spec' B a b
      rw [mul_left_comm, h2] at h1
      simpa [xB, yB, map_mul, map_pow] using h1
    have hAeq : b.1 * yA ^ 2 = xA * a := hinj hmul
    have hS2eq : sVar ^ 4 * (b.1.1 * (sVar ^ 2 * tVar ^ 2)) = sVar ^ 4 * a.1 := by
      have := congrArg Subtype.val hAeq
      simp only [Subring.coe_mul, SubmonoidClass.coe_pow, xA, yA] at this
      calc
        sVar ^ 4 * (b.1.1 * (sVar ^ 2 * tVar ^ 2)) = b.1.1 * (sVar ^ 3 * tVar) ^ 2 := by ring
        _ = sVar ^ 4 * a.1 := this
    have hs4_ne : (sVar ^ 4 : S2) ≠ 0 := by
      intro h0
      have h1 : MvPolynomial.coeff (Finsupp.single 0 4) (sVar ^ 4) = 0 := by rw [h0]; simp
      simp [sVar, MvPolynomial.X_pow_eq_monomial] at h1
    have ha_eq : a.1 = b.1.1 * (sVar ^ 2 * tVar ^ 2) := (mul_left_cancel₀ hs4_ne hS2eq).symm
    let e22 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
    have hcoeff_rhs : MvPolynomial.coeff e22 (b.1.1 * (sVar ^ 2 * tVar ^ 2)) =
        MvPolynomial.constantCoeff b.1.1 := by
      have hmon : sVar ^ 2 * tVar ^ 2 = MvPolynomial.monomial e22 (1 : ℚ) := by
        simp [e22, sVar, tVar, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
      rw [hmon, mul_comm, MvPolynomial.coeff_monomial_mul']
      simp [MvPolynomial.constantCoeff_eq]
    have hcoeff_lhs : MvPolynomial.coeff e22 a.1 = 0 := by
      obtain ⟨h, hh⟩ := a.2
      rw [← hh]
      change MvPolynomial.coeff e22 (phi h) = 0
      have hsum : phi h = ∑ d ∈ h.support, MvPolynomial.monomial (phiExp d) (h.coeff d) := by
        conv_lhs => rw [h.as_sum]
        rw [map_sum]
        exact Finset.sum_congr rfl fun d _ => phi_monomial d (h.coeff d)
      rw [hsum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have hs : 4 * d 0 + 3 * d 1 + d 2 = 2 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        simpa [phiExp, e22] using this
      have ht : d 1 + 3 * d 2 + 4 * d 3 = 2 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simpa [phiExp, e22] using this
      have hd0 : d 0 = 0 := by omega
      have hd1 : d 1 = 0 := by omega
      omega
    have hb_ne : MvPolynomial.constantCoeff b.1.1 ≠ 0 := b.2
    rw [← ha_eq, hcoeff_lhs] at hcoeff_rhs
    exact hb_ne hcoeff_rhs.symm
  exact not_exists_isRegular_two_of_socle hr₁_mem hr₂_mem hwr2 hxB_ne hsoc hnot

noncomputable def eAffQuot : (R_aff ⧸ pAff) ≃+* A_ring :=
  (DoubleQuot.quotQuotEquivQuotOfLE I0_le_p0).trans (RingHom.quotientKerEquivRange phi.toRingHom)

lemma eAffQuot_mk_mk (h : S4) :
    eAffQuot (Ideal.Quotient.mk pAff (Ideal.Quotient.mk I0 h)) = phi.toRingHom.rangeRestrict h :=
  rfl

lemma local_part_quot_not_cm_and_ass (R : Type) [CommRing R] [Algebra R_aff R]
    [IsLocalization.AtPrime R mAff] :
    let pLoc : Ideal R := Ideal.map (algebraMap R_aff R) pAff
    pLoc ∈ associatedPrimes R R ∧ ¬ IsCohenMacaulayLocalRing (R ⧸ pLoc) := by
  intro pLoc
  have hdisj : Disjoint (mAff.primeCompl : Set R_aff) (pAff : Set R_aff) :=
    Set.disjoint_left.mpr fun r hrM hrp => hrM (pAff_le_mAff hrp)
  have hcomap : Ideal.comap (algebraMap R_aff R) pLoc = pAff :=
    IsLocalization.under_map_of_isPrime_disjoint mAff.primeCompl R inferInstance hdisj
  have hass : pLoc ∈ associatedPrimes R R := by
    apply Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      mAff.primeCompl (Algebra.linearMap R_aff R) pLoc
    rw [hcomap]
    exact pAff_mem_associatedPrimes
  refine ⟨hass, ?_⟩
  let B := Localization.AtPrime mA
  let qAff : R_aff →+* A_ring := eAffQuot.toRingHom.comp (Ideal.Quotient.mk pAff)
  let qAffB : R_aff →+* B := (algebraMap A_ring B).comp qAff
  have hqAff_m : ∀ r : mAff.primeCompl, IsUnit (qAffB r.1) := by
    rintro ⟨r, hr⟩
    have hm : qAff r ∈ mA.primeCompl := by
      obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective r
      intro hmem
      apply hr
      change h ∈ Ideal.comap (Ideal.Quotient.mk I0) mAff
      rw [mAff_comap_eq_m0, m0, RingHom.mem_ker, ← constantCoeff_phi h]
      exact hmem
    exact IsLocalization.map_units (S := B) (⟨qAff r, hm⟩ : mA.primeCompl)
  let toB_pre : R →+* B := IsLocalization.lift (M := mAff.primeCompl) (S := R) (g := qAffB) hqAff_m
  have hker_toB : pLoc ≤ RingHom.ker toB_pre := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change toB_pre (algebraMap R_aff R r) = 0
    rw [IsLocalization.lift_eq]
    have : Ideal.Quotient.mk pAff r = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hr
    simp [qAffB, qAff, this]
  let toB : R ⧸ pLoc →+* B := Ideal.Quotient.lift pLoc toB_pre (fun _ hx => hker_toB hx)
  let mkLoc : R_aff →+* R ⧸ pLoc := (Ideal.Quotient.mk pLoc).comp (algebraMap R_aff R)
  have hker_mkLoc : pAff ≤ RingHom.ker mkLoc := by
    intro r hr
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hr
  let fromA : A_ring →+* R ⧸ pLoc :=
    (Ideal.Quotient.lift pAff mkLoc (fun _ hx => hker_mkLoc hx)).comp eAffQuot.symm.toRingHom
  have hfromA_m : ∀ a : mA.primeCompl, IsUnit (fromA a.1) := by
    rintro ⟨a, ha⟩
    obtain ⟨h, hh⟩ := a.2
    have ha_eq : a = phi.toRingHom.rangeRestrict h := Subtype.ext hh.symm
    have hm : Ideal.Quotient.mk I0 h ∈ mAff.primeCompl := by
      intro hmem
      apply ha
      rw [ha_eq]
      change MvPolynomial.constantCoeff (phi h) = 0
      rw [constantCoeff_phi]
      have : h ∈ Ideal.comap (Ideal.Quotient.mk I0) mAff := hmem
      rwa [mAff_comap_eq_m0] at this
    have hu : IsUnit (algebraMap R_aff R (Ideal.Quotient.mk I0 h)) :=
      IsLocalization.map_units (S := R) (⟨Ideal.Quotient.mk I0 h, hm⟩ : mAff.primeCompl)
    have heq : fromA a = mkLoc (Ideal.Quotient.mk I0 h) := by
      rw [ha_eq]
      change (Ideal.Quotient.lift pAff mkLoc (fun _ hx => hker_mkLoc hx))
        (eAffQuot.symm (eAffQuot (Ideal.Quotient.mk pAff (Ideal.Quotient.mk I0 h)))) = _
      rw [eAffQuot.symm_apply_apply]
      rfl
    rw [heq]
    exact hu.map (Ideal.Quotient.mk pLoc)
  let fromB : B →+* R ⧸ pLoc := IsLocalization.lift (M := mA.primeCompl) (S := B) hfromA_m
  let e : (R ⧸ pLoc) ≃+* B := RingEquiv.ofRingHom toB fromB
    (by
      apply IsLocalization.ringHom_ext mA.primeCompl
      ext a
      obtain ⟨h, hh⟩ := a.2
      have ha_eq : a = phi.toRingHom.rangeRestrict h := Subtype.ext hh.symm
      rw [ha_eq]
      change toB (fromB (algebraMap A_ring B (phi.toRingHom.rangeRestrict h))) =
        algebraMap A_ring B (phi.toRingHom.rangeRestrict h)
      have h1 : fromB (algebraMap A_ring B (phi.toRingHom.rangeRestrict h)) =
          Ideal.Quotient.mk pLoc (algebraMap R_aff R (Ideal.Quotient.mk I0 h)) := by
        rw [IsLocalization.lift_eq]
        change (Ideal.Quotient.lift pAff mkLoc (fun _ hx => hker_mkLoc hx))
          (eAffQuot.symm (eAffQuot (Ideal.Quotient.mk pAff (Ideal.Quotient.mk I0 h)))) = _
        rw [eAffQuot.symm_apply_apply]
        rfl
      rw [h1]
      change toB_pre (algebraMap R_aff R (Ideal.Quotient.mk I0 h)) = _
      rw [IsLocalization.lift_eq]
      rfl)
    (by
      apply Ideal.Quotient.ringHom_ext
      apply IsLocalization.ringHom_ext mAff.primeCompl
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext'
      · ext q
        change fromB (toB (Ideal.Quotient.mk pLoc (algebraMap R_aff R
            (Ideal.Quotient.mk I0 (MvPolynomial.C q))))) =
          Ideal.Quotient.mk pLoc (algebraMap R_aff R (Ideal.Quotient.mk I0 (MvPolynomial.C q)))
        have h1 : toB (Ideal.Quotient.mk pLoc (algebraMap R_aff R
            (Ideal.Quotient.mk I0 (MvPolynomial.C q)))) =
            algebraMap A_ring B (eAffQuot (Ideal.Quotient.mk pAff (Ideal.Quotient.mk I0 (MvPolynomial.C q)))) := by
          change toB_pre (algebraMap R_aff R (Ideal.Quotient.mk I0 (MvPolynomial.C q))) = _
          rw [IsLocalization.lift_eq]
          rfl
        rw [h1, IsLocalization.lift_eq]
        change (Ideal.Quotient.lift pAff mkLoc (fun _ hx => hker_mkLoc hx))
          (eAffQuot.symm (eAffQuot (Ideal.Quotient.mk pAff (Ideal.Quotient.mk I0 (MvPolynomial.C q))))) = _
        rw [eAffQuot.symm_apply_apply]
        rfl
      · intro i
        change fromB (toB (Ideal.Quotient.mk pLoc (algebraMap R_aff R
            (Ideal.Quotient.mk I0 (MvPolynomial.X i))))) =
          Ideal.Quotient.mk pLoc (algebraMap R_aff R (Ideal.Quotient.mk I0 (MvPolynomial.X i)))
        have h1 : toB (Ideal.Quotient.mk pLoc (algebraMap R_aff R
            (Ideal.Quotient.mk I0 (MvPolynomial.X i)))) =
            algebraMap A_ring B (eAffQuot (Ideal.Quotient.mk pAff (Ideal.Quotient.mk I0 (MvPolynomial.X i)))) := by
          change toB_pre (algebraMap R_aff R (Ideal.Quotient.mk I0 (MvPolynomial.X i))) = _
          rw [IsLocalization.lift_eq]
          rfl
        rw [h1, IsLocalization.lift_eq]
        change (Ideal.Quotient.lift pAff mkLoc (fun _ hx => hker_mkLoc hx))
          (eAffQuot.symm (eAffQuot (Ideal.Quotient.mk pAff (Ideal.Quotient.mk I0 (MvPolynomial.X i))))) = _
        rw [eAffQuot.symm_apply_apply]
        rfl)
  exact fun hCM => not_isCohenMacaulayLocalRing_B_gen B (isCohenMacaulayLocalRing_of_ringEquiv e hCM)

lemma isCohenMacaulayRing_of_ringEquiv {R R' : Type*} [CommRing R] [CommRing R']
    (e : R ≃+* R') (h : IsCohenMacaulayRing R) : IsCohenMacaulayRing R' := by
  rcases h with ⟨hN, hCM⟩
  refine ⟨isNoetherianRing_of_ringEquiv R e, fun P hP => ?_⟩
  let Q : Ideal R := P.comap e.toRingHom
  have : Q.IsPrime := Ideal.IsPrime.comap e.toRingHom
  have hQ := hCM Q
  let fTo : Localization.AtPrime Q →+* Localization.AtPrime P :=
    IsLocalization.lift (M := Q.primeCompl)
      (g := (algebraMap R' (Localization.AtPrime P)).comp e.toRingHom)
      (fun ⟨x, hx⟩ => IsLocalization.map_units (S := Localization.AtPrime P) (⟨e x, hx⟩ : P.primeCompl))
  let fFrom : Localization.AtPrime P →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := P.primeCompl)
      (g := (algebraMap R (Localization.AtPrime Q)).comp e.symm.toRingHom)
      (fun ⟨y, hy⟩ => by
        have hmem : e.symm y ∈ Q.primeCompl := by
          intro hq
          apply hy
          have : e (e.symm y) ∈ P := hq
          simpa using this
        exact IsLocalization.map_units (S := Localization.AtPrime Q) (⟨e.symm y, hmem⟩ : Q.primeCompl))
  let eL : Localization.AtPrime Q ≃+* Localization.AtPrime P :=
    RingEquiv.ofRingHom fTo fFrom
      (by apply IsLocalization.ringHom_ext P.primeCompl; ext y; simp [fTo, fFrom])
      (by apply IsLocalization.ringHom_ext Q.primeCompl; ext x; simp [fTo, fFrom])
  exact isCohenMacaulayLocalRing_of_ringEquiv eL hQ

lemma not_isCohenMacaulayRing_quotAff : ¬ IsCohenMacaulayRing (R_aff ⧸ pAff) :=
  fun h => not_isCohenMacaulayLocalRing_B_gen (Localization.AtPrime mA)
    ((isCohenMacaulayRing_of_ringEquiv eAffQuot h).2 mA)

/-! ### Section 4: `ringKrullDim R_aff ≤ 2` and explicit regular sequence `[w, x - z]` on `R_aff` -/

/-- Evaluation setting variable `i` to `0` in `S4`. -/
noncomputable def evalZeroVar (i : Fin 4) : S4 →+* S4 :=
  (MvPolynomial.aeval (fun j : Fin 4 => if j = i then (0 : S4) else MvPolynomial.X j)).toRingHom

lemma sub_evalZeroVar_dvd (i : Fin 4) (p : S4) :
    MvPolynomial.X i ∣ (p - evalZeroVar i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : evalZeroVar i (MvPolynomial.C a) = MvPolynomial.C a := by simp [evalZeroVar]
    rw [this, sub_self]
    exact dvd_zero _
  | add p q ihp ihq =>
    rw [map_add]
    have : p + q - (evalZeroVar i p + evalZeroVar i q) = (p - evalZeroVar i p) + (q - evalZeroVar i q) := by ring
    rw [this]
    exact dvd_add ihp ihq
  | mul_X p j ih =>
    rw [map_mul]
    by_cases hji : j = i
    · subst hji
      have h0 : evalZeroVar j (MvPolynomial.X j) = 0 := by simp [evalZeroVar]
      rw [h0, mul_zero, sub_zero]
      exact dvd_mul_left _ _
    · have hxj : evalZeroVar i (MvPolynomial.X j) = MvPolynomial.X j := by simp [evalZeroVar, hji]
      rw [hxj, ← sub_mul]
      exact dvd_mul_of_dvd_left ih _

lemma dvd_of_evalZeroVar_eq_zero (i : Fin 4) {p : S4} (hp : evalZeroVar i p = 0) :
    MvPolynomial.X i ∣ p := by
  have := sub_evalZeroVar_dvd i p
  rwa [hp, sub_zero] at this

/-- Evaluation substituting `x ↦ z` in `S4`. -/
noncomputable def evalXeqZ : S4 →+* S4 :=
  (MvPolynomial.aeval ![zVar, yVar, zVar, wVar]).toRingHom

@[simp] lemma evalXeqZ_x : evalXeqZ xVar = zVar := by simp [evalXeqZ]
@[simp] lemma evalXeqZ_y : evalXeqZ yVar = yVar := by simp [evalXeqZ]
@[simp] lemma evalXeqZ_z : evalXeqZ zVar = zVar := by simp [evalXeqZ]
@[simp] lemma evalXeqZ_w : evalXeqZ wVar = wVar := by simp [evalXeqZ]

lemma sub_evalXeqZ_dvd (p : S4) : (xVar - zVar) ∣ (p - evalXeqZ p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : evalXeqZ (MvPolynomial.C a) = MvPolynomial.C a := by simp [evalXeqZ]
    rw [this, sub_self]
    exact dvd_zero _
  | add p q ihp ihq =>
    rw [map_add]
    have : p + q - (evalXeqZ p + evalXeqZ q) = (p - evalXeqZ p) + (q - evalXeqZ q) := by ring
    rw [this]
    exact dvd_add ihp ihq
  | mul_X p j ih =>
    rw [map_mul]
    fin_cases j
    · change (xVar - zVar) ∣ (p * xVar - evalXeqZ p * evalXeqZ xVar)
      rw [evalXeqZ_x]
      have : p * xVar - evalXeqZ p * zVar = (p - evalXeqZ p) * xVar + evalXeqZ p * (xVar - zVar) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)
    · change (xVar - zVar) ∣ (p * yVar - evalXeqZ p * evalXeqZ yVar)
      rw [evalXeqZ_y, ← sub_mul]
      exact dvd_mul_of_dvd_left ih _
    · change (xVar - zVar) ∣ (p * zVar - evalXeqZ p * evalXeqZ zVar)
      rw [evalXeqZ_z, ← sub_mul]
      exact dvd_mul_of_dvd_left ih _
    · change (xVar - zVar) ∣ (p * wVar - evalXeqZ p * evalXeqZ wVar)
      rw [evalXeqZ_w, ← sub_mul]
      exact dvd_mul_of_dvd_left ih _

lemma dvd_of_evalXeqZ_eq_zero {p : S4} (hp : evalXeqZ p = 0) : (xVar - zVar) ∣ p := by
  have := sub_evalXeqZ_dvd p
  rwa [hp, sub_zero] at this

lemma X_ne_zero_S4 (i : Fin 4) : (MvPolynomial.X i : S4) ≠ 0 := by
  intro h0
  have h1 : MvPolynomial.coeff (Finsupp.single i 1) (MvPolynomial.X i : S4) = 0 := by rw [h0]; simp
  simp [MvPolynomial.X] at h1

lemma x_sub_z_ne_zero : (xVar - zVar : S4) ≠ 0 := by
  intro h0
  have h1 : MvPolynomial.coeff (Finsupp.single 0 1) (xVar - zVar : S4) = 0 := by rw [h0]; simp
  have hne : (Finsupp.single 2 1 : Fin 4 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h => by
    have := congrArg (fun f => f 0) h; simp at this
  simp [xVar, zVar, MvPolynomial.X, hne] at h1

lemma span_f1_isPrime : (Ideal.span ({f1} : Set S4)).IsPrime := by
  let S3 := MvPolynomial (Fin 3) ℚ
  let x3 : S3 := MvPolynomial.X 0
  let y3 : S3 := MvPolynomial.X 1
  let z3 : S3 := MvPolynomial.X 2
  let S3x := Localization.Away x3
  have hx3_ne : x3 ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.coeff (Finsupp.single 0 1) x3 = 0 := by rw [h0]; simp
    simp [x3, MvPolynomial.X] at h1
  have : IsDomain S3x := IsLocalization.isDomain_of_le_nonZeroDivisors S3x
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx3_ne))
  have hinj : Function.Injective (algebraMap S3 S3x) :=
    IsLocalization.injective S3x (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx3_ne))
  let wImg : S3x := IsLocalization.mk' S3x (y3 * z3) ⟨x3, Submonoid.mem_powers x3⟩
  let psi : S4 →+* S3x :=
    MvPolynomial.eval₂Hom ((algebraMap S3 S3x).comp MvPolynomial.C)
      ![algebraMap S3 S3x x3, algebraMap S3 S3x y3, algebraMap S3 S3x z3, wImg]
  have hpsi_x : psi xVar = algebraMap S3 S3x x3 := by simp [psi, xVar]
  have hpsi_y : psi yVar = algebraMap S3 S3x y3 := by simp [psi, yVar]
  have hpsi_z : psi zVar = algebraMap S3 S3x z3 := by simp [psi, zVar]
  have hpsi_w : psi wVar = wImg := by simp [psi, wVar]
  have hpsif1 : psi f1 = 0 := by
    rw [f1, map_sub, map_mul, map_mul, hpsi_x, hpsi_y, hpsi_z, hpsi_w]
    have hw : algebraMap S3 S3x x3 * wImg = algebraMap S3 S3x (y3 * z3) :=
      IsLocalization.mk'_spec' S3x (y3 * z3) ⟨x3, Submonoid.mem_powers x3⟩
    rw [hw, map_mul, sub_self]
  have hker : RingHom.ker psi = Ideal.span ({f1} : Set S4) := by
    apply le_antisymm
    · intro h hh
      let emb3 : S3 →+* S4 := MvPolynomial.eval₂Hom MvPolynomial.C ![xVar, yVar, zVar]
      have hemb_C : ∀ a : ℚ, emb3 (MvPolynomial.C a) = MvPolynomial.C a := fun a =>
        MvPolynomial.eval₂Hom_C _ _ a
      have hemb_x : emb3 x3 = xVar := MvPolynomial.eval₂Hom_X' _ _ 0
      have hemb_y : emb3 y3 = yVar := MvPolynomial.eval₂Hom_X' _ _ 1
      have hemb_z : emb3 z3 = zVar := MvPolynomial.eval₂Hom_X' _ _ 2
      have hpsi_emb : ∀ r : S3, psi (emb3 r) = algebraMap S3 S3x r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C a =>
          rw [hemb_C]
          exact MvPolynomial.eval₂Hom_C _ _ a
        | add p q ihp ihq => simp [ihp, ihq]
        | mul_X p j ih =>
          fin_cases j
          · change psi (emb3 (p * x3)) = algebraMap S3 S3x (p * x3)
            rw [map_mul, map_mul, map_mul, ih, hemb_x, hpsi_x]
          · change psi (emb3 (p * y3)) = algebraMap S3 S3x (p * y3)
            rw [map_mul, map_mul, map_mul, ih, hemb_y, hpsi_y]
          · change psi (emb3 (p * z3)) = algebraMap S3 S3x (p * z3)
            rw [map_mul, map_mul, map_mul, ih, hemb_z, hpsi_z]
      have hdiv_pow : ∀ p : S4, ∃ (k : ℕ) (q : S4) (r : S3),
          xVar ^ k * p = f1 * q + emb3 r := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => exact ⟨0, 0, MvPolynomial.C a, by rw [hemb_C]; simp⟩
        | add p₁ p₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨k₁, q₁, r₁, h₁⟩
          rcases ih₂ with ⟨k₂, q₂, r₂, h₂⟩
          refine ⟨k₁ + k₂, xVar ^ k₂ * q₁ + xVar ^ k₁ * q₂, x3 ^ k₂ * r₁ + x3 ^ k₁ * r₂, ?_⟩
          rw [map_add, map_mul, map_mul, map_pow, map_pow, hemb_x]
          calc
            xVar ^ (k₁ + k₂) * (p₁ + p₂) =
                xVar ^ k₂ * (xVar ^ k₁ * p₁) + xVar ^ k₁ * (xVar ^ k₂ * p₂) := by ring
            _ = xVar ^ k₂ * (f1 * q₁ + emb3 r₁) + xVar ^ k₁ * (f1 * q₂ + emb3 r₂) := by rw [h₁, h₂]
            _ = f1 * (xVar ^ k₂ * q₁ + xVar ^ k₁ * q₂) + (xVar ^ k₂ * emb3 r₁ + xVar ^ k₁ * emb3 r₂) := by ring
        | mul_X p j ih =>
          rcases ih with ⟨k, q, r, hp⟩
          fin_cases j
          · refine ⟨k, q * xVar, r * x3, ?_⟩
            rw [map_mul, hemb_x]; calc
              xVar ^ k * (p * xVar) = (xVar ^ k * p) * xVar := by ring
              _ = (f1 * q + emb3 r) * xVar := by rw [hp]
              _ = f1 * (q * xVar) + emb3 r * xVar := by ring
          · refine ⟨k, q * yVar, r * y3, ?_⟩
            rw [map_mul, hemb_y]; calc
              xVar ^ k * (p * yVar) = (xVar ^ k * p) * yVar := by ring
              _ = (f1 * q + emb3 r) * yVar := by rw [hp]
              _ = f1 * (q * yVar) + emb3 r * yVar := by ring
          · refine ⟨k, q * zVar, r * z3, ?_⟩
            rw [map_mul, hemb_z]; calc
              xVar ^ k * (p * zVar) = (xVar ^ k * p) * zVar := by ring
              _ = (f1 * q + emb3 r) * zVar := by rw [hp]
              _ = f1 * (q * zVar) + emb3 r * zVar := by ring
          · refine ⟨k + 1, xVar * q * wVar + emb3 r, r * (y3 * z3), ?_⟩
            rw [map_mul, map_mul, hemb_y, hemb_z]
            calc
              xVar ^ (k + 1) * (p * wVar) = (xVar ^ k * p) * (xVar * wVar) := by ring
              _ = (f1 * q + emb3 r) * (xVar * wVar) := by rw [hp]
              _ = f1 * (xVar * q * wVar + emb3 r) + emb3 r * (yVar * zVar) := by
                simp only [f1]; ring
      obtain ⟨k, q, r, hEq⟩ := hdiv_pow h
      have hr0 : r = 0 := by
        apply hinj
        rw [map_zero, ← hpsi_emb r]
        have hpsiEq := congrArg psi hEq
        have hhh : psi h = 0 := hh
        rw [map_mul, hhh, mul_zero, map_add, map_mul, hpsif1, zero_mul, zero_add] at hpsiEq
        exact hpsiEq.symm
      rw [hr0, map_zero, add_zero] at hEq
      have hcancel : ∀ n : ℕ, ∀ g : S4, xVar ^ n * g ∈ Ideal.span ({f1} : Set S4) →
          g ∈ Ideal.span ({f1} : Set S4) := by
        intro n
        induction n with
        | zero => intro g hg; simpa using hg
        | succ n ih =>
          intro g hg
          apply ih g
          rw [Ideal.mem_span_singleton] at hg ⊢
          rcases hg with ⟨u, hu⟩
          have hev : evalZeroVar 0 (f1 * u) = 0 := by
            have := congrArg (evalZeroVar 0) hu
            rw [pow_succ, mul_assoc, map_mul, map_mul] at this
            have hx0 : evalZeroVar 0 xVar = 0 := by simp [evalZeroVar, xVar]
            simpa [hx0] using this.symm
          have hf10 : evalZeroVar 0 f1 = -(yVar * zVar) := by
            simp [evalZeroVar, f1, xVar, yVar, zVar]
          rw [map_mul, hf10] at hev
          have hyz_ne : -(yVar * zVar) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero (X_ne_zero_S4 1) (X_ne_zero_S4 2))
          have hu0 : evalZeroVar 0 u = 0 := (mul_eq_zero.mp hev).resolve_left hyz_ne
          obtain ⟨u', rfl⟩ := dvd_of_evalZeroVar_eq_zero 0 hu0
          refine ⟨u', ?_⟩
          have hmul : xVar * (xVar ^ n * g) = xVar * (f1 * u') := by
            calc
              xVar * (xVar ^ n * g) = xVar ^ (n + 1) * g := by ring
              _ = f1 * (xVar * u') := hu
              _ = xVar * (f1 * u') := by ring
          exact mul_left_cancel₀ (X_ne_zero_S4 0) hmul
      exact hcancel k h (Ideal.mem_span_singleton.mpr ⟨q, hEq⟩)
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hpsif1
  rw [← hker]
  exact RingHom.ker_isPrime psi

lemma withBot_enat_le_two_of_add_two_le_four {x : WithBot ℕ∞} (h : x + 2 ≤ 4) : x ≤ 2 := by
  cases x with
  | bot => exact bot_le
  | coe n =>
    cases n with
    | top =>
      have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 2 = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
      rw [htop] at h
      exact absurd h (by decide)
    | coe m =>
      have hm : (m + 2 : ℕ) ≤ 4 := by
        have h' : ((m + 2 : ℕ) : WithBot ℕ∞) ≤ ((4 : ℕ) : WithBot ℕ∞) := by simpa using h
        exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp h')
      have hm2 : m ≤ 2 := by omega
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hm2)

lemma ringKrullDim_quot_eq_of_surj_ker {R : Type*} [CommRing R] (I J : Ideal R) (hIJ : I ≤ J) :
    ringKrullDim ((R ⧸ I) ⧸ Ideal.map (Ideal.Quotient.mk I) J) = ringKrullDim (R ⧸ J) := by
  let e : ((R ⧸ I) ⧸ Ideal.map (Ideal.Quotient.mk I) J) ≃+* (R ⧸ J) :=
    DoubleQuot.quotQuotEquivQuotOfLE hIJ
  exact ringKrullDim_eq_of_ringEquiv e

lemma ringKrullDim_R_aff_le_two : ringKrullDim R_aff ≤ 2 := by
  have hdimS4 : ringKrullDim S4 = 4 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField ℚ)]
    simp
  have hf1_ne : f1 ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 3 1) f1 = 0 := by rw [h0]; simp
    have hne : (Finsupp.single 1 1 + Finsupp.single 2 1 : Fin 4 →₀ ℕ) ≠
        Finsupp.single 0 1 + Finsupp.single 3 1 := fun h => by
      have := congrArg (fun f => f 0) h; simp at this
    simp [f1, xVar, yVar, zVar, wVar, MvPolynomial.X, MvPolynomial.monomial_mul, hne] at h1
  have h1 : ringKrullDim (S4 ⧸ Ideal.span ({f1} : Set S4)) + 1 ≤ ringKrullDim S4 :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf1_ne)
  have : (Ideal.span ({f1} : Set S4)).IsPrime := span_f1_isPrime
  let Q1 := S4 ⧸ Ideal.span ({f1} : Set S4)
  let f2Q : Q1 := Ideal.Quotient.mk _ f2
  have hf2Q_ne : f2Q ≠ 0 := by
    intro h0
    have hmem : f2 ∈ Ideal.span ({f1} : Set S4) := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
    have hev := congrArg (evalZeroVar 2) hq
    have hf1_z : evalZeroVar 2 f1 = xVar * wVar := by simp [evalZeroVar, f1, xVar, yVar, zVar, wVar]
    have hf2_z : evalZeroVar 2 f2 = yVar ^ 3 := by simp [evalZeroVar, f2, xVar, yVar, zVar]
    rw [hf2_z, map_mul, hf1_z] at hev
    have hev2 := congrArg (evalZeroVar 0) hev
    simp [evalZeroVar, xVar, yVar] at hev2
  have h2 : ringKrullDim (Q1 ⧸ Ideal.span ({f2Q} : Set Q1)) + 1 ≤ ringKrullDim Q1 :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf2Q_ne)
  have hI0_eq : I0 = Ideal.span ({f1} : Set S4) ⊔ Ideal.span ({f2} : Set S4) := by
    rw [I0, ← Ideal.span_union]; simp [Set.pair_comm]
  have hmap : Ideal.span ({f2Q} : Set Q1) = Ideal.map (Ideal.Quotient.mk (Ideal.span ({f1} : Set S4))) I0 := by
    rw [hI0_eq, Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    have h0 : Ideal.Quotient.mk (Ideal.span ({f1} : Set S4)) f1 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
  have hdim_eq : ringKrullDim (Q1 ⧸ Ideal.span ({f2Q} : Set Q1)) = ringKrullDim R_aff := by
    rw [hmap]
    exact ringKrullDim_quot_eq_of_surj_ker (Ideal.span ({f1} : Set S4)) I0
      (by rw [hI0_eq]; exact le_sup_left)
  rw [← hdim_eq]
  rw [hdimS4] at h1
  apply withBot_enat_le_two_of_add_two_le_four
  calc
    ringKrullDim (Q1 ⧸ Ideal.span ({f2Q} : Set Q1)) + 2
        = (ringKrullDim (Q1 ⧸ Ideal.span ({f2Q} : Set Q1)) + 1) + 1 := by
          rw [add_assoc]; rfl
    _ ≤ ringKrullDim Q1 + 1 := by gcongr
    _ ≤ 4 := h1

lemma isSMulRegular_R_aff_w : IsSMulRegular R_aff (Ideal.Quotient.mk I0 wVar) := by
  intro r₁ r₂ hr
  obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective r₁
  obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective r₂
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  have hmem : wVar * (g₁ - g₂) ∈ I0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, sub_eq_zero]
    exact hr
  rw [I0, Ideal.mem_span_pair] at hmem ⊢
  rcases hmem with ⟨a, b, hab⟩
  set a0 := evalZeroVar 3 a
  set b0 := evalZeroVar 3 b
  have hev0 : a0 * (yVar * zVar) = b0 * (yVar ^ 3 - xVar ^ 2 * zVar) := by
    have h := congrArg (evalZeroVar 3) hab
    have hw0 : evalZeroVar 3 wVar = 0 := by simp [evalZeroVar, wVar]
    have hf10 : evalZeroVar 3 f1 = -(yVar * zVar) := by simp [evalZeroVar, f1, xVar, yVar, zVar, wVar]
    have hf20 : evalZeroVar 3 f2 = yVar ^ 3 - xVar ^ 2 * zVar := by simp [evalZeroVar, f2, xVar, yVar, zVar]
    rw [map_add, map_mul, map_mul, map_mul, hw0, zero_mul, hf10, hf20] at h
    linear_combination -h
  have hy_dvd : yVar ∣ b0 := by
    apply dvd_of_evalZeroVar_eq_zero 1
    have h := congrArg (evalZeroVar 1) hev0
    simp only [map_mul, map_sub, map_pow] at h
    have hy0 : evalZeroVar 1 yVar = 0 := by simp [evalZeroVar, yVar]
    have hx0 : evalZeroVar 1 xVar = xVar := by simp [evalZeroVar, xVar]
    have hz0 : evalZeroVar 1 zVar = zVar := by simp [evalZeroVar, zVar]
    rw [hy0, hx0, hz0] at h
    have h0 : evalZeroVar 1 b0 * (-(xVar ^ 2 * zVar)) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h0).resolve_right
      (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (X_ne_zero_S4 0)) (X_ne_zero_S4 2)))
  rcases hy_dvd with ⟨b1, hb1⟩
  have hz_dvd : zVar ∣ b1 := by
    apply dvd_of_evalZeroVar_eq_zero 2
    have h := congrArg (evalZeroVar 2) hev0
    rw [hb1] at h
    simp only [map_mul, map_sub, map_pow] at h
    have hz0 : evalZeroVar 2 zVar = 0 := by simp [evalZeroVar, zVar]
    have hy0 : evalZeroVar 2 yVar = yVar := by simp [evalZeroVar, yVar]
    rw [hz0, hy0] at h
    have h0 : evalZeroVar 2 b1 * yVar ^ 4 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 4 (X_ne_zero_S4 1))
  rcases hz_dvd with ⟨c, hc⟩
  have hb0_eq : b0 = c * (yVar * zVar) := by rw [hb1, hc]; ring
  have ha0_eq : a0 = c * f2 := by
    rw [hb0_eq] at hev0
    have hmul : (yVar * zVar) * a0 = (yVar * zVar) * (c * f2) := by
      simp only [f2]; linear_combination hev0
    exact mul_left_cancel₀ (mul_ne_zero (X_ne_zero_S4 1) (X_ne_zero_S4 2)) hmul
  obtain ⟨a1, ha1⟩ := sub_evalZeroVar_dvd 3 a
  obtain ⟨b1', hb1'⟩ := sub_evalZeroVar_dvd 3 b
  have ha_eq : a = c * f2 + wVar * a1 := by
    have : a - a0 = wVar * a1 := ha1
    rw [← ha0_eq]; linear_combination this
  have hb_eq : b = c * (yVar * zVar) + wVar * b1' := by
    have : b - b0 = wVar * b1' := hb1'
    rw [← hb0_eq]; linear_combination this
  refine ⟨a1, b1' + c * xVar, ?_⟩
  have hmul : wVar * (a1 * f1 + (b1' + c * xVar) * f2) = wVar * (g₁ - g₂) := by
    rw [← hab, ha_eq, hb_eq]
    simp only [f1, f2]; ring
  exact mul_left_cancel₀ (X_ne_zero_S4 3) hmul

lemma mem_span_triple_iff {R : Type*} [CommRing R] {a b c x : R} :
    x ∈ Ideal.span ({a, b, c} : Set R) ↔ ∃ r s t : R, r * a + s * b + t * c = x := by
  rw [Ideal.mem_span_insert]
  constructor
  · rintro ⟨r, y, hy, rfl⟩
    rw [Ideal.mem_span_pair] at hy
    rcases hy with ⟨s, t, rfl⟩
    exact ⟨r, s, t, by ring⟩
  · rintro ⟨r, s, t, rfl⟩
    refine ⟨r, s * b + t * c, ?_, by ring⟩
    rw [Ideal.mem_span_pair]
    exact ⟨s, t, rfl⟩

lemma isWeaklyRegular_R_aff_w_xSubZ :
    RingTheory.Sequence.IsWeaklyRegular R_aff
      [Ideal.Quotient.mk I0 wVar, Ideal.Quotient.mk I0 (xVar - zVar)] := by
  rw [isWeaklyRegular_pair_iff, isSMulRegular_quotSMulTop_iff]
  refine ⟨isSMulRegular_R_aff_w, ?_⟩
  intro q₁ q₂ hq
  obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective r₁
  obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective r₂
  let K : Ideal S4 := Ideal.span ({f1, f2, wVar} : Set S4)
  have hmem_iff : ∀ p : S4,
      Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk I0 wVar}) (Ideal.Quotient.mk I0 p) = 0 ↔
        p ∈ K := by
    intro p
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨u0, rfl⟩ := Ideal.Quotient.mk_surjective u
      have hsub : p - wVar * u0 ∈ I0 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hu, sub_self]
      have hI0K : I0 ≤ K := Ideal.span_mono (fun v hv => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
        rcases hv with rfl | rfl <;> simp)
      have hwK : wVar * u0 ∈ K := Ideal.mul_mem_right u0 K (Ideal.subset_span (by simp))
      simpa using K.add_mem (hI0K hsub) hwK
    · intro hp
      change p ∈ Ideal.span ({f1, f2, wVar} : Set S4) at hp
      rw [mem_span_triple_iff] at hp
      rcases hp with ⟨a, b, d, rfl⟩
      refine ⟨Ideal.Quotient.mk I0 d, ?_⟩
      have hf10 : Ideal.Quotient.mk I0 f1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      have hf20 : Ideal.Quotient.mk I0 f2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      simp [map_add, map_mul, hf10, hf20, mul_comm]
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hmem_iff]
  have hmem : (xVar - zVar) * (g₁ - g₂) ∈ K := by
    rw [← hmem_iff]
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk I0 (xVar - zVar) * (Ideal.Quotient.mk I0 g₁ - Ideal.Quotient.mk I0 g₂)) = 0
    rw [mul_sub, map_sub, sub_eq_zero]
    exact hq
  change (xVar - zVar) * (g₁ - g₂) ∈ Ideal.span ({f1, f2, wVar} : Set S4) at hmem
  rw [mem_span_triple_iff] at hmem
  rcases hmem with ⟨a, b, d, habd⟩
  set g0 := evalZeroVar 3 (g₁ - g₂)
  set a0 := evalZeroVar 3 a
  set b0 := evalZeroVar 3 b
  have h0eq : a0 * (-(yVar * zVar)) + b0 * (yVar ^ 3 - xVar ^ 2 * zVar) = (xVar - zVar) * g0 := by
    have h := congrArg (evalZeroVar 3) habd
    have hw0 : evalZeroVar 3 wVar = 0 := by simp [evalZeroVar, wVar]
    have hf10 : evalZeroVar 3 f1 = -(yVar * zVar) := by simp [evalZeroVar, f1, xVar, yVar, zVar, wVar]
    have hf20 : evalZeroVar 3 f2 = yVar ^ 3 - xVar ^ 2 * zVar := by simp [evalZeroVar, f2, xVar, yVar, zVar]
    have hxz0 : evalZeroVar 3 (xVar - zVar) = xVar - zVar := by simp [evalZeroVar, xVar, zVar]
    simpa [a0, b0, g0, hw0, hf10, hf20, hxz0] using h
  set a1 := evalXeqZ a0
  set b1 := evalXeqZ b0
  have heq1 : a1 * (yVar * zVar) = b1 * (yVar ^ 3 - zVar ^ 3) := by
    have h := congrArg evalXeqZ h0eq
    simp only [map_add, map_mul, map_sub, map_neg, map_pow, evalXeqZ_x, evalXeqZ_y, evalXeqZ_z] at h
    linear_combination -h
  have hy_dvd : yVar ∣ b1 := by
    apply dvd_of_evalZeroVar_eq_zero 1
    have h := congrArg (evalZeroVar 1) heq1
    simp only [map_mul, map_sub, map_pow] at h
    have hy0 : evalZeroVar 1 yVar = 0 := by simp [evalZeroVar, yVar]
    have hz0 : evalZeroVar 1 zVar = zVar := by simp [evalZeroVar, zVar]
    rw [hy0, hz0] at h
    have h0 : evalZeroVar 1 b1 * (-(zVar ^ 3)) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h0).resolve_right (neg_ne_zero.mpr (pow_ne_zero 3 (X_ne_zero_S4 2)))
  rcases hy_dvd with ⟨b2, hb2⟩
  have hz_dvd : zVar ∣ b2 := by
    apply dvd_of_evalZeroVar_eq_zero 2
    have h := congrArg (evalZeroVar 2) heq1
    rw [hb2] at h
    simp only [map_mul, map_sub, map_pow] at h
    have hz0 : evalZeroVar 2 zVar = 0 := by simp [evalZeroVar, zVar]
    have hy0 : evalZeroVar 2 yVar = yVar := by simp [evalZeroVar, yVar]
    rw [hz0, hy0] at h
    have h0 : evalZeroVar 2 b2 * yVar ^ 4 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 4 (X_ne_zero_S4 1))
  rcases hz_dvd with ⟨c, hc⟩
  have hb1_eq : b1 = c * (yVar * zVar) := by rw [hb2, hc]; ring
  have ha1_eq : a1 = c * (yVar ^ 3 - zVar ^ 3) := by
    rw [hb1_eq] at heq1
    have hmul : (yVar * zVar) * a1 = (yVar * zVar) * (c * (yVar ^ 3 - zVar ^ 3)) := by
      linear_combination heq1
    exact mul_left_cancel₀ (mul_ne_zero (X_ne_zero_S4 1) (X_ne_zero_S4 2)) hmul
  obtain ⟨a2, ha2⟩ := sub_evalXeqZ_dvd a0
  obtain ⟨b2', hb2'⟩ := sub_evalXeqZ_dvd b0
  have ha0_eq : a0 = c * (yVar ^ 3 - zVar ^ 3) + (xVar - zVar) * a2 := by
    have : a0 - a1 = (xVar - zVar) * a2 := ha2
    rw [← ha1_eq]; linear_combination this
  have hb0_eq : b0 = c * (yVar * zVar) + (xVar - zVar) * b2' := by
    have : b0 - b1 = (xVar - zVar) * b2' := hb2'
    rw [← hb1_eq]; linear_combination this
  have hg0_eq : g0 = (a2 + c * zVar * (xVar + zVar)) * (-(yVar * zVar)) + b2' * f2 := by
    have hmul : (xVar - zVar) * ((a2 + c * zVar * (xVar + zVar)) * (-(yVar * zVar)) + b2' * f2) =
        (xVar - zVar) * g0 := by
      rw [← h0eq, ha0_eq, hb0_eq]
      simp only [f2]; ring
    exact (mul_left_cancel₀ x_sub_z_ne_zero hmul).symm
  obtain ⟨g', hg'⟩ := sub_evalZeroVar_dvd 3 (g₁ - g₂)
  have hg_eq : g₁ - g₂ = (a2 + c * zVar * (xVar + zVar)) * f1 + b2' * f2 +
      (g' - (a2 + c * zVar * (xVar + zVar)) * xVar) * wVar := by
    have hsub : g₁ - g₂ - g0 = wVar * g' := hg'
    simp only [f1]
    linear_combination hsub + hg0_eq
  change g₁ - g₂ ∈ Ideal.span ({f1, f2, wVar} : Set S4)
  rw [mem_span_triple_iff]
  exact ⟨a2 + c * zVar * (xVar + zVar), b2', g' - (a2 + c * zVar * (xVar + zVar)) * xVar, hg_eq.symm⟩

lemma isCohenMacaulayLocalRing_at_mAff :
    IsCohenMacaulayLocalRing (Localization.AtPrime mAff) := by
  have hreg := isWeaklyRegular_R_aff_w_xSubZ.isRegular_of_isLocalization_of_mem
    (Localization.AtPrime mAff) mAff (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Ideal.mem_map_of_mem _ (by simp [m0, wVar])
      · exact Ideal.mem_map_of_mem _ (by simp [m0, xVar, zVar]))
  have hdim : @ringKrullDim (Localization.AtPrime mAff) CommRing.toCommSemiring ≤ 2 :=
    (ringKrullDim_localization_le mAff.primeCompl (Localization.AtPrime mAff)).trans
      ringKrullDim_R_aff_le_two
  exact isCohenMacaulayLocalRing_of_isRegular_of_dim_le _ hreg (by simpa using hdim)

/-! ### Section 5: `R_aff` is a Cohen-Macaulay ring at every prime ideal -/

/-- Case 1: `x ∉ Q`. Then `(R_aff)_P ≃+* (ℚ[x, y])_{Q ∩ ℚ[x, y]}`. -/
lemma isCohenMacaulayLocalRing_case_x_notMem (P : Ideal R_aff) [P.IsPrime]
    (hx : xVar ∉ P.comap (Ideal.Quotient.mk I0)) :
    IsCohenMacaulayLocalRing (Localization.AtPrime P) := by
  let Q : Ideal S4 := P.comap (Ideal.Quotient.mk I0)
  have : Q.IsPrime := Ideal.IsPrime.comap _
  have hI0Q : I0 ≤ Q := by
    intro h hh
    change Ideal.Quotient.mk I0 h ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hh]
    exact P.zero_mem
  let embXY : S2 →+* S4 := MvPolynomial.eval₂Hom MvPolynomial.C ![xVar, yVar]
  have hemb_C : ∀ a : ℚ, embXY (MvPolynomial.C a) = MvPolynomial.C a := fun a =>
    MvPolynomial.eval₂Hom_C _ _ a
  have hemb_s : embXY sVar = xVar := MvPolynomial.eval₂Hom_X' _ _ 0
  have hemb_t : embXY tVar = yVar := MvPolynomial.eval₂Hom_X' _ _ 1
  let Qxy : Ideal S2 := Q.comap embXY
  have : Qxy.IsPrime := Ideal.IsPrime.comap embXY
  let Lxy := Localization.AtPrime Qxy
  have hs_not : sVar ∈ Qxy.primeCompl := by
    intro hm
    apply hx
    change embXY sVar ∈ Q at hm
    rwa [hemb_s] at hm
  have huL_unit : IsUnit (algebraMap S2 Lxy sVar) :=
    IsLocalization.map_units (S := Lxy) (⟨sVar, hs_not⟩ : Qxy.primeCompl)
  obtain ⟨uUnit, huUnit⟩ := huL_unit
  let uL : Lxy := algebraMap S2 Lxy sVar
  let vL : Lxy := algebraMap S2 Lxy tVar
  let uInv : Lxy := ((uUnit⁻¹ : Lxyˣ) : Lxy)
  have hu_mul : uL * uInv = 1 := by
    rw [show uL = (uUnit : Lxy) from huUnit.symm]
    exact Units.mul_inv uUnit
  let toL_S4 : S4 →+* Lxy :=
    MvPolynomial.eval₂Hom ((algebraMap S2 Lxy).comp MvPolynomial.C)
      ![uL, vL, vL ^ 3 * uInv ^ 2, vL ^ 4 * uInv ^ 3]
  have htoL_x : toL_S4 xVar = uL := MvPolynomial.eval₂Hom_X' _ _ 0
  have htoL_y : toL_S4 yVar = vL := MvPolynomial.eval₂Hom_X' _ _ 1
  have htoL_z : toL_S4 zVar = vL ^ 3 * uInv ^ 2 := MvPolynomial.eval₂Hom_X' _ _ 2
  have htoL_w : toL_S4 wVar = vL ^ 4 * uInv ^ 3 := MvPolynomial.eval₂Hom_X' _ _ 3
  have htoL_emb : ∀ r : S2, toL_S4 (embXY r) = algebraMap S2 Lxy r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => rw [hemb_C]; exact MvPolynomial.eval₂Hom_C _ _ a
    | add p q ihp ihq => simp [ihp, ihq]
    | mul_X p j ih =>
      fin_cases j
      · change toL_S4 (embXY (p * sVar)) = algebraMap S2 Lxy (p * sVar)
        rw [map_mul, map_mul, map_mul, ih, hemb_s, htoL_x]
      · change toL_S4 (embXY (p * tVar)) = algebraMap S2 Lxy (p * tVar)
        rw [map_mul, map_mul, map_mul, ih, hemb_t, htoL_y]
  have hker_toL : I0 ≤ RingHom.ker toL_S4 := by
    rw [I0, Ideal.span_le]
    intro h hh
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hh with rfl | rfl
    · rw [f1, map_sub, map_mul, map_mul, htoL_x, htoL_y, htoL_z, htoL_w]
      calc
        uL * (vL ^ 4 * uInv ^ 3) - vL * (vL ^ 3 * uInv ^ 2)
            = (uL * uInv) * (vL ^ 4 * uInv ^ 2) - vL ^ 4 * uInv ^ 2 := by ring
        _ = 0 := by rw [hu_mul]; ring
    · rw [f2, map_sub, map_pow, map_mul, map_pow, htoL_x, htoL_y, htoL_z]
      calc
        vL ^ 3 - uL ^ 2 * (vL ^ 3 * uInv ^ 2)
            = vL ^ 3 - (uL * uInv) ^ 2 * vL ^ 3 := by ring
        _ = 0 := by rw [hu_mul]; ring
  let toL : R_aff →+* Lxy := Ideal.Quotient.lift I0 toL_S4 (fun _ hx => hker_toL hx)
  -- Every polynomial in S4 becomes a polynomial in (x, y) after multiplying by a power of x mod I0
  have hclear : ∀ h : S4, ∃ (k : ℕ) (r : S2), xVar ^ k * h - embXY r ∈ I0 := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C a => exact ⟨0, MvPolynomial.C a, by rw [hemb_C]; simp⟩
    | add p q ihp ihq =>
      rcases ihp with ⟨k₁, r₁, h₁⟩
      rcases ihq with ⟨k₂, r₂, h₂⟩
      refine ⟨k₁ + k₂, sVar ^ k₂ * r₁ + sVar ^ k₁ * r₂, ?_⟩
      have heq : xVar ^ (k₁ + k₂) * (p + q) - embXY (sVar ^ k₂ * r₁ + sVar ^ k₁ * r₂) =
          xVar ^ k₂ * (xVar ^ k₁ * p - embXY r₁) + xVar ^ k₁ * (xVar ^ k₂ * q - embXY r₂) := by
        rw [map_add, map_mul, map_mul, map_pow, map_pow, hemb_s]; ring
      rw [heq]
      exact I0.add_mem (Ideal.mul_mem_left I0 _ h₁) (Ideal.mul_mem_left I0 _ h₂)
    | mul_X p i ih =>
      rcases ih with ⟨k, r, hp⟩
      have hf1 : f1 ∈ I0 := Ideal.subset_span (by simp)
      have hf2 : f2 ∈ I0 := Ideal.subset_span (by simp)
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · refine ⟨k, r * sVar, ?_⟩
        have heq : xVar ^ k * (p * xVar) - embXY (r * sVar) = (xVar ^ k * p - embXY r) * xVar := by
          rw [map_mul, hemb_s]; ring
        rw [heq]; exact Ideal.mul_mem_right _ I0 hp
      · refine ⟨k, r * tVar, ?_⟩
        have heq : xVar ^ k * (p * yVar) - embXY (r * tVar) = (xVar ^ k * p - embXY r) * yVar := by
          rw [map_mul, hemb_t]; ring
        rw [heq]; exact Ideal.mul_mem_right _ I0 hp
      · refine ⟨k + 2, r * tVar ^ 3, ?_⟩
        have heq : xVar ^ (k + 2) * (p * zVar) - embXY (r * tVar ^ 3) =
            (xVar ^ k * p - embXY r) * (xVar ^ 2 * zVar) + embXY r * (-f2) := by
          rw [map_mul, map_pow, hemb_t]; simp only [f2]; ring
        rw [heq]
        exact I0.add_mem (Ideal.mul_mem_right _ I0 hp) (Ideal.mul_mem_left I0 _ (I0.neg_mem hf2))
      · refine ⟨k + 3, r * tVar ^ 4, ?_⟩
        have heq : xVar ^ (k + 3) * (p * wVar) - embXY (r * tVar ^ 4) =
            (xVar ^ k * p - embXY r) * (xVar ^ 3 * wVar) + embXY r * (xVar ^ 2 * f1 - yVar * f2) := by
          rw [map_mul, map_pow, hemb_t]; simp only [f1, f2]; ring
        rw [heq]
        exact I0.add_mem (Ideal.mul_mem_right _ I0 hp)
          (Ideal.mul_mem_left I0 _ (I0.sub_mem (Ideal.mul_mem_left I0 _ hf1) (Ideal.mul_mem_left I0 _ hf2)))
  have htoL_u : ∀ r : P.primeCompl, IsUnit (toL r.1) := by
    rintro ⟨r, hr⟩
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨k, s, hs⟩ := hclear h
    have hs_not : s ∈ Qxy.primeCompl := by
      intro hsQ
      apply hr
      have hxk : xVar ^ k * h ∈ Q := by
        have hsub := hI0Q hs
        have := Q.add_mem hsub hsQ
        simpa using this
      rcases ‹Q.IsPrime›.mem_or_mem hxk with hxk' | hhQ
      · exact absurd (‹Q.IsPrime›.mem_of_pow_mem k hxk') hx
      · exact hhQ
    have hprod : uL ^ k * toL (Ideal.Quotient.mk I0 h) = algebraMap S2 Lxy s := by
      have h0 : toL_S4 (xVar ^ k * h - embXY s) = 0 := hker_toL hs
      rw [map_sub, map_mul, map_pow, htoL_x, htoL_emb, sub_eq_zero] at h0
      exact h0
    have hsu : IsUnit (algebraMap S2 Lxy s) := IsLocalization.map_units (S := Lxy) ⟨s, hs_not⟩
    rw [← hprod] at hsu
    exact isUnit_of_mul_isUnit_right hsu
  let fTo : Localization.AtPrime P →+* Lxy := IsLocalization.lift (M := P.primeCompl) (g := toL) htoL_u
  let fromS2 : S2 →+* Localization.AtPrime P :=
    (algebraMap R_aff (Localization.AtPrime P)).comp ((Ideal.Quotient.mk I0).comp embXY)
  have hfromS2_u : ∀ s : Qxy.primeCompl, IsUnit (fromS2 s.1) := by
    rintro ⟨s, hs⟩
    have hm : Ideal.Quotient.mk I0 (embXY s) ∈ P.primeCompl := hs
    exact IsLocalization.map_units (S := Localization.AtPrime P) (⟨Ideal.Quotient.mk I0 (embXY s), hm⟩ : P.primeCompl)
  let fFrom : Lxy →+* Localization.AtPrime P := IsLocalization.lift (M := Qxy.primeCompl) (g := fromS2) hfromS2_u
  let xP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 xVar)
  let yP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 yVar)
  let zP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 zVar)
  let wP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 wVar)
  have hxP_u : IsUnit xP :=
    IsLocalization.map_units (S := Localization.AtPrime P) (⟨Ideal.Quotient.mk I0 xVar, hx⟩ : P.primeCompl)
  have hfrom_uInv : xP * fFrom uInv = 1 := by
    have h1 : fFrom (uL * uInv) = 1 := by rw [hu_mul, map_one]
    rw [map_mul] at h1
    have h2 : fFrom uL = xP := by
      change fFrom (algebraMap S2 Lxy sVar) = xP
      rw [IsLocalization.lift_eq]
      simp [fromS2, hemb_s, xP]
    rwa [h2] at h1
  have hfrom_vL : fFrom vL = yP := by
    change fFrom (algebraMap S2 Lxy tVar) = yP
    rw [IsLocalization.lift_eq]
    simp [fromS2, hemb_t, yP]
  have hf1P : xP * wP = yP * zP := by
    have hf10 : Ideal.Quotient.mk I0 f1 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (show f1 ∈ I0 from Ideal.subset_span (by simp))
    have h0 : algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 f1) = 0 := by
      rw [hf10, map_zero]
    simp only [f1, map_sub, map_mul] at h0
    exact sub_eq_zero.mp h0
  have hf2P : yP ^ 3 = xP ^ 2 * zP := by
    have hf20 : Ideal.Quotient.mk I0 f2 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (show f2 ∈ I0 from Ideal.subset_span (by simp))
    have h0 : algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 f2) = 0 := by
      rw [hf20, map_zero]
    simp only [f2, map_sub, map_mul, map_pow] at h0
    exact sub_eq_zero.mp h0
  let e : Localization.AtPrime P ≃+* Lxy := RingEquiv.ofRingHom fTo fFrom
    (by
      apply IsLocalization.ringHom_ext Qxy.primeCompl
      apply MvPolynomial.ringHom_ext'
      · ext a
        change fTo (fFrom (algebraMap S2 Lxy (MvPolynomial.C a))) = algebraMap S2 Lxy (MvPolynomial.C a)
        rw [IsLocalization.lift_eq]
        change fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (embXY (MvPolynomial.C a)))) = _
        rw [IsLocalization.lift_eq]
        change toL_S4 (embXY (MvPolynomial.C a)) = _
        exact htoL_emb (MvPolynomial.C a)
      · intro i
        change fTo (fFrom (algebraMap S2 Lxy (MvPolynomial.X i))) = algebraMap S2 Lxy (MvPolynomial.X i)
        rw [IsLocalization.lift_eq]
        change fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (embXY (MvPolynomial.X i)))) = _
        rw [IsLocalization.lift_eq]
        change toL_S4 (embXY (MvPolynomial.X i)) = _
        exact htoL_emb (MvPolynomial.X i))
    (by
      apply IsLocalization.ringHom_ext P.primeCompl
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext'
      · ext a
        change fFrom (fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (MvPolynomial.C a)))) =
          algebraMap R_aff _ (Ideal.Quotient.mk I0 (MvPolynomial.C a))
        rw [IsLocalization.lift_eq]
        change fFrom (toL_S4 (MvPolynomial.C a)) = _
        have hc : toL_S4 (MvPolynomial.C a) = algebraMap S2 Lxy (MvPolynomial.C a) :=
          MvPolynomial.eval₂Hom_C _ _ a
        rw [hc, IsLocalization.lift_eq]
        simp [fromS2, hemb_C]
      · intro i
        change fFrom (fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (MvPolynomial.X i)))) =
          algebraMap R_aff _ (Ideal.Quotient.mk I0 (MvPolynomial.X i))
        rw [IsLocalization.lift_eq]
        change fFrom (toL_S4 (MvPolynomial.X i)) = _
        fin_cases i
        · change fFrom (toL_S4 xVar) = xP
          rw [htoL_x]
          change fFrom (algebraMap S2 Lxy sVar) = xP
          rw [IsLocalization.lift_eq]; simp [fromS2, hemb_s, xP]
        · change fFrom (toL_S4 yVar) = yP
          rw [htoL_y, hfrom_vL]
        · change fFrom (toL_S4 zVar) = zP
          rw [htoL_z, map_mul, map_pow, map_pow, hfrom_vL, hf2P]
          calc
            xP ^ 2 * zP * fFrom uInv ^ 2 = (xP * fFrom uInv) ^ 2 * zP := by ring
            _ = zP := by rw [hfrom_uInv]; ring
        · change fFrom (toL_S4 wVar) = wP
          rw [htoL_w, map_mul, map_pow, map_pow, hfrom_vL]
          have hy4 : yP ^ 4 = xP ^ 3 * wP := by
            calc
              yP ^ 4 = yP * yP ^ 3 := by ring
              _ = yP * (xP ^ 2 * zP) := by rw [hf2P]
              _ = xP ^ 2 * (yP * zP) := by ring
              _ = xP ^ 2 * (xP * wP) := by rw [← hf1P]
              _ = xP ^ 3 * wP := by ring
          rw [hy4]
          calc
            xP ^ 3 * wP * fFrom uInv ^ 3 = (xP * fFrom uInv) ^ 3 * wP := by ring
            _ = wP := by rw [hfrom_uInv]; ring)
  exact isCohenMacaulayLocalRing_of_ringEquiv e.symm
    (isCohenMacaulayLocalRing_localization_mvPolynomial_fin2 Qxy)

lemma isUnit_dualNumbers_of_isUnit_eval0 {A : Type*} [CommRing A]
    (x : Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ 2})
    (h : IsUnit (Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial A) ^ 2})
      (Polynomial.evalRingHom (0 : A))
      (fun p hp => by
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        simp) x)) : IsUnit x := by
  let J : Ideal (Polynomial A) := Ideal.span {(Polynomial.X : Polynomial A) ^ 2}
  let mk : Polynomial A →+* Polynomial A ⧸ J := Ideal.Quotient.mk J
  let ι : A →+* Polynomial A ⧸ J := mk.comp Polynomial.C
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hε2 : mk Polynomial.X ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hp_eq : mk p = ι (p.coeff 0) + ι (p.coeff 1) * mk Polynomial.X := by
    have hsub : p - (Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X) ∈ J := by
      rw [Ideal.mem_span_singleton]
      refine ⟨p.divX.divX, ?_⟩
      ext n
      match n with
      | 0 => simp [sq]
      | 1 =>
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C,
          Polynomial.coeff_C_mul_X, if_neg (by decide : (1 : ℕ) ≠ 0), zero_add, ite_true, sub_self]
        rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
      | n + 2 => simp [sq, Polynomial.coeff_X_mul, Polynomial.coeff_divX, mul_assoc]
    have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hsub
    rw [map_sub, map_add, map_mul, sub_eq_zero] at h0
    exact h0
  have ha : IsUnit (p.coeff 0) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact h
  obtain ⟨u, hu⟩ := ha
  let ui : A := ((u⁻¹ : Aˣ) : A)
  have hui : p.coeff 0 * ui = 1 := by rw [← hu]; exact Units.mul_inv u
  rw [hp_eq]
  have hmul : (ι (p.coeff 0) + ι (p.coeff 1) * mk Polynomial.X) *
      (ι ui - ι (ui * ui * p.coeff 1) * mk Polynomial.X) = 1 := by
    have h1 : ι (p.coeff 0) * ι ui = 1 := by rw [← map_mul, hui, map_one]
    have h2 : ι (p.coeff 0) * ι (ui * ui * p.coeff 1) = ι ui * ι (p.coeff 1) := by
      rw [← map_mul, ← map_mul]; congr 1
      calc
        p.coeff 0 * (ui * ui * p.coeff 1) = (p.coeff 0 * ui) * (ui * p.coeff 1) := by ring
        _ = ui * p.coeff 1 := by rw [hui, one_mul]
    calc
      (ι (p.coeff 0) + ι (p.coeff 1) * mk Polynomial.X) *
          (ι ui - ι (ui * ui * p.coeff 1) * mk Polynomial.X)
          = ι (p.coeff 0) * ι ui +
              (ι (p.coeff 1) * ι ui - ι (p.coeff 0) * ι (ui * ui * p.coeff 1)) * mk Polynomial.X -
              ι (p.coeff 1) * ι (ui * ui * p.coeff 1) * (mk Polynomial.X ^ 2) := by ring
      _ = 1 + (ι (p.coeff 1) * ι ui - ι ui * ι (p.coeff 1)) * mk Polynomial.X - 0 := by
          rw [h1, h2, hε2, mul_zero]
      _ = 1 := by ring
  exact ⟨⟨_, _, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

lemma yVar_mem_of_xVar_mem {Q : Ideal S4} [Q.IsPrime] (hI : I0 ≤ Q) (hx : xVar ∈ Q) :
    yVar ∈ Q := by
  have hy3 : yVar ^ 3 ∈ Q := by
    have hf2 : f2 ∈ Q := hI (Ideal.subset_span (by simp))
    have hx2 : xVar ^ 2 ∈ Q := Ideal.pow_mem_of_mem Q hx 2 (by decide)
    have h2 : xVar ^ 2 * zVar ∈ Q := Ideal.mul_mem_right _ Q hx2
    have : yVar ^ 3 = f2 + xVar ^ 2 * zVar := by simp only [f2]; ring
    rw [this]
    exact Q.add_mem hf2 h2
  exact ‹Q.IsPrime›.mem_of_pow_mem 3 hy3

lemma sub_projZW_mem_span_xy (h : S4) :
    h - (MvPolynomial.eval₂Hom MvPolynomial.C ![zVar, wVar])
      ((MvPolynomial.eval₂Hom MvPolynomial.C ![(0 : S2), 0, sVar, tVar]) h) ∈
        Ideal.span ({xVar, yVar} : Set S4) := by
  let embZW : S2 →+* S4 := MvPolynomial.eval₂Hom MvPolynomial.C ![zVar, wVar]
  let projZW : S4 →+* S2 := MvPolynomial.eval₂Hom MvPolynomial.C ![(0 : S2), 0, sVar, tVar]
  change h - embZW (projZW h) ∈ Ideal.span ({xVar, yVar} : Set S4)
  induction h using MvPolynomial.induction_on with
  | C a =>
    have h1 : projZW (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.eval₂Hom_C _ _ a
    have h2 : embZW (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.eval₂Hom_C _ _ a
    rw [h1, h2, sub_self]; exact Ideal.zero_mem _
  | add p q ihp ihq =>
    rw [map_add, map_add]
    have : p + q - (embZW (projZW p) + embZW (projZW q)) =
        (p - embZW (projZW p)) + (q - embZW (projZW q)) := by ring
    rw [this]; exact Ideal.add_mem _ ihp ihq
  | mul_X p i ih =>
    rw [map_mul, map_mul]
    fin_cases i
    · have h0 : projZW xVar = 0 := MvPolynomial.eval₂Hom_X' _ _ 0
      change p * xVar - embZW (projZW p) * embZW (projZW xVar) ∈ _
      rw [h0, map_zero, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span (by simp))
    · have h0 : projZW yVar = 0 := MvPolynomial.eval₂Hom_X' _ _ 1
      change p * yVar - embZW (projZW p) * embZW (projZW yVar) ∈ _
      rw [h0, map_zero, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span (by simp))
    · have h1 : projZW zVar = sVar := MvPolynomial.eval₂Hom_X' _ _ 2
      have h2 : embZW sVar = zVar := MvPolynomial.eval₂Hom_X' _ _ 0
      change p * zVar - embZW (projZW p) * embZW (projZW zVar) ∈ _
      rw [h1, h2, ← sub_mul]
      exact Ideal.mul_mem_right zVar _ ih
    · have h1 : projZW wVar = tVar := MvPolynomial.eval₂Hom_X' _ _ 3
      have h2 : embZW tVar = wVar := MvPolynomial.eval₂Hom_X' _ _ 1
      change p * wVar - embZW (projZW p) * embZW (projZW wVar) ∈ _
      rw [h1, h2, ← sub_mul]
      exact Ideal.mul_mem_right wVar _ ih

/-- Case 2 & 3 unified: `x ∈ Q, z ∉ Q`. Then `(R_aff)_P ≃+* (ℚ[z, w]_{Q ∩ ℚ[z, w]})[T]/(T^2)`. -/
lemma isCohenMacaulayLocalRing_case_x_mem_z_notMem_gen (P : Ideal R_aff) [P.IsPrime]
    (hx : xVar ∈ P.comap (Ideal.Quotient.mk I0))
    (hz : zVar ∉ P.comap (Ideal.Quotient.mk I0))
    (Azw : Type) [CommRing Azw] [Algebra S2 Azw]
    [IsLocalization.AtPrime Azw
      ((P.comap (Ideal.Quotient.mk I0)).comap (MvPolynomial.eval₂Hom MvPolynomial.C ![zVar, wVar]))]
    (hAzw : IsCohenMacaulayLocalRing Azw) :
    IsCohenMacaulayLocalRing (Localization.AtPrime P) := by
  let Q : Ideal S4 := P.comap (Ideal.Quotient.mk I0)
  have : Q.IsPrime := Ideal.IsPrime.comap _
  have hI0Q : I0 ≤ Q := fun h hh => by
    change Ideal.Quotient.mk I0 h ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hh]; exact P.zero_mem
  have hy : yVar ∈ Q := yVar_mem_of_xVar_mem hI0Q hx
  let embZW : S2 →+* S4 := MvPolynomial.eval₂Hom MvPolynomial.C ![zVar, wVar]
  let projZW : S4 →+* S2 := MvPolynomial.eval₂Hom MvPolynomial.C ![(0 : S2), 0, sVar, tVar]
  have hemb_C : ∀ a : ℚ, embZW (MvPolynomial.C a) = MvPolynomial.C a := fun a => MvPolynomial.eval₂Hom_C _ _ a
  have hemb_s : embZW sVar = zVar := MvPolynomial.eval₂Hom_X' _ _ 0
  have hemb_t : embZW tVar = wVar := MvPolynomial.eval₂Hom_X' _ _ 1
  let Qzw : Ideal S2 := Q.comap embZW
  have : Qzw.IsPrime := Ideal.IsPrime.comap embZW
  let J : Ideal (Polynomial Azw) := Ideal.span {(Polynomial.X : Polynomial Azw) ^ 2}
  let D := Polynomial Azw ⧸ J
  let mkD : Polynomial Azw →+* D := Ideal.Quotient.mk J
  let ιD : Azw →+* D := mkD.comp Polynomial.C
  let ε : D := mkD Polynomial.X
  have hε2 : ε ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  let πD : D →+* Azw := Ideal.Quotient.lift J (Polynomial.evalRingHom (0 : Azw)) (fun p hp => by
    rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩; simp)
  have hπD_ι : ∀ a : Azw, πD (ιD a) = a := fun a => by
    change Polynomial.eval 0 (Polynomial.C a) = a; simp
  have hπD_ε : πD ε = 0 := by
    change Polynomial.eval (0 : Azw) Polynomial.X = 0; simp
  have hs_not : sVar ∈ Qzw.primeCompl := by
    intro hm; apply hz; change embZW sVar ∈ Q at hm; rwa [hemb_s] at hm
  obtain ⟨zUnit, hzUnit⟩ := IsLocalization.map_units (S := Azw) (⟨sVar, hs_not⟩ : Qzw.primeCompl)
  let zA : Azw := algebraMap S2 Azw sVar
  let wA : Azw := algebraMap S2 Azw tVar
  let zInvA : Azw := ((zUnit⁻¹ : Azwˣ) : Azw)
  have hzA_mul : zA * zInvA = 1 := by
    rw [show zA = (zUnit : Azw) from hzUnit.symm]
    exact Units.mul_inv zUnit
  let toD_S4 : S4 →+* D :=
    MvPolynomial.eval₂Hom (ιD.comp ((algebraMap S2 Azw).comp MvPolynomial.C))
      ![ε, ιD (wA * zInvA) * ε, ιD zA, ιD wA]
  have htoD_x : toD_S4 xVar = ε := MvPolynomial.eval₂Hom_X' _ _ 0
  have htoD_y : toD_S4 yVar = ιD (wA * zInvA) * ε := MvPolynomial.eval₂Hom_X' _ _ 1
  have htoD_z : toD_S4 zVar = ιD zA := MvPolynomial.eval₂Hom_X' _ _ 2
  have htoD_w : toD_S4 wVar = ιD wA := MvPolynomial.eval₂Hom_X' _ _ 3
  have htoD_emb : ∀ r : S2, toD_S4 (embZW r) = ιD (algebraMap S2 Azw r) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => rw [hemb_C]; exact MvPolynomial.eval₂Hom_C _ _ a
    | add p q ihp ihq => simp [ihp, ihq]
    | mul_X p j ih =>
      fin_cases j
      · change toD_S4 (embZW (p * sVar)) = ιD (algebraMap S2 Azw (p * sVar))
        rw [map_mul, map_mul, map_mul, map_mul, ih, hemb_s, htoD_z]
      · change toD_S4 (embZW (p * tVar)) = ιD (algebraMap S2 Azw (p * tVar))
        rw [map_mul, map_mul, map_mul, map_mul, ih, hemb_t, htoD_w]
  have hπ_toD : ∀ h : S4, πD (toD_S4 h) = algebraMap S2 Azw (projZW h) := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C a =>
      have h1 : toD_S4 (MvPolynomial.C a) = ιD (algebraMap S2 Azw (MvPolynomial.C a)) :=
        MvPolynomial.eval₂Hom_C _ _ a
      have h2 : projZW (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.eval₂Hom_C _ _ a
      rw [h1, h2, hπD_ι]
    | add p q ihp ihq => simp [ihp, ihq]
    | mul_X p i ih =>
      fin_cases i
      · change πD (toD_S4 (p * xVar)) = algebraMap S2 Azw (projZW (p * xVar))
        have h0 : projZW xVar = 0 := MvPolynomial.eval₂Hom_X' _ _ 0
        rw [map_mul, map_mul, map_mul, map_mul, htoD_x, h0, hπD_ε, mul_zero, map_zero, mul_zero]
      · change πD (toD_S4 (p * yVar)) = algebraMap S2 Azw (projZW (p * yVar))
        have h0 : projZW yVar = 0 := MvPolynomial.eval₂Hom_X' _ _ 1
        rw [map_mul, map_mul, map_mul, map_mul, htoD_y, h0, map_mul, hπD_ε, mul_zero, mul_zero, map_zero, mul_zero]
      · change πD (toD_S4 (p * zVar)) = algebraMap S2 Azw (projZW (p * zVar))
        have h1 : projZW zVar = sVar := MvPolynomial.eval₂Hom_X' _ _ 2
        rw [map_mul, map_mul, map_mul, map_mul, ih, htoD_z, h1, hπD_ι]
      · change πD (toD_S4 (p * wVar)) = algebraMap S2 Azw (projZW (p * wVar))
        have h1 : projZW wVar = tVar := MvPolynomial.eval₂Hom_X' _ _ 3
        rw [map_mul, map_mul, map_mul, map_mul, ih, htoD_w, h1, hπD_ι]
  have hker_toD : I0 ≤ RingHom.ker toD_S4 := by
    rw [I0, Ideal.span_le]
    intro h hh
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hh with rfl | rfl
    · rw [f1, map_sub, map_mul, map_mul, htoD_x, htoD_y, htoD_z, htoD_w]
      have h1 : ιD (wA * zInvA) * ιD zA = ιD wA := by
        rw [← map_mul]; congr 1
        calc wA * zInvA * zA = wA * (zA * zInvA) := by ring
          _ = wA := by rw [hzA_mul, mul_one]
      calc
        ε * ιD wA - ιD (wA * zInvA) * ε * ιD zA = ε * ιD wA - (ιD (wA * zInvA) * ιD zA) * ε := by ring
        _ = 0 := by rw [h1]; ring
    · rw [f2, map_sub, map_pow, map_mul, map_pow, htoD_x, htoD_y, htoD_z]
      calc
        (ιD (wA * zInvA) * ε) ^ 3 - ε ^ 2 * ιD zA =
            (ιD (wA * zInvA) ^ 3 * ε - ιD zA) * ε ^ 2 := by ring
        _ = 0 := by rw [hε2]; ring
  let toD : R_aff →+* D := Ideal.Quotient.lift I0 toD_S4 (fun _ hx => hker_toD hx)
  have htoD_u : ∀ r : P.primeCompl, IsUnit (toD r.1) := by
    rintro ⟨r, hr⟩
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective r
    apply isUnit_dualNumbers_of_isUnit_eval0
    change IsUnit (πD (toD_S4 h))
    rw [hπ_toD h]
    have hnot : projZW h ∈ Qzw.primeCompl := by
      intro hm
      apply hr
      have hxy : Ideal.span ({xVar, yVar} : Set S4) ≤ Q := by
        rw [Ideal.span_le]; intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl <;> assumption
      have hsub : h - embZW (projZW h) ∈ Q := hxy (sub_projZW_mem_span_xy h)
      have hsum : h ∈ Q := by
        have := Q.add_mem hsub hm
        simpa using this
      exact hsum
    exact IsLocalization.map_units (S := Azw) (⟨projZW h, hnot⟩ : Qzw.primeCompl)
  let fTo : Localization.AtPrime P →+* D := IsLocalization.lift (M := P.primeCompl) (g := toD) htoD_u
  let fromS2 : S2 →+* Localization.AtPrime P :=
    (algebraMap R_aff (Localization.AtPrime P)).comp ((Ideal.Quotient.mk I0).comp embZW)
  have hfromS2_u : ∀ s : Qzw.primeCompl, IsUnit (fromS2 s.1) := fun ⟨s, hs⟩ =>
    IsLocalization.map_units (S := Localization.AtPrime P) (⟨Ideal.Quotient.mk I0 (embZW s), hs⟩ : P.primeCompl)
  let fromAzw : Azw →+* Localization.AtPrime P := IsLocalization.lift (M := Qzw.primeCompl) (g := fromS2) hfromS2_u
  let xP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 xVar)
  let yP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 yVar)
  let zP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 zVar)
  let wP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 wVar)
  have hxP2 : xP ^ 2 = 0 := by
    have hrel : xVar ^ 2 * (xVar * wVar ^ 3 - zVar ^ 4) ∈ I0 := by
      have hid : xVar ^ 2 * (xVar * wVar ^ 3 - zVar ^ 4) =
          zVar ^ 3 * f2 + (xVar ^ 2 * wVar ^ 2 + xVar * yVar * zVar * wVar + yVar ^ 2 * zVar ^ 2) * f1 := by
        simp only [f1, f2]; ring
      rw [hid]
      exact I0.add_mem (Ideal.mul_mem_left I0 _ (show f2 ∈ I0 from Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left I0 _ (show f1 ∈ I0 from Ideal.subset_span (by simp)))
    have h0 : xP ^ 2 * (xP * wP ^ 3 - zP ^ 4) = 0 := by
      have hzero : algebraMap R_aff (Localization.AtPrime P)
          (Ideal.Quotient.mk I0 (xVar ^ 2 * (xVar * wVar ^ 3 - zVar ^ 4))) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hrel, map_zero]
      simpa only [map_mul, map_sub, map_pow] using hzero
    have hu_not : Ideal.Quotient.mk I0 (xVar * wVar ^ 3 - zVar ^ 4) ∈ P.primeCompl := by
      intro hm
      have hxw : xVar * wVar ^ 3 ∈ Q := Ideal.mul_mem_right _ Q hx
      have hz4 : zVar ^ 4 ∈ Q := by
        have := Q.sub_mem hxw hm
        simpa using this
      exact hz (‹Q.IsPrime›.mem_of_pow_mem 4 hz4)
    have hu : IsUnit (xP * wP ^ 3 - zP ^ 4) := by
      have hmap := IsLocalization.map_units (S := Localization.AtPrime P)
        (⟨Ideal.Quotient.mk I0 (xVar * wVar ^ 3 - zVar ^ 4), hu_not⟩ : P.primeCompl)
      simpa only [map_sub, map_mul, map_pow] using hmap
    exact hu.mul_left_eq_zero.mp h0
  let fromPoly : Polynomial Azw →+* Localization.AtPrime P := Polynomial.eval₂RingHom fromAzw xP
  have hker_fromPoly : J ≤ RingHom.ker fromPoly := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change Polynomial.eval₂ fromAzw xP (Polynomial.X ^ 2) = 0
    simp [hxP2]
  let fFrom : D →+* Localization.AtPrime P := Ideal.Quotient.lift J fromPoly (fun _ hx => hker_fromPoly hx)
  have hfrom_ι : ∀ a : Azw, fFrom (ιD a) = fromAzw a := fun a => by
    change Polynomial.eval₂ fromAzw xP (Polynomial.C a) = fromAzw a; simp
  have hfrom_ε : fFrom ε = xP := by
    change Polynomial.eval₂ fromAzw xP Polynomial.X = xP; simp
  have hfrom_zA : fromAzw zA = zP := by
    change fromAzw (algebraMap S2 Azw sVar) = zP
    rw [IsLocalization.lift_eq]; simp [fromS2, hemb_s, zP]
  have hfrom_wA : fromAzw wA = wP := by
    change fromAzw (algebraMap S2 Azw tVar) = wP
    rw [IsLocalization.lift_eq]; simp [fromS2, hemb_t, wP]
  have hfrom_zInv : zP * fromAzw zInvA = 1 := by
    have h1 := congrArg fromAzw hzA_mul
    rwa [map_mul, map_one, hfrom_zA] at h1
  have hf1P : xP * wP = yP * zP := by
    have hf10 : Ideal.Quotient.mk I0 f1 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (show f1 ∈ I0 from Ideal.subset_span (by simp))
    have h0 : algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 f1) = 0 := by
      rw [hf10, map_zero]
    simp only [f1, map_sub, map_mul] at h0
    exact sub_eq_zero.mp h0
  let e : Localization.AtPrime P ≃+* D := RingEquiv.ofRingHom fTo fFrom
    (by
      apply Ideal.Quotient.ringHom_ext
      apply Polynomial.ringHom_ext'
      · apply IsLocalization.ringHom_ext Qzw.primeCompl
        apply MvPolynomial.ringHom_ext'
        · ext a
          change fTo (fFrom (ιD (algebraMap S2 Azw (MvPolynomial.C a)))) =
            ιD (algebraMap S2 Azw (MvPolynomial.C a))
          rw [hfrom_ι, IsLocalization.lift_eq]
          change fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (embZW (MvPolynomial.C a)))) = _
          rw [IsLocalization.lift_eq]
          exact htoD_emb (MvPolynomial.C a)
        · intro i
          change fTo (fFrom (ιD (algebraMap S2 Azw (MvPolynomial.X i)))) =
            ιD (algebraMap S2 Azw (MvPolynomial.X i))
          rw [hfrom_ι, IsLocalization.lift_eq]
          change fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (embZW (MvPolynomial.X i)))) = _
          rw [IsLocalization.lift_eq]
          exact htoD_emb (MvPolynomial.X i)
      · change fTo (fFrom ε) = ε
        rw [hfrom_ε]
        change fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 xVar)) = ε
        rw [IsLocalization.lift_eq]
        exact htoD_x)
    (by
      apply IsLocalization.ringHom_ext P.primeCompl
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext'
      · ext a
        change fFrom (fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (MvPolynomial.C a)))) =
          algebraMap R_aff _ (Ideal.Quotient.mk I0 (MvPolynomial.C a))
        rw [IsLocalization.lift_eq]
        change fFrom (toD_S4 (MvPolynomial.C a)) = _
        have hc : toD_S4 (MvPolynomial.C a) = ιD (algebraMap S2 Azw (MvPolynomial.C a)) :=
          MvPolynomial.eval₂Hom_C _ _ a
        rw [hc, hfrom_ι, IsLocalization.lift_eq]
        simp [fromS2, hemb_C]
      · intro i
        change fFrom (fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (MvPolynomial.X i)))) =
          algebraMap R_aff _ (Ideal.Quotient.mk I0 (MvPolynomial.X i))
        rw [IsLocalization.lift_eq]
        change fFrom (toD_S4 (MvPolynomial.X i)) = _
        fin_cases i
        · change fFrom (toD_S4 xVar) = xP
          rw [htoD_x, hfrom_ε]
        · change fFrom (toD_S4 yVar) = yP
          rw [htoD_y, map_mul, hfrom_ι, map_mul, hfrom_wA, hfrom_ε]
          calc
            wP * fromAzw zInvA * xP = (xP * wP) * fromAzw zInvA := by ring
            _ = (yP * zP) * fromAzw zInvA := by rw [hf1P]
            _ = yP * (zP * fromAzw zInvA) := by ring
            _ = yP := by rw [hfrom_zInv, mul_one]
        · change fFrom (toD_S4 zVar) = zP
          rw [htoD_z, hfrom_ι, hfrom_zA]
        · change fFrom (toD_S4 wVar) = wP
          rw [htoD_w, hfrom_ι, hfrom_wA])
  exact isCohenMacaulayLocalRing_of_ringEquiv e.symm (isCohenMacaulayLocalRing_dualNumbers hAzw)

lemma isCohenMacaulayLocalRing_case_x_mem_w_mem_z_notMem (P : Ideal R_aff) [P.IsPrime]
    (hx : xVar ∈ P.comap (Ideal.Quotient.mk I0))
    (hz : zVar ∉ P.comap (Ideal.Quotient.mk I0)) :
    IsCohenMacaulayLocalRing (Localization.AtPrime P) := by
  let Qzw : Ideal S2 := (P.comap (Ideal.Quotient.mk I0)).comap
    (MvPolynomial.eval₂Hom MvPolynomial.C ![zVar, wVar])
  have : Qzw.IsPrime := Ideal.IsPrime.comap _
  exact isCohenMacaulayLocalRing_case_x_mem_z_notMem_gen P hx hz
    (Localization.AtPrime Qzw) (isCohenMacaulayLocalRing_localization_mvPolynomial_fin2 Qzw)

lemma mvPoly_evalZ0_dvd {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (hp : MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, (0 : MvPolynomial (Fin 2) R)] p = 0) :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ∣ p := by
  let ev := MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, (0 : MvPolynomial (Fin 2) R)]
  have hsub : ∀ q : MvPolynomial (Fin 2) R, (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ∣ (q - ev q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have hC : ev (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.eval₂Hom_C _ _ a
      rw [hC, sub_self]; exact dvd_zero _
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add]
      have : p₁ + p₂ - (ev p₁ + ev p₂) = (p₁ - ev p₁) + (p₂ - ev p₂) := by ring
      rw [this]; exact dvd_add ih₁ ih₂
    | mul_X p₁ j ih =>
      rw [map_mul]
      fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · have h0 : ev (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.eval₂Hom_X' _ _ 0
        rw [h0, ← sub_mul]; exact dvd_mul_of_dvd_left ih _
      · have h1 : ev (MvPolynomial.X 1) = 0 := MvPolynomial.eval₂Hom_X' _ _ 1
        rw [h1, mul_zero, sub_zero]; exact dvd_mul_left _ _
  have := hsub p
  rwa [hp, sub_zero] at this

abbrev A1_poly := Polynomial ℚ
abbrev S3_poly := MvPolynomial (Fin 2) A1_poly
noncomputable abbrev Y3_var : S3_poly := MvPolynomial.X 0
noncomputable abbrev Z3_var : S3_poly := MvPolynomial.X 1
noncomputable abbrev W3_var : S3_poly := MvPolynomial.C Polynomial.X
noncomputable def h3_poly : S3_poly := W3_var ^ 2 * Y3_var ^ 3 - Y3_var ^ 2 * Z3_var ^ 3
noncomputable def I3_ideal : Ideal S3_poly := Ideal.span ({h3_poly} : Set S3_poly)
def R3_quot : Type := S3_poly ⧸ I3_ideal

noncomputable instance : CommRing R3_quot := Ideal.Quotient.commRing I3_ideal
instance : IsNoetherianRing R3_quot := Ideal.Quotient.isNoetherianRing I3_ideal

noncomputable def mkR3 : S3_poly →+* R3_quot := Ideal.Quotient.mk I3_ideal

lemma mkR3_surjective : Function.Surjective mkR3 := Ideal.Quotient.mk_surjective
lemma mkR3_eq_zero_iff {p : S3_poly} : mkR3 p = 0 ↔ p ∈ I3_ideal := Ideal.Quotient.eq_zero_iff_mem

noncomputable def liftR3 {T : Type*} [Semiring T] (f : S3_poly →+* T)
    (hf : ∀ p ∈ I3_ideal, f p = 0) : R3_quot →+* T :=
  Ideal.Quotient.lift I3_ideal f hf

lemma liftR3_mk {T : Type*} [Semiring T] (f : S3_poly →+* T)
    (hf : ∀ p ∈ I3_ideal, f p = 0) (p : S3_poly) :
    liftR3 f hf (mkR3 p) = f p := rfl

lemma R3_ringHom_ext {T : Type*} [CommRing T] {f g : R3_quot →+* T}
    (h : f.comp mkR3 = g.comp mkR3) : f = g :=
  Ideal.Quotient.ringHom_ext h

noncomputable def embA1_S4 : A1_poly →+* S4 := Polynomial.eval₂RingHom MvPolynomial.C wVar
noncomputable def emb3_S4 : S3_poly →+* S4 := MvPolynomial.eval₂Hom embA1_S4 ![yVar, zVar]

lemma emb3_S4_C (a : A1_poly) : emb3_S4 (MvPolynomial.C a) = embA1_S4 a := MvPolynomial.eval₂Hom_C _ _ a
lemma emb3_S4_Y : emb3_S4 Y3_var = yVar := MvPolynomial.eval₂Hom_X' _ _ 0
lemma emb3_S4_Z : emb3_S4 Z3_var = zVar := MvPolynomial.eval₂Hom_X' _ _ 1
lemma emb3_S4_W : emb3_S4 W3_var = wVar := by
  rw [emb3_S4_C]; change Polynomial.eval₂ MvPolynomial.C wVar Polynomial.X = wVar; simp

lemma emb3_S4_h3_mem : emb3_S4 h3_poly ∈ I0 := by
  have heq : emb3_S4 h3_poly = wVar ^ 2 * yVar ^ 3 - yVar ^ 2 * zVar ^ 3 := by
    simp only [h3_poly, map_sub, map_mul, map_pow, emb3_S4_W, emb3_S4_Y, emb3_S4_Z]
  rw [heq]
  have hid : wVar ^ 2 * yVar ^ 3 - yVar ^ 2 * zVar ^ 3 =
      wVar ^ 2 * f2 + (wVar * xVar + yVar * zVar) * zVar * f1 := by
    simp only [f1, f2]; ring
  rw [hid]
  exact I0.add_mem (Ideal.mul_mem_left I0 _ (show f2 ∈ I0 from Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left I0 _ (show f1 ∈ I0 from Ideal.subset_span (by simp)))

noncomputable def fromR3_aff : R3_quot →+* R_aff :=
  liftR3 ((Ideal.Quotient.mk I0).comp emb3_S4) (fun p hp => by
    rw [I3_ideal, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [RingHom.comp_apply, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr emb3_S4_h3_mem, zero_mul])

/-- Case 4: `x ∈ Q, z ∈ Q, w ∉ Q` (with generic localization `LP3`). -/
lemma isCohenMacaulayLocalRing_case_x_mem_z_mem_w_notMem_gen (P : Ideal R_aff) [P.IsPrime]
    (hx : xVar ∈ P.comap (Ideal.Quotient.mk I0))
    (hz : zVar ∈ P.comap (Ideal.Quotient.mk I0))
    (hw : wVar ∉ P.comap (Ideal.Quotient.mk I0))
    (LP3 : Type) [CommRing LP3] [Algebra R3_quot LP3]
    [IsLocalization.AtPrime LP3 (P.comap fromR3_aff)] :
    IsCohenMacaulayLocalRing (Localization.AtPrime P) := by
  let Q : Ideal S4 := P.comap (Ideal.Quotient.mk I0)
  have : Q.IsPrime := Ideal.IsPrime.comap _
  have hI0Q : I0 ≤ Q := fun h hh => by
    change Ideal.Quotient.mk I0 h ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hh]; exact P.zero_mem
  have hy : yVar ∈ Q := yVar_mem_of_xVar_mem hI0Q hx
  let embA1 := embA1_S4
  let emb3 := emb3_S4
  have hemb3_C : ∀ a : A1_poly, emb3 (MvPolynomial.C a) = embA1 a := emb3_S4_C
  have hemb3_Y : emb3 Y3_var = yVar := emb3_S4_Y
  have hemb3_Z : emb3 Z3_var = zVar := emb3_S4_Z
  have hemb3_W : emb3 W3_var = wVar := emb3_S4_W
  let fromR3 := fromR3_aff
  let P3 : Ideal R3_quot := P.comap fromR3_aff
  have : P3.IsPrime := Ideal.IsPrime.comap fromR3_aff
  have : IsLocalRing LP3 := IsLocalization.AtPrime.isLocalRing LP3 P3
  have : IsNoetherianRing LP3 := IsLocalization.isNoetherianRing P3.primeCompl LP3 inferInstance
  let Q3 : Ideal S3_poly := P3.comap mkR3
  have : Q3.IsPrime := Ideal.IsPrime.comap _
  have hw3_not : mkR3 W3_var ∈ P3.primeCompl := by
    intro hm
    apply hw
    change emb3 W3_var ∈ Q at hm
    rwa [hemb3_W] at hm
  obtain ⟨w3Unit, hw3Unit⟩ := IsLocalization.map_units (S := LP3)
    (⟨mkR3 W3_var, hw3_not⟩ : P3.primeCompl)
  let yL3 : LP3 := algebraMap R3_quot LP3 (mkR3 Y3_var)
  let zL3 : LP3 := algebraMap R3_quot LP3 (mkR3 Z3_var)
  let wL3 : LP3 := algebraMap R3_quot LP3 (mkR3 W3_var)
  let wInv3 : LP3 := ((w3Unit⁻¹ : LP3ˣ) : LP3)
  have hw3_mul : wL3 * wInv3 = 1 := by
    rw [show wL3 = (w3Unit : LP3) from hw3Unit.symm]
    exact Units.mul_inv w3Unit
  let toL3_S4 : S4 →+* LP3 :=
    MvPolynomial.eval₂Hom ((algebraMap R3_quot LP3).comp (mkR3.comp
      (MvPolynomial.C.comp Polynomial.C)))
      ![yL3 * zL3 * wInv3, yL3, zL3, wL3]
  have htoL3_x : toL3_S4 xVar = yL3 * zL3 * wInv3 := MvPolynomial.eval₂Hom_X' _ _ 0
  have htoL3_y : toL3_S4 yVar = yL3 := MvPolynomial.eval₂Hom_X' _ _ 1
  have htoL3_z : toL3_S4 zVar = zL3 := MvPolynomial.eval₂Hom_X' _ _ 2
  have htoL3_w : toL3_S4 wVar = wL3 := MvPolynomial.eval₂Hom_X' _ _ 3
  have htoL3_embA1 : ∀ a : A1_poly, toL3_S4 (embA1 a) = algebraMap R3_quot LP3 (mkR3 (MvPolynomial.C a)) := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q ihp ihq => simp [ihp, ihq]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC1 : embA1 (Polynomial.C c) = MvPolynomial.C c := Polynomial.eval₂_C _ _
      have hX1 : embA1 Polynomial.X = wVar := Polynomial.eval₂_X _ _
      have hC2 : toL3_S4 (MvPolynomial.C c) =
          algebraMap R3_quot LP3 (mkR3 (MvPolynomial.C (Polynomial.C c))) :=
        MvPolynomial.eval₂Hom_C _ _ c
      rw [hC1, hX1, hC2, htoL3_w]
  have htoL3_emb3 : ∀ r : S3_poly, toL3_S4 (emb3 r) = algebraMap R3_quot LP3 (mkR3 r) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => rw [hemb3_C]; exact htoL3_embA1 a
    | add p q ihp ihq => simp [ihp, ihq]
    | mul_X p j ih =>
      fin_cases j
      · change toL3_S4 (emb3 (p * Y3_var)) = algebraMap R3_quot LP3 (mkR3 (p * Y3_var))
        rw [map_mul, map_mul, map_mul, map_mul, ih, hemb3_Y, htoL3_y]
      · change toL3_S4 (emb3 (p * Z3_var)) = algebraMap R3_quot LP3 (mkR3 (p * Z3_var))
        rw [map_mul, map_mul, map_mul, map_mul, ih, hemb3_Z, htoL3_z]
  have hker_toL3 : I0 ≤ RingHom.ker toL3_S4 := by
    rw [I0, Ideal.span_le]
    intro h hh
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hh with rfl | rfl
    · rw [f1, map_sub, map_mul, map_mul, htoL3_x, htoL3_y, htoL3_z, htoL3_w]
      calc
        yL3 * zL3 * wInv3 * wL3 - yL3 * zL3 = yL3 * zL3 * (wL3 * wInv3) - yL3 * zL3 := by ring
        _ = 0 := by rw [hw3_mul]; ring
    · rw [f2, map_sub, map_pow, map_mul, map_pow, htoL3_x, htoL3_y, htoL3_z]
      have hh30 : wL3 ^ 2 * yL3 ^ 3 - yL3 ^ 2 * zL3 ^ 3 = 0 := by
        have hm0 : mkR3 h3_poly = 0 :=
          mkR3_eq_zero_iff.mpr (show h3_poly ∈ I3_ideal from Ideal.subset_span rfl)
        have hzero : algebraMap R3_quot LP3 (mkR3 h3_poly) = 0 := by
          rw [hm0, map_zero]
        simpa only [h3_poly, map_sub, map_mul, map_pow] using hzero
      calc
        yL3 ^ 3 - (yL3 * zL3 * wInv3) ^ 2 * zL3
            = (wL3 * wInv3) ^ 2 * yL3 ^ 3 - yL3 ^ 2 * zL3 ^ 3 * wInv3 ^ 2 := by rw [hw3_mul]; ring
        _ = (wL3 ^ 2 * yL3 ^ 3 - yL3 ^ 2 * zL3 ^ 3) * wInv3 ^ 2 := by ring
        _ = 0 := by rw [hh30, zero_mul]
  let toL3 : R_aff →+* LP3 := Ideal.Quotient.lift I0 toL3_S4 (fun _ hx => hker_toL3 hx)
  have hclearW : ∀ h : S4, ∃ (k : ℕ) (r : S3_poly), wVar ^ k * h - emb3 r ∈ I0 := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, MvPolynomial.C (Polynomial.C a), ?_⟩
      rw [hemb3_C]
      have hC : embA1 (Polynomial.C a) = MvPolynomial.C a := Polynomial.eval₂_C _ _
      rw [hC]; simp
    | add p q ihp ihq =>
      rcases ihp with ⟨k₁, r₁, h₁⟩
      rcases ihq with ⟨k₂, r₂, h₂⟩
      refine ⟨k₁ + k₂, W3_var ^ k₂ * r₁ + W3_var ^ k₁ * r₂, ?_⟩
      have heq : wVar ^ (k₁ + k₂) * (p + q) - emb3 (W3_var ^ k₂ * r₁ + W3_var ^ k₁ * r₂) =
          wVar ^ k₂ * (wVar ^ k₁ * p - emb3 r₁) + wVar ^ k₁ * (wVar ^ k₂ * q - emb3 r₂) := by
        rw [map_add, map_mul, map_mul, map_pow, map_pow, hemb3_W]; ring
      rw [heq]
      exact I0.add_mem (Ideal.mul_mem_left I0 _ h₁) (Ideal.mul_mem_left I0 _ h₂)
    | mul_X p i ih =>
      rcases ih with ⟨k, r, hp⟩
      have hf1 : f1 ∈ I0 := Ideal.subset_span (by simp)
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · refine ⟨k + 1, r * (Y3_var * Z3_var), ?_⟩
        have heq : wVar ^ (k + 1) * (p * xVar) - emb3 (r * (Y3_var * Z3_var)) =
            (wVar ^ k * p - emb3 r) * (wVar * xVar) + emb3 r * f1 := by
          rw [map_mul, map_mul, hemb3_Y, hemb3_Z]; simp only [f1]; ring
        rw [heq]
        exact I0.add_mem (Ideal.mul_mem_right _ I0 hp) (Ideal.mul_mem_left I0 _ hf1)
      · refine ⟨k, r * Y3_var, ?_⟩
        have heq : wVar ^ k * (p * yVar) - emb3 (r * Y3_var) = (wVar ^ k * p - emb3 r) * yVar := by
          rw [map_mul, hemb3_Y]; ring
        rw [heq]; exact Ideal.mul_mem_right _ I0 hp
      · refine ⟨k, r * Z3_var, ?_⟩
        have heq : wVar ^ k * (p * zVar) - emb3 (r * Z3_var) = (wVar ^ k * p - emb3 r) * zVar := by
          rw [map_mul, hemb3_Z]; ring
        rw [heq]; exact Ideal.mul_mem_right _ I0 hp
      · refine ⟨k, r * W3_var, ?_⟩
        have heq : wVar ^ k * (p * wVar) - emb3 (r * W3_var) = (wVar ^ k * p - emb3 r) * wVar := by
          rw [map_mul, hemb3_W]; ring
        rw [heq]; exact Ideal.mul_mem_right _ I0 hp
  have htoL3_u : ∀ r : P.primeCompl, IsUnit (toL3 r.1) := by
    rintro ⟨r, hr⟩
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨k, s, hs⟩ := hclearW h
    have hs_not : mkR3 s ∈ P3.primeCompl := by
      intro hsP
      apply hr
      have hwk : wVar ^ k * h ∈ Q := by
        have hsub := hI0Q hs
        have hsQ : emb3 s ∈ Q := hsP
        have := Q.add_mem hsub hsQ
        simpa using this
      rcases ‹Q.IsPrime›.mem_or_mem hwk with hwk' | hhQ
      · exact absurd (‹Q.IsPrime›.mem_of_pow_mem k hwk') hw
      · exact hhQ
    have hprod : wL3 ^ k * toL3 (Ideal.Quotient.mk I0 h) = algebraMap R3_quot LP3 (mkR3 s) := by
      have h0 : toL3_S4 (wVar ^ k * h - emb3 s) = 0 := hker_toL3 hs
      rw [map_sub, map_mul, map_pow, htoL3_w, htoL3_emb3, sub_eq_zero] at h0
      exact h0
    have hsu : IsUnit (algebraMap R3_quot LP3 (mkR3 s)) :=
      IsLocalization.map_units (S := LP3) (⟨mkR3 s, hs_not⟩ : P3.primeCompl)
    rw [← hprod] at hsu
    exact isUnit_of_mul_isUnit_right hsu
  let fTo : Localization.AtPrime P →+* LP3 := IsLocalization.lift (M := P.primeCompl) (g := toL3) htoL3_u
  let fromR3P : R3_quot →+* Localization.AtPrime P := (algebraMap R_aff (Localization.AtPrime P)).comp fromR3
  have hfromR3_u : ∀ s : P3.primeCompl, IsUnit (fromR3P s.1) := fun ⟨s, hs⟩ =>
    IsLocalization.map_units (S := Localization.AtPrime P) (⟨fromR3 s, hs⟩ : P.primeCompl)
  let fFrom : LP3 →+* Localization.AtPrime P := IsLocalization.lift (M := P3.primeCompl) (g := fromR3P) hfromR3_u
  let xP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 xVar)
  let yP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 yVar)
  let zP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 zVar)
  let wP : Localization.AtPrime P := algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 wVar)
  have hfrom_yL3 : fFrom yL3 = yP := by
    rw [IsLocalization.lift_eq]; simp [fromR3P, fromR3, fromR3_aff, liftR3_mk, hemb3_Y, emb3, yP]
  have hfrom_zL3 : fFrom zL3 = zP := by
    rw [IsLocalization.lift_eq]; simp [fromR3P, fromR3, fromR3_aff, liftR3_mk, hemb3_Z, emb3, zP]
  have hfrom_wL3 : fFrom wL3 = wP := by
    rw [IsLocalization.lift_eq]; simp [fromR3P, fromR3, fromR3_aff, liftR3_mk, hemb3_W, emb3, wP]
  have hfrom_wInv3 : wP * fFrom wInv3 = 1 := by
    have h1 := congrArg fFrom hw3_mul
    rwa [map_mul, map_one, hfrom_wL3] at h1
  have hf1P : xP * wP = yP * zP := by
    have hf10 : Ideal.Quotient.mk I0 f1 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (show f1 ∈ I0 from Ideal.subset_span (by simp))
    have h0 : algebraMap R_aff (Localization.AtPrime P) (Ideal.Quotient.mk I0 f1) = 0 := by
      rw [hf10, map_zero]
    simp only [f1, map_sub, map_mul] at h0
    exact sub_eq_zero.mp h0
  let eP3 : Localization.AtPrime P ≃+* LP3 := RingEquiv.ofRingHom fTo fFrom
    (by
      apply IsLocalization.ringHom_ext P3.primeCompl
      apply R3_ringHom_ext
      apply MvPolynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext a
          change fTo (fFrom (algebraMap R3_quot LP3 (mkR3 (MvPolynomial.C (Polynomial.C a))))) = _
          rw [IsLocalization.lift_eq]
          change fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (emb3 (MvPolynomial.C (Polynomial.C a))))) = _
          rw [IsLocalization.lift_eq]
          exact htoL3_emb3 _
        · change fTo (fFrom wL3) = wL3
          rw [hfrom_wL3, IsLocalization.lift_eq]
          exact htoL3_w
      · intro i
        change fTo (fFrom (algebraMap R3_quot LP3 (mkR3 (MvPolynomial.X i)))) = _
        rw [IsLocalization.lift_eq]
        change fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (emb3 (MvPolynomial.X i)))) = _
        rw [IsLocalization.lift_eq]
        exact htoL3_emb3 _)
    (by
      apply IsLocalization.ringHom_ext P.primeCompl
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext'
      · ext a
        change fFrom (fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (MvPolynomial.C a)))) = _
        rw [IsLocalization.lift_eq]
        change fFrom (toL3_S4 (MvPolynomial.C a)) = _
        have hc : toL3_S4 (MvPolynomial.C a) =
            algebraMap R3_quot LP3 (mkR3 (MvPolynomial.C (Polynomial.C a))) :=
          MvPolynomial.eval₂Hom_C _ _ a
        rw [hc, IsLocalization.lift_eq]
        simp [fromR3P, fromR3, fromR3_aff, liftR3_mk, emb3_S4_C, embA1_S4]
      · intro i
        change fFrom (fTo (algebraMap R_aff _ (Ideal.Quotient.mk I0 (MvPolynomial.X i)))) = _
        rw [IsLocalization.lift_eq]
        change fFrom (toL3_S4 (MvPolynomial.X i)) = _
        fin_cases i
        · change fFrom (toL3_S4 xVar) = xP
          rw [htoL3_x, map_mul, map_mul, hfrom_yL3, hfrom_zL3]
          calc
            yP * zP * fFrom wInv3 = xP * wP * fFrom wInv3 := by rw [← hf1P]
            _ = xP * (wP * fFrom wInv3) := by ring
            _ = xP := by rw [hfrom_wInv3, mul_one]
        · change fFrom (toL3_S4 yVar) = yP
          rw [htoL3_y, hfrom_yL3]
        · change fFrom (toL3_S4 zVar) = zP
          rw [htoL3_z, hfrom_zL3]
        · change fFrom (toL3_S4 wVar) = wP
          rw [htoL3_w, hfrom_wL3])
  suffices hLP3 : IsCohenMacaulayLocalRing LP3 from
    isCohenMacaulayLocalRing_of_ringEquiv eP3.symm hLP3
  let Qw : Ideal A1_poly := Q3.comap MvPolynomial.C
  have : Qw.IsPrime := Ideal.IsPrime.comap MvPolynomial.C
  have hdimLP3 : ringKrullDim LP3 ≤ 2 := by
    have h1 : @ringKrullDim (Localization.AtPrime P) CommRing.toCommSemiring ≤ 2 :=
      (ringKrullDim_localization_le P.primeCompl (Localization.AtPrime P)).trans
        ringKrullDim_R_aff_le_two
    rwa [← ringKrullDim_eq_of_ringEquiv eP3]
  by_cases hQw : Qw = ⊥
  · let K := FractionRing A1_poly
    let S2K := MvPolynomial (Fin 2) K
    let h3K : S2K := MvPolynomial.map (algebraMap A1_poly K) h3_poly
    let R3K := S2K ⧸ Ideal.span ({h3K} : Set S2K)
    have hh3K_ne : h3K ≠ 0 := by
      intro h0
      have hcoeff : MvPolynomial.coeff (Finsupp.single 0 2 + Finsupp.single 1 3) h3K = 0 := by
        rw [h0]; simp
      have hne : (Finsupp.single 0 3 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 + Finsupp.single 1 3 := fun h => by
        have := congrArg (fun f => f 1) h; simp at this
      have hsub : h3K = MvPolynomial.C (algebraMap A1_poly K (Polynomial.X ^ 2)) * (MvPolynomial.X 0) ^ 3 -
          (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 3 := by
        simp [h3K, h3_poly, W3_var, Y3_var, Z3_var, map_sub, map_mul, map_pow]
      rw [hsub, MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hcoeff
      simp [hne] at hcoeff
    have hdimR3K : ringKrullDim R3K ≤ 1 := by
      have hdimS2K : ringKrullDim S2K = 2 := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
          ringKrullDim_eq_zero_of_isField (Field.toIsField K)]
        simp
      have h1 : ringKrullDim R3K + 1 ≤ ringKrullDim S2K :=
        ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hh3K_ne)
      rw [hdimS2K] at h1
      cases hd : ringKrullDim R3K with
      | bot => exact bot_le
      | coe n =>
        cases n with
        | top =>
          rw [hd] at h1
          have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
          rw [this] at h1
          exact absurd h1 (by decide)
        | coe m =>
          rw [hd] at h1
          have hm : m + 1 ≤ 2 := by
            have h' : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) := by simpa using h1
            exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp h')
          exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    let fromA1_LP3 : A1_poly →+* LP3 :=
      (algebraMap R3_quot LP3).comp (mkR3.comp MvPolynomial.C)
    have hA1_u : ∀ a : nonZeroDivisors A1_poly, IsUnit (fromA1_LP3 a.1) := by
      rintro ⟨a, ha⟩
      have hnot : mkR3 (MvPolynomial.C a) ∈ P3.primeCompl := by
        intro hm
        have haQ : a ∈ Qw := hm
        rw [hQw, Ideal.mem_bot] at haQ
        exact nonZeroDivisors.ne_zero ha haQ
      exact IsLocalization.map_units (S := LP3) (⟨mkR3 (MvPolynomial.C a), hnot⟩ : P3.primeCompl)
    let fromK_LP3 : K →+* LP3 := IsLocalization.lift (M := nonZeroDivisors A1_poly) (g := fromA1_LP3) hA1_u
    let fromS2K_LP3 : S2K →+* LP3 := MvPolynomial.eval₂Hom fromK_LP3 ![yL3, zL3]
    have hfromS2K_map : ∀ p : S3_poly, fromS2K_LP3 (MvPolynomial.map (algebraMap A1_poly K) p) =
        algebraMap R3_quot LP3 (mkR3 p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
        exact IsLocalization.lift_eq hA1_u a
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ j ih =>
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
        · rw [map_mul, MvPolynomial.map_X, map_mul, map_mul, map_mul, ih]
          have h0 : fromS2K_LP3 (MvPolynomial.X 0) = yL3 := MvPolynomial.eval₂Hom_X' _ _ 0
          rw [h0]
        · rw [map_mul, MvPolynomial.map_X, map_mul, map_mul, map_mul, ih]
          have h1 : fromS2K_LP3 (MvPolynomial.X 1) = zL3 := MvPolynomial.eval₂Hom_X' _ _ 1
          rw [h1]
    have hker_S2K : Ideal.span ({h3K} : Set S2K) ≤ RingHom.ker fromS2K_LP3 := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hfromS2K_map h3_poly]
      have hm0 : mkR3 h3_poly = 0 :=
        mkR3_eq_zero_iff.mpr (show h3_poly ∈ I3_ideal from Ideal.subset_span rfl)
      rw [hm0, map_zero]
    let gK0 := Ideal.Quotient.lift (Ideal.span ({h3K} : Set S2K)) fromS2K_LP3 (fun _ hx => hker_S2K hx)
    let gK : @RingHom R3K LP3 CommSemiring.toSemiring.toNonAssocSemiring
        CommSemiring.toSemiring.toNonAssocSemiring :=
      { toFun := gK0
        map_one' := gK0.map_one
        map_mul' := gK0.map_mul
        map_zero' := gK0.map_zero
        map_add' := gK0.map_add }
    have hdimLP3_1 : ringKrullDim LP3 ≤ 1 := by
      let toR3K_pre : S3_poly →+* R3K :=
        (Ideal.Quotient.mk (Ideal.span ({h3K} : Set S2K))).comp (MvPolynomial.map (algebraMap A1_poly K))
      have htoR3K : ∀ p ∈ I3_ideal, toR3K_pre p = 0 := by
        intro p hp
        rw [I3_ideal, Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩
        have hh3K0 : Ideal.Quotient.mk (Ideal.span ({h3K} : Set S2K)) h3K = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        change Ideal.Quotient.mk (Ideal.span ({h3K} : Set S2K))
          (MvPolynomial.map (algebraMap A1_poly K) (h3_poly * q)) = 0
        rw [map_mul, map_mul]
        change Ideal.Quotient.mk (Ideal.span ({h3K} : Set S2K)) h3K * _ = 0
        rw [hh3K0, zero_mul]
      let toR3K : R3_quot →+* R3K := liftR3 toR3K_pre htoR3K
      have hgK_toR3K : ∀ r : R3_quot, gK (toR3K r) = algebraMap R3_quot LP3 r := by
        intro r
        obtain ⟨p, rfl⟩ := mkR3_surjective r
        exact hfromS2K_map p
      have hmono : StrictMono (PrimeSpectrum.comap gK) := by
        intro a b hab
        refine lt_of_le_of_ne (Ideal.comap_mono hab.le) fun heq => hab.ne <| PrimeSpectrum.ext ?_
        have h1 : a.asIdeal.under R3_quot = b.asIdeal.under R3_quot := by
          ext r
          change algebraMap R3_quot LP3 r ∈ a.asIdeal ↔ algebraMap R3_quot LP3 r ∈ b.asIdeal
          rw [← hgK_toR3K r]
          have := congrArg (fun p : PrimeSpectrum R3K => toR3K r ∈ p.asIdeal) heq
          exact iff_of_eq this
        have ha := IsLocalization.map_under P3.primeCompl LP3 a.asIdeal
        have hb := IsLocalization.map_under P3.primeCompl LP3 b.asIdeal
        rw [← ha, ← hb, h1]
      have hle : ringKrullDim LP3 ≤ ringKrullDim R3K :=
        Order.krullDim_le_of_strictMono (PrimeSpectrum.comap gK) hmono
      exact hle.trans hdimR3K
    have hZ3_reg : IsSMulRegular R3_quot (mkR3 Z3_var) := by
      intro r₁ r₂ hr
      obtain ⟨p₁, rfl⟩ := mkR3_surjective r₁
      obtain ⟨p₂, rfl⟩ := mkR3_surjective r₂
      rw [← sub_eq_zero, ← map_sub, mkR3_eq_zero_iff]
      have hmem : Z3_var * (p₁ - p₂) ∈ I3_ideal := by
        rw [← mkR3_eq_zero_iff, map_mul, map_sub, mul_sub, sub_eq_zero]; exact hr
      rw [I3_ideal, Ideal.mem_span_singleton] at hmem ⊢
      rcases hmem with ⟨q, hq⟩
      let evZ0 := MvPolynomial.eval₂Hom MvPolynomial.C ![Y3_var, (0 : S3_poly)]
      have hev := congrArg evZ0 hq
      have hZ0 : evZ0 Z3_var = 0 := MvPolynomial.eval₂Hom_X' _ _ 1
      have hY0 : evZ0 Y3_var = Y3_var := MvPolynomial.eval₂Hom_X' _ _ 0
      have hW0 : evZ0 W3_var = W3_var := MvPolynomial.eval₂Hom_C _ _ Polynomial.X
      have hh30 : evZ0 h3_poly = W3_var ^ 2 * Y3_var ^ 3 := by
        simp [h3_poly, map_sub, map_mul, map_pow, hW0, hY0, hZ0]
      rw [map_mul, map_mul, hZ0, zero_mul, hh30] at hev
      have hne0 : W3_var ^ 2 * Y3_var ^ 3 ≠ (0 : S3_poly) := by
        have hWne : W3_var ≠ 0 := fun h => by
          have := MvPolynomial.C_injective (σ := Fin 2) (R := A1_poly) (h.trans (map_zero _).symm)
          exact Polynomial.X_ne_zero this
        have hYne : Y3_var ≠ 0 := MvPolynomial.X_ne_zero 0
        exact mul_ne_zero (pow_ne_zero 2 hWne) (pow_ne_zero 3 hYne)
      have hq0 : evZ0 q = 0 := (mul_eq_zero.mp hev.symm).resolve_left hne0
      obtain ⟨q', rfl⟩ := mvPoly_evalZ0_dvd q hq0
      refine ⟨q', ?_⟩
      have hZne : Z3_var ≠ 0 := MvPolynomial.X_ne_zero 1
      apply mul_left_cancel₀ hZne
      calc Z3_var * (p₁ - p₂) = h3_poly * (Z3_var * q') := hq
        _ = Z3_var * (h3_poly * q') := by ring
    have hwr := (isWeaklyRegular_singleton_iff (mkR3 Z3_var)).mpr hZ3_reg
    have hZ3_P3 : mkR3 Z3_var ∈ P3 := by
      change emb3 Z3_var ∈ Q; rwa [hemb3_Z]
    have hreg := hwr.isRegular_of_isLocalization_of_mem LP3 P3 (by
      intro r hr; simp only [List.mem_singleton] at hr; rwa [hr])
    exact isCohenMacaulayLocalRing_of_isRegular_of_dim_le _ hreg (by simpa using hdimLP3_1)
  · have : Qw.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQw
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal Qw
    have hg0 : g ≠ 0 := fun h0 => hQw (by rw [hg, h0, Ideal.span_singleton_eq_bot])
    let K := A1_poly ⧸ Qw
    let : Field K := Ideal.Quotient.field Qw
    let α : K := Ideal.Quotient.mk Qw Polynomial.X
    have hα_ne : α ≠ 0 := by
      intro h0
      have hX : Polynomial.X ∈ Qw := Ideal.Quotient.eq_zero_iff_mem.mp h0
      apply hw
      change emb3 W3_var ∈ Q at hX
      rwa [hemb3_W] at hX
    let redK : S3_poly →+* MvPolynomial (Fin 2) K := MvPolynomial.map (Ideal.Quotient.mk Qw)
    have hker_redK : RingHom.ker redK = Ideal.span ({MvPolynomial.C g} : Set S3_poly) := by
      ext p
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      constructor
      · intro hp
        have hcoeff : ∀ e : Fin 2 →₀ ℕ, g ∣ p.coeff e := by
          intro e
          have h0 : Ideal.Quotient.mk Qw (p.coeff e) = 0 := by
            have := congrArg (MvPolynomial.coeff e) hp
            simpa [redK, MvPolynomial.coeff_map] using this
          have hm : p.coeff e ∈ Qw := Ideal.Quotient.eq_zero_iff_mem.mp h0
          rwa [hg, Ideal.mem_span_singleton] at hm
        refine ⟨∑ e ∈ p.support, MvPolynomial.monomial e (Classical.choose (hcoeff e)), ?_⟩
        conv_lhs => rw [p.as_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.C_mul_monomial, ← Classical.choose_spec (hcoeff e)]
      · rintro ⟨q, rfl⟩
        rw [map_mul, MvPolynomial.map_C]
        have hg0' : Ideal.Quotient.mk Qw g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hg ▸ Ideal.subset_span rfl)
        rw [hg0', map_zero, zero_mul]
    have hh3_bar_ne : redK h3_poly ≠ 0 := by
      intro h0
      have hcoeff : MvPolynomial.coeff (Finsupp.single 0 2 + Finsupp.single 1 3) (redK h3_poly) = 0 := by
        rw [h0]; simp
      have hne : (Finsupp.single 0 3 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 + Finsupp.single 1 3 := fun h => by
        have := congrArg (fun f => f 1) h; simp at this
      have hsub : redK h3_poly = MvPolynomial.C (α ^ 2) * (MvPolynomial.X 0) ^ 3 -
          (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 3 := by
        simp [redK, h3_poly, W3_var, Y3_var, Z3_var, α, map_sub, map_mul, map_pow]
      rw [hsub, MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hcoeff
      simp [hne] at hcoeff
    have hCg_reg : IsSMulRegular R3_quot (mkR3 (MvPolynomial.C g)) := by
      intro r₁ r₂ hr
      obtain ⟨p₁, rfl⟩ := mkR3_surjective r₁
      obtain ⟨p₂, rfl⟩ := mkR3_surjective r₂
      rw [← sub_eq_zero, ← map_sub, mkR3_eq_zero_iff]
      have hmem : MvPolynomial.C g * (p₁ - p₂) ∈ I3_ideal := by
        rw [← mkR3_eq_zero_iff, map_mul, map_sub, mul_sub, sub_eq_zero]; exact hr
      rw [I3_ideal, Ideal.mem_span_singleton] at hmem ⊢
      rcases hmem with ⟨q, hq⟩
      have hred := congrArg redK hq
      have hCg0 : redK (MvPolynomial.C g) = 0 := by
        rw [← RingHom.mem_ker, hker_redK]; exact Ideal.subset_span rfl
      rw [map_mul, map_mul, hCg0, zero_mul] at hred
      have hq0 : redK q = 0 := (mul_eq_zero.mp hred.symm).resolve_left hh3_bar_ne
      have hqmem : q ∈ Ideal.span ({MvPolynomial.C g} : Set S3_poly) := by rwa [← hker_redK]
      rcases Ideal.mem_span_singleton.mp hqmem with ⟨q', rfl⟩
      refine ⟨q', ?_⟩
      have hCg_ne : (MvPolynomial.C g : S3_poly) ≠ 0 := fun h =>
        hg0 (MvPolynomial.C_injective (σ := Fin 2) (R := A1_poly) (h.trans (map_zero _).symm))
      apply mul_left_cancel₀ hCg_ne
      calc MvPolynomial.C g * (p₁ - p₂) = h3_poly * (MvPolynomial.C g * q') := hq
        _ = MvPolynomial.C g * (h3_poly * q') := by ring
    have hZ3_mod_Cg : IsSMulRegular (R3_quot ⧸ Ideal.span ({mkR3 (MvPolynomial.C g)} : Set R3_quot))
        (mkR3 Z3_var) := by
      intro q₁ q₂ hq
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      obtain ⟨p₁, rfl⟩ := mkR3_surjective r₁
      obtain ⟨p₂, rfl⟩ := mkR3_surjective r₂
      have hmem_iff : ∀ p : S3_poly,
          Ideal.Quotient.mk (Ideal.span ({mkR3 (MvPolynomial.C g)} : Set R3_quot))
            (mkR3 p) = 0 ↔
            redK p ∈ Ideal.span ({redK h3_poly} : Set (MvPolynomial (Fin 2) K)) := by
        intro p
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨u, hu⟩
          obtain ⟨u0, rfl⟩ := mkR3_surjective u
          have hsub : p - MvPolynomial.C g * u0 ∈ I3_ideal := by
            rw [← mkR3_eq_zero_iff, map_sub, map_mul, hu, sub_self]
          rcases Ideal.mem_span_singleton.mp hsub with ⟨v, hv⟩
          refine ⟨redK v, ?_⟩
          have hCg0 : redK (MvPolynomial.C g) = 0 := by
            rw [← RingHom.mem_ker, hker_redK]; exact Ideal.subset_span rfl
          have h1 := congrArg redK hv
          simpa [map_sub, map_mul, hCg0] using h1
        · rintro ⟨v, hv⟩
          have hsurj : Function.Surjective redK := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
          obtain ⟨v0, rfl⟩ := hsurj v
          have hker : p - h3_poly * v0 ∈ RingHom.ker redK := by
            rw [RingHom.mem_ker, map_sub, map_mul, hv, sub_self]
          rw [hker_redK, Ideal.mem_span_singleton] at hker
          rcases hker with ⟨u0, hu0⟩
          refine ⟨mkR3 u0, ?_⟩
          have hh30 : mkR3 h3_poly = 0 :=
            mkR3_eq_zero_iff.mpr (show h3_poly ∈ I3_ideal from Ideal.subset_span rfl)
          have h1 := congrArg mkR3 hu0
          simp only [map_sub, map_mul, hh30, zero_mul, sub_zero] at h1
          exact h1
      rw [← sub_eq_zero, ← map_sub, ← map_sub, hmem_iff]
      have hmem : redK (Z3_var * (p₁ - p₂)) ∈ Ideal.span ({redK h3_poly} : Set (MvPolynomial (Fin 2) K)) := by
        rw [← hmem_iff]
        change Ideal.Quotient.mk _ (mkR3 Z3_var * (mkR3 p₁ - mkR3 p₂)) = 0
        rw [mul_sub, map_sub, sub_eq_zero]; exact hq
      rw [map_mul] at hmem
      rw [Ideal.mem_span_singleton] at hmem ⊢
      rcases hmem with ⟨q, hq⟩
      let evZ0 := MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, (0 : MvPolynomial (Fin 2) K)]
      have hev := congrArg evZ0 hq
      have hZbar : redK Z3_var = MvPolynomial.X 1 := MvPolynomial.map_X _ _
      have hZ0 : evZ0 (redK Z3_var) = 0 := by rw [hZbar]; exact MvPolynomial.eval₂Hom_X' _ _ 1
      have hh3bar : redK h3_poly = MvPolynomial.C (α ^ 2) * (MvPolynomial.X 0) ^ 3 -
          (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 3 := by
        simp [redK, h3_poly, W3_var, Y3_var, Z3_var, α, map_sub, map_mul, map_pow]
      have hh30 : evZ0 (redK h3_poly) = MvPolynomial.C (α ^ 2) * (MvPolynomial.X 0) ^ 3 := by
        rw [hh3bar, map_sub, map_mul, map_mul]
        have hC0 : evZ0 (MvPolynomial.C (α ^ 2)) = MvPolynomial.C (α ^ 2) := MvPolynomial.eval₂Hom_C _ _ _
        have hX0 : evZ0 (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.eval₂Hom_X' _ _ 0
        have hX1 : evZ0 (MvPolynomial.X 1) = 0 := MvPolynomial.eval₂Hom_X' _ _ 1
        rw [hC0]; simp only [map_pow, hX0, hX1]; ring
      rw [map_mul, map_mul, hZ0, zero_mul, hh30] at hev
      have hne0 : MvPolynomial.C (α ^ 2) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 3 ≠ 0 := by
        have hCne : (MvPolynomial.C (α ^ 2) : MvPolynomial (Fin 2) K) ≠ 0 := fun h =>
          pow_ne_zero 2 hα_ne (MvPolynomial.C_injective (σ := Fin 2) (R := K) (h.trans (map_zero _).symm))
        exact mul_ne_zero hCne (pow_ne_zero 3 (MvPolynomial.X_ne_zero 0))
      have hq0 : evZ0 q = 0 := (mul_eq_zero.mp hev.symm).resolve_left hne0
      obtain ⟨q', rfl⟩ := mvPoly_evalZ0_dvd q hq0
      refine ⟨q', ?_⟩
      apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := K) (1 : Fin 2))
      rw [← hZbar]
      calc redK Z3_var * redK (p₁ - p₂) = redK h3_poly * (MvPolynomial.X 1 * q') := hq
        _ = redK Z3_var * (redK h3_poly * q') := by rw [hZbar]; ring
    have hwr := (isWeaklyRegular_pair_iff (mkR3 (MvPolynomial.C g)) (mkR3 Z3_var)).mpr
      ⟨hCg_reg, (isSMulRegular_quotSMulTop_iff _ _).mpr hZ3_mod_Cg⟩
    have hreg := hwr.isRegular_of_isLocalization_of_mem LP3 P3 (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · change MvPolynomial.C g ∈ Q3
        exact (show g ∈ Qw from hg ▸ Ideal.subset_span rfl)
      · change emb3 Z3_var ∈ Q; rwa [hemb3_Z])
    exact isCohenMacaulayLocalRing_of_isRegular_of_dim_le _ hreg (by simpa using hdimLP3)

lemma isCohenMacaulayLocalRing_case_x_mem_z_mem_w_notMem (P : Ideal R_aff) [P.IsPrime]
    (hx : xVar ∈ P.comap (Ideal.Quotient.mk I0))
    (hz : zVar ∈ P.comap (Ideal.Quotient.mk I0))
    (hw : wVar ∉ P.comap (Ideal.Quotient.mk I0)) :
    IsCohenMacaulayLocalRing (Localization.AtPrime P) := by
  have : (P.comap fromR3_aff).IsPrime := Ideal.IsPrime.comap fromR3_aff
  exact isCohenMacaulayLocalRing_case_x_mem_z_mem_w_notMem_gen P hx hz hw
    (Localization.AtPrime (P.comap fromR3_aff))

lemma isCohenMacaulayRing_R_aff : IsCohenMacaulayRing R_aff := by
  refine ⟨inferInstance, fun P hP => ?_⟩
  let Q : Ideal S4 := P.comap (Ideal.Quotient.mk I0)
  have : Q.IsPrime := Ideal.IsPrime.comap _
  have hI0Q : I0 ≤ Q := fun h hh => by
    change Ideal.Quotient.mk I0 h ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hh]; exact P.zero_mem
  by_cases hx : xVar ∈ Q
  · by_cases hz : zVar ∈ Q
    · by_cases hw : wVar ∈ Q
      · -- Case 5: x, y, z, w ∈ Q -> Q = m0, P = mAff
        have hy : yVar ∈ Q := yVar_mem_of_xVar_mem hI0Q hx
        have hm0Q : m0 ≤ Q := by
          rw [m0_eq_span, Ideal.span_le]
          intro v hv
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> assumption
        have hQm0 : Q = m0 := (m0_isMaximal.eq_of_le ‹Q.IsPrime›.ne_top hm0Q).symm
        have hPmAff : P = mAff := by
          ext r
          obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective r
          change h ∈ Q ↔ h ∈ Ideal.comap (Ideal.Quotient.mk I0) mAff
          rw [hQm0, mAff_comap_eq_m0]
        subst hPmAff
        exact isCohenMacaulayLocalRing_at_mAff
      · exact isCohenMacaulayLocalRing_case_x_mem_z_mem_w_notMem P hx hz hw
    · exact isCohenMacaulayLocalRing_case_x_mem_w_mem_z_notMem P hx hz
  · exact isCohenMacaulayLocalRing_case_x_notMem P hx

end OMA.P_mo_419314

theorem OMA.solution : type_of% @OMA.S_mo_419314.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨Localization.AtPrime OMA.P_mo_419314.mAff, inferInstance,
      Ideal.map (algebraMap OMA.P_mo_419314.R_aff (Localization.AtPrime OMA.P_mo_419314.mAff))
        OMA.P_mo_419314.pAff,
      OMA.P_mo_419314.isCohenMacaulayLocalRing_at_mAff, ?_⟩
    exact OMA.P_mo_419314.local_part_quot_not_cm_and_ass
      (Localization.AtPrime OMA.P_mo_419314.mAff)
  · exact ⟨ℚ, inferInstance, 4, OMA.P_mo_419314.I0, OMA.P_mo_419314.pAff,
      OMA.P_mo_419314.isCohenMacaulayRing_R_aff,
      OMA.P_mo_419314.pAff_mem_associatedPrimes,
      OMA.P_mo_419314.not_isCohenMacaulayRing_quotAff⟩
