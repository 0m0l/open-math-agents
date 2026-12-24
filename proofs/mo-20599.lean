import OMAStatements.S_mo_20599

open OMA.S_mo_20599

namespace MO20599Proof

/-! ## Section 1: Regular Rings, Hypersurface Criterion, and Flat Local Cotangent Injection -/

section RegularHypersurface

lemma isRegularRing_of_isLocalization {R : Type*} [CommRing R] [IsRegularRing R]
    (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsRegularRing S := by
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  rw [isRegularRing_iff]
  intro q hq
  let p : Ideal R := q.under R
  have : p.IsPrime := Ideal.IsPrime.under R q
  have : IsLocalization.AtPrime (Localization.AtPrime q) p :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime q) q
  have : IsRegularLocalRing (Localization.AtPrime p) := IsRegularRing.isRegularLocalRing_localization p
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (Localization.AtPrime q)).toRingEquiv

lemma algebraMap_mem_nonZeroDivisors {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] {f : R}
    (hf : f ∈ nonZeroDivisors R) : algebraMap R S f ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  obtain ⟨⟨a, s⟩, hax⟩ := IsLocalization.surj M x
  have h0 : algebraMap R S (a * f) = 0 := by
    rw [map_mul, ← hax, mul_assoc, mul_comm (algebraMap R S s.1), ← mul_assoc, hx, zero_mul]
  obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff M S _).mp h0
  have hua : u.1 * a = 0 := (mem_nonZeroDivisors_iff_right.mp hf) (u.1 * a) (by
    rw [mul_assoc]; exact hu)
  have ha0 : algebraMap R S a = 0 := by
    have hu_unit : IsUnit (algebraMap R S u.1) := IsLocalization.map_units S u
    have h1 : algebraMap R S u.1 * algebraMap R S a = 0 := by rw [← map_mul, hua, map_zero]
    exact hu_unit.mul_right_eq_zero.mp h1
  have hs_unit : IsUnit (algebraMap R S s.1) := IsLocalization.map_units S s
  exact hs_unit.mul_left_eq_zero.mp (hax.trans ha0)

/-- Localization commutes with quotients: for `I ≤ Q` with `Q` prime in `R`,
`(R ⧸ I)_{Q / I} ≃+* R_Q ⧸ I R_Q`. -/
noncomputable def quotientLocalizationRingEquiv {R : Type*} [CommRing R]
    (I Q : Ideal R) [Q.IsPrime] (hIQ : I ≤ Q)
    (Q' : Ideal (R ⧸ I)) [Q'.IsPrime] (hQ' : Q' = Q.map (Ideal.Quotient.mk I)) :
    Localization.AtPrime Q' ≃+*
      (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q))) := by
  subst hQ'
  let Q' : Ideal (R ⧸ I) := Q.map (Ideal.Quotient.mk I)
  let I_Q : Ideal (Localization.AtPrime Q) := I.map (algebraMap R (Localization.AtPrime Q))
  have hcomap_Q' : Q'.comap (Ideal.Quotient.mk I) = Q := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hIQ]
  have hQ'_mem : ∀ r : R, Ideal.Quotient.mk I r ∈ Q' ↔ r ∈ Q := by
    intro r
    change r ∈ Q'.comap (Ideal.Quotient.mk I) ↔ r ∈ Q
    rw [hcomap_Q']
  let qMap : (R ⧸ I) →+* (Localization.AtPrime Q ⧸ I_Q) :=
    Ideal.quotientMap I_Q (algebraMap R (Localization.AtPrime Q)) Ideal.le_comap_map
  have hqMap_unit : ∀ u : Q'.primeCompl, IsUnit (qMap u.1) := by
    rintro ⟨u, hu⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hrQ : r ∉ Q := fun h => hu ((hQ'_mem r).mpr h)
    have hru : IsUnit (algebraMap R (Localization.AtPrime Q) r) :=
      IsLocalization.map_units (Localization.AtPrime Q) (⟨r, hrQ⟩ : Q.primeCompl)
    have : qMap (Ideal.Quotient.mk I r) =
        Ideal.Quotient.mk I_Q (algebraMap R (Localization.AtPrime Q) r) := rfl
    rw [this]
    exact hru.map (Ideal.Quotient.mk I_Q)
  let fwd : Localization.AtPrime Q' →+* (Localization.AtPrime Q ⧸ I_Q) :=
    IsLocalization.lift hqMap_unit
  let rToLocQ' : R →+* Localization.AtPrime Q' :=
    (algebraMap (R ⧸ I) (Localization.AtPrime Q')).comp (Ideal.Quotient.mk I)
  have hrToLocQ'_unit : ∀ u : Q.primeCompl, IsUnit (rToLocQ' u.1) := by
    rintro ⟨r, hr⟩
    have hr' : Ideal.Quotient.mk I r ∉ Q' := fun h => hr ((hQ'_mem r).mp h)
    exact IsLocalization.map_units (Localization.AtPrime Q')
      (⟨Ideal.Quotient.mk I r, hr'⟩ : Q'.primeCompl)
  let locToLocQ' : Localization.AtPrime Q →+* Localization.AtPrime Q' :=
    IsLocalization.lift hrToLocQ'_unit
  have hker : I_Q ≤ RingHom.ker locToLocQ' := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change locToLocQ' (algebraMap R (Localization.AtPrime Q) x) = 0
    rw [IsLocalization.lift_eq]
    change algebraMap (R ⧸ I) (Localization.AtPrime Q') (Ideal.Quotient.mk I x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let bwd : (Localization.AtPrime Q ⧸ I_Q) →+* Localization.AtPrime Q' :=
    Ideal.Quotient.lift I_Q locToLocQ' (fun x hx => RingHom.mem_ker.mp (hker hx))
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext Q.primeCompl
    ext r
    change fwd (bwd (Ideal.Quotient.mk I_Q (algebraMap R (Localization.AtPrime Q) r))) =
      Ideal.Quotient.mk I_Q (algebraMap R (Localization.AtPrime Q) r)
    have hb : bwd (Ideal.Quotient.mk I_Q (algebraMap R (Localization.AtPrime Q) r)) =
        algebraMap (R ⧸ I) (Localization.AtPrime Q') (Ideal.Quotient.mk I r) := by
      dsimp only [bwd]
      rw [Ideal.Quotient.lift_mk]
      exact IsLocalization.lift_eq hrToLocQ'_unit r
    rw [hb]
    exact IsLocalization.lift_eq hqMap_unit (Ideal.Quotient.mk I r)
  · apply IsLocalization.ringHom_ext Q'.primeCompl
    ext r
    change bwd (fwd (algebraMap (R ⧸ I) (Localization.AtPrime Q') (Ideal.Quotient.mk I r))) =
      algebraMap (R ⧸ I) (Localization.AtPrime Q') (Ideal.Quotient.mk I r)
    have hf : fwd (algebraMap (R ⧸ I) (Localization.AtPrime Q') (Ideal.Quotient.mk I r)) =
        Ideal.Quotient.mk I_Q (algebraMap R (Localization.AtPrime Q) r) :=
      IsLocalization.lift_eq hqMap_unit (Ideal.Quotient.mk I r)
    rw [hf]
    dsimp only [bwd]
    rw [Ideal.Quotient.lift_mk]
    exact IsLocalization.lift_eq hrToLocQ'_unit r

lemma exists_nat_ringKrullDim_of_isLocalRing_isNoetherian (R : Type*) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] :
    ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
  have hne_bot : ringKrullDim R ≠ ⊥ := Order.bot_lt_krullDim.ne'
  have hle : ringKrullDim R ≤ ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal R
  cases h : ringKrullDim R with
  | bot => exact absurd h hne_bot
  | coe x =>
    cases x with
    | top =>
      rw [h] at hle
      exact absurd (WithBot.coe_le_coe.mp hle) (by simp)
    | coe d => exact ⟨d, rfl⟩

/-- Hypersurface regularity criterion: for a regular local ring `L` and a non-zerodivisor
`x ∈ maximalIdeal L`, `L ⧸ (x)` is a regular local ring iff `x ∉ (maximalIdeal L) ^ 2`. -/
theorem isRegularLocalRing_quotient_span_singleton_iff {L : Type*} [CommRing L]
    [IsRegularLocalRing L] {x : L} (hx_nzd : x ∈ nonZeroDivisors L)
    (hx_mem : x ∈ IsLocalRing.maximalIdeal L) :
    IsRegularLocalRing (L ⧸ Ideal.span {x}) ↔ x ∉ (IsLocalRing.maximalIdeal L) ^ 2 := by
  let I : Ideal L := Ideal.span {x}
  let B := L ⧸ I
  let mk : L →+* B := Ideal.Quotient.mk I
  have hI_le : I ≤ IsLocalRing.maximalIdeal L := (Ideal.span_singleton_le_iff_mem _).mpr hx_mem
  have hI_ne : I ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal L).ne_top (top_le_iff.mp (h ▸ hI_le))
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  have : IsLocalRing B := IsLocalRing.of_surjective' mk Ideal.Quotient.mk_surjective
  have : IsLocalHom mk := IsLocalHom.of_surjective mk Ideal.Quotient.mk_surjective
  have : IsNoetherianRing B := Ideal.Quotient.isNoetherianRing I
  -- Krull dimension of B is d - 1 where d = finrank (CotangentSpace L) ≥ 1
  let d : ℕ := Module.finrank (IsLocalRing.ResidueField L) (IsLocalRing.CotangentSpace L)
  have hdimL : ringKrullDim L = (d : WithBot ℕ∞) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace L).mp inferInstance).symm
  have hx_ne : x ≠ 0 := by
    intro h0
    have := (mem_nonZeroDivisors_iff.mp hx_nzd).2 1 (by simp [h0])
    exact one_ne_zero this
  have hnotFieldL : ¬ IsField L := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    intro hbot
    exact hx_ne (by simpa [hbot] using hx_mem)
  have hd_pos : 1 ≤ d := by
    have hd0 : d ≠ 0 := by
      dsimp only [d]
      rw [ne_eq, IsLocalRing.finrank_cotangentSpace_eq_zero_iff]
      exact hnotFieldL
    omega
  have hdim_succ : ringKrullDim B + 1 = ringKrullDim L :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hx_nzd hx_mem
  obtain ⟨dB, hdB⟩ := exists_nat_ringKrullDim_of_isLocalRing_isNoetherian B
  have hdB_eq : dB = d - 1 := by
    rw [hdB, hdimL] at hdim_succ
    have hcast : ((dB + 1 : ℕ) : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
      simpa using hdim_succ
    have : dB + 1 = d := Nat.cast_injective (WithBot.coe_injective hcast)
    omega
  -- Compare CotangentSpace L and CotangentSpace B via Ideal.mapCotangent
  have hcomap_max : (IsLocalRing.maximalIdeal B).comap (algebraMap L B) =
      RingHom.ker (algebraMap L B) ⊔ IsLocalRing.maximalIdeal L := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, sup_eq_right.mpr hI_le]
    ext y
    change mk y ∈ IsLocalRing.maximalIdeal B ↔ y ∈ IsLocalRing.maximalIdeal L
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff mk]
  let φL : IsLocalRing.CotangentSpace L →ₗ[L] IsLocalRing.CotangentSpace B :=
    Ideal.mapCotangent (IsLocalRing.maximalIdeal L) (IsLocalRing.maximalIdeal B)
      (Algebra.ofId L B) (le_of_le_of_eq le_sup_right hcomap_max.symm)
  have hφL_surj : Function.Surjective φL :=
    Ideal.mapCotangent_surjective_of_comap_eq Ideal.Quotient.mk_surjective hcomap_max
  have hφL_ker : LinearMap.ker φL =
      (Submodule.comap (IsLocalRing.maximalIdeal L).subtype
        (RingHom.ker (algebraMap L B) ⊓ IsLocalRing.maximalIdeal L)).map
        (IsLocalRing.maximalIdeal L).toCotangent :=
    Ideal.mapCotangent_ker_of_surjective Ideal.Quotient.mk_surjective hcomap_max
  -- Residue field isomorphism ResidueField L ≃+* ResidueField B
  let eResHom : IsLocalRing.ResidueField L →+* IsLocalRing.ResidueField B :=
    IsLocalRing.ResidueField.map mk
  have heRes_surj : Function.Surjective eResHom := by
    intro y
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨IsLocalRing.residue L l, IsLocalRing.ResidueField.map_residue mk l⟩
  let eRes : IsLocalRing.ResidueField L ≃+* IsLocalRing.ResidueField B :=
    RingEquiv.ofBijective eResHom ⟨RingHom.injective eResHom, heRes_surj⟩
  -- Semilinear map φ : CotangentSpace L →ₛₗ[eRes.toRingHom] CotangentSpace B
  let φ : IsLocalRing.CotangentSpace L →ₛₗ[eRes.toRingHom] IsLocalRing.CotangentSpace B :=
    { toFun := φL
      map_add' := φL.map_add
      map_smul' := fun r v => by
        obtain ⟨l, rfl⟩ := IsLocalRing.residue_surjective r
        have h1 : IsLocalRing.residue L l • v = l • v := rfl
        have h2 : eRes.toRingHom (IsLocalRing.residue L l) = IsLocalRing.residue B (mk l) :=
          IsLocalRing.ResidueField.map_residue mk l
        rw [h1, φL.map_smul, h2]
        rfl }
  -- Kernel of φ as a ResidueField L-submodule is span {toCotangent ⟨x, hx_mem⟩}
  let v₀ : IsLocalRing.CotangentSpace L := (IsLocalRing.maximalIdeal L).toCotangent ⟨x, hx_mem⟩
  have hker_eq : LinearMap.ker φ = Submodule.span (IsLocalRing.ResidueField L) {v₀} := by
    ext u
    change u ∈ LinearMap.ker φL ↔ u ∈ Submodule.span (IsLocalRing.ResidueField L) {v₀}
    rw [hφL_ker, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, inf_eq_left.mpr hI_le,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨y, hyM⟩, hyI, rfl⟩
      have hyI' : y ∈ Ideal.span {x} := hyI
      rw [Ideal.mem_span_singleton] at hyI'
      obtain ⟨r, rfl⟩ := hyI'
      refine ⟨IsLocalRing.residue L r, ?_⟩
      change r • v₀ = (IsLocalRing.maximalIdeal L).toCotangent ⟨x * r, hyM⟩
      rw [← LinearMap.map_smul]
      congr 1
      ext
      simp [mul_comm]
    · rintro ⟨c, rfl⟩
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      have hrxM : r * x ∈ IsLocalRing.maximalIdeal L :=
        (IsLocalRing.maximalIdeal L).mul_mem_left r hx_mem
      have hrxI : r * x ∈ I := Ideal.mul_mem_left I r (Ideal.subset_span (Set.mem_singleton x))
      refine ⟨⟨r * x, hrxM⟩, hrxI, ?_⟩
      change (IsLocalRing.maximalIdeal L).toCotangent ⟨r * x, hrxM⟩ = r • v₀
      rw [← LinearMap.map_smul]
      congr 1
  -- Induced semilinear equivalence (CotangentSpace L ⧸ ker φ) ≃ₛₗ[eRes.toRingHom] CotangentSpace B
  let Q := IsLocalRing.CotangentSpace L ⧸ LinearMap.ker φ
  let φBar : Q →ₛₗ[eRes.toRingHom] IsLocalRing.CotangentSpace B :=
    Submodule.liftQ (LinearMap.ker φ) φ le_rfl
  have hφBar_bij : Function.Bijective φBar := by
    constructor
    · rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
    · intro y
      obtain ⟨u, rfl⟩ := hφL_surj y
      exact ⟨Submodule.Quotient.mk u, rfl⟩
  have : RingHomInvPair eRes.toRingHom eRes.symm.toRingHom :=
    ⟨RingHom.ext eRes.symm_apply_apply, RingHom.ext eRes.apply_symm_apply⟩
  have : RingHomInvPair eRes.symm.toRingHom eRes.toRingHom :=
    ⟨RingHom.ext eRes.apply_symm_apply, RingHom.ext eRes.symm_apply_apply⟩
  let eQ : Q ≃ₛₗ[eRes.toRingHom] IsLocalRing.CotangentSpace B :=
    LinearEquiv.ofBijective φBar hφBar_bij
  -- Transport basis to compare finranks
  have hfinrank_B : Module.finrank (IsLocalRing.ResidueField B) (IsLocalRing.CotangentSpace B) =
      Module.finrank (IsLocalRing.ResidueField L) Q := by
    have : FiniteDimensional (IsLocalRing.ResidueField L) Q := inferInstance
    let bQ := Module.finBasis (IsLocalRing.ResidueField L) Q
    have hli : LinearIndependent (IsLocalRing.ResidueField B) (eQ ∘ bQ) := by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      have h1 : eQ (∑ j ∈ s, eRes.symm (g j) • bQ j) = 0 := by
        rw [map_sum]
        convert hsum using 2 with j _
        rw [map_smulₛₗ eQ]
        congr 1
        exact eRes.apply_symm_apply (g j)
      have h2 : ∑ j ∈ s, eRes.symm (g j) • bQ j = 0 := eQ.injective (h1.trans (map_zero eQ).symm)
      have h3 : eRes.symm (g i) = 0 :=
        (linearIndependent_iff'.mp bQ.linearIndependent) s (fun j => eRes.symm (g j)) h2 i hi
      exact eRes.symm.injective (h3.trans (map_zero eRes.symm).symm)
    have hsp : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField B) (Set.range (eQ ∘ bQ)) := by
      intro y _
      have hx : eQ.symm y ∈ Submodule.span (IsLocalRing.ResidueField L) (Set.range bQ) := by
        rw [bQ.span_eq]; trivial
      rw [← eQ.apply_symm_apply y]
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by
          rw [map_smulₛₗ eQ]
          exact Submodule.smul_mem _ (eRes.toRingHom c) ha) hx
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    let bB := Module.Basis.mk hli hsp
    rw [Module.finrank_eq_card_basis bB, Fintype.card_fin]
  have hrank_null : Module.finrank (IsLocalRing.ResidueField L) Q +
      Module.finrank (IsLocalRing.ResidueField L) (LinearMap.ker φ) = d :=
    Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
  have hker_fin : Module.finrank (IsLocalRing.ResidueField L) (LinearMap.ker φ) =
      Module.finrank (IsLocalRing.ResidueField L) (Submodule.span (IsLocalRing.ResidueField L) {v₀}) :=
    congrArg (fun (S : Submodule (IsLocalRing.ResidueField L) (IsLocalRing.CotangentSpace L)) =>
      Module.finrank (IsLocalRing.ResidueField L) S) hker_eq
  rw [hker_fin] at hrank_null
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hdB, hdB_eq, hfinrank_B]
  have hcast_iff : (Module.finrank (IsLocalRing.ResidueField L) Q : WithBot ℕ∞) =
      ((d - 1 : ℕ) : WithBot ℕ∞) ↔
      Module.finrank (IsLocalRing.ResidueField L) Q = d - 1 :=
    ⟨fun h => Nat.cast_injective (WithBot.coe_injective h), fun h => by rw [h]⟩
  rw [hcast_iff]
  have hv₀_zero : v₀ = 0 ↔ x ∈ (IsLocalRing.maximalIdeal L) ^ 2 := by
    change (IsLocalRing.maximalIdeal L).toCotangent ⟨x, hx_mem⟩ = 0 ↔ _
    rw [Ideal.toCotangent_eq_zero]
  by_cases hx2 : x ∈ (IsLocalRing.maximalIdeal L) ^ 2
  · have hker0 : Submodule.span (IsLocalRing.ResidueField L) {v₀} = ⊥ := by
      rw [hv₀_zero.mpr hx2, Submodule.span_zero_singleton]
    rw [hker0, finrank_bot, add_zero] at hrank_null
    constructor
    · intro h; omega
    · intro h; exact absurd hx2 h
  · have hv₀_ne : v₀ ≠ 0 := fun h => hx2 (hv₀_zero.mp h)
    have hker1 : Module.finrank (IsLocalRing.ResidueField L)
        (Submodule.span (IsLocalRing.ResidueField L) {v₀}) = 1 :=
      finrank_span_singleton hv₀_ne
    rw [hker1] at hrank_null
    constructor
    · intro _; exact hx2
    · intro _; omega

/-- Global hypersurface regularity criterion for a non-zerodivisor `f` in a regular ring `R`. -/
theorem isRegularRing_quotient_span_singleton_iff {R : Type*} [CommRing R] [IsRegularRing R]
    {f : R} (hf_nzd : f ∈ nonZeroDivisors R) :
    IsRegularRing (R ⧸ Ideal.span {f}) ↔
      ∀ (Q : Ideal R) [Q.IsPrime], f ∈ Q →
        algebraMap R (Localization.AtPrime Q) f ∉
          (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
  let I : Ideal R := Ideal.span {f}
  have : IsNoetherianRing (R ⧸ I) := Ideal.Quotient.isNoetherianRing I
  rw [isRegularRing_iff]
  constructor
  · intro hreg Q hQ hfQ
    have hIQ : I ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr hfQ
    let Q' : Ideal (R ⧸ I) := Q.map (Ideal.Quotient.mk I)
    have : Q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rwa [Ideal.mk_ker])
    have : IsRegularLocalRing (Localization.AtPrime Q') := hreg Q'
    have : IsRegularLocalRing (Localization.AtPrime Q) :=
      IsRegularRing.isRegularLocalRing_localization Q
    let e := quotientLocalizationRingEquiv I Q hIQ Q' rfl
    have hreg_quot : IsRegularLocalRing
        (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q))) :=
      IsRegularLocalRing.of_ringEquiv e
    have hI_map : I.map (algebraMap R (Localization.AtPrime Q)) =
        Ideal.span {algebraMap R (Localization.AtPrime Q) f} := by
      simp [I, Ideal.map_span]
    have hreg_span : IsRegularLocalRing
        (Localization.AtPrime Q ⧸ Ideal.span {algebraMap R (Localization.AtPrime Q) f}) :=
      IsRegularLocalRing.of_ringEquiv
        (Ideal.quotientEquivAlgOfEq (Localization.AtPrime Q) hI_map).toRingEquiv
    have hfQ_nzd : algebraMap R (Localization.AtPrime Q) f ∈
        nonZeroDivisors (Localization.AtPrime Q) :=
      algebraMap_mem_nonZeroDivisors (R := R) Q.primeCompl (Localization.AtPrime Q) hf_nzd
    have hfQ_mem : algebraMap R (Localization.AtPrime Q) f ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hfQ
    exact (isRegularLocalRing_quotient_span_singleton_iff hfQ_nzd hfQ_mem).mp hreg_span
  · intro hcond Q' hQ'
    let Q : Ideal R := Q'.comap (Ideal.Quotient.mk I)
    have : Q.IsPrime := Ideal.IsPrime.comap (Ideal.Quotient.mk I)
    have hIQ : I ≤ Q := by
      rw [← Ideal.mk_ker (I := I)]
      exact Ideal.ker_le_comap _
    have hfQ : f ∈ Q := hIQ (Ideal.subset_span (Set.mem_singleton f))
    have hQ'_eq : Q.map (Ideal.Quotient.mk I) = Q' :=
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q'
    have : IsRegularLocalRing (Localization.AtPrime Q) :=
      IsRegularRing.isRegularLocalRing_localization Q
    have hfQ_nzd : algebraMap R (Localization.AtPrime Q) f ∈
        nonZeroDivisors (Localization.AtPrime Q) :=
      algebraMap_mem_nonZeroDivisors (R := R) Q.primeCompl (Localization.AtPrime Q) hf_nzd
    have hfQ_mem : algebraMap R (Localization.AtPrime Q) f ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hfQ
    have hreg_span : IsRegularLocalRing
        (Localization.AtPrime Q ⧸ Ideal.span {algebraMap R (Localization.AtPrime Q) f}) :=
      (isRegularLocalRing_quotient_span_singleton_iff hfQ_nzd hfQ_mem).mpr (hcond Q hfQ)
    have hI_map : I.map (algebraMap R (Localization.AtPrime Q)) =
        Ideal.span {algebraMap R (Localization.AtPrime Q) f} := by
      simp [I, Ideal.map_span]
    have : IsRegularLocalRing
        (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q))) :=
      IsRegularLocalRing.of_ringEquiv
        (Ideal.quotientEquivAlgOfEq (Localization.AtPrime Q) hI_map).toRingEquiv.symm
    let e := quotientLocalizationRingEquiv I Q hIQ Q' hQ'_eq.symm
    exact IsRegularLocalRing.of_ringEquiv e.symm

/-- `MvPolynomial (Fin n) (Localization.AtPrime P)` is the localization of `MvPolynomial (Fin n) A`
at the image of `P.primeCompl` under `MvPolynomial.C`. -/
lemma isLocalization_mvPolynomial_atPrime {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime]
    (n : ℕ) :
    @IsLocalization (MvPolynomial (Fin n) A) _
      (Submonoid.map MvPolynomial.C.toMonoidHom P.primeCompl)
      (MvPolynomial (Fin n) (Localization.AtPrime P)) _
      (MvPolynomial.map (algebraMap A (Localization.AtPrime P))).toAlgebra := by
  let R := MvPolynomial (Fin n) A
  let R₁ := MvPolynomial (Fin n) (Localization.AtPrime P)
  let : Algebra R R₁ := (MvPolynomial.map (algebraMap A (Localization.AtPrime P))).toAlgebra
  let M : Submonoid R := Submonoid.map MvPolynomial.C.toMonoidHom P.primeCompl
  have halg : ∀ f : R, algebraMap R R₁ f = MvPolynomial.map (algebraMap A (Localization.AtPrime P)) f :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, s, hs, rfl⟩
    change IsUnit (MvPolynomial.map (algebraMap A (Localization.AtPrime P)) (MvPolynomial.C s))
    rw [MvPolynomial.map_C]
    exact (IsLocalization.map_units (Localization.AtPrime P) (⟨s, hs⟩ : P.primeCompl)).map MvPolynomial.C
  · intro g
    classical
    have hcoeff : ∀ d : Fin n →₀ ℕ, ∃ a : A, ∃ s : P.primeCompl,
        algebraMap A (Localization.AtPrime P) s.1 * g.coeff d =
          algebraMap A (Localization.AtPrime P) a := by
      intro d
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj P.primeCompl (g.coeff d)
      exact ⟨a, s, by rw [mul_comm]; exact h⟩
    choose a_fn s_fn hs_fn using hcoeff
    let S : P.primeCompl := ∏ d ∈ g.support, s_fn d
    let p : R := ∑ d ∈ g.support,
      MvPolynomial.monomial d
        ((∏ d' ∈ g.support.erase d, (s_fn d').1) * a_fn d)
    refine ⟨(p, ⟨MvPolynomial.C S.1, S.1, S.2, rfl⟩), ?_⟩
    dsimp only
    rw [halg, MvPolynomial.map_C]
    ext d
    rw [mul_comm, MvPolynomial.coeff_C_mul, halg, MvPolynomial.coeff_map]
    by_cases hd : d ∈ g.support
    · have hS_split : (S.1 : A) = (∏ d' ∈ g.support.erase d, (s_fn d').1) * (s_fn d).1 := by
        have hS_coe : (S.1 : A) = ∏ d' ∈ g.support, (s_fn d').1 := by simp [S]
        rw [hS_coe, mul_comm, Finset.mul_prod_erase g.support (fun d' => (s_fn d').1) hd]
      have hp_coeff : p.coeff d = (∏ d' ∈ g.support.erase d, (s_fn d').1) * a_fn d := by
        dsimp only [p]
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq' g.support d, if_pos hd]
      rw [hp_coeff, hS_split, map_mul, map_mul, mul_assoc, hs_fn d]
    · have hg0 : g.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      have hp0 : p.coeff d = 0 := by
        dsimp only [p]
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq' g.support d, if_neg hd]
      rw [hg0, hp0, mul_zero, map_zero]
  · intro f₁ f₂ hEq
    classical
    have hcoeff : ∀ d ∈ (f₁ - f₂).support, ∃ s : P.primeCompl, s.1 * (f₁ - f₂).coeff d = 0 := by
      intro d _
      have h0 : algebraMap A (Localization.AtPrime P) ((f₁ - f₂).coeff d) = 0 := by
        rw [← MvPolynomial.coeff_map, map_sub, ← halg, ← halg, hEq, sub_self, MvPolynomial.coeff_zero]
      exact (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).mp h0
    choose s_fn hs_fn using hcoeff
    let S : P.primeCompl := ∏ d ∈ (f₁ - f₂).support.attach, s_fn d.1 d.2
    refine ⟨⟨MvPolynomial.C S.1, S.1, S.2, rfl⟩, ?_⟩
    dsimp only
    rw [← sub_eq_zero, ← mul_sub]
    ext d
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero]
    by_cases hd : d ∈ (f₁ - f₂).support
    · have hS_dvd : (s_fn d hd).1 ∣ S.1 := by
        have hS_coe : S.1 = ∏ x ∈ (f₁ - f₂).support.attach, (s_fn x.1 x.2).1 := by simp [S]
        rw [hS_coe]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_attach _ ⟨d, hd⟩)
      obtain ⟨c, hc⟩ := hS_dvd
      rw [hc, mul_comm (s_fn d hd).1 c, mul_assoc, hs_fn d hd, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hd, mul_zero]

/-- Quotient of `MvPolynomial (Fin n) R` by `I.map C` is isomorphic to `MvPolynomial (Fin n) (R ⧸ I)`. -/
noncomputable def mvPolynomialQuotientMapCEquiv {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    (MvPolynomial (Fin n) R ⧸ I.map MvPolynomial.C) ≃+* MvPolynomial (Fin n) (R ⧸ I) := by
  let φ : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) (R ⧸ I) :=
    MvPolynomial.map (Ideal.Quotient.mk I)
  have hsurj : Function.Surjective φ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker φ = I.map MvPolynomial.C := by
    ext f
    rw [RingHom.mem_ker]
    constructor
    · intro hf
      rw [f.as_sum]
      refine Ideal.sum_mem _ fun d _ => ?_
      have hd : Ideal.Quotient.mk I (f.coeff d) = 0 := by
        have := congrArg (MvPolynomial.coeff d) hf
        rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
      have hmem : f.coeff d ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hd
      rw [MvPolynomial.monomial_eq, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hmem)
    · intro hf
      refine Submodule.span_induction ?_ (map_zero φ)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hf
      rintro _ ⟨r, hr, rfl⟩
      simp only [φ, MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  exact (Ideal.quotientEquivAlgOfEq R hker.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

/-- If `B ≃+* C` with `C` regular, then for any prime `q` of `B`, `Localization.AtPrime q` is
a regular local ring. Abstracting over `(B, C, q)` keeps `whnf` instant. -/
lemma isRegularLocalRing_atPrime_of_ringEquiv {B C : Type*} [CommRing B] [CommRing C]
    [IsRegularRing C] (e : B ≃+* C) (q : Ideal B) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv C e.symm
  have hRegB : IsRegularRing B := IsRegularRing.of_ringEquiv e.symm
  exact isRegularRing_iff.mp hRegB q

private lemma isRegularLocalRing_of_equiv {A B : Type*} [CommRing A] [CommRing B]
    [IsRegularLocalRing A] (f : A ≃ B)
    (hmul : ∀ x y, f (x * y) = f x * f y) (hadd : ∀ x y, f (x + y) = f x + f y) :
    IsRegularLocalRing B :=
  IsRegularLocalRing.of_ringEquiv ⟨f, hmul, hadd⟩

/-- For any local ring `L`, prime `Q₁` of `L[X_0,...,X_{n-1}]` containing `m_L[X]`, and ring
isomorphism `(L[X])_{Q₁} ≃+* S` given by `e, eInv`, the closed fiber `S ⧸ m_L S` is a regular
local ring. -/
lemma isRegularLocalRing_mvPolynomial_fiber {L : Type*} [CommRing L] [IsLocalRing L]
    (n : ℕ) (Q₁ : Ideal (MvPolynomial (Fin n) L)) [Q₁.IsPrime]
    (hQ₁ : (IsLocalRing.maximalIdeal L).map MvPolynomial.C ≤ Q₁)
    {S : Type*} [CommRing S]
    (e : Localization.AtPrime Q₁ →+* S) (eInv : S →+* Localization.AtPrime Q₁)
    (he1 : ∀ y, e (eInv y) = y) (he2 : ∀ x, eInv (e x) = x)
    (mS : Ideal S)
    (hmS : mS = ((IsLocalRing.maximalIdeal L).map MvPolynomial.C).map
      (e.comp (algebraMap (MvPolynomial (Fin n) L) (Localization.AtPrime Q₁)))) :
    IsRegularLocalRing (S ⧸ mS) := by
  let mL : Ideal (MvPolynomial (Fin n) L) := (IsLocalRing.maximalIdeal L).map MvPolynomial.C
  let Q₂ : Ideal (MvPolynomial (Fin n) L ⧸ mL) := Q₁.map (Ideal.Quotient.mk mL)
  have : Q₂.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rwa [Ideal.mk_ker])
  let eFib1 := quotientLocalizationRingEquiv mL Q₁ hQ₁ Q₂ rfl
  have : IsRegularRing (MvPolynomial (Fin n) (IsLocalRing.ResidueField L)) :=
    MvPolynomial.isRegularRing_of_isRegularRing (IsLocalRing.ResidueField L)
  let ePolyRes : (MvPolynomial (Fin n) L ⧸ mL) ≃+*
      MvPolynomial (Fin n) (IsLocalRing.ResidueField L) :=
    mvPolynomialQuotientMapCEquiv (IsLocalRing.maximalIdeal L) n
  have := isRegularLocalRing_atPrime_of_ringEquiv ePolyRes Q₂
  have : IsRegularLocalRing
      (Localization.AtPrime Q₁ ⧸ mL.map (algebraMap (MvPolynomial (Fin n) L) (Localization.AtPrime Q₁))) :=
    isRegularLocalRing_of_equiv (A := Localization.AtPrime Q₂) eFib1.toEquiv
      (fun x y => eFib1.map_mul x y) (fun x y => eFib1.map_add x y)
  let eEquiv : Localization.AtPrime Q₁ ≃+* S :=
    RingEquiv.ofRingHom e eInv (RingHom.ext he1) (RingHom.ext he2)
  have hmap_eq : mS = (mL.map (algebraMap (MvPolynomial (Fin n) L) (Localization.AtPrime Q₁))).map
      (eEquiv : Localization.AtPrime Q₁ →+* S) := by
    rw [Ideal.map_map, hmS]
    rfl
  let eFib2 := Ideal.quotientEquiv _ mS eEquiv hmap_eq
  exact isRegularLocalRing_of_equiv
    (A := Localization.AtPrime Q₁ ⧸
      mL.map (algebraMap (MvPolynomial (Fin n) L) (Localization.AtPrime Q₁)))
    eFib2.toEquiv (fun x y => eFib2.map_mul x y) (fun x y => eFib2.map_add x y)

/-- Flat local cotangent injection for any flat local homomorphism `B → C` between Noetherian local
rings with `B` regular and regular closed fiber `C ⧸ m_B C`. -/
lemma mem_maximalIdeal_sq_of_flat_local_regular_fiber
    {B C : Type*} [CommRing B] [CommRing C] [IsRegularLocalRing B] [IsLocalRing C]
    [IsNoetherianRing C] [Algebra B C]
    [IsLocalHom (algebraMap B C)] [Module.Flat B C]
    [IsRegularLocalRing (C ⧸ (IsLocalRing.maximalIdeal B).map (algebraMap B C))]
    (a : B) :
    algebraMap B C a ∈ (IsLocalRing.maximalIdeal C) ^ 2 ↔
      a ∈ (IsLocalRing.maximalIdeal B) ^ 2 := by
  let mB_C : Ideal C := (IsLocalRing.maximalIdeal B).map (algebraMap B C)
  let F := C ⧸ mB_C
  have hmB_C_le : mB_C ≤ IsLocalRing.maximalIdeal C := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change algebraMap B C x ∈ IsLocalRing.maximalIdeal C
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    rwa [isUnit_map_iff (algebraMap B C)]
  constructor
  · intro haC2
    by_contra haB2
    have haB : a ∈ IsLocalRing.maximalIdeal B := by
      by_contra hnotM
      have hu : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp hnotM
      have hloc_u : IsUnit (algebraMap B C a) := hu.map (algebraMap B C)
      exact (IsLocalRing.notMem_maximalIdeal.mpr hloc_u) (Ideal.pow_le_self (by norm_num) haC2)
    have : IsLocalHom (Ideal.Quotient.mk mB_C) := by
      refine ⟨fun x hx => ?_⟩
      by_contra hnotu
      have hxM : x ∈ IsLocalRing.maximalIdeal C :=
        (IsLocalRing.mem_maximalIdeal x).mpr hnotu
      obtain ⟨u, hu⟩ := hx
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : Fˣ).1
      have h1 : Ideal.Quotient.mk mB_C (x * y - 1) = 0 := by
        rw [map_sub, map_mul, map_one, ← hu, hy, Units.mul_inv, sub_self]
      have hmem : x * y - 1 ∈ mB_C := Ideal.Quotient.eq_zero_iff_mem.mp h1
      have h1M : (1 : C) ∈ IsLocalRing.maximalIdeal C := by
        have hsub := Ideal.sub_mem (IsLocalRing.maximalIdeal C)
          (Ideal.mul_mem_right y _ hxM) (hmB_C_le hmem)
        simp only [sub_sub_cancel] at hsub
        exact hsub
      exact (IsLocalRing.maximalIdeal.isMaximal C).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1M isUnit_one)
    have : Algebra.HasGoingDown B C := Algebra.HasGoingDown.of_flat
    have : (IsLocalRing.maximalIdeal C).LiesOver (IsLocalRing.maximalIdeal B) := ⟨by
      ext x
      change x ∈ IsLocalRing.maximalIdeal B ↔ algebraMap B C x ∈ IsLocalRing.maximalIdeal C
      rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        mem_nonunits_iff, isUnit_map_iff (algebraMap B C)]⟩
    -- Height formula dim C = dim B + dim F
    let d : ℕ := (IsLocalRing.maximalIdeal B).spanFinrank
    let r : ℕ := (IsLocalRing.maximalIdeal F).spanFinrank
    have hdimB : ringKrullDim B = (d : WithBot ℕ∞) :=
      ((isRegularLocalRing_iff B).mp inferInstance).symm
    have hdimF : ringKrullDim F = (r : WithBot ℕ∞) :=
      ((isRegularLocalRing_iff F).mp inferInstance).symm
    have hmaxF_eq : (IsLocalRing.maximalIdeal C).map (Ideal.Quotient.mk mB_C) =
        IsLocalRing.maximalIdeal F := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        change Ideal.Quotient.mk mB_C x ∈ IsLocalRing.maximalIdeal F
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
        rwa [isUnit_map_iff (Ideal.Quotient.mk mB_C)]
      · intro y hy
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hx : x ∈ IsLocalRing.maximalIdeal C := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
          rwa [isUnit_map_iff (Ideal.Quotient.mk mB_C)] at hy
        exact Ideal.mem_map_of_mem _ hx
    have hht : (IsLocalRing.maximalIdeal C).height =
        (IsLocalRing.maximalIdeal B).height + (IsLocalRing.maximalIdeal F).height := by
      rw [← hmaxF_eq]
      exact Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
        (IsLocalRing.maximalIdeal B) (IsLocalRing.maximalIdeal C)
    have hdimC : ringKrullDim C = ((d + r : ℕ) : WithBot ℕ∞) := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hht, WithBot.coe_add,
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdimB, hdimF]
      norm_cast
    -- Pick a generating set of m_B of size d containing `a`
    let v₀ : IsLocalRing.CotangentSpace B := (IsLocalRing.maximalIdeal B).toCotangent ⟨a, haB⟩
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      exact haB2 ((Ideal.toCotangent_eq_zero _ _).mp h0)
    have hd_finrank : Module.finrank (IsLocalRing.ResidueField B) (IsLocalRing.CotangentSpace B) = d :=
      (IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace B).symm
    obtain ⟨V, hV⟩ := Submodule.exists_isCompl (Submodule.span (IsLocalRing.ResidueField B) {v₀})
    have hV_finrank : Module.finrank (IsLocalRing.ResidueField B) V = d - 1 := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hV
      rw [finrank_span_singleton hv₀_ne, hd_finrank] at hadd
      omega
    have hd_pos : 1 ≤ d := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hV
      rw [finrank_span_singleton hv₀_ne, hd_finrank] at hadd
      omega
    let bV := (Module.finBasis (IsLocalRing.ResidueField B) V).reindex (finCongr hV_finrank)
    have hb_lift : ∀ i : Fin (d - 1), ∃ x : IsLocalRing.maximalIdeal B,
        (IsLocalRing.maximalIdeal B).toCotangent x = (bV i).1 :=
      fun i => (IsLocalRing.maximalIdeal B).toCotangent_surjective (bV i).1
    choose b hb using hb_lift
    have hspan_cotB : Submodule.span (IsLocalRing.ResidueField B)
        ((IsLocalRing.maximalIdeal B).toCotangent '' ({⟨a, haB⟩} ∪ Set.range b)) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hw : w ∈ Submodule.span (IsLocalRing.ResidueField B) {v₀} ⊔ V := by
        rw [hV.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hw with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.span_mono ?_ hu₁
        rintro _ rfl
        exact ⟨⟨a, haB⟩, Or.inl rfl, rfl⟩
      · have hu₂' : (⟨u₂, hu₂⟩ : V) ∈ Submodule.span (IsLocalRing.ResidueField B) (Set.range bV) := by
          rw [bV.span_eq]; exact Submodule.mem_top
        have hmap : V.subtype '' Set.range bV ⊆
            (IsLocalRing.maximalIdeal B).toCotangent '' ({⟨a, haB⟩} ∪ Set.range b) := by
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨b i, Or.inr ⟨i, rfl⟩, hb i⟩
        have hu₂'' : u₂ ∈ Submodule.span (IsLocalRing.ResidueField B) (V.subtype '' Set.range bV) := by
          rw [← Submodule.map_span]
          exact ⟨⟨u₂, hu₂⟩, hu₂', rfl⟩
        exact Submodule.span_mono hmap hu₂''
    have hspan_mB_top : Submodule.span B ({⟨a, haB⟩} ∪ Set.range b) = ⊤ :=
      (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mp hspan_cotB
    have hspan_mB : Ideal.span ({a} ∪ Set.range (fun i => (b i).1)) = IsLocalRing.maximalIdeal B := by
      have h1 := congrArg (Submodule.map (IsLocalRing.maximalIdeal B).subtype) hspan_mB_top
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h1
      convert h1 using 2
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Set.mem_image,
        Submodule.coe_subtype]
      constructor
      · rintro (hx | ⟨i, rfl⟩)
        · exact ⟨⟨a, haB⟩, Or.inl rfl, hx.symm⟩
        · exact ⟨b i, Or.inr ⟨i, rfl⟩, rfl⟩
      · rintro ⟨_, (rfl | ⟨i, rfl⟩), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, rfl⟩
    -- Lift r generators of maximalIdeal F to C
    have hfgF : (IsLocalRing.maximalIdeal F).FG :=
      IsNoetherian.noetherian (IsLocalRing.maximalIdeal F)
    let sF := (IsLocalRing.maximalIdeal F).generators
    have hsF_fin : sF.Finite := Submodule.FG.finite_generators hfgF
    have hsF_card : sF.ncard = r := Submodule.FG.generators_ncard hfgF
    have hsF_span : Ideal.span sF = IsLocalRing.maximalIdeal F :=
      (IsLocalRing.maximalIdeal F).span_generators
    have hc_lift : ∀ y ∈ sF, ∃ z : C, Ideal.Quotient.mk mB_C z = y ∧
        z ∈ IsLocalRing.maximalIdeal C := by
      intro y hy
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hyM : Ideal.Quotient.mk mB_C z ∈ IsLocalRing.maximalIdeal F := by
        rw [← hsF_span]; exact Ideal.subset_span hy
      have hzM : z ∈ IsLocalRing.maximalIdeal C := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hyM ⊢
        rwa [isUnit_map_iff (Ideal.Quotient.mk mB_C)] at hyM
      exact ⟨z, rfl, hzM⟩
    let cSet : Set C := (fun y : sF => Classical.choose (hc_lift y.1 y.2)) '' Set.univ
    have hcSet_fin : cSet.Finite := by
      have : Finite sF := hsF_fin.to_subtype
      exact Set.toFinite cSet
    have hcSet_card : cSet.ncard ≤ r := by
      have : Finite sF := hsF_fin.to_subtype
      calc cSet.ncard ≤ (Set.univ : Set sF).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = Nat.card sF := Set.ncard_univ sF
        _ = sF.ncard := (Set.ncard_def sF).symm
        _ = r := hsF_card
    have hcSet_sub : cSet ⊆ IsLocalRing.maximalIdeal C := by
      rintro _ ⟨y, -, rfl⟩
      exact (Classical.choose_spec (hc_lift y.1 y.2)).2
    -- Show {algebraMap B C a} ∪ (algebraMap B C ∘ b) ∪ cSet spans m_C, then drop algebraMap B C a
    let gens0 : Set C := Set.range (fun i => algebraMap B C (b i).1) ∪ cSet
    have hgens0_sub : gens0 ⊆ IsLocalRing.maximalIdeal C := by
      rintro z (⟨i, rfl⟩ | hz)
      · exact hmB_C_le (Ideal.mem_map_of_mem _ (b i).2)
      · exact hcSet_sub hz
    have hspan_all : Ideal.span ({algebraMap B C a} ∪ gens0) = IsLocalRing.maximalIdeal C := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro z (rfl | hz)
        · exact Ideal.pow_le_self (by norm_num) haC2
        · exact hgens0_sub hz
      · intro z hz
        have hmkz : Ideal.Quotient.mk mB_C z ∈ Ideal.span sF := by
          rw [hsF_span, ← hmaxF_eq]
          exact Ideal.mem_map_of_mem _ hz
        have hmk_img : Ideal.Quotient.mk mB_C '' cSet = sF := by
          ext y
          constructor
          · rintro ⟨_, ⟨⟨w, hw⟩, -, rfl⟩, rfl⟩
            rw [(Classical.choose_spec (hc_lift w hw)).1]
            exact hw
          · intro hy
            exact ⟨Classical.choose (hc_lift y hy), ⟨⟨y, hy⟩, trivial, rfl⟩,
              (Classical.choose_spec (hc_lift y hy)).1⟩
        rw [← hmk_img, ← Ideal.map_span] at hmkz
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmkz
        obtain ⟨z₁, hz₁, hdiff⟩ := hmkz
        have hsub : z - z₁ ∈ mB_C := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hdiff, sub_self]
        have hmB_span : mB_C =
            Ideal.span ({algebraMap B C a} ∪ Set.range (fun i => algebraMap B C (b i).1)) := by
          change (IsLocalRing.maximalIdeal B).map (algebraMap B C) = _
          conv_lhs => rw [← hspan_mB]
          rw [Ideal.map_span, Set.image_union, Set.image_singleton, ← Set.range_comp]
          rfl
        have hz_sub_mem : z - z₁ ∈ Ideal.span ({algebraMap B C a} ∪ gens0) := by
          rw [hmB_span] at hsub
          exact Ideal.span_mono (by
            rintro w (rfl | ⟨i, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨i, rfl⟩)) hsub
        have hz₁_mem : z₁ ∈ Ideal.span ({algebraMap B C a} ∪ gens0) :=
          Ideal.span_mono (fun w hw => Or.inr (Or.inr hw)) hz₁
        simpa using Ideal.add_mem _ hz_sub_mem hz₁_mem
    -- Drop algebraMap B C a via Nakayama (since algebraMap B C a ∈ m_C²)
    let gens0Sub : Set (IsLocalRing.maximalIdeal C) := Subtype.val ⁻¹' gens0
    have hspan_drop_cot : Submodule.span (IsLocalRing.ResidueField C)
        ((IsLocalRing.maximalIdeal C).toCotangent '' gens0Sub) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      obtain ⟨⟨z, hzM⟩, rfl⟩ := (IsLocalRing.maximalIdeal C).toCotangent_surjective w
      have hz_span : z ∈ Ideal.span ({algebraMap B C a} ∪ gens0) := by rwa [hspan_all]
      refine Submodule.span_induction (p := fun y hy =>
        ∀ hyM : y ∈ IsLocalRing.maximalIdeal C,
          (IsLocalRing.maximalIdeal C).toCotangent ⟨y, hyM⟩ ∈
            Submodule.span (IsLocalRing.ResidueField C)
              ((IsLocalRing.maximalIdeal C).toCotangent '' gens0Sub)) ?_ ?_ ?_ ?_ hz_span hzM
      · rintro y (rfl | hy) hyM
        · rw [(Ideal.toCotangent_eq_zero _ _).mpr haC2]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨⟨y, hyM⟩, hy, rfl⟩
      · intro hyM
        have : (⟨0, hyM⟩ : IsLocalRing.maximalIdeal C) = 0 := rfl
        rw [this, map_zero]
        exact Submodule.zero_mem _
      · intro x y hx hy ihx ihy hxyM
        have hxM : x ∈ IsLocalRing.maximalIdeal C := hspan_all ▸ hx
        have hyM : y ∈ IsLocalRing.maximalIdeal C := hspan_all ▸ hy
        have : (⟨x + y, hxyM⟩ : IsLocalRing.maximalIdeal C) = ⟨x, hxM⟩ + ⟨y, hyM⟩ := rfl
        rw [this, map_add]
        exact Submodule.add_mem _ (ihx hxM) (ihy hyM)
      · intro s x hx ihx hsxM
        have hxM : x ∈ IsLocalRing.maximalIdeal C := hspan_all ▸ hx
        have : (⟨s • x, hsxM⟩ : IsLocalRing.maximalIdeal C) = s • ⟨x, hxM⟩ := rfl
        rw [this, map_smul, ← algebraMap_smul (IsLocalRing.ResidueField C) s]
        exact Submodule.smul_mem _ _ (ihx hxM)
    have hspan_drop : Ideal.span gens0 = IsLocalRing.maximalIdeal C := by
      have htop : Submodule.span C gens0Sub = ⊤ :=
        (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mp hspan_drop_cot
      have h1 := congrArg (Submodule.map (IsLocalRing.maximalIdeal C).subtype) htop
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h1
      convert h1 using 2
      ext x
      simp only [Set.mem_image, Submodule.coe_subtype, gens0Sub, Set.mem_preimage]
      exact ⟨fun hx => ⟨⟨x, hgens0_sub hx⟩, hx, rfl⟩, fun ⟨_, hx, hEq⟩ => hEq ▸ hx⟩
    -- Cardinality bound: spanFinrank m_C ≤ (d - 1) + r < d + r = dim C
    have hgens0_fin : gens0.Finite := (Set.finite_range _).union hcSet_fin
    have hgens0_card : gens0.ncard ≤ (d - 1) + r := by
      calc gens0.ncard ≤ (Set.range (fun i : Fin (d - 1) => algebraMap B C (b i).1)).ncard + cSet.ncard :=
            Set.ncard_union_le _ _
        _ ≤ (d - 1) + r := add_le_add
            (by
              rw [← Set.image_univ]
              exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ]))
            hcSet_card
    have hle_sf : (IsLocalRing.maximalIdeal C).spanFinrank ≤ (d - 1) + r := by
      rw [← hspan_drop]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite hgens0_fin).trans hgens0_card
    have hdim_le := ringKrullDim_le_spanFinrank_maximalIdeal C
    rw [hdimC] at hdim_le
    have hnat_le : d + r ≤ (IsLocalRing.maximalIdeal C).spanFinrank :=
      Nat.cast_le.mp (WithBot.coe_le_coe.mp hdim_le)
    omega
  · intro haB2
    have hmap_sq : ((IsLocalRing.maximalIdeal B) ^ 2).map (algebraMap B C) ≤
        (IsLocalRing.maximalIdeal C) ^ 2 := by
      rw [Ideal.map_pow, pow_two, pow_two]
      exact Ideal.mul_mono hmB_C_le hmB_C_le
    exact hmap_sq (Ideal.mem_map_of_mem (algebraMap B C) haB2)

/-- Flat local cotangent injection for polynomial rings over a regular ring:
for `Q` prime in `A[X₀,...,X_{n-1}]` lying over `P = Q.comap C`, an element `a ∈ A_P`
maps into `m_{R_Q}²` iff `a ∈ m_{A_P}²`. -/
theorem mem_maximalIdeal_sq_of_mvPolynomial_localization {A : Type*} [CommRing A] [IsRegularRing A]
    (n : ℕ) (Q : Ideal (MvPolynomial (Fin n) A)) [Q.IsPrime]
    (P : Ideal A) [P.IsPrime] (hP : P = Q.comap MvPolynomial.C)
    (a : Localization.AtPrime P) :
    Localization.localRingHom P Q MvPolynomial.C hP a ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ 2 ↔
      a ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2 := by
  let locMap := Localization.localRingHom P Q MvPolynomial.C hP
  let R := MvPolynomial (Fin n) A
  let A_P := Localization.AtPrime P
  let R_Q := Localization.AtPrime Q
  have : IsRegularLocalRing A_P := IsRegularRing.isRegularLocalRing_localization P
  have : IsRegularRing R := MvPolynomial.isRegularRing_of_isRegularRing A
  have : IsRegularLocalRing R_Q := IsRegularRing.isRegularLocalRing_localization Q
  have : IsLocalHom locMap := inferInstance
  -- Step 1: Realize R_Q as localization of R₁ = A_P[X_0,...,X_{n-1}] at Q₁
  let R₁ := MvPolynomial (Fin n) A_P
  let ι₁ : R →+* R₁ := MvPolynomial.map (algebraMap A A_P)
  let M_P : Submonoid R := Submonoid.map MvPolynomial.C.toMonoidHom P.primeCompl
  let : Algebra R R₁ := ι₁.toAlgebra
  have : IsLocalization M_P R₁ := isLocalization_mvPolynomial_atPrime P n
  have hdisj : Disjoint (M_P : Set R) (Q : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hQ
    exact hs (hP ▸ hQ)
  let Q₁ : Ideal R₁ := Q.map ι₁
  have : Q₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M_P R₁ Q inferInstance hdisj
  have hQ₁_under : Q₁.under R = Q := IsLocalization.under_map_of_isPrime_disjoint M_P R₁ inferInstance hdisj
  have : IsLocalization.AtPrime (Localization.AtPrime Q₁) Q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M_P
      (Localization.AtPrime Q₁) Q₁
    exact hQ₁_under.symm
  let eQ₁ : Localization.AtPrime Q₁ ≃ₐ[R] R_Q :=
    IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q₁) R_Q
  -- Verify eQ₁ intertwines A_P → R₁ → (R₁)_{Q₁} with locMap : A_P → R_Q
  let algMap₁ : A_P →+* Localization.AtPrime Q₁ :=
    (algebraMap R₁ (Localization.AtPrime Q₁)).comp MvPolynomial.C
  have heQ₁_comm : eQ₁.toRingHom.comp algMap₁ = locMap := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    simp only [RingHom.comp_apply, algMap₁, locMap]
    rw [Localization.localRingHom_to_map]
    have hC : MvPolynomial.C (algebraMap A A_P x) = algebraMap R R₁ (MvPolynomial.C x) := by
      change MvPolynomial.C (algebraMap A A_P x) = ι₁ (MvPolynomial.C x)
      rw [MvPolynomial.map_C]
    rw [hC, ← IsScalarTower.algebraMap_apply R R₁ (Localization.AtPrime Q₁)]
    exact eQ₁.commutes (MvPolynomial.C x)
  -- Step 2: Flatness for locMap : A_P → R_Q
  let : Algebra A_P R_Q := locMap.toAlgebra
  have : Module.Flat A_P R₁ := Module.Flat.of_free
  have : Module.Flat A_P (Localization.AtPrime Q₁) :=
    Module.Flat.trans A_P R₁ (Localization.AtPrime Q₁)
  let eQ₁_AP : Localization.AtPrime Q₁ ≃ₐ[A_P] R_Q :=
    { eQ₁.toRingEquiv with
      commutes' := fun x => by
        change eQ₁ (algebraMap R₁ (Localization.AtPrime Q₁) (MvPolynomial.C x)) = locMap x
        exact RingHom.congr_fun heQ₁_comm x }
  have : Module.Flat A_P R_Q :=
    Module.Flat.of_linearEquiv eQ₁_AP.toLinearEquiv.symm
  -- Step 3: Fiber F = R_Q ⧸ (maximalIdeal A_P).map locMap is a regular local ring
  let mA_R : Ideal R_Q := (IsLocalRing.maximalIdeal A_P).map locMap
  let F := R_Q ⧸ mA_R
  have hmA_R_le : mA_R ≤ IsLocalRing.maximalIdeal R_Q := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change locMap x ∈ IsLocalRing.maximalIdeal R_Q
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    rwa [isUnit_map_iff locMap]
  have hmA_R_ne : mA_R ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal R_Q).ne_top (top_le_iff.mp (h ▸ hmA_R_le))
  have : Nontrivial (R_Q ⧸ mA_R) := Ideal.Quotient.nontrivial_iff.mpr hmA_R_ne
  have : IsLocalRing (R_Q ⧸ mA_R) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk mA_R) Ideal.Quotient.mk_surjective
  -- Show F is regular via R₁ / mA[X] ≃+* κ(P)[X]
  have hQ₁_over : (IsLocalRing.maximalIdeal A_P).map MvPolynomial.C ≤ Q₁ := by
    rw [Ideal.map_le_iff_le_comap]
    have hP_le : P.map (algebraMap A A_P) ≤ Q₁.comap MvPolynomial.C := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change MvPolynomial.C (algebraMap A A_P x) ∈ Q₁
      have : MvPolynomial.C (algebraMap A A_P x) = ι₁ (MvPolynomial.C x) :=
        (MvPolynomial.map_C _ _).symm
      rw [this]
      have hxQ : MvPolynomial.C x ∈ Q := by rwa [← Ideal.mem_comap, ← hP]
      exact Ideal.mem_map_of_mem _ hxQ
    rwa [Localization.AtPrime.map_eq_maximalIdeal] at hP_le
  have hmA_R_eq : mA_R = ((IsLocalRing.maximalIdeal A_P).map MvPolynomial.C).map
      (eQ₁.toRingHom.comp (algebraMap R₁ (Localization.AtPrime Q₁))) := by
    rw [Ideal.map_map, RingHom.comp_assoc]
    exact (congrArg (fun f => (IsLocalRing.maximalIdeal A_P).map f) heQ₁_comm).symm
  have : IsRegularLocalRing F :=
    isRegularLocalRing_mvPolynomial_fiber n Q₁ hQ₁_over eQ₁.toRingHom eQ₁.symm.toRingHom
      eQ₁.apply_symm_apply eQ₁.symm_apply_apply mA_R hmA_R_eq
  exact mem_maximalIdeal_sq_of_flat_local_regular_fiber (B := A_P) (C := R_Q) a

end RegularHypersurface

/-! ## Section 2: `semistablePoly` Non-Zerodivisor and Partial Derivatives -/

section SemistableBasics

lemma prod_X_pow_eq_monomial (A : Type*) [CommRing A] {n : ℕ} (e : Fin n → ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) A) ^ e i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  have h1 : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) A) ^ e i) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, one_mul]
  rw [h1 Finset.univ]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : A)) ?_
  ext i
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma semistablePoly_mem_nonZeroDivisors (A : Type) [CommRing A] {n : ℕ} (hn : 0 < n)
    (e : Fin n → ℕ) (he : ∀ i, 0 < e i) (t : A) :
    semistablePoly A e t ∈ nonZeroDivisors (MvPolynomial (Fin n) A) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro g hfg
  by_contra hg0
  have hsupp : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0
  let deg : (Fin n →₀ ℕ) → ℕ := fun α => ∑ i : Fin n, α i
  obtain ⟨β, hβ_mem, hβ_max⟩ := Finset.exists_max_image g.support deg hsupp
  let α : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm e
  have hα_pos : 0 < deg α := by
    have h0 : 0 < e ⟨0, hn⟩ := he ⟨0, hn⟩
    have hle : e ⟨0, hn⟩ ≤ ∑ i : Fin n, α i :=
      Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    exact lt_of_lt_of_le h0 hle
  have hdeg_gt : deg β < deg (α + β) := by
    have hsum : deg (α + β) = deg α + deg β := by
      simp only [deg, Finsupp.add_apply, Finset.sum_add_distrib]
    omega
  have hnot_supp : α + β ∉ g.support := fun hmem =>
    not_lt_of_ge (hβ_max (α + β) hmem) hdeg_gt
  have hcoeff_zero : g.coeff (α + β) = 0 := MvPolynomial.notMem_support_iff.mp hnot_supp
  have h0 : (semistablePoly A e t * g).coeff (α + β) = 0 := by
    rw [mul_comm, hfg, MvPolynomial.coeff_zero]
  rw [semistablePoly, prod_X_pow_eq_monomial, sub_mul, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_C_mul, hcoeff_zero, mul_zero, sub_zero] at h0
  have hmul : (MvPolynomial.monomial α (1 : A) * g).coeff (α + β) = g.coeff β := by
    rw [mul_comm, add_comm α β, MvPolynomial.coeff_mul_monomial, mul_one]
  rw [hmul] at h0
  exact (MvPolynomial.mem_support_iff.mp hβ_mem) h0

lemma semistablePoly_not_isUnit (K : Type*) [Field K] {n : ℕ} (hn : 0 < n)
    (e : Fin n → ℕ) (he : ∀ i, 0 < e i) (t : K) :
    ¬ IsUnit ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ e i) - MvPolynomial.C t) := by
  rintro ⟨u, hu⟩
  let g : MvPolynomial (Fin n) K := u⁻¹.1
  have hfg : ((∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t) * g = 1 := by
    rw [← hu]; exact u.mul_inv
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfg; exact zero_ne_one hfg
  have hsupp : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0
  let deg : (Fin n →₀ ℕ) → ℕ := fun α => ∑ i : Fin n, α i
  obtain ⟨β, hβ_mem, hβ_max⟩ := Finset.exists_max_image g.support deg hsupp
  let α : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm e
  have hα_pos : 0 < deg α := by
    have h0 : 0 < e ⟨0, hn⟩ := he ⟨0, hn⟩
    have hle : e ⟨0, hn⟩ ≤ ∑ i : Fin n, α i :=
      Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    exact lt_of_lt_of_le h0 hle
  have hdeg_gt : deg β < deg (α + β) := by
    have hsum : deg (α + β) = deg α + deg β := by
      simp only [deg, Finsupp.add_apply, Finset.sum_add_distrib]
    omega
  have hαβ_ne_zero : α + β ≠ 0 := by
    intro h0
    have : deg (α + β) = 0 := by simp [deg, h0]
    omega
  have hnot_supp : α + β ∉ g.support := fun hmem =>
    not_lt_of_ge (hβ_max (α + β) hmem) hdeg_gt
  have hcoeff_zero : g.coeff (α + β) = 0 := MvPolynomial.notMem_support_iff.mp hnot_supp
  have h1 : (((∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t) * g).coeff (α + β) = 0 := by
    rw [hfg, MvPolynomial.coeff_one, if_neg hαβ_ne_zero.symm]
  rw [prod_X_pow_eq_monomial, sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
    hcoeff_zero, mul_zero, sub_zero, mul_comm, add_comm α β, MvPolynomial.coeff_mul_monomial,
    mul_one] at h1
  exact (MvPolynomial.mem_support_iff.mp hβ_mem) h1

lemma pderiv_mem_of_mem_maximalIdeal_sq {A : Type*} [CommRing A] {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) A)) [Q.IsPrime] {f : MvPolynomial (Fin n) A} (hfQ : f ∈ Q)
    (hf2 : algebraMap (MvPolynomial (Fin n) A) (Localization.AtPrime Q) f ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ 2) (i : Fin n) :
    MvPolynomial.pderiv i f ∈ Q := by
  have hsq : (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ 2 =
      (Q ^ 2).map (algebraMap (MvPolynomial (Fin n) A) (Localization.AtPrime Q)) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
  rw [hsq, IsLocalization.mem_map_algebraMap_iff Q.primeCompl] at hf2
  obtain ⟨⟨g, s⟩, hsg⟩ := hf2
  have hsf : ∃ u : Q.primeCompl, u.1 * (s.1 * f - g.1) = 0 := by
    have h0 : algebraMap (MvPolynomial (Fin n) A) (Localization.AtPrime Q) (s.1 * f - g.1) = 0 := by
      rw [map_sub, map_mul, mul_comm, ← hsg, sub_self]
    exact (IsLocalization.map_eq_zero_iff Q.primeCompl (Localization.AtPrime Q) _).mp h0
  obtain ⟨u, hu⟩ := hsf
  have husf : (u.1 * s.1) * f ∈ Q ^ 2 := by
    have hEq : u.1 * s.1 * f = u.1 * g.1 := by
      have : u.1 * (s.1 * f) - u.1 * g.1 = 0 := by simpa [mul_sub] using hu
      exact sub_eq_zero.mp (by simpa [mul_assoc] using this)
    rw [hEq]
    exact Ideal.mul_mem_left _ _ g.2
  have hpderiv_Q2 : ∀ h ∈ Q ^ 2, MvPolynomial.pderiv i h ∈ Q := by
    intro h hh
    rw [pow_two] at hh
    refine Submodule.mul_induction_on hh ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Ideal.add_mem Q (Ideal.mul_mem_right _ Q hx) (Ideal.mul_mem_right _ Q hy)
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem Q hx hy
  have hd_mem : MvPolynomial.pderiv i ((u.1 * s.1) * f) ∈ Q := hpderiv_Q2 _ husf
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd_mem
  have hterm : f * MvPolynomial.pderiv i (u.1 * s.1) ∈ Q := Ideal.mul_mem_right _ Q hfQ
  have hmul_mem : (u.1 * s.1) * MvPolynomial.pderiv i f ∈ Q := by
    have := Ideal.sub_mem Q hd_mem hterm
    simpa [add_sub_cancel_right] using this
  have hus_not : u.1 * s.1 ∉ Q := (Q.primeCompl.mul_mem u.2 s.2)
  exact (Ideal.IsPrime.mem_or_mem inferInstance hmul_mem).resolve_left hus_not

lemma pderiv_semistablePoly (A : Type) [CommRing A] {n : ℕ} (e : Fin n → ℕ) (t : A)
    (i : Fin n) (_hi : 0 < e i) :
    MvPolynomial.pderiv i (semistablePoly A e t) =
      MvPolynomial.C (e i : A) * MvPolynomial.X i ^ (e i - 1) *
        ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ e j := by
  rw [semistablePoly, map_sub, MvPolynomial.pderiv_C, sub_zero]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) A) ^ e j)
    (Finset.mem_univ i)]
  have hprod_zero : MvPolynomial.pderiv i
      (∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : MvPolynomial (Fin n) A) ^ e j) = 0 := by
    have haux : ∀ s : Finset (Fin n), i ∉ s →
        MvPolynomial.pderiv i (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin n) A) ^ e j) = 0 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Derivation.leibniz, ih (fun h => hs (Finset.mem_insert_of_mem h)),
          smul_zero, zero_add]
        have hne : a ≠ i := fun h => hs (h ▸ Finset.mem_insert_self a s)
        simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne hne]
    exact haux _ (Finset.notMem_erase i _)
  rw [Derivation.leibniz, hprod_zero, smul_zero, zero_add, Derivation.leibniz_pow,
    MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one, nsmul_eq_mul, map_natCast]
  ring

lemma prod_X_pow_mem_sq_of_sum_ge_two {A : Type*} [CommRing A] {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) A)) (e : Fin n → ℕ)
    (I : Finset (Fin n)) (hIQ : ∀ i ∈ I, MvPolynomial.X i ∈ Q)
    (hsum : 2 ≤ ∑ i ∈ I, e i) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) A) ^ e i) ∈ Q ^ 2 := by
  by_cases hex2 : ∃ i ∈ I, 2 ≤ e i
  · obtain ⟨i, hiI, hi2⟩ := hex2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hpow : (MvPolynomial.X i : MvPolynomial (Fin n) A) ^ e i ∈ Q ^ 2 := by
      have hsplit : e i = 2 + (e i - 2) := by omega
      rw [hsplit, pow_add]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hIQ i hiI) 2)
    exact Ideal.mul_mem_right _ _ hpow
  · push Not at hex2
    have hle1 : ∀ i ∈ I, e i ≤ 1 := fun i hi => Nat.lt_succ_iff.mp (hex2 i hi)
    have hcard : 2 ≤ I.card := by
      have h1 : ∑ i ∈ I, e i ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum hle1
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      omega
    have hpos_set : ∃ i₁ ∈ I, ∃ i₂ ∈ I, i₁ ≠ i₂ ∧ 1 ≤ e i₁ ∧ 1 ≤ e i₂ := by
      let Ipos := I.filter (fun i => 1 ≤ e i)
      have hsum_pos : ∑ i ∈ Ipos, e i = ∑ i ∈ I, e i := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hnot
        simp only [Finset.mem_filter, hi, true_and, not_le] at hnot
        omega
      have hcard_pos : 2 ≤ Ipos.card := by
        have h1 : ∑ i ∈ Ipos, e i ≤ ∑ _i ∈ Ipos, 1 :=
          Finset.sum_le_sum (fun i hi => hle1 i (Finset.mem_filter.mp hi).1)
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hsum_pos] at h1
        omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Ipos.card)
      exact ⟨i₁, (Finset.mem_filter.mp hi₁).1, i₂, (Finset.mem_filter.mp hi₂).1, hne,
        (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2⟩
    obtain ⟨i₁, hi₁I, i₂, hi₂I, hne, he₁, he₂⟩ := hpos_set
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
    have h1 : (MvPolynomial.X i₁ : MvPolynomial (Fin n) A) ^ e i₁ ∈ Q :=
      Ideal.pow_mem_of_mem Q (hIQ i₁ hi₁I) (e i₁) (by omega)
    have h2 : (MvPolynomial.X i₂ : MvPolynomial (Fin n) A) ^ e i₂ ∈ Q :=
      Ideal.pow_mem_of_mem Q (hIQ i₂ hi₂I) (e i₂) (by omega)
    rw [← mul_assoc]
    exact Ideal.mul_mem_right _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul h1 h2)

end SemistableBasics

/-! ## Section 3: Unimodular Basis Completion in `ℤ^n` and Square-Freeness of `X^(c p^r) - t` -/

section UnimodularAndSquareFree

/-- Unimodular completion in `ℤ^(m+1)`: any primitive vector `v : Fin (m + 1) → ℤ`
can be mapped to `Pi.single 0 1` by an additive automorphism of `Fin (m + 1) → ℤ`. -/
lemma exists_addEquiv_fin_int_single_zero :
    ∀ (m : ℕ) (v : Fin (m + 1) → ℤ),
      Finset.univ.gcd (fun i => (v i).natAbs) = 1 →
      ∃ σ : (Fin (m + 1) → ℤ) ≃+ (Fin (m + 1) → ℤ), σ v = Pi.single 0 1 := by
  intro m
  induction m with
  | zero =>
    intro v hv
    have hv0 : (v 0).natAbs = 1 := by simpa using hv
    rcases Int.natAbs_eq_iff.mp hv0 with h1 | hm1
    · refine ⟨AddEquiv.refl _, ?_⟩
      ext i; fin_cases i; simp [h1]
    · refine ⟨AddEquiv.neg _, ?_⟩
      ext i; fin_cases i; simp [hm1]
  | succ m ih =>
    intro v hv
    let w : Fin (m + 1) → ℤ := fun j => v j.succ
    let d : ℕ := Finset.univ.gcd (fun j => (w j).natAbs)
    have hgcd_split : Nat.gcd (v 0).natAbs d = 1 := by
      have h1 : Finset.univ.gcd (fun i : Fin (m + 2) => (v i).natAbs) =
          Nat.gcd (v 0).natAbs (Finset.univ.gcd (fun j : Fin (m + 1) => (v j.succ).natAbs)) := by
        have huniv : (Finset.univ : Finset (Fin (m + 2))) =
            insert 0 (Finset.univ.image Fin.succ) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
          exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
        rw [huniv, Finset.gcd_insert, Finset.gcd_image]
        rfl
      rw [← h1, hv]
    by_cases hd0 : d = 0
    · have hw0 : ∀ j : Fin (m + 1), v j.succ = 0 := by
        intro j
        have hdvd : d ∣ (w j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
        rw [hd0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
        exact hdvd
      have hv0 : (v 0).natAbs = 1 := by simpa [hd0] using hgcd_split
      rcases Int.natAbs_eq_iff.mp hv0 with h1 | hm1
      · refine ⟨AddEquiv.refl _, ?_⟩
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [h1]
        · intro j; simp [hw0 j]
      · refine ⟨AddEquiv.neg _, ?_⟩
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hm1]
        · intro j; simp [hw0 j]
    · -- d ≠ 0: normalize w by d, apply IH, then 2×2 SL₂(ℤ) step on coords 0 and 1
      have hd_dvd : ∀ j : Fin (m + 1), (d : ℤ) ∣ w j := by
        intro j
        exact Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ j))
      let w' : Fin (m + 1) → ℤ := fun j => w j / (d : ℤ)
      have hw_eq : ∀ j : Fin (m + 1), (d : ℤ) * w' j = w j :=
        fun j => Int.mul_ediv_cancel' (hd_dvd j)
      have hw'_gcd : Finset.univ.gcd (fun j => (w' j).natAbs) = 1 := by
        have hmul : ∀ j : Fin (m + 1), (w j).natAbs = d * (w' j).natAbs := by
          intro j
          rw [← hw_eq j, Int.natAbs_mul, Int.natAbs_natCast]
        have hgd : d = d * Finset.univ.gcd (fun j => (w' j).natAbs) := by
          change Finset.univ.gcd (fun j => (w j).natAbs) = _
          simp_rw [hmul]
          rw [Finset.gcd_mul_left]
          simp
        have hpos : 0 < d := Nat.pos_of_ne_zero hd0
        exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
      obtain ⟨τ, hτ⟩ := ih w' hw'_gcd
      have hτw : τ w = Pi.single 0 (d : ℤ) := by
        have hw_smul : w = (d : ℤ) • w' := by
          ext j; simp [hw_eq j]
        rw [hw_smul, map_zsmul, hτ]
        ext j
        by_cases hj : j = 0 <;> simp [hj]
      -- Step 1 automorphism: id on coord 0, τ on coords succ
      let σ₁ : (Fin (m + 2) → ℤ) ≃+ (Fin (m + 2) → ℤ) :=
        { toFun := fun x => Fin.cons (x 0) (τ (fun j => x j.succ))
          invFun := fun y => Fin.cons (y 0) (τ.symm (fun j => y j.succ))
          left_inv := fun x => by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j; simp
          right_inv := fun y => by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j; simp
          map_add' := fun x₁ x₂ => by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j
              have hfun : (fun k : Fin (m + 1) => (x₁ + x₂) k.succ) =
                  (fun k => x₁ k.succ) + (fun k => x₂ k.succ) := rfl
              change (τ (fun k => (x₁ + x₂) k.succ)) j = (τ (fun k => x₁ k.succ)) j + (τ (fun k => x₂ k.succ)) j
              rw [hfun, map_add]; rfl }
      -- Step 2 automorphism: 2×2 SL₂(ℤ) matrix on coords 0 and 1
      have hbez : v 0 * Int.gcdA (v 0) (d : ℤ) + (d : ℤ) * Int.gcdB (v 0) (d : ℤ) = 1 := by
        have h := Int.gcd_eq_gcd_ab (v 0) (d : ℤ)
        have hgd : Int.gcd (v 0) (d : ℤ) = 1 := by
          simpa [Int.gcd] using hgcd_split
        rw [hgd] at h
        exact h.symm
      let a : ℤ := Int.gcdA (v 0) (d : ℤ)
      let b : ℤ := Int.gcdB (v 0) (d : ℤ)
      let c₀ : ℤ := v 0
      let dZ : ℤ := (d : ℤ)
      let i0 : Fin (m + 2) := 0
      let i1 : Fin (m + 2) := Fin.succ 0
      let σ₂ : (Fin (m + 2) → ℤ) ≃+ (Fin (m + 2) → ℤ) :=
        { toFun := fun x i =>
            if i = i0 then a * x i0 + b * x i1
            else if i = i1 then -dZ * x i0 + c₀ * x i1
            else x i
          invFun := fun y i =>
            if i = i0 then c₀ * y i0 - b * y i1
            else if i = i1 then dZ * y i0 + a * y i1
            else y i
          left_inv := fun x => by
            ext i
            have h10 : i1 ≠ i0 := Fin.succ_ne_zero 0
            by_cases hi0 : i = i0
            · subst hi0
              simp only [↓reduceIte, h10]
              have : c₀ * (a * x i0 + b * x i1) - b * (-dZ * x i0 + c₀ * x i1) =
                  (c₀ * a + dZ * b) * x i0 := by ring
              rw [this, hbez, one_mul]
            · by_cases hi1 : i = i1
              · subst hi1
                simp only [h10, ↓reduceIte]
                have : dZ * (a * x i0 + b * x i1) + a * (-dZ * x i0 + c₀ * x i1) =
                    (c₀ * a + dZ * b) * x i1 := by ring
                rw [this, hbez, one_mul]
              · simp [hi0, hi1]
          right_inv := fun y => by
            ext i
            have h10 : i1 ≠ i0 := Fin.succ_ne_zero 0
            by_cases hi0 : i = i0
            · subst hi0
              simp only [↓reduceIte, h10]
              have : a * (c₀ * y i0 - b * y i1) + b * (dZ * y i0 + a * y i1) =
                  (c₀ * a + dZ * b) * y i0 := by ring
              rw [this, hbez, one_mul]
            · by_cases hi1 : i = i1
              · subst hi1
                simp only [h10, ↓reduceIte]
                have : -dZ * (c₀ * y i0 - b * y i1) + c₀ * (dZ * y i0 + a * y i1) =
                    (c₀ * a + dZ * b) * y i1 := by ring
                rw [this, hbez, one_mul]
              · simp [hi0, hi1]
          map_add' := fun x₁ x₂ => by
            ext i
            by_cases hi0 : i = i0
            · subst hi0; simp only [↓reduceIte, Pi.add_apply]; ring
            · by_cases hi1 : i = i1
              · subst hi1; simp only [hi0, ↓reduceIte, Pi.add_apply]; ring
              · simp [hi0, hi1] }
      refine ⟨σ₁.trans σ₂, ?_⟩
      ext i
      have hσ₁_0 : σ₁ v i0 = c₀ := rfl
      have hσ₁_1 : σ₁ v i1 = dZ := by
        change (τ w) 0 = dZ
        rw [hτw]; simp [dZ]
      have hσ₁_gt : ∀ j : Fin (m + 1), j ≠ 0 → σ₁ v j.succ = 0 := by
        intro j hj
        change (τ w) j = 0
        rw [hτw]; simp [hj]
      simp only [AddEquiv.trans_apply]
      by_cases hi0 : i = i0
      · subst hi0
        change a * σ₁ v i0 + b * σ₁ v i1 = 1
        rw [hσ₁_0, hσ₁_1]
        have : a * c₀ + b * dZ = c₀ * a + dZ * b := by ring
        rw [this, hbez]
      · by_cases hi1 : i = i1
        · subst hi1
          have h10 : i1 ≠ i0 := Fin.succ_ne_zero 0
          dsimp only [σ₂, AddEquiv.coe_mk, Equiv.coe_fn_mk]
          rw [if_neg h10, if_pos rfl, hσ₁_0, hσ₁_1, Pi.single_eq_of_ne h10]
          ring
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
          have hj0 : j ≠ 0 := fun h => hi1 (by rw [h])
          dsimp only [σ₂, AddEquiv.coe_mk, Equiv.coe_fn_mk]
          rw [if_neg hi0, if_neg hi1, hσ₁_gt j hj0, Pi.single_eq_of_ne hi0]

lemma dvd_of_expand_dvd_expand {K : Type*} [Field K] {q : ℕ} (hq : q ≠ 0) {A B : Polynomial K}
    (h : Polynomial.expand K q A ∣ Polynomial.expand K q B) : A ∣ B := by
  obtain ⟨H, hH⟩ := h
  refine ⟨Polynomial.contract q H, ?_⟩
  have h1 := congrArg (Polynomial.contract q) hH
  rw [Polynomial.contract_expand q hq, mul_comm, Polynomial.contract_mul_expand hq, mul_comm] at h1
  exact h1

/-- If `K` is a field of prime characteristic `p`, `p ∤ c`, and `t ∉ K^p`, then
`X ^ (c * p ^ r) - C t` has no repeated irreducible factor in `K[X]`. -/
theorem not_sq_dvd_X_pow_sub_C {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {c r : ℕ} (hc : ¬ p ∣ c) {t : K} (ht : ∀ a : K, a ^ p ≠ t) :
    ∀ q : Polynomial K, Irreducible q → ¬ q ^ 2 ∣ (Polynomial.X ^ (c * p ^ r) - Polynomial.C t) := by
  intro q hq hq2
  have ht0 : t ≠ 0 := by
    intro h0; exact ht 0 (by rw [zero_pow hp.ne_zero, h0])
  obtain ⟨k, g, hg_sep, hg_eq⟩ := Polynomial.exists_separable_of_irreducible p hq hp.ne_zero
  have hg_irred : Irreducible g :=
    Polynomial.of_irreducible_expand_pow hp.ne_zero (hg_eq.symm ▸ hq)
  by_cases hrk : r ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrk
    let q₁ : Polynomial K := Polynomial.expand K (p ^ m) g
    have hq_exp : q = Polynomial.expand K (p ^ r) q₁ := by
      rw [← hg_eq, pow_add, Polynomial.expand_mul]
    have hX_exp : (Polynomial.X ^ (c * p ^ r) - Polynomial.C t : Polynomial K) =
        Polynomial.expand K (p ^ r) (Polynomial.X ^ c - Polynomial.C t) := by
      simp [map_sub, map_pow, Polynomial.expand_X, Polynomial.expand_C, pow_mul, pow_right_comm]
    have hq₁2 : q₁ ^ 2 ∣ Polynomial.X ^ c - Polynomial.C t := by
      apply dvd_of_expand_dvd_expand (pow_ne_zero r hp.ne_zero)
      rw [map_pow, ← hq_exp, ← hX_exp]
      exact hq2
    have hsep_c : (Polynomial.X ^ c - Polynomial.C t : Polynomial K).Separable :=
      Polynomial.separable_X_pow_sub_C' p c t hc ht0
    have hq₁_not_unit : ¬ IsUnit q₁ := by
      intro hu
      have : IsUnit q := by rw [hq_exp]; exact hu.map (Polynomial.expand K (p ^ r))
      exact hq.not_isUnit this
    have h21 : 2 = 1 :=
      (Polynomial.Separable.of_pow hq₁_not_unit (by norm_num) (hsep_c.of_dvd hq₁2)).2
    omega
  · have hkr : k < r := Nat.lt_of_not_ge hrk
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hkr
    -- r = k + (s + 1)
    have hX_exp : (Polynomial.X ^ (c * p ^ r) - Polynomial.C t : Polynomial K) =
        Polynomial.expand K (p ^ k) (Polynomial.X ^ (c * p ^ (s + 1)) - Polynomial.C t) := by
      rw [hs, show k + s + 1 = (s + 1) + k by omega, pow_add, ← mul_assoc]
      simp [map_sub, map_pow, Polynomial.expand_X, Polynomial.expand_C, ← pow_mul, mul_comm]
    have hg_dvd2 : g ^ 2 ∣ Polynomial.X ^ (c * p ^ (s + 1)) - Polynomial.C t := by
      apply dvd_of_expand_dvd_expand (pow_ne_zero k hp.ne_zero)
      rw [map_pow, hg_eq, ← hX_exp]
      exact hq2
    have hg_dvd : g ∣ Polynomial.X ^ (c * p ^ (s + 1)) - Polynomial.C t :=
      dvd_trans (dvd_pow_self g (by norm_num)) hg_dvd2
    -- Adjoin a root β of the separable irreducible polynomial g
    have : Fact (Irreducible g) := ⟨hg_irred⟩
    let E := AdjoinRoot g
    let β : E := AdjoinRoot.root g
    have hβ_int : IsIntegral K β := (AdjoinRoot.powerBasis hg_irred.ne_zero).isIntegral_gen
    have hmin_dvd_g : minpoly K β ∣ g := minpoly.dvd K β (AdjoinRoot.eval₂_root g)
    have hβ_sep : IsSeparable K β := hg_sep.of_dvd hmin_dvd_g
    -- Every element of E = K(β) is separable over K
    have hE_sep : Algebra.IsSeparable K E := by
      have : Algebra.IsSeparable K (IntermediateField.adjoin K ({β} : Set E)) :=
        (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K E).mpr hβ_sep
      have htop : IntermediateField.adjoin K ({β} : Set E) = ⊤ := by
        have haeval_mem : ∀ f : Polynomial K,
            Polynomial.aeval β f ∈ IntermediateField.adjoin K ({β} : Set E) := by
          intro f
          induction f using Polynomial.induction_on' with
          | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
          | monomial d a =>
            rw [Polynomial.aeval_monomial]
            exact mul_mem (IntermediateField.algebraMap_mem _ a)
              (pow_mem (IntermediateField.mem_adjoin_simple_self K β) d)
        rw [eq_top_iff]
        intro y _
        obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
        rw [← AdjoinRoot.aeval_eq]
        exact haeval_mem f
      rw [← IntermediateField.isSeparable_top, ← htop]
      infer_instance
    let γ : E := β ^ c
    have hγ_sep : (minpoly K γ).Separable := Algebra.IsSeparable.isSeparable K γ
    -- γ^(p^(s+1)) = t
    have hγ_pow : γ ^ (p ^ (s + 1)) = algebraMap K E t := by
      have heval : Polynomial.aeval β (Polynomial.X ^ (c * p ^ (s + 1)) - Polynomial.C t) = 0 := by
        obtain ⟨h, hh⟩ := hg_dvd
        rw [hh, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at heval
      simpa [γ, pow_mul] using heval
    -- minpoly K γ divides X^(p^(s+1)) - C t, whose map to E[X] is (X - C γ)^(p^(s+1))
    have hmin_dvd : minpoly K γ ∣ Polynomial.X ^ (p ^ (s + 1)) - Polynomial.C t := by
      apply minpoly.dvd
      simp [hγ_pow]
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    have : Fact p.Prime := ⟨hp⟩
    have hmap_eq : (Polynomial.X ^ (p ^ (s + 1)) - Polynomial.C t : Polynomial K).map
        (algebraMap K E) = (Polynomial.X - Polynomial.C γ) ^ (p ^ (s + 1)) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hγ_pow]
      have hsub : (Polynomial.X - Polynomial.C γ : Polynomial E) ^ (p ^ (s + 1)) =
          Polynomial.X ^ (p ^ (s + 1)) - (Polynomial.C γ) ^ (p ^ (s + 1)) :=
        sub_pow_char_pow (Polynomial.X : Polynomial E) (Polynomial.C γ) (s + 1)
      rw [hsub, ← map_pow]
    let mE : Polynomial E := (minpoly K γ).map (algebraMap K E)
    have hmE_sep : mE.Separable := hγ_sep.map
    have hmE_dvd : mE ∣ (Polynomial.X - Polynomial.C γ) ^ (p ^ (s + 1)) := by
      rw [← hmap_eq]
      exact Polynomial.map_dvd (algebraMap K E) hmin_dvd
    have hXγ_dvd : (Polynomial.X - Polynomial.C γ) ∣ mE := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def, minpoly.aeval]
    have hXγ_prime : Prime (Polynomial.X - Polynomial.C γ : Polynomial E) :=
      (Polynomial.irreducible_X_sub_C γ).prime
    obtain ⟨u, hu⟩ := hXγ_dvd
    have hγ_int : IsIntegral K γ := Algebra.IsIntegral.isIntegral γ
    have hu_unit : IsUnit u := by
      by_contra hnotu
      have hu_dvd : u ∣ (Polynomial.X - Polynomial.C γ) ^ (p ^ (s + 1) - 1) := by
        have hpos : 1 ≤ p ^ (s + 1) := Nat.one_le_pow _ _ hp.pos
        have hpow_split : (Polynomial.X - Polynomial.C γ : Polynomial E) ^ (p ^ (s + 1)) =
            (Polynomial.X - Polynomial.C γ) *
              (Polynomial.X - Polynomial.C γ) ^ (p ^ (s + 1) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [hu, hpow_split] at hmE_dvd
        exact (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero γ)).mp hmE_dvd
      have hXγ_dvd_u : (Polynomial.X - Polynomial.C γ) ∣ u := by
        -- Any non-unit divisor of a prime power is divisible by that prime
        have hu0 : u ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hu
          exact (Polynomial.map_ne_zero (minpoly.ne_zero hγ_int)) hu
        obtain ⟨π, hπ_irred, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hu0
        have hπ_dvd_pow : π ∣ (Polynomial.X - Polynomial.C γ) ^ (p ^ (s + 1) - 1) :=
          dvd_trans hπ_dvd hu_dvd
        have hπ_dvd_lin : π ∣ (Polynomial.X - Polynomial.C γ) :=
          hπ_irred.prime.dvd_of_dvd_pow hπ_dvd_pow
        have hassoc : Associated π (Polynomial.X - Polynomial.C γ) :=
          hπ_irred.associated_of_dvd (Polynomial.irreducible_X_sub_C γ) hπ_dvd_lin
        exact dvd_trans hassoc.symm.dvd hπ_dvd
      have hsq_dvd : (Polynomial.X - Polynomial.C γ) ^ 2 ∣ mE := by
        rw [hu, pow_two]
        exact mul_dvd_mul_left _ hXγ_dvd_u
      have h21 : 2 = 1 :=
        (Polynomial.Separable.of_pow (Polynomial.irreducible_X_sub_C γ).not_isUnit (by norm_num)
          (hmE_sep.of_dvd hsq_dvd)).2
      omega
    have hmE_deg : (minpoly K γ).natDegree = 1 := by
      have h1 : mE.natDegree = (minpoly K γ).natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective _
      rw [← h1, hu, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero γ) hu_unit.ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu_unit, add_zero]
    let a : K := -(minpoly K γ).coeff 0
    have hmin_eq : minpoly K γ = Polynomial.X - Polynomial.C a := by
      have hmonic : (minpoly K γ).Monic := minpoly.monic hγ_int
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hmE_deg),
        show (minpoly K γ).coeff 1 = 1 by rw [← hmE_deg]; exact hmonic.leadingCoeff]
      simp [a, sub_eq_add_neg]
    have hγ_eq : γ = algebraMap K E a := by
      have := minpoly.aeval K γ
      rw [hmin_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at this
      exact this
    have ht_eq : t = a ^ (p ^ (s + 1)) := by
      apply (algebraMap K E).injective
      rw [map_pow, ← hγ_eq, hγ_pow]
    have ht_pow : (a ^ (p ^ s)) ^ p = t := by
      rw [← pow_mul, ← pow_succ, ← ht_eq]
    exact ht (a ^ (p ^ s)) ht_pow

end UnimodularAndSquareFree

/-! ## Section 4: Laurent Ring Regularity and Prime-Square Exclusion -/

section LaurentRing

lemma singleZeroRingHom_eq_single {K : Type*} [CommSemiring K] {G : Type*} [AddZeroClass G]
    (a : K) :
    (AddMonoidAlgebra.singleZeroRingHom (R := K) (M := G)) a =
      AddMonoidAlgebra.single (0 : G) a :=
  rfl

lemma eval₂Hom_singleZero_C {A K : Type*} [CommRing A] [CommRing K] {G : Type*} [AddCommMonoid G]
    {n : ℕ} (ψ : A →+* K) (f : Fin n → AddMonoidAlgebra K G) (a : A) :
    MvPolynomial.eval₂Hom ((AddMonoidAlgebra.singleZeroRingHom (R := K) (M := G)).comp ψ) f
      (MvPolynomial.C a) = AddMonoidAlgebra.single (0 : G) (ψ a) := by
  rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  rfl

/-- `AddMonoidAlgebra K (Fin n → ℤ)` is isomorphic to the localization of `MvPolynomial (Fin n) K`
away from `∏ i, X i`. -/
noncomputable def laurentEquivLocalizationAway (K : Type*) [Field K] (n : ℕ) :
    AddMonoidAlgebra K (Fin n → ℤ) ≃+*
      Localization.Away (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K)) := by
  let P := MvPolynomial (Fin n) K
  let prodX : P := ∏ i : Fin n, MvPolynomial.X i
  let Loc := Localization.Away prodX
  have hprodX_u : IsUnit (algebraMap P Loc prodX) :=
    IsLocalization.Away.algebraMap_isUnit prodX
  have hX_u : ∀ i : Fin n, IsUnit (algebraMap P Loc (MvPolynomial.X i)) := by
    intro i
    have hdvd : (MvPolynomial.X i : P) ∣ prodX :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact isUnit_of_dvd_unit (map_dvd (algebraMap P Loc) hdvd) hprodX_u
  let zHom : Multiplicative (Fin n → ℤ) →* Loc :=
    { toFun := fun z => ∏ i : Fin n, ((hX_u i).unit ^ (Multiplicative.toAdd z i) : Locˣ).1
      map_one' := by simp
      map_mul' := fun z₁ z₂ => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul, Finset.prod_mul_distrib] }
  let fwd : AddMonoidAlgebra K (Fin n → ℤ) →+* Loc :=
    AddMonoidAlgebra.liftNCRingHom ((algebraMap P Loc).comp MvPolynomial.C) zHom
      (fun _ _ => Commute.all _ _)
  have hfwd_single : ∀ (z : Fin n → ℤ) (a : K),
      fwd (AddMonoidAlgebra.single z a) =
        algebraMap P Loc (MvPolynomial.C a) *
          ∏ i : Fin n, ((hX_u i).unit ^ (z i) : Locˣ).1 := by
    intro z a
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single z a) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    rfl
  let evalP : P →+* AddMonoidAlgebra K (Fin n → ℤ) :=
    MvPolynomial.eval₂Hom AddMonoidAlgebra.singleZeroRingHom
      (fun i => AddMonoidAlgebra.single (Pi.single i 1) 1)
  have hevalP_prodX : evalP prodX = AddMonoidAlgebra.single (fun _ => 1) 1 := by
    have haux : ∀ s : Finset (Fin n),
        evalP (∏ i ∈ s, (MvPolynomial.X i : P)) =
          AddMonoidAlgebra.single (fun j => if j ∈ s then 1 else 0) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, map_one, Finset.notMem_empty, ↓reduceIte]
        rfl
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, map_mul, ih]
        have hXa : evalP (MvPolynomial.X a) =
            AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) a (1 : ℤ)) (1 : K) :=
          MvPolynomial.eval₂Hom_X' _ _ a
        rw [hXa, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
        ext j
        by_cases hja : j = a
        · subst hja; simp [ha]
        · simp [hja]
    have := haux Finset.univ
    simpa [prodX] using this
  have hevalP_unit : IsUnit (evalP prodX) := by
    rw [hevalP_prodX]
    refine ⟨⟨AddMonoidAlgebra.single (fun _ => 1) 1, AddMonoidAlgebra.single (fun _ => -1) 1,
      ?_, ?_⟩, rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, one_mul]
      have : (fun _ : Fin n => (1 : ℤ)) + (fun _ : Fin n => (-1 : ℤ)) = 0 := by ext i; simp
      rw [this]; rfl
    · rw [AddMonoidAlgebra.single_mul_single, one_mul]
      have : (fun _ : Fin n => (-1 : ℤ)) + (fun _ : Fin n => (1 : ℤ)) = 0 := by ext i; simp
      rw [this]; rfl
  let bwd : Loc →+* AddMonoidAlgebra K (Fin n → ℤ) :=
    IsLocalization.Away.lift prodX hevalP_unit
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers prodX)
    apply MvPolynomial.ringHom_ext
    · intro a
      change fwd (bwd (algebraMap P Loc (MvPolynomial.C a))) = algebraMap P Loc (MvPolynomial.C a)
      rw [show bwd (algebraMap P Loc (MvPolynomial.C a)) = evalP (MvPolynomial.C a) from
        IsLocalization.Away.lift_eq prodX hevalP_unit (MvPolynomial.C a : P)]
      rw [show evalP (MvPolynomial.C a : P) = AddMonoidAlgebra.single 0 a from
        (MvPolynomial.eval₂Hom_C _ _ a).trans (AddMonoidAlgebra.singleZeroRingHom_apply a),
        hfwd_single]
      simp
    · intro i
      change fwd (bwd (algebraMap P Loc (MvPolynomial.X i))) = algebraMap P Loc (MvPolynomial.X i)
      rw [show bwd (algebraMap P Loc (MvPolynomial.X i)) = evalP (MvPolynomial.X i) from
        IsLocalization.Away.lift_eq prodX hevalP_unit (MvPolynomial.X i : P)]
      rw [show evalP (MvPolynomial.X i : P) =
        AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (1 : ℤ)) (1 : K) from
        MvPolynomial.eval₂Hom_X' _ _ i, hfwd_single, map_one, map_one, one_mul]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  · apply AddMonoidAlgebra.ringHom_ext
    · intro a
      change bwd (fwd (AddMonoidAlgebra.single 0 a)) = AddMonoidAlgebra.single 0 a
      rw [hfwd_single]
      simp only [Pi.zero_apply, zpow_zero, Units.val_one, Finset.prod_const_one, mul_one]
      rw [show bwd (algebraMap P Loc (MvPolynomial.C a)) = evalP (MvPolynomial.C a) from
        IsLocalization.Away.lift_eq prodX hevalP_unit (MvPolynomial.C a : P)]
      exact (MvPolynomial.eval₂Hom_C _ _ a).trans (AddMonoidAlgebra.singleZeroRingHom_apply a)
    · intro z
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [hfwd_single, map_one, map_one, one_mul, map_prod]
      have hterm : ∀ i : Fin n, bwd ((hX_u i).unit ^ (z i) : Locˣ).1 =
          AddMonoidAlgebra.single (Pi.single i (z i)) (1 : K) := by
        intro i
        have h1 : bwd (algebraMap P Loc (MvPolynomial.X i)) =
            AddMonoidAlgebra.single (Pi.single i 1) (1 : K) := by
          rw [show bwd (algebraMap P Loc (MvPolynomial.X i)) = evalP (MvPolynomial.X i) from
            IsLocalization.Away.lift_eq prodX hevalP_unit (MvPolynomial.X i : P)]
          exact MvPolynomial.eval₂Hom_X' _ _ i
        let uSingle : (AddMonoidAlgebra K (Fin n → ℤ))ˣ :=
          ⟨AddMonoidAlgebra.single (Pi.single i 1) 1,
            AddMonoidAlgebra.single (Pi.single i (-1)) 1,
            by rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]; simp; rfl,
            by rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]; simp; rfl⟩
        have hunit_map : Units.map bwd.toMonoidHom (hX_u i).unit = uSingle := by
          apply Units.ext
          change bwd (hX_u i).unit.1 = AddMonoidAlgebra.single (Pi.single i 1) (1 : K)
          rw [(hX_u i).unit_spec]
          exact h1
        have hpow_map : bwd ((hX_u i).unit ^ (z i) : Locˣ).1 =
            ((Units.map bwd.toMonoidHom (hX_u i).unit) ^ (z i) : (AddMonoidAlgebra K (Fin n → ℤ))ˣ).1 := by
          have : (Units.map bwd.toMonoidHom ((hX_u i).unit ^ (z i))).1 =
              ((Units.map bwd.toMonoidHom (hX_u i).unit) ^ (z i)).1 := by
            rw [map_zpow]
          exact this
        rw [hpow_map, hunit_map]
        have hzpow : ∀ k : ℤ, (uSingle ^ k).1 =
              AddMonoidAlgebra.single (Pi.single i k) (1 : K) := by
          intro k
          induction k using Int.induction_on with
          | zero =>
            rw [zpow_zero, Units.val_one, Pi.single_zero]
            exact AddMonoidAlgebra.one_def
          | succ m ih =>
            rw [zpow_add_one, Units.val_mul, ih]
            change AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (m : ℤ)) (1 : K) *
              AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (1 : ℤ)) (1 : K) = _
            rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
          | pred m ih =>
            rw [zpow_sub_one, Units.val_mul, ih]
            change AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (-(m : ℤ))) (1 : K) *
              AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) i (-1 : ℤ)) (1 : K) = _
            rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
            congr 1
        exact hzpow (z i)
      simp_rw [hterm]
      have hprod : ∀ s : Finset (Fin n),
          (∏ i ∈ s, AddMonoidAlgebra.single (Pi.single i (z i)) (1 : K)) =
            AddMonoidAlgebra.single (fun j => if j ∈ s then z j else 0) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp; rfl
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul]
          congr 1; ext j
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja]
      simpa using hprod Finset.univ

lemma isRegularRing_laurent (K : Type*) [Field K] (n : ℕ) :
    IsRegularRing (AddMonoidAlgebra K (Fin n → ℤ)) := by
  have : IsRegularRing (MvPolynomial (Fin n) K) := MvPolynomial.isRegularRing_of_isRegularRing K
  have : IsRegularRing (Localization.Away (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K))) :=
    isRegularRing_of_isLocalization
      (Submonoid.powers (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K)))
      (Localization.Away (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K)))
  exact IsRegularRing.of_ringEquiv (laurentEquivLocalizationAway K n).symm

/-- Quotient of `K[ℤ^(m+1)]` by an irreducible polynomial `q(U)` in coordinate 0 (with `q(0) ≠ 0`)
is isomorphic to `AdjoinRoot q [ℤ^m]`, hence regular. -/
lemma isRegularRing_laurent_quotient_irreducible {K : Type*} [Field K] (m : ℕ)
    {q : Polynomial K} (hq : Irreducible q) (hq0 : q.coeff 0 ≠ 0) :
    let L := AddMonoidAlgebra K (Fin (m + 1) → ℤ)
    let ι : Polynomial K →+* L :=
      Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom
        (AddMonoidAlgebra.single (Pi.single 0 1) 1)
    IsRegularRing (L ⧸ Ideal.span {ι q}) := by
  intro L ι
  have : Fact (Irreducible q) := ⟨hq⟩
  let E := AdjoinRoot q
  let α : E := AdjoinRoot.root q
  have hα_ne : α ≠ 0 := by
    intro h0
    have hroot : Polynomial.aeval α q = 0 := by
      rw [show Polynomial.aeval α q = AdjoinRoot.mk q q from AdjoinRoot.aeval_eq q]
      exact AdjoinRoot.mk_self
    rw [h0] at hroot
    have h0' : algebraMap K E (q.coeff 0) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hroot
    exact hq0 ((algebraMap K E).injective (h0'.trans (map_zero _).symm))
  let uα : Eˣ := Units.mk0 α hα_ne
  let LE := AddMonoidAlgebra E (Fin m → ℤ)
  let tail : (Fin (m + 1) → ℤ) →+ (Fin m → ℤ) :=
    { toFun := fun z j => z j.succ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let zHom : Multiplicative (Fin (m + 1) → ℤ) →* LE :=
    { toFun := fun z =>
        AddMonoidAlgebra.single (tail (Multiplicative.toAdd z))
          ((uα ^ (Multiplicative.toAdd z 0) : Eˣ).1)
      map_one' := by
        change AddMonoidAlgebra.single (tail 0) ((uα ^ (0 : ℤ) : Eˣ).1) = 1
        rw [show tail 0 = 0 from rfl, zpow_zero, Units.val_one]
        exact AddMonoidAlgebra.one_def.symm
      map_mul' := fun z₁ z₂ => by
        rw [toAdd_mul, map_add, Pi.add_apply, zpow_add, Units.val_mul,
          ← AddMonoidAlgebra.single_mul_single] }
  let φ : L →+* LE :=
    AddMonoidAlgebra.liftNCRingHom
      ((AddMonoidAlgebra.singleZeroRingHom (R := E) (M := Fin m → ℤ)).comp (AdjoinRoot.of q))
      zHom (fun _ _ => Commute.all _ _)
  have hφ_single : ∀ (z : Fin (m + 1) → ℤ) (a : K),
      φ (AddMonoidAlgebra.single z a) =
        AddMonoidAlgebra.single (tail z) (AdjoinRoot.of q a * (uα ^ (z 0) : Eˣ).1) := by
    intro z a
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single z a) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single, RingHom.comp_apply]
    change AddMonoidAlgebra.single 0 (AdjoinRoot.of q a) *
      AddMonoidAlgebra.single (tail z) ((uα ^ (z 0) : Eˣ).1) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
  have hφ_ι : ∀ r : Polynomial K,
      φ (ι r) = AddMonoidAlgebra.single 0 (AdjoinRoot.mk q r) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂, ← AddMonoidAlgebra.single_add, map_add]
    | monomial k a =>
      have hιm : ι (Polynomial.monomial k a) =
          AddMonoidAlgebra.single (Pi.single 0 (k : ℤ)) a := by
        simp only [ι, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
        have hpow : ∀ n : ℕ, (AddMonoidAlgebra.single (Pi.single 0 (1 : ℤ)) (1 : K) : L) ^ n =
            AddMonoidAlgebra.single (Pi.single 0 (n : ℤ)) 1 := by
          intro n
          induction n with
          | zero => simp; rfl
          | succ n ihn =>
            rw [pow_succ, ihn, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
            simp
        rw [hpow k, singleZeroRingHom_eq_single,
          AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [hιm, hφ_single]
      have htail0 : tail (Pi.single 0 (k : ℤ)) = 0 := by
        ext j; simp [tail]
      rw [htail0, Pi.single_eq_same, zpow_natCast]
      congr 1
      change AdjoinRoot.of q a * α ^ k = AdjoinRoot.mk q (Polynomial.monomial k a)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rfl
  -- Surjectivity of φ
  have hφ_surj : Function.Surjective φ := by
    intro y
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero φ⟩
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨x₁, rfl⟩ := ih₁
      obtain ⟨x₂, rfl⟩ := ih₂
      exact ⟨x₁ + x₂, map_add φ x₁ x₂⟩
    | single w c =>
      obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective c
      let liftW : Fin (m + 1) → ℤ := Fin.cons 0 w
      refine ⟨AddMonoidAlgebra.single liftW 1 * ι r, ?_⟩
      rw [map_mul, hφ_single, hφ_ι, AddMonoidAlgebra.single_mul_single, add_zero]
      have htl : tail liftW = w := by ext j; simp [tail, liftW]
      have h0 : liftW 0 = 0 := rfl
      rw [htl, h0, map_one, zpow_zero, Units.val_one, mul_one, one_mul]
  -- Kernel of φ is Ideal.span {ι q}
  have hφ_ker : RingHom.ker φ = Ideal.span {ι q} := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      classical
      let N : ℕ := f.coeff.support.sup (fun z => (-z 0).toNat)
      let shift : L := AddMonoidAlgebra.single (Pi.single 0 (N : ℤ)) 1
      let shiftInv : L := AddMonoidAlgebra.single (Pi.single 0 (-(N : ℤ))) 1
      have hshift_mul : shiftInv * shift = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
        simp; rfl
      let g : L := shift * f
      have hg_ker : φ g = 0 := by rw [map_mul, hf, mul_zero]
      have hg_nonneg : ∀ z ∈ g.coeff.support, 0 ≤ z 0 := by
        intro z hz
        rw [Finsupp.mem_support_iff] at hz
        have hcoeff : g.coeff z = f.coeff (z - Pi.single 0 (N : ℤ)) := by
          simp only [g, shift]
          rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
          congr 1; ext j; simp [sub_eq_add_neg, add_comm]
        rw [hcoeff] at hz
        have hmem : z - Pi.single (M := fun _ : Fin (m + 1) => ℤ) 0 (N : ℤ) ∈ f.coeff.support :=
          Finsupp.mem_support_iff.mpr hz
        have hle : (-(z - Pi.single (M := fun _ : Fin (m + 1) => ℤ) 0 (N : ℤ)) 0).toNat ≤ N :=
          Finset.le_sup (f := fun z' => (-z' 0).toNat) hmem
        simp only [Pi.sub_apply, Pi.single_eq_same] at hle
        omega
      -- Group g by tail w : Fin m → ℤ
      let W : Finset (Fin m → ℤ) := g.coeff.support.image tail
      let slice : (Fin m → ℤ) → Polynomial K := fun w =>
        ∑ z ∈ g.coeff.support.filter (fun z => tail z = w),
          Polynomial.monomial (z 0).toNat (g.coeff z)
      have hg_sum : g = ∑ w ∈ W, AddMonoidAlgebra.single (Fin.cons 0 w) 1 * ι (slice w) := by
        have h1 : g = ∑ z ∈ g.coeff.support, AddMonoidAlgebra.single z (g.coeff z) :=
          (AddMonoidAlgebra.sum_coeff_single g).symm
        rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := tail)
          (fun z hz => Finset.mem_image_of_mem tail hz)]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [slice, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hz_supp : z ∈ g.coeff.support := (Finset.mem_filter.mp hz).1
        have hz_tail : tail z = w := (Finset.mem_filter.mp hz).2
        have hz0 : 0 ≤ z 0 := hg_nonneg z hz_supp
        have hιm : ι (Polynomial.monomial (z 0).toNat (g.coeff z)) =
            AddMonoidAlgebra.single (Pi.single 0 (z 0)) (g.coeff z) := by
          simp only [ι, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
          have hpow : ∀ n : ℕ, (AddMonoidAlgebra.single (Pi.single 0 (1 : ℤ)) (1 : K) : L) ^ n =
              AddMonoidAlgebra.single (Pi.single 0 (n : ℤ)) 1 := by
            intro n
            induction n with
            | zero => simp; rfl
            | succ n ihn =>
              rw [pow_succ, ihn, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
              simp
          rw [hpow, Int.toNat_of_nonneg hz0, singleZeroRingHom_eq_single,
            AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [hιm, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          have : z j.succ = w j := congrFun hz_tail j
          simp [this]
      -- Each slice w maps to 0 in AdjoinRoot q, so q ∣ slice w
      have hslice_dvd : ∀ w ∈ W, q ∣ slice w := by
        intro w hw
        have hmk0 : AdjoinRoot.mk q (slice w) = 0 := by
          have hcoeff_w : (φ g).coeff w = AdjoinRoot.mk q (slice w) := by
            rw [hg_sum, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
            have hterm : ∀ w' ∈ W,
                (φ (AddMonoidAlgebra.single (Fin.cons 0 w') 1 * ι (slice w'))).coeff w =
                  if w' = w then AdjoinRoot.mk q (slice w') else 0 := by
              intro w' _
              rw [map_mul, hφ_single, hφ_ι, AddMonoidAlgebra.single_mul_single, add_zero]
              have htl : tail (Fin.cons 0 w') = w' := by ext j; simp [tail]
              rw [htl, Fin.cons_zero, map_one, zpow_zero, Units.val_one, mul_one, one_mul,
                AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' W w, if_pos hw]
          rw [← hcoeff_w, hg_ker]; simp
        exact (AdjoinRoot.mk_eq_zero).mp hmk0
      have hg_mem : g ∈ Ideal.span {ι q} := by
        rw [hg_sum]
        refine Ideal.sum_mem _ fun w hw => ?_
        obtain ⟨h, hh⟩ := hslice_dvd w hw
        rw [hh, map_mul, ← mul_assoc, mul_comm _ (ι q), mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      have hf_eq : f = shiftInv * g := by
        simp only [g, ← mul_assoc, hshift_mul, one_mul]
      rw [hf_eq]
      exact Ideal.mul_mem_left _ _ hg_mem
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hφ_ι, AdjoinRoot.mk_self,
        AddMonoidAlgebra.single_zero]
  let e : (L ⧸ Ideal.span {ι q}) ≃+* LE :=
    (Ideal.quotientEquivAlgOfEq L hφ_ker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hφ_surj)
  have : IsRegularRing LE := isRegularRing_laurent E m
  exact IsRegularRing.of_ringEquiv e.symm

/-- In the Laurent ring `K[ℤ^n]` (`CharP K p`, `p` prime, `p ∣ e i`, `tK ∉ K^p`),
`X^e - tK` never lies in `m_{L_q}²` for any prime `q` of `K[ℤ^n]` containing it. -/
theorem laurent_not_mem_prime_sq {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {n : ℕ} (hn : 0 < n) (e : Fin n → ℕ) (he : ∀ i, 0 < e i) (hpe : ∀ i, p ∣ e i)
    {tK : K} (htK : ∀ a : K, a ^ p ≠ tK)
    (qL : Ideal (AddMonoidAlgebra K (Fin n → ℤ))) [qL.IsPrime]
    (hfL : (AddMonoidAlgebra.single (fun i => (e i : ℤ)) 1 - AddMonoidAlgebra.single 0 tK) ∈ qL) :
    algebraMap (AddMonoidAlgebra K (Fin n → ℤ)) (Localization.AtPrime qL)
      (AddMonoidAlgebra.single (fun i => (e i : ℤ)) 1 - AddMonoidAlgebra.single 0 tK) ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime qL)) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  let L := AddMonoidAlgebra K (Fin (m + 1) → ℤ)
  have : IsRegularRing L := isRegularRing_laurent K (m + 1)
  -- Factor g = gcd_i e_i = c * p^r with ¬ p ∣ c
  let g : ℕ := Finset.univ.gcd e
  have hg_pos : 0 < g := by
    have hne : g ≠ 0 := by
      intro h0
      have hdvd : g ∣ e 0 := Finset.gcd_dvd (Finset.mem_univ 0)
      rw [h0, zero_dvd_iff] at hdvd
      exact (he 0).ne' hdvd
    exact Nat.pos_of_ne_zero hne
  have : Fact p.Prime := ⟨hp⟩
  let r : ℕ := padicValNat p g
  have hpr_dvd : p ^ r ∣ g := pow_padicValNat_dvd
  let c : ℕ := g / p ^ r
  have hg_eq : g = c * p ^ r := (Nat.div_mul_cancel hpr_dvd).symm
  have hc_not_dvd : ¬ p ∣ c := by
    intro hpc
    have h1 : p ^ (r + 1) ∣ g := by
      obtain ⟨k, hk⟩ := hpc
      refine ⟨k, ?_⟩
      rw [hg_eq, hk, pow_succ]; ring
    have hle : r + 1 ≤ r := (padicValNat_dvd_iff_le hg_pos.ne').mp h1
    omega
  -- Primitive exponent vector e' i = (e i / g : ℤ)
  let e' : Fin (m + 1) → ℤ := fun i => ((e i / g : ℕ) : ℤ)
  have he_eq : ∀ i : Fin (m + 1), e i = g * (e i / g) := fun i =>
    (Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm
  have he'_gcd : Finset.univ.gcd (fun i => (e' i).natAbs) = 1 := by
    have hmul : ∀ i : Fin (m + 1), e i = g * (e' i).natAbs := by
      intro i
      dsimp only [e']
      rw [Int.natAbs_natCast]
      exact he_eq i
    have hgd : g = g * Finset.univ.gcd (fun i => (e' i).natAbs) := by
      change Finset.univ.gcd (fun i => e i) = _
      simp_rw [hmul]
      rw [Finset.gcd_mul_left, normalize_eq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by omega)
  obtain ⟨σ, hσ⟩ := exists_addEquiv_fin_int_single_zero m e' he'_gcd
  have hσe : σ (fun i => (e i : ℤ)) = Pi.single 0 ((c * p ^ r : ℕ) : ℤ) := by
    have hv : (fun i => (e i : ℤ)) = (g : ℤ) • e' := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, e']
      exact_mod_cast he_eq i
    rw [hv, map_zsmul, hσ, hg_eq]
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  -- Transport along the Laurent automorphism eDom = domCongr σ
  let eDom : L ≃+* L := (AddMonoidAlgebra.domCongr K K σ).toRingEquiv
  let qL' : Ideal L := qL.map eDom.toRingHom
  have : qL'.IsPrime := Ideal.map_isPrime_of_equiv eDom
  let ι : Polynomial K →+* L :=
    Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom
      (AddMonoidAlgebra.single (Pi.single 0 1) 1)
  let P : Polynomial K := Polynomial.X ^ (c * p ^ r) - Polynomial.C tK
  have heDomf : eDom (AddMonoidAlgebra.single (fun i => (e i : ℤ)) 1 - AddMonoidAlgebra.single 0 tK) =
      ι P := by
    rw [map_sub]
    have h1 : eDom (AddMonoidAlgebra.single (fun i => (e i : ℤ)) (1 : K)) =
        AddMonoidAlgebra.single (Pi.single 0 ((c * p ^ r : ℕ) : ℤ)) 1 := by
      change (AddMonoidAlgebra.domCongr K K σ) _ = _
      rw [AddMonoidAlgebra.domCongr_single, hσe]
    have h2 : eDom (AddMonoidAlgebra.single (0 : Fin (m + 1) → ℤ) tK) =
        AddMonoidAlgebra.single 0 tK := by
      change (AddMonoidAlgebra.domCongr K K σ) _ = _
      rw [AddMonoidAlgebra.domCongr_single, map_zero]
    rw [h1, h2]
    simp only [P, ι, map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    have hpow : ∀ k : ℕ, (AddMonoidAlgebra.single (Pi.single 0 (1 : ℤ)) (1 : K) : L) ^ k =
        AddMonoidAlgebra.single (Pi.single 0 (k : ℤ)) 1 := by
      intro k
      induction k with
      | zero => simp; rfl
      | succ k ihk =>
        rw [pow_succ, ihk, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
        simp
    rw [hpow]
    rfl
  -- If fL ∈ m_{L_{qL}}², then ι P ∈ m_{L_{qL'}}²
  intro hmem2
  let eLoc : Localization.AtPrime qL ≃+* Localization.AtPrime qL' :=
    IsLocalization.ringEquivOfRingEquiv (M := qL.primeCompl) (T := qL'.primeCompl)
      (Localization.AtPrime qL) (Localization.AtPrime qL') eDom
      (by
        ext x
        simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
        constructor
        · rintro ⟨y, hy, rfl⟩ hmem
          exact hy ((Ideal.mem_map_iff_of_surjective _ eDom.surjective).mp hmem |> fun ⟨z, hz, hEq⟩ =>
            eDom.injective hEq ▸ hz)
        · intro hx
          refine ⟨eDom.symm x, fun hy => hx ?_, eDom.apply_symm_apply x⟩
          have hmem : eDom (eDom.symm x) ∈ qL' := Ideal.mem_map_of_mem eDom.toRingHom hy
          rwa [eDom.apply_symm_apply] at hmem)
  have hmem2' : algebraMap L (Localization.AtPrime qL') (ι P) ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime qL')) ^ 2 := by
    have h1 : eLoc (algebraMap L (Localization.AtPrime qL)
        (AddMonoidAlgebra.single (fun i => (e i : ℤ)) 1 - AddMonoidAlgebra.single 0 tK)) =
        algebraMap L (Localization.AtPrime qL') (ι P) := by
      rw [← heDomf]
      exact IsLocalization.ringEquivOfRingEquiv_eq _ _
    rw [← h1]
    have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime qL)).map eLoc.toRingHom =
        IsLocalRing.maximalIdeal (Localization.AtPrime qL') :=
      IsLocalRing.map_ringEquiv_maximalIdeal eLoc
    rw [← hmax, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hmem2
  have hιP_mem : ι P ∈ qL' := by
    rw [← heDomf]
    exact Ideal.mem_map_of_mem _ hfL
  -- Pull back qL' to the PID K[X]
  let p₀ : Ideal (Polynomial K) := qL'.comap ι
  have : p₀.IsPrime := Ideal.IsPrime.comap ι
  have hP_mem : P ∈ p₀ := hιP_mem
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff0 : P.coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc_pos : 0 < c * p ^ r := by
      have : g ≠ 0 := hg_pos.ne'
      rw [hg_eq] at this
      exact Nat.pos_of_ne_zero this
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
      if_neg hc_pos.ne, zero_sub, neg_eq_zero] at hcoeff0
    exact htK 0 (by rw [zero_pow hp.ne_zero, hcoeff0])
  obtain ⟨q, hq_gen⟩ := IsPrincipalIdealRing.principal p₀
  change p₀ = Ideal.span {q} at hq_gen
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hq_gen
    exact hP_ne (by simpa [hq_gen] using hP_mem)
  have hq_prime : Prime q :=
    (Ideal.span_singleton_prime hq_ne).mp (hq_gen ▸ inferInstance)
  have hq_irred : Irreducible q := hq_prime.irreducible
  have hq_dvd_P : q ∣ P := by
    rw [← Ideal.mem_span_singleton, ← hq_gen]
    exact hP_mem
  have hq_not_sq : ¬ q ^ 2 ∣ P := not_sq_dvd_X_pow_sub_C hp hc_not_dvd htK q hq_irred
  obtain ⟨h, hP_eq⟩ := hq_dvd_P
  have hq_not_dvd_h : ¬ q ∣ h := fun hqh => hq_not_sq (by
    obtain ⟨k, rfl⟩ := hqh
    exact ⟨k, by rw [hP_eq, pow_two]; ring⟩)
  have hh_not_p₀ : h ∉ p₀ := by
    rw [hq_gen, Ideal.mem_span_singleton]
    exact hq_not_dvd_h
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h0
    have hX_dvd_q : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr h0
    have hX_dvd_P : Polynomial.X ∣ P := dvd_trans hX_dvd_q ⟨h, hP_eq⟩
    have hP0 : P.coeff 0 = 0 := Polynomial.X_dvd_iff.mp hX_dvd_P
    have hc_pos : 0 < c * p ^ r := Nat.pos_of_ne_zero (hg_eq ▸ hg_pos.ne')
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
      if_neg hc_pos.ne, zero_sub, neg_eq_zero] at hP0
    exact htK 0 (by rw [zero_pow hp.ne_zero, hP0])
  -- L ⧸ (ι q) is regular, so ι q ∉ m_{L_{qL'}}²
  have hreg_q : IsRegularRing (L ⧸ Ideal.span {ι q}) :=
    isRegularRing_laurent_quotient_irreducible m hq_irred hq0
  have hιq_ne : ι q ≠ 0 := by
    intro h0
    have hι_inj : Function.Injective ι := by
      intro f₁ f₂ hEq
      ext k
      have hcoeff : ∀ f : Polynomial K, (ι f).coeff (Pi.single 0 (k : ℤ)) = f.coeff k := by
        intro f
        induction f using Polynomial.induction_on' with
        | add a b iha ihb =>
          rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, iha, ihb]
        | monomial d a =>
          have hιm : ι (Polynomial.monomial d a) =
              AddMonoidAlgebra.single (Pi.single 0 (d : ℤ)) a := by
            simp only [ι, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
            have hpow : ∀ j : ℕ, (AddMonoidAlgebra.single (Pi.single 0 (1 : ℤ)) (1 : K) : L) ^ j =
                AddMonoidAlgebra.single (Pi.single 0 (j : ℤ)) 1 := by
              intro j
              induction j with
              | zero => simp; rfl
              | succ j ihj =>
                rw [pow_succ, ihj, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
                simp
            rw [hpow d, singleZeroRingHom_eq_single,
              AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
          rw [hιm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
          by_cases hdk : d = k
          · subst hdk; simp
          · have hne : Pi.single (M := fun _ : Fin (m + 1) => ℤ) 0 (d : ℤ) ≠
                Pi.single (M := fun _ : Fin (m + 1) => ℤ) 0 (k : ℤ) := by
              intro heq
              have := congrFun heq 0
              simp at this
              exact hdk this
            simp [hne, hdk]
      rw [← hcoeff f₁, ← hcoeff f₂, hEq]
    exact hq_ne (hι_inj (h0.trans (map_zero ι).symm))
  have : IsDomain L := inferInstance
  have hιq_nzd : ι q ∈ nonZeroDivisors L := mem_nonZeroDivisors_of_ne_zero hιq_ne
  have hιq_mem : ι q ∈ qL' := by
    change q ∈ p₀
    rw [hq_gen]
    exact Ideal.subset_span (Set.mem_singleton q)
  have hιq_not2 : algebraMap L (Localization.AtPrime qL') (ι q) ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime qL')) ^ 2 :=
    (isRegularRing_quotient_span_singleton_iff hιq_nzd).mp hreg_q qL' hιq_mem
  -- Yet ι P = ι q * ι h and ι h ∉ qL' is a unit in L_{qL'}, contradiction!
  have hιh_u : IsUnit (algebraMap L (Localization.AtPrime qL') (ι h)) :=
    IsLocalization.map_units (Localization.AtPrime qL') (⟨ι h, hh_not_p₀⟩ : qL'.primeCompl)
  rw [hP_eq, map_mul, map_mul] at hmem2'
  have hιq_mem2 : algebraMap L (Localization.AtPrime qL') (ι q) ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime qL')) ^ 2 := by
    have := Ideal.mul_mem_right (hιh_u.unit⁻¹ : (Localization.AtPrime qL')ˣ).1 _ hmem2'
    rwa [mul_assoc, hιh_u.mul_val_inv, mul_one] at this
  exact hιq_not2 hιq_mem2

end LaurentRing

/-! ## Section 5: Binomial Expansion Helpers, Laurent Map, and Main Theorem -/

section MainAssembly

/-- In a local ring `R` where prime `p` lies in `maximalIdeal R`, for `u, a, t : R` with
`u ^ p - t ∈ maximalIdeal R` and `t - a ^ p ∈ maximalIdeal R`, we have
`(u ^ p - t) - (a ^ p - t) ∈ (maximalIdeal R) ^ 2`. -/
lemma pow_sub_sub_pow_sub_mem_sq {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ} (hp : p.Prime)
    (hp_mem : (p : R) ∈ IsLocalRing.maximalIdeal R) {u a t : R}
    (hu : u ^ p - t ∈ IsLocalRing.maximalIdeal R)
    (ha : t - a ^ p ∈ IsLocalRing.maximalIdeal R) :
    (u ^ p - t) - (a ^ p - t) ∈ (IsLocalRing.maximalIdeal R) ^ 2 := by
  let m := IsLocalRing.maximalIdeal R
  let g : R := u - a
  have hgp_eq : u ^ p - a ^ p =
      g ^ p + ∑ k ∈ Finset.Ioo 0 p, (p.choose k : R) * a ^ (p - k) * g ^ k := by
    have hbin : (g + a) ^ p = ∑ k ∈ Finset.range (p + 1), g ^ k * a ^ (p - k) * (p.choose k : R) :=
      add_pow g a p
    have hga : g + a = u := sub_add_cancel u a
    rw [hga] at hbin
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      mul_one] at hbin
    have hrange : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      have hp_pos := hp.pos
      omega
    rw [hrange, Finset.sum_insert (by simp), pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right,
      Nat.cast_one, mul_one] at hbin
    have hsum_eq : ∑ k ∈ Finset.Ioo 0 p, g ^ k * a ^ (p - k) * (p.choose k : R) =
        ∑ k ∈ Finset.Ioo 0 p, (p.choose k : R) * a ^ (p - k) * g ^ k :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq] at hbin
    linear_combination hbin
  have hgp_mem : g ^ p ∈ m := by
    have hup_ap : u ^ p - a ^ p ∈ m := by
      have := Ideal.add_mem m hu ha
      simpa [sub_add_sub_cancel] using this
    -- Also every middle binomial term is divisible by p ∈ m
    have hmid : ∑ k ∈ Finset.Ioo 0 p, (p.choose k : R) * a ^ (p - k) * g ^ k ∈ m := by
      refine Ideal.sum_mem m fun k hk => ?_
      have hk0 : k ≠ 0 := (Finset.mem_Ioo.mp hk).1.ne'
      have hkp : k < p := (Finset.mem_Ioo.mp hk).2
      obtain ⟨c, hc⟩ := hp.dvd_choose_self hk0 hkp
      have hch : (p.choose k : R) ∈ m := by
        rw [hc, Nat.cast_mul]
        exact Ideal.mul_mem_right _ m hp_mem
      exact Ideal.mul_mem_right _ m (Ideal.mul_mem_right _ m hch)
    have : g ^ p = (u ^ p - a ^ p) -
        ∑ k ∈ Finset.Ioo 0 p, (p.choose k : R) * a ^ (p - k) * g ^ k := by
      linear_combination -hgp_eq
    rw [this]
    exact Ideal.sub_mem m hup_ap hmid
  have hg_mem : g ∈ m := (IsLocalRing.maximalIdeal.isMaximal R).isPrime.mem_of_pow_mem p hgp_mem
  have hgp2 : g ^ p ∈ m ^ 2 := by
    have hp2 : 2 ≤ p := hp.two_le
    have hsplit : p = 2 + (p - 2) := by omega
    rw [hsplit, pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hg_mem 2)
  have hmid2 : ∑ k ∈ Finset.Ioo 0 p, (p.choose k : R) * a ^ (p - k) * g ^ k ∈ m ^ 2 := by
    refine Ideal.sum_mem (m ^ 2) fun k hk => ?_
    have hk_pos : 0 < k := (Finset.mem_Ioo.mp hk).1
    have hkp : k < p := (Finset.mem_Ioo.mp hk).2
    obtain ⟨c, hc⟩ := hp.dvd_choose_self hk_pos.ne' hkp
    have hch : (p.choose k : R) ∈ m := by
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ m hp_mem
    have hgk : g ^ k ∈ m := Ideal.pow_mem_of_mem m hg_mem k hk_pos
    have : (p.choose k : R) * a ^ (p - k) * g ^ k =
        a ^ (p - k) * ((p.choose k : R) * g ^ k) := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul hch hgk)
  have hdiff : (u ^ p - t) - (a ^ p - t) = u ^ p - a ^ p := by ring
  rw [hdiff, hgp_eq]
  exact Ideal.add_mem _ hgp2 hmid2

/-- Generic pushforward of a prime `Q` in `A[X_0,...,X_{n-1}]` (with `Q.comap C = P` and
`∀ i, X i ∉ Q`) to the Laurent ring `K[ℤ^n]` over any fraction field `K` of `A/P` is prime and
contracts back to `Q`. Abstracting over `(K, ψ)` avoids unfolding `ResidueField (Localization.AtPrime P)`. -/
lemma laurent_map_isPrime_and_comap_aux {A : Type*} [CommRing A] {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) A)) [Q.IsPrime]
    (P : Ideal A) [P.IsPrime] (hP : P = Q.comap MvPolynomial.C)
    (hX : ∀ i : Fin n, MvPolynomial.X i ∉ Q)
    (K : Type*) [Field K] (ψ : A →+* K)
    (hker_ψ : ∀ a : A, ψ a = 0 ↔ a ∈ P)
    (hK_frac : ∀ c : K, ∃ (a : A) (s : P.primeCompl), ψ s.1 * c = ψ a) :
    let L := AddMonoidAlgebra K (Fin n → ℤ)
    let φL : MvPolynomial (Fin n) A →+* L :=
      MvPolynomial.eval₂Hom (AddMonoidAlgebra.singleZeroRingHom.comp ψ)
        (fun i => AddMonoidAlgebra.single (Pi.single i 1) 1)
    (Q.map φL).IsPrime ∧ (Q.map φL).comap φL = Q := by
  intro L φL
  -- Unit elements in L of the form φL(C s * (∏ X_i)^N)
  have hprod_single : ∀ N : ℕ,
      φL ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) A)) ^ N) =
        AddMonoidAlgebra.single (fun _ => (N : ℤ)) 1 := by
    have h1 : φL (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) A)) =
        AddMonoidAlgebra.single (fun _ => 1) 1 := by
      have haux : ∀ s : Finset (Fin n),
          φL (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) A)) =
            AddMonoidAlgebra.single (fun j => if j ∈ s then 1 else 0) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty, map_one, Finset.notMem_empty, ↓reduceIte]; exact AddMonoidAlgebra.one_def
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, map_mul, ih]
          have hXa : φL (MvPolynomial.X a) =
              AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) a (1 : ℤ)) (1 : K) :=
            MvPolynomial.eval₂Hom_X' _ _ a
          rw [hXa, AddMonoidAlgebra.single_mul_single, one_mul]
          congr 1; ext j
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja]
      have := haux Finset.univ
      simpa using this
    intro N
    rw [map_pow, h1]
    induction N with
    | zero => simp only [pow_zero, Nat.cast_zero]; exact AddMonoidAlgebra.one_def
    | succ N ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
  have hdenom_unit : ∀ (s : P.primeCompl) (N : ℕ),
      IsUnit (φL (MvPolynomial.C s.1 * (∏ i : Fin n, MvPolynomial.X i) ^ N)) := by
    intro s N
    rw [map_mul, hprod_single N]
    have hψs : ψ s.1 ≠ 0 := fun h0 => s.2 ((hker_ψ s.1).mp h0)
    have hCs : φL (MvPolynomial.C s.1) = AddMonoidAlgebra.single 0 (ψ s.1) :=
      eval₂Hom_singleZero_C ψ _ s.1
    rw [hCs, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    refine ⟨⟨AddMonoidAlgebra.single (fun _ => (N : ℤ)) (ψ s.1),
      AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (ψ s.1)⁻¹, ?_, ?_⟩, rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, mul_inv_cancel₀ hψs]
      have : (fun _ : Fin n => (N : ℤ)) + (fun _ : Fin n => -(N : ℤ)) = 0 := by ext j; simp
      rw [this]; rfl
    · rw [AddMonoidAlgebra.single_mul_single, inv_mul_cancel₀ hψs]
      have : (fun _ : Fin n => -(N : ℤ)) + (fun _ : Fin n => (N : ℤ)) = 0 := by ext j; simp
      rw [this]; rfl
  -- Denominator clearing for any g ∈ L
  have hclear : ∀ g : L, ∃ (s : P.primeCompl) (N : ℕ) (h : MvPolynomial (Fin n) A),
      φL (MvPolynomial.C s.1 * (∏ i : Fin n, MvPolynomial.X i) ^ N) * g = φL h := by
    intro g
    classical
    choose a_fn s_fn hs_fn using fun z => hK_frac (g.coeff z)
    let S : P.primeCompl := ∏ z ∈ g.coeff.support, s_fn z
    let N : ℕ := g.coeff.support.sup (fun z => Finset.univ.sup (fun i : Fin n => (-z i).toNat))
    let h : MvPolynomial (Fin n) A :=
      ∑ z ∈ g.coeff.support,
        MvPolynomial.C ((∏ z' ∈ g.coeff.support.erase z, (s_fn z').1) * a_fn z) *
          ∏ i : Fin n, MvPolynomial.X i ^ (z i + (N : ℤ)).toNat
    refine ⟨S, N, h, ?_⟩
    have hg_sum : g = ∑ z ∈ g.coeff.support, AddMonoidAlgebra.single z (g.coeff z) :=
      (AddMonoidAlgebra.sum_coeff_single g).symm
    conv_lhs => rw [hg_sum, Finset.mul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [map_mul, hprod_single N]
    have hC_s : φL (MvPolynomial.C S.1) = AddMonoidAlgebra.single 0 (ψ S.1) :=
      eval₂Hom_singleZero_C ψ _ S.1
    rw [hC_s, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
      AddMonoidAlgebra.single_mul_single]
    have hS_split : ψ S.1 * g.coeff z = ψ ((∏ z' ∈ g.coeff.support.erase z, (s_fn z').1) * a_fn z) := by
      have hprod : (S.1 : A) = (∏ z' ∈ g.coeff.support.erase z, (s_fn z').1) * (s_fn z).1 := by
        rw [show S.1 = ∏ z' ∈ g.coeff.support, (s_fn z').1 by simp [S]]
        rw [mul_comm, Finset.mul_prod_erase g.coeff.support (fun z' => (s_fn z').1) hz]
      rw [hprod, map_mul, map_mul, mul_assoc, hs_fn z]
    rw [hS_split]
    have hN_ge : ∀ i : Fin n, 0 ≤ z i + (N : ℤ) := by
      intro i
      have h1 : (-z i).toNat ≤ Finset.univ.sup (fun j : Fin n => (-z j).toNat) :=
        Finset.le_sup (f := fun j : Fin n => (-z j).toNat) (Finset.mem_univ i)
      have h2 : Finset.univ.sup (fun j : Fin n => (-z j).toNat) ≤ N :=
        Finset.le_sup (f := fun z' => Finset.univ.sup (fun j : Fin n => (-z' j).toNat)) hz
      omega
    have hmono : φL (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) A) ^
        (z i + (N : ℤ)).toNat) =
        AddMonoidAlgebra.single (fun i => (N : ℤ) + z i) 1 := by
      have haux : ∀ s : Finset (Fin n),
          φL (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) A) ^
              (z i + (N : ℤ)).toNat) =
            AddMonoidAlgebra.single (fun j => if j ∈ s then (N : ℤ) + z j else 0) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp; rfl
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, map_mul, map_pow, ih]
          have hpow : ∀ k : ℕ, (AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : K) : L) ^ k =
              AddMonoidAlgebra.single (Pi.single a (k : ℤ)) 1 := by
            intro k
            induction k with
            | zero => simp; rfl
            | succ k ihk =>
              rw [pow_succ, ihk, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
              simp
          have hXa : φL (MvPolynomial.X a) =
              AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) a (1 : ℤ)) (1 : K) :=
            MvPolynomial.eval₂Hom_X' _ _ a
          rw [hXa, hpow, Int.toNat_of_nonneg (hN_ge a), AddMonoidAlgebra.single_mul_single, one_mul]
          congr 1; ext j
          by_cases hja : j = a
          · subst hja; simp [ha, add_comm]
          · simp [hja]
      simpa using haux Finset.univ
    rw [map_mul φL, hmono, eval₂Hom_singleZero_C ψ _ _,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rfl
  -- Kernel of φL lies in Q (in fact equals P.map C)
  have hker_φL : ∀ h : MvPolynomial (Fin n) A, φL h = 0 → h ∈ Q := by
    intro h hh
    have hcoeff_φ : ∀ d : Fin n →₀ ℕ,
        (φL h).coeff (fun i => (d i : ℤ)) = ψ (h.coeff d) := by
      intro d
      conv_lhs => rw [h.as_sum]
      rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ d' ∈ h.support,
          (φL (MvPolynomial.monomial d' (h.coeff d'))).coeff (fun i => (d i : ℤ)) =
            if d' = d then ψ (h.coeff d') else 0 := by
        intro d' _
        rw [MvPolynomial.monomial_eq, map_mul]
        have hprod : φL (∏ i ∈ d'.support, (MvPolynomial.X i : MvPolynomial (Fin n) A) ^ d' i) =
            AddMonoidAlgebra.single (fun i => (d' i : ℤ)) 1 := by
          have haux : ∀ s : Finset (Fin n),
              φL (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) A) ^ d' i) =
                AddMonoidAlgebra.single (fun j => if j ∈ s then (d' j : ℤ) else 0) 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp; rfl
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, map_mul, map_pow, ih]
              have hpow : ∀ k : ℕ, (AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : K) : L) ^ k =
                  AddMonoidAlgebra.single (Pi.single a (k : ℤ)) 1 := by
                intro k
                induction k with
                | zero => simp; rfl
                | succ k ihk =>
                  rw [pow_succ, ihk, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
                  simp
              have hXa : φL (MvPolynomial.X a) =
                  AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n => ℤ) a (1 : ℤ)) (1 : K) :=
                MvPolynomial.eval₂Hom_X' _ _ a
              rw [hXa, hpow, AddMonoidAlgebra.single_mul_single, one_mul]
              congr 1; ext j
              by_cases hja : j = a
              · subst hja; simp [ha]
              · simp [hja]
          rw [haux]
          congr 1; ext j
          by_cases hj : j ∈ d'.support
          · simp [hj]
          · simp [hj, Finsupp.notMem_support_iff.mp hj]
        rw [Finsupp.prod, hprod, eval₂Hom_singleZero_C ψ _ _,
          AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hdd : d' = d
        · subst hdd; simp
        · have hne : (fun i => (d' i : ℤ)) ≠ (fun i => (d i : ℤ)) := by
            intro heq
            apply hdd
            ext i
            have := congrFun heq i
            exact_mod_cast this
          simp [hne, hdd]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' h.support d]
      split_ifs with hd
      · rfl
      · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
    rw [h.as_sum]
    refine Ideal.sum_mem Q fun d _ => ?_
    have h0 : ψ (h.coeff d) = 0 := by rw [← hcoeff_φ d, hh]; simp
    have hP_mem : h.coeff d ∈ P := (hker_ψ _).mp h0
    rw [MvPolynomial.monomial_eq, mul_comm]
    exact Ideal.mul_mem_left Q _ (by rwa [← Ideal.mem_comap, ← hP])
  -- Characterization of membership in Q.map φL
  have hmem_map : ∀ g : L, g ∈ Q.map φL ↔
      ∃ (s : P.primeCompl) (N : ℕ) (q : MvPolynomial (Fin n) A),
        q ∈ Q ∧ φL (MvPolynomial.C s.1 * (∏ i : Fin n, MvPolynomial.X i) ^ N) * g = φL q := by
    intro g
    constructor
    · intro hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨1, 0, q, hq, by simp⟩
      · exact ⟨1, 0, 0, Ideal.zero_mem Q, by simp⟩
      · rintro g₁ g₂ _ _ ⟨s₁, N₁, q₁, hq₁, hEq₁⟩ ⟨s₂, N₂, q₂, hq₂, hEq₂⟩
        set d₁ : MvPolynomial (Fin n) A := MvPolynomial.C s₁.1 * (∏ i : Fin n, MvPolynomial.X i) ^ N₁
        set d₂ : MvPolynomial (Fin n) A := MvPolynomial.C s₂.1 * (∏ i : Fin n, MvPolynomial.X i) ^ N₂
        refine ⟨s₁ * s₂, N₁ + N₂, d₂ * q₁ + d₁ * q₂,
          Ideal.add_mem Q (Ideal.mul_mem_left Q _ hq₁) (Ideal.mul_mem_left Q _ hq₂), ?_⟩
        have hdd : MvPolynomial.C (s₁ * s₂).1 * (∏ i : Fin n, MvPolynomial.X i) ^ (N₁ + N₂) =
            d₁ * d₂ := by
          simp only [d₁, d₂, Submonoid.coe_mul, map_mul, pow_add]; ring
        rw [hdd, map_mul φL d₁ d₂, map_add φL, map_mul φL d₂ q₁, map_mul φL d₁ q₂, mul_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [mul_comm (φL d₁) (φL d₂), mul_assoc, hEq₁]
        · rw [mul_assoc, hEq₂]
      · rintro c g₁ _ ⟨s₁, N₁, q₁, hq₁, hEq₁⟩
        obtain ⟨sc, Nc, hc, hEqc⟩ := hclear c
        set dc : MvPolynomial (Fin n) A := MvPolynomial.C sc.1 * (∏ i : Fin n, MvPolynomial.X i) ^ Nc
        set d₁ : MvPolynomial (Fin n) A := MvPolynomial.C s₁.1 * (∏ i : Fin n, MvPolynomial.X i) ^ N₁
        refine ⟨sc * s₁, Nc + N₁, hc * q₁, Ideal.mul_mem_left Q _ hq₁, ?_⟩
        have hdd : MvPolynomial.C (sc * s₁).1 * (∏ i : Fin n, MvPolynomial.X i) ^ (Nc + N₁) =
            dc * d₁ := by
          simp only [dc, d₁, Submonoid.coe_mul, map_mul, pow_add]; ring
        rw [hdd, map_mul φL dc d₁, smul_eq_mul, map_mul φL hc q₁, mul_mul_mul_comm, hEqc, hEq₁]
    · rintro ⟨s, N, q, hq, hEq⟩
      have hu := hdenom_unit s N
      have hg_eq : g = (hu.unit⁻¹ : Lˣ).1 * φL q := by
        rw [← hEq, ← mul_assoc, hu.val_inv_mul, one_mul]
      rw [hg_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hq)
  -- (Q.map φL).comap φL = Q
  have hcomap : (Q.map φL).comap φL = Q := by
    apply le_antisymm _ Ideal.le_comap_map
    intro r hr
    obtain ⟨s, N, q, hq, hEq⟩ := (hmem_map (φL r)).mp hr
    have h0 : φL ((MvPolynomial.C s.1 * (∏ i : Fin n, MvPolynomial.X i) ^ N) * r - q) = 0 := by
      rw [map_sub, map_mul, hEq, sub_self]
    have hdiff_Q : (MvPolynomial.C s.1 * (∏ i : Fin n, MvPolynomial.X i) ^ N) * r - q ∈ Q :=
      hker_φL _ h0
    have hmul_Q : (MvPolynomial.C s.1 * (∏ i : Fin n, MvPolynomial.X i) ^ N) * r ∈ Q := by
      simpa using Ideal.add_mem Q hdiff_Q hq
    have hCs_not : MvPolynomial.C s.1 ∉ Q := by
      intro h
      have hsP : s.1 ∈ P := by
        let x : A := s.1
        change x ∈ P
        rw [hP]
        exact h
      exact s.2 hsP
    have hprod_not : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) A)) ^ N ∉ Q := by
      intro hmem
      have h1 : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) A)) ∈ Q :=
        Ideal.IsPrime.mem_of_pow_mem inferInstance N hmem
      obtain ⟨i, -, hiQ⟩ := (Ideal.IsPrime.prod_mem_iff (p := Q)).mp h1
      exact hX i hiQ
    have hd_not : MvPolynomial.C s.1 * (∏ i : Fin n, MvPolynomial.X i) ^ N ∉ Q :=
      fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hCs_not hprod_not
    exact (Ideal.IsPrime.mem_or_mem inferInstance hmul_Q).resolve_left hd_not
  refine ⟨⟨?_, ?_⟩, hcomap⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin n) A) ∈ (Q.map φL).comap φL := by
      change φL 1 ∈ Q.map φL
      rw [htop]; trivial
    rw [hcomap] at h1
    exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
  · intro g₁ g₂ hg₁₂
    obtain ⟨s₁, N₁, h₁, hEq₁⟩ := hclear g₁
    obtain ⟨s₂, N₂, h₂, hEq₂⟩ := hclear g₂
    have hmul_mem : φL (h₁ * h₂) ∈ Q.map φL := by
      rw [map_mul, ← hEq₁, ← hEq₂, ← mul_mul_mul_comm]
      exact Ideal.mul_mem_left _ _ hg₁₂
    have hh₁₂ : h₁ * h₂ ∈ Q := by
      rw [← hcomap]; exact hmul_mem
    rcases Ideal.IsPrime.mem_or_mem inferInstance hh₁₂ with hh₁ | hh₂
    · exact Or.inl ((hmem_map g₁).mpr ⟨s₁, N₁, h₁, hh₁, hEq₁⟩)
    · exact Or.inr ((hmem_map g₂).mpr ⟨s₂, N₂, h₂, hh₂, hEq₂⟩)

/-- Explicit pushforward of a prime `Q` in `A[X_0,...,X_{n-1}]` (with `Q.comap C = P` and
`∀ i, X i ∉ Q`) to the Laurent ring `κ(P)[ℤ^n]` is prime and contracts back to `Q`. -/
lemma laurent_map_isPrime_and_comap {A : Type*} [CommRing A] {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) A)) [Q.IsPrime]
    (P : Ideal A) [P.IsPrime] (hP : P = Q.comap MvPolynomial.C)
    (hX : ∀ i : Fin n, MvPolynomial.X i ∉ Q) :
    let K := IsLocalRing.ResidueField (Localization.AtPrime P)
    let ψ : A →+* K := (IsLocalRing.residue _).comp (algebraMap A (Localization.AtPrime P))
    let L := AddMonoidAlgebra K (Fin n → ℤ)
    let φL : MvPolynomial (Fin n) A →+* L :=
      MvPolynomial.eval₂Hom (AddMonoidAlgebra.singleZeroRingHom.comp ψ)
        (fun i => AddMonoidAlgebra.single (Pi.single i 1) 1)
    (Q.map φL).IsPrime ∧ (Q.map φL).comap φL = Q := by
  intro K ψ L φL
  have hker_ψ : ∀ a : A, ψ a = 0 ↔ a ∈ P := by
    intro a
    change IsLocalRing.residue _ (algebraMap A (Localization.AtPrime P) a) = 0 ↔ a ∈ P
    rw [IsLocalRing.residue_eq_zero_iff, ← Localization.AtPrime.map_eq_maximalIdeal,
      ← Ideal.mem_comap]
    have hunder : (P.map (algebraMap A (Localization.AtPrime P))).comap
        (algebraMap A (Localization.AtPrime P)) = P := by
      rw [Localization.AtPrime.map_eq_maximalIdeal]
      exact IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P
    rw [hunder]
  have hK_frac : ∀ c : K, ∃ (a : A) (s : P.primeCompl), ψ s.1 * c = ψ a := by
    intro c
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective c
    obtain ⟨⟨a, s⟩, hsx⟩ := IsLocalization.surj P.primeCompl x
    refine ⟨a, s, ?_⟩
    have := congrArg (IsLocalRing.residue (Localization.AtPrime P)) hsx
    rw [map_mul, mul_comm] at this
    exact this
  exact laurent_map_isPrime_and_comap_aux Q P hP hX K ψ hker_ψ hK_frac

end MainAssembly

end MO20599Proof

theorem OMA.solution : type_of% @OMA.S_mo_20599.main := by
  classical
  intro A _ hRegA t n hn e he
  let R := MvPolynomial (Fin n) A
  let f : R := semistablePoly A e t
  have : IsRegularRing R := MvPolynomial.isRegularRing_of_isRegularRing A
  have hf_nzd : f ∈ nonZeroDivisors R :=
    MO20599Proof.semistablePoly_mem_nonZeroDivisors A hn e he t
  rw [MO20599Proof.isRegularRing_quotient_span_singleton_iff hf_nzd]
  constructor
  -- Forward direction: regularity of S implies Conditions (1) and (2) for every prime P of A
  · intro hS P hP
    let A_P := Localization.AtPrime P
    let K := IsLocalRing.ResidueField A_P
    constructor
    -- Condition (1): ∑ e i ≥ 2 and t ∈ P ⇒ t ∉ m_{A_P}²
    · intro hsum htP ht2
      let ev0 : R →+* A ⧸ P := MvPolynomial.eval₂Hom (Ideal.Quotient.mk P) (fun _ => 0)
      let Q : Ideal R := RingHom.ker ev0
      have : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
      have : Q.IsPrime := RingHom.ker_isPrime ev0
      have hQ_comap : Q.comap MvPolynomial.C = P := by
        ext a
        change ev0 (MvPolynomial.C a) = 0 ↔ a ∈ P
        rw [show ev0 (MvPolynomial.C a) = Ideal.Quotient.mk P a from
          MvPolynomial.eval₂Hom_C (Ideal.Quotient.mk P) (fun _ => 0) a,
          Ideal.Quotient.eq_zero_iff_mem]
      have hX_Q : ∀ i : Fin n, MvPolynomial.X i ∈ Q := fun i => by
        change ev0 (MvPolynomial.X i) = 0
        exact MvPolynomial.eval₂Hom_X' (Ideal.Quotient.mk P) (fun _ => 0) i
      have hprod_Q2 : (∏ i : Fin n, (MvPolynomial.X i : R) ^ e i) ∈ Q ^ 2 :=
        MO20599Proof.prod_X_pow_mem_sq_of_sum_ge_two Q e Finset.univ (fun i _ => hX_Q i) hsum
      have hfQ : f ∈ Q := by
        refine Ideal.sub_mem Q (Ideal.pow_le_self (by norm_num) hprod_Q2) ?_
        change MvPolynomial.C t ∈ Q
        rw [← Ideal.mem_comap, hQ_comap]
        exact htP
      let locMap := Localization.localRingHom P Q MvPolynomial.C hQ_comap.symm
      have htQ2 : algebraMap R (Localization.AtPrime Q) (MvPolynomial.C t) ∈
          (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
        have hloc_t : locMap (algebraMap A A_P t) =
            algebraMap R (Localization.AtPrime Q) (MvPolynomial.C t) :=
          Localization.localRingHom_to_map P Q MvPolynomial.C hQ_comap.symm t
        rw [← hloc_t]
        have hmap_le : (IsLocalRing.maximalIdeal A_P).map locMap ≤
            IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
          rw [Ideal.map_le_iff_le_comap]
          intro x hx
          change locMap x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Q)
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
          rwa [isUnit_map_iff locMap]
        have hmap_sq : ((IsLocalRing.maximalIdeal A_P) ^ 2).map locMap ≤
            (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
          rw [Ideal.map_pow, pow_two, pow_two]
          exact Ideal.mul_mono hmap_le hmap_le
        exact hmap_sq (Ideal.mem_map_of_mem locMap ht2)
      have hprodQ2 : algebraMap R (Localization.AtPrime Q) (∏ i : Fin n, MvPolynomial.X i ^ e i) ∈
          (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hprod_Q2
      have hfQ2 : algebraMap R (Localization.AtPrime Q) f ∈
          (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ 2 := by
        change algebraMap R (Localization.AtPrime Q)
          ((∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C t) ∈ _
        rw [map_sub]
        exact Ideal.sub_mem _ hprodQ2 htQ2
      exact hS Q hfQ hfQ2
    -- Condition (2): t ∉ P, p = ringChar κ(P) > 0, ∀ i, p ∣ e i ⇒ t - a^p ∉ m_{A_P}²
    · intro htP p hp_pos hpe a ha2
      have : CharP K p := ringChar.charP K
      have hp : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp_pos.ne'
      let ψ : A →+* K := (IsLocalRing.residue A_P).comp (algebraMap A A_P)
      let φK : R →+* MvPolynomial (Fin n) K := MvPolynomial.map ψ
      let fK : MvPolynomial (Fin n) K :=
        (∏ i : Fin n, MvPolynomial.X i ^ e i) - MvPolynomial.C (ψ t)
      have hfK_eq : φK f = fK := by
        dsimp only [φK, f, semistablePoly, fK]
        rw [map_sub, map_prod, MvPolynomial.map_C]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow, MvPolynomial.map_X]
      have hfK_ne_top : Ideal.span {fK} ≠ ⊤ := by
        rw [ne_eq, Ideal.span_singleton_eq_top]
        exact MO20599Proof.semistablePoly_not_isUnit K hn e he (ψ t)
      obtain ⟨QK, hQK_max, hQK_le⟩ := Ideal.exists_le_maximal (Ideal.span {fK}) hfK_ne_top
      have : QK.IsPrime := hQK_max.isPrime
      let Q : Ideal R := QK.comap φK
      have : Q.IsPrime := Ideal.IsPrime.comap φK
      have hfQ : f ∈ Q := by
        change φK f ∈ QK
        rw [hfK_eq]
        exact hQK_le (Ideal.subset_span (Set.mem_singleton fK))
      have hQ_comap : Q.comap MvPolynomial.C = P := by
        ext x
        rw [Ideal.mem_comap, Ideal.mem_comap]
        have hφC : φK (MvPolynomial.C x) = MvPolynomial.C (ψ x) := MvPolynomial.map_C _ _
        rw [hφC]
        have hC_mem : MvPolynomial.C (ψ x) ∈ QK ↔ ψ x = 0 := by
          constructor
          · intro hx
            by_contra hne
            have hu : IsUnit (MvPolynomial.C (ψ x) : MvPolynomial (Fin n) K) :=
              (Ne.isUnit hne).map MvPolynomial.C
            exact hQK_max.ne_top (Ideal.eq_top_of_isUnit_mem QK hx hu)
          · intro h0; rw [h0, map_zero]; exact Ideal.zero_mem QK
        rw [hC_mem]
        change IsLocalRing.residue A_P (algebraMap A A_P x) = 0 ↔ x ∈ P
        rw [IsLocalRing.residue_eq_zero_iff, ← Localization.AtPrime.map_eq_maximalIdeal,
          ← Ideal.mem_comap]
        have hunder : (P.map (algebraMap A A_P)).comap (algebraMap A A_P) = P := by
          rw [Localization.AtPrime.map_eq_maximalIdeal]
          exact IsLocalization.AtPrime.under_maximalIdeal A_P P
        rw [hunder]
      let R_Q := Localization.AtPrime Q
      let locMap := Localization.localRingHom P Q MvPolynomial.C hQ_comap.symm
      have hmap_le : (IsLocalRing.maximalIdeal A_P).map locMap ≤ IsLocalRing.maximalIdeal R_Q := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        change locMap x ∈ IsLocalRing.maximalIdeal R_Q
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
        rwa [isUnit_map_iff locMap]
      have hmap_sq : ((IsLocalRing.maximalIdeal A_P) ^ 2).map locMap ≤
          (IsLocalRing.maximalIdeal R_Q) ^ 2 := by
        rw [Ideal.map_pow, pow_two, pow_two]; exact Ideal.mul_mono hmap_le hmap_le
      -- Write e i = p * d i, u = (∏ X_i ^ d_i)_Q
      choose d hd using hpe
      let u : R_Q := algebraMap R R_Q (∏ i : Fin n, MvPolynomial.X i ^ d i)
      let tQ : R_Q := algebraMap R R_Q (MvPolynomial.C t)
      let aQ : R_Q := locMap a
      have hu_pow : u ^ p - tQ = algebraMap R R_Q f := by
        simp only [u, tQ, f, semistablePoly, ← map_pow, ← map_sub]
        congr 2
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, mul_comm, ← hd i]
      have hp_in_mA : (p : A_P) ∈ IsLocalRing.maximalIdeal A_P := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero K p]
      have hp_in_mR : (p : R_Q) ∈ IsLocalRing.maximalIdeal R_Q := by
        have : (p : R_Q) = locMap (p : A_P) := (map_natCast locMap p).symm
        rw [this]
        exact hmap_le (Ideal.mem_map_of_mem locMap hp_in_mA)
      have hfQ_m : u ^ p - tQ ∈ IsLocalRing.maximalIdeal R_Q := by
        rw [hu_pow, ← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hfQ
      have hloc_t : locMap (algebraMap A A_P t) = tQ :=
        Localization.localRingHom_to_map P Q MvPolynomial.C hQ_comap.symm t
      have hta2 : tQ - aQ ^ p ∈ (IsLocalRing.maximalIdeal R_Q) ^ 2 := by
        have : tQ - aQ ^ p = locMap (algebraMap A A_P t - a ^ p) := by
          rw [map_sub, map_pow, hloc_t]
        rw [this]
        exact hmap_sq (Ideal.mem_map_of_mem locMap ha2)
      have hdiff2 := MO20599Proof.pow_sub_sub_pow_sub_mem_sq hp hp_in_mR hfQ_m
        (Ideal.pow_le_self (by norm_num) hta2)
      have hfQ2 : algebraMap R R_Q f ∈ (IsLocalRing.maximalIdeal R_Q) ^ 2 := by
        rw [← hu_pow]
        have hneg : aQ ^ p - tQ ∈ (IsLocalRing.maximalIdeal R_Q) ^ 2 := by
          simpa using Submodule.neg_mem _ hta2
        simpa using Ideal.add_mem _ hdiff2 hneg
      exact hS Q hfQ hfQ2
  -- Backward direction: Conditions (1) and (2) imply regularity of S
  · intro hCond Q hQ hfQ hfQ2
    let P : Ideal A := Q.comap MvPolynomial.C
    have : P.IsPrime := Ideal.IsPrime.comap MvPolynomial.C
    let A_P := Localization.AtPrime P
    let R_Q := Localization.AtPrime Q
    let locMap := Localization.localRingHom P Q MvPolynomial.C rfl
    have hloc_t : locMap (algebraMap A A_P t) = algebraMap R R_Q (MvPolynomial.C t) :=
      Localization.localRingHom_to_map P Q MvPolynomial.C rfl t
    obtain ⟨hCond1, hCond2⟩ := hCond P
    by_cases htP : t ∈ P
    -- Case 1: t ∈ P
    · have hCtQ : MvPolynomial.C t ∈ Q := htP
      have hprodQ : (∏ i : Fin n, (MvPolynomial.X i : R) ^ e i) ∈ Q := by
        have := Ideal.add_mem Q hfQ hCtQ
        simpa [f, semistablePoly] using this
      let I : Finset (Fin n) := Finset.univ.filter (fun i => MvPolynomial.X i ∈ Q)
      have hI_nonempty : I.Nonempty := by
        obtain ⟨i, -, hiQ⟩ := (Ideal.IsPrime.prod_mem_iff (p := Q)).mp hprodQ
        have hXi : MvPolynomial.X i ∈ Q := Ideal.IsPrime.mem_of_pow_mem hQ (e i) hiQ
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hXi⟩⟩
      by_cases hsumI : 2 ≤ ∑ i ∈ I, e i
      -- Subcase 1a: ∑_{i ∈ I} e i ≥ 2 ⇒ t ∈ m_{A_P}², contradicting Condition (1)
      · have hsum_all : 2 ≤ ∑ i : Fin n, e i :=
          hsumI.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ I))
        have hprod_Q2 : (∏ i : Fin n, (MvPolynomial.X i : R) ^ e i) ∈ Q ^ 2 :=
          MO20599Proof.prod_X_pow_mem_sq_of_sum_ge_two Q e I
            (fun i hi => (Finset.mem_filter.mp hi).2) hsumI
        have hprodQ2 : algebraMap R R_Q (∏ i : Fin n, MvPolynomial.X i ^ e i) ∈
            (IsLocalRing.maximalIdeal R_Q) ^ 2 := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
          exact Ideal.mem_map_of_mem _ hprod_Q2
        have hCtQ2 : locMap (algebraMap A A_P t) ∈ (IsLocalRing.maximalIdeal R_Q) ^ 2 := by
          rw [hloc_t]
          have hsub : algebraMap R R_Q (MvPolynomial.C t) =
              algebraMap R R_Q (∏ i : Fin n, MvPolynomial.X i ^ e i) - algebraMap R R_Q f := by
            simp [f, semistablePoly]
          rw [hsub]
          exact Ideal.sub_mem _ hprodQ2 hfQ2
        have htA2 : algebraMap A A_P t ∈ (IsLocalRing.maximalIdeal A_P) ^ 2 :=
          (MO20599Proof.mem_maximalIdeal_sq_of_mvPolynomial_localization n Q P rfl
            (algebraMap A A_P t)).mp hCtQ2
        exact hCond1 hsum_all htP htA2
      -- Subcase 1b: ∑_{i ∈ I} e i = 1 ⇒ I = {i₀} with e i₀ = 1; apply ∂/∂X_{i₀}
      · obtain ⟨i₀, hi₀I⟩ := hI_nonempty
        have hei₀ : e i₀ = 1 := by
          have hle : e i₀ ≤ ∑ i ∈ I, e i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀I
          have hpos : 0 < e i₀ := he i₀
          omega
        have hother_notQ : ∀ j : Fin n, j ≠ i₀ → MvPolynomial.X j ∉ Q := by
          intro j hne hjQ
          have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjQ⟩
          have hsub_pair : ({i₀, j} : Finset (Fin n)) ⊆ I := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hi₀I
            · rw [Finset.mem_singleton.mp hx']; exact hjI
          have hsum_pair : e i₀ + e j ≤ ∑ i ∈ I, e i := by
            have := Finset.sum_le_sum_of_subset hsub_pair (f := e)
            rwa [Finset.sum_pair hne.symm] at this
          have hj_pos : 0 < e j := he j
          omega
        have hpd := MO20599Proof.pderiv_mem_of_mem_maximalIdeal_sq Q hfQ hfQ2 i₀
        rw [MO20599Proof.pderiv_semistablePoly A e t i₀ (he i₀), hei₀, Nat.cast_one,
          map_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hpd
        obtain ⟨j, hj_erase, hjQ⟩ := (Ideal.IsPrime.prod_mem_iff (p := Q)).mp hpd
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj_erase).1
        exact hother_notQ j hne (Ideal.IsPrime.mem_of_pow_mem hQ (e j) hjQ)
    -- Case 2: t ∉ P
    · have hX_notQ : ∀ i : Fin n, MvPolynomial.X i ∉ Q := by
        intro i hiQ
        have hprodQ : (∏ j : Fin n, (MvPolynomial.X j : R) ^ e j) ∈ Q := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          exact Ideal.mul_mem_right _ Q (Ideal.pow_mem_of_mem Q hiQ (e i) (he i))
        have hCtQ : MvPolynomial.C t ∈ Q := by
          have := Ideal.sub_mem Q hprodQ hfQ
          simpa [f, semistablePoly] using this
        exact htP hCtQ
      by_cases hex_ndvd : ∃ i₀ : Fin n, (e i₀ : A) ∉ P
      -- Subcase 2a: some (e i₀ : A) ∉ P ⇒ ∂f/∂X_{i₀} ∉ Q
      · obtain ⟨i₀, hi₀P⟩ := hex_ndvd
        have hpd := MO20599Proof.pderiv_mem_of_mem_maximalIdeal_sq Q hfQ hfQ2 i₀
        rw [MO20599Proof.pderiv_semistablePoly A e t i₀ (he i₀)] at hpd
        have hCe_notQ : MvPolynomial.C (e i₀ : A) ∉ Q := hi₀P
        have hXpow_notQ : (MvPolynomial.X i₀ : R) ^ (e i₀ - 1) ∉ Q := by
          intro hmem
          cases hsub : e i₀ - 1 with
          | zero =>
            rw [hsub, pow_zero] at hmem
            exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hmem isUnit_one)
          | succ k =>
            rw [hsub] at hmem
            exact hX_notQ i₀ (Ideal.IsPrime.mem_of_pow_mem hQ (k + 1) hmem)
        have hprod_notQ : (∏ j ∈ Finset.univ.erase i₀, (MvPolynomial.X j : R) ^ e j) ∉ Q := by
          intro hmem
          obtain ⟨j, _, hjQ⟩ := (Ideal.IsPrime.prod_mem_iff (p := Q)).mp hmem
          exact hX_notQ j (Ideal.IsPrime.mem_of_pow_mem hQ (e j) hjQ)
        rcases Ideal.IsPrime.mem_or_mem hQ hpd with h1 | h2
        · rcases Ideal.IsPrime.mem_or_mem hQ h1 with h1a | h1b
          · exact hCe_notQ h1a
          · exact hXpow_notQ h1b
        · exact hprod_notQ h2
      -- Subcase 2b: ∀ i, (e i : A) ∈ P ⇒ char κ(P) = p > 0 prime and ∀ i, p ∣ e i
      · push Not at hex_ndvd
        let K := IsLocalRing.ResidueField A_P
        let p := ringChar K
        have : CharP K p := ringChar.charP K
        let ψ : A →+* K := (IsLocalRing.residue A_P).comp (algebraMap A A_P)
        have hψ_ker : ∀ a : A, ψ a = 0 ↔ a ∈ P := by
          intro a
          change IsLocalRing.residue A_P (algebraMap A A_P a) = 0 ↔ a ∈ P
          rw [IsLocalRing.residue_eq_zero_iff, ← Localization.AtPrime.map_eq_maximalIdeal,
            ← Ideal.mem_comap]
          have hunder : (P.map (algebraMap A A_P)).comap (algebraMap A A_P) = P := by
            rw [Localization.AtPrime.map_eq_maximalIdeal]
            exact IsLocalization.AtPrime.under_maximalIdeal A_P P
          rw [hunder]
        have he_zero_K : ∀ i : Fin n, (e i : K) = 0 := by
          intro i
          have : ψ (e i : A) = 0 := (hψ_ker _).mpr (hex_ndvd i)
          simpa [ψ] using this
        have hp_pos : 0 < p := by
          by_contra hp0
          have hpz : p = 0 := by omega
          have : CharP K 0 := hpz ▸ inferInstance
          have : CharZero K := CharP.charP_to_charZero K
          have h0 := he_zero_K ⟨0, hn⟩
          exact (he ⟨0, hn⟩).ne' (Nat.cast_eq_zero.mp h0)
        have hp : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp_pos.ne'
        have hpe : ∀ i : Fin n, p ∣ e i := fun i =>
          (CharP.cast_eq_zero_iff K p (e i)).mp (he_zero_K i)
        let tK : K := ψ t
        by_cases hroot : ∃ b : K, b ^ p = tK
        -- Sub-subcase 2b(i): t̄ ∈ κ(P)^p ⇒ lift b to a ∈ A_P, deduce t - a^p ∈ m_{A_P}²
        · obtain ⟨b, hb⟩ := hroot
          obtain ⟨a, ha_res⟩ := IsLocalRing.residue_surjective b
          have hta_mA : algebraMap A A_P t - a ^ p ∈ IsLocalRing.maximalIdeal A_P := by
            rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, ha_res, hb]
            exact sub_self tK
          have hmap_le : (IsLocalRing.maximalIdeal A_P).map locMap ≤ IsLocalRing.maximalIdeal R_Q := by
            rw [Ideal.map_le_iff_le_comap]
            intro x hx
            change locMap x ∈ IsLocalRing.maximalIdeal R_Q
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
            rwa [isUnit_map_iff locMap]
          have hp_in_mA : (p : A_P) ∈ IsLocalRing.maximalIdeal A_P := by
            rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero K p]
          have hp_in_mR : (p : R_Q) ∈ IsLocalRing.maximalIdeal R_Q := by
            have : (p : R_Q) = locMap (p : A_P) := (map_natCast locMap p).symm
            rw [this]
            exact hmap_le (Ideal.mem_map_of_mem locMap hp_in_mA)
          have hpe' := hpe
          choose d hd using hpe'
          let u : R_Q := algebraMap R R_Q (∏ i : Fin n, MvPolynomial.X i ^ d i)
          let tQ : R_Q := algebraMap R R_Q (MvPolynomial.C t)
          let aQ : R_Q := locMap a
          have hu_pow : u ^ p - tQ = algebraMap R R_Q f := by
            simp only [u, tQ, f, semistablePoly, ← map_pow, ← map_sub]
            congr 2
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← pow_mul, mul_comm, ← hd i]
          have hfQ_m : u ^ p - tQ ∈ IsLocalRing.maximalIdeal R_Q := by
            rw [hu_pow, ← Localization.AtPrime.map_eq_maximalIdeal]
            exact Ideal.mem_map_of_mem _ hfQ
          have hta_mR : tQ - aQ ^ p ∈ IsLocalRing.maximalIdeal R_Q := by
            have : tQ - aQ ^ p = locMap (algebraMap A A_P t - a ^ p) := by
              rw [map_sub, map_pow, hloc_t]
            rw [this]
            exact hmap_le (Ideal.mem_map_of_mem locMap hta_mA)
          have hdiff2 := MO20599Proof.pow_sub_sub_pow_sub_mem_sq hp hp_in_mR hfQ_m hta_mR
          have htaQ2 : locMap (algebraMap A A_P t - a ^ p) ∈ (IsLocalRing.maximalIdeal R_Q) ^ 2 := by
            have h1 : locMap (algebraMap A A_P t - a ^ p) =
                ((u ^ p - tQ) - (aQ ^ p - tQ)) - (u ^ p - tQ) := by
              rw [map_sub, map_pow, hloc_t]; ring
            rw [h1, hu_pow]
            exact Ideal.sub_mem _ (by rwa [← hu_pow]) hfQ2
          have htaA2 : algebraMap A A_P t - a ^ p ∈ (IsLocalRing.maximalIdeal A_P) ^ 2 :=
            (MO20599Proof.mem_maximalIdeal_sq_of_mvPolynomial_localization n Q P rfl
              (algebraMap A A_P t - a ^ p)).mp htaQ2
          exact hCond2 htP hp_pos hpe a htaA2
        -- Sub-subcase 2b(ii): t̄ ∉ κ(P)^p ⇒ push forward to Laurent ring κ(P)[ℤ^n]
        · push Not at hroot
          let L := AddMonoidAlgebra K (Fin n → ℤ)
          let φL : R →+* L :=
            MvPolynomial.eval₂Hom (AddMonoidAlgebra.singleZeroRingHom.comp ψ)
              (fun i => AddMonoidAlgebra.single (Pi.single i 1) 1)
          obtain ⟨hqL_prime, hqL_comap⟩ := MO20599Proof.laurent_map_isPrime_and_comap Q P rfl hX_notQ
          let qL : Ideal L := Q.map φL
          have : qL.IsPrime := hqL_prime
          have hφLf : φL f =
              AddMonoidAlgebra.single (fun i => (e i : ℤ)) 1 - AddMonoidAlgebra.single 0 tK := by
            simp only [f, semistablePoly, map_sub]
            have hprod : φL (∏ i : Fin n, (MvPolynomial.X i : R) ^ e i) =
                AddMonoidAlgebra.single (fun i => (e i : ℤ)) 1 := by
              have haux : ∀ s : Finset (Fin n),
                  φL (∏ i ∈ s, (MvPolynomial.X i : R) ^ e i) =
                    AddMonoidAlgebra.single (fun j => if j ∈ s then (e j : ℤ) else 0) 1 := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp; rfl
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha, map_mul, map_pow, ih]
                  have hpow : ∀ k : ℕ, (AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : K) : L) ^ k =
                      AddMonoidAlgebra.single (Pi.single a (k : ℤ)) 1 := by
                    intro k
                    induction k with
                    | zero => simp; rfl
                    | succ k ihk =>
                      rw [pow_succ, ihk, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
                      simp
                  have hXa : φL (MvPolynomial.X a) = AddMonoidAlgebra.single (Pi.single a 1) (1 : K) :=
                    MvPolynomial.eval₂Hom_X' _ _ a
                  rw [hXa, hpow, AddMonoidAlgebra.single_mul_single, one_mul]
                  congr 1; ext j
                  by_cases hja : j = a
                  · subst hja; simp [ha]
                  · simp [hja]
              simpa using haux Finset.univ
            rw [hprod]
            have hCt : φL (MvPolynomial.C t) = AddMonoidAlgebra.single 0 tK :=
              MO20599Proof.eval₂Hom_singleZero_C ψ _ t
            rw [hCt]
          have hfL_mem : AddMonoidAlgebra.single (fun i => (e i : ℤ)) 1 - AddMonoidAlgebra.single 0 tK ∈ qL := by
            rw [← hφLf]
            exact Ideal.mem_map_of_mem φL hfQ
          -- Push f_Q ∈ m_{R_Q}² forward to L_{qL}
          let locL := Localization.localRingHom Q qL φL hqL_comap.symm
          have hmap_le : (IsLocalRing.maximalIdeal R_Q).map locL ≤
              IsLocalRing.maximalIdeal (Localization.AtPrime qL) := by
            rw [Ideal.map_le_iff_le_comap]
            intro x hx
            change locL x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime qL)
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
            rwa [isUnit_map_iff locL]
          have hmap_sq : ((IsLocalRing.maximalIdeal R_Q) ^ 2).map locL ≤
              (IsLocalRing.maximalIdeal (Localization.AtPrime qL)) ^ 2 := by
            rw [Ideal.map_pow, pow_two, pow_two]; exact Ideal.mul_mono hmap_le hmap_le
          have hfL2 : algebraMap L (Localization.AtPrime qL)
              (AddMonoidAlgebra.single (fun i => (e i : ℤ)) 1 - AddMonoidAlgebra.single 0 tK) ∈
              (IsLocalRing.maximalIdeal (Localization.AtPrime qL)) ^ 2 := by
            rw [← hφLf]
            have h1 : locL (algebraMap R R_Q f) = algebraMap L (Localization.AtPrime qL) (φL f) :=
              Localization.localRingHom_to_map Q qL φL hqL_comap.symm f
            rw [← h1]
            exact hmap_sq (Ideal.mem_map_of_mem locL hfQ2)
          exact MO20599Proof.laurent_not_mem_prime_sq hp hn e he hpe hroot qL hfL_mem hfL2
