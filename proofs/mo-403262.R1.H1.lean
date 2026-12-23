import OMAReductions.R_mo_403262_R1

namespace OMA.P_mo_403262_R1_H1

open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory CartesianMonoidalCategory
open OMA.S_mo_403262
open scoped Classical

noncomputable section

/-! ### Part 1: Regular local stalks of smooth schemes over a field -/

private lemma isField_quotient_of_standardEtale_local
    {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [Algebra.IsStandardEtale A S]
    (Q : Ideal S) [Q.IsPrime] :
    Ideal.map (Localization.localRingHom (Q.comap (algebraMap A S)) Q (algebraMap A S) rfl)
        (maximalIdeal (Localization.AtPrime (Q.comap (algebraMap A S)))) =
      maximalIdeal (Localization.AtPrime Q) := by
  let p := Q.comap (algebraMap A S)
  let φ : Localization.AtPrime p →+* Localization.AtPrime Q :=
    Localization.localRingHom p Q (algebraMap A S) rfl
  let I : Ideal (Localization.AtPrime Q) := Ideal.map φ (maximalIdeal (Localization.AtPrime p))
  have hI_le : I ≤ maximalIdeal (Localization.AtPrime Q) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_maximalIdeal _).mp ha (isUnit_of_map_unit φ a hu)
  refine le_antisymm hI_le ?_
  have hI_ne_top : I ≠ ⊤ := ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance) hI_le
  let F := Localization.AtPrime Q ⧸ I
  have : Nontrivial F := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  let π : Localization.AtPrime Q →+* F := Ideal.Quotient.mk I
  let M : Ideal F := Ideal.map π (maximalIdeal (Localization.AtPrime Q))
  have hM_max : M.IsMaximal := by
    have : IsLocalRing F := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
    have hMeq : M = maximalIdeal F :=
      IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
    rw [hMeq]
    exact maximalIdeal.isMaximal F
  have hM_unit : ∀ z : F, z ∉ M → IsUnit z := by
    intro z hz
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hw : w ∉ maximalIdeal (Localization.AtPrime Q) := by
      intro hmem
      exact hz (Ideal.mem_map_of_mem π hmem)
    exact (IsLocalRing.notMem_maximalIdeal.mp hw).map π
  suffices hM_bot : M = ⊥ by
    intro w hw
    have h0 : π w = 0 := by
      have : π w ∈ M := Ideal.mem_map_of_mem π hw
      rwa [hM_bot, Ideal.mem_bot] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  let κ := ResidueField (Localization.AtPrime p)
  let ψ : A →+* κ := (IsLocalRing.residue _).comp (algebraMap A (Localization.AtPrime p))
  let κToF : κ →+* F :=
    Ideal.Quotient.lift (maximalIdeal (Localization.AtPrime p)) (π.comp φ) fun a ha => by
      simp only [RingHom.comp_apply, π]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ ha)
  have hκToF_comp : κToF.comp ψ = (π.comp (algebraMap S (Localization.AtPrime Q))).comp
      (algebraMap A S) := by
    ext a
    change π (φ (algebraMap A (Localization.AtPrime p) a)) =
      π (algebraMap S (Localization.AtPrime Q) (algebraMap A S a))
    congr 1
    exact Localization.localRingHom_to_map p Q (algebraMap A S) rfl a
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := A) (S := S)
  let xF : F := π (algebraMap S (Localization.AtPrime Q) P.x)
  let ev : Polynomial κ →+* F := Polynomial.eval₂RingHom κToF xF
  have hev_map : ∀ r : Polynomial A,
      ev (r.map ψ) = π (algebraMap S (Localization.AtPrime Q) (Polynomial.aeval P.x r)) := by
    intro r
    dsimp only [ev]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hκToF_comp]
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]
    | monomial n c =>
      simp [Polynomial.eval₂_monomial, Polynomial.aeval_monomial, xF]
  let q : Ideal (Polynomial κ) := M.comap ev
  have hf_mem : P.f.map ψ ∈ q := by
    change ev (P.f.map ψ) ∈ M
    rw [hev_map, P.hasMap.1, map_zero, map_zero]
    exact M.zero_mem
  obtain ⟨g₀, hg₀⟩ := IsPrincipalIdealRing.principal q
  have hg₀_dvd : g₀ ∣ P.f.map ψ := by
    have hmem : P.f.map ψ ∈ Ideal.span ({g₀} : Set (Polynomial κ)) := by
      simpa [Submodule.span_singleton_eq_span_singleton, hg₀] using hf_mem
    exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨h₀, hh₀⟩ := hg₀_dvd
  have hh₀_notMem : h₀ ∉ q := by
    intro hh₀_mem
    have hg₀_dvd_h : g₀ ∣ h₀ := by
      have hmem : h₀ ∈ Ideal.span ({g₀} : Set (Polynomial κ)) := by
        simpa [hg₀] using hh₀_mem
      exact Ideal.mem_span_singleton.mp hmem
    have hderiv : (P.f.map ψ).derivative ∈ q := by
      rw [hh₀, Polynomial.derivative_mul]
      refine Ideal.add_mem q ?_ ?_
      · rw [hg₀]; exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_right hg₀_dvd_h _)
      · rw [hg₀]; exact Ideal.mem_span_singleton.mpr (dvd_mul_right g₀ _)
    have hunit : IsUnit (ev (P.f.map ψ).derivative) := by
      rw [Polynomial.derivative_map, hev_map]
      exact (P.hasMap.isUnit_derivative_f.map (algebraMap S (Localization.AtPrime Q))).map π
    exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M hderiv hunit)
  have hev_h₀_unit : IsUnit (ev h₀) := hM_unit (ev h₀) hh₀_notMem
  have hev_g₀_zero : ev g₀ = 0 := by
    have hprod : ev g₀ * ev h₀ = 0 := by
      rw [← map_mul, ← hh₀, hev_map, P.hasMap.1, map_zero, map_zero]
    exact hev_h₀_unit.mul_left_eq_zero.mp hprod
  rw [eq_bot_iff]
  intro z hz
  rw [Ideal.mem_bot]
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨y, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl w
  have hs_unit : IsUnit (π (algebraMap S (Localization.AtPrime Q) s)) := by
    have : IsUnit (algebraMap S (Localization.AtPrime Q) s) :=
      IsLocalization.map_units (Localization.AtPrime Q) ⟨s, hs⟩
    exact this.map π
  have hmk_mul : π (IsLocalization.mk' (Localization.AtPrime Q) y ⟨s, hs⟩) *
      π (algebraMap S (Localization.AtPrime Q) s) =
      π (algebraMap S (Localization.AtPrime Q) y) := by
    rw [← map_mul, mul_comm]
    congr 1
    exact IsLocalization.mk'_spec' (Localization.AtPrime Q) y ⟨s, hs⟩
  have hy_mem : π (algebraMap S (Localization.AtPrime Q) y) ∈ M := by
    rw [← hmk_mul]
    exact M.mul_mem_right _ hz
  suffices hy_zero : π (algebraMap S (Localization.AtPrime Q) y) = 0 by
    rw [hy_zero] at hmk_mul
    exact hs_unit.mul_left_eq_zero.mp hmk_mul
  obtain ⟨r, n, hr⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x y
  have hg_unit : IsUnit (π (algebraMap S (Localization.AtPrime Q) (Polynomial.aeval P.x P.g ^ n))) :=
    ((P.hasMap.2.pow n).map (algebraMap S (Localization.AtPrime Q))).map π
  have hprod_eq : π (algebraMap S (Localization.AtPrime Q) y) *
      π (algebraMap S (Localization.AtPrime Q) (Polynomial.aeval P.x P.g ^ n)) =
      ev (r.map ψ) := by
    rw [hev_map, ← map_mul, ← map_mul, hr]
  have hr_mem : r.map ψ ∈ q := by
    change ev (r.map ψ) ∈ M
    rw [← hprod_eq]
    exact M.mul_mem_right _ hy_mem
  have hg₀_dvd_r : g₀ ∣ r.map ψ := by
    have hmem : r.map ψ ∈ Ideal.span ({g₀} : Set (Polynomial κ)) := by
      simpa [hg₀] using hr_mem
    exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨t, ht⟩ := hg₀_dvd_r
  have hev_r_zero : ev (r.map ψ) = 0 := by
    rw [ht, map_mul, hev_g₀_zero, zero_mul]
  rw [hev_r_zero] at hprod_eq
  exact hg_unit.mul_left_eq_zero.mp hprod_eq

private lemma ringKrullDim_le_of_local_flat
    {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length,
    WithBot.coe_le_coe]
  refine iSup_le fun (s : LTSeries (PrimeSpectrum R)) => ?_
  have hle_max : s.last.asIdeal ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal s.last.isPrime.ne_top
  have hQ_over : (maximalIdeal S).LiesOver (maximalIdeal R) := by
    constructor
    ext a
    simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h hu => h (isUnit_of_map_unit (algebraMap R S) a hu), fun h hu => h (hu.map _)⟩
  obtain ⟨Q_top, _, hQ_prime, hQ_over⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (maximalIdeal S) hle_max
  have : Q_top.IsPrime := hQ_prime
  have : Q_top.LiesOver s.last.asIdeal := hQ_over
  obtain ⟨t, ht_len, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown s Q_top
  exact le_trans (by rw [ht_len]) (le_iSup (fun (u : LTSeries (PrimeSpectrum S)) => (u.length : ℕ∞)) t)

private lemma isRegularLocalRing_of_isStandardEtale
    {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [IsRegularRing A] [Algebra.IsStandardEtale A S]
    (Q : Ideal S) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let p := Q.comap (algebraMap A S)
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularRing.isRegularLocalRing_localization p
  have : Algebra.FiniteType A S := inferInstance
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing A S
  let φ : Localization.AtPrime p →+* Localization.AtPrime Q :=
    Localization.localRingHom p Q (algebraMap A S) rfl
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime Q) := φ.toAlgebra
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) :=
    inferInstanceAs (IsLocalHom φ)
  have : Module.Flat A S := inferInstance
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime Q) := by
    have : IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime Q) :=
      IsScalarTower.of_algebraMap_eq fun a =>
        (Localization.localRingHom_to_map p Q (algebraMap A S) rfl a).symm
    have : Module.Flat A (Localization.AtPrime Q) := Module.Flat.trans A S (Localization.AtPrime Q)
    have hloc_mod : IsLocalizedModule p.primeCompl
        (LinearMap.id : Localization.AtPrime Q →ₗ[A] Localization.AtPrime Q) := by
      refine ⟨?_, fun y => ⟨⟨y, 1⟩, by simp⟩, fun hxy => ⟨1, by simpa using hxy⟩⟩
      intro ⟨s, hs⟩
      have hsQ : algebraMap A S s ∈ Q.primeCompl := hs
      have hu : IsUnit (algebraMap S (Localization.AtPrime Q) (algebraMap A S s)) :=
        IsLocalization.map_units (Localization.AtPrime Q) ⟨algebraMap A S s, hsQ⟩
      rw [← IsScalarTower.algebraMap_apply A S (Localization.AtPrime Q)] at hu
      rw [Module.End.isUnit_iff]
      refine ⟨fun x y hxy => ?_, fun y => ⟨(hu.unit⁻¹ : (Localization.AtPrime Q)ˣ).val * y, ?_⟩⟩
      · rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
          Algebra.smul_def, Algebra.smul_def] at hxy
        exact hu.mul_right_inj.mp hxy
      · rw [Module.algebraMap_end_apply, Algebra.smul_def, ← mul_assoc, hu.mul_val_inv, one_mul]
    exact Module.Flat.of_isLocalizedModule (Rp := Localization.AtPrime p) p.primeCompl
      (LinearMap.id : Localization.AtPrime Q →ₗ[A] Localization.AtPrime Q)
  have hdim_le : ringKrullDim (Localization.AtPrime p) ≤ ringKrullDim (Localization.AtPrime Q) :=
    ringKrullDim_le_of_local_flat
  have hmap_max : Ideal.map φ (maximalIdeal (Localization.AtPrime p)) =
      maximalIdeal (Localization.AtPrime Q) :=
    isField_quotient_of_standardEtale_local Q
  have hspan_le : (maximalIdeal (Localization.AtPrime Q)).spanFinrank ≤
      (maximalIdeal (Localization.AtPrime p)).spanFinrank := by
    rw [← hmap_max]
    obtain ⟨s, hs_card, hs_span⟩ :=
      Submodule.FG.exists_span_finset_card_eq_spanFinrank
        (IsNoetherian.noetherian (maximalIdeal (Localization.AtPrime p)))
    have hspan' : Ideal.span (φ '' (s : Set (Localization.AtPrime p))) =
        Ideal.map φ (maximalIdeal (Localization.AtPrime p)) := by
      rw [← hs_span, Ideal.map_span]
    have hle : (Ideal.map φ (maximalIdeal (Localization.AtPrime p))).spanFinrank ≤
        (s.image φ).card := by
      rw [← hspan', ← Finset.coe_image]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (R := Localization.AtPrime Q)
        (s.image φ).finite_toSet).trans_eq (Set.ncard_coe_finset _)
    calc
      (Ideal.map φ (maximalIdeal (Localization.AtPrime p))).spanFinrank
          ≤ (s.image φ).card := hle
      _ ≤ s.card := Finset.card_image_le
      _ = (maximalIdeal (Localization.AtPrime p)).spanFinrank := hs_card
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R := Localization.AtPrime Q) ?_
  calc
    ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : WithBot ℕ∞)
        ≤ ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) := by
          exact_mod_cast hspan_le
    _ = ringKrullDim (Localization.AtPrime p) :=
          (isRegularLocalRing_iff (R := Localization.AtPrime p)).mp inferInstance
    _ ≤ ringKrullDim (Localization.AtPrime Q) := hdim_le

private def affineStalkEquiv
    {Z : Scheme.{0}} {U : Z.Opens} (hU : U ∈ Z.affineOpens)
    {z : Z} (hzU : z ∈ U)
    [(hU.isoSpec.hom.base ⟨z, hzU⟩).asIdeal.IsPrime] :
    Localization.AtPrime (hU.isoSpec.hom.base ⟨z, hzU⟩).asIdeal ≃+* Z.presheaf.stalk z :=
  haveI : IsIso (hU.isoSpec.hom.stalkMap ⟨z, hzU⟩) :=
    ((isIso_iff_isIso_stalkMap hU.isoSpec.hom).mp inferInstance).2 ⟨z, hzU⟩
  ((Spec.stalkIso Γ(Z, U) (hU.isoSpec.hom.base ⟨z, hzU⟩)).symm ≪≫
    asIso (hU.isoSpec.hom.stalkMap ⟨z, hzU⟩) ≪≫
    U.stalkIso ⟨z, hzU⟩).commRingCatIsoToRingEquiv

private lemma isRegularLocalRing_stalk_of_smooth
    {k : Type} [Field k] {Z : Scheme.{0}} (pZ : Z ⟶ Spec (CommRingCat.of k)) [Smooth pZ]
    (z : Z) : IsRegularLocalRing (Z.presheaf.stalk z) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hsm : (pZ.appLE ⊤ U (by simp)).hom.Smooth :=
    pZ.smooth_appLE (isAffineOpen_top _) hU (by simp)
  let A := Γ(Z, U)
  let φ : k →+* A := (pZ.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let : Algebra k A := φ.toAlgebra
  have hsm_k : Algebra.Smooth k A := by
    have hring : (algebraMap k A).Smooth := by
      change ((pZ.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).Smooth
      exact RingHom.Smooth.comp
        (RingHom.Smooth.of_bijective
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv))
        hsm
    exact (RingHom.smooth_algebraMap).mp hring
  have : Algebra.FinitePresentation k A := inferInstance
  let xSpec : Spec (CommRingCat.of A) := hU.isoSpec.hom.base ⟨z, hzU⟩
  let P : Ideal A := xSpec.asIdeal
  have hP_prime : P.IsPrime := xSpec.isPrime
  have : Algebra.IsSmoothAt k P := inferInstance
  obtain ⟨g, hgP, n, hAlg, hTower, hStd⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := P)
  let := hAlg
  have := hTower
  have := hStd
  have : IsRegularRing (MvPolynomial (Fin n) k) :=
    MvPolynomial.isRegularRing_of_isRegularRing k
  let Q : Ideal (Localization.Away g) := Ideal.map (algebraMap A (Localization.Away g)) P
  have hQ_disj : Disjoint (Submonoid.powers g : Set A) (P : Set A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hm
    exact hgP (hP_prime.mem_of_pow_mem m hm)
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g)
    (Localization.Away g) P inferInstance hQ_disj
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    isRegularLocalRing_of_isStandardEtale (A := MvPolynomial (Fin n) k) Q
  have hcomap : Ideal.under A Q = P :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g)
      (Localization.Away g) inferInstance hQ_disj
  have : IsLocalization P.primeCompl (Localization.AtPrime Q) := by
    refine
      { map_units := fun ⟨a, ha⟩ => ?_
        surj := fun y => ?_
        exists_of_eq := fun {x y} hxy => ?_ }
    · rw [IsScalarTower.algebraMap_apply A (Localization.Away g) (Localization.AtPrime Q)]
      have haQ : algebraMap A (Localization.Away g) a ∈ Q.primeCompl := by
        intro hmem
        exact ha (hcomap ▸ hmem)
      exact IsLocalization.map_units (Localization.AtPrime Q) ⟨_, haQ⟩
    · obtain ⟨⟨num, ⟨den, hden⟩⟩, hy⟩ := IsLocalization.surj Q.primeCompl y
      obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hnum⟩ := IsLocalization.surj (Submonoid.powers g) num
      obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hden_eq⟩ := IsLocalization.surj (Submonoid.powers g) den
      have hgn : g ^ n ∉ P := fun h => hgP (hP_prime.mem_of_pow_mem n h)
      have hb : b ∉ P := by
        intro hbP
        have h1 : algebraMap A (Localization.Away g) b ∈ Q := Ideal.mem_map_of_mem _ hbP
        rw [← hden_eq] at h1
        have hu : IsUnit (algebraMap A (Localization.Away g) (g ^ m)) :=
          IsLocalization.map_units (Localization.Away g) (⟨g ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers g)
        rcases hu with ⟨u, hu⟩
        have : den * u.val ∈ Q := hu ▸ h1
        have hdenQ : den ∈ Q := by
          have := Ideal.mul_mem_right u.inv Q this
          simpa [mul_assoc] using this
        exact hden hdenQ
      have hd_mem : b * g ^ n ∈ P.primeCompl := hP_prime.mul_notMem hb hgn
      refine ⟨⟨a * g ^ m, ⟨b * g ^ n, hd_mem⟩⟩, ?_⟩
      simp only [IsScalarTower.algebraMap_apply A (Localization.Away g) (Localization.AtPrime Q),
        map_mul]
      rw [← hden_eq, ← hnum]
      simp only [map_mul]
      calc
        y * (algebraMap (Localization.Away g) (Localization.AtPrime Q) den *
            algebraMap (Localization.Away g) (Localization.AtPrime Q)
              (algebraMap A (Localization.Away g) (g ^ m)) *
            algebraMap (Localization.Away g) (Localization.AtPrime Q)
              (algebraMap A (Localization.Away g) (g ^ n)))
            = (y * algebraMap (Localization.Away g) (Localization.AtPrime Q) den) *
              algebraMap (Localization.Away g) (Localization.AtPrime Q)
                (algebraMap A (Localization.Away g) (g ^ m)) *
              algebraMap (Localization.Away g) (Localization.AtPrime Q)
                (algebraMap A (Localization.Away g) (g ^ n)) := by ring
        _ = algebraMap (Localization.Away g) (Localization.AtPrime Q) num *
              algebraMap (Localization.Away g) (Localization.AtPrime Q)
                (algebraMap A (Localization.Away g) (g ^ m)) *
              algebraMap (Localization.Away g) (Localization.AtPrime Q)
                (algebraMap A (Localization.Away g) (g ^ n)) := by rw [hy]
        _ = algebraMap (Localization.Away g) (Localization.AtPrime Q) num *
              algebraMap (Localization.Away g) (Localization.AtPrime Q)
                (algebraMap A (Localization.Away g) (g ^ n)) *
              algebraMap (Localization.Away g) (Localization.AtPrime Q)
                (algebraMap A (Localization.Away g) (g ^ m)) := by ring
    · simp only [IsScalarTower.algebraMap_apply A (Localization.Away g) (Localization.AtPrime Q)]
        at hxy
      obtain ⟨⟨t, ht⟩, htxy⟩ := (IsLocalization.eq_iff_exists Q.primeCompl _).mp hxy
      obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hb_eq⟩ := IsLocalization.surj (Submonoid.powers g) t
      have hb : b ∉ P := by
        intro hbP
        have h1 : algebraMap A (Localization.Away g) b ∈ Q := Ideal.mem_map_of_mem _ hbP
        rw [← hb_eq] at h1
        have hu : IsUnit (algebraMap A (Localization.Away g) (g ^ m)) :=
          IsLocalization.map_units (Localization.Away g) (⟨g ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers g)
        rcases hu with ⟨u, hu⟩
        have : t * u.val ∈ Q := hu ▸ h1
        have htQ : t ∈ Q := by
          have := Ideal.mul_mem_right u.inv Q this
          simpa [mul_assoc] using this
        exact ht htQ
      have hbx : algebraMap A (Localization.Away g) (b * x) =
          algebraMap A (Localization.Away g) (b * y) := by
        simp only [map_mul, ← hb_eq]
        calc
          t * algebraMap A (Localization.Away g) (g ^ m) * algebraMap A (Localization.Away g) x
              = (t * algebraMap A (Localization.Away g) x) *
                algebraMap A (Localization.Away g) (g ^ m) := by ring
          _ = (t * algebraMap A (Localization.Away g) y) *
                algebraMap A (Localization.Away g) (g ^ m) := by rw [htxy]
          _ = t * algebraMap A (Localization.Away g) (g ^ m) *
                algebraMap A (Localization.Away g) y := by ring
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g) _).mp hbx
      have hgn : g ^ n ∉ P := fun h => hgP (hP_prime.mem_of_pow_mem n h)
      refine ⟨⟨g ^ n * b, hP_prime.mul_notMem hgn hb⟩, ?_⟩
      simpa [mul_assoc] using hn
  let e₁' : Localization.AtPrime Q ≃+* Localization.AtPrime P :=
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime Q) (Localization.AtPrime P)).toRingEquiv
  let e₂ : Localization.AtPrime P ≃+* Z.presheaf.stalk z :=
    @affineStalkEquiv Z U hU z hzU xSpec.isPrime
  exact IsRegularLocalRing.of_ringEquiv (e₁'.trans e₂)

private lemma isField_of_isRegularLocalRing_zero
    {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 0) : IsField R := by
  have hspan : (maximalIdeal R).spanFinrank = 0 := by
    have hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
      (isRegularLocalRing_iff (R := R)).mp inferInstance
    rw [hdim] at hreg
    exact_mod_cast hreg
  have hm_bot : maximalIdeal R = ⊥ := by
    obtain ⟨s, hs_card, hs_span⟩ :=
      Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal R))
    rw [hspan, Finset.card_eq_zero] at hs_card
    subst hs_card
    simpa using hs_span.symm
  exact IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm_bot

private lemma isField_stalk_of_smooth_discrete
    {k : Type} [Field k] {Z : Scheme.{0}} (pZ : Z ⟶ Spec (CommRingCat.of k))
    [Smooth pZ] [DiscreteTopology Z] (z : Z) :
    IsField (Z.presheaf.stalk z) := by
  have : IsRegularLocalRing (Z.presheaf.stalk z) := isRegularLocalRing_stalk_of_smooth pZ z
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let xSpec : Spec (CommRingCat.of Γ(Z, U)) := hU.isoSpec.hom.base ⟨z, hzU⟩
  let P : Ideal Γ(Z, U) := xSpec.asIdeal
  have hP_prime : P.IsPrime := xSpec.isPrime
  have hdim_loc : ringKrullDim (Localization.AtPrime P) = 0 := by
    have hne : Nonempty (PrimeSpectrum (Localization.AtPrime P)) :=
      ⟨⟨maximalIdeal (Localization.AtPrime P), inferInstance⟩⟩
    have hsub : Subsingleton (PrimeSpectrum (Localization.AtPrime P)) := by
      constructor
      intro q₁ q₂
      let e := IsLocalization.orderIsoOfPrime P.primeCompl (Localization.AtPrime P)
      have hle1 : (e ⟨q₁.asIdeal, q₁.isPrime⟩).1 ≤ P := by
        intro a ha
        by_contra haP
        exact Set.disjoint_left.mp (e ⟨q₁.asIdeal, q₁.isPrime⟩).2.2 haP ha
      have hle2 : (e ⟨q₂.asIdeal, q₂.isPrime⟩).1 ≤ P := by
        intro a ha
        by_contra haP
        exact Set.disjoint_left.mp (e ⟨q₂.asIdeal, q₂.isPrime⟩).2.2 haP ha
      have hspec : ∀ q : PrimeSpectrum Γ(Z, U), q.asIdeal ≤ P → q = xSpec := by
        intro q hq
        have hsp : q ⤳ xSpec := (PrimeSpectrum.le_iff_specializes q xSpec).mp hq
        have hsp' : (hU.isoSpec.inv.base q).val ⤳ (hU.isoSpec.inv.base xSpec).val :=
          (hsp.map hU.isoSpec.inv.continuous).map continuous_subtype_val
        have heq_z : (hU.isoSpec.inv.base q).val = (hU.isoSpec.inv.base xSpec).val := by
          rw [specializes_iff_mem_closure, (isClosed_discrete _).closure_eq, Set.mem_singleton_iff] at hsp'
          exact hsp'.symm
        have heq_u : hU.isoSpec.inv.base q = hU.isoSpec.inv.base xSpec :=
          Subtype.ext heq_z
        exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso hU.isoSpec.symm)).injective heq_u
      have h1 : (e ⟨q₁.asIdeal, q₁.isPrime⟩).1 = P :=
        congrArg PrimeSpectrum.asIdeal
          (hspec ⟨(e ⟨q₁.asIdeal, q₁.isPrime⟩).1, (e ⟨q₁.asIdeal, q₁.isPrime⟩).2.1⟩ hle1)
      have h2 : (e ⟨q₂.asIdeal, q₂.isPrime⟩).1 = P :=
        congrArg PrimeSpectrum.asIdeal
          (hspec ⟨(e ⟨q₂.asIdeal, q₂.isPrime⟩).1, (e ⟨q₂.asIdeal, q₂.isPrime⟩).2.1⟩ hle2)
      have heq_sub : e ⟨q₁.asIdeal, q₁.isPrime⟩ = e ⟨q₂.asIdeal, q₂.isPrime⟩ :=
        Subtype.ext (h1.trans h2.symm)
      exact PrimeSpectrum.ext (congrArg Subtype.val (e.injective heq_sub))
    rw [ringKrullDim, Order.krullDim_eq_zero]
  have e₂ : Localization.AtPrime P ≃+* Z.presheaf.stalk z :=
    @affineStalkEquiv Z U hU z hzU xSpec.isPrime
  have hdim_stalk : ringKrullDim (Z.presheaf.stalk z) = 0 := by
    rw [← ringKrullDim_eq_of_ringEquiv e₂, hdim_loc]
  exact isField_of_isRegularLocalRing_zero hdim_stalk

/-! ### Part 2: `SmoothProjective X 0` implies `IsFinite X.hom` -/

private lemma compactSpace_projectiveSpace (K : Type) [Field K] (n : ℕ) :
    CompactSpace (projectiveSpace K n).left := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
  let : GradedAlgebra A := MvPolynomial.gradedAlgebra
  change CompactSpace (Proj A)
  have hmem : ∀ i : Fin (n + 1), MvPolynomial.X i ∈ A 1 :=
    fun i => MvPolynomial.isHomogeneous_X K i
  have H : ∀ i : Fin (n + 1), IsCompact (Proj.basicOpen A (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)).1 := by
    intro i
    rw [← Proj.opensRange_awayι A (MvPolynomial.X i) (hmem i) Nat.zero_lt_one]
    exact isCompact_range (Proj.awayι A (MvPolynomial.X i) (hmem i) Nat.zero_lt_one).continuous
  have huniv : (Set.univ : Set (Proj A)) =
      ⋃ i : Fin (n + 1), (Proj.basicOpen A (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)).1 := by
    ext p
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    by_contra hall
    push Not at hall
    apply p.not_irrelevant_le
    intro q hq
    have hq0 : MvPolynomial.constantCoeff q = 0 := by
      have h0 : (DirectSum.decompose A q 0 : MvPolynomial (Fin (n + 1)) K) = 0 :=
        (HomogeneousIdeal.mem_irrelevant_iff A q).mp hq
      have hcc := congrArg MvPolynomial.constantCoeff h0
      rw [map_zero] at hcc
      have hsum := DirectSum.sum_support_decompose A q
      have hcc_sum : MvPolynomial.constantCoeff q =
          ∑ d ∈ (DirectSum.decompose A q).support,
            MvPolynomial.constantCoeff (DirectSum.decompose A q d : MvPolynomial (Fin (n + 1)) K) := by
        conv_lhs => rw [← hsum]
        rw [map_sum]
      rw [hcc_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      cases d with
      | zero => exact hcc
      | succ d =>
        have hhom : (DirectSum.decompose A q (d + 1) : MvPolynomial (Fin (n + 1)) K).IsHomogeneous (d + 1) :=
          (DirectSum.decompose A q (d + 1)).2
        rw [MvPolynomial.constantCoeff_eq]
        by_contra hc
        have hdeg := hhom hc
        simp at hdeg
    have hmem_span : q ∈ Ideal.span (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)) := by
      rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0
        rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq] at hm
        exact absurd hq0 hm
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
        exact ⟨i, Set.mem_univ i, hi⟩
    have hspan_le : Ideal.span (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)) ≤
        p.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hi := hall i
      by_contra hnot
      exact hi hnot
    exact hspan_le hmem_span
  rw [← isCompact_univ_iff, huniv]
  exact isCompact_iUnion H

private lemma finite_discrete_of_smoothProjective_zero
    {K : Type} [Field K] {X : Space K} (hX : SmoothProjective X 0) :
    Finite X.left ∧ DiscreteTopology X.left := by
  obtain ⟨hsm, hdim, n, i, hci⟩ := hX
  have : Smooth X.hom := hsm
  have : IsClosedImmersion i.left := hci
  have : CompactSpace (projectiveSpace K n).left := compactSpace_projectiveSpace K n
  have hcompX : CompactSpace X.left := by
    have hcl : IsClosed (Set.range i.left) := i.left.isClosedEmbedding.isClosed_range
    have hc : IsCompact (Set.range i.left) := hcl.isCompact
    exact isCompact_univ_iff.mp
      ((i.left.isClosedEmbedding.isCompact_preimage hc).of_isClosed_subset isClosed_univ
        (fun _ _ => Set.mem_range_self _))
  have : LocallyOfFiniteType X.hom := inferInstance
  have : IsLocallyNoetherian (Spec (CommRingCat.of K)) := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := ⟨⟩
  have hfin_comp : (irreducibleComponents X.left).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hclosed_sing : ∀ x : X.left, closure ({x} : Set X.left) = {x} := by
    intro x
    apply Set.Subset.antisymm _ subset_closure
    intro y hy
    rw [Set.mem_singleton_iff]
    by_contra hne
    let Z := irreducibleComponent x
    have hZ_mem : Z ∈ irreducibleComponents X.left := irreducibleComponent_mem_irreducibleComponents x
    have hZ_dim : topologicalKrullDim Z = 0 := hdim Z hZ_mem
    have hxZ : x ∈ Z := mem_irreducibleComponent
    have hcl_x_sub : closure ({x} : Set X.left) ⊆ Z :=
      isClosed_irreducibleComponent.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hxZ)
    have hyZ : y ∈ Z := hcl_x_sub hy
    have hcl_y_sub : closure ({y} : Set X.left) ⊆ closure ({x} : Set X.left) :=
      isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)
    have hcl_y_lt : closure ({y} : Set X.left) ⊂ closure ({x} : Set X.left) := by
      refine ssubset_iff_subset_ne.mpr ⟨hcl_y_sub, fun heq => hne ?_⟩
      have h1 : x ⤳ y := specializes_iff_mem_closure.mpr hy
      have h2 : y ⤳ x := specializes_iff_mem_closure.mpr (heq ▸ subset_closure rfl)
      exact (h1.antisymm h2).eq.symm
    have hirr_pre : ∀ (w : X.left) (hwZ : w ∈ Z) (hsub : closure ({w} : Set X.left) ⊆ Z),
        IsIrreducible (Subtype.val ⁻¹' closure ({w} : Set X.left) : Set Z) := by
      intro w hwZ hsub
      refine ⟨⟨⟨w, hwZ⟩, subset_closure rfl⟩, fun U V hU hV ⟨⟨u, huZ⟩, hucl, huU⟩ ⟨⟨v, hvZ⟩, hvcl, hvV⟩ => ?_⟩
      obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
      obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
      obtain ⟨p, hpcl, hpU', hpV'⟩ :=
        isIrreducible_singleton.closure.2 U' V' hU' hV' ⟨u, hucl, huU⟩ ⟨v, hvcl, hvV⟩
      exact ⟨⟨p, hsub hpcl⟩, hpcl, hpU', hpV'⟩
    let C₁ : TopologicalSpace.IrreducibleCloseds Z :=
      ⟨Subtype.val ⁻¹' closure ({y} : Set X.left),
        hirr_pre y hyZ (hcl_y_sub.trans hcl_x_sub),
        isClosed_closure.preimage continuous_subtype_val⟩
    let C₂ : TopologicalSpace.IrreducibleCloseds Z :=
      ⟨Subtype.val ⁻¹' closure ({x} : Set X.left),
        hirr_pre x hxZ hcl_x_sub,
        isClosed_closure.preimage continuous_subtype_val⟩
    have hlt_C : C₁ < C₂ := by
      refine lt_of_le_of_ne (fun a ha => hcl_y_sub ha) (fun heq => ?_)
      have hsub_eq : (C₁ : Set Z) = (C₂ : Set Z) := congrArg SetLike.coe heq
      have hxC₂ : (⟨x, hxZ⟩ : Z) ∈ (C₂ : Set Z) := subset_closure rfl
      rw [← hsub_eq] at hxC₂
      exact hcl_y_lt.2
        (isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hxC₂))
    let s : LTSeries (TopologicalSpace.IrreducibleCloseds Z) :=
      ⟨1, fun j => if j = 0 then C₁ else C₂, fun i => by fin_cases i; simpa using hlt_C⟩
    have : Nonempty (TopologicalSpace.IrreducibleCloseds Z) := ⟨C₁⟩
    have hle : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
      rw [topologicalKrullDim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr (le_iSup (fun u : LTSeries _ => (u.length : ℕ∞)) s)
    rw [hZ_dim] at hle
    exact absurd hle (by decide)
  have hcomp_sing : ∀ Z ∈ irreducibleComponents X.left, ∃ x : X.left, Z = {x} := by
    intro Z hZ
    have hcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    have hirr : IsIrreducible Z := hZ.1
    obtain ⟨x, hx⟩ := QuasiSober.sober hirr hcl
    refine ⟨x, ?_⟩
    rw [← hx, hclosed_sing x]
  have hfin_univ : (Set.univ : Set X.left).Finite := by
    have hunion : (Set.univ : Set X.left) = ⋃ Z ∈ irreducibleComponents X.left, Z := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, exists_prop, true_iff]
      exact ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
        mem_irreducibleComponent⟩
    rw [hunion]
    refine hfin_comp.biUnion fun Z hZ => ?_
    obtain ⟨x, rfl⟩ := hcomp_sing Z hZ
    exact Set.finite_singleton x
  have hfin : Finite X.left := Set.finite_univ_iff.mp hfin_univ
  have ht1 : T1Space X.left := ⟨fun x => by
    rw [← hclosed_sing x]; exact isClosed_closure⟩
  exact ⟨hfin, Finite.instDiscreteTopology⟩

private lemma isAffine_of_finite_discrete
    (Z : Scheme.{0}) [Finite Z] [DiscreteTopology Z] : IsAffine Z := by
  have hFintype : Fintype Z := Fintype.ofFinite Z
  let U : Z → Z.Opens := fun x => ⟨{x}, isOpen_discrete _⟩
  let Uc : Z → Z.Opens := fun x => ⟨{x}ᶜ, isOpen_discrete _⟩
  have hgluing : ∀ x : Z, ∃ e : Γ(Z, ⊤),
      Z.presheaf.map (homOfLE le_top : U x ⟶ ⊤).op e = 1 ∧
      Z.presheaf.map (homOfLE le_top : Uc x ⟶ ⊤).op e = 0 := by
    intro x
    let V : Bool → Z.Opens := fun b => if b then U x else Uc x
    let sf : ∀ b : Bool, Γ(Z, V b) := fun b =>
      match b with
      | true => 1
      | false => 0
    have hcover : (⊤ : Z.Opens) ≤ iSup V := by
      intro y _
      rw [TopologicalSpace.Opens.mem_iSup]
      by_cases hy : y = x
      · exact ⟨true, by simpa [V, U] using hy⟩
      · exact ⟨false, by simpa [V, Uc] using hy⟩
    have hcompat : ∀ b₁ b₂ : Bool,
        Z.presheaf.map (homOfLE inf_le_left : V b₁ ⊓ V b₂ ⟶ V b₁).op (sf b₁) =
        Z.presheaf.map (homOfLE inf_le_right : V b₁ ⊓ V b₂ ⟶ V b₂).op (sf b₂) := by
      intro b₁ b₂
      cases b₁ <;> cases b₂
      · rfl
      · have hbot : V false ⊓ V true = ⊥ := by
          ext y; simp [V, U, Uc]
        exact TopCat.Sheaf.eq_of_locally_eq' Z.sheaf (fun i : Empty => Empty.elim i) (V false ⊓ V true)
          (fun i => Empty.elim i) (fun y hy => by rw [hbot] at hy; simp at hy) _ _ (fun i => Empty.elim i)
      · have hbot : V true ⊓ V false = ⊥ := by
          ext y; simp [V, U, Uc]
        exact TopCat.Sheaf.eq_of_locally_eq' Z.sheaf (fun i : Empty => Empty.elim i) (V true ⊓ V false)
          (fun i => Empty.elim i) (fun y hy => by rw [hbot] at hy; simp at hy) _ _ (fun i => Empty.elim i)
      · rfl
    obtain ⟨e, he, _⟩ := TopCat.Sheaf.existsUnique_gluing' Z.sheaf V ⊤
      (fun _ => homOfLE le_top) hcover sf hcompat
    exact ⟨e, he true, he false⟩
  choose e he1 he0 using hgluing
  have hbasic : ∀ x : Z, Z.basicOpen (e x) = U x := by
    intro x
    ext y
    simp only [SetLike.mem_coe, Scheme.mem_basicOpen_top]
    by_cases hy : y = x
    · subst y
      simp only [U, TopologicalSpace.Opens.mem_mk, Set.mem_singleton_iff, iff_true]
      have hg : Z.presheaf.germ ⊤ x trivial (e x) = 1 := by
        have h := TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE le_top : U x ⟶ ⊤)
          x (Set.mem_singleton x) (e x)
        rw [← h, he1 x, map_one]
      rw [hg]
      exact isUnit_one
    · simp only [U, TopologicalSpace.Opens.mem_mk, Set.mem_singleton_iff, hy, iff_false]
      have hg : Z.presheaf.germ ⊤ y trivial (e x) = 0 := by
        have h := TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE le_top : Uc x ⟶ ⊤)
          y hy (e x)
        rw [← h, he0 x, map_zero]
      rw [hg]
      exact not_isUnit_zero
  have hsum : ∑ x : Z, e x = 1 := by
    have hcover : (⊤ : Z.Opens) ≤ iSup U := by
      intro y _
      rw [TopologicalSpace.Opens.mem_iSup]
      exact ⟨y, Set.mem_singleton y⟩
    apply TopCat.Sheaf.eq_of_locally_eq' Z.sheaf U ⊤ (fun _ => homOfLE le_top) hcover
    intro y
    change (Z.presheaf.map (homOfLE le_top : U y ⟶ ⊤).op).hom (∑ x : Z, e x) =
      (Z.presheaf.map (homOfLE le_top : U y ⟶ ⊤).op).hom 1
    rw [map_sum, map_one, Finset.sum_eq_single y]
    · exact he1 y
    · intro x _ hxy
      have hle : U y ≤ Uc x := fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]; exact hxy.symm
      have hcomp : (homOfLE le_top : U y ⟶ ⊤) = homOfLE hle ≫ homOfLE le_top := rfl
      change Z.presheaf.map (homOfLE le_top : U y ⟶ ⊤).op (e x) = 0
      rw [hcomp, op_comp, Functor.map_comp]
      change Z.presheaf.map (homOfLE hle).op (Z.presheaf.map (homOfLE le_top).op (e x)) = 0
      rw [he0 x, map_zero]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  apply isAffine_of_isAffineOpen_basicOpen (Set.range e)
  · rw [Ideal.eq_top_iff_one, ← hsum]
    exact Ideal.sum_mem _ fun x _ => Ideal.subset_span (Set.mem_range_self x)
  · rintro _ ⟨x, rfl⟩
    rw [hbasic x]
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hres : Z.basicOpen (Z.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (e x)) = U x := by
      rw [Scheme.basicOpen_res, hbasic x]
      exact inf_eq_right.mpr (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hxV)
    rw [← hres]
    exact hV.basicOpen _

private lemma isFinite_of_smoothProjective_zero
    {K : Type} [Field K] {X : Space K} (hX : SmoothProjective X 0) :
    IsFinite X.hom := by
  have ⟨hfin, hdisc⟩ := finite_discrete_of_smoothProjective_zero hX
  have : Smooth X.hom := hX.1
  have : LocallyOfFiniteType X.hom := inferInstance
  have : IsAffine X.left := isAffine_of_finite_discrete X.left
  have : Fintype X.left := Fintype.ofFinite X.left
  let U : X.left → X.left.Opens := fun x => ⟨{x}, isOpen_discrete _⟩
  let φ : K →+* Γ(X.left, ⊤) :=
    X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  let : Algebra K Γ(X.left, ⊤) := φ.toAlgebra
  have hfin_sing : ∀ x : X.left,
      let : Algebra K Γ(X.left, U x) :=
        ((X.left.presheaf.map (homOfLE le_top : U x ⟶ ⊤).op).hom.comp φ).toAlgebra
      Module.Finite K Γ(X.left, U x) := by
    intro x
    let : Algebra K Γ(X.left, U x) :=
      ((X.left.presheaf.map (homOfLE le_top : U x ⟶ ⊤).op).hom.comp φ).toAlgebra
    have hfield_stalk : IsField (X.left.presheaf.stalk x) :=
      isField_stalk_of_smooth_discrete X.hom x
    have hgerm_bij : Function.Bijective (X.left.presheaf.germ (U x) x (Set.mem_singleton x)).hom := by
      constructor
      · intro a b hab
        obtain ⟨W, hxW, hW_le, hW_le2, heq⟩ := TopCat.Presheaf.germ_eq X.left.presheaf x
          (Set.mem_singleton x) (Set.mem_singleton x) a b hab
        have hW_eq : W = U x := le_antisymm (leOfHom hW_le) (fun y hy => by
          rw [Set.mem_singleton_iff.mp hy]; exact hxW)
        subst hW_eq
        have h1 : hW_le = 𝟙 (U x) := Subsingleton.elim _ _
        have h2 : hW_le2 = 𝟙 (U x) := Subsingleton.elim _ _
        rw [h1, h2] at heq
        simpa using heq
      · intro s
        obtain ⟨W, hxW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf s
        have hle : U x ≤ W := fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hxW
        refine ⟨X.left.presheaf.map (homOfLE hle).op t, ?_⟩
        exact TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE hle) x (Set.mem_singleton x) t
    have hfield_U : IsField Γ(X.left, U x) :=
      (RingEquiv.ofBijective _ hgerm_bij).isField hfield_stalk
    let : Field Γ(X.left, U x) := hfield_U.toField
    have haff_U : IsAffineOpen (U x) := by
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
        X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      let Uc : X.left.Opens := ⟨{x}ᶜ, isOpen_discrete _⟩
      let W : Bool → X.left.Opens := fun b => if b then U x else Uc
      let sf : ∀ b : Bool, Γ(X.left, W b) := fun b => match b with | true => 1 | false => 0
      have hcov : (⊤ : X.left.Opens) ≤ iSup W := by
        intro y _; rw [TopologicalSpace.Opens.mem_iSup]
        by_cases hy : y = x
        · exact ⟨true, by simpa [W, U] using hy⟩
        · exact ⟨false, by simpa [W, Uc] using hy⟩
      have hcomp : ∀ b₁ b₂ : Bool,
          X.left.presheaf.map (homOfLE inf_le_left : W b₁ ⊓ W b₂ ⟶ W b₁).op (sf b₁) =
          X.left.presheaf.map (homOfLE inf_le_right : W b₁ ⊓ W b₂ ⟶ W b₂).op (sf b₂) := by
        intro b₁ b₂
        cases b₁ <;> cases b₂
        · rfl
        · have hbot : W false ⊓ W true = ⊥ := by ext y; simp [W, U, Uc]
          exact TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf (fun i : Empty => Empty.elim i)
            (W false ⊓ W true) (fun i => Empty.elim i)
            (fun y hy => by rw [hbot] at hy; simp at hy) _ _ (fun i => Empty.elim i)
        · have hbot : W true ⊓ W false = ⊥ := by ext y; simp [W, U, Uc]
          exact TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf (fun i : Empty => Empty.elim i)
            (W true ⊓ W false) (fun i => Empty.elim i)
            (fun y hy => by rw [hbot] at hy; simp at hy) _ _ (fun i => Empty.elim i)
        · rfl
      obtain ⟨e, he, _⟩ := TopCat.Sheaf.existsUnique_gluing' X.left.sheaf W ⊤
        (fun _ => homOfLE le_top) hcov sf hcomp
      let e' : Γ(X.left, ⊤) := e
      have he1 : X.left.presheaf.map (homOfLE le_top : U x ⟶ ⊤).op e' = 1 := he true
      have he0 : X.left.presheaf.map (homOfLE le_top : Uc ⟶ ⊤).op e' = 0 := he false
      have hb : X.left.basicOpen e' = U x := by
        ext y; simp only [SetLike.mem_coe, Scheme.mem_basicOpen_top]
        by_cases hy : y = x
        · subst y
          simp only [U, TopologicalSpace.Opens.mem_mk, Set.mem_singleton_iff, iff_true]
          have hg := TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE le_top : U x ⟶ ⊤)
            x (Set.mem_singleton x) e'
          rw [← hg, he1, map_one]; exact isUnit_one
        · simp only [U, TopologicalSpace.Opens.mem_mk, Set.mem_singleton_iff, hy, iff_false]
          have hyUc : y ∈ Uc := hy
          have hg := TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE le_top : Uc ⟶ ⊤)
            y hyUc e'
          rw [← hg, he0, map_zero]; exact not_isUnit_zero
      have hres : X.left.basicOpen (X.left.presheaf.map (homOfLE le_top : V ⟶ ⊤).op e') = U x := by
        rw [Scheme.basicOpen_res, hb]
        exact inf_eq_right.mpr (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hxV)
      rw [← hres]
      exact hV.basicOpen _
    have hft_app : (X.hom.appLE ⊤ (U x) (by simp)).hom.FiniteType :=
      LocallyOfFiniteType.finiteType_appLE X.hom (isAffineOpen_top _) haff_U (by simp)
    have hft_k : (algebraMap K Γ(X.left, U x)).FiniteType := by
      have hcomp_eq : algebraMap K Γ(X.left, U x) =
          (X.hom.appLE ⊤ (U x) (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom := by
        ext c
        simp only [RingHom.comp_apply, Scheme.Hom.appLE]
        rfl
      rw [hcomp_eq]
      exact RingHom.FiniteType.comp hft_app
        (RingHom.FiniteType.of_surjective _
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).2)
    have hfin_hom : (algebraMap K Γ(X.left, U x)).Finite :=
      RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hft_k
    exact hfin_hom
  let : ∀ x : X.left, Algebra K Γ(X.left, U x) := fun x =>
    ((X.left.presheaf.map (homOfLE le_top : U x ⟶ ⊤).op).hom.comp φ).toAlgebra
  have : ∀ x : X.left, Module.Finite K Γ(X.left, U x) := hfin_sing
  let res : Γ(X.left, ⊤) →ₗ[K] (∀ x : X.left, Γ(X.left, U x)) :=
    { toFun := fun s x => X.left.presheaf.map (homOfLE le_top : U x ⟶ ⊤).op s
      map_add' := fun a b => by ext x; exact map_add _ a b
      map_smul' := fun c a => by
        ext x
        change X.left.presheaf.map (homOfLE le_top : U x ⟶ ⊤).op (φ c * a) =
          ((X.left.presheaf.map (homOfLE le_top : U x ⟶ ⊤).op).hom (φ c)) *
          (X.left.presheaf.map (homOfLE le_top : U x ⟶ ⊤).op a)
        exact map_mul _ _ _ }
  have hres_inj : Function.Injective res := by
    intro a b hab
    have hcover : (⊤ : X.left.Opens) ≤ iSup U := by
      intro y _; rw [TopologicalSpace.Opens.mem_iSup]; exact ⟨y, Set.mem_singleton y⟩
    exact TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf U ⊤ (fun _ => homOfLE le_top) hcover
      a b (fun x => congrFun hab x)
  have hmod_K : Module.Finite K Γ(X.left, ⊤) := Module.Finite.of_injective res hres_inj
  have hring_fin : X.hom.appTop.hom.Finite := by
    have hcomp : X.hom.appTop.hom =
        (algebraMap K Γ(X.left, ⊤)).comp (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom := by
      ext c
      change X.hom.appTop.hom c =
        X.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom c))
      congr 1
      exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id c).symm
    rw [hcomp]
    exact RingHom.Finite.comp hmod_K
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).hom).2)
  have hspec_fin : IsFinite (Spec.map X.hom.appTop) := (IsFinite.SpecMap_iff _).mpr hring_fin
  have hfac : X.hom = X.left.isoSpec.hom ≫ Spec.map X.hom.appTop ≫
      (Spec (CommRingCat.of K)).isoSpec.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact Scheme.toSpecΓ_naturality X.hom
  rw [hfac]
  infer_instance

/-! ### Part 3: Properties of finite smooth schemes over a perfect field -/

private lemma finite_discrete_of_isFinite_over_field
    {K : Type} [Field K] {Y : Space K} [IsFinite Y.hom] :
    Finite Y.left ∧ DiscreteTopology Y.left := by
  have : IsAffine Y.left := isAffine_of_isAffineHom Y.hom
  have hfin_app : Y.hom.appTop.hom.Finite := Scheme.Hom.finite_appTop Y.hom
  let R := Γ(Y.left, ⊤)
  let φ : K →+* R := Y.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  let : Algebra K R := φ.toAlgebra
  have hmod_R : Module.Finite K R := by
    have hring : φ.Finite :=
      RingHom.Finite.comp hfin_app
        (RingHom.Finite.of_surjective _
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).2)
    exact hring
  have hnoeth_R : IsNoetherianRing R := isNoetherian_of_tower K (S := R) inferInstance
  have hmax_all : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal := by
    intro p
    have : p.asIdeal.IsPrime := p.isPrime
    have : IsDomain (R ⧸ p.asIdeal) := Ideal.Quotient.isDomain p.asIdeal
    have : Module.Finite K (R ⧸ p.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K p.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have : Algebra.IsIntegral K (R ⧸ p.asIdeal) := Algebra.IsIntegral.of_finite K _
    have : IsField (R ⧸ p.asIdeal) :=
      (Algebra.IsIntegral.isField_iff_isField (R := K) (S := R ⧸ p.asIdeal)
        (RingHom.injective (algebraMap K (R ⧸ p.asIdeal)))).mp (Field.toIsField K)
    exact Ideal.Quotient.maximal_ideal_iff_isField_quotient p.asIdeal |>.mpr this
  have ht1_spec : T1Space (PrimeSpectrum R) := ⟨fun p => by
    rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    exact hmax_all p⟩
  have hnoeth_spec : TopologicalSpace.NoetherianSpace (PrimeSpectrum R) := inferInstance
  have hfin_comp : (irreducibleComponents (PrimeSpectrum R)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hfin_spec : Finite (PrimeSpectrum R) := by
    apply Set.finite_univ_iff.mp
    have hunion : (Set.univ : Set (PrimeSpectrum R)) =
        ⋃ Z ∈ irreducibleComponents (PrimeSpectrum R), Z := by
      ext p; simp only [Set.mem_univ, Set.mem_iUnion, exists_prop, true_iff]
      exact ⟨irreducibleComponent p, irreducibleComponent_mem_irreducibleComponents p,
        mem_irreducibleComponent⟩
    rw [hunion]
    refine hfin_comp.biUnion fun Z hZ => ?_
    obtain ⟨p, hp⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    have hcl : closure ({p} : Set (PrimeSpectrum R)) = {p} := isClosed_singleton.closure_eq
    rw [← hp, hcl]
    exact Set.finite_singleton p
  have hdisc_spec : DiscreteTopology (PrimeSpectrum R) := Finite.instDiscreteTopology
  let e : Y.left ≃ₜ PrimeSpectrum R := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso Y.left.isoSpec)
  refine ⟨Finite.of_equiv _ e.symm.toEquiv, ?_⟩
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  have hopen : IsOpen (e ⁻¹' (e.symm ⁻¹' s)) := (isOpen_discrete _).preimage e.continuous
  convert hopen using 1
  ext x; simp

private lemma specializes_iff_eq_of_discrete
    {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] {x y : Y} :
    y ⤳ x ↔ y = x := by
  rw [specializes_iff_mem_closure, (isClosed_discrete ({y} : Set Y)).closure_eq,
    Set.mem_singleton_iff, eq_comm]

private lemma pointDim_eq_zero_of_discrete
    (Y : Scheme.{0}) [DiscreteTopology Y] (x : Y) :
    pointDim Y x = 0 := by
  unfold pointDim
  rw [(isClosed_discrete ({x} : Set Y)).closure_eq]
  have hne : Nonempty (TopologicalSpace.IrreducibleCloseds ({x} : Set Y)) :=
    ⟨⟨Set.univ, ⟨⟨⟨x, Set.mem_singleton x⟩, trivial⟩,
      fun _ _ _ _ ⟨⟨a, ha⟩, _, hU⟩ ⟨⟨b, hb⟩, _, hV⟩ =>
        ⟨⟨x, Set.mem_singleton x⟩, trivial,
          by cases Set.mem_singleton_iff.mp ha; exact hU,
          by cases Set.mem_singleton_iff.mp hb; exact hV⟩⟩, isClosed_univ⟩⟩
  have hsub : Subsingleton (TopologicalSpace.IrreducibleCloseds ({x} : Set Y)) := by
    constructor
    intro A B
    ext ⟨a, ha⟩
    have hax : a = x := Set.mem_singleton_iff.mp ha
    subst hax
    obtain ⟨⟨a₁, ha₁⟩, hA⟩ := A.isIrreducible.nonempty
    obtain ⟨⟨b₁, hb₁⟩, hB⟩ := B.isIrreducible.nonempty
    have h1 : a₁ = a := Set.mem_singleton_iff.mp ha₁
    have h2 : b₁ = a := Set.mem_singleton_iff.mp hb₁
    subst h1; subst h2
    exact ⟨fun _ => hB, fun _ => hA⟩
  rw [topologicalKrullDim, Order.krullDim_eq_zero]

private lemma not_principal_zero_of_discrete
    {R : Type} [CommRing R] {Y : Scheme.{0}} [DiscreteTopology Y] (z : Cycle Y R) :
    ¬ Principal 0 z := by
  rintro ⟨y, hy, _⟩
  rw [pointDim_eq_zero_of_discrete Y y] at hy
  exact absurd hy (by decide)

private lemma rationallyEquivalent_zero_iff_eq
    {R : Type} [CommRing R] {Y : Scheme.{0}} [DiscreteTopology Y] (a b : Cycle Y R) :
    RationallyEquivalent 0 a b ↔ a = b := by
  unfold RationallyEquivalent
  have hempty : {z : Cycle Y R | Principal 0 z} = ∅ := by
    ext z; simp [not_principal_zero_of_discrete]
  rw [hempty, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero]

private lemma isSimpleModule_self_of_field (A : Type) [Field A] :
    IsSimpleModule A A := by
  refine { eq_bot_or_eq_top := fun p => ?_ }
  by_cases h : p = ⊥
  · exact Or.inl h
  · right
    rw [eq_top_iff]
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ p, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h
      rw [eq_bot_iff]
      intro y hy
      exact Ideal.mem_bot.mpr (hall y hy)
    intro y _
    have : y = (y * x⁻¹) • x := by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0]
    rw [this]
    exact p.smul_mem _ hx

private lemma intersectionNumber_zero_of_field_stalk
    {Y : Scheme.{0}} [DiscreteTopology Y] {x y z : Y} (h : y ⤳ x) (g : z ⤳ x)
    (hf : IsField (Y.presheaf.stalk x)) :
    intersectionNumber 0 h g = 1 := by
  unfold intersectionNumber
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
  let A := Y.presheaf.stalk x
  let : Field A := hf.toField
  have hker_h : RingHom.ker (atGeneric h) = ⊥ :=
    eq_bot_iff.mpr fun a ha => (RingHom.injective (atGeneric h)) (by simpa using ha)
  have hker_g : RingHom.ker (atGeneric g) = ⊥ :=
    eq_bot_iff.mpr fun a ha => (RingHom.injective (atGeneric g)) (by simpa using ha)
  let M : ModuleCat A := ModuleCat.of A (A ⧸ RingHom.ker (atGeneric h))
  let N : ModuleCat A := ModuleCat.of A (A ⧸ RingHom.ker (atGeneric g))
  have eM : M ≅ ModuleCat.of A A :=
    (Submodule.quotEquivOfEqBot _ hker_h).toModuleIso
  have eN : N ≅ ModuleCat.of A A :=
    (Submodule.quotEquivOfEqBot _ hker_g).toModuleIso
  have eTor : (((Tor (ModuleCat A) 0).obj M).obj N) ≅ ModuleCat.of A A :=
    ((((tensoringLeft (ModuleCat A)).obj M).leftDerivedZeroIsoSelf).app N) ≪≫
      (tensorIso eM eN) ≪≫
      (TensorProduct.lid A A).toModuleIso
  have eLin : ((((Tor (ModuleCat A) 0).obj M).obj N) : Type) ≃ₗ[A] A :=
    eTor.toLinearEquiv
  have hlen : Module.length A (((Tor (ModuleCat A) 0).obj M).obj N) = 1 := by
    rw [Module.length_eq_one_iff]
    exact eLin.symm.isSimpleModule_iff.mp (isSimpleModule_self_of_field A)
  change ((Module.length A (((Tor (ModuleCat A) 0).obj M).obj N)).toNat : ℤ) = 1
  rw [hlen]
  rfl

private lemma properIntersection_zero_iff
    {R : Type} [CommRing R] {Y : Scheme.{0}} [DiscreteTopology Y]
    (hf : ∀ x : Y, IsField (Y.presheaf.stalk x))
    (a b c : Cycle Y R) :
    ProperIntersection 0 a b c ↔ ∀ x : Y, c x = a x * b x := by
  unfold ProperIntersection
  have hdim : ∀ y ∈ a.support, ∀ z ∈ b.support, ∀ x : Y, y ⤳ x → z ⤳ x → pointDim Y x ≤ (0 : ℕ) := by
    intro _ _ _ _ x _ _
    rw [pointDim_eq_zero_of_discrete Y x]
    exact le_rfl
  rw [and_iff_right hdim]
  simp only [Nat.mul_zero]
  refine forall_congr' fun x => ?_
  have hsum : (a.sum fun y r => b.sum fun z s =>
      if h : y ⤳ x ∧ z ⤳ x ∧ pointDim Y x = (0 : ℕ) then
        r * s * (intersectionNumber 0 h.1 h.2.1 : R)
      else 0) = a x * b x := by
    rw [Finsupp.sum]
    have hinner : ∀ y r, (b.sum fun z s =>
        if h : y ⤳ x ∧ z ⤳ x ∧ pointDim Y x = (0 : ℕ) then
          r * s * (intersectionNumber 0 h.1 h.2.1 : R)
        else 0) = if y = x then r * b x else 0 := by
      intro y r
      by_cases hyx : y = x
      · subst y
        rw [if_pos rfl, Finsupp.sum]
        by_cases hx : x ∈ b.support
        · rw [Finset.sum_eq_single x]
          · have hcond : x ⤳ x ∧ x ⤳ x ∧ pointDim Y x = (0 : ℕ) :=
              ⟨specializes_rfl, specializes_rfl, pointDim_eq_zero_of_discrete Y x⟩
            rw [dif_pos hcond, intersectionNumber_zero_of_field_stalk _ _ (hf x)]
            simp
          · intro z _ hzx
            rw [dif_neg]
            rintro ⟨_, hsp, _⟩
            exact hzx (specializes_iff_eq_of_discrete.mp hsp)
          · intro hx'; exact absurd hx hx'
        · have hbx : b x = 0 := Finsupp.notMem_support_iff.mp hx
          rw [hbx, mul_zero]
          refine Finset.sum_eq_zero fun z hz => ?_
          rw [dif_neg]
          rintro ⟨_, hsp, _⟩
          exact hx (specializes_iff_eq_of_discrete.mp hsp ▸ hz)
      · rw [if_neg hyx, Finsupp.sum]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [dif_neg]
        rintro ⟨hsp, _, _⟩
        exact hyx (specializes_iff_eq_of_discrete.mp hsp)
    simp_rw [hinner]
    by_cases hx : x ∈ a.support
    · rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx]
      · intro hx'; exact absurd hx hx'
    · have hax : a x = 0 := Finsupp.notMem_support_iff.mp hx
      rw [hax, zero_mul]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      simp [hyx]
  rw [hsum]

private lemma pull_zero_iff
    {R : Type} [CommRing R] {Y Z : Scheme.{0}} [DiscreteTopology Z]
    (f : Z ⟶ Y) (a : Cycle Y R) (b : Cycle Z R) :
    Pull f 0 a b ↔ ∀ x : Z, b x = a (f x) := by
  unfold Pull
  refine forall_congr' fun x => ?_
  simp [pointDim_eq_zero_of_discrete Z x]

private def specKToResidueFieldHom {K : Type} [Field K] (Y : Space K) (y : Y.left) :
    CommRingCat.of K ⟶ Y.left.residueField y :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    (Spec (CommRingCat.of K)).evaluation ⊤ (Y.hom y) trivial ≫
    Y.hom.residueFieldMap y

private lemma specMap_specKToResidueFieldHom {K : Type} [Field K] (Y : Space K) (y : Y.left) :
    Spec.map (specKToResidueFieldHom Y y) =
      Y.left.fromSpecResidueField y ≫ Y.hom := by
  dsimp only [specKToResidueFieldHom]
  rw [Spec.map_comp, Spec.map_comp]
  have : (Y.hom y).asIdeal.IsPrime := (Y.hom y).isPrime
  have h1 : Spec.map ((Spec (CommRingCat.of K)).evaluation ⊤ (Y.hom y) trivial) ≫
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv =
      (Spec (CommRingCat.of K)).fromSpecResidueField (Y.hom y) := by
    rw [← Spec.map_comp]
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (Spec (CommRingCat.of K)).evaluation ⊤ (Y.hom y) trivial =
        CommRingCat.ofHom (algebraMap K (Y.hom y).asIdeal.ResidueField) ≫
          (Scheme.Spec.residueFieldIso (CommRingCat.of K) (Y.hom y)).inv :=
      (Scheme.Spec.algebraMap_residueFieldIso_inv (R := CommRingCat.of K) (Y.hom y)).symm
    rw [h2, Spec.map_comp, Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  rw [Category.assoc, h1, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

private lemma residueField_finite_over_K
    {K : Type} [Field K] {Y : Space K} [IsFinite Y.hom] [DiscreteTopology Y.left] (y : Y.left) :
    let : Algebra K (Y.left.residueField y) := (specKToResidueFieldHom Y y).hom.toAlgebra
    Module.Finite K (Y.left.residueField y) := by
  have hcl : IsClosed ({y} : Set Y.left) := isClosed_discrete _
  have hci : IsClosedImmersion (Y.left.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hcl
  have : IsFinite (Y.left.fromSpecResidueField y) := inferInstance
  have hfin_comp : IsFinite (Y.left.fromSpecResidueField y ≫ Y.hom) := inferInstance
  have hspec_fin : IsFinite (Spec.map (specKToResidueFieldHom Y y)) := by
    rw [specMap_specKToResidueFieldHom]
    exact hfin_comp
  exact (IsFinite.SpecMap_iff _).mp hspec_fin

/-! ### Part 4: Geometric points over `AlgebraicClosure K` and fiber counting -/

private abbrev basePt (K : Type) [Field K] : Space K :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

private def evalPt {K : Type} [Field K] (Y : Space K) (φ : basePt K ⟶ Y) : Y.left :=
  φ.left (IsLocalRing.closedPoint (AlgebraicClosure K))

private lemma evalPt_comp {K : Type} [Field K] {Y Z : Space K} (f : Z ⟶ Y) (φ : basePt K ⟶ Z) :
    evalPt Y (φ ≫ f) = f.left (evalPt Z φ) := rfl

private lemma sigma_subtype_ext {α : Type*} {β : α → Type*} {P : ∀ a, β a → Prop}
    {q : Σ a, β a} {a₂ : α} {b₂ : β a₂} {h₁ : P q.1 q.2} {h₂ : P a₂ b₂}
    (h : q = ⟨a₂, b₂⟩) :
    (⟨q.1, ⟨q.2, h₁⟩⟩ : Σ a, {b : β a // P a b}) = ⟨a₂, ⟨b₂, h₂⟩⟩ := by
  cases h; rfl

private def geoEquiv {K : Type} [Field K] (Y : Space K) :
    (basePt K ⟶ Y) ≃
      Σ y : Y.left,
        { τ : Y.left.residueField y ⟶ CommRingCat.of (AlgebraicClosure K) //
            specKToResidueFieldHom Y y ≫ τ = CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) } where
  toFun φ :=
    let p := Scheme.SpecToEquivOfField (AlgebraicClosure K) Y.left φ.left
    ⟨p.1, ⟨p.2, by
      apply Spec.map_injective
      rw [Spec.map_comp, specMap_specKToResidueFieldHom, ← Category.assoc]
      have hinv : Spec.map p.2 ≫ Y.left.fromSpecResidueField p.1 = φ.left :=
        (Scheme.SpecToEquivOfField (AlgebraicClosure K) Y.left).left_inv φ.left
      rw [hinv]
      exact φ.w⟩⟩
  invFun := fun ⟨y, τ, hτ⟩ =>
    Over.homMk (Spec.map τ ≫ Y.left.fromSpecResidueField y) (by
      dsimp only [basePt]
      rw [Category.assoc, ← specMap_specKToResidueFieldHom, ← Spec.map_comp, hτ]
      rfl)
  left_inv φ := by
    ext : 1
    exact (Scheme.SpecToEquivOfField (AlgebraicClosure K) Y.left).left_inv φ.left
  right_inv := fun ⟨y, τ, hτ⟩ => by
    dsimp only
    exact @sigma_subtype_ext Y.left
      (fun z => Y.left.residueField z ⟶ CommRingCat.of (AlgebraicClosure K))
      (fun z σ => specKToResidueFieldHom Y z ≫ σ = CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
      ((Scheme.SpecToEquivOfField (AlgebraicClosure K) Y.left)
        (Spec.map τ ≫ Y.left.fromSpecResidueField y))
      y τ _ hτ
      ((Scheme.SpecToEquivOfField (AlgebraicClosure K) Y.left).right_inv ⟨y, τ⟩)

private def geoVal {K : Type} [Field K] (Y : Space K) (φ : basePt K ⟶ Y) :
    Y.left.residueField (evalPt Y φ) ⟶ CommRingCat.of (AlgebraicClosure K) :=
  (geoEquiv Y φ).2.1

private lemma geoVal_specMap_fromSpec {K : Type} [Field K] (Y : Space K) (φ : basePt K ⟶ Y) :
    Spec.map (geoVal Y φ) ≫ Y.left.fromSpecResidueField (evalPt Y φ) = φ.left :=
  (Scheme.SpecToEquivOfField (AlgebraicClosure K) Y.left).left_inv φ.left

private lemma geoEquiv_fst {K : Type} [Field K] (Y : Space K) (φ : basePt K ⟶ Y) :
    (geoEquiv Y φ).1 = evalPt Y φ := rfl

private lemma evalPt_surjective
    {K : Type} [Field K] {Y : Space K} [IsFinite Y.hom] [DiscreteTopology Y.left] :
    Function.Surjective (evalPt Y) := by
  intro y
  let : Algebra K (Y.left.residueField y) := (specKToResidueFieldHom Y y).hom.toAlgebra
  have : Module.Finite K (Y.left.residueField y) := residueField_finite_over_K y
  have : Algebra.IsAlgebraic K (Y.left.residueField y) := Algebra.IsAlgebraic.of_finite K _
  let τ : Y.left.residueField y →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨(geoEquiv Y).symm ⟨y, CommRingCat.ofHom τ.toRingHom, by ext c; exact τ.commutes c⟩, ?_⟩
  rw [← geoEquiv_fst, Equiv.apply_symm_apply]

private lemma finite_geoPts
    {K : Type} [Field K] [PerfectField K] {Y : Space K} [IsFinite Y.hom] :
    Finite (basePt K ⟶ Y) := by
  have ⟨hfin, hdisc⟩ := finite_discrete_of_isFinite_over_field (Y := Y)
  have hfib : ∀ y : Y.left, Finite { τ : Y.left.residueField y ⟶ CommRingCat.of (AlgebraicClosure K) //
      specKToResidueFieldHom Y y ≫ τ = CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) } := by
    intro y
    let : Algebra K (Y.left.residueField y) := (specKToResidueFieldHom Y y).hom.toAlgebra
    have : Module.Finite K (Y.left.residueField y) := residueField_finite_over_K y
    let e : { τ : Y.left.residueField y ⟶ CommRingCat.of (AlgebraicClosure K) //
        specKToResidueFieldHom Y y ≫ τ = CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) } ≃
        (Y.left.residueField y →ₐ[K] AlgebraicClosure K) :=
      { toFun := fun ⟨τ, hτ⟩ =>
          { toRingHom := τ.hom
            commutes' := fun c => ConcreteCategory.congr_hom hτ c }
        invFun := fun σ => ⟨CommRingCat.ofHom σ.toRingHom, by ext c; exact σ.commutes c⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    exact Finite.of_equiv _ e.symm
  exact Finite.of_equiv _ (geoEquiv Y).symm

private lemma card_geoFiber
    {K : Type} [Field K] [PerfectField K] {Y Z : Space K}
    [IsFinite Y.hom] [IsFinite Z.hom]
    (f : Z ⟶ Y) (φ : basePt K ⟶ Y) (z : Z.left) (hz : f.left z = evalPt Y φ) :
    let : Algebra (Y.left.residueField (f.left z)) (Z.left.residueField z) :=
      (f.left.residueFieldMap z).hom.toAlgebra
    Nat.card {ψ : basePt K ⟶ Z // evalPt Z ψ = z ∧ ψ ≫ f = φ} =
      Module.finrank (Y.left.residueField (f.left z)) (Z.left.residueField z) := by
  have ⟨_, _⟩ := finite_discrete_of_isFinite_over_field (Y := Y)
  have ⟨_, _⟩ := finite_discrete_of_isFinite_over_field (Y := Z)
  let : Algebra K (Y.left.residueField (f.left z)) := (specKToResidueFieldHom Y (f.left z)).hom.toAlgebra
  let : Algebra K (Z.left.residueField z) := (specKToResidueFieldHom Z z).hom.toAlgebra
  let : Algebra (Y.left.residueField (f.left z)) (Z.left.residueField z) :=
    (f.left.residueFieldMap z).hom.toAlgebra
  have hspec_rf : specKToResidueFieldHom Y (f.left z) ≫ f.left.residueFieldMap z =
      specKToResidueFieldHom Z z := by
    apply Spec.map_injective
    rw [Spec.map_comp, specMap_specKToResidueFieldHom, specMap_specKToResidueFieldHom,
      ← Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Category.assoc, f.w]
  have htower_YZ : IsScalarTower K (Y.left.residueField (f.left z)) (Z.left.residueField z) :=
    IsScalarTower.of_algebraMap_eq fun c => (ConcreteCategory.congr_hom hspec_rf c).symm
  have : Module.Finite K (Z.left.residueField z) := residueField_finite_over_K z
  have : Module.Finite (Y.left.residueField (f.left z)) (Z.left.residueField z) :=
    Module.Finite.of_restrictScalars_finite K _ _
  have : Algebra.IsAlgebraic K (Z.left.residueField z) := Algebra.IsAlgebraic.of_finite K _
  have : Algebra.IsSeparable K (Z.left.residueField z) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.IsSeparable (Y.left.residueField (f.left z)) (Z.left.residueField z) :=
    Algebra.isSeparable_tower_top_of_isSeparable K _ _
  let τ₀ : Y.left.residueField (f.left z) ⟶ CommRingCat.of (AlgebraicClosure K) :=
    (Y.left.residueFieldCongr hz).hom ≫ geoVal Y φ
  let : Algebra (Y.left.residueField (f.left z)) (AlgebraicClosure K) := τ₀.hom.toAlgebra
  have hφ_left : Spec.map τ₀ ≫ Y.left.fromSpecResidueField (f.left z) = φ.left := by
    dsimp only [τ₀]
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
      geoVal_specMap_fromSpec]
  have hτ₀_K : specKToResidueFieldHom Y (f.left z) ≫ τ₀ =
      CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, specMap_specKToResidueFieldHom, ← Category.assoc, hφ_left]
    exact φ.w
  have htower_YKbar : IsScalarTower K (Y.left.residueField (f.left z)) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun c => (ConcreteCategory.congr_hom hτ₀_K c).symm
  let eFib : {ψ : basePt K ⟶ Z // evalPt Z ψ = z ∧ ψ ≫ f = φ} ≃
      (Z.left.residueField z →ₐ[Y.left.residueField (f.left z)] AlgebraicClosure K) :=
    { toFun := fun ⟨ψ, hψz, hψf⟩ =>
        { toRingHom := ((Z.left.residueFieldCongr hψz.symm).hom ≫ geoVal Z ψ).hom
          commutes' := fun a => by
            have hspec : Spec.map (f.left.residueFieldMap z ≫
                (Z.left.residueFieldCongr hψz.symm).hom ≫ geoVal Z ψ) =
                Spec.map τ₀ := by
              rw [← cancel_mono (Y.left.fromSpecResidueField (f.left z)), hφ_left]
              calc
                Spec.map (f.left.residueFieldMap z ≫
                    (Z.left.residueFieldCongr hψz.symm).hom ≫ geoVal Z ψ) ≫
                    Y.left.fromSpecResidueField (f.left z)
                    = Spec.map ((Z.left.residueFieldCongr hψz.symm).hom ≫ geoVal Z ψ) ≫
                      (Spec.map (f.left.residueFieldMap z) ≫ Y.left.fromSpecResidueField (f.left z)) := by
                      rw [Spec.map_comp, Category.assoc]
                _ = Spec.map ((Z.left.residueFieldCongr hψz.symm).hom ≫ geoVal Z ψ) ≫
                      (Z.left.fromSpecResidueField z ≫ f.left) := by
                      rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
                _ = (Spec.map (geoVal Z ψ) ≫
                      (Spec.map (Z.left.residueFieldCongr hψz.symm).hom ≫ Z.left.fromSpecResidueField z)) ≫
                      f.left := by
                      rw [Spec.map_comp]
                      simp only [Category.assoc]
                _ = (Spec.map (geoVal Z ψ) ≫ Z.left.fromSpecResidueField (evalPt Z ψ)) ≫ f.left := by
                      rw [Scheme.residueFieldCongr_fromSpecResidueField]
                _ = ψ.left ≫ f.left := by rw [geoVal_specMap_fromSpec]
                _ = φ.left := congrArg CommaMorphism.left hψf
            exact ConcreteCategory.congr_hom (Spec.map_injective hspec) a }
      invFun := fun σ =>
        let τZ : Z.left.residueField z ⟶ CommRingCat.of (AlgebraicClosure K) :=
          CommRingCat.ofHom σ.toRingHom
        have hτZ : specKToResidueFieldHom Z z ≫ τZ =
            CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) := by
          rw [← hspec_rf, Category.assoc]
          have hσ_eq : f.left.residueFieldMap z ≫ τZ = τ₀ := by
            ext a; exact σ.commutes a
          rw [hσ_eq, hτ₀_K]
        let ψ := (geoEquiv Z).symm ⟨z, ⟨τZ, hτZ⟩⟩
        ⟨ψ,
          by rw [← geoEquiv_fst, Equiv.apply_symm_apply],
          by
            ext : 1
            change (Spec.map τZ ≫ Z.left.fromSpecResidueField z) ≫ f.left = φ.left
            rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
              ← Category.assoc, ← Spec.map_comp]
            have hσ_eq : f.left.residueFieldMap z ≫ τZ = τ₀ := by
              ext a; exact σ.commutes a
            rw [hσ_eq, hφ_left]⟩
      left_inv := fun ⟨ψ, hψz, hψf⟩ => by
        apply Subtype.ext
        ext : 1
        change Spec.map ((Z.left.residueFieldCongr hψz.symm).hom ≫ geoVal Z ψ) ≫
            Z.left.fromSpecResidueField z = ψ.left
        rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
          geoVal_specMap_fromSpec]
      right_inv := fun σ => by
        ext a
        let τZ : Z.left.residueField z ⟶ CommRingCat.of (AlgebraicClosure K) :=
          CommRingCat.ofHom σ.toRingHom
        have hτZ : specKToResidueFieldHom Z z ≫ τZ =
            CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) := by
          rw [← hspec_rf, Category.assoc]
          have hσ_eq : f.left.residueFieldMap z ≫ τZ = τ₀ := by
            ext x; exact σ.commutes x
          rw [hσ_eq, hτ₀_K]
        let ψ := (geoEquiv Z).symm ⟨z, ⟨τZ, hτZ⟩⟩
        have hψz : evalPt Z ψ = z := by rw [← geoEquiv_fst, Equiv.apply_symm_apply]
        have hspec : Spec.map ((Z.left.residueFieldCongr hψz.symm).hom ≫ geoVal Z ψ) =
            Spec.map τZ := by
          rw [← cancel_mono (Z.left.fromSpecResidueField z), Spec.map_comp, Category.assoc,
            Scheme.residueFieldCongr_fromSpecResidueField, geoVal_specMap_fromSpec]
          rfl
        exact ConcreteCategory.congr_hom (Spec.map_injective hspec) a }
  rw [Nat.card_congr eFib, Nat.card_eq_fintype_card,
    AlgHom.card_of_splits _ _ _ (fun _ => IsAlgClosed.splits _)]

/-! ### Part 5: Diagonal characterization and matrix reduction -/

private lemma mem_range_diag_iff_eq
    {K : Type} [Field K] (X : Space K) (ω₁ ω₂ : basePt K ⟶ X) :
    evalPt (X ⊗ X) (lift ω₁ ω₂) ∈ Set.range (lift (𝟙 X) (𝟙 X)).left ↔ ω₁ = ω₂ := by
  let Δ : X ⟶ X ⊗ X := lift (𝟙 X) (𝟙 X)
  constructor
  · rintro ⟨x, hx⟩
    have hfst : Δ ≫ fst X X = 𝟙 X := lift_fst _ _
    have hsnd : Δ ≫ snd X X = 𝟙 X := lift_snd _ _
    have hcomp_fst : (fst X X).left.residueFieldMap (Δ.left x) ≫ Δ.left.residueFieldMap x =
        (X.left.residueFieldCongr (congrArg (fun g : X ⟶ X => g.left x) hfst)).hom := by
      rw [← Scheme.residueFieldMap_comp]
      have hcongr := Scheme.Hom.residueFieldMap_congr (congrArg CommaMorphism.left hfst) x
      simpa [Scheme.residueFieldMap_id] using hcongr
    have hsurj : Function.Surjective (Δ.left.residueFieldMap x).hom := by
      intro b
      let b' := (X.left.residueFieldCongr (congrArg (fun g : X ⟶ X => g.left x) hfst)).inv.hom b
      refine ⟨(fst X X).left.residueFieldMap (Δ.left x) b', ?_⟩
      have h1 := ConcreteCategory.congr_hom hcomp_fst b'
      exact h1.trans (ConcreteCategory.congr_hom
        (X.left.residueFieldCongr (congrArg (fun g : X ⟶ X => g.left x) hfst)).inv_hom_id b)
    have hbij : Function.Bijective (Δ.left.residueFieldMap x).hom :=
      ⟨RingHom.injective _, hsurj⟩
    have hIsoΔ : IsIso (Δ.left.residueFieldMap x) :=
      (ConcreteCategory.isIso_iff_bijective (Δ.left.residueFieldMap x)).mpr hbij
    let τ : (X ⊗ X).left.residueField (Δ.left x) ⟶ CommRingCat.of (AlgebraicClosure K) :=
      ((X ⊗ X).left.residueFieldCongr hx).hom ≫ geoVal (X ⊗ X) (lift ω₁ ω₂)
    let ψ : (basePt K).left ⟶ X.left :=
      Spec.map (inv (Δ.left.residueFieldMap x) ≫ τ) ≫ X.left.fromSpecResidueField x
    have hψΔ : ψ ≫ Δ.left = (lift ω₁ ω₂).left := by
      dsimp only [ψ]
      rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
        ← Category.assoc, ← Spec.map_comp, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
      dsimp only [τ]
      rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
        geoVal_specMap_fromSpec]
    have hω₁ : ω₁.left = ψ := by
      have h1 : (lift ω₁ ω₂).left ≫ (fst X X).left = ω₁.left :=
        congrArg CommaMorphism.left (lift_fst ω₁ ω₂)
      have h2 : Δ.left ≫ (fst X X).left = 𝟙 X.left := congrArg CommaMorphism.left hfst
      calc
        ω₁.left = (lift ω₁ ω₂).left ≫ (fst X X).left := h1.symm
        _ = (ψ ≫ Δ.left) ≫ (fst X X).left := by rw [hψΔ]
        _ = ψ ≫ (Δ.left ≫ (fst X X).left) := Category.assoc _ _ _
        _ = ψ ≫ 𝟙 X.left := by rw [h2]
        _ = ψ := Category.comp_id _
    have hω₂ : ω₂.left = ψ := by
      have h1 : (lift ω₁ ω₂).left ≫ (snd X X).left = ω₂.left :=
        congrArg CommaMorphism.left (lift_snd ω₁ ω₂)
      have h2 : Δ.left ≫ (snd X X).left = 𝟙 X.left := congrArg CommaMorphism.left hsnd
      calc
        ω₂.left = (lift ω₁ ω₂).left ≫ (snd X X).left := h1.symm
        _ = (ψ ≫ Δ.left) ≫ (snd X X).left := by rw [hψΔ]
        _ = ψ ≫ (Δ.left ≫ (snd X X).left) := Category.assoc _ _ _
        _ = ψ ≫ 𝟙 X.left := by rw [h2]
        _ = ψ := Category.comp_id _
    ext : 1
    exact hω₁.trans hω₂.symm
  · rintro rfl
    refine ⟨evalPt X ω₁, ?_⟩
    have hlift : ω₁ ≫ Δ = lift ω₁ ω₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, lift_fst]
      · rw [Category.assoc, lift_snd, Category.comp_id, lift_snd]
    rw [← hlift]
    rfl

end

end OMA.P_mo_403262_R1_H1

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OMA.S_mo_403262 OMA.P_mo_403262_R1_H1 in
theorem OMA.solution : OMA.R_mo_403262_R1.H1 := by
  classical
  intro K _ _ S _ _ X hX a b _ _ hab
  have : Smooth X.hom := hX.1
  have : IsFinite X.hom := isFinite_of_smoothProjective_zero hX
  -- Stability of `IsFinite` and `Smooth` for `X ⊗ X` and `(X ⊗ X) ⊗ X`
  have hfin_XX : IsFinite (X ⊗ X).hom := by
    change IsFinite (Limits.pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have hsm_XX : Smooth (X ⊗ X).hom := by
    change Smooth (Limits.pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have hfin_XXX : IsFinite ((X ⊗ X) ⊗ X).hom := by
    change IsFinite (Limits.pullback.fst (X ⊗ X).hom X.hom ≫ (X ⊗ X).hom)
    infer_instance
  have hsm_XXX : Smooth ((X ⊗ X) ⊗ X).hom := by
    change Smooth (Limits.pullback.fst (X ⊗ X).hom X.hom ≫ (X ⊗ X).hom)
    infer_instance
  have ⟨hfinX_top, hdiscX⟩ := finite_discrete_of_isFinite_over_field (Y := X)
  have ⟨hfinXX_top, hdiscXX⟩ := finite_discrete_of_isFinite_over_field (Y := X ⊗ X)
  have ⟨hfinXXX_top, hdiscXXX⟩ := finite_discrete_of_isFinite_over_field (Y := (X ⊗ X) ⊗ X)
  have hfield_XXX : ∀ z : ((X ⊗ X) ⊗ X).left, IsField (((X ⊗ X) ⊗ X).left.presheaf.stalk z) :=
    isField_stalk_of_smooth_discrete ((X ⊗ X) ⊗ X).hom
  -- Unpack `CompositeIsIdentity X 0 a b`
  let p := fst (X ⊗ X) X
  let q := snd (X ⊗ X) X
  let p₂₃ := lift (p ≫ snd X X) q
  let p₁₃ := lift (p ≫ fst X X) q
  obtain ⟨u, v, w, c, δ, hu, hv, _, huw, hprop, hδ, hpush⟩ := hab
  have hu_eq : ∀ z, u z = a (p.left z) := (pull_zero_iff p.left a u).mp hu
  have hv_eq : ∀ z, v z = b (p₂₃.left z) := (pull_zero_iff p₂₃.left b v).mp hv
  have hw_eq : u = w := (rationallyEquivalent_zero_iff_eq u w).mp huw
  have hc_eq : ∀ z, c z = a (p.left z) * b (p₂₃.left z) := by
    intro z
    rw [(properIntersection_zero_iff hfield_XXX w v c).mp hprop z, ← hw_eq, hu_eq z, hv_eq z]
  have hpush_eq : push p₁₃.left 0 c = δ := (rationallyEquivalent_zero_iff_eq _ _).mp hpush
  -- Geometric points `Ω = basePt K ⟶ X`
  let Ω := basePt K ⟶ X
  have : Finite Ω := finite_geoPts (Y := X)
  have : Fintype Ω := Fintype.ofFinite Ω
  have : Fintype ((X ⊗ X) ⊗ X).left := Fintype.ofFinite _
  let mat : Cycle (X ⊗ X).left S → Matrix Ω Ω S :=
    fun f ω₁ ω₂ => f (evalPt (X ⊗ X) (lift ω₁ ω₂))
  -- Matrix of `δ` is the identity matrix
  have hmat_δ : mat δ = 1 := by
    ext ω₁ ω₂
    simp only [mat, Matrix.one_apply]
    rw [hδ (evalPt (X ⊗ X) (lift ω₁ ω₂))]
    have hpd : pointDim (X ⊗ X).left (evalPt (X ⊗ X) (lift ω₁ ω₂)) = 0 :=
      pointDim_eq_zero_of_discrete (X ⊗ X).left _
    have hdiag : evalPt (X ⊗ X) (lift ω₁ ω₂) ∈ Set.range (lift (𝟙 X) (𝟙 X)).left ↔ ω₁ = ω₂ :=
      mem_range_diag_iff_eq X ω₁ ω₂
    change (if pointDim (X ⊗ X).left (evalPt (X ⊗ X) (lift ω₁ ω₂)) = 0 ∧
        evalPt (X ⊗ X) (lift ω₁ ω₂) ∈ Set.range (lift (𝟙 X) (𝟙 X)).left then 1 else 0) = _
    rw [hpd, hdiag]
    simp
  -- Key matrix multiplication identity: for any `f, g : Cycle (X ⊗ X).left S`,
  -- `mat f * mat g = mat (push p₁₃.left 0 (fun z => f (p.left z) * g (p₂₃.left z)))`
  have hmat_mul : ∀ (f g : Cycle (X ⊗ X).left S) (c₀ : Cycle ((X ⊗ X) ⊗ X).left S),
      (∀ z, c₀ z = f (p.left z) * g (p₂₃.left z)) →
      mat f * mat g = mat (push p₁₃.left 0 c₀) := by
    intro f g c₀ hc₀
    ext ω₁ ω₃
    let φ₁₃ : basePt K ⟶ X ⊗ X := lift ω₁ ω₃
    let y : (X ⊗ X).left := evalPt (X ⊗ X) φ₁₃
    change ∑ ω₂ : Ω, f (evalPt (X ⊗ X) (lift ω₁ ω₂)) * g (evalPt (X ⊗ X) (lift ω₂ ω₃)) =
      (push p₁₃.left 0 c₀) y
    -- Equiv between `Ω` and `{ψ : basePt K ⟶ (X ⊗ X) ⊗ X // ψ ≫ p₁₃ = φ₁₃}`
    let eΩ : Ω ≃ {ψ : basePt K ⟶ (X ⊗ X) ⊗ X // ψ ≫ p₁₃ = φ₁₃} :=
      { toFun := fun ω₂ =>
          ⟨lift (lift ω₁ ω₂) ω₃, by
            apply CartesianMonoidalCategory.hom_ext
            · simp [p₁₃, p, q, φ₁₃]
            · simp [p₁₃, p, q, φ₁₃]⟩
        invFun := fun ⟨ψ, _⟩ => ψ ≫ p ≫ snd X X
        left_inv := fun ω₂ => by simp [p]
        right_inv := fun ⟨ψ, hψ⟩ => by
          apply Subtype.ext
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · have h1 : ψ ≫ p ≫ fst X X = ω₁ := by
                have := congrArg (· ≫ fst X X) hψ
                simpa [p₁₃, φ₁₃, Category.assoc] using this
              simpa [p] using h1.symm
            · simp [p]
          · have h3 : ψ ≫ q = ω₃ := by
              have := congrArg (· ≫ snd X X) hψ
              simpa [p₁₃, φ₁₃, Category.assoc] using this
            simpa [q] using h3.symm }
    have hterm : ∀ ω₂ : Ω,
        f (evalPt (X ⊗ X) (lift ω₁ ω₂)) * g (evalPt (X ⊗ X) (lift ω₂ ω₃)) =
        c₀ (evalPt ((X ⊗ X) ⊗ X) (eΩ ω₂).1) := by
      intro ω₂
      rw [hc₀]
      congr 1
      · rw [← evalPt_comp]; congr 1; simp [eΩ, p]
      · rw [← evalPt_comp]; congr 1; congr 1
        apply CartesianMonoidalCategory.hom_ext <;> simp [eΩ, p₂₃, p, q]
    have : Finite {ψ : basePt K ⟶ (X ⊗ X) ⊗ X // ψ ≫ p₁₃ = φ₁₃} :=
      Finite.of_equiv Ω eΩ
    have : Fintype {ψ : basePt K ⟶ (X ⊗ X) ⊗ X // ψ ≫ p₁₃ = φ₁₃} := Fintype.ofFinite _
    calc
      ∑ ω₂ : Ω, f (evalPt (X ⊗ X) (lift ω₁ ω₂)) * g (evalPt (X ⊗ X) (lift ω₂ ω₃))
          = ∑ ω₂ : Ω, c₀ (evalPt ((X ⊗ X) ⊗ X) (eΩ ω₂).1) :=
            Finset.sum_congr rfl fun ω₂ _ => hterm ω₂
      _ = ∑ ψ : {ψ : basePt K ⟶ (X ⊗ X) ⊗ X // ψ ≫ p₁₃ = φ₁₃},
            c₀ (evalPt ((X ⊗ X) ⊗ X) ψ.1) :=
            Fintype.sum_equiv eΩ _ _ (fun _ => rfl)
      _ = ∑ z : ((X ⊗ X) ⊗ X).left,
            ∑ ψ ∈ Finset.univ.filter (fun ψ : {ψ : basePt K ⟶ (X ⊗ X) ⊗ X // ψ ≫ p₁₃ = φ₁₃} =>
              evalPt ((X ⊗ X) ⊗ X) ψ.1 = z), c₀ z := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun ψ : {ψ : basePt K ⟶ (X ⊗ X) ⊗ X // ψ ≫ p₁₃ = φ₁₃} =>
                evalPt ((X ⊗ X) ⊗ X) ψ.1) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun ψ hψ => ?_
            rw [(Finset.mem_filter.mp hψ).2]
      _ = ∑ z : ((X ⊗ X) ⊗ X).left,
            if hz : p₁₃.left z = y then
              let := (p₁₃.left.residueFieldMap z).hom.toAlgebra
              c₀ z * (Module.finrank ((X ⊗ X).left.residueField (p₁₃.left z))
                (((X ⊗ X) ⊗ X).left.residueField z) : S)
            else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : p₁₃.left z = y
            · rw [dif_pos hz, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 1
              let S_z := Finset.univ.filter
                (fun ψ : {ψ : basePt K ⟶ (X ⊗ X) ⊗ X // ψ ≫ p₁₃ = φ₁₃} =>
                  evalPt ((X ⊗ X) ⊗ X) ψ.1 = z)
              let eFib : S_z ≃ {ψ : basePt K ⟶ (X ⊗ X) ⊗ X // evalPt ((X ⊗ X) ⊗ X) ψ = z ∧ ψ ≫ p₁₃ = φ₁₃} :=
                { toFun := fun ⟨⟨ψ, hψ⟩, hmem⟩ => ⟨ψ, (Finset.mem_filter.mp hmem).2, hψ⟩
                  invFun := fun ⟨ψ, hz', hψ⟩ => ⟨⟨ψ, hψ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                  right_inv := fun ⟨_, _, _⟩ => rfl }
              have hcard : S_z.card =
                  Nat.card {ψ : basePt K ⟶ (X ⊗ X) ⊗ X // evalPt ((X ⊗ X) ⊗ X) ψ = z ∧ ψ ≫ p₁₃ = φ₁₃} := by
                rw [← Nat.card_congr eFib, Nat.card_eq_fintype_card, Fintype.card_coe]
              rw [hcard, card_geoFiber p₁₃ φ₁₃ z hz]
            · rw [dif_neg hz]
              refine Finset.sum_eq_zero fun ψ hψ => ?_
              exfalso
              apply hz
              rw [← (Finset.mem_filter.mp hψ).2, ← evalPt_comp, ψ.2]
      _ = (push p₁₃.left 0 c₀) y := by
            unfold push
            rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
            rw [Finsupp.finsetSum_apply]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hpd : pointDim (X ⊗ X).left (p₁₃.left z) = 0 :=
              pointDim_eq_zero_of_discrete (X ⊗ X).left _
            change (if hz : p₁₃.left z = y then _ else 0) =
              ((if pointDim (X ⊗ X).left (p₁₃.left z) = 0 then
                  Finsupp.single (p₁₃.left z) _ else (0 : Cycle (X ⊗ X).left S)) : Cycle (X ⊗ X).left S) y
            rw [hpd, if_pos rfl, Finsupp.single_apply]
            by_cases hz : p₁₃.left z = y
            · simp [hz]
            · simp [hz]
  -- Deduce `mat a * mat b = 1`, hence `mat b * mat a = 1`
  have hab_mat : mat a * mat b = 1 := by
    rw [hmat_mul a b c hc_eq, hpush_eq, hmat_δ]
  have hba_mat : mat b * mat a = 1 := mul_eq_one_comm.mp hab_mat
  -- Construct the witness cycles for `CompositeIsIdentity X 0 b a`
  let u' : Cycle ((X ⊗ X) ⊗ X).left S := Finsupp.equivFunOnFinite.symm (fun z => b (p.left z))
  let v' : Cycle ((X ⊗ X) ⊗ X).left S := Finsupp.equivFunOnFinite.symm (fun z => a (p₂₃.left z))
  let c' : Cycle ((X ⊗ X) ⊗ X).left S := Finsupp.equivFunOnFinite.symm (fun z => b (p.left z) * a (p₂₃.left z))
  have hc'_eq : ∀ z, c' z = b (p.left z) * a (p₂₃.left z) := fun z => rfl
  have hpush'_eq : push p₁₃.left 0 c' = δ := by
    have hmat_eq : mat (push p₁₃.left 0 c') = mat δ := by
      rw [← hmat_mul b a c' hc'_eq, hba_mat, hmat_δ]
    ext y
    obtain ⟨φ, rfl⟩ := evalPt_surjective (Y := X ⊗ X) y
    have hφ_eq : φ = lift (φ ≫ fst X X) (φ ≫ snd X X) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hφ_eq]
    exact congrFun (congrFun hmat_eq (φ ≫ fst X X)) (φ ≫ snd X X)
  refine ⟨u', v', u', c', δ, ?_, ?_, ?_, ?_, ?_, hδ, ?_⟩
  · exact (pull_zero_iff p.left b u').mpr fun _ => rfl
  · exact (pull_zero_iff p₂₃.left a v').mpr fun _ => rfl
  · intro z _; exact pointDim_eq_zero_of_discrete _ z
  · exact (rationallyEquivalent_zero_iff_eq u' u').mpr rfl
  · exact (properIntersection_zero_iff hfield_XXX u' v' c').mpr hc'_eq
  · exact (rationallyEquivalent_zero_iff_eq _ _).mpr hpush'_eq
