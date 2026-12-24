import OMAReductions.R_mo_370312_R1

namespace OMA.P_mo_370312_R1_H1

open AlgebraicGeometry CategoryTheory IsLocalRing

/- ### Part 1: Regular local rings are preserved under standard étale maps -/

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
  -- Reduce to showing M = ⊥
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
    classical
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

/- ### Part 2: Every regular local ring is an integral domain -/

private lemma ideal_spanFinrank_finset_le {S : Type*} [CommRing S] (t : Finset S) :
    (Ideal.span (t : Set S)).spanFinrank ≤ t.card :=
  (Submodule.spanFinrank_span_le_ncard_of_finite (R := S) t.finite_toSet).trans_eq
    (Set.ncard_coe_finset t)

private lemma spanFinrank_maximalIdeal_quotient_le
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx_mem : x ∈ maximalIdeal R) (hx_not_sq : x ∉ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by
  classical
  let k := ResidueField R
  let V := CotangentSpace R
  let xbar : V := Ideal.toCotangent (maximalIdeal R) ⟨x, hx_mem⟩
  have hxbar_ne : xbar ≠ 0 := by
    intro h0
    apply hx_not_sq
    rw [Ideal.toCotangent_eq_zero] at h0
    simpa [pow_two] using h0
  let L : Submodule k V := Submodule.span k {xbar}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
  have hfin_add : Module.finrank k L + Module.finrank k W = Module.finrank k V := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq L W, hW.sup_eq_top, hW.inf_eq_bot,
      finrank_top, finrank_bot, add_zero]
  have hfin_L : Module.finrank k L = 1 := finrank_span_singleton hxbar_ne
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank k W)) k W) := ⟨Module.finBasis k W⟩
  have hsurj : Function.Surjective (Ideal.toCotangent (maximalIdeal R)) :=
    Ideal.toCotangent_surjective _
  have hlift_ex : ∃ lift : Fin (Module.finrank k W) → maximalIdeal R,
      ∀ i, Ideal.toCotangent (maximalIdeal R) (lift i) = (b i).1 :=
    ⟨fun i => (hsurj (b i).1).choose, fun i => (hsurj (b i).1).choose_spec⟩
  obtain ⟨lift, hlift⟩ := hlift_ex
  have hs_ex : ∃ s : Finset R, s.card ≤ Module.finrank k W ∧
      (∀ y ∈ s, y ∈ maximalIdeal R) ∧ (∀ i, (lift i).1 ∈ s) := by
    refine ⟨Finset.univ.image (fun i => (lift i).1), ?_, ?_, ?_⟩
    · exact (Finset.card_image_le (s := Finset.univ)
        (f := fun i : Fin (Module.finrank k W) => (lift i).1)).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin])
    · intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨i, _, rfl⟩
      exact (lift i).2
    · intro i
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨s, hs_card, hs_mem_max, hs_lift⟩ := hs_ex
  have hspan_top : Ideal.span (insert x (s : Set R)) = maximalIdeal R := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro y (rfl | hy)
      · exact hx_mem
      · exact hs_mem_max y hy
    · have hsup : maximalIdeal R ≤ Ideal.span (insert x (s : Set R)) ⊔ maximalIdeal R ^ 2 := by
        intro y hy
        have hdecomp : Ideal.toCotangent (maximalIdeal R) ⟨y, hy⟩ ∈ L ⊔ W := by
          rw [hW.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hdecomp
        rcases hdecomp with ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩
        rw [Submodule.mem_span_singleton] at hv₁
        rcases hv₁ with ⟨c₀, rfl⟩
        obtain ⟨r₀, rfl⟩ := IsLocalRing.residue_surjective c₀
        have hv₂_span : (⟨v₂, hv₂⟩ : W) = ∑ i, b.repr ⟨v₂, hv₂⟩ i • b i := (b.sum_repr _).symm
        have hr_ex : ∃ r_coeff : Fin (Module.finrank k W) → R,
            ∀ i, IsLocalRing.residue R (r_coeff i) = b.repr ⟨v₂, hv₂⟩ i :=
          ⟨fun i => (IsLocalRing.residue_surjective (b.repr ⟨v₂, hv₂⟩ i)).choose,
            fun i => (IsLocalRing.residue_surjective (b.repr ⟨v₂, hv₂⟩ i)).choose_spec⟩
        obtain ⟨r_coeff, hr_coeff⟩ := hr_ex
        let z : R := r₀ * x + ∑ i, r_coeff i * (lift i).1
        have hz_mem : z ∈ Ideal.span (insert x (s : Set R)) := by
          refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun i _ => ?_)
          · exact Ideal.mul_mem_left _ r₀ (Ideal.subset_span (Set.mem_insert x _))
          · exact Ideal.mul_mem_left _ (r_coeff i)
              (Ideal.subset_span (Set.mem_insert_of_mem x (hs_lift i)))
        have hz_max : z ∈ maximalIdeal R := by
          refine Ideal.add_mem _ (Ideal.mul_mem_left _ r₀ hx_mem)
            (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ (r_coeff i) (lift i).2)
        have hcot_z : Ideal.toCotangent (maximalIdeal R) ⟨z, hz_max⟩ =
            Ideal.toCotangent (maximalIdeal R) ⟨y, hy⟩ := by
          rw [← hv_eq]
          have h1 : (⟨z, hz_max⟩ : maximalIdeal R) =
              r₀ • ⟨x, hx_mem⟩ + ∑ i, r_coeff i • lift i := by
            ext; simp [z, smul_eq_mul]
          rw [h1, map_add, map_sum]
          have hsmul : ∀ (r : R) (m : maximalIdeal R),
              Ideal.toCotangent (maximalIdeal R) (r • m) =
                IsLocalRing.residue R r • Ideal.toCotangent (maximalIdeal R) m := fun r m => by
            rw [map_smul]
            exact (IsScalarTower.algebraMap_smul (ResidueField R) r _).symm
          have hterm1 : Ideal.toCotangent (maximalIdeal R) (r₀ • ⟨x, hx_mem⟩) =
              IsLocalRing.residue R r₀ • xbar := hsmul r₀ ⟨x, hx_mem⟩
          have hterm2 : ∑ i, Ideal.toCotangent (maximalIdeal R) (r_coeff i • lift i) = v₂ := by
            have hv2_val : v₂ = ∑ i, b.repr ⟨v₂, hv₂⟩ i • (b i).1 :=
              (congrArg Subtype.val hv₂_span).trans (by rw [Submodule.coe_sum]; rfl)
            rw [hv2_val]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsmul (r_coeff i) (lift i), hlift i, hr_coeff i]
          rw [hterm1, hterm2]
        have hdiff : y - z ∈ maximalIdeal R ^ 2 := by
          have h0 : Ideal.toCotangent (maximalIdeal R) ⟨y - z, Ideal.sub_mem _ hy hz_max⟩ = 0 := by
            have : (⟨y - z, Ideal.sub_mem _ hy hz_max⟩ : maximalIdeal R) =
                ⟨y, hy⟩ - ⟨z, hz_max⟩ := by ext; rfl
            rw [this, map_sub, hcot_z, sub_self]
          rw [Ideal.toCotangent_eq_zero] at h0
          simpa [pow_two] using h0
        have hy_eq : y = z + (y - z) := by ring
        rw [hy_eq]
        exact Submodule.add_mem_sup hz_mem hdiff
      have hnak : maximalIdeal R ≤ Ideal.span (insert x (s : Set R)) := by
        have hle : maximalIdeal R ≤ Ideal.span (insert x (s : Set R)) ⊔
            (maximalIdeal R • maximalIdeal R) := by
          simpa [smul_eq_mul, pow_two] using hsup
        exact Submodule.le_of_le_smul_of_le_jacobson_bot
          (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson ⊥) hle
      exact hnak
  let π := Ideal.Quotient.mk (Ideal.span {x})
  have hmap_max : Ideal.map π (maximalIdeal R) = maximalIdeal (R ⧸ Ideal.span {x}) :=
    IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hspan_q : Ideal.span (π '' (s : Set R)) = maximalIdeal (R ⧸ Ideal.span {x}) := by
    rw [← hmap_max, ← hspan_top, Ideal.map_span, Set.image_insert_eq]
    have hπx : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hπx, Ideal.span_insert_zero]
  have hq_le : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ Module.finrank k W := by
    let t : Finset (R ⧸ Ideal.span {x}) := s.image π
    have ht_span : Ideal.span (t : Set (R ⧸ Ideal.span {x})) = maximalIdeal (R ⧸ Ideal.span {x}) := by
      simpa [t] using hspan_q
    rw [← ht_span]
    exact (ideal_spanFinrank_finset_le t).trans (Finset.card_image_le.trans hs_card)
  have hfin_eq : Module.finrank k V = (maximalIdeal R).spanFinrank :=
    (IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace (R := R)).symm
  omega

private lemma isDomain_of_isRegularLocalRing_aux :
    ∀ d : ℕ, ∀ (R : Type*) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → IsDomain R := by
  intro d
  induction d with
  | zero =>
    intro R _ _ hd
    have hm_bot : maximalIdeal R = ⊥ := by
      obtain ⟨s, hs_card, hs_span⟩ :=
        Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal R))
      rw [hd, Finset.card_eq_zero] at hs_card
      subst hs_card
      simpa using hs_span.symm
    have hfield : IsField R := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm_bot
    let : Field R := hfield.toField
    infer_instance
  | succ d ih =>
    intro R _ _ hd
    have hdim : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← (isRegularLocalRing_iff (R := R)).mp inferInstance, hd]
    have hm_ne_sq : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2 := by
      intro hle
      have hm_bot : maximalIdeal R = ⊥ := by
        have hle' : maximalIdeal R ≤ maximalIdeal R • maximalIdeal R := by
          simpa [smul_eq_mul, pow_two] using hle
        exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R)
          (N := maximalIdeal R) (IsNoetherian.noetherian _) hle'
          (IsLocalRing.maximalIdeal_le_jacobson ⊥)
      have h0 : (maximalIdeal R).spanFinrank = 0 := by
        rw [hm_bot]
        exact Submodule.spanFinrank_bot
      omega
    have hmin_fin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hm_not_le_min : ∀ P ∈ minimalPrimes R, ¬ maximalIdeal R ≤ P := by
      intro P hP hle
      have hP_prime : P.IsPrime := hP.1.1
      have hP_eq : P = maximalIdeal R := le_antisymm (IsLocalRing.le_maximalIdeal hP_prime.ne_top) hle
      have hdim0 : ringKrullDim R ≤ 0 := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        change ((⨆ s : LTSeries (PrimeSpectrum R), (s.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤
          ((0 : ℕ∞) : WithBot ℕ∞)
        rw [WithBot.coe_le_coe]
        refine iSup_le fun (s : LTSeries (PrimeSpectrum R)) => ?_
        by_contra hlen
        have hpos : 0 < s.length := by
          cases hl : s.length with
          | zero => exfalso; rw [hl] at hlen; exact hlen (by simp)
          | succ m => exact Nat.succ_pos m
        have hlt : s 0 < s ⟨1, by omega⟩ := s.strictMono (show (0 : Fin (s.length + 1)) < ⟨1, by omega⟩ by
          change (0 : ℕ) < 1; omega)
        obtain ⟨Q, hQ_min, hQ_le⟩ := Ideal.exists_minimalPrimes_le (J := (s 0).asIdeal) bot_le
        have hQ_le_P : Q ≤ P := hP_eq ▸ IsLocalRing.le_maximalIdeal hQ_min.1.1.ne_top
        have hQ_eq_P : Q = P := le_antisymm hQ_le_P (hP.2 hQ_min.1 hQ_le_P)
        have htop : (s 0).asIdeal = maximalIdeal R :=
          le_antisymm (IsLocalRing.le_maximalIdeal (s 0).isPrime.ne_top) (hP_eq ▸ hQ_eq_P ▸ hQ_le)
        have hlt' : (s 0).asIdeal < (s ⟨1, by omega⟩).asIdeal := hlt
        rw [htop] at hlt'
        exact not_lt_of_ge (IsLocalRing.le_maximalIdeal (s ⟨1, by omega⟩).isPrime.ne_top) hlt'
      rw [hdim] at hdim0
      have h1 : (d + 1 : ℕ) ≤ 0 := by exact_mod_cast hdim0
      omega
    -- Apply prime avoidance to minimalPrimes R ∪ {maximalIdeal R ^ 2}
    classical
    let mins : Finset (Ideal R) := hmin_fin.toFinset
    have hx_exists : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ mins, x ∉ P := by
      by_contra h
      push Not at h
      let idx := Option mins
      let f : idx → Ideal R := fun o =>
        match o with
        | none => maximalIdeal R ^ 2
        | some P => P.1
      have hsub : (maximalIdeal R : Set R) ⊆ ⋃ i ∈ (Finset.univ : Finset idx), (f i : Set R) := by
        intro x hx
        by_cases hx2 : x ∈ maximalIdeal R ^ 2
        · exact Set.mem_biUnion (Finset.mem_univ none) hx2
        · obtain ⟨P, hP, hxP⟩ := h x hx hx2
          exact Set.mem_biUnion (Finset.mem_univ (some ⟨P, hP⟩)) hxP
      have hprime_avoid : ∀ i ∈ (Finset.univ : Finset idx), i ≠ none → i ≠ none → (f i).IsPrime := by
        intro i _ hi _
        rcases i with _ | ⟨P, hP⟩
        · exact absurd rfl hi
        · exact (hmin_fin.mem_toFinset.mp hP).1.1
      obtain ⟨i, _, hi⟩ := (Ideal.subset_union_prime none none hprime_avoid).mp hsub
      rcases i with _ | ⟨P, hP⟩
      · exact hm_ne_sq hi
      · exact hm_not_le_min P (hmin_fin.mem_toFinset.mp hP) hi
    obtain ⟨x, hx_mem, hx_not_sq, hx_not_min⟩ := hx_exists
    have hI_ne_top : Ideal.span ({x} : Set R) ≠ ⊤ :=
      ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem))
    have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
    have : IsLocalRing (R ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
    have hspan_q : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ d := by
      have := spanFinrank_maximalIdeal_quotient_le hx_mem hx_not_sq
      omega
    have hdim_q : (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {x}) := by
      have hx_jac : x ∈ Ring.jacobson R := by
        rw [← Ideal.jacobson_bot]
        exact IsLocalRing.maximalIdeal_le_jacobson ⊥ hx_mem
      have hkrull := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank (Ideal.span ({x} : Set R))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_jac))
      have hsf1 : ((Ideal.span ({x} : Set R)).spanFinrank : WithBot ℕ∞) ≤ 1 := by
        have h1 : (Ideal.span ({x} : Set R)).spanFinrank ≤ 1 :=
          (Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton x)).trans_eq
            (Set.ncard_singleton x)
        exact_mod_cast h1
      rw [hdim] at hkrull
      have hle' : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 :=
        hkrull.trans (add_le_add_right hsf1 _)
      cases hq : ringKrullDim (R ⧸ Ideal.span {x}) with
      | bot =>
        rw [hq] at hle'
        exact absurd hle' (by simp)
      | coe a =>
        rw [hq] at hle'
        cases a with
        | top => simp
        | coe n =>
          have : d + 1 ≤ n + 1 := by
            have h1 : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
              simpa [Nat.cast_add] using hle'
            exact_mod_cast h1
          exact_mod_cast (by omega : d ≤ n)
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R := R ⧸ Ideal.span {x})
        (le_trans (by exact_mod_cast hspan_q) hdim_q)
    have hspan_q_eq : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by
      have hge : (d : WithBot ℕ∞) ≤ ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) := by
        rw [(isRegularLocalRing_iff (R := R ⧸ Ideal.span {x})).mp inferInstance]
        exact hdim_q
      have hge' : d ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank := by exact_mod_cast hge
      omega
    have : IsDomain (R ⧸ Ideal.span {x}) := ih (R ⧸ Ideal.span {x}) hspan_q_eq
    have hx_prime : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime (Ideal.span {x})).mp inferInstance
    obtain ⟨P, hP_min, hP_le⟩ := Ideal.exists_minimalPrimes_le (J := Ideal.span {x}) bot_le
    have hx_notP : x ∉ P := hx_not_min P (hmin_fin.mem_toFinset.mpr hP_min)
    have hP_le_smul : P ≤ maximalIdeal R • P := by
      intro y hy
      have hy_span : y ∈ Ideal.span {x} := hP_le hy
      rw [Ideal.mem_span_singleton] at hy_span
      rcases hy_span with ⟨r, rfl⟩
      have hrP : r ∈ P := (hP_min.1.1.mem_or_mem hy).resolve_left hx_notP
      exact Submodule.smul_mem_smul hx_mem hrP
    have hP_bot : P = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) (N := P)
        (IsNoetherian.noetherian P) hP_le_smul (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    have hbot_prime : (⊥ : Ideal R).IsPrime := hP_bot ▸ hP_min.1.1
    have : IsDomain (R ⧸ (⊥ : Ideal R)) := (Ideal.Quotient.isDomain_iff_prime ⊥).mpr hbot_prime
    exact (RingEquiv.quotientBot R).symm.toMulEquiv.isDomain _

private lemma isDomain_of_isRegularLocalRing
    (R : Type*) [CommRing R] [IsRegularLocalRing R] : IsDomain R :=
  isDomain_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl

/- ### Part 3: Smooth connected schemes over a field are integral with regular stalks -/

private noncomputable def affineStalkEquiv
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
  -- Identify z with a prime P of A via hU.isoSpec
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
      have hgm : g ^ m ∉ P := fun h => hgP (hP_prime.mem_of_pow_mem m h)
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

private lemma isLocallyNoetherian_of_smooth_over_field
    {k : Type} [Field k] {Z : Scheme.{0}} (pZ : Z ⟶ Spec (CommRingCat.of k)) [Smooth pZ] :
    IsLocallyNoetherian Z := by
  have : LocallyOfFiniteType pZ := inferInstance
  have : IsLocallyNoetherian (Spec (CommRingCat.of k)) := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian pZ

private lemma isIntegral_of_connected_smooth
    {k : Type} [Field k] {Z : Scheme.{0}} (pZ : Z ⟶ Spec (CommRingCat.of k))
    [ConnectedSpace Z] [Smooth pZ] : IsIntegral Z := by
  have : IsLocallyNoetherian Z := isLocallyNoetherian_of_smooth_over_field pZ
  have hstalk_dom : ∀ z : Z, IsDomain (Z.presheaf.stalk z) := fun z => by
    have := isRegularLocalRing_stalk_of_smooth pZ z
    exact isDomain_of_isRegularLocalRing _
  have : ∀ z : Z, _root_.IsReduced (Z.presheaf.stalk z) := fun z => by
    have := hstalk_dom z
    infer_instance
  have hred : AlgebraicGeometry.IsReduced Z :=
    AlgebraicGeometry.isReduced_of_isReduced_stalk Z
  have hirr : IrreducibleSpace Z := by
    obtain ⟨z₀⟩ := ‹ConnectedSpace Z›.toNonempty
    let C : Set Z := irreducibleComponent z₀
    have hC_mem : C ∈ irreducibleComponents Z := irreducibleComponent_mem_irreducibleComponents z₀
    have hz₀C : z₀ ∈ C := mem_irreducibleComponent
    have hC_closed : IsClosed C := isClosed_irreducibleComponent
    have hC_open : IsOpen C := by
      rw [isOpen_iff_forall_mem_open]
      intro z hzC
      obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
        Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
      let A := Γ(Z, U)
      have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
      let e : (U : Scheme) ≅ Spec A := hU.isoSpec
      let xSpec : PrimeSpectrum A := e.hom.base ⟨z, hzU⟩
      have : xSpec.asIdeal.IsPrime := xSpec.isPrime
      have hloc_dom : IsDomain (Localization.AtPrime xSpec.asIdeal) := by
        have := hstalk_dom z
        exact (@affineStalkEquiv Z U hU z hzU xSpec.isPrime).toMulEquiv.isDomain (Z.presheaf.stalk z)
      -- Unique minimal prime of A contained in xSpec.asIdeal
      obtain ⟨P₀, hP₀_min, hP₀_le⟩ := Ideal.exists_minimalPrimes_le (J := xSpec.asIdeal) bot_le
      have huniq : ∀ P ∈ minimalPrimes A, P ≤ xSpec.asIdeal → P = P₀ := by
        intro P hP hPle
        have hP_prime : P.IsPrime := hP.1.1
        have hP₀_prime : P₀.IsPrime := hP₀_min.1.1
        have hdisjP : Disjoint (xSpec.asIdeal.primeCompl : Set A) (P : Set A) :=
          Set.disjoint_left.mpr fun a ha haP => ha (hPle haP)
        have hdisjP₀ : Disjoint (xSpec.asIdeal.primeCompl : Set A) (P₀ : Set A) :=
          Set.disjoint_left.mpr fun a ha haP => ha (hP₀_le haP)
        have hbot_le_P : Ideal.map (algebraMap A (Localization.AtPrime xSpec.asIdeal)) P = ⊥ := by
          have : (Ideal.map (algebraMap A (Localization.AtPrime xSpec.asIdeal)) P).IsPrime :=
            IsLocalization.isPrime_of_isPrime_disjoint xSpec.asIdeal.primeCompl _ P hP_prime hdisjP
          let Q₀ : Ideal A := Ideal.under A (⊥ : Ideal (Localization.AtPrime xSpec.asIdeal))
          have hQ₀_prime : Q₀.IsPrime := Ideal.IsPrime.comap _
          have hQ₀_le : Q₀ ≤ P := by
            intro a ha
            have ha' : algebraMap A (Localization.AtPrime xSpec.asIdeal) a = 0 := ha
            have ha_mem : a ∈ Ideal.under A
                (Ideal.map (algebraMap A (Localization.AtPrime xSpec.asIdeal)) P) := by
              rw [Ideal.mem_comap, ha']
              exact Ideal.zero_mem _
            rwa [IsLocalization.under_map_of_isPrime_disjoint xSpec.asIdeal.primeCompl
              (Localization.AtPrime xSpec.asIdeal) hP_prime hdisjP] at ha_mem
          have hQ₀_eq_P : Q₀ = P := le_antisymm hQ₀_le (hP.2 ⟨hQ₀_prime, bot_le⟩ hQ₀_le)
          rw [← hQ₀_eq_P]
          exact Ideal.map_comap_le.antisymm bot_le
        have hbot_le_P₀ : Ideal.map (algebraMap A (Localization.AtPrime xSpec.asIdeal)) P₀ = ⊥ := by
          let Q₀ : Ideal A := Ideal.under A (⊥ : Ideal (Localization.AtPrime xSpec.asIdeal))
          have hQ₀_prime : Q₀.IsPrime := Ideal.IsPrime.comap _
          have hQ₀_le : Q₀ ≤ P₀ := by
            intro a ha
            have ha' : algebraMap A (Localization.AtPrime xSpec.asIdeal) a = 0 := ha
            have ha_mem : a ∈ Ideal.under A
                (Ideal.map (algebraMap A (Localization.AtPrime xSpec.asIdeal)) P₀) := by
              rw [Ideal.mem_comap, ha']
              exact Ideal.zero_mem _
            rwa [IsLocalization.under_map_of_isPrime_disjoint xSpec.asIdeal.primeCompl
              (Localization.AtPrime xSpec.asIdeal) hP₀_prime hdisjP₀] at ha_mem
          have hQ₀_eq_P₀ : Q₀ = P₀ := le_antisymm hQ₀_le (hP₀_min.2 ⟨hQ₀_prime, bot_le⟩ hQ₀_le)
          rw [← hQ₀_eq_P₀]
          exact Ideal.map_comap_le.antisymm bot_le
        have h1 := IsLocalization.under_map_of_isPrime_disjoint xSpec.asIdeal.primeCompl
          (Localization.AtPrime xSpec.asIdeal) hP_prime hdisjP
        have h2 := IsLocalization.under_map_of_isPrime_disjoint xSpec.asIdeal.primeCompl
          (Localization.AtPrime xSpec.asIdeal) hP₀_prime hdisjP₀
        rw [← h1, ← h2, hbot_le_P, hbot_le_P₀]
      -- Construct open W ⊆ U avoiding all other minimal primes of A
      have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
      let badSpec : Set (PrimeSpectrum A) :=
        ⋃ P ∈ {P ∈ minimalPrimes A | P ≠ P₀}, PrimeSpectrum.zeroLocus (P : Set A)
      have hbad_closed : IsClosed badSpec :=
        (hfin.subset fun _ h => h.1).isClosed_biUnion fun P _ => PrimeSpectrum.isClosed_zeroLocus _
      let WSpec : Set (PrimeSpectrum A) := badSpecᶜ
      have hWSpec_open : IsOpen WSpec := hbad_closed.isOpen_compl
      let W : Set Z := (Subtype.val : ↥U → Z) '' (e.hom.base ⁻¹' WSpec)
      have hW_open : IsOpen W :=
        U.2.isOpenMap_subtype_val _ (hWSpec_open.preimage e.hom.continuous)
      have hzW : z ∈ W := by
        refine ⟨⟨z, hzU⟩, ?_, rfl⟩
        change xSpec ∉ badSpec
        intro hbad
        rw [Set.mem_iUnion₂] at hbad
        rcases hbad with ⟨P, ⟨hP_min, hP_ne⟩, hPle⟩
        rw [PrimeSpectrum.mem_zeroLocus] at hPle
        exact hP_ne (huniq P hP_min (by simpa [SetLike.coe_subset_coe] using hPle))
      -- Every point of W lies in the irreducible set S₀
      let S₀ : Set Z :=
        (Subtype.val : ↥U → Z) '' (e.hom.base ⁻¹' PrimeSpectrum.zeroLocus (P₀ : Set A))
      have hW_sub_S₀ : W ⊆ S₀ := by
        rintro _ ⟨u, huW, rfl⟩
        refine ⟨u, ?_, rfl⟩
        let qu : PrimeSpectrum A := e.hom.base u
        have : qu.asIdeal.IsPrime := qu.isPrime
        obtain ⟨P, hP_min, hP_le⟩ := Ideal.exists_minimalPrimes_le (J := qu.asIdeal) bot_le
        have hP_eq : P = P₀ := by
          by_contra hne
          apply huW
          refine Set.mem_biUnion ⟨hP_min, hne⟩ ?_
          change qu ∈ PrimeSpectrum.zeroLocus (P : Set A)
          rw [PrimeSpectrum.mem_zeroLocus]
          exact hP_le
        change qu ∈ PrimeSpectrum.zeroLocus (P₀ : Set A)
        rw [PrimeSpectrum.mem_zeroLocus, ← hP_eq]
        exact hP_le
      have hS₀_irr : IsIrreducible S₀ := by
        have hzero_irr : IsIrreducible (PrimeSpectrum.zeroLocus (P₀ : Set A)) := by
          let pt : PrimeSpectrum A := ⟨P₀, hP₀_min.1.1⟩
          have hcl : closure ({pt} : Set (PrimeSpectrum A)) =
              PrimeSpectrum.zeroLocus (P₀ : Set A) :=
            PrimeSpectrum.closure_singleton pt
          rw [← hcl]
          exact isIrreducible_singleton.closure
        let hhomeo : Homeomorph ↥U (PrimeSpectrum A) := e.hom.homeomorph
        have hpre_irr : IsIrreducible (e.hom.base ⁻¹' PrimeSpectrum.zeroLocus (P₀ : Set A)) := by
          have : e.hom.base ⁻¹' PrimeSpectrum.zeroLocus (P₀ : Set A) =
              hhomeo.symm '' PrimeSpectrum.zeroLocus (P₀ : Set A) := by
            ext u
            constructor
            · intro h
              exact ⟨hhomeo u, h, hhomeo.symm_apply_apply u⟩
            · rintro ⟨v, hv, rfl⟩
              change hhomeo (hhomeo.symm v) ∈ PrimeSpectrum.zeroLocus (P₀ : Set A)
              simpa using hv
          rw [this]
          exact hzero_irr.image hhomeo.symm hhomeo.symm.continuous.continuousOn
        exact hpre_irr.image Subtype.val continuous_subtype_val.continuousOn
      -- Show closure S₀ = C, hence W ⊆ C
      have hCU_sub : C ∩ (U : Set Z) ⊆ S₀ := by
        have hCU_nonempty : (C ∩ (U : Set Z)).Nonempty := ⟨z, hzC, hzU⟩
        have hCU_irr : IsIrreducible (C ∩ (U : Set Z)) := by
          refine ⟨hCU_nonempty, fun s t hs ht h1 h2 => ?_⟩
          have h1' : (C ∩ (s ∩ (U : Set Z))).Nonempty := by
            rcases h1 with ⟨w, ⟨hwC, hwU⟩, hws⟩; exact ⟨w, hwC, hws, hwU⟩
          have h2' : (C ∩ (t ∩ (U : Set Z))).Nonempty := by
            rcases h2 with ⟨w, ⟨hwC, hwU⟩, hwt⟩; exact ⟨w, hwC, hwt, hwU⟩
          obtain ⟨w, hwC, ⟨hws, hwU⟩, ⟨hwt, _⟩⟩ :=
            hC_mem.1.2 _ _ (hs.inter U.2) (ht.inter U.2) h1' h2'
          exact ⟨w, ⟨hwC, hwU⟩, hws, hwt⟩
        let T : Set (PrimeSpectrum A) :=
          e.hom.base '' ((Subtype.val : ↥U → Z) ⁻¹' (C ∩ (U : Set Z)))
        have hT_irr : IsIrreducible T := by
          have hsub_irr : IsIrreducible ((Subtype.val : ↥U → Z) ⁻¹' (C ∩ (U : Set Z))) := by
            have h1 : IsPreirreducible ((Subtype.val : ↥U → Z) ⁻¹' (C ∩ (U : Set Z))) := by
              intro s t hs ht hne_s hne_t
              have hs' : IsOpen ((Subtype.val : ↥U → Z) '' s) := U.2.isOpenMap_subtype_val _ hs
              have ht' : IsOpen ((Subtype.val : ↥U → Z) '' t) := U.2.isOpenMap_subtype_val _ ht
              have h1' : ((C ∩ (U : Set Z)) ∩ ((Subtype.val : ↥U → Z) '' s)).Nonempty := by
                rcases hne_s with ⟨u, hu1, hu2⟩
                exact ⟨u.1, hu1, u, hu2, rfl⟩
              have h2' : ((C ∩ (U : Set Z)) ∩ ((Subtype.val : ↥U → Z) '' t)).Nonempty := by
                rcases hne_t with ⟨u, hu1, hu2⟩
                exact ⟨u.1, hu1, u, hu2, rfl⟩
              obtain ⟨w, hwC, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hwu⟩⟩ := hCU_irr.2 _ _ hs' ht' h1' h2'
              have : u₁ = u₂ := Subtype.ext hwu.symm
              subst this
              exact ⟨u₁, hwC, hu₁, hu₂⟩
            exact ⟨⟨⟨z, hzU⟩, hzC, hzU⟩, h1⟩
          exact hsub_irr.image e.hom.base e.hom.continuous.continuousOn
        let Q_T : Ideal A := PrimeSpectrum.vanishingIdeal T
        have hQ_T_prime : Q_T.IsPrime :=
          (PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hT_irr)
        have hQ_T_le_x : Q_T ≤ xSpec.asIdeal := by
          intro a ha
          have hxT : xSpec ∈ T := ⟨⟨z, hzU⟩, ⟨hzC, hzU⟩, rfl⟩
          exact (PrimeSpectrum.mem_vanishingIdeal T a).mp ha xSpec hxT
        obtain ⟨P₁, hP₁_min, hP₁_le⟩ := Ideal.exists_minimalPrimes_le (J := Q_T) bot_le
        have hP₁_eq : P₁ = P₀ := huniq P₁ hP₁_min (hP₁_le.trans hQ_T_le_x)
        rintro w ⟨hwC, hwU⟩
        refine ⟨⟨w, hwU⟩, ?_, rfl⟩
        let qw : PrimeSpectrum A := e.hom.base ⟨w, hwU⟩
        change qw ∈ PrimeSpectrum.zeroLocus (P₀ : Set A)
        rw [PrimeSpectrum.mem_zeroLocus, ← hP₁_eq]
        intro a ha
        have hwT : qw ∈ T := ⟨⟨w, hwU⟩, ⟨hwC, hwU⟩, rfl⟩
        exact (PrimeSpectrum.mem_vanishingIdeal T a).mp (hP₁_le ha) qw hwT
      have hC_sub_clS₀ : C ⊆ closure S₀ := by
        have hdense : closure (C ∩ (U : Set Z)) = C := by
          refine le_antisymm (closure_minimal Set.inter_subset_left hC_closed) ?_
          intro w hwC
          rw [mem_closure_iff]
          intro O hO hwO
          have h1 : (C ∩ O).Nonempty := ⟨w, hwC, hwO⟩
          have h2 : (C ∩ (U : Set Z)).Nonempty := ⟨z, hzC, hzU⟩
          obtain ⟨v, hvC, hvO, hvU⟩ := hC_mem.1.2 _ _ hO U.2 h1 h2
          exact ⟨v, hvO, hvC, hvU⟩
        rw [← hdense]
        exact closure_mono hCU_sub
      have hclS₀_eq_C : closure S₀ = C :=
        le_antisymm (hC_mem.2 hS₀_irr.closure hC_sub_clS₀) hC_sub_clS₀
      exact ⟨W, hW_sub_S₀.trans (subset_closure.trans (le_of_eq hclS₀_eq_C)), hW_open, hzW⟩
    have hC_univ : C = Set.univ :=
      IsClopen.eq_univ ⟨hC_closed, hC_open⟩ ⟨z₀, hz₀C⟩
    have huniv_irr : IsIrreducible (Set.univ : Set Z) := hC_univ ▸ hC_mem.1
    exact { isPreirreducible_univ := huniv_irr.isPreirreducible, toNonempty := ⟨z₀⟩ }
  exact (isIntegral_iff_irreducibleSpace_and_isReduced Z).mpr ⟨hirr, hred⟩

/- ### Part 4: Dimension ≤ 1 regular local ring is a Dedekind domain -/

private lemma flat_of_isRegularLocalRing_dim_le_one
    {R S : Type*} [CommRing R] [CommRing S] [IsRegularLocalRing R] [IsDomain S]
    [Algebra R S] (hdim : ringKrullDim R ≤ 1) (hinj : Function.Injective (algebraMap R S)) :
    Module.Flat R S := by
  have : IsDomain R := isDomain_of_isRegularLocalRing R
  have hcot : Module.finrank (ResidueField R) (CotangentSpace R) ≤ 1 := by
    have h1 : (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) ≤ 1 := by
      rw [(IsRegularLocalRing.iff_finrank_cotangentSpace (R := R)).mp inferInstance]
      exact hdim
    exact_mod_cast h1
  have : IsDedekindDomain R :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 5 2).mp hcot
  have : Module.IsTorsionFree R S := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r s hrs
    rw [Algebra.smul_def, mul_eq_zero] at hrs
    rcases hrs with hr | hs
    · left
      exact hinj (by rw [hr, map_zero])
    · right; exact hs
  infer_instance

private lemma ringKrullDim_stalk_le_topologicalKrullDim (Y : Scheme.{0}) (y : Y) :
    ringKrullDim (Y.presheaf.stalk y) ≤ topologicalKrullDim Y := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  let A := Γ(Y, U)
  let xSpec : PrimeSpectrum A := hU.isoSpec.hom.base ⟨y, hyU⟩
  have : xSpec.asIdeal.IsPrime := xSpec.isPrime
  have e_loc : Localization.AtPrime xSpec.asIdeal ≃+* Y.presheaf.stalk y :=
    @affineStalkEquiv Y U hU y hyU xSpec.isPrime
  rw [← ringKrullDim_eq_of_ringEquiv e_loc]
  have hle_A : ringKrullDim (Localization.AtPrime xSpec.asIdeal) ≤ ringKrullDim A := by
    rw [ringKrullDim, ringKrullDim]
    exact Order.krullDim_le_of_strictMono
      (fun P => ⟨Ideal.under A P.asIdeal, inferInstance⟩)
      (fun P₁ P₂ hlt => by
        change Ideal.under A P₁.asIdeal < Ideal.under A P₂.asIdeal
        exact lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne (PrimeSpectrum.ext (by
          rw [← IsLocalization.map_under xSpec.asIdeal.primeCompl (Localization.AtPrime xSpec.asIdeal) P₁.asIdeal,
            ← IsLocalization.map_under xSpec.asIdeal.primeCompl (Localization.AtPrime xSpec.asIdeal) P₂.asIdeal,
            heq])))
  have hA_eq : ringKrullDim A = topologicalKrullDim (Spec (CommRingCat.of A)) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).symm
  have hU_eq : topologicalKrullDim (Spec (CommRingCat.of A)) = topologicalKrullDim U :=
    (IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph).symm
  exact hle_A.trans (hA_eq.trans_le (hU_eq.trans_le (topologicalKrullDim_subspace_le Y U)))

end OMA.P_mo_370312_R1_H1

open AlgebraicGeometry CategoryTheory IsLocalRing in
theorem OMA.solution : OMA.R_mo_370312_R1.H1 := by
  intro k _ _ X Y pX pY f _ hX hY hsX hsY _ _ hsurj hdimY
  have : IsIntegral X := OMA.P_mo_370312_R1_H1.isIntegral_of_connected_smooth pX
  have : IsIntegral Y := OMA.P_mo_370312_R1_H1.isIntegral_of_connected_smooth pY
  rw [AlgebraicGeometry.Flat.iff_flat_stalkMap]
  intro x
  have : IsRegularLocalRing (Y.presheaf.stalk (f.base x)) :=
    OMA.P_mo_370312_R1_H1.isRegularLocalRing_stalk_of_smooth pY (f.base x)
  have : IsRegularLocalRing (X.presheaf.stalk x) :=
    OMA.P_mo_370312_R1_H1.isRegularLocalRing_stalk_of_smooth pX x
  have : IsDomain (X.presheaf.stalk x) :=
    OMA.P_mo_370312_R1_H1.isDomain_of_isRegularLocalRing _
  have hdim_stalk : ringKrullDim (Y.presheaf.stalk (f.base x)) ≤ 1 :=
    (OMA.P_mo_370312_R1_H1.ringKrullDim_stalk_le_topologicalKrullDim Y (f.base x)).trans hdimY
  let : Algebra (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have hinj : Function.Injective (algebraMap (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨U, hxU, a₀, rfl⟩ := Y.presheaf.exists_germ_eq a
    have hxU_pre : x ∈ f ⁻¹ᵁ U := hxU
    have ha_x : X.presheaf.germ (f ⁻¹ᵁ U) x hxU_pre (f.app U a₀) = 0 := by
      have hcomm := Scheme.Hom.germ_stalkMap f U x hxU_pre
      have h1 : (f.stalkMap x) (Y.presheaf.germ U (f.base x) hxU a₀) =
          X.presheaf.germ (f ⁻¹ᵁ U) x hxU_pre (f.app U a₀) :=
        ConcreteCategory.congr_hom hcomm a₀
      rw [← h1]
      exact ha
    have hfapp_zero : f.app U a₀ = 0 := by
      obtain ⟨V, hxV, iU, iV, hres⟩ := X.presheaf.germ_eq x hxU_pre hxU_pre
        (f.app U a₀) 0 (by simpa using ha_x)
      have : Nonempty V := ⟨⟨x, hxV⟩⟩
      apply AlgebraicGeometry.map_injective_of_isIntegral X iU
      simpa using hres
    have hgen_mem : genericPoint Y ∈ U :=
      (genericPoint_spec Y).mem_open_set_iff U.2 |>.mpr ⟨f.base x, trivial, hxU⟩
    obtain ⟨x', hx'⟩ := hsurj.surj (genericPoint Y)
    have hx'U : x' ∈ f ⁻¹ᵁ U := by simpa [hx'] using hgen_mem
    have hgerm_gen : Y.presheaf.germ U (genericPoint Y) hgen_mem a₀ = 0 := by
      have hcomm' := Scheme.Hom.germ_stalkMap f U x' hx'U
      have hmap0 : (f.stalkMap x') (Y.presheaf.germ U (f.base x') hx'U a₀) = 0 := by
        have h1 : (f.stalkMap x') (Y.presheaf.germ U (f.base x') hx'U a₀) =
            X.presheaf.germ (f ⁻¹ᵁ U) x' hx'U (f.app U a₀) :=
          ConcreteCategory.congr_hom hcomm' a₀
        rw [h1, hfapp_zero, map_zero]
      have hfield : IsField (Y.presheaf.stalk (f.base x')) := by
        rw [hx']
        refine AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents Y (genericPoint Y) ?_
        rw [genericPoint_spec Y, irreducibleComponents_eq_singleton]
        exact Set.mem_singleton _
      let : Field (Y.presheaf.stalk (f.base x')) := hfield.toField
      have hinj' : Function.Injective (f.stalkMap x').hom := RingHom.injective _
      have h0 : Y.presheaf.germ U (f.base x') hx'U a₀ = 0 :=
        hinj' (by simpa using hmap0)
      have hgerm_eq : ∀ {y₁ y₂ : Y} (hy₁ : y₁ ∈ U) (hy₂ : y₂ ∈ U), y₁ = y₂ →
          Y.presheaf.germ U y₁ hy₁ a₀ = 0 → Y.presheaf.germ U y₂ hy₂ a₀ = 0 := by
        rintro y₁ _ hy₁ hy₂ rfl h; exact h
      exact hgerm_eq hx'U hgen_mem hx' h0
    have ha₀_zero : a₀ = 0 := by
      obtain ⟨W, hgenW, iU, iV, hres⟩ := Y.presheaf.germ_eq (genericPoint Y) hgen_mem hgen_mem
        a₀ 0 (by simpa using hgerm_gen)
      have : Nonempty W := ⟨⟨genericPoint Y, hgenW⟩⟩
      apply AlgebraicGeometry.map_injective_of_isIntegral Y iU
      simpa using hres
    rw [ha₀_zero, map_zero]
  exact OMA.P_mo_370312_R1_H1.flat_of_isRegularLocalRing_dim_le_one hdim_stalk hinj
