import OMAStatements.S_mo_296768
import Mathlib

namespace OMA.Mo296768

section LocalRingHelpers

variable {A K : Type*} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]

private lemma top_le_maximalIdeal_smul_top (u : K)
    (h1 : (1 : Algebra.adjoin A ({u} : Set K)) ∈
      IsLocalRing.maximalIdeal A • (⊤ : Submodule A (Algebra.adjoin A ({u} : Set K)))) :
    (⊤ : Submodule A (Algebra.adjoin A ({u} : Set K))) ≤
      IsLocalRing.maximalIdeal A • (⊤ : Submodule A (Algebra.adjoin A ({u} : Set K))) := by
  intro b _
  have hmul : ∀ z ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A (Algebra.adjoin A ({u} : Set K))),
      b * z ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A (Algebra.adjoin A ({u} : Set K))) := by
    intro z hz
    refine Submodule.smul_induction_on hz (fun c hc x _ => ?_) (fun z₁ z₂ h₁ h₂ => ?_)
    · rw [mul_smul_comm]
      exact Submodule.smul_mem_smul hc trivial
    · rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂
  simpa using hmul 1 h1

private lemma exists_poly_aeval_eq_one (u : K)
    (h1 : (1 : Algebra.adjoin A ({u} : Set K)) ∈
      IsLocalRing.maximalIdeal A • (⊤ : Submodule A (Algebra.adjoin A ({u} : Set K)))) :
    ∃ p : Polynomial A,
      (∀ i, p.coeff i ∈ IsLocalRing.maximalIdeal A) ∧ Polynomial.aeval u p = 1 := by
  have hgen : ∀ z ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A (Algebra.adjoin A ({u} : Set K))),
      ∃ p : Polynomial A,
        (∀ i, p.coeff i ∈ IsLocalRing.maximalIdeal A) ∧ Polynomial.aeval u p = (z : K) := by
    intro z hz
    refine Submodule.smul_induction_on hz (fun c hc x _ => ?_) (fun z₁ z₂ h₁ h₂ => ?_)
    · have hx : (x : K) ∈ (Polynomial.aeval (R := A) u).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval A u]
        exact x.2
      obtain ⟨q, hq⟩ := hx
      refine ⟨Polynomial.C c * q, fun i => ?_, ?_⟩
      · rw [Polynomial.coeff_C_mul]
        exact Ideal.mul_mem_right _ _ hc
      · rw [map_mul, Polynomial.aeval_C, show Polynomial.aeval u q = (x : K) from hq]
        simp [Algebra.smul_def]
    · obtain ⟨p₁, hp₁, he₁⟩ := h₁
      obtain ⟨p₂, hp₂, he₂⟩ := h₂
      refine ⟨p₁ + p₂, fun i => ?_, ?_⟩
      · rw [Polynomial.coeff_add]
        exact Ideal.add_mem _ (hp₁ i) (hp₂ i)
      · simp [map_add, he₁, he₂]
  simpa using hgen 1 h1

end LocalRingHelpers

section LocalDomain

variable {A K : Type*} [CommRing A] [IsLocalRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

private lemma one_mem_maximalIdeal_smul_top (u : K)
    [Module.Flat A (Algebra.adjoin A ({u} : Set K))]
    (hu : ¬ IsLocalization.IsInteger A u) :
    (1 : Algebra.adjoin A ({u} : Set K)) ∈
      IsLocalRing.maximalIdeal A • (⊤ : Submodule A (Algebra.adjoin A ({u} : Set K))) := by
  by_contra h1
  obtain ⟨r, s, hs, hu_eq⟩ := IsFractionRing.div_surjective A u
  have hs_ne : algebraMap A K s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  let B := Algebra.adjoin A ({u} : Set K)
  let uB : B := ⟨u, Algebra.subset_adjoin rfl⟩
  let f : Fin 2 → A := ![s, -r]
  let x : Fin 2 → B := ![uB, 1]
  have hrel : ∑ i : Fin 2, f i • x i = 0 := by
    apply Subtype.ext
    simp only [Fin.sum_univ_two, f, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_neg, Subalgebra.coe_algebraMap,
      Algebra.smul_def, ZeroMemClass.coe_zero, map_neg, mul_one, uB, ← hu_eq]
    field_simp [hs_ne]
    ring
  obtain ⟨k, a, y, hay, hfa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  have hex : ∃ j : Fin k, a 1 j ∉ IsLocalRing.maximalIdeal A := by
    by_contra hall
    push Not at hall
    apply h1
    have h1eq : (1 : B) = ∑ j : Fin k, a 1 j • y j := by
      simpa [x] using hay 1
    rw [h1eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hall j) trivial
  obtain ⟨j, hj⟩ := hex
  obtain ⟨v, hv⟩ := IsLocalRing.notMem_maximalIdeal.mp hj
  have hfj : s * a 0 j - r * a 1 j = 0 := by
    have h0 := hfa j
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linear_combination h0
  let c : A := a 0 j * (v⁻¹ : Aˣ)
  have hsc : s * c = r := by
    calc s * c = (s * a 0 j) * (v⁻¹ : Aˣ) := by simp [c, mul_assoc]
      _ = (r * (v : A)) * (v⁻¹ : Aˣ) := by rw [hv]; linear_combination hfj * (v⁻¹ : Aˣ)
      _ = r := by simp [mul_assoc]
  apply hu
  refine ⟨c, ?_⟩
  rw [← hu_eq, eq_div_iff hs_ne, mul_comm, ← map_mul, hsc]

private lemma isInteger_of_isIntegral (u : K)
    [Module.Flat A (Algebra.adjoin A ({u} : Set K))]
    (hint : IsIntegral A u) :
    IsLocalization.IsInteger A u := by
  by_contra hu
  have hle := top_le_maximalIdeal_smul_top u (one_mem_maximalIdeal_smul_top u hu)
  have : Module.Finite A (Algebra.adjoin A ({u} : Set K)) :=
    Module.Finite.iff_fg.mpr hint.fg_adjoin_singleton
  have hfg : (⊤ : Submodule A (Algebra.adjoin A ({u} : Set K))).FG := Module.Finite.fg_top
  have hjac : IsLocalRing.maximalIdeal A ≤ Ideal.jacobson ⊥ :=
    IsLocalRing.maximalIdeal_le_jacobson ⊥
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
    (IsLocalRing.maximalIdeal A) (⊤ : Submodule A (Algebra.adjoin A ({u} : Set K))) hfg hle hjac
  have h10 : (1 : Algebra.adjoin A ({u} : Set K)) = 0 := by
    have hmem : (1 : Algebra.adjoin A ({u} : Set K)) ∈ (⊥ : Submodule A _) := by
      rw [← hbot]
      trivial
    exact (Submodule.mem_bot A).mp hmem
  have : (1 : K) = 0 := congrArg Subtype.val h10
  exact one_ne_zero this

private lemma isInteger_or_isInteger_inv
    (hflat : ∀ u : K, Module.Flat A (Algebra.adjoin A ({u} : Set K))) (u : K) :
    IsLocalization.IsInteger A u ∨ IsLocalization.IsInteger A u⁻¹ := by
  by_cases hu : IsLocalization.IsInteger A u
  · exact Or.inl hu
  right
  have : Module.Flat A (Algebra.adjoin A ({u} : Set K)) := hflat u
  have : Module.Flat A (Algebra.adjoin A ({u⁻¹} : Set K)) := hflat u⁻¹
  apply isInteger_of_isIntegral u⁻¹
  have hu0 : u ≠ 0 := by
    intro h0
    exact hu ⟨0, by simp [h0]⟩
  obtain ⟨p, hp_mem, hp_eval⟩ := exists_poly_aeval_eq_one u (one_mem_maximalIdeal_smul_top u hu)
  let c₀ : A := 1 - p.coeff 0
  have hc₀_not_mem : c₀ ∉ IsLocalRing.maximalIdeal A := by
    intro hc₀
    have h1m : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
      have hadd := Ideal.add_mem _ hc₀ (hp_mem 0)
      simp only [c₀, sub_add_cancel] at hadd
      exact hadd
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  obtain ⟨w, hw⟩ := IsLocalRing.notMem_maximalIdeal.mp hc₀_not_mem
  let d : ℕ := p.natDegree
  have hsum : algebraMap A K c₀ =
      ∑ i ∈ Finset.range d, algebraMap A K (p.coeff (i + 1)) * u ^ (i + 1) := by
    have h1 := hp_eval
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ'] at h1
    simp only [pow_zero, mul_one, Algebra.smul_def] at h1
    rw [show c₀ = 1 - p.coeff 0 from rfl, map_sub, map_one]
    linear_combination -h1
  let q : Polynomial A :=
    Polynomial.X ^ d -
      ∑ i ∈ Finset.range d,
        Polynomial.C ((w⁻¹ : Aˣ) * p.coeff (i + 1)) * Polynomial.X ^ (d - (i + 1))
  refine ⟨q, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    refine Finset.sum_induction _ (fun r : Polynomial A => r.degree < (d : WithBot ℕ))
      (fun _ _ ha hb => lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ha hb))
      (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe d) (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) (Nat.succ_pos i)
  · rw [← Polynomial.aeval_def]
    simp only [q, map_sub, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
    have hmul : algebraMap A K (w⁻¹ : Aˣ) * algebraMap A K c₀ * (u⁻¹) ^ d =
        (u⁻¹) ^ d := by
      rw [← hw, ← map_mul]
      simp
    rw [← hmul, hsum, Finset.mul_sum, Finset.sum_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hpow : u ^ (i + 1) * (u⁻¹) ^ d = (u⁻¹) ^ (d - (i + 1)) := by
      have hd : d = (i + 1) + (d - (i + 1)) := by omega
      conv_lhs => rw [hd, pow_add (u⁻¹)]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, one_mul]
    calc algebraMap A K (w⁻¹ : Aˣ) * (algebraMap A K (p.coeff (i + 1)) * u ^ (i + 1)) * (u⁻¹) ^ d
        = algebraMap A K (w⁻¹ : Aˣ) * algebraMap A K (p.coeff (i + 1)) *
            (u ^ (i + 1) * (u⁻¹) ^ d) := by ring
      _ = algebraMap A K (w⁻¹ : Aˣ) * algebraMap A K (p.coeff (i + 1)) *
            (u⁻¹) ^ (d - (i + 1)) := by rw [hpow]

end LocalDomain

section LocalizationFlat

private lemma flat_adjoin_of_isLocalization
    {R A K : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra R K] [Algebra A K] [IsScalarTower R A K]
    (S : Submonoid R) [IsLocalization S A]
    (u : K) [Module.Flat R (Algebra.adjoin R ({u} : Set K))] :
    Module.Flat A (Algebra.adjoin A ({u} : Set K)) := by
  have hle : ∀ z ∈ Algebra.adjoin R ({u} : Set K), z ∈ Algebra.adjoin A ({u} : Set K) := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro w hw
      exact Algebra.subset_adjoin hw
    · intro r
      rw [IsScalarTower.algebraMap_apply R A K]
      exact Subalgebra.algebraMap_mem _ _
    · intro _ _ _ _ h₁ h₂
      exact add_mem h₁ h₂
    · intro _ _ _ _ h₁ h₂
      exact mul_mem h₁ h₂
  have hclear : ∀ z ∈ Algebra.adjoin A ({u} : Set K),
      ∃ (y : Algebra.adjoin R ({u} : Set K)) (t : S),
        algebraMap R K (t : R) * z = (y : K) := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro w hw
      exact ⟨⟨w, Algebra.subset_adjoin hw⟩, 1, by simp⟩
    · intro a
      obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj S a
      refine ⟨⟨algebraMap R K r, Subalgebra.algebraMap_mem _ r⟩, s, ?_⟩
      have hs' : algebraMap A K (a * algebraMap R A s) = algebraMap A K (algebraMap R A r) :=
        congrArg (algebraMap A K) hs
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at hs'
      simpa [mul_comm] using hs'
    · intro z₁ z₂ _ _ ⟨y₁, t₁, h₁⟩ ⟨y₂, t₂, h₂⟩
      refine ⟨(t₂ : R) • y₁ + (t₁ : R) • y₂, t₁ * t₂, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, Subalgebra.coe_add, Algebra.smul_def]
      calc algebraMap R K t₁ * algebraMap R K t₂ * (z₁ + z₂)
          = algebraMap R K t₂ * (algebraMap R K t₁ * z₁) +
              algebraMap R K t₁ * (algebraMap R K t₂ * z₂) := by ring
        _ = algebraMap R K t₂ * (y₁ : K) + algebraMap R K t₁ * (y₂ : K) := by rw [h₁, h₂]
    · intro z₁ z₂ _ _ ⟨y₁, t₁, h₁⟩ ⟨y₂, t₂, h₂⟩
      refine ⟨y₁ * y₂, t₁ * t₂, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, Subalgebra.coe_mul]
      calc algebraMap R K t₁ * algebraMap R K t₂ * (z₁ * z₂)
          = (algebraMap R K t₁ * z₁) * (algebraMap R K t₂ * z₂) := by ring
        _ = (y₁ : K) * (y₂ : K) := by rw [h₁, h₂]
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {x} hfx => ?_
  have hf_surj : ∀ i : Fin l, ∃ (r : R) (s : S), f i * algebraMap R A s = algebraMap R A r :=
    fun i => by
      obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj S (f i)
      exact ⟨r, s, h⟩
  choose r s hrs using hf_surj
  choose y t hyt using fun i => hclear (x i).1 (x i).2
  let sAll : S := ∏ i : Fin l, s i
  let tAll : S := ∏ i : Fin l, t i
  let pS : Fin l → S := fun i => ∏ j ∈ Finset.univ.erase i, s j
  let pT : Fin l → S := fun i => ∏ j ∈ Finset.univ.erase i, t j
  have hpS : ∀ i : Fin l, pS i * s i = sAll := fun i =>
    Finset.prod_erase_mul Finset.univ s (Finset.mem_univ i)
  have hpT : ∀ i : Fin l, pT i * t i = tAll := fun i =>
    Finset.prod_erase_mul Finset.univ t (Finset.mem_univ i)
  let r' : Fin l → R := fun i => r i * (pS i : R)
  let y' : Fin l → Algebra.adjoin R ({u} : Set K) := fun i => (pT i : R) • y i
  have hr' : ∀ i : Fin l, algebraMap R A (r' i) = f i * algebraMap R A (sAll : R) := fun i => by
    calc algebraMap R A (r' i)
        = algebraMap R A (r i) * algebraMap R A (pS i : R) := by simp [r']
      _ = (f i * algebraMap R A (s i : R)) * algebraMap R A (pS i : R) := by rw [hrs i]
      _ = f i * algebraMap R A ((pS i * s i : S) : R) := by
          simp only [Submonoid.coe_mul, map_mul]
          ring
      _ = f i * algebraMap R A (sAll : R) := by rw [hpS i]
  have hy' : ∀ i : Fin l, (y' i : K) = algebraMap R K (tAll : R) * (x i : K) := fun i => by
    calc (y' i : K)
        = algebraMap R K (pT i : R) * (y i : K) := by simp [y', Algebra.smul_def]
      _ = algebraMap R K (pT i : R) * (algebraMap R K (t i : R) * (x i : K)) := by rw [hyt i]
      _ = algebraMap R K ((pT i * t i : S) : R) * (x i : K) := by
          simp only [Submonoid.coe_mul, map_mul]
          ring
      _ = algebraMap R K (tAll : R) * (x i : K) := by rw [hpT i]
  have hrelR : ∑ i : Fin l, r' i • y' i = 0 := by
    apply Subtype.ext
    have hfxK : ∑ i : Fin l, algebraMap A K (f i) * (x i : K) = 0 := by
      have h0 := congrArg (Algebra.adjoin A ({u} : Set K)).val hfx
      simpa [map_sum, Algebra.smul_def] using h0
    have hcoe : (∑ i : Fin l, r' i • y' i : Algebra.adjoin R ({u} : Set K)).1 =
        ∑ i : Fin l, algebraMap R K (r' i) * (y' i : K) := by
      change (Algebra.adjoin R ({u} : Set K)).val _ = _
      simp [map_sum, Algebra.smul_def]
    rw [hcoe, ZeroMemClass.coe_zero]
    have hterm : ∀ i : Fin l, algebraMap R K (r' i) * (y' i : K) =
        (algebraMap R K (sAll : R) * algebraMap R K (tAll : R)) *
          (algebraMap A K (f i) * (x i : K)) := fun i => by
      have hrK : algebraMap R K (r' i) = algebraMap A K (f i) * algebraMap R K (sAll : R) := by
        rw [IsScalarTower.algebraMap_apply R A K, hr' i, map_mul,
          ← IsScalarTower.algebraMap_apply R A K]
      rw [hrK, hy' i]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hfxK, mul_zero]
  obtain ⟨k, a, z, hay, hra⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrelR
  obtain ⟨us, hus⟩ := IsLocalization.map_units A sAll
  obtain ⟨ut, hut⟩ := IsLocalization.map_units A tAll
  refine ⟨k, fun i j => (↑ut⁻¹ : A) * algebraMap R A (a i j),
    fun j => ⟨(z j : K), hle (z j).1 (z j).2⟩, fun i => ?_, fun j => ?_⟩
  · apply Subtype.ext
    have hayK : (y' i : K) = ∑ j : Fin k, algebraMap R K (a i j) * (z j : K) := by
      have h0 := congrArg (Algebra.adjoin R ({u} : Set K)).val (hay i)
      simpa [map_sum, Algebra.smul_def] using h0
    have hcoe : (∑ j : Fin k, ((↑ut⁻¹ : A) * algebraMap R A (a i j)) •
        (⟨(z j : K), hle (z j).1 (z j).2⟩ : Algebra.adjoin A ({u} : Set K))).1 =
        algebraMap A K (↑ut⁻¹ : A) * ∑ j : Fin k, algebraMap R K (a i j) * (z j : K) := by
      change (Algebra.adjoin A ({u} : Set K)).val _ = _
      simp [map_sum, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R A K, Finset.mul_sum,
        mul_assoc]
    rw [hcoe, ← hayK, hy' i, IsScalarTower.algebraMap_apply R A K, ← hut, ← mul_assoc, ← map_mul]
    simp
  · have hzero : ((us : A) * (ut : A)) *
        ∑ i : Fin l, f i * ((↑ut⁻¹ : A) * algebraMap R A (a i j)) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin l,
          ((us : A) * (ut : A)) * (f i * ((↑ut⁻¹ : A) * algebraMap R A (a i j))) =
            algebraMap R A (r' i * a i j) := fun i => by
        rw [map_mul, hr' i, ← hus]
        calc (us : A) * (ut : A) * (f i * ((↑ut⁻¹ : A) * algebraMap R A (a i j)))
            = f i * (us : A) * ((ut : A) * (↑ut⁻¹ : A)) * algebraMap R A (a i j) := by ring
          _ = f i * (us : A) * algebraMap R A (a i j) := by simp
      simp_rw [hterm, ← map_sum, hra j, map_zero]
    calc ∑ i : Fin l, f i * ((↑ut⁻¹ : A) * algebraMap R A (a i j))
        = ((↑ut⁻¹ : A) * (↑us⁻¹ : A)) *
            (((us : A) * (ut : A)) *
              ∑ i : Fin l, f i * ((↑ut⁻¹ : A) * algebraMap R A (a i j))) := by
          have h1 : ((↑ut⁻¹ : A) * (↑us⁻¹ : A)) * ((us : A) * (ut : A)) = 1 := by
            calc ((↑ut⁻¹ : A) * (↑us⁻¹ : A)) * ((us : A) * (ut : A))
                = (↑ut⁻¹ : A) * ((↑us⁻¹ : A) * (us : A)) * (ut : A) := by ring
              _ = 1 := by simp
          rw [← mul_assoc, h1, one_mul]
      _ = 0 := by rw [hzero, mul_zero]

end LocalizationFlat

end OMA.Mo296768

theorem OMA.solution : type_of% @OMA.S_mo_296768.main := by
  intro R _ _ K _ _ _ hflat m _
  let A := Localization.AtPrime m
  have hmap : ∀ s : m.primeCompl, IsUnit (algebraMap R K s) := fun s =>
    IsLocalization.map_units K ⟨s.1, m.primeCompl_le_nonZeroDivisors s.2⟩
  let _ : Algebra A K := (IsLocalization.lift (M := m.primeCompl) hmap).toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.lift_eq (M := m.primeCompl) hmap r).symm
  have : IsFractionRing A K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl A K
  have hflatA : ∀ u : K, Module.Flat A (Algebra.adjoin A ({u} : Set K)) := fun u =>
    @OMA.Mo296768.flat_adjoin_of_isLocalization R A K _ _ _ _ _ _ _ m.primeCompl _ u (hflat u)
  rw [ValuationRing.iff_isInteger_or_isInteger A K]
  exact OMA.Mo296768.isInteger_or_isInteger_inv hflatA
