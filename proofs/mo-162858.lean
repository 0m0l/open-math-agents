import OMAStatements.S_mo_162858

open Set Ideal Filter
open scoped Topology
open OMA.S_mo_162858

private lemma retained_prime (i : ℕ) : (retained i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private lemma denom_iff (z : ℤ) :
    z ∈ denominators ↔ ∀ i, z ∉ intIdeal (retained i) := by
  simp [denominators]

private lemma nonzero_denom : denominators ≤ nonZeroDivisors ℤ := by
  intro z hz
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  exact (denom_iff z).mp hz 0 (h ▸ Ideal.zero_mem _)

private lemma kept_disjoint (i : ℕ) :
    Disjoint (denominators : Set ℤ) (intIdeal (retained i) : Set ℤ) :=
  Set.disjoint_left.mpr fun _ hz hm => (denom_iff _).mp hz i hm

private lemma prime_disjoint_iff (p : ℕ) (hp : p.Prime) :
    Disjoint (denominators : Set ℤ) (intIdeal p : Set ℤ) ↔ ∃ i, retained i = p := by
  constructor
  · intro hd
    by_contra! hn
    have hz : (p : ℤ) ∈ denominators := by
      apply (denom_iff _).mpr
      intro i hi
      have hdiv : (retained i : ℤ) ∣ (p : ℤ) := Ideal.mem_span_singleton.mp hi
      have hdiv' : retained i ∣ p := by exact_mod_cast hdiv
      exact hn i ((Nat.prime_dvd_prime_iff_eq (retained_prime i) hp).mp hdiv')
    exact (Set.disjoint_left.mp hd) hz (Ideal.subset_span (by simp))
  · rintro ⟨i, rfl⟩
    exact kept_disjoint i

private lemma norm_of_under (P : PrimeSpectrum D) (p : ℕ) (hp : p.Prime)
    (he : P.asIdeal.under ℤ = intIdeal p) : norm P = p := by
  have hmax : (P.asIdeal.under ℤ).IsMaximal := by
    rw [he]
    let : Fact p.Prime := ⟨hp⟩
    exact Int.ideal_span_isMaximal_of_prime p
  let f := Ideal.quotientMap (I := P.asIdeal.under ℤ) P.asIdeal (algebraMap ℤ D) le_rfl
  have hsurj : Function.Surjective f :=
    IsLocalization.surjective_quotientMap_of_maximal_of_localization denominators D hmax
  have hinj : Function.Injective f := Ideal.quotientMap_injective
  let e := (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm
  rw [OMA.S_mo_162858.norm, Nat.card_congr e, Nat.card_congr (Ideal.quotEquivOfEq he).toEquiv]
  exact Int.card_ideal_quot p


private noncomputable def specIso :=
  IsLocalization.primeSpectrumOrderIso denominators D

private noncomputable def primeOf (i : ℕ) : PrimeSpectrum D :=
  specIso.symm ⟨⟨intIdeal (retained i), inferInstance⟩, kept_disjoint i⟩

private lemma primeOf_under (i : ℕ) :
    (primeOf i).asIdeal.under ℤ = intIdeal (retained i) := by
  change (specIso (primeOf i)).val.asIdeal = _
  rw [primeOf, OrderIso.apply_symm_apply]

private lemma norm_primeOf (i : ℕ) : norm (primeOf i) = retained i :=
  norm_of_under _ _ (retained_prime i) (primeOf_under i)

private lemma retained_injective : Function.Injective retained := by
  intro i j h
  have h' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  omega

private lemma primeOf_injective : Function.Injective primeOf := by
  intro i j h
  have hs : intIdeal (retained i) = intIdeal (retained j) := by
    rw [← primeOf_under, ← primeOf_under, h]
  have hmem : (retained i : ℤ) ∈ intIdeal (retained j) := hs ▸ Ideal.subset_span (by simp)
  have hd : (retained j : ℤ) ∣ (retained i : ℤ) := Ideal.mem_span_singleton.mp hmem
  have hd' : retained j ∣ retained i := by exact_mod_cast hd
  exact retained_injective ((Nat.prime_dvd_prime_iff_eq (retained_prime j) (retained_prime i)).mp hd').symm

private lemma norm_bot (P : PrimeSpectrum D) (h : P.asIdeal.under ℤ = ⊥) : norm P = 0 := by
  have h0 : P.asIdeal = ⊥ := by
    rw [← IsLocalization.map_under denominators D P.asIdeal, h, Ideal.map_bot]
  have : Infinite D := Infinite.of_injective (algebraMap ℤ D) (IsLocalization.injective _ nonzero_denom)
  rw [OMA.S_mo_162858.norm, Nat.card_congr (Ideal.quotEquivOfEq h0).toEquiv,
    Nat.card_congr (RingEquiv.quotientBot D).toEquiv, Nat.card_eq_zero_of_infinite]

private lemma exists_primeOf (P : PrimeSpectrum D) (h : 0 < norm P) :
    ∃ i, primeOf i = P := by
  have hP : (P.asIdeal.under ℤ).IsPrime := (specIso P).val.isPrime
  rcases Ideal.isPrime_int_iff.mp hP with h0 | ⟨p, hp, he⟩
  · exact (h.ne' (norm_bot P h0)).elim
  · change P.asIdeal.under ℤ = intIdeal p at he
    have hd : Disjoint (denominators : Set ℤ) (intIdeal p : Set ℤ) := by
      rw [← he]
      exact (specIso P).property
    obtain ⟨i, hi⟩ := (prime_disjoint_iff p hp).mp hd
    refine ⟨i, specIso.injective ?_⟩
    apply Subtype.ext
    apply PrimeSpectrum.ext
    rw [primeOf, OrderIso.apply_symm_apply]
    change intIdeal (retained i) = P.asIdeal.under ℤ
    rw [hi, he]

private lemma retained_le (i x : ℕ) : retained i ≤ x ↔ i < (Nat.primeCounting x + 1) / 2 := by
  have h := Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOfPred_prime
    (a := 2 * i) (b := x + 1)
  change 2 * i < Nat.primeCounting x ↔ retained i < x + 1 at h
  rw [← Nat.lt_succ_iff, ← h]
  omega

private lemma count_eq (x : ℕ) : count x = (Nat.primeCounting x + 1) / 2 := by
  let f (i : Fin ((Nat.primeCounting x + 1) / 2)) :
      {P : PrimeSpectrum D // 0 < norm P ∧ norm P ≤ x} :=
    ⟨primeOf i, by
      rw [norm_primeOf]
      exact ⟨(retained_prime i).pos, (retained_le i x).mpr i.isLt⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j h
      exact Fin.ext (primeOf_injective (congrArg Subtype.val h))
    · intro P
      obtain ⟨i, hiP⟩ := exists_primeOf P.val P.property.1
      have hn : norm P.val = retained i := by rw [← hiP, norm_primeOf]
      have hi : i < (Nat.primeCounting x + 1) / 2 :=
        (retained_le i x).mp (by simpa only [hn] using P.property.2)
      exact ⟨⟨i, hi⟩, Subtype.ext hiP⟩
  exact (Nat.card_congr (Equiv.ofBijective f hb).symm).trans (Nat.card_fin _)


private lemma half_ratio :
    Tendsto (fun n : ℕ => (count n : ℝ) / (Nat.primeCounting n : ℝ)) atTop (𝓝 (1 / 2)) := by
  classical
  have hg : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have hi : Tendsto (fun n : ℕ => ((Nat.primeCounting n : ℝ)⁻¹) / 2) atTop (𝓝 (0 / 2)) :=
    (tendsto_inv_atTop_zero.comp hg).div_const 2
  have hu := (tendsto_const_nhds (x := (1 / 2 : ℝ)) (f := atTop)).add hi
  have hu' : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + ((Nat.primeCounting n : ℝ)⁻¹) / 2)
      atTop (𝓝 (1 / 2)) := by simpa using hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
  · filter_upwards [(tendsto_atTop.1 Nat.tendsto_primeCounting) 1] with n hn
    have hp : (0 : ℝ) < (Nat.primeCounting n : ℝ) := by exact_mod_cast hn
    have hnat : Nat.primeCounting n ≤ 2 * count n := by rw [count_eq]; omega
    have hr : (Nat.primeCounting n : ℝ) ≤ 2 * (count n : ℝ) := by exact_mod_cast hnat
    apply (le_div_iff₀ hp).mpr
    linarith
  · filter_upwards [(tendsto_atTop.1 Nat.tendsto_primeCounting) 1] with n hn
    have hp : (0 : ℝ) < (Nat.primeCounting n : ℝ) := by exact_mod_cast hn
    have hnat : 2 * count n ≤ Nat.primeCounting n + 1 := by rw [count_eq]; omega
    have hr : 2 * (count n : ℝ) ≤ (Nat.primeCounting n : ℝ) + 1 := by exact_mod_cast hnat
    apply (div_le_iff₀ hp).mpr
    field_simp [hp.ne']
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_162858.main := by
  refine ⟨⟨IsLocalization.isDomain_of_le_nonZeroDivisors D nonzero_denom⟩, count_eq,
    Real.exp (1 / 2), Real.one_lt_exp_iff.mpr (by norm_num), ?_, ?_, ?_⟩
  · exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)).mp
      (by linarith [Real.log_two_gt_d9])
  · exact ne_of_lt (Real.exp_lt_exp.mpr (by norm_num))
  intro hPNT
  have ht := (half_ratio.mul hPNT).div_const (1 / 2 : ℝ)
  have ht' : Tendsto
      (fun n : ℕ => ((count n : ℝ) / (Nat.primeCounting n : ℝ) *
        ((Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n))) / (1 / 2 : ℝ))
      atTop (𝓝 1) := by norm_num at ht ⊢; exact ht
  apply ht'.congr'
  filter_upwards [(tendsto_atTop.1 Nat.tendsto_primeCounting) 1,
    eventually_ge_atTop (2 : ℕ)] with n hp hn
  have hp' : (0 : ℝ) < (Nat.primeCounting n : ℝ) := by exact_mod_cast hp
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [Real.log_exp]
  field_simp [hp'.ne', (Real.log_pos hn').ne', (lt_trans zero_lt_one hn').ne']
