import OMAStatements.S_mo_151756
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace OMA.S_mo_151756_Proof

open OMA.S_mo_151756 MeasureTheory

private lemma floor_optimal (x : ℝ) (_hx : 1 ≤ x) (n : ℤ) :
    (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 ≤ (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2 ∧
    ((⌊x⌋ : ℝ) < x → n ≠ ⌊x⌋ →
      (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 < (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2) ∧
    (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 ≤ 1 / 4 := by
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  refine ⟨?_, ?_, by nlinarith⟩
  · rcases lt_trichotomy n ⌊x⌋ with hn | rfl | hn
    · have h : (n : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hn
      nlinarith
    · exact le_rfl
    · have h : (⌊x⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
  · intro hx hne
    rcases lt_trichotomy n ⌊x⌋ with hn | rfl | hn
    · have h : (n : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hn
      nlinarith
    · exact (hne rfl).elim
    · have h : (⌊x⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith

private lemma prime_system : IsBeurlingSystem primeSeq := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨fun _ _ h => Nat.cast_lt.mpr (hmono h), ?_, ?_⟩
  · simp [primeSeq, Nat.nth_prime_zero_eq_two]
  · intro B
    refine ⟨Nat.floor (max B 0) + 1, ?_⟩
    have hlt : B < ((Nat.floor (max B 0) + 1 : ℕ) : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (le_max_left B 0) (Nat.lt_floor_add_one (max B 0))
    exact hlt.trans_le (Nat.cast_le.mpr (hmono.id_le (Nat.floor (max B 0) + 1)))

private lemma system_ge_two {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) (k : ℕ) :
    2 ≤ lam k :=
  h.2.1.trans (h.1.monotone (Nat.zero_le k))

private lemma pow_le_val {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) (e : ℕ →₀ ℕ)
    (k : ℕ) : lam k ^ e k ≤ beurlingVal lam e := by
  have hpow (j : ℕ) : 1 ≤ lam j ^ e j :=
    one_le_pow₀ (by linarith [system_ge_two h j])
  by_cases hk : k ∈ e.support
  · unfold beurlingVal Finsupp.prod
    rw [← Finset.mul_prod_erase e.support (fun j => lam j ^ e j) hk]
    exact le_mul_of_one_le_right (by linarith [hpow k])
      (Finset.one_le_prod (fun j _ => hpow j))
  · rw [show e k = 0 from by simpa using hk, pow_zero]
    exact Finset.one_le_prod (fun j _ => hpow j)

private lemma base_le_val {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) {e : ℕ →₀ ℕ}
    {k : ℕ} (hk : e k ≠ 0) : lam k ≤ beurlingVal lam e :=
  (le_self_pow₀ (by linarith [system_ge_two h k]) hk).trans (pow_le_val h e k)

private lemma count_finite (lam : ℕ → ℝ) (h : IsBeurlingSystem lam) (x : ℝ) :
    {e : ℕ →₀ ℕ | beurlingVal lam e ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := h.2.2 x
  let M := Nat.floor (max x 0) + 1
  have hsupp (e : ℕ →₀ ℕ) (he : beurlingVal lam e ≤ x) (k : ℕ) (hk : N ≤ k) :
      e k = 0 := by
    by_contra hn
    exact (not_lt_of_ge ((h.1.monotone hk).trans ((base_le_val h hn).trans he))) hN
  have hbound (e : ℕ →₀ ℕ) (he : beurlingVal lam e ≤ x) (k : ℕ) : e k < M := by
    have h₁ : (e k : ℝ) < (2 : ℝ) ^ e k := by exact_mod_cast Nat.lt_two_pow_self
    have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (system_ge_two h k) (e k)
    have h₃ : x < (M : ℝ) := by
      simpa only [M, Nat.cast_add, Nat.cast_one] using
        (lt_of_le_of_lt (le_max_left x 0) (Nat.lt_floor_add_one (max x 0)))
    exact Nat.cast_lt.mp (h₁.trans (h₂.trans ((pow_le_val h e k).trans he) |>.trans_lt h₃))
  let f : {e : ℕ →₀ ℕ | beurlingVal lam e ≤ x} → (Fin N → Fin M) :=
    fun e i => ⟨e.1 i, hbound e.1 e.2 i⟩
  have hf : Function.Injective f := by
    intro e₁ e₂ he
    ext k
    by_cases hk : k < N
    · exact congr_arg (fun g => (g ⟨k, hk⟩).1) he
    · rw [hsupp e₁.1 e₁.2 k (Nat.le_of_not_lt hk),
        hsupp e₂.1 e₂.2 k (Nat.le_of_not_lt hk)]
  exact Finite.of_injective f hf

private noncomputable def primeValNat (e : ℕ →₀ ℕ) : ℕ :=
  e.prod fun k m => (Nat.nth Nat.Prime k) ^ m

private lemma primeVal_cast (e : ℕ →₀ ℕ) : (primeValNat e : ℝ) = beurlingVal primeSeq e := by
  simp [primeValNat, beurlingVal, primeSeq, Finsupp.prod]

private lemma primeVal_pos (e : ℕ →₀ ℕ) : 1 ≤ primeValNat e := by
  unfold primeValNat
  exact Finset.one_le_prod' fun k _ =>
    Nat.one_le_pow _ _ (Nat.Prime.pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k))

private lemma primeVal_factorization (e : ℕ →₀ ℕ) :
    e.mapDomain (Nat.nth Nat.Prime) = (primeValNat e).factorization := by
  rw [Nat.eq_factorization_iff (Nat.ne_of_gt (primeVal_pos e))]
  · rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    rfl
  · intro p hp
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hp) with ⟨k, _, rfl⟩
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma primeVal_injective : Function.Injective primeValNat := by
  intro e₁ e₂ he
  apply Finsupp.mapDomain_injective (Nat.nth_injective Nat.infinite_setOfPred_prime)
  rw [primeVal_factorization, primeVal_factorization, he]

private lemma primeVal_surjective {n : ℕ} (hn : 1 ≤ n) : ∃ e, primeValNat e = n := by
  refine ⟨n.factorization.mapDomain (Nat.count Nat.Prime), ?_⟩
  unfold primeValNat
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  trans n.factorization.prod (· ^ ·)
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
    change Nat.nth Nat.Prime (Nat.count Nat.Prime p) ^ n.factorization p = p ^ n.factorization p
    rw [Nat.nth_count hp']
  · exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)

private lemma prime_count (x : ℝ) (hx : 1 ≤ x) : beurlingCount primeSeq x = Nat.floor x := by
  have hx₀ : 0 ≤ x := by linarith
  have hbij : Set.BijOn primeValNat {e : ℕ →₀ ℕ | beurlingVal primeSeq e ≤ x}
      (Set.Icc 1 (Nat.floor x)) := by
    refine ⟨?_, fun _ _ _ _ he => primeVal_injective he, ?_⟩
    · intro e he
      refine ⟨primeVal_pos e, (Nat.le_floor_iff hx₀).mpr ?_⟩
      rw [primeVal_cast]
      exact he
    · intro n hn
      obtain ⟨e, rfl⟩ := primeVal_surjective hn.1
      refine ⟨e, ?_, rfl⟩
      change beurlingVal primeSeq e ≤ x
      rw [← primeVal_cast]
      exact (Nat.le_floor_iff hx₀).mp hn.2
  rw [beurlingCount, Set.BijOn.ncard_eq hbij, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

private def lower (lam : ℕ → ℝ) (k : ℕ) (x : ℝ) : Set (ℕ →₀ ℕ) :=
  {e | (∀ j, k ≤ j → e j = 0) ∧ beurlingVal lam e ≤ x}

private def upper (lam : ℕ → ℝ) (k : ℕ) (x : ℝ) : Set (ℕ →₀ ℕ) :=
  {e | (∃ j, k ≤ j ∧ e j ≠ 0) ∧ beurlingVal lam e ≤ x}

private lemma count_split {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) (k : ℕ) (x : ℝ) :
    beurlingCount lam x = (lower lam k x).ncard + (upper lam k x).ncard := by
  have hu : {e : ℕ →₀ ℕ | beurlingVal lam e ≤ x} = lower lam k x ∪ upper lam k x := by
    ext e
    simp only [lower, upper, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro he
      by_cases hl : ∀ j, k ≤ j → e j = 0
      · exact Or.inl ⟨hl, he⟩
      · push Not at hl
        exact Or.inr ⟨hl, he⟩
    · rintro (⟨_, he⟩ | ⟨_, he⟩) <;> exact he
  have hd : Disjoint (lower lam k x) (upper lam k x) := by
    rw [Set.disjoint_left]
    rintro e ⟨hl, _⟩ ⟨⟨j, hj, hj'⟩, _⟩
    exact hj' (hl j hj)
  rw [beurlingCount, hu, Set.ncard_union_eq hd
    ((count_finite lam h x).subset (fun _ he => he.2))
    ((count_finite lam h x).subset (fun _ he => he.2))]

private lemma upper_pos {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) (k : ℕ) (x : ℝ) :
    0 < (upper lam k x).ncard ↔ lam k ≤ x := by
  rw [Set.ncard_pos ((count_finite lam h x).subset (fun _ he => he.2))]
  constructor
  · rintro ⟨e, ⟨j, hj, hj'⟩, he⟩
    exact (h.1.monotone hj).trans ((base_le_val h hj').trans he)
  · intro hx
    refine ⟨Finsupp.single k 1, ⟨k, le_rfl, by simp⟩, ?_⟩
    simpa [beurlingVal] using hx

private lemma count_unique (lam : ℕ → ℝ) (h : IsBeurlingSystem lam) :
    (∀ x : ℝ, 1 ≤ x → beurlingCount lam x = Nat.floor x) ↔ lam = primeSeq := by
  refine ⟨?_, fun he => he.symm ▸ prime_count⟩
  intro he
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hl (x : ℝ) : lower lam k x = lower primeSeq k x := by
      ext e
      simp only [lower, Set.mem_ofPred_eq]
      have hv (hz : ∀ j, k ≤ j → e j = 0) :
          beurlingVal lam e = beurlingVal primeSeq e := by
        unfold beurlingVal Finsupp.prod
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j < k := lt_of_not_ge (fun hge => Finsupp.mem_support_iff.mp hj (hz j hge))
        change lam j ^ e j = primeSeq j ^ e j
        rw [ih j hjk]
      constructor <;> rintro ⟨hz, hx⟩
      · exact ⟨hz, hv hz ▸ hx⟩
      · exact ⟨hz, (hv hz).symm ▸ hx⟩
    have hle (x : ℝ) (hx : 1 ≤ x) : lam k ≤ x ↔ primeSeq k ≤ x := by
      have hc := (he x hx).trans (prime_count x hx).symm
      rw [count_split h k x, count_split prime_system k x, hl x] at hc
      have hu : (upper lam k x).ncard = (upper primeSeq k x).ncard := by omega
      rw [← upper_pos h, ← upper_pos prime_system, hu]
    exact le_antisymm ((hle _ (by linarith [system_ge_two prime_system k])).mpr le_rfl)
      ((hle _ (by linarith [system_ge_two h k])).mp le_rfl)

private lemma count_mono {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) :
    Monotone (beurlingCount lam) := by
  intro x y hxy
  exact Set.ncard_le_ncard (fun _ he => le_trans he hxy) (count_finite lam h y)

private lemma count_constant_right {lam : ℕ → ℝ} (h : IsBeurlingSystem lam)
    {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Set.Ioc a b, ∀ y ∈ Set.Ioo a c, beurlingCount lam y = beurlingCount lam a := by
  classical
  let T := ((count_finite lam h b).toFinset).filter (fun e => a < beurlingVal lam e)
  let S := insert b (T.image (beurlingVal lam))
  have hs : S.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  let c := S.min' hs
  have hc : a < c := by
    change a < S.min' hs
    rcases Finset.mem_insert.mp (Finset.min'_mem S hs) with he | he
    · rwa [he]
    · obtain ⟨e, he, hec⟩ := Finset.mem_image.mp he
      exact hec ▸ (Finset.mem_filter.mp he).2
  have hcb : c ≤ b := Finset.min'_le S b (Finset.mem_insert_self _ _)
  refine ⟨c, ⟨hc, hcb⟩, fun y hy => ?_⟩
  unfold beurlingCount
  congr 1
  ext e
  change beurlingVal lam e ≤ y ↔ beurlingVal lam e ≤ a
  refine ⟨?_, fun he => he.trans hy.1.le⟩
  intro he
  by_contra hn
  have heT : e ∈ T := Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr (he.trans (hy.2.le.trans hcb)), lt_of_not_ge hn⟩
  have hcval : c ≤ beurlingVal lam e :=
    Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ heT))
  exact (not_lt_of_ge (hcval.trans he)) hy.2

private noncomputable def integrand (lam : ℕ → ℝ) (σ x : ℝ) : ENNReal :=
  ENNReal.ofReal ((beurlingFrac lam x) ^ 2 / x ^ (2 * σ + 1))

private lemma integrand_measurable {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) (σ : ℝ) :
    Measurable (integrand lam σ) := by
  have hc : Measurable fun x : ℝ => (beurlingCount lam x : ℝ) :=
    (Nat.mono_cast.comp (count_mono h)).measurable
  have hf : Measurable (beurlingFrac lam) :=
    (measurable_id.sub measurable_const).sub hc
  have hp : Measurable fun x : ℝ => x ^ (2 * σ + 1) :=
    measurable_id.pow_const (2 * σ + 1)
  exact ENNReal.measurable_ofReal.comp ((hf.pow_const 2).div hp)

private lemma prime_frac {x : ℝ} (hx : 1 ≤ x) :
    beurlingFrac primeSeq x = x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ) := by
  rw [beurlingFrac, prime_count x hx, natCast_floor_eq_intCast_floor (by linarith : 0 ≤ x)]

private lemma integrand_le {lam : ℕ → ℝ} {σ : ℝ} :
    integrand primeSeq σ ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] integrand lam σ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 1 ≤ x := hx.le
  have hs := (floor_optimal x hx' (beurlingCount lam x : ℤ)).1
  have hs' : (beurlingFrac primeSeq x) ^ 2 ≤ (beurlingFrac lam x) ^ 2 := by
    rw [prime_frac hx']
    simpa [beurlingFrac] using hs
  have hp : 0 ≤ x ^ (2 * σ + 1) := Real.rpow_nonneg (by linarith) _
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hs' hp)

private lemma prime_j_lt_top {σ : ℝ} (hσ : 0 < σ) : j2Criterion primeSeq σ < ⊤ := by
  have hi : IntegrableOn (fun x : ℝ => (1 / 4 : ℝ) * x ^ (-(2 * σ + 1))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 * σ + 1) < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul _
  refine lt_of_le_of_lt ?_ hi.hasFiniteIntegral
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 1 ≤ x := hx.le
  have hx₀ : 0 ≤ x := by linarith
  have hs : (beurlingFrac primeSeq x) ^ 2 ≤ 1 / 4 := by
    rw [prime_frac hx']
    exact (floor_optimal x hx' 0).2.2
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx₀ _))]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hx₀, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hs (Real.rpow_nonneg hx₀ _)

private lemma exists_in_interval_of_ae {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂volume.restrict (Set.Ioi (1 : ℝ)), p x)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : ∃ x ∈ Set.Ioo a b, p x := by
  have hn := ae_iff.mp hp
  rw [Measure.restrict_apply' measurableSet_Ioi] at hn
  by_contra! h
  have hsub : Set.Ioo a b ⊆ {x | ¬ p x} ∩ Set.Ioi (1 : ℝ) :=
    fun x hx => ⟨h x hx, ha.trans_lt hx.1⟩
  have hz : volume (Set.Ioo a b) = 0 := measure_mono_null hsub hn
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz

private lemma prime_j_pos (σ : ℝ) : 0 < j2Criterion primeSeq σ := by
  by_contra! h
  have hzero : (∫⁻ x in Set.Ioi (1 : ℝ), integrand primeSeq σ x) = 0 := le_antisymm h bot_le
  have hae := (lintegral_eq_zero_iff (integrand_measurable prime_system σ)).mp hzero
  obtain ⟨x, hx, hz⟩ := exists_in_interval_of_ae hae le_rfl (by norm_num : (1 : ℝ) < 5 / 4)
  have hc : beurlingCount primeSeq x = 1 :=
    (prime_count x hx.1.le).trans ((Nat.floor_eq_iff (by linarith [hx.1])).mpr
      ⟨by simpa using hx.1.le, by norm_num; linarith [hx.2]⟩)
  have hf : beurlingFrac primeSeq x < 0 := by
    simp [beurlingFrac, hc]
    linarith [hx.2]
  have hp : 0 < x ^ (2 * σ + 1) := Real.rpow_pos_of_pos (by linarith [hx.1]) _
  exact (ENNReal.ofReal_pos.mpr (div_pos (sq_pos_of_neg hf) hp)).ne' hz

private lemma count_eq_of_integrand_eq {lam : ℕ → ℝ} {σ x : ℝ}
    (hx : 1 ≤ x) (hf : (⌊x⌋ : ℝ) < x) (he : integrand primeSeq σ x = integrand lam σ x) :
    beurlingCount lam x = Nat.floor x := by
  by_contra hc
  have hcast : (beurlingCount lam x : ℤ) ≠ ⌊x⌋ := by
    rw [← Int.natCast_floor_eq_floor (by linarith : 0 ≤ x)]
    exact_mod_cast hc
  have hs := (floor_optimal x hx (beurlingCount lam x : ℤ)).2.1 hf hcast
  have hs' : (beurlingFrac primeSeq x) ^ 2 < (beurlingFrac lam x) ^ 2 := by
    rw [prime_frac hx]
    simpa [beurlingFrac] using hs
  have hp : 0 < x ^ (2 * σ + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hlt : integrand primeSeq σ x < integrand lam σ x := by
    apply (ENNReal.ofReal_lt_ofReal_iff (div_pos (lt_of_le_of_lt (sq_nonneg _) hs') hp)).mpr
    exact (div_lt_div_iff_of_pos_right hp).mpr hs'
  exact hlt.ne he

private lemma j_eq_iff {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) {σ : ℝ} (hσ : 0 < σ) :
    j2Criterion lam σ = j2Criterion primeSeq σ ↔ lam = primeSeq := by
  refine ⟨?_, fun he => he ▸ rfl⟩
  intro he
  have hae : integrand primeSeq σ =ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] integrand lam σ :=
    ae_eq_of_ae_le_of_lintegral_le integrand_le (prime_j_lt_top hσ).ne
      (integrand_measurable h σ).aemeasurable he.le
  apply (count_unique lam h).mp
  intro x hx
  obtain ⟨c, hc, hconst⟩ := count_constant_right h (Nat.lt_floor_add_one x)
  obtain ⟨y, hy, hey⟩ := exists_in_interval_of_ae hae hx hc.1
  have hxy : Nat.floor y = Nat.floor x := by
    apply (Nat.floor_eq_iff (by linarith [hy.1])).mpr
    exact ⟨(Nat.floor_le (by linarith : 0 ≤ x)).trans hy.1.le, hy.2.trans_le hc.2⟩
  have hfloor : (⌊y⌋ : ℝ) < y := by
    rw [← natCast_floor_eq_intCast_floor (by linarith [hy.1] : 0 ≤ y), hxy]
    exact (Nat.floor_le (by linarith : 0 ≤ x)).trans_lt hy.1
  rw [← hconst y hy, ← hxy]
  exact count_eq_of_integrand_eq (hx.trans hy.1.le) hfloor hey

end OMA.S_mo_151756_Proof

theorem OMA.solution : type_of% @OMA.S_mo_151756.main := by
  open OMA.S_mo_151756_Proof in
  exact ⟨floor_optimal, ⟨prime_system, count_finite, prime_count, count_unique⟩,
    fun σ hσ => ⟨prime_j_pos σ, prime_j_lt_top hσ, fun _ _ => MeasureTheory.lintegral_mono_ae integrand_le,
      fun _ h => j_eq_iff h hσ⟩⟩
