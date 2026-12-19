import OMAStatements.S_oeis_a328549

/- Crux: For every natural number m with 0 < m < 321253732800, there exists
   a natural number d with 0 < d ≤ 64 such that d divides 321253732800 and
   d does not divide m, and for every natural number j < d,
   j divides 321253732800 if and only if j divides m. -/

open OMA.S_oeis_a328549
open scoped BigOperators
open Filter

private def witness : ℕ := 321253732800

-- The LCM of the divisors of the witness strictly below the cutoff.
private def prefixLcm : ℕ → ℕ
  | 0 => 1
  | d + 1 => if d ∣ witness then Nat.lcm (prefixLcm d) d else prefixLcm d

private lemma prefix_dvd {m d : ℕ} (h : ∀ j < d, j ∣ witness → j ∣ m) :
    prefixLcm d ∣ m := by
  induction d with
  | zero => exact one_dvd m
  | succ d ih =>
    rw [prefixLcm]
    have h₀ := ih (fun j hj => h j (by omega))
    split
    next hd => exact Nat.lcm_dvd h₀ (h d (by omega) hd)
    next => exact h₀

set_option maxRecDepth 4096 in
private lemma prefix_complete : prefixLcm 65 = witness := by decide

set_option maxRecDepth 4096 in
private lemma prefix_missing :
    ∀ d : Fin 65, 0 < (d : ℕ) → ¬ (d : ℕ) ∣ witness → witness ≤ Nat.lcm (prefixLcm d) d := by decide

private lemma first_divisor {m : ℕ} (hm : 0 < m) (hmn : m < witness) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 64 ∧ d ∣ witness ∧ ¬ d ∣ m ∧
      ∀ j < d, j ∣ witness ↔ j ∣ m := by
  have hex : ∃ d : ℕ, d < 65 ∧ ¬ (d ∣ witness ↔ d ∣ m) := by
    by_contra! h
    have hh := prefix_dvd (d := 65) (fun j hj => (h j hj).mp)
    rw [prefix_complete] at hh
    exact (not_le_of_gt hmn) (Nat.le_of_dvd hm hh)
  let d := Nat.find hex
  have hd : d < 65 ∧ ¬ (d ∣ witness ↔ d ∣ m) := Nat.find_spec hex
  have hprior : ∀ j < d, j ∣ witness ↔ j ∣ m := by
    intro j hj
    by_contra hn
    exact Nat.find_min hex hj ⟨by omega, hn⟩
  have hdw : d ∣ witness := by
    by_contra hn
    have hdm : d ∣ m := by
      by_contra h'
      exact hd.2 ⟨fun h => (hn h).elim, fun h => (h' h).elim⟩
    have hL := Nat.lcm_dvd (prefix_dvd fun j hj => (hprior j hj).mp) hdm
    exact (not_le_of_gt hmn) ((prefix_missing ⟨d, hd.1⟩ (Nat.pos_of_dvd_of_pos hdm hm) hn).trans (Nat.le_of_dvd hm hL))
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdw (by decide)
  exact ⟨d, hdpos, by omega, hdw, fun h => hd.2 ⟨fun _ => h, fun _ => hdw⟩, hprior⟩

private lemma deep_witness : Deep witness := by
  have hw : 0 < witness := by decide
  have ht := tendsto_rpow_atBot_of_base_gt_one (b := (65 : ℝ) / 64) (by norm_num)
  have he : ∀ᶠ k : ℝ in atBot, ((65 : ℝ) / 64) ^ k < 1 / (witness : ℝ) :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨K, hK⟩ := eventually_atBot.1 he
  refine ⟨hw, min K 0, min_le_right _ _, ?_⟩
  intro k hk m hm hmn
  have hk₀ : k ≤ 0 := hk.le.trans (min_le_right _ _)
  obtain ⟨d, hd, hd64, hdw, hdm, hprior⟩ := first_divisor hm hmn
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd64R : (d : ℝ) ≤ 64 := by exact_mod_cast hd64
  have hbase : (65 : ℝ) / 64 ≤ ((d : ℝ) + 1) / d := by
    apply (le_div_iff₀ hdR).2
    linarith
  have hdecay : (((d : ℝ) + 1) / d) ^ k < 1 / (witness : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hbase hk₀).trans_lt
      (hK k (hk.le.trans (min_le_left _ _)))
  rw [Real.div_rpow (by positivity) hdR.le] at hdecay
  have hsmall : (witness : ℝ) * ((d : ℝ) + 1) ^ k < (d : ℝ) ^ k := by
    have h := (div_lt_div_iff₀ (Real.rpow_pos_of_pos hdR _) (by positivity : 0 < (witness : ℝ))).1 hdecay
    simpa [mul_comm] using h
  have hfilter : m.divisors.filter (· < d) = witness.divisors.filter (· < d) := by
    ext j
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨hj, _⟩, hjd⟩ => ⟨⟨(hprior j hjd).2 hj, hw.ne'⟩, hjd⟩,
      fun ⟨⟨hj, _⟩, hjd⟩ => ⟨⟨(hprior j hjd).1 hj, hm.ne'⟩, hjd⟩⟩
  have htail :
      ∑ j ∈ m.divisors.filter (fun j => ¬j < d), (j : ℝ) ^ k < (d : ℝ) ^ k := by
    calc
      _ ≤ ∑ j ∈ m.divisors.filter (fun j => ¬j < d), ((d : ℝ) + 1) ^ k := by
        apply Finset.sum_le_sum
        intro j hj
        have hjd : d < j := by
          rw [Finset.mem_filter, Nat.mem_divisors] at hj
          by_contra! h
          obtain rfl : j = d := by omega
          exact hdm hj.1.1
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hk₀
        exact_mod_cast hjd
      _ ≤ (witness : ℝ) * ((d : ℝ) + 1) ^ k := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast ((Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self m)).trans hmn.le
      _ < _ := hsmall
  have hsingle :
      (d : ℝ) ^ k ≤ ∑ j ∈ witness.divisors.filter (fun j => ¬j < d), (j : ℝ) ^ k := by
    apply Finset.single_le_sum (fun j _ => Real.rpow_nonneg (Nat.cast_nonneg j) _)
    simp [Nat.mem_divisors, hdw, hw.ne']
  unfold divisorPowerSum
  rw [← Finset.sum_filter_add_sum_filter_not m.divisors (· < d),
    ← Finset.sum_filter_add_sum_filter_not witness.divisors (· < d), hfilter]
  exact add_lt_add_right (htail.trans_le hsingle) _

private def chosenExponent (p : ℕ) : ℕ :=
  (if p = 2 then 6 else 0) + (if p = 3 then 3 else 0) + (if p = 5 then 2 else 0) +
  (if p = 7 then 1 else 0) + (if p = 11 then 1 else 0) + (if p = 13 then 1 else 0) +
  (if p = 17 then 1 else 0) + (if p = 19 then 1 else 0) + (if p = 23 then 1 else 0)

private lemma exponent_le_six (p : ℕ) : chosenExponent p ≤ 6 := by
  unfold chosenExponent
  split_ifs <;> omega

private lemma exponent_large_prime {p : ℕ} (hp : 32 ≤ p) : chosenExponent p = 0 := by
  unfold chosenExponent
  split_ifs <;> omega

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a + 1 => p * geom p a + 1

private lemma geom_pos (p a : ℕ) : 0 < geom p a := by
  cases a <;> simp [geom]

private lemma geom_mono_base {p q : ℕ} (hpq : p ≤ q) (a : ℕ) : geom p a ≤ geom q a := by
  induction a with
  | zero => rfl
  | succ a ih => exact Nat.succ_le_succ (Nat.mul_le_mul hpq ih)

private lemma geom_mono_degree {p : ℕ} (hp : 0 < p) : Monotone (geom p) := by
  apply monotone_nat_of_le_succ
  intro a
  rw [geom]
  exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_succ _)

private def countStep (R : Type*) [Field R] (a : ℕ) : R :=
  ((a : R) + 2) / ((a : R) + 1)

private def sumStep (R : Type*) [Field R] (p a : ℕ) : R :=
  ((p : R) * (geom p a : R) + 1) / ((p : R) * (geom p a : R))

private def rises (R : Type*) [Field R] [LE R] (p a : ℕ) : Prop :=
  (p : R) ^ 3 ≤ countStep R a ^ 14 ∧
    (p : R) ≤ sumStep R p a ^ 96 ∧
    sumStep R p a ^ 5 * (p : R) ≤ countStep R a ^ 5

private def falls (R : Type*) [Field R] [LE R] (p a : ℕ) : Prop :=
  countStep R a ^ 14 ≤ (p : R) ^ 3 ∧
    sumStep R p a ^ 96 ≤ (p : R) ∧
    countStep R a ^ 5 ≤ sumStep R p a ^ 5 * (p : R)

-- Check the adjacent ratios for the small primes and degrees by exact rational arithmetic.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma step_table :
    ∀ (p : Fin 32) (a : Fin 6), (p : ℕ).Prime →
      if (a : ℕ) < chosenExponent p then rises ℚ p a else falls ℚ p a := by
  unfold rises falls countStep sumStep
  decide +kernel

private lemma cast_rises {p a : ℕ} (h : rises ℚ p a) : rises ℝ p a := by
  rcases h with ⟨h₁, h₂, h₃⟩
  unfold rises countStep sumStep at *
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 h₁
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 h₂
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 h₃

private lemma cast_falls {p a : ℕ} (h : falls ℚ p a) : falls ℝ p a := by
  rcases h with ⟨h₁, h₂, h₃⟩
  unfold falls countStep sumStep at *
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 h₁
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 h₂
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 h₃

private lemma countStep_alt (a : ℕ) :
    countStep ℝ a = 1 + 1 / ((a : ℝ) + 1) := by
  unfold countStep
  field_simp <;> ring

private lemma sumStep_alt {p a : ℕ} (hp : 0 < p) :
    sumStep ℝ p a = 1 + 1 / ((p : ℝ) * (geom p a : ℝ)) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hgR : 0 < (geom p a : ℝ) := by exact_mod_cast geom_pos p a
  unfold sumStep
  field_simp <;> ring

private lemma countStep_le {b a : ℕ} (h : b ≤ a) :
    countStep ℝ a ≤ countStep ℝ b := by
  rw [countStep_alt, countStep_alt]
  gcongr

private lemma sumStep_le {q p b a : ℕ} (hq : 0 < q) (hpq : q ≤ p) (hab : b ≤ a) :
    sumStep ℝ p a ≤ sumStep ℝ q b := by
  rw [sumStep_alt (hq.trans_le hpq), sumStep_alt hq]
  have h := (geom_mono_base hpq b).trans (geom_mono_degree (hq.trans_le hpq) hab)
  have hg : 0 < (geom q b : ℝ) := by exact_mod_cast geom_pos q b
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  gcongr <;> exact_mod_cast ‹_›

private lemma sumStep_one_le {p a : ℕ} (hp : 0 < p) : 1 ≤ sumStep ℝ p a := by
  have hg : 0 < (geom p a : ℝ) := by exact_mod_cast geom_pos p a
  rw [sumStep_alt hp]
  exact le_add_of_nonneg_right (by positivity)

private lemma countStep_nonneg (a : ℕ) : 0 ≤ countStep ℝ a := by
  unfold countStep
  positivity

private lemma falls_of_bounds {p a : ℕ} {c s P : ℝ} (hp : 0 < p)
    (hc : countStep ℝ a ≤ c) (hs : sumStep ℝ p a ≤ s) (hP : P ≤ p)
    (hc₁ : c ^ 14 ≤ P ^ 3) (hs₁ : s ^ 96 ≤ P) (hc₂ : c ^ 5 ≤ P) (hP₀ : 0 ≤ P) :
    falls ℝ p a := by
  have hcn := countStep_nonneg a
  have hsn := sumStep_one_le (a := a) hp
  have hsn₀ : 0 ≤ sumStep ℝ p a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact ((pow_le_pow_left₀ hcn hc 14).trans hc₁).trans (pow_le_pow_left₀ hP₀ hP 3)
  · exact ((pow_le_pow_left₀ hsn₀ hs 96).trans hs₁).trans hP
  · refine ((pow_le_pow_left₀ hcn hc 5).trans hc₂).trans (hP.trans ?_)
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hsn 5) (Nat.cast_nonneg p)

-- Outside the table, the ratio bounds at degree six or base 32 suffice.
private lemma falls_large_degree {p a : ℕ} (hp : 2 ≤ p) (ha : 6 ≤ a) : falls ℝ p a := by
  apply falls_of_bounds (c := 8 / 7) (s := 255 / 254) (P := 2) (by omega : 0 < p)
  · exact (countStep_le ha).trans_eq (by norm_num [countStep])
  · exact (sumStep_le (by decide : 0 < 2) hp ha).trans_eq (by norm_num [sumStep, geom])
  · exact_mod_cast hp
  all_goals norm_num

private lemma falls_large_base {p a : ℕ} (hp : 32 ≤ p) : falls ℝ p a := by
  apply falls_of_bounds (c := 2) (s := 33 / 32) (P := 32) (by omega : 0 < p)
  · exact (countStep_le (Nat.zero_le a)).trans_eq (by norm_num [countStep])
  · exact (sumStep_le (by decide : 0 < 32) hp (Nat.zero_le a)).trans_eq (by norm_num [sumStep, geom])
  · exact_mod_cast hp
  all_goals norm_num

private lemma step_rises {p a : ℕ} (hp : p.Prime) (ha : a < chosenExponent p) :
    rises ℝ p a := by
  have hap : a < 6 := ha.trans_le (exponent_le_six p)
  have hpp : p < 32 := by
    by_contra! h
    have := exponent_large_prime h
    omega
  have h := step_table ⟨p, hpp⟩ ⟨a, hap⟩ hp
  exact cast_rises (by simpa only [Fin.val_mk, if_pos ha] using h)

private lemma step_falls {p a : ℕ} (hp : p.Prime) (ha : chosenExponent p ≤ a) :
    falls ℝ p a := by
  by_cases hpp : 32 ≤ p
  · exact falls_large_base hpp
  by_cases hap : 6 ≤ a
  · exact falls_large_degree hp.two_le hap
  have h := step_table ⟨p, by omega⟩ ⟨a, by omega⟩ hp
  exact cast_falls (by simpa only [Fin.val_mk, if_neg (not_lt_of_ge ha)] using h)

private lemma witness_factorization : witness.factorization =
    Finsupp.single 2 6 + Finsupp.single 3 3 + Finsupp.single 5 2 + Finsupp.single 7 1 +
      Finsupp.single 11 1 + Finsupp.single 13 1 + Finsupp.single 17 1 +
      Finsupp.single 19 1 + Finsupp.single 23 1 := by
  rw [show witness = 2^6 * 3^3 * 5^2 * 7^1 * 11^1 * 13^1 * 17^1 * 19^1 * 23^1 by rfl]
  repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
  rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 7),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 11),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 13),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 17),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 19),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 23)]

private lemma witness_exponent (p : ℕ) : witness.factorization p = chosenExponent p := by
  rw [witness_factorization]
  simp only [Finsupp.add_apply, Finsupp.single_apply, chosenExponent, eq_comm]

private lemma geom_eq_sum (p a : ℕ) : geom p a = ∑ j ∈ Finset.range (a + 1), p ^ j := by
  induction a with
  | zero => simp [geom]
  | succ a ih =>
    rw [geom, ih, Finset.sum_range_succ' (fun j => p ^ j) (a + 1)]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, pow_zero]

private noncomputable def count (n : ℕ) : ℝ := ArithmeticFunction.sigma 0 n

private noncomputable def abundance (n : ℕ) : ℝ := (ArithmeticFunction.sigma 1 n : ℝ) / n

private lemma count_pos {n : ℕ} (hn : 0 < n) : 0 < count n := by
  unfold count
  exact_mod_cast (ArithmeticFunction.sigma_pos_iff.mpr hn : 0 < ArithmeticFunction.sigma 0 n)

private lemma count_mul {m n : ℕ} (h : m.Coprime n) : count (m * n) = count m * count n := by
  simp only [count, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]

private lemma abundance_mul {m n : ℕ} (h : m.Coprime n) :
    abundance (m * n) = abundance m * abundance n := by
  simp only [abundance, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h,
    Nat.cast_mul, mul_div_mul_comm]

private lemma count_succ {p a : ℕ} (hp : p.Prime) :
    count (p ^ (a + 1)) = count (p ^ a) * countStep ℝ a := by
  simp only [count, ArithmeticFunction.sigma_zero_apply_prime_pow hp, countStep, Nat.cast_add,
    Nat.cast_one]
  field_simp <;> ring

private lemma abundance_succ {p a : ℕ} (hp : p.Prime) :
    abundance (p ^ (a + 1)) = abundance (p ^ a) * sumStep ℝ p a := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hgR : 0 < (geom p a : ℝ) := by exact_mod_cast geom_pos p a
  simp only [abundance, ArithmeticFunction.sigma_one_apply_prime_pow hp, ← geom_eq_sum,
    Nat.cast_pow, sumStep]
  rw [geom, Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_succ]
  field_simp <;> ring

private noncomputable def superiorScore (n : ℕ) : ℝ := count n ^ 14 / (n : ℝ) ^ 3

private noncomputable def colossalScore (n : ℕ) : ℝ := abundance n ^ 96 / (n : ℝ)

private noncomputable def miserableScore (n : ℕ) : ℝ := (count n / abundance n) ^ 5 / (n : ℝ)

private lemma superiorScore_succ {p a : ℕ} (hp : p.Prime) :
    superiorScore (p ^ (a + 1)) =
      superiorScore (p ^ a) * (countStep ℝ a ^ 14 / (p : ℝ) ^ 3) := by
  simp only [superiorScore, count_succ hp, Nat.cast_pow, pow_succ (p : ℝ) a,
    mul_pow, mul_div_mul_comm]

private lemma colossalScore_succ {p a : ℕ} (hp : p.Prime) :
    colossalScore (p ^ (a + 1)) =
      colossalScore (p ^ a) * (sumStep ℝ p a ^ 96 / (p : ℝ)) := by
  simp only [colossalScore, abundance_succ hp, Nat.cast_pow, pow_succ (p : ℝ) a,
    mul_pow, mul_div_mul_comm]

private lemma miserableScore_succ {p a : ℕ} (hp : p.Prime) :
    miserableScore (p ^ (a + 1)) =
      miserableScore (p ^ a) * (countStep ℝ a ^ 5 / (sumStep ℝ p a ^ 5 * (p : ℝ))) := by
  simp only [miserableScore, count_succ hp, abundance_succ hp, Nat.cast_pow,
    pow_succ (p : ℝ) a, mul_div_mul_comm, mul_pow, div_pow, div_div]

private lemma superiorScore_nonneg (n : ℕ) : 0 ≤ superiorScore n := by
  unfold superiorScore count
  positivity

private lemma colossalScore_nonneg (n : ℕ) : 0 ≤ colossalScore n := by
  unfold colossalScore abundance
  positivity

private lemma miserableScore_nonneg (n : ℕ) : 0 ≤ miserableScore n := by
  unfold miserableScore count abundance
  positivity

private lemma factor_pos {p : ℕ} (hp : p.Prime) : 0 < (p : ℝ) := by
  exact_mod_cast hp.pos

private lemma sumStep_pos {p a : ℕ} (hp : p.Prime) : 0 < sumStep ℝ p a :=
  zero_lt_one.trans_le (sumStep_one_le hp.pos)

private lemma local_steps {p a : ℕ} (hp : p.Prime) :
    (a < chosenExponent p →
      superiorScore (p ^ a) ≤ superiorScore (p ^ (a + 1)) ∧
      colossalScore (p ^ a) ≤ colossalScore (p ^ (a + 1)) ∧
      miserableScore (p ^ a) ≤ miserableScore (p ^ (a + 1))) ∧
    (chosenExponent p ≤ a →
      superiorScore (p ^ (a + 1)) ≤ superiorScore (p ^ a) ∧
      colossalScore (p ^ (a + 1)) ≤ colossalScore (p ^ a) ∧
      miserableScore (p ^ (a + 1)) ≤ miserableScore (p ^ a)) := by
  have hpR := factor_pos hp
  have hsR : 0 < sumStep ℝ p a := sumStep_pos hp
  constructor
  · intro ha
    obtain ⟨h₁, h₂, h₃⟩ := step_rises hp ha
    rw [superiorScore_succ hp, colossalScore_succ hp, miserableScore_succ hp]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((one_le_div (by positivity)).2 h₁) (superiorScore_nonneg (p ^ a))
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((one_le_div hpR).2 h₂) (colossalScore_nonneg (p ^ a))
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((one_le_div (by positivity)).2 h₃) (miserableScore_nonneg (p ^ a))
  · intro ha
    obtain ⟨h₁, h₂, h₃⟩ := step_falls hp ha
    rw [superiorScore_succ hp, colossalScore_succ hp, miserableScore_succ hp]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).2 h₁) (superiorScore_nonneg (p ^ a))
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((div_le_one hpR).2 h₂) (colossalScore_nonneg (p ^ a))
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).2 h₃) (miserableScore_nonneg (p ^ a))

private lemma peak {f : ℕ → ℝ} {c : ℕ}
    (hu : ∀ j < c, f j ≤ f (j + 1)) (hd : ∀ j, c ≤ j → f (j + 1) ≤ f j) (a : ℕ) :
    f a ≤ f c := by
  by_cases h : a ≤ c
  · have aux : ∀ k ≤ c, f (c - k) ≤ f c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        exact (hu (c - (k + 1)) (by omega)).trans
          (by simpa only [show c - (k + 1) + 1 = c - k by omega] using ih (by omega))
    convert aux (c - a) (by omega) using 2 <;> omega
  · exact Nat.le_induction le_rfl (fun j hj ih => (hd j hj).trans ih) a (by omega)

private lemma local_max {p : ℕ} (hp : p.Prime) (a : ℕ) :
    superiorScore (p ^ a) ≤ superiorScore (p ^ chosenExponent p) ∧
    colossalScore (p ^ a) ≤ colossalScore (p ^ chosenExponent p) ∧
    miserableScore (p ^ a) ≤ miserableScore (p ^ chosenExponent p) := by
  refine ⟨?_, ?_, ?_⟩
  · exact peak (f := fun a => superiorScore (p ^ a))
      (fun j hj => ((local_steps hp).1 hj).1) (fun j hj => ((local_steps hp).2 hj).1) a
  · exact peak (f := fun a => colossalScore (p ^ a))
      (fun j hj => ((local_steps hp).1 hj).2.1) (fun j hj => ((local_steps hp).2 hj).2.1) a
  · exact peak (f := fun a => miserableScore (p ^ a))
      (fun j hj => ((local_steps hp).1 hj).2.2) (fun j hj => ((local_steps hp).2 hj).2.2) a

-- Extend both factorizations to the same prime set so that the local maxima multiply.
private lemma global_max (f : ℕ → ℝ) (h₁ : f 1 = 1) (h₀ : ∀ n, 0 ≤ f n)
    (hmul : ∀ x y : ℕ, x.Coprime y → f (x * y) = f x * f y)
    (hpeak : ∀ p : ℕ, p.Prime → ∀ a, f (p ^ a) ≤ f (p ^ chosenExponent p))
    {m : ℕ} (hm : m ≠ 0) : f m ≤ f witness := by
  let s := m.primeFactors ∪ witness.primeFactors
  have hexpand (x : ℕ) (hx : x ≠ 0) (hsub : x.primeFactors ⊆ s) :
      f x = ∏ p ∈ s, f (p ^ x.factorization p) := by
    rw [Nat.multiplicative_factorization f hmul h₁ hx,
      Nat.prod_factorization_eq_prod_primeFactors]
    apply Finset.prod_subset hsub
    intro p _ hp
    have hz : x.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp
    simp [hz, h₁]
  rw [hexpand m hm Finset.subset_union_left,
    hexpand witness (by decide) Finset.subset_union_right]
  apply Finset.prod_le_prod
  · intro p _
    exact h₀ _
  · intro p hp
    rw [witness_exponent]
    apply hpeak
    rcases Finset.mem_union.1 hp with hm | hw
    · exact Nat.prime_of_mem_primeFactors hm
    · exact Nat.prime_of_mem_primeFactors hw

private lemma superiorScore_max {m : ℕ} (hm : 0 < m) : superiorScore m ≤ superiorScore witness := by
  apply global_max _ (by simp [superiorScore, count]) superiorScore_nonneg _ _ hm.ne'
  · intro x y h
    simp only [superiorScore, count_mul h, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  · exact fun p hp a => (local_max hp a).1

private lemma colossalScore_max {m : ℕ} (hm : 0 < m) : colossalScore m ≤ colossalScore witness := by
  apply global_max _ (by simp [colossalScore, abundance]) colossalScore_nonneg _ _ hm.ne'
  · intro x y h
    simp only [colossalScore, abundance_mul h, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  · exact fun p hp a => (local_max hp a).2.1

private lemma miserableScore_max {m : ℕ} (hm : 0 < m) : miserableScore m ≤ miserableScore witness := by
  apply global_max _ (by simp [miserableScore, count, abundance]) miserableScore_nonneg _ _ hm.ne'
  · intro x y h
    simp only [miserableScore, count_mul h, abundance_mul h, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  · exact fun p hp a => (local_max hp a).2.2

private lemma divisorPowerSum_zero (n : ℕ) : divisorPowerSum n 0 = count n := by
  simp [divisorPowerSum, count, ArithmeticFunction.sigma_apply]

private lemma divisorPowerSum_one (n : ℕ) :
    divisorPowerSum n 1 = (ArithmeticFunction.sigma 1 n : ℝ) := by
  simp [divisorPowerSum, ArithmeticFunction.sigma_one_apply]

private lemma rpow_raise {x : ℝ} (hx : 0 ≤ x) (a b : ℕ) (hb : b ≠ 0) :
    (x ^ ((a : ℝ) / (b : ℝ))) ^ b = x ^ a := by
  rw [← Real.rpow_mul_natCast hx, div_mul_cancel₀ _ (by exact_mod_cast hb), Real.rpow_natCast]

private lemma superiorScore_rpow (n : ℕ) :
    (divisorPowerSum n 0 / (n : ℝ) ^ ((3 : ℝ) / 14)) ^ (14 : ℕ) = superiorScore n := by
  rw [divisorPowerSum_zero, div_pow, superiorScore]
  exact congrArg (fun d : ℝ => count n ^ 14 / d)
    (rpow_raise (Nat.cast_nonneg n) 3 14 (by decide))

private lemma colossalScore_rpow (n : ℕ) :
    (divisorPowerSum n 1 / (n : ℝ) ^ (1 + (1 : ℝ) / 96)) ^ (96 : ℕ) = colossalScore n := by
  rw [divisorPowerSum_one, show (1 : ℝ) + 1 / 96 = 97 / 96 by norm_num, div_pow]
  have h := rpow_raise (Nat.cast_nonneg (α := ℝ) n) 97 96 (by decide)
  norm_num only [Nat.cast_ofNat] at h
  rw [h, colossalScore, abundance, div_pow, div_div, pow_succ (n : ℝ) 96]

private noncomputable def meanObjective (n : ℕ) : ℝ :=
  divisorPowerSum n 1 / ((n : ℝ) ^ (1 - (1 : ℝ) / 5) * divisorPowerSum n 0)

private lemma meanObjective_pos {n : ℕ} (hn : 0 < n) : 0 < meanObjective n := by
  have hs : 0 < (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast (ArithmeticFunction.sigma_pos_iff.mpr hn : 0 < ArithmeticFunction.sigma 1 n)
  have ht := count_pos hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [meanObjective, divisorPowerSum_one, divisorPowerSum_zero]
  positivity

private lemma miserableScore_rpow {n : ℕ} (hn : 0 < n) :
    (meanObjective n)⁻¹ ^ (5 : ℕ) = miserableScore n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast (ArithmeticFunction.sigma_pos_iff.mpr hn : 0 < ArithmeticFunction.sigma 1 n)
  have h := rpow_raise hnR.le 4 5 (by decide)
  norm_num only [Nat.cast_ofNat] at h
  rw [meanObjective, divisorPowerSum_one, divisorPowerSum_zero,
    show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, inv_div, div_pow, mul_pow, h,
    miserableScore, abundance, div_div_eq_mul_div, div_pow, mul_pow, div_div]
  field_simp

private lemma superior_witness : Superior witness := by
  refine ⟨by decide, (3 : ℝ) / 14, by norm_num, ?_⟩
  intro m hm
  have h := superiorScore_max (show 0 < m by omega)
  rw [← superiorScore_rpow m, ← superiorScore_rpow witness] at h
  apply le_of_pow_le_pow_left₀ (by decide : (14 : ℕ) ≠ 0) _ h
  rw [divisorPowerSum_zero]
  exact div_nonneg (count_pos (by decide : 0 < witness)).le
    (Real.rpow_nonneg (Nat.cast_nonneg witness) _)

private lemma colossal_witness : Colossal witness := by
  refine ⟨by decide, (1 : ℝ) / 96, by norm_num, ?_⟩
  intro m hm
  have h := colossalScore_max (show 0 < m by omega)
  rw [← colossalScore_rpow m, ← colossalScore_rpow witness] at h
  apply le_of_pow_le_pow_left₀ (by decide : (96 : ℕ) ≠ 0) _ h
  rw [divisorPowerSum_one]
  exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg witness) _)

private lemma miserable_witness : Miserable witness := by
  have hw : 0 < witness := by decide
  refine ⟨hw, (1 : ℝ) / 5, by norm_num, ?_⟩
  intro m hm
  change meanObjective witness ≤ meanObjective m
  have h := miserableScore_max hm
  rw [← miserableScore_rpow hm, ← miserableScore_rpow hw] at h
  exact (inv_le_inv₀ (meanObjective_pos hm) (meanObjective_pos hw)).1
    (le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (by positivity [meanObjective_pos hw]) h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328549.main) := by
  intro h
  have hw := (h witness).mp (Or.inr ⟨superior_witness, colossal_witness, deep_witness,
    miserable_witness⟩)
  exact (by decide : witness ∉ ([1, 2, 6, 12, 60, 120, 360, 2520, 5040, 55440, 720720, 1441440] : List ℕ)) hw
