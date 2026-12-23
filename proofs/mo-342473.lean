import OMAStatements.S_mo_342473
import Mathlib
-- Credit: @pankajarm
-- Proof: elementary Hardy-Ramanujan style counting. Integers with d(y) = v <= B have at most B prime
-- factors and number O(x (loglog x)^B / log x) (Chebyshev bound plus a dyadic bound on the sum of
-- prime reciprocals), while squarefree integers with few prime factors take only O(loglog x)
-- divisor-count values 2^k and number at least x/8, so some value 2^k is more frequent.

namespace OMA.X183W3c

open Finset Real

lemma pi_bound (t : ℕ) (ht : 2 ≤ t) : (Nat.primeCounting t : ℝ) ≤ 5 * t / Real.log t := by
  have ht' : (1 : ℝ) < t := by exact_mod_cast ht
  have h := Chebyshev.pi_le_log4_mul_div ht'
  rw [Nat.floor_natCast] at h
  have hlogt : 0 < Real.log t := Real.log_pos ht'
  have hsq : Real.log √(t : ℝ) = Real.log t / 2 := by
    rw [Real.log_sqrt (by positivity)]
  rw [hsq] at h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4] at h
  have hl2 := Real.log_two_lt_d9
  have hsqrt_pos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hss : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt (by positivity)
  have hlog_le : Real.log t ≤ 2 * √(t : ℝ) := by
    have := Real.log_le_sub_one_of_pos hsqrt_pos
    have e : Real.log t = 2 * Real.log √(t : ℝ) := by
      rw [Real.log_sqrt (by positivity)]; ring
    linarith
  have hs : √(t : ℝ) ≤ 2 * t / Real.log t := by
    rw [le_div_iff₀ hlogt]; nlinarith
  have e1 : 2 * Real.log 2 * (t : ℝ) / (Real.log t / 2) = 4 * Real.log 2 * t / Real.log t := by
    field_simp; ring
  rw [e1] at h
  have e2 : 5 * (t : ℝ) / Real.log t = 4 * Real.log 2 * t / Real.log t + 2 * t / Real.log t +
      (3 - 4 * Real.log 2) * t / Real.log t := by
    field_simp; ring
  have e3 : 0 ≤ (3 - 4 * Real.log 2) * t / Real.log t := by
    apply div_nonneg _ hlogt.le
    apply mul_nonneg _ (by positivity)
    linarith
  linarith

/-- Sum of reciprocals of primes up to `n`. -/
noncomputable def recipSum (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p

lemma recipSum_nonneg (n : ℕ) : 0 ≤ recipSum n := by
  unfold recipSum; positivity

lemma recipSum_le (n : ℕ) : recipSum n ≤ 15 * (1 + Real.log (Nat.log 2 n + 1)) := by
  unfold recipSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := Nat.primesLE n) (t := range (Nat.log 2 n + 1))
    (g := fun p => Nat.log 2 p)]
  swap
  · intro p hp
    simp only [mem_range]
    have := (Nat.mem_primesLE.mp hp).1
    have := Nat.log_mono_right (b := 2) this
    omega
  have hblock : ∀ k ∈ range (Nat.log 2 n + 1),
      ∑ p ∈ (Nat.primesLE n).filter (fun p => Nat.log 2 p = k), (1 : ℝ) / p ≤ 15 / (k + 1) := by
    intro k _
    have hcard : ((Nat.primesLE n).filter (fun p => Nat.log 2 p = k)).card ≤
        Nat.primeCounting (2 ^ (k + 1)) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply card_le_card
      intro p hp
      simp only [mem_filter, Nat.mem_primesLE] at hp ⊢
      refine ⟨?_, hp.1.2⟩
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p
      rw [hp.2] at this; omega
    have hterm : ∀ p ∈ (Nat.primesLE n).filter (fun p => Nat.log 2 p = k),
        (1 : ℝ) / p ≤ 1 / 2 ^ k := by
      intro p hp
      simp only [mem_filter, Nat.mem_primesLE] at hp
      have h1 : 2 ^ k ≤ p := by
        have := Nat.pow_log_le_self 2 hp.1.2.ne_zero
        rw [hp.2] at this; exact this
      have h1' : (2 : ℝ) ^ k ≤ p := by exact_mod_cast h1
      exact one_div_le_one_div_of_le (by positivity) h1'
    have hpi := pi_bound (2 ^ (k + 1)) (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
    calc ∑ p ∈ (Nat.primesLE n).filter (fun p => Nat.log 2 p = k), (1 : ℝ) / p
        ≤ ∑ p ∈ (Nat.primesLE n).filter (fun p => Nat.log 2 p = k), (1 : ℝ) / 2 ^ k :=
          sum_le_sum hterm
      _ = ((Nat.primesLE n).filter (fun p => Nat.log 2 p = k)).card * (1 / 2 ^ k) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Nat.primeCounting (2 ^ (k + 1)) : ℝ) * (1 / 2 ^ k) := by
          gcongr
      _ ≤ 5 * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ) * (1 / 2 ^ k) := by
          gcongr
      _ = 10 / ((k + 1) * Real.log 2) := by
          push_cast
          rw [Real.log_pow]
          field_simp
          push_cast
          ring
      _ ≤ 15 / (k + 1) := by
          have := Real.log_two_gt_d9
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  calc ∑ k ∈ range (Nat.log 2 n + 1),
        ∑ p ∈ (Nat.primesLE n).filter (fun p => Nat.log 2 p = k), (1 : ℝ) / p
      ≤ ∑ k ∈ range (Nat.log 2 n + 1), (15 : ℝ) / (k + 1) := sum_le_sum hblock
    _ = 15 * ((harmonic (Nat.log 2 n + 1) : ℚ) : ℝ) := by
        rw [harmonic]; push_cast; rw [mul_sum]
        apply sum_congr rfl; intro k _; ring
    _ ≤ 15 * (1 + Real.log (Nat.log 2 n + 1)) := by
        have := harmonic_le_one_add_log (Nat.log 2 n + 1)
        push_cast at this
        linarith


open ArithmeticFunction

/-- Integers in `[1, x]` with at most `j` prime factors counted with multiplicity. -/
def omSet (x j : ℕ) : Finset ℕ := (Icc 1 x).filter (fun m => cardFactors m ≤ j)

lemma recip_omSet (x : ℕ) : ∀ j : ℕ, ∑ m ∈ omSet x j, (1 : ℝ) / m ≤ (1 + recipSum x) ^ j := by
  have hP := recipSum_nonneg x
  intro j
  induction j with
  | zero =>
    simp only [pow_zero]
    calc ∑ m ∈ omSet x 0, (1 : ℝ) / m ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / m := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm
            simp only [omSet, mem_filter, mem_Icc, Nat.le_zero] at hm
            rw [cardFactors_eq_zero_iff_eq_zero_or_one] at hm
            simp only [mem_singleton]; omega
          · intros; positivity
      _ = 1 := by simp
  | succ j ih =>
    have hS : 0 ≤ ∑ m ∈ omSet x j, (1 : ℝ) / m := by positivity
    rw [← sum_filter_add_sum_filter_not (omSet x (j + 1)) (fun m => m = 1)]
    have h1 : ∑ m ∈ (omSet x (j + 1)).filter (fun m => m = 1), (1 : ℝ) / m ≤ 1 := by
      calc ∑ m ∈ (omSet x (j + 1)).filter (fun m => m = 1), (1 : ℝ) / m
          ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / m := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro m hm; simp only [mem_filter] at hm; simp [hm.2]
            · intros; positivity
        _ = 1 := by simp
    set s2 := (omSet x (j + 1)).filter (fun m => ¬ m = 1)
    have hinj : Set.InjOn (fun m : ℕ => (m.minFac, m / m.minFac)) s2 := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      calc a = a.minFac * (a / a.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd a)).symm
        _ = b.minFac * (b / b.minFac) := by rw [hab.2, hab.1]
        _ = b := Nat.mul_div_cancel' (Nat.minFac_dvd b)
    have hsub : s2.image (fun m : ℕ => (m.minFac, m / m.minFac)) ⊆
        Nat.primesLE x ×ˢ omSet x j := by
      intro z hz
      simp only [mem_image] at hz
      obtain ⟨m, hm, rfl⟩ := hz
      simp only [s2, omSet, mem_filter, mem_Icc] at hm
      have hp := Nat.minFac_prime hm.2
      have hmf := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have hq0 : m / m.minFac ≠ 0 := by
        intro h0; rw [h0] at hmf; omega
      have hcf := cardFactors_mul hp.ne_zero hq0
      rw [hmf, cardFactors_apply_prime hp] at hcf
      simp only [mem_product, Nat.mem_primesLE, omSet, mem_filter, mem_Icc]
      refine ⟨⟨le_trans (Nat.minFac_le (by omega)) hm.1.1.2, hp⟩, ⟨⟨Nat.pos_of_ne_zero hq0,
        le_trans (Nat.div_le_self _ _) hm.1.1.2⟩, by omega⟩⟩
    have h2 : ∑ m ∈ s2, (1 : ℝ) / m ≤ recipSum x * ∑ m ∈ omSet x j, (1 : ℝ) / m := by
      calc ∑ m ∈ s2, (1 : ℝ) / m
          = ∑ m ∈ s2, (fun z : ℕ × ℕ => (1 : ℝ) / z.1 * (1 / z.2))
              (m.minFac, m / m.minFac) := by
            apply sum_congr rfl
            intro m hm
            simp only
            have hmf := Nat.mul_div_cancel' (Nat.minFac_dvd m)
            conv_lhs => rw [← hmf]
            push_cast
            rw [one_div_mul_one_div]
        _ = ∑ z ∈ s2.image (fun m : ℕ => (m.minFac, m / m.minFac)), (1 : ℝ) / z.1 * (1 / z.2) := by
            rw [sum_image hinj]
        _ ≤ ∑ z ∈ Nat.primesLE x ×ˢ omSet x j, (1 : ℝ) / z.1 * (1 / z.2) := by
            apply sum_le_sum_of_subset_of_nonneg hsub
            intros; positivity
        _ = recipSum x * ∑ m ∈ omSet x j, (1 : ℝ) / m := by
            rw [sum_product, recipSum, sum_mul]
            apply sum_congr rfl; intro p _; rw [mul_sum]
    calc _ ≤ 1 + recipSum x * ∑ m ∈ omSet x j, (1 : ℝ) / m := by linarith
      _ ≤ (1 + recipSum x) ^ j + recipSum x * (1 + recipSum x) ^ j := by
          have : (1 : ℝ) ≤ (1 + recipSum x) ^ j := one_le_pow₀ (by linarith)
          nlinarith
      _ = (1 + recipSum x) ^ (j + 1) := by ring


/-- Primes `p` with `p * m ≤ x < p ^ (2K)`. -/
def bigPrimes (x K m : ℕ) : Finset ℕ :=
  (Nat.primesLE x).filter (fun p => p * m ≤ x ∧ x < p ^ (2 * K))

lemma bigPrimes_card (x K m : ℕ) (hm : 1 ≤ m) (hx : 2 ≤ x) :
    ((bigPrimes x K m).card : ℝ) ≤ 10 * K * x / (m * Real.log x) := by
  have hlogx : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  by_cases hne : (bigPrimes x K m).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp only [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨p0, hp0⟩ := hne
  simp only [bigPrimes, mem_filter, Nat.mem_primesLE] at hp0
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hp0; simp at hp0; omega
    · exact h
  set t := x / m with ht
  have hp0t : p0 ≤ t := (Nat.le_div_iff_mul_le hm).mpr hp0.2.1
  have ht2 : 2 ≤ t := le_trans hp0.1.2.two_le hp0t
  have hsub : bigPrimes x K m ⊆ Nat.primesLE t := by
    intro p hp
    simp only [bigPrimes, mem_filter, Nat.mem_primesLE] at hp ⊢
    exact ⟨(Nat.le_div_iff_mul_le hm).mpr hp.2.1, hp.1.2⟩
  have hc : ((bigPrimes x K m).card : ℝ) ≤ Nat.primeCounting t := by
    rw [← Nat.primesLE_card_eq_primeCounting]; exact_mod_cast card_le_card hsub
  have hpi := pi_bound t ht2
  have hlogp : Real.log x < 2 * K * Real.log p0 := by
    have h1 : (x : ℝ) < (p0 : ℝ) ^ (2 * K) := by exact_mod_cast hp0.2.2
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  have hlogt : Real.log p0 ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast hp0.1.2.pos) (by exact_mod_cast hp0t)
  have htx : (t : ℝ) ≤ x / m := Nat.cast_div_le
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : 0 < Real.log t := by linarith [Real.log_pos (by exact_mod_cast hp0.1.2.one_lt : (1:ℝ) < p0)]
  have key : 5 * (t : ℝ) / Real.log t ≤ 10 * K * x / (m * Real.log x) := by
    rw [div_le_div_iff₀ hlt (by positivity)]
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h3 : (t : ℝ) * m ≤ x := by rw [le_div_iff₀ hm'] at htx; exact htx
    have h4 : Real.log x ≤ 2 * K * Real.log t := by nlinarith
    have ht0 : (0 : ℝ) ≤ t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 ht0, mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 10 * K * Real.log t)]
  linarith


/-- Largest prime factor. -/
def gpf (y : ℕ) : ℕ := y.primeFactors.sup id

lemma gpf_mem (y : ℕ) (hy : 2 ≤ y) : gpf y ∈ y.primeFactors := by
  have hne : y.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ hne id
  unfold gpf; rw [he]; exact hi

lemma le_gpf_pow (y : ℕ) (hy : 2 ≤ y) : y ≤ gpf y ^ cardFactors y := by
  rw [cardFactors_apply]
  conv_lhs => rw [← Nat.prod_primeFactorsList (by omega : y ≠ 0)]
  apply List.prod_le_pow_card
  intro q hq
  have : q ∈ y.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq, by omega⟩
  exact Finset.le_sup (f := id) this

lemma omCount (x K : ℕ) (hK : 1 ≤ K) (hx : 2 ≤ x) :
    ((omSet x K).card : ℝ) ≤ √(x : ℝ) + 10 * K * x / Real.log x * (1 + recipSum x) ^ (K - 1) := by
  have hlogx : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  rw [← card_filter_add_card_filter_not (fun y => y ≤ Nat.sqrt x)]
  have hsmall : (((omSet x K).filter (fun y => y ≤ Nat.sqrt x)).card : ℝ) ≤ √(x : ℝ) := by
    have h1 : ((omSet x K).filter (fun y => y ≤ Nat.sqrt x)).card ≤ Nat.sqrt x := by
      calc _ ≤ (Icc 1 (Nat.sqrt x)).card := by
            apply card_le_card
            intro y hy
            simp only [omSet, mem_filter, mem_Icc] at hy ⊢
            omega
        _ = Nat.sqrt x := by simp
    calc _ ≤ (Nat.sqrt x : ℝ) := by exact_mod_cast h1
      _ ≤ √(x : ℝ) := Real.nat_sqrt_le_real_sqrt
  set s3 := (omSet x K).filter (fun y => ¬ y ≤ Nat.sqrt x)
  have hinj : Set.InjOn (fun y : ℕ => (gpf y, y / gpf y)) s3 := by
    intro a ha b hb hab
    simp only [s3, omSet, mem_filter, mem_Icc, coe_filter, Set.mem_ofPred_eq] at ha hb
    have hs : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
    have da := Nat.dvd_of_mem_primeFactors (gpf_mem a (by omega))
    have db := Nat.dvd_of_mem_primeFactors (gpf_mem b (by omega))
    simp only [Prod.mk.injEq] at hab
    calc a = gpf a * (a / gpf a) := (Nat.mul_div_cancel' da).symm
      _ = gpf b * (b / gpf b) := by rw [hab.2, hab.1]
      _ = b := Nat.mul_div_cancel' db
  set T := (omSet x (K - 1)).biUnion (fun m => (bigPrimes x K m).image (fun p => (p, m)))
  have hsub : s3.image (fun y : ℕ => (gpf y, y / gpf y)) ⊆ T := by
    intro z hz
    simp only [mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    simp only [s3, omSet, mem_filter, mem_Icc] at hy
    have hs : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
    have hy2 : 2 ≤ y := by omega
    have hpm := gpf_mem y hy2
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hd := Nat.dvd_of_mem_primeFactors hpm
    have hmf := Nat.mul_div_cancel' hd
    have hq0 : y / gpf y ≠ 0 := by intro h0; rw [h0] at hmf; omega
    have hcf := cardFactors_mul hp.ne_zero hq0
    rw [hmf, cardFactors_apply_prime hp] at hcf
    have hle := le_gpf_pow y hy2
    have hpow : gpf y ^ cardFactors y ≤ gpf y ^ K := Nat.pow_le_pow_right hp.pos hy.1.2
    have hxy : x < y ^ 2 := Nat.sqrt_lt'.mp (by omega)
    have hx2 : x < gpf y ^ (2 * K) := by
      calc x < y ^ 2 := hxy
        _ ≤ (gpf y ^ K) ^ 2 := Nat.pow_le_pow_left (le_trans hle hpow) 2
        _ = gpf y ^ (2 * K) := by rw [← pow_mul, mul_comm]
    simp only [T, mem_biUnion, mem_image, omSet, mem_filter, mem_Icc, bigPrimes, Nat.mem_primesLE]
    refine ⟨y / gpf y, ⟨⟨Nat.pos_of_ne_zero hq0, le_trans (Nat.div_le_self _ _) hy.1.1.2⟩, by omega⟩,
      gpf y, ⟨⟨le_trans (Nat.le_of_dvd (by omega) hd) hy.1.1.2, hp⟩, by rw [hmf]; exact hy.1.1.2, hx2⟩,
      rfl⟩
  have hbig : (s3.card : ℝ) ≤ 10 * K * x / Real.log x * (1 + recipSum x) ^ (K - 1) := by
    have c1 : s3.card ≤ T.card := by
      rw [← card_image_of_injOn hinj]; exact card_le_card hsub
    have c2 : T.card ≤ ∑ m ∈ omSet x (K - 1), (bigPrimes x K m).card := by
      calc T.card ≤ ∑ m ∈ omSet x (K - 1), ((bigPrimes x K m).image (fun p => (p, m))).card :=
            card_biUnion_le
        _ ≤ ∑ m ∈ omSet x (K - 1), (bigPrimes x K m).card := sum_le_sum (fun _ _ => card_image_le)
    calc (s3.card : ℝ) ≤ ∑ m ∈ omSet x (K - 1), ((bigPrimes x K m).card : ℝ) := by
          exact_mod_cast c1.trans c2
      _ ≤ ∑ m ∈ omSet x (K - 1), 10 * K * x / Real.log x * (1 / m) := by
          apply sum_le_sum
          intro m hm
          simp only [omSet, mem_filter, mem_Icc] at hm
          have := bigPrimes_card x K m hm.1.1 hx
          calc _ ≤ _ := this
            _ = _ := by field_simp
      _ = 10 * K * x / Real.log x * ∑ m ∈ omSet x (K - 1), (1 : ℝ) / m := by rw [mul_sum]
      _ ≤ 10 * K * x / Real.log x * (1 + recipSum x) ^ (K - 1) := by
          gcongr; exact recip_omSet x (K - 1)
  push_cast
  linarith


lemma Icc_one_eq_Ioc (x : ℕ) : Icc 1 x = Ioc 0 x := by
  ext y; simp only [mem_Icc, mem_Ioc]; omega

lemma omega_markov (x L : ℕ) :
    (((Icc 1 x).filter (fun y => L < y.primeFactors.card)).card : ℝ) * (L + 1) ≤
      x * recipSum x := by
  have hsum : ∑ y ∈ Icc 1 x, (y.primeFactors.card : ℝ) =
      ∑ p ∈ Nat.primesLE x, (((Icc 1 x).filter (fun y => p ∣ y)).card : ℝ) := by
    have h1 : ∀ y ∈ Icc 1 x, (y.primeFactors.card : ℝ) =
        ∑ p ∈ Nat.primesLE x, (if p ∣ y then (1 : ℝ) else 0) := by
      intro y hy
      simp only [mem_Icc] at hy
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext p
      simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨hp, hd, _⟩; exact ⟨⟨le_trans (Nat.le_of_dvd (by omega) hd) hy.2, hp⟩, hd⟩
      · rintro ⟨⟨_, hp⟩, hd⟩; exact ⟨hp, hd, by omega⟩
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hdiv : ∀ p ∈ Nat.primesLE x, (((Icc 1 x).filter (fun y => p ∣ y)).card : ℝ) ≤ x * (1 / p) := by
    intro p _
    rw [Icc_one_eq_Ioc, Nat.Ioc_filter_dvd_card_eq_div]
    calc ((x / p : ℕ) : ℝ) ≤ (x : ℝ) / p := Nat.cast_div_le
      _ = x * (1 / p) := by ring
  calc (((Icc 1 x).filter (fun y => L < y.primeFactors.card)).card : ℝ) * (L + 1)
      = ∑ y ∈ (Icc 1 x).filter (fun y => L < y.primeFactors.card), ((L : ℝ) + 1) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ (Icc 1 x).filter (fun y => L < y.primeFactors.card), (y.primeFactors.card : ℝ) := by
        apply sum_le_sum
        intro y hy
        simp only [mem_filter] at hy
        have : L + 1 ≤ y.primeFactors.card := hy.2
        exact_mod_cast this
    _ ≤ ∑ y ∈ Icc 1 x, (y.primeFactors.card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Nat.primesLE x, (x : ℝ) * (1 / p) := by rw [hsum]; exact sum_le_sum hdiv
    _ = x * recipSum x := by rw [recipSum, mul_sum]

lemma tele (N : ℕ) : ∑ n ∈ Icc 3 (N + 2), (1 / ((n : ℝ) - 1) - 1 / n) = 1 / 2 - 1 / (N + 2) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show N + 1 + 2 = (N + 2) + 1 by ring, sum_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : ((N : ℝ) + 2 + 1 - 1) = N + 2 := by ring
    rw [h1]
    ring

lemma sum_inv_sq_primes (x : ℕ) : ∑ p ∈ Nat.primesLE x, (1 : ℝ) / (p * p) ≤ 3 / 4 := by
  rw [← sum_filter_add_sum_filter_not (Nat.primesLE x) (fun p => p = 2)]
  have h1 : ∑ p ∈ (Nat.primesLE x).filter (fun p => p = 2), (1 : ℝ) / (p * p) ≤ 1 / 4 := by
    calc _ ≤ ∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p * p) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp; simp only [mem_filter] at hp; simp [hp.2]
          · intros; positivity
      _ = 1 / 4 := by norm_num
  have h2 : ∑ p ∈ (Nat.primesLE x).filter (fun p => ¬ p = 2), (1 : ℝ) / (p * p) ≤ 1 / 2 := by
    calc _ ≤ ∑ p ∈ (Nat.primesLE x).filter (fun p => ¬ p = 2), (1 / ((p : ℝ) - 1) - 1 / p) := by
          apply sum_le_sum
          intro p hp
          simp only [mem_filter, Nat.mem_primesLE] at hp
          have h3 : 3 ≤ p := by have := hp.1.2.two_le; omega
          have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
          rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity)
            (by nlinarith)]
          nlinarith
      _ ≤ ∑ n ∈ Icc 3 (x + 2), (1 / ((n : ℝ) - 1) - 1 / n) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [mem_filter, Nat.mem_primesLE] at hp
            simp only [mem_Icc]
            have := hp.1.2.two_le; omega
          · intro n hn _
            simp only [mem_Icc] at hn
            have h3' : (3 : ℝ) ≤ n := by exact_mod_cast hn.1
            rw [sub_nonneg]
            apply one_div_le_one_div_of_le (by linarith) (by linarith)
      _ = 1 / 2 - 1 / (x + 2) := by rw [tele]
      _ ≤ 1 / 2 := by have : (0 : ℝ) ≤ 1 / (x + 2) := by positivity
                      linarith
  linarith

lemma nonsqf_card (x : ℕ) :
    (((Icc 1 x).filter (fun y => ¬ Squarefree y)).card : ℝ) ≤ 3 / 4 * x := by
  have hsub : (Icc 1 x).filter (fun y => ¬ Squarefree y) ⊆
      (Nat.primesLE x).biUnion (fun p => (Icc 1 x).filter (fun y => p * p ∣ y)) := by
    intro y hy
    simp only [mem_filter, mem_Icc] at hy
    rw [Nat.squarefree_iff_prime_squarefree] at hy
    push Not at hy
    obtain ⟨p, hp, hd⟩ := hy.2
    simp only [mem_biUnion, mem_filter, mem_Icc, Nat.mem_primesLE]
    have : p ≤ y := Nat.le_of_dvd (by omega) (Nat.dvd_trans (Nat.dvd_mul_right p p) hd)
    exact ⟨p, ⟨by omega, hp⟩, ⟨hy.1, hd⟩⟩
  have hc := card_le_card hsub
  have hc2 := card_biUnion_le (s := Nat.primesLE x) (t := fun p => (Icc 1 x).filter (fun y => p * p ∣ y))
  calc (((Icc 1 x).filter (fun y => ¬ Squarefree y)).card : ℝ)
      ≤ ∑ p ∈ Nat.primesLE x, (((Icc 1 x).filter (fun y => p * p ∣ y)).card : ℝ) := by
        exact_mod_cast hc.trans hc2
    _ ≤ ∑ p ∈ Nat.primesLE x, (x : ℝ) * (1 / (p * p)) := by
        apply sum_le_sum
        intro p _
        rw [Icc_one_eq_Ioc, Nat.Ioc_filter_dvd_card_eq_div]
        calc ((x / (p * p) : ℕ) : ℝ) ≤ (x : ℝ) / ((p * p : ℕ) : ℝ) := Nat.cast_div_le
          _ = x * (1 / (p * p)) := by push_cast; ring
    _ = x * ∑ p ∈ Nat.primesLE x, (1 : ℝ) / (p * p) := by rw [mul_sum]
    _ ≤ x * (3 / 4) := by gcongr; exact sum_inv_sq_primes x
    _ = 3 / 4 * x := by ring

lemma d_sqf (y : ℕ) (hy : y ≠ 0) (hs : Squarefree y) :
    y.divisors.card = 2 ^ y.primeFactors.card := by
  rw [Nat.card_divisors hy, ← prod_const]
  apply prod_congr rfl
  intro p hp
  have h1 := (Nat.squarefree_iff_factorization_le_one hy).mp hs p
  have h2 : 0 < y.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hy (Nat.dvd_of_mem_primeFactors hp)
  omega

lemma sum_le_prod_succ (s : Finset ℕ) (a : ℕ → ℕ) : ∑ i ∈ s, a i ≤ ∏ i ∈ s, (a i + 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have : 1 ≤ ∏ i ∈ s, (a i + 1) := Finset.one_le_prod' (fun _ _ => by omega)
    nlinarith

lemma om_le_d (y : ℕ) (hy : y ≠ 0) : cardFactors y ≤ y.divisors.card := by
  rw [cardFactors_eq_sum_factorization, Nat.card_divisors hy, Finsupp.sum, Nat.support_factorization]
  exact sum_le_prod_succ _ _


lemma asymp (c : ℝ) (n : ℕ) : ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    c * (16 + 15 * Real.log (Nat.log 2 x + 1)) ^ n < Real.log x := by
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  have hpos : (0 : ℝ) < 1 / (|c| * 61 ^ n + 1) := by positivity
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hpos))
  set U' := max U 3
  refine ⟨⌈Real.exp U'⌉₊ + 1, fun x hx => ?_⟩
  have hxe : Real.exp U' ≤ x := by
    have := Nat.le_ceil (Real.exp U')
    have h2 : ((⌈Real.exp U'⌉₊ : ℕ) : ℝ) ≤ x := by exact_mod_cast (by omega : ⌈Real.exp U'⌉₊ ≤ x)
    linarith
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hu : U' ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  set u := Real.log x
  have hu3 : 3 ≤ u := le_trans (le_max_right _ _) hu
  have huU : U ≤ u := le_trans (le_max_left _ _) hu
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hlogu : 1 ≤ Real.log u := by
    have := Real.log_le_log (by norm_num) hu3; linarith
  have hnl : (Nat.log 2 x : ℝ) ≤ 2 * u := by
    have h1 := Real.natLog_le_logb x 2
    have h2 : Real.logb 2 x = u / Real.log 2 := rfl
    have h3 := Real.log_two_gt_d9
    push_cast at h1
    rw [h2] at h1
    have : u / Real.log 2 ≤ 2 * u := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hinner : 0 ≤ 16 + 15 * Real.log (Nat.log 2 x + 1) := by
    have : 0 ≤ Real.log ((Nat.log 2 x : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (Nat.log 2 x) : (0:ℝ) ≤ _)])
    linarith
  have hb : 16 + 15 * Real.log (Nat.log 2 x + 1) ≤ 61 * Real.log u := by
    have h1 : Real.log ((Nat.log 2 x : ℝ) + 1) ≤ Real.log (3 * u) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h4 : Real.log 3 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h5]; nlinarith
    nlinarith
  have hpow : (16 + 15 * Real.log (Nat.log 2 x + 1)) ^ n ≤ 61 ^ n * Real.log u ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hinner hb n
  have hU' := hU u huU
  simp only [one_mul, add_zero] at hU'
  have hu0 : 0 < u := by linarith
  have hA : (0 : ℝ) < |c| * 61 ^ n + 1 := by positivity
  have hU2 := (lt_div_iff₀ hA).mp hU'
  rw [div_mul_eq_mul_div, div_lt_one hu0] at hU2
  have hlp : 0 ≤ Real.log u ^ n := pow_nonneg (by linarith) n
  calc c * (16 + 15 * Real.log (Nat.log 2 x + 1)) ^ n
      ≤ |c| * (16 + 15 * Real.log (Nat.log 2 x + 1)) ^ n := by
        gcongr; exact le_abs_self c
    _ ≤ |c| * (61 ^ n * Real.log u ^ n) := by gcongr
    _ ≤ (|c| * 61 ^ n + 1) * Real.log u ^ n := by nlinarith [abs_nonneg c]
    _ = Real.log u ^ n * (|c| * 61 ^ n + 1) := by ring
    _ < u := by linarith


open OMA.S_mo_342473 in
theorem modeDiverges :
    ∀ B : ℕ, ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ m : ℕ, IsMostFrequent x m → B < m := by
  intro B
  obtain ⟨X, hX⟩ := asymp (128 + 640 * ((B + 1 : ℕ) : ℝ)) (B + 1)
  refine ⟨max X 2, fun x hx m hm => ?_⟩
  by_contra hmB
  push Not at hmB
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hXx := hX x (le_trans (le_max_left _ _) hx)
  set K := B + 1 with hK
  set P := recipSum x with hP
  have hP0 : 0 ≤ P := recipSum_nonneg x
  have hlogx : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx2)
  have hx0 : (0 : ℝ) < x := by positivity
  -- upper bound on the frequency of m
  have hup : (tally x m : ℝ) ≤ √(x : ℝ) + 10 * K * x / Real.log x * (1 + P) ^ (K - 1) := by
    have h1 : tally x m ≤ (omSet x K).card := by
      apply card_le_card
      intro y hy
      simp only [mem_filter, mem_Icc] at hy
      have hdm : y.divisors.card = m := hy.2
      simp only [omSet, mem_filter, mem_Icc]
      refine ⟨hy.1, ?_⟩
      have := om_le_d y (by omega)
      omega
    have h2 := omCount x K (by omega) hx2
    calc (tally x m : ℝ) ≤ (omSet x K).card := by exact_mod_cast h1
      _ ≤ _ := h2
  -- lower bound
  set L := ⌈8 * P⌉₊ with hL
  have hL1 : 8 * P ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) < 8 * P + 1 := Nat.ceil_lt_add_one (by positivity)
  set S := (Icc 1 x).filter (fun y => Squarefree y ∧ y.primeFactors.card ≤ L)
  have hcover : x ≤ S.card + ((Icc 1 x).filter (fun y => ¬ Squarefree y)).card +
      ((Icc 1 x).filter (fun y => L < y.primeFactors.card)).card := by
    have hsub : Icc 1 x ⊆ S ∪ (Icc 1 x).filter (fun y => ¬ Squarefree y) ∪
        (Icc 1 x).filter (fun y => L < y.primeFactors.card) := by
      intro y hy
      simp only [S, mem_union, mem_filter]
      by_cases h1 : Squarefree y
      · by_cases h2 : y.primeFactors.card ≤ L
        · left; left; exact ⟨hy, h1, h2⟩
        · right; exact ⟨hy, by omega⟩
      · left; right; exact ⟨hy, h1⟩
    have := card_le_card hsub
    have h3 := card_union_le (S ∪ (Icc 1 x).filter (fun y => ¬ Squarefree y))
      ((Icc 1 x).filter (fun y => L < y.primeFactors.card))
    have h4 := card_union_le S ((Icc 1 x).filter (fun y => ¬ Squarefree y))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
    omega
  have hSm : S.card ≤ (L + 1) * tally x m := by
    have hsub : S ⊆ (range (L + 1)).biUnion
        (fun k => (Icc 1 x).filter (fun y => numDivisors y = 2 ^ k)) := by
      intro y hy
      simp only [S, mem_filter, mem_Icc] at hy
      simp only [mem_biUnion, mem_range, mem_filter, mem_Icc]
      exact ⟨y.primeFactors.card, by omega, ⟨hy.1, d_sqf y (by omega) hy.2.1⟩⟩
    calc S.card ≤ ∑ k ∈ range (L + 1), tally x (2 ^ k) := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ k ∈ range (L + 1), tally x m := sum_le_sum (fun k _ => not_lt.mp (hm.2 (2 ^ k)))
      _ = (L + 1) * tally x m := by rw [sum_const, card_range, smul_eq_mul]
  have hmk := omega_markov x L
  have hns := nonsqf_card x
  have hbigω : (((Icc 1 x).filter (fun y => L < y.primeFactors.card)).card : ℝ) ≤ x / 8 := by
    rw [le_div_iff₀ (by norm_num)]
    have hL0 : (0 : ℝ) < L + 1 := by positivity
    by_contra hc
    push Not at hc
    have : (x : ℝ) * P < ((Icc 1 x).filter (fun y => L < y.primeFactors.card)).card * (L + 1) := by
      nlinarith
    linarith
  have hS : (x : ℝ) / 8 ≤ S.card := by
    have : (x : ℝ) ≤ S.card + ((Icc 1 x).filter (fun y => ¬ Squarefree y)).card +
        ((Icc 1 x).filter (fun y => L < y.primeFactors.card)).card := by exact_mod_cast hcover
    linarith
  have hSm' : (S.card : ℝ) ≤ ((L : ℝ) + 1) * tally x m := by exact_mod_cast hSm
  -- combine
  set Q := 1 + P with hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hsq : √(x : ℝ) ≤ 2 * x / Real.log x := by
    have hsp : 0 < √(x : ℝ) := Real.sqrt_pos.mpr hx0
    have hss : √(x : ℝ) * √(x : ℝ) = x := Real.mul_self_sqrt hx0.le
    have hl : Real.log x ≤ 2 * √(x : ℝ) := by
      have := Real.log_le_sub_one_of_pos hsp
      have e : Real.log x = 2 * Real.log √(x : ℝ) := by
        rw [Real.log_sqrt hx0.le]; ring
      linarith
    rw [le_div_iff₀ hlogx]; nlinarith
  have hK1 : (1 : ℝ) ≤ K := by simp [hK]
  have hQK : Q ^ (K - 1) * Q = Q ^ K := by
    rw [← pow_succ, hK, Nat.add_sub_cancel]
  have hQK1 : 1 ≤ Q ^ (K - 1) := one_le_pow₀ hQ1
  have htally : (tally x m : ℝ) ≤ (2 + 10 * K) * x * Q ^ (K - 1) / Real.log x := by
    calc (tally x m : ℝ) ≤ √(x : ℝ) + 10 * K * x / Real.log x * Q ^ (K - 1) := hup
      _ ≤ 2 * x / Real.log x + 10 * K * x / Real.log x * Q ^ (K - 1) := by linarith
      _ ≤ 2 * x / Real.log x * Q ^ (K - 1) + 10 * K * x / Real.log x * Q ^ (K - 1) := by
          have : 0 ≤ 2 * x / Real.log x := by positivity
          nlinarith
      _ = (2 + 10 * K) * x * Q ^ (K - 1) / Real.log x := by ring
  have hfin : (x : ℝ) / 8 ≤ 8 * Q * ((2 + 10 * K) * x * Q ^ (K - 1) / Real.log x) := by
    have hf0 : (0 : ℝ) ≤ tally x m := by positivity
    calc (x : ℝ) / 8 ≤ S.card := hS
      _ ≤ ((L : ℝ) + 1) * tally x m := hSm'
      _ ≤ 8 * Q * tally x m := by gcongr; linarith
      _ ≤ 8 * Q * ((2 + 10 * K) * x * Q ^ (K - 1) / Real.log x) := by gcongr
  have hfin2 : Real.log x ≤ (128 + 640 * K) * Q ^ K := by
    rw [← hQK]
    have e : 8 * Q * ((2 + 10 * K) * x * Q ^ (K - 1) / Real.log x) =
        x * ((16 + 80 * K) * (Q ^ (K - 1) * Q)) / Real.log x := by ring
    rw [e, le_div_iff₀ hlogx] at hfin
    nlinarith
  have hQb : Q ≤ 16 + 15 * Real.log (Nat.log 2 x + 1) := by
    have := recipSum_le x; rw [hQ]; linarith
  have hpowb : Q ^ K ≤ (16 + 15 * Real.log (Nat.log 2 x + 1)) ^ K :=
    pow_le_pow_left₀ (by linarith) hQb K
  have : (128 + 640 * (K : ℝ)) * Q ^ K ≤
      (128 + 640 * (K : ℝ)) * (16 + 15 * Real.log (Nat.log 2 x + 1)) ^ K := by gcongr
  linarith

open OMA.S_mo_342473 in
theorem solutionAux : type_of% @OMA.S_mo_342473.main := by
  intro N
  obtain ⟨X, hX⟩ := modeDiverges N
  exact ⟨X, fun x hx k hk => (hX x hx k hk).le⟩

end OMA.X183W3c

theorem OMA.solution : type_of% @OMA.S_mo_342473.main := OMA.X183W3c.solutionAux
