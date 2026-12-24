import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1

-- Reduction wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H2.R3
-- of step wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H2
-- Credit: @emirhanbakir
--
-- Dynamical and abundance-structure reduction of the Catalan-Dickson conjecture on
-- strictly composite >= 6 aliquot orbits (orthogonal to the parity splits in R1 and R2).
-- Unconditionally proves:
--   1. bounded_or_tendsto_atTop: every aliquot orbit is either bounded or diverges to +infty
--      injectively (with no fixed points).
--   2. aliquot_prime_pow_lt: every prime power p^k (k >= 1) is strictly deficient.
--   3. aliquot_prime_mul_prime_le: no semiprime p * q is abundant.
--   4. aliquot_lt_of_odd_primeFactors_le_two: every odd m >= 2 with <= 2 distinct prime
--      factors is strictly deficient.
--   5. lt_aliquot_of_six_dvd: every multiple of 6 strictly exceeding 6 is strictly abundant.
-- Splits R1.H2 into:
--   H1: no infinite strictly increasing (forever-abundant) aliquot sequence, with prime-power,
--       semiprime, and odd-<=2-prime-factor obstructions unconditionally eliminated;
--   H2: no oscillating divergent aliquot sequence with infinitely many non-6-divisible
--       strict drops and infinitely many strict rises.

namespace OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences Filter Finset

/-- H1: No infinite strictly increasing aliquot sequence exists starting at n >= 6
(the k = infinity limit of Lenstra 1975 / Erdos 1976), given that no term is a prime power,
no term is a semiprime p * q, and every odd term has at least 3 distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    (∀ t : ℕ, aliquot^[t] n < aliquot^[t + 1] n) →
    (∀ t : ℕ, ¬ IsPrimePow (aliquot^[t] n)) →
    (∀ t : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → aliquot^[t] n ≠ p * q) →
    (∀ t : ℕ, Odd (aliquot^[t] n) → 3 ≤ (aliquot^[t] n).primeFactors.card) →
    False

/-- H2: No oscillating divergent aliquot sequence exists: no strictly composite >= 6 orbit
can diverge to +infty while exhibiting both infinitely many strict drops (all avoiding
multiples of 6) and infinitely many strict rises. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime) →
    Tendsto (fun t : ℕ => aliquot^[t] n) atTop atTop →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t + 1] n < aliquot^[t] n ∧ ¬ (6 ∣ aliquot^[t] n)) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t] n < aliquot^[t + 1] n) →
    False

lemma bounded_of_eventually_nonincreasing {f : ℕ → ℕ}
    (hdec : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → f (t + 1) ≤ f t) :
    ∃ B : ℕ, ∀ t : ℕ, f t ≤ B := by
  obtain ⟨T, hT⟩ := hdec
  have hleT : ∀ k : ℕ, f (T + k) ≤ f T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact le_trans (hT (T + k) (by omega)) ih
  refine ⟨(Finset.range (T + 1)).sup f, fun t => ?_⟩
  by_cases ht : t ≤ T
  · exact Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  · have hstep : f t ≤ f T := by
      have : t = T + (t - T) := by omega
      rw [this]
      exact hleT (t - T)
    exact le_trans hstep (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega)))

lemma iterate_add_mul_period {n k m : ℕ}
    (hper : aliquot^[k + m] n = aliquot^[k] n) :
    ∀ q r : ℕ, aliquot^[r + (q * m + k)] n = aliquot^[r + k] n := by
  intro q
  induction q with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    have h1 : r + ((q + 1) * m + k) = (r + q * m) + (k + m) := by ring
    have h2 : r + q * m + k = r + (q * m + k) := by ring
    rw [h1, Function.iterate_add_apply, hper, ← Function.iterate_add_apply, h2, ih r]

lemma bounded_of_repeat {n i j : ℕ} (hij : i < j)
    (heq : aliquot^[j] n = aliquot^[i] n) :
    ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B := by
  let m : ℕ := j - i
  have hm : 0 < m := by omega
  have hper : aliquot^[i + m] n = aliquot^[i] n := by
    rw [show i + m = j by omega]
    exact heq
  refine ⟨(Finset.range j).sup (fun k => aliquot^[k] n), fun t => ?_⟩
  by_cases hti : t < i
  · exact Finset.le_sup (f := fun k => aliquot^[k] n) (Finset.mem_range.mpr (by omega))
  · have hdiv : m * ((t - i) / m) + (t - i) % m = t - i := Nat.div_add_mod (t - i) m
    have ht_eq : t = (t - i) % m + ((t - i) / m * m + i) := by
      have hcomm : (t - i) / m * m = m * ((t - i) / m) := Nat.mul_comm _ _
      omega
    have hlt : (t - i) % m + i < j := by
      have hmod : (t - i) % m < m := Nat.mod_lt _ hm
      omega
    rw [ht_eq, iterate_add_mul_period hper]
    exact Finset.le_sup (f := fun k => aliquot^[k] n) (Finset.mem_range.mpr hlt)

lemma injective_of_unbounded {n : ℕ}
    (hunb : ¬ ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B) :
    Function.Injective (fun t : ℕ => aliquot^[t] n) := by
  intro a b hab
  dsimp only at hab
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (hunb (bounded_of_repeat hlt hab.symm))
  · exact heq
  · exact False.elim (hunb (bounded_of_repeat hgt hab))

lemma tendsto_atTop_of_unbounded {n : ℕ}
    (hunb : ¬ ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B) :
    Tendsto (fun t : ℕ => aliquot^[t] n) atTop atTop := by
  classical
  have hinj := injective_of_unbounded hunb
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let pre : ℕ → ℕ := fun v =>
    if h : ∃ t : ℕ, aliquot^[t] n = v then Classical.choose h else 0
  refine ⟨(Finset.range M).sup pre + 1, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have hv_mem : aliquot^[t] n ∈ Finset.range M := Finset.mem_range.mpr hlt
  have hex : ∃ s : ℕ, aliquot^[s] n = aliquot^[t] n := ⟨t, rfl⟩
  have hpre_eq : aliquot^[pre (aliquot^[t] n)] n = aliquot^[t] n := by
    simp only [pre, dif_pos hex]
    exact Classical.choose_spec hex
  have hpre_le : pre (aliquot^[t] n) ≤ (Finset.range M).sup pre :=
    Finset.le_sup (f := pre) hv_mem
  have hteq : pre (aliquot^[t] n) = t := hinj hpre_eq
  omega

lemma aliquot_add_self {m : ℕ} (hm : 0 < m) :
    aliquot m + m = ∑ d ∈ m.divisors, d := by
  unfold aliquot
  exact Finset.sum_erase_add m.divisors id (Nat.mem_divisors_self m hm.ne')

lemma geom_sum_prime_pow {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range (k + 1), p ^ i) = p ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p (by omega)
    have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 1 + 1) - p ^ (k + 1) := by
      rw [Nat.sub_mul, one_mul, pow_succ' p (k + 1)]
    have hle : p ^ (k + 1) ≤ p ^ (k + 1 + 1) := by
      rw [pow_succ' p (k + 1)]
      exact Nat.le_mul_of_pos_left _ (by omega)
    rw [hmul]
    omega

lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p ^ k).divisors, d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

lemma mul_sub_one_sum_divisors_prime_pow_lt {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * (∑ d ∈ (p ^ k).divisors, d) < p * p ^ k := by
  rw [sum_divisors_prime_pow hp, geom_sum_prime_pow hp.one_le]
  have hpos : 0 < p ^ (k + 1) := pow_pos hp.pos (k + 1)
  rw [pow_succ' p k] at hpos ⊢
  omega

lemma aliquot_prime_pow_lt {p : ℕ} (hp : p.Prime) (k : ℕ) :
    aliquot (p ^ k) < p ^ k := by
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  have hlt := mul_sub_one_sum_divisors_prime_pow_lt hp k
  rw [← aliquot_add_self hpos] at hlt
  have hp2 : 2 ≤ p := hp.two_le
  have h2p : p ≤ 2 * (p - 1) := by omega
  have hmul : (p - 1) * (aliquot (p ^ k) + p ^ k) < (p - 1) * (2 * p ^ k) := by
    calc
      (p - 1) * (aliquot (p ^ k) + p ^ k) < p * p ^ k := hlt
      _ ≤ (2 * (p - 1)) * p ^ k := Nat.mul_le_mul_right (p ^ k) h2p
      _ = (p - 1) * (2 * p ^ k) := by ring
  have hsum_lt : aliquot (p ^ k) + p ^ k < 2 * p ^ k :=
    Nat.lt_of_mul_lt_mul_left hmul
  omega

lemma sum_divisors_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (∑ d ∈ (a * b).divisors, d) = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using h

lemma aliquot_prime_mul_prime_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    aliquot (p * q) ≤ p * q := by
  by_cases hpq : p = q
  · subst hpq
    rw [← sq]
    exact (aliquot_prime_pow_lt hp 2).le
  · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    have hsum : ∑ d ∈ (p * q).divisors, d = (p + 1) * (q + 1) := by
      rw [sum_divisors_mul_of_coprime hcop]
      have hp1 : ∑ d ∈ p.divisors, d = p + 1 := by
        have := sum_divisors_prime_pow hp 1
        simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          pow_zero] at this
        omega
      have hq1 : ∑ d ∈ q.divisors, d = q + 1 := by
        have := sum_divisors_prime_pow hq 1
        simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          pow_zero] at this
        omega
      rw [hp1, hq1]
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hge : (p + 1) * (q + 1) ≤ 2 * (p * q) := by
      rcases lt_or_gt_of_ne hpq with hlt | hgt <;> nlinarith
    have hadd := aliquot_add_self hpos
    omega

lemma aliquot_lt_of_odd_primeFactors_le_two {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m)
    (hcard : m.primeFactors.card ≤ 2) :
    aliquot m < m := by
  have hm0 : m ≠ 0 := by omega
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hc_pos : 1 ≤ m.primeFactors.card := Finset.card_pos.mpr hne
  have hcases : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
  rcases hcases with hc1 | hc2
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hp_mem : p ∈ m.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hfac : m = p ^ (m.factorization p) := by
      have hprod := Nat.prod_factorization_pow_eq_self hm0
      rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton] at hprod
      exact hprod.symm
    rw [hfac]
    exact aliquot_prime_pow_lt hp (m.factorization p)
  · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc2
    have hp_mem : p ∈ m.primeFactors := by rw [hpq_eq]; simp
    have hq_mem : q ∈ m.primeFactors := by rw [hpq_eq]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hq_dvd)
    have hp_ne4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have hq_ne4 : q ≠ 4 := by rintro rfl; norm_num at hq
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have h5 : 5 ≤ p ∨ 5 ≤ q := by omega
    have hfac : m = p ^ (m.factorization p) * q ^ (m.factorization q) := by
      have hprod := Nat.prod_factorization_pow_eq_self hm0
      rw [Finsupp.prod, Nat.support_factorization, hpq_eq, Finset.prod_pair hpq] at hprod
      exact hprod.symm
    have hcop : Nat.Coprime (p ^ (m.factorization p)) (q ^ (m.factorization q)) :=
      ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
    have hlt_p := mul_sub_one_sum_divisors_prime_pow_lt hp (m.factorization p)
    have hlt_q := mul_sub_one_sum_divisors_prime_pow_lt hq (m.factorization q)
    have hprod_lt :
        ((p - 1) * (∑ d ∈ (p ^ (m.factorization p)).divisors, d)) *
          ((q - 1) * (∑ d ∈ (q ^ (m.factorization q)).divisors, d)) <
        (p * p ^ (m.factorization p)) * (q * q ^ (m.factorization q)) :=
      Nat.mul_lt_mul'' hlt_p hlt_q
    have hsum_mul : ∑ d ∈ m.divisors, d =
        (∑ d ∈ (p ^ (m.factorization p)).divisors, d) *
          (∑ d ∈ (q ^ (m.factorization q)).divisors, d) := by
      conv_lhs => rw [hfac]
      exact sum_divisors_mul_of_coprime hcop
    have hpq_ineq : p * q < 2 * (p - 1) * (q - 1) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      have hq_eq : q = (q - 1) + 1 := by omega
      have hp1 : 2 ≤ p - 1 := by omega
      have hq1 : 2 ≤ q - 1 := by omega
      have h5' : 4 ≤ p - 1 ∨ 4 ≤ q - 1 := by omega
      rcases h5' with hp4 | hq4 <;> nlinarith
    have hm_pos : 0 < m := by omega
    have hbig : ((p - 1) * (q - 1)) * (∑ d ∈ m.divisors, d) <
        ((p - 1) * (q - 1)) * (2 * m) := by
      calc
        ((p - 1) * (q - 1)) * (∑ d ∈ m.divisors, d)
            = ((p - 1) * (∑ d ∈ (p ^ (m.factorization p)).divisors, d)) *
                ((q - 1) * (∑ d ∈ (q ^ (m.factorization q)).divisors, d)) := by
              rw [hsum_mul]; ring
        _ < (p * p ^ (m.factorization p)) * (q * q ^ (m.factorization q)) := hprod_lt
        _ = (p * q) * m := by
          conv_rhs => rw [hfac]
          ring
        _ < (2 * (p - 1) * (q - 1)) * m := Nat.mul_lt_mul_of_pos_right hpq_ineq hm_pos
        _ = ((p - 1) * (q - 1)) * (2 * m) := by ring
    have hsum_lt : ∑ d ∈ m.divisors, d < 2 * m := Nat.lt_of_mul_lt_mul_left hbig
    have hadd := aliquot_add_self hm_pos
    omega

lemma lt_aliquot_of_six_dvd {m : ℕ} (hm : 6 < m) (h6 : 6 ∣ m) :
    m < aliquot m := by
  obtain ⟨k, rfl⟩ := h6
  have hk : 2 ≤ k := by omega
  let S : Finset ℕ := {1, k, 2 * k, 3 * k}
  have hS_sub : S ⊆ (6 * k).divisors.erase (6 * k) := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Finset.mem_erase, Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨by omega, one_dvd _, by omega⟩
    · exact ⟨by omega, ⟨6, by ring⟩, by omega⟩
    · exact ⟨by omega, ⟨3, by ring⟩, by omega⟩
    · exact ⟨by omega, ⟨2, by ring⟩, by omega⟩
  have hsum_S : ∑ d ∈ S, d = 6 * k + 1 := by
    have h1 : (1 : ℕ) ∉ ({k, 2 * k, 3 * k} : Finset ℕ) := by simp; omega
    have h2 : k ∉ ({2 * k, 3 * k} : Finset ℕ) := by simp; omega
    have h3 : 2 * k ∉ ({3 * k} : Finset ℕ) := by simp; omega
    simp only [S, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_singleton]
    ring
  have hle : ∑ d ∈ S, d ≤ aliquot (6 * k) := by
    unfold aliquot
    exact Finset.sum_le_sum_of_subset hS_sub
  omega

lemma aliquot_six : aliquot 6 = 6 := by decide

theorem main :
    H1 → H2 → OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1.H2 := by
  intro h1 h2 n hcomp
  by_contra hunb
  have hdiv : Tendsto (fun t : ℕ => aliquot^[t] n) atTop atTop :=
    tendsto_atTop_of_unbounded hunb
  have hinj : Function.Injective (fun t : ℕ => aliquot^[t] n) :=
    injective_of_unbounded hunb
  have hnofix : ∀ t : ℕ, aliquot^[t + 1] n ≠ aliquot^[t] n := by
    intro t heq
    have : t + 1 = t := hinj heq
    omega
  have hrises : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t] n < aliquot^[t + 1] n := by
    intro T
    by_contra hno
    push Not at hno
    exact hunb (bounded_of_eventually_nonincreasing ⟨T, hno⟩)
  by_cases hdrops : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t + 1] n < aliquot^[t] n
  · refine h2 n hcomp hdiv ?_ hrises
    intro T
    obtain ⟨t, htT, hdrop⟩ := hdrops T
    refine ⟨t, htT, hdrop, ?_⟩
    intro h6
    have hge6 : 6 ≤ aliquot^[t] n := (hcomp t).1
    rcases eq_or_lt_of_le hge6 with h6eq | h6lt
    · have hstep : aliquot^[t + 1] n = aliquot (aliquot^[t] n) := Function.iterate_succ_apply' _ _ _
      rw [hstep, ← h6eq, aliquot_six] at hdrop
      omega
    · have hlt := lt_aliquot_of_six_dvd h6lt h6
      have hstep : aliquot^[t + 1] n = aliquot (aliquot^[t] n) := Function.iterate_succ_apply' _ _ _
      rw [hstep] at hdrop
      omega
  · push Not at hdrops
    obtain ⟨T, hT⟩ := hdrops
    let m : ℕ := aliquot^[T] n
    have hinc : ∀ t : ℕ, aliquot^[t] m < aliquot^[t + 1] m := by
      intro t
      have hle : aliquot^[T + t] n ≤ aliquot^[T + t + 1] n := hT (T + t) (by omega)
      have hne : aliquot^[T + t + 1] n ≠ aliquot^[T + t] n := hnofix (T + t)
      have hlt : aliquot^[T + t] n < aliquot^[T + t + 1] n := by omega
      have h1 : aliquot^[t] m = aliquot^[T + t] n := by
        dsimp [m]
        rw [← Function.iterate_add_apply, Nat.add_comm]
      have h2' : aliquot^[t + 1] m = aliquot^[T + t + 1] n := by
        change aliquot^[t + 1] (aliquot^[T] n) = aliquot^[T + t + 1] n
        rw [← Function.iterate_add_apply, show t + 1 + T = T + t + 1 by omega]
      rw [h1, h2']
      exact hlt
    have hm6 : 6 ≤ m := (hcomp T).1
    have hterm6 : ∀ t : ℕ, 6 ≤ aliquot^[t] m := by
      intro t
      have h1 : aliquot^[t] m = aliquot^[T + t] n := by
        dsimp [m]
        rw [← Function.iterate_add_apply, Nat.add_comm]
      rw [h1]
      exact (hcomp (T + t)).1
    have hno_pp : ∀ t : ℕ, ¬ IsPrimePow (aliquot^[t] m) := by
      intro t hpp
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, k, hp, hk, hpk⟩ := hpp
      have hstep := hinc t
      rw [Function.iterate_succ_apply', ← hpk] at hstep
      have hlt := aliquot_prime_pow_lt hp k
      omega
    have hno_semi : ∀ t : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → aliquot^[t] m ≠ p * q := by
      intro t p q hp hq heq
      have hstep := hinc t
      rw [Function.iterate_succ_apply', heq] at hstep
      have hle := aliquot_prime_mul_prime_le hp hq
      omega
    have hodd3 : ∀ t : ℕ, Odd (aliquot^[t] m) → 3 ≤ (aliquot^[t] m).primeFactors.card := by
      intro t hodd
      by_contra hlt3
      push Not at hlt3
      have hstep := hinc t
      rw [Function.iterate_succ_apply'] at hstep
      have hlt := aliquot_lt_of_odd_primeFactors_le_two (by have := hterm6 t; omega) hodd (by omega)
      omega
    exact h1 m hm6 hinc hno_pp hno_semi hodd3

end OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3
