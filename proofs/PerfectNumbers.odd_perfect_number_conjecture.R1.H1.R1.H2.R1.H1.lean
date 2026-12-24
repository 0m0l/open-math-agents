import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1

namespace OMA.OPN3

open ArithmeticFunction Finset

lemma sigma_bound (n : ℕ) :
    sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) ≤ n * ∏ p ∈ n.primeFactors, p := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, prod_singleton, prod_singleton,
      sigma_one_apply_prime_pow hp]
    obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have := geom_sum_mul_add c (k + 1)
    simp [pow_succ] at *
    omega
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, hab.primeFactors_mul,
      prod_union hab.disjoint_primeFactors, prod_union hab.disjoint_primeFactors]
    nlinarith [Nat.mul_le_mul iha ihb]

lemma odd_prod (c : ℕ) (s : Finset ℕ) : (∀ p ∈ s, c + 1 ≤ p ∧ p % 2 = (c + 1) % 2) →
    (∏ j ∈ range s.card, (c + 2 * j)) * ∏ p ∈ s, p ≤
      (∏ j ∈ range s.card, (c + 2 * j + 1)) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro hs
    have hans : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs' := fun p hp => hs p (mem_insert_of_mem hp)
    have ha3 := hs a (mem_insert_self a s)
    have hcard : s.card ≤ (a - (c + 1)) / 2 := by
      simpa using card_le_card_of_injOn (fun x => (x - (c + 1)) / 2)
        (t := range ((a - (c + 1)) / 2))
        (fun x hx => by have := hs' x hx; have := ha x hx; simp; omega)
        (fun x hx y hy h => by have := hs' x hx; have := hs' y hy; simp at h; omega)
    have hstep : (c + 2 * s.card) * a ≤ (c + 2 * s.card + 1) * (a - 1) := by
      obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : c + 2 * s.card ≤ d := by omega
      nlinarith
    rw [card_insert_of_notMem hans, prod_range_succ, prod_range_succ,
      prod_insert hans, prod_insert hans]
    nlinarith [Nat.mul_le_mul (ih hs') hstep]

def S (p a : ℕ) : ℕ := ∑ i ∈ range (a + 1), p ^ i

lemma S_succ (p a : ℕ) : S p (a + 1) = p * S p a + 1 := by
  rw [S, S, sum_range_succ', mul_sum]
  simp [pow_succ']

lemma up (p a : ℕ) (hp : 1 ≤ p := by norm_num) : S p a * (p - 1) < p * p ^ a := by
  have := geom_sum_mul_add (p - 1) (a + 1)
  rw [Nat.sub_add_cancel hp, pow_succ'] at this
  exact Nat.lt_of_succ_le this.le

lemma lo (p k a v : ℕ) (h : k ≤ a := by omega) (hv : S p k = v := by decide) :
    v * p ^ a ≤ S p a * p ^ k := by
  subst hv
  induction a, h using Nat.le_induction with
  | base => rfl
  | succ a _ ih => rw [S_succ, pow_succ]; nlinarith [Nat.mul_le_mul_right p ih, Nat.zero_le (p ^ k)]

lemma S_odd_dvd (p m : ℕ) : (p + 1) ∣ S p (2 * m + 1) := by
  induction m with
  | zero => exact ⟨1, by simp [S, sum_range_succ]; ring⟩
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, S_succ, S_succ]
    obtain ⟨t, ht⟩ := ih
    exact ⟨p * p * t + 1, by rw [ht]; ring⟩

lemma S_parity (p a : ℕ) (hp : p % 2 = 1) : S p a % 2 = (a + 1) % 2 := by
  induction a with
  | zero => simp [S]
  | succ a ih => rw [S_succ, Nat.add_mod, Nat.mul_mod, hp]; omega

end OMA.OPN3

section
open ArithmeticFunction Finset OMA.OPN3

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro n hperf hodd hcard hm
  have hs := (sigma_one_apply n).trans ((Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).1 hperf)
  have hn := hodd.pos
  have := Nat.odd_iff.1 hodd
  have hbound := sigma_bound n
  rw [hs] at hbound
  have hkey : 2 * ∏ p ∈ n.primeFactors, (p - 1) ≤ ∏ p ∈ n.primeFactors, p :=
    Nat.le_of_mul_le_mul_left (by linarith) hn
  have hge : ∀ p ∈ n.primeFactors, p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨m, hm⟩ := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
    have := hpp.two_le
    exact ⟨hpp, by omega, by omega⟩
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, hm ▸ n.minFac_dvd, hn.ne'⟩
  have hP3 := mul_prod_erase n.primeFactors (fun p => p) h3
  have hQ3 := mul_prod_erase n.primeFactors (fun p => p - 1) h3
  have h5 : 5 ∈ n.primeFactors.erase 3 := by
    by_contra h5
    have := odd_prod 6 (n.primeFactors.erase 3) fun p hp => by
      have := hge p (mem_of_mem_erase hp); have := ne_of_mem_erase hp
      have : p ≠ 5 := fun e => h5 (e ▸ hp); omega
    simp [card_erase_of_mem h3, hcard, prod_range_succ] at this
    have : 0 < ∏ p ∈ n.primeFactors.erase 3, (p - 1) :=
      prod_pos fun p hp => by have := (hge p (mem_of_mem_erase hp)).2.1; omega
    omega
  obtain ⟨r, hr⟩ := card_eq_one.1 (by rw [card_erase_of_mem h5, card_erase_of_mem h3, hcard] :
    ((n.primeFactors.erase 3).erase 5).card = 1)
  have hrm : r ∈ (n.primeFactors.erase 3).erase 5 := hr ▸ mem_singleton_self r
  simp only [mem_erase] at hrm
  have hpf : n.primeFactors = {3, 5, r} := by rw [← insert_erase h3, ← insert_erase h5, hr]
  obtain ⟨hrp, -, hro⟩ := hge r hrm.2.2
  have hr : r = 7 ∨ r = 11 ∨ r = 13 := by
    simp [hpf, prod_insert, hrm.1.symm, hrm.2.1.symm] at hkey
    have : r ≤ 16 := by omega
    interval_cases r <;> first | omega | norm_num at hrp
  have hq : ∀ q, q.Prime → q ∣ 2 * n → q ∈ ({2, 3, 5, r} : Finset ℕ) := fun q hq h => by
    rcases hq.dvd_mul.1 h with h | h
    · simp [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h]
    · exact mem_insert_of_mem (hpf ▸ Nat.mem_primeFactors.2 ⟨hq, h, hn.ne'⟩)
  have key (f : ℕ → ℕ) : f (3 ^ n.factorization 3) * (f (5 ^ n.factorization 5) *
      f (r ^ n.factorization r)) = n.factorization.prod fun p k => f (p ^ k) := by
    rw [Nat.prod_factorization_eq_prod_primeFactors, hpf, prod_insert (by simp [hrm.2.1.symm]),
      prod_insert (by simp [hrm.1.symm]), prod_singleton]
  have hfac := (key id).trans (Nat.prod_factorization_pow_eq_self hn.ne')
  have hsig := (key (sigma 1)).trans ((isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn.ne').symm.trans hs)
  simp only [sigma_one_apply_prime_pow, Nat.prime_three, Nat.prime_five, hrp, id] at hsig hfac
  have ha0 := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn.ne' (hm ▸ n.minFac_dvd)
  have hc0 := Nat.Prime.factorization_pos_of_dvd hrp hn.ne' (Nat.dvd_of_mem_primeFactors hrm.2.2)
  generalize n.factorization 3 = a at hsig hfac ha0
  generalize n.factorization 5 = b at hsig hfac
  generalize n.factorization r = c at hsig hfac hc0
  change S 3 a * (S 5 b * S r c) = 2 * n at hsig
  have ha : a % 2 = 0 := by
    by_contra
    obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
    have := hsig ▸ (S_odd_dvd 3 m : 4 ∣ _).mul_right (S 5 b * S r c)
    omega
  have hc : c % 2 = 0 := by
    by_contra
    obtain ⟨m, rfl⟩ : ∃ m, c = 2 * m + 1 := ⟨c / 2, by omega⟩
    have := hsig ▸ ((S_odd_dvd r m).mul_left (S 5 b)).mul_left (S 3 a)
    rcases hr with rfl | rfl | rfl
    · omega
    · omega
    · simpa using hq 7 (by norm_num) (by omega)
  have hb : b % 2 = 1 := by
    by_contra
    have h := congrArg Even hsig
    simp only [Nat.even_mul] at h
    simp [Nat.even_iff, S_parity 3 a rfl, S_parity 5 b rfl, S_parity r c hro] at h
    omega
  have : 2 ≤ a := by omega
  have : 2 ≤ c := by omega
  rcases hr with rfl | rfl | rfl
  · linarith [Nat.mul_le_mul (Nat.mul_le_mul (lo 3 2 a 13) (lo 5 1 b 6)) (lo 7 2 c 57)]
  · by_cases a = 2
    · subst a
      rw [show S 3 2 = 13 by decide] at hsig
      simpa using hq 13 (by norm_num) (hsig ▸ dvd_mul_right 13 _)
    by_cases b = 1
    · subst b
      rw [show S 5 1 = 6 by decide] at hsig
      linarith [Nat.mul_lt_mul'' (up 3 a) (up 11 c)]
    linarith [Nat.mul_le_mul (Nat.mul_le_mul (lo 3 4 a 121) (lo 5 3 b 156)) (lo 11 2 c 133)]
  · by_cases b = 1
    · subst b
      rw [show S 5 1 = 6 by decide] at hsig
      linarith [Nat.mul_lt_mul'' (up 3 a) (up 13 c)]
    by_cases b = 3
    · subst b
      rw [show S 5 3 = 156 by decide] at hsig
      have := hsig ▸ ((by norm_num : 4 ∣ 156).mul_right (S 13 c)).mul_left (S 3 a)
      omega
    by_cases a = 2
    · subst a
      rw [show S 3 2 = 13 by decide] at hsig
      linarith [Nat.mul_lt_mul'' (up 5 b) (up 13 c)]
    by_cases a = 4
    · subst a
      rw [show S 3 4 = 121 by decide] at hsig
      simpa using hq 11 (by norm_num) (hsig ▸ ⟨11 * (S 5 b * S 13 c), by ring⟩)
    by_cases a = 6
    · subst a
      rw [show S 3 6 = 1093 by decide] at hsig
      simpa using hq 1093 (by norm_num) (hsig ▸ dvd_mul_right 1093 _)
    linarith [Nat.mul_le_mul (Nat.mul_le_mul (lo 3 8 a 9841) (lo 5 5 b 3906)) (lo 13 2 c 183)]


end
