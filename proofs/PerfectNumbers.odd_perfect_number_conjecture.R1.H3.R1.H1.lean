import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1

namespace OMA.OPNH3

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

lemma odd_prod_bound_from (c : ℕ) (s : Finset ℕ) :
    (∀ p ∈ s, c + 1 ≤ p ∧ p % 2 = (c + 1) % 2) →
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

lemma perfect_key (n c : ℕ) (hperf : Nat.Perfect n) (hodd : Odd n) (hmin : c + 1 ≤ n.minFac)
    (hc : (c + 1) % 2 = 1) :
    2 * (∏ j ∈ range n.primeFactors.card, (c + 2 * j)) ≤
      ∏ j ∈ range n.primeFactors.card, (c + 2 * j + 1) := by
  have hbound := sigma_bound n
  rw [sigma_one_apply, (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).1 hperf] at hbound
  have hkey : 2 * ∏ p ∈ n.primeFactors, (p - 1) ≤ ∏ p ∈ n.primeFactors, p :=
    Nat.le_of_mul_le_mul_left (by linarith) hperf.2
  have hodd' := odd_prod_bound_from c n.primeFactors fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨m, hm⟩ := Odd.of_dvd_nat hodd hpd
    have := Nat.minFac_le_of_dvd hpp.two_le hpd
    omega
  have hQ : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  exact Nat.le_of_mul_le_mul_left
    (by nlinarith [Nat.mul_le_mul_left (∏ j ∈ range n.primeFactors.card, (c + 2 * j)) hkey]) hQ

theorem few (n : ℕ) (hperf : Nat.Perfect n) (hodd : Odd n) (hc : n.primeFactors.card ≤ 26) :
    Nat.minFac n < 19 := by
  by_contra hlt
  have hk := perfect_key n 18 hperf hodd (by omega) (by norm_num)
  generalize n.primeFactors.card = r at hc hk
  interval_cases r <;> simp [prod_range_succ] at hk

end OMA.OPNH3

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1.H1 := by
  intro n hperf hodd hc
  exact OMA.OPNH3.few n hperf hodd hc
