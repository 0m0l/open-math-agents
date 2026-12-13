import OMAReductions.R_Erdos1052_erdos_1052_R36
import Mathlib

-- Step Erdos1052.erdos_1052.R36.H1: the even-exponent 1 (mod 4) law, the valuation at primes
-- q = 3 (mod 4) through odd-exponent donors only, and non-squareness.
-- Credit: @faddat

/-!
For even `e`, `p ^ e` is a square: `1 + p ^ e = 2 (mod 4)` for odd `p`, and `p ^ e = -1 (mod r)` forces
`r = 1 (mod 4)`. Hence for `q = 3 (mod 4)` only odd-exponent factors contribute to `v_q(2 n)`. If all
exponents were even, `1 + x ^ 2` is never divisible by 3, so `3 ∤ n`, every `q_p = 1 (mod 3)`, `ω(n)` is
odd, while the 2-adic valuation of `2 n = (1 + 2 ^ a) ∏_{p odd} (1 + q_p)` gives `ω(n) - 1 = a + 1`
with `a` even: a parity contradiction. A square has all exponents even.
-/

namespace OMA.E1052R36H1

theorem oddpow (p j m : ℕ) (hm : 2 ≤ m) (h : p ^ 2 % m = 1) : p ^ (2 * j + 1) % m = p % m := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h, one_pow,
    Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_mod]

theorem evenpow (p j m : ℕ) (h : p ^ 2 % m = 1) : p ^ (2 * j) % m = 1 % m := by
  rw [pow_mul, Nat.pow_mod, h, one_pow]

theorem sq_mod4 (p : ℕ) (hp : p % 2 = 1) : p ^ 2 % 4 = 1 := by
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rw [Nat.pow_mod]
  rcases this with h | h <;> rw [h] <;> norm_num

theorem sq_mod3 (p : ℕ) (hp : p % 3 ≠ 0) : p ^ 2 % 3 = 1 := by
  have : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rw [Nat.pow_mod]
  rcases this with h | h <;> rw [h] <;> norm_num

theorem v2_of_mod4 (x : ℕ) (hx : x % 4 = 2) : x.factorization 2 = 1 := by
  have hx' : x = 2 * (x / 2) := by omega
  rw [hx', Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega)]

theorem v2_even (p e : ℕ) (hp : p.Prime) (he : Even e) (hp2 : p ≠ 2) :
    (1 + p ^ e).factorization 2 = 1 := by
  apply v2_of_mod4
  obtain ⟨j, rfl⟩ := he
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rw [← two_mul, Nat.add_mod, evenpow p j 4 (sq_mod4 p hpo)]

theorem r_mod4 (p e r : ℕ) (he : Even e) (hr : r.Prime) (hr2 : r ≠ 2) (h : r ∣ 1 + p ^ e) :
    r % 4 = 1 := by
  haveI := Fact.mk hr
  obtain ⟨j, rfl⟩ := he
  have h0 : ((1 + p ^ (j + j) : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  have hx : ((p : ZMod r) ^ j) ^ 2 = -1 := by
    rw [← pow_mul, mul_two]; linear_combination h0
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hx
  have ho : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  omega

theorem not3 (x : ℕ) : ¬ 3 ∣ 1 + x ^ 2 := by
  intro h
  have h0 := Nat.dvd_iff_mod_eq_zero.mp h
  rw [Nat.add_mod, Nat.pow_mod] at h0
  have hy : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize x % 3 = y at h0 hy
  interval_cases y <;> norm_num at h0

end OMA.E1052R36H1

open OMA.E1052R36H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R36.H1 := by
  refine ⟨fun p e hp he1 he => ⟨fun hp2 => v2_even p e hp he hp2,
    fun r hr hr2 h => r_mod4 p e r he hr hr2 h⟩, ?_⟩
  intro n hn ha hprod hsig
  set a := n.factorization 2 with hadef
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  -- valuation at q = 3 (mod 4)
  have hval : ∀ q : ℕ, q.Prime → q % 4 = 3 →
      n.factorization q =
        ∑ p ∈ n.primeFactors.filter (fun p => p ≠ q ∧ Odd (n.factorization p)),
          (1 + p ^ n.factorization p).factorization q := by
    intro q hq hq4
    have hq2 : q ≠ 2 := by rintro rfl; norm_num at hq4
    have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization q =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q := by
      rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
    rw [hsig, Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hq2),
      zero_add] at hfac
    rw [hfac, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    split_ifs with hc
    · rfl
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      by_cases hpq : p = q
      · subst hpq
        have h1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by have := hpos p hp; omega)
        have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hd)
        exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
      · have hev : Even (n.factorization p) := by
          rcases Nat.even_or_odd (n.factorization p) with h | h
          · exact h
          · exact absurd ⟨hpq, h⟩ hc
        have := r_mod4 p _ q hev hq hq2 hd
        omega
  -- some exponent is odd
  have hex : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
    by_contra hall
    push_neg at hall
    have hall' : ∀ p ∈ n.primeFactors, Even (n.factorization p) := fun p hp =>
      Nat.not_odd_iff_even.mp (hall p hp)
    have h3 : ¬ 3 ∣ n := by
      intro h3
      have h3' : 3 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
        rw [hsig]; exact h3.mul_left 2
      obtain ⟨p, hp, hd⟩ := (Nat.prime_three.prime.dvd_finset_prod_iff _).mp h3'
      obtain ⟨j, hj⟩ := hall' p hp
      rw [hj, ← two_mul, pow_mul'] at hd
      exact not3 _ hd
    have hev : Even a := hall' 2 h2mem
    have hqdvd : ∀ p ∈ n.primeFactors, p ^ n.factorization p ∣ n := fun p _ => Nat.ordProj_dvd n p
    have h1dvd : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ∣ 2 * n := by
      intro p hp; rw [← hsig]; exact Finset.dvd_prod_of_mem _ hp
    have hq3 : ∀ p ∈ n.primeFactors, (p ^ n.factorization p) % 3 = 1 := by
      intro p hp
      have e1 : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (hqdvd p hp))
      have e2 : ¬ 3 ∣ 1 + p ^ n.factorization p := by
        intro h
        have := h.trans (h1dvd p hp)
        omega
      omega
    have hn3 : n % 3 = 1 := by
      rw [← hprod, Finset.prod_nat_mod, Finset.prod_congr rfl hq3, Finset.prod_const_one]
      norm_num
    have hw3 : 2 ^ n.primeFactors.card % 3 = 2 := by
      have e : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) % 3 = 2 := by
        rw [hsig, Nat.mul_mod, hn3]
      rw [Finset.prod_nat_mod, Finset.prod_congr rfl (fun p hp => by
        rw [Nat.add_mod, hq3 p hp] : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) % 3 = 2),
        Finset.prod_const] at e
      exact e
    have hodd : Odd n.primeFactors.card := by
      rcases Nat.even_or_odd n.primeFactors.card with ⟨j, hj⟩ | h
      · exfalso
        rw [hj, ← two_mul, evenpow 2 j 3 (by norm_num)] at hw3
        norm_num at hw3
      · exact h
    have hcardO : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
      Finset.card_erase_add_one h2mem
    have hevO : Even (n.primeFactors.erase 2).card := by
      obtain ⟨j, hj⟩ := hodd
      exact ⟨j, by omega⟩
    have hq4 : ∀ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) % 4 = 2 := by
      intro p hp
      obtain ⟨j, hj⟩ := hall' p (Finset.mem_of_mem_erase hp)
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hpo : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (Finset.ne_of_mem_erase hp))
      rw [hj, ← two_mul, Nat.add_mod, evenpow p j 4 (sq_mod4 p hpo)]
    have hsplit : (1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        2 * n := by
      rw [← hsig, ← Finset.mul_prod_erase _ _ h2mem]
    have hv := congrArg (fun x => x.factorization 2) hsplit
    rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun p _ => by omega),
      Nat.factorization_mul two_ne_zero hn.ne', Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_prod fun p _ => by omega,
      Finsupp.coe_finset_sum, Finset.sum_apply, Finset.sum_congr rfl fun p hp => v2_of_mod4 _ (hq4 p hp),
      Finset.sum_const, smul_eq_mul, mul_one] at hv
    have hodd2 : (1 + 2 ^ a).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [hb, pow_succ]
      omega
    rw [hodd2, ← hadef] at hv
    obtain ⟨j, hj⟩ := hev
    obtain ⟨i, hi⟩ := hevO
    omega

  refine ⟨hval, hex, ?_⟩
  rintro ⟨m, rfl⟩
  obtain ⟨p, hp, hodd⟩ := hex
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  rw [Nat.factorization_mul hm hm, Finsupp.add_apply] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) ⟨_, rfl⟩
