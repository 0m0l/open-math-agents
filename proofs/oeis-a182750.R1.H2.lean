import OMAReductions.R_oeis_a182750_R1
import Mathlib

/-!
From the prime factorization of `n`, reserve one copy each of `3`, its largest prime
factor `q`, and a repeated prime factor `r`. Use `q` and `r` to enlarge the divisor-count
factors at `3` and `q`, respectively. The resulting divisor-count factor at `3` bounds all
prime bases and gives the size estimate.
-/

namespace A182750

open scoped BigOperators

private lemma sum_sub_one_le_prod_sub_one (s : Finset ℕ) {d : ℕ → ℕ}
    (hd : ∀ p ∈ s, 0 < d p) :
    (∑ p ∈ s, (d p - 1)) ≤ (∏ p ∈ s, d p) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have hdp := hd p (Finset.mem_insert_self _ _)
    have hd' : ∀ x ∈ s, 0 < d x := fun x hx => hd x (Finset.mem_insert_of_mem hx)
    have hprod := Finset.prod_pos hd'
    have hmul := Nat.le_mul_of_pos_right (d p - 1) hprod
    have he : (d p - 1) * (∏ x ∈ s, d x) + (∏ x ∈ s, d x) =
        d p * (∏ x ∈ s, d x) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d p)]
    have hsum := ih hd'
    omega

private lemma base_size (s : Finset ℕ) {d : ℕ → ℕ} (h3 : 3 ∈ s)
    (hd : ∀ p ∈ s, 0 < d p) (hmax : ∀ p ∈ s, p ≤ d 3) :
    (∏ p ∈ s, p ^ (d p - 1)) ≤ 10 ^ ((∏ p ∈ s, d p) - 1) := by
  let t := s.erase 3
  have ht (p : ℕ) (hp : p ∈ t) : p ∈ s := Finset.mem_of_mem_erase hp
  have hdt : ∀ p ∈ t, 0 < d p := fun p hp => hd p (ht p hp)
  have hbase : d 3 ≤ 10 ^ d 3 :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _)
  have hrest : (∏ p ∈ t, p ^ (d p - 1)) ≤ 10 ^ (d 3 * ((∏ p ∈ t, d p) - 1)) :=
    calc
      _ ≤ ∏ p ∈ t, (10 ^ d 3) ^ (d p - 1) :=
        Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left ((hmax p (ht p hp)).trans hbase) _
      _ = 10 ^ (d 3 * (∑ p ∈ t, (d p - 1))) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (sum_sub_one_le_prod_sub_one t hdt))
  have hprod := Finset.prod_pos hdt
  have he : d 3 * ((∏ p ∈ t, d p) - 1) + d 3 = d 3 * (∏ p ∈ t, d p) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ ∏ p ∈ t, d p)]
  calc
    (∏ p ∈ s, p ^ (d p - 1)) = 3 ^ (d 3 - 1) * (∏ p ∈ t, p ^ (d p - 1)) :=
      (Finset.mul_prod_erase s (fun p => p ^ (d p - 1)) h3).symm
    _ ≤ 10 ^ (d 3 - 1) * 10 ^ (d 3 * ((∏ p ∈ t, d p) - 1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hrest
    _ = _ := by
      rw [← pow_add, ← Finset.mul_prod_erase s d h3]
      have := hd 3 h3
      congr 1
      change d 3 - 1 + d 3 * ((∏ p ∈ t, d p) - 1) = d 3 * (∏ p ∈ t, d p) - 1
      omega

private theorem construct : OMA.R_oeis_a182750_R1.H2 := by
  intro n hn ho hsq h3 hnpow
  have hn0 := hn.ne'
  let s := n.primeFactors
  have h3s : 3 ∈ s := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hge (p : ℕ) (hp : p ∈ s) : 3 ≤ p := by
    have h2 := (hprime p hp).two_le
    have hne : p ≠ 2 := fun he => ho.not_two_dvd_nat (he ▸ (Nat.mem_primeFactors.mp hp).2.1)
    omega
  have ha (p : ℕ) (hp : p ∈ s) : 0 < n.factorization p :=
    (hprime p hp).factorization_pos_of_dvd hn0 (Nat.mem_primeFactors.mp hp).2.1
  have hnprod : (∏ p ∈ s, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn0
  let q := s.max' ⟨3, h3s⟩
  have hqs : q ∈ s := Finset.max'_mem _ _
  have hmax (p : ℕ) (hp : p ∈ s) : p ≤ q := s.le_max' p hp
  have hq3 : q ≠ 3 := by
    intro he
    apply hnpow
    refine ⟨n.factorization 3, hnprod.symm.trans ?_⟩
    refine Finset.prod_eq_single 3 (fun p hp hne => ?_) (fun hm => (hm h3s).elim)
    exact (hne (le_antisymm ((hmax p hp).trans_eq he) (hge p hp))).elim
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 1 < n.factorization r := by
    by_contra! h
    exact hsq (Nat.squarefree_of_factorization_le_one hn0 h)
  have hrs : r ∈ s :=
    Finsupp.mem_support_iff.mpr (show n.factorization r ≠ 0 by omega)

  let spent (p : ℕ) := (if 3 = p then 1 else 0) + (if q = p then 1 else 0) +
    (if r = p then 1 else 0)
  let k (p : ℕ) := n.factorization p - spent p
  let c (p : ℕ) := (if 3 = p then q else 1) * (if q = p then r else 1)
  let d (p : ℕ) := c p * p ^ k p
  have hspent (p : ℕ) : spent p ≤ 2 := by
    dsimp [spent]
    split_ifs <;> omega
  have hsplit (p : ℕ) (hp : p ∈ s) : k p + spent p = n.factorization p := by
    apply Nat.sub_add_cancel
    by_cases h : r = p
    · subst p
      exact (hspent r).trans (by omega)
    · have := ha p hp
      dsimp [spent]
      simp only [if_neg h, add_zero]
      split_ifs <;> omega

  have hbound (p : ℕ) (hp : p ∈ s) : n.factorization p + 1 ≤ d p := by
    have hsplit' := hsplit p hp
    have hpow := Nat.pow_le_pow_left (hge p hp) (k p)
    by_cases h : 3 = p ∨ q = p
    · have hc : 3 ≤ c p := by
        rcases h with h | h
        · subst p
          simpa [c, hq3] using hge q hqs
        · subst p
          simpa [c, Ne.symm hq3] using hge r hrs
      have hd' : 3 ^ (k p + 1) ≤ d p := by
        rw [pow_succ']
        exact Nat.mul_le_mul hc hpow
      have := OMA.R_oeis_a182750_R1.three_le_pow (k p)
      have := hspent p
      omega
    · obtain ⟨h3p, hqp⟩ := not_or.mp h
      have hspent' : spent p = (if r = p then 1 else 0) := by simp [spent, h3p, hqp]
      have hspent_le : spent p ≤ 1 := by
        rw [hspent']
        split_ifs <;> decide
      have hk : 1 ≤ k p := by
        rw [hspent'] at hsplit'
        by_cases hrp : r = p
        · have : 1 < n.factorization p := hrp ▸ hr
          rw [if_pos hrp] at hsplit'
          omega
        · rw [if_neg hrp] at hsplit'
          have := ha p hp
          omega
      have hthree := OMA.R_oeis_a182750_R1.three_le_pow (k p - 1)
      rw [Nat.sub_add_cancel hk] at hthree
      have hd' : 3 ^ k p ≤ d p := by simpa [d, c, h3p, hqp] using hpow
      omega

  have hn_split : n = (∏ p ∈ s, p ^ k p) * (3 * q * r) := by
    calc
      n = ∏ p ∈ s, p ^ n.factorization p := hnprod.symm
      _ = ∏ p ∈ s, (p ^ k p * ((p ^ (if 3 = p then 1 else 0) *
          p ^ (if q = p then 1 else 0)) * p ^ (if r = p then 1 else 0))) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_add, ← pow_add, ← pow_add]
        exact congrArg (p ^ ·) (hsplit p hp).symm
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_pow_boole,
          if_pos h3s, if_pos hqs, if_pos hrs]
  have hd_split : (∏ p ∈ s, d p) = q * r * (∏ p ∈ s, p ^ k p) := by
    simp only [d, c, Finset.prod_mul_distrib, Finset.prod_ite_eq, if_pos h3s, if_pos hqs]
  have hdprod : (∏ p ∈ s, d p) * 3 = n := by
    rw [hd_split, hn_split]
    ring
  have hdpos (p : ℕ) (hp : p ∈ s) : 0 < d p := by
    have := hbound p hp
    omega
  have hd3 : q ≤ d 3 := by
    have hpow := Nat.pow_pos (by decide : 0 < 3) (n := k 3)
    simpa [d, c, hq3] using Nat.le_mul_of_pos_right q hpow

  let B := ∏ p ∈ s, p ^ (d p - 1)
  refine ⟨B, Finset.prod_pos (fun p hp => pow_pos (hprime p hp).pos _), ?_, ?_, ?_⟩
  · rw [← hnprod]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
      pow_dvd_pow _ (by have := hbound p hp; omega)
  · have hcard : B.divisors.card = ∏ p ∈ s, d p := by
      rw [← ArithmeticFunction.sigma_zero_apply]
      change ArithmeticFunction.sigma 0 (∏ p ∈ s, p ^ (d p - 1)) = _
      rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma s
        (fun p hp x hx hne => Nat.coprime_pow_primes _ _ (hprime p hp) (hprime x hx) hne)]
      apply Finset.prod_congr rfl
      intro p hp
      rw [ArithmeticFunction.sigma_zero_apply_prime_pow (hprime p hp)]
      have := hdpos p hp
      omega
    rw [hcard, hdprod]
  · have hB : B ≤ 10 ^ ((∏ p ∈ s, d p) - 1) :=
      base_size s h3s hdpos (fun p hp => (hmax p hp).trans hd3)
    refine (Nat.mul_le_mul (Nat.mul_le_mul hB hB) hB).trans ?_
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega

end A182750

theorem OMA.solution : OMA.R_oeis_a182750_R1.H2 := A182750.construct
