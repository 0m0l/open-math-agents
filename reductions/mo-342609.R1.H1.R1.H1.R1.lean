import OMAReductions.R_mo_342609_R1_H1_R1

-- Reduction mo-342609.R1.H1.R1.H1.R1 of step mo-342609.R1.H1.R1.H1
-- Credit: @Alewawa

namespace OMA.R_mo_342609_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- A bound on the product of at most three distinct primes at least five. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 ≤ p) → s.card ≤ 3 →
    let a := ∏ p ∈ s, p
    let b := ∏ p ∈ s, (p - 1)
    a * a ≤ b * (a + b)

/-- Exclusion for larger prime supports subject to the bound and the
    divisibilities forced by the prime powers. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ s, p.Prime ∧ 5 ≤ p ∧ Even (e p) ∧ 2 ≤ e p) →
    3 < s.card →
    let a := ∏ p ∈ s, p
    let b := ∏ p ∈ s, (p - 1)
    let m := ∏ p ∈ s, p ^ (e p - 1)
    b * (a + b) < a * a →
    (∀ p ∈ s, p ^ (e p - 1) ∣ ∏ q ∈ s.erase p, (q ^ (e q + 1) - 1)) →
    (∏ p ∈ s, (p ^ (e p + 1) - 1)) ≠ m * (b * (a + b))

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R1.H1 := by
  intro h₁ h₂ u hu hodd hsq hthree _ heq
  have hu0 : u ≠ 0 := by omega
  let s := u.primeFactors
  let e := u.factorization
  let a := ∏ p ∈ s, p
  let b := ∏ p ∈ s, (p - 1)
  let m := ∏ p ∈ s, p ^ (e p - 1)
  have hdata (p : ℕ) (hp : p ∈ s) :
      p.Prime ∧ 5 ≤ p ∧ Even (e p) ∧ 2 ≤ e p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdiv)
    have hne3 : p ≠ 3 := by
      rintro rfl
      exact hthree hdiv
    have hge : 5 ≤ p := by
      by_contra! hlt
      have := hprime.two_le
      obtain rfl : p = 4 := by omega
      norm_num at hprime
    have heven : Even (e p) := by
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hu0 (by simpa using hr)
      refine ⟨r.factorization p, ?_⟩
      change u.factorization p = _
      rw [hr, Nat.factorization_mul hr0 hr0, Finsupp.add_apply]
    have hpos : e p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      rwa [Nat.support_factorization]
    refine ⟨hprime, hge, heven, ?_⟩
    obtain ⟨k, hk⟩ := heven
    omega
  have hfactor : u = ∏ p ∈ s, p ^ e p :=
    Nat.prod_primeFactors_pow_factorization hu0
  have hs : s.Nonempty := by
    by_contra h
    have hnil := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hnil] at hfactor
    omega
  have huform : u = m * a := by
    rw [hfactor]
    change (∏ p ∈ s, p ^ e p) = (∏ p ∈ s, p ^ (e p - 1)) * ∏ p ∈ s, p
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_succ, show e p - 1 + 1 = e p by have := (hdata p hp).2.2.2; omega]
  have htot : u.totient = m * b := by
    rw [Nat.totient_eq_prod_factorization hu0]
    change (∏ p ∈ s, p ^ (e p - 1) * (p - 1)) = m * b
    exact Finset.prod_mul_distrib
  have hgeom (p : ℕ) (hp : p ∈ s) :
      (∑ j ∈ range (e p + 1), p ^ j) * (p - 1) = p ^ (e p + 1) - 1 := by
    have hle : 1 ≤ p := le_trans (by decide : 1 ≤ 5) (hdata p hp).2.1
    have h := geom_sum_mul_add (p - 1) (e p + 1)
    rw [Nat.sub_add_cancel hle] at h
    omega
  have hclear : (∏ p ∈ s, (p ^ (e p + 1) - 1)) = sigma 1 u * b := by
    rw [sigma_one_apply, Nat.sum_divisors hu0]
    change (∏ p ∈ s, (p ^ (e p + 1) - 1)) =
      (∏ p ∈ s, ∑ j ∈ range (e p + 1), p ^ j) * ∏ p ∈ s, (p - 1)
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => (hgeom p hp).symm
  have hnorm : (∏ p ∈ s, (p ^ (e p + 1) - 1)) = m * (b * (a + b)) := by
    rw [hclear, heq, htot, huform]
    ring
  have hpower (p : ℕ) (hp : p ∈ s) : 1 < p ^ (e p + 1) :=
    Nat.one_lt_pow (by omega) (lt_of_lt_of_le (by decide : 1 < 5) (hdata p hp).2.1)
  have hupper : (∏ p ∈ s, (p ^ (e p + 1) - 1)) < ∏ p ∈ s, p ^ (e p + 1) := by
    apply Finset.prod_lt_prod
    · intro p hp
      have := hpower p hp
      omega
    · exact fun p _ => Nat.sub_le _ _
    · obtain ⟨p, hp⟩ := hs
      have := hpower p hp
      exact ⟨p, hp, by omega⟩
  have hpowers : (∏ p ∈ s, p ^ (e p + 1)) = m * (a * a) := by
    calc
      (∏ p ∈ s, p ^ (e p + 1)) = ∏ p ∈ s, (p ^ (e p - 1) * (p * p)) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_two, ← pow_add]
        have := (hdata p hp).2.2.2
        congr 1
        omega
      _ = m * (a * a) := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [hnorm, hpowers] at hupper
  have hbound := Nat.lt_of_mul_lt_mul_left hupper
  by_cases hcard : s.card ≤ 3
  · exact (not_lt_of_ge (h₁ s (fun p hp => ⟨(hdata p hp).1, (hdata p hp).2.1⟩) hcard)) hbound
  · have hcross (p : ℕ) (hp : p ∈ s) :
        p ^ (e p - 1) ∣ ∏ q ∈ s.erase p, (q ^ (e q + 1) - 1) := by
      have hpprime := (hdata p hp).1
      have hcop : p.Coprime (p ^ (e p + 1) - 1) := by
        apply hpprime.coprime_iff_not_dvd.mpr
        intro hd
        have hdPow : p ∣ p ^ (e p + 1) := by
          rw [pow_succ]
          exact dvd_mul_left _ _
        have hone := Nat.dvd_sub hdPow hd
        have := hpower p hp
        rw [show p ^ (e p + 1) - (p ^ (e p + 1) - 1) = 1 by omega] at hone
        exact hpprime.not_dvd_one hone
      apply (hcop.pow_left (e p - 1)).dvd_of_dvd_mul_left
      rw [Finset.mul_prod_erase s (fun q => q ^ (e q + 1) - 1) hp, hnorm]
      exact (Finset.dvd_prod_of_mem (fun q => q ^ (e q - 1)) hp).trans (dvd_mul_right _ _)
    exact h₂ s e hdata (by omega) hbound hcross hnorm

end OMA.R_mo_342609_R1_H1_R1_H1_R1
