import OMAReductions.R_oeis_a327975_R1

-- Step oeis-a327975.R1.H1: hypothesis H1 of reduction oeis-a327975.R1
-- Credit: @scipher888
-- H1 := ∀ n : ℕ, 2 ≤ arithDeriv n → 4*n ≤ arithDeriv n ^ 2

open Finset OMA.S_oeis_a327975

theorem OMA.solution : OMA.R_oeis_a327975_R1.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [arithDeriv] at hn
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp [arithDeriv] at hn
  have hnp : ¬ n.Prime := by
    intro hp
    have h1 : arithDeriv n = 1 := by
      simp [arithDeriv, hp.primeFactors, hp.factorization_self, Nat.div_self hp.pos]
    omega
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn0⟩
  have hnp_gt1 : 1 < n / p := by
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
    by_contra h
    have hle : n / p ≤ 1 := by omega
    interval_cases hdiv : n / p
    · rw [mul_zero] at hmul; exact hn0 hmul.symm
    · rw [mul_one] at hmul; exact hnp (hmul ▸ hp)
  set q := (n / p).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd_div : q ∣ n / p := Nat.minFac_dvd (n / p)
  have hqdvd : q ∣ n := dvd_trans hqdvd_div (Nat.div_dvd_of_dvd hpdvd)
  have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqdvd
  have hq_le_div : q ≤ n / p := Nat.le_of_dvd (by omega) hqdvd_div
  have hp_le_div : p ≤ n / p := le_trans hp_le_q hq_le_div
  by_cases hpq : p = q
  · have hp2 : p ^ 2 ∣ n := by
      have : p * p ∣ p * (n / p) := Nat.mul_dvd_mul_left p (hpq ▸ hqdvd_div)
      rwa [← sq, Nat.mul_div_cancel' hpdvd] at this
    have hfac : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hp2
    have hterm : (n / p) * n.factorization p ≤ arithDeriv n :=
      Finset.single_le_sum (f := fun r => (n / r) * n.factorization r) (fun _ _ => Nat.zero_le _) hpmem
    have h2 : 2 * (n / p) ≤ arithDeriv n := by nlinarith
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
    nlinarith
  · have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqdvd, hn0⟩
    have hfac_p : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0 hpdvd
    have hfac_q : 1 ≤ n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn0 hqdvd
    have hsum : (n / p) * n.factorization p + (n / q) * n.factorization q ≤ arithDeriv n := by
      have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun r => (n / r) * n.factorization r) hsub
      rwa [Finset.sum_pair hpq] at hle
    have hge : n / p + n / q ≤ arithDeriv n := by
      have h1 : n / p ≤ (n / p) * n.factorization p := Nat.le_mul_of_pos_right _ hfac_p
      have h2 : n / q ≤ (n / q) * n.factorization q := Nat.le_mul_of_pos_right _ hfac_q
      omega
    have hpqdvd : p * q ∣ n := by
      have : p * q ∣ p * (n / p) := Nat.mul_dvd_mul_left p hqdvd_div
      rwa [Nat.mul_div_cancel' hpdvd] at this
    obtain ⟨k, hk⟩ := hpqdvd
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hk; exact absurd hk hn0
      · exact hpos
    have hdiv_p : n / p = q * k := by
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    have hdiv_q : n / q = p * k := by
      rw [hk, mul_comm p q, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
    have hprod : n ≤ (n / p) * (n / q) := by
      rw [hdiv_p, hdiv_q, hk]
      have : (q * k) * (p * k) = (p * q * k) * k := by ring
      rw [this]
      exact Nat.le_mul_of_pos_right _ hk_pos
    have hamgm : 4 * ((n / p) * (n / q)) ≤ (n / p + n / q) ^ 2 := by
      have hsq : (0 : ℤ) ≤ ((n / p : ℤ) - (n / q : ℤ)) ^ 2 := sq_nonneg _
      zify
      nlinarith
    calc 4 * n ≤ 4 * ((n / p) * (n / q)) := by omega
      _ ≤ (n / p + n / q) ^ 2 := hamgm
      _ ≤ arithDeriv n ^ 2 := Nat.pow_le_pow_left hge 2
