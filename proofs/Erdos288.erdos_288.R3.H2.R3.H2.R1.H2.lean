import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3_H2_R1

/-! A carry at power p^i in the binomial coefficient gives a multiple of p^i in
the interval. Thus smoothness would force the coefficient to divide lcmUpto b,
contradicting the bounds below. -/

open Nat Chebyshev Finset

private theorem upper288 (n : ℕ) : lcmUpto n ≤ 2 ^ (2*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [lcmUpto]
    let k := n / 2
    let m := n - k
    have km : k ≤ m := by unfold m k; omega
    have mn : m < n := by unfold m k; omega
    have nm : n ≤ 2*m := by unfold m k; omega
    have kn : k ≤ n := by omega
    have dv : lcmUpto n ∣ lcmUpto m * n.choose k := by
      rw [← factorization_prime_le_iff_dvd (lcmUpto_ne_zero n)
        (mul_ne_zero (lcmUpto_ne_zero m) (choose_ne_zero kn))]
      intro p hp
      rw [Nat.factorization_mul (lcmUpto_ne_zero m) (choose_ne_zero kn),
        Finsupp.add_apply, factorization_lcmUpto n hp, factorization_lcmUpto m hp]
      have hq := Nat.pow_log_le_self p (show n ≠ 0 by omega)
      by_cases h : p ^ p.log n ≤ m
      · exact Nat.le_add_right_of_le (Nat.le_log_of_pow_le hp.one_lt h)
      have hi : 0 < p.log n := by
        by_contra! hz
        rw [show p.log n = 0 by omega, pow_zero] at h
        omega
      have prev : p.log n - 1 ≤ p.log m := by
        apply Nat.le_log_of_pow_le hp.one_lt
        have t := Nat.mul_le_mul_left (p ^ (p.log n - 1)) hp.two_le
        rw [← pow_succ, Nat.sub_add_cancel hi] at t
        omega
      have carry : 0 < (n.choose k).factorization p := by
        rw [Nat.factorization_choose hp kn (Nat.lt_succ_self _), card_pos]
        refine ⟨p.log n, mem_filter.mpr ⟨mem_Ico.mpr ⟨hi, by omega⟩, ?_⟩⟩
        rw [Nat.mod_eq_of_lt (show k < p ^ p.log n by omega),
          Nat.mod_eq_of_lt (show n-k < p ^ p.log n from lt_of_not_ge h)]
        omega
      omega
    apply (Nat.le_of_dvd (mul_pos (lcmUpto_pos m) (choose_pos kn)) dv).trans
    have bound : n.choose k ≤ 2 ^ (n-1) := by
      simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using choose_succ_le_two_pow (n-1) k
    apply (Nat.mul_le_mul (ih m mn) bound).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold m k
    omega

private theorem lower288 (k : ℕ) (hk : 33 ≤ k) :
    2 ^ (3*k+2) < (4*k).choose k := by
  induction k, hk using Nat.le_induction with
  | base => rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  | succ k hk ih =>
    rw [show 3*(k+1)+2 = 3*k+2+3 by omega, pow_add]
    apply (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2^3)).trans_le
    have eq (j : ℕ) : (4*j).choose j * j.factorial * (3*j).factorial = (4*j).factorial := by
      simpa only [show 4*j-j = 3*j by omega] using
        (Nat.choose_mul_factorial_mul_factorial (show j ≤ 4*j by omega))
    apply Nat.le_of_mul_le_mul_right _ (mul_pos (Nat.factorial_pos (k+1))
      (Nat.factorial_pos (3*(k+1))))
    rw [← mul_assoc ((4*(k+1)).choose (k+1)), eq,
      show 4*(k+1) = 4*k+4 by omega, show 3*(k+1) = 3*k+3 by omega]
    simp only [factorial_succ]
    rw [← eq k]
    have poly : 8*(k+1)*(3*k+1)*(3*k+2)*(3*k+3) ≤
        (4*k+1)*(4*k+2)*(4*k+3)*(4*k+4) := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      ring_nf
      gcongr <;> norm_num
    convert Nat.mul_le_mul_left ((4*k).choose k * k.factorial * (3*k).factorial) poly using 1 <;> ring

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1.H2 := by
  intro b c d hb hc hd _ hlen
  by_contra! smooth
  let k := 2*b/3
  let n := c+k
  have hk : 33 ≤ k := by unfold k; omega
  have kn : k ≤ n := by unfold n; omega
  have dv : n.choose k ∣ lcmUpto b := by
    rw [← factorization_prime_le_iff_dvd (choose_ne_zero kn) (lcmUpto_ne_zero b)]
    intro p hp
    rw [factorization_lcmUpto b hp, Nat.factorization_choose hp kn (Nat.lt_succ_self _)]
    apply le_trans _ (show #(Icc 1 (p.log b)) ≤ p.log b by simp)
    apply card_le_card
    intro i hi
    obtain ⟨hi, carry⟩ := mem_filter.mp hi
    refine mem_Icc.mpr ⟨(mem_Ico.mp hi).1, Nat.le_log_of_pow_le hp.one_lt ?_⟩
    rw [show n-k = c by unfold n; omega] at carry
    let q := p^i
    have hq : 0 < q := pow_pos hp.pos _
    let z := c / q * q + q
    have hz : z ∈ Icc c d := by
      have r := Nat.mod_add_div c q
      rw [mul_comm q] at r
      have s := Nat.mod_lt c hq
      have t := Nat.mod_le k q
      change q ≤ k % q + c % q at carry
      have : c+k ≤ d := by unfold k; omega
      unfold z
      rw [mem_Icc]
      omega
    have div : p^i ∣ z := dvd_add (dvd_mul_left q _) (dvd_refl q)
    have nz : z ≠ 0 := by have := (mem_Icc.mp hz).1; omega
    exact (Nat.pow_le_pow_right hp.pos
      ((padicValNat_dvd_iff_le_of_ne_one hp.ne_one nz).mp div)).trans (smooth z hz p hp)
  have up := (Nat.le_of_dvd (lcmUpto_pos b) dv).trans (upper288 b)
  have low := (lower288 k hk).trans_le (Nat.choose_le_choose k
    (show 4*k ≤ n by unfold n k; omega))
  exact low.not_ge (up.trans (Nat.pow_le_pow_right (by decide) (by unfold k; omega)))
