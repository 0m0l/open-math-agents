import OMAReductions.R_oeis_a375345_R2

open OMA.S_oeis_a375345

theorem OMA.solution : OMA.R_oeis_a375345_R2.H1 := by
  intro n hn t p j
  -- Subtract the countdown, double it modulo the odd difference, then add it back.
  have step (i : ℕ) (hi : i < n) (h : b n i = n+i) :
      b n (i+1) = n+i + Nat.gcd t (2*i+1) := by
    rw [b, h, ← Nat.gcd_sub_self_left (show n-(i+1) ≤ n+i by omega),
        show n+i-(n-(i+1)) = 2*i+1 by omega,
        ← Nat.Coprime.gcd_mul_left_cancel_right _ (Nat.coprime_two_left.mpr
          (show Odd (2*i+1) from ⟨i, rfl⟩)),
        ← Nat.gcd_add_self_right, show 2*(n-(i+1))+(2*i+1) = t by omega, Nat.gcd_comm]
  have run (i : ℕ) : i < n → 2*i ≤ p → b n i = n+i := by
    induction i with
    | zero => simp [b]
    | succ i ih =>
      intro hi hp
      rw [step i (by omega) (ih (by omega) (by omega)),
          Nat.gcd_eq_one_of_lt_minFac (by omega) (by omega), Nat.add_assoc]
  constructor
  · intro ht
    have eq : p = t := ht.minFac_eq
    have := run (n-1) (by omega) (by omega)
    omega
  · intro ht
    have lt : p < t := (Nat.not_prime_iff_minFac_lt (by omega)).mp ht
    have hd : p ∣ t := Nat.minFac_dvd t
    obtain ⟨k, hk⟩ := Odd.of_dvd_nat (show Odd t from ⟨n-1, by omega⟩) hd
    exact ⟨by omega, by
      rw [step j (by omega) (run j (by omega) (by omega)),
          show 2*j+1 = p by omega, Nat.gcd_eq_right hd]⟩
