import OMAReductions.R_mo_415350_R1

-- Reduction credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_415350_R1.H1 := by
  intro x a hx ha h3 hc
  let q := x ^ 2 - x + 1
  have hx2 : x + 1 ≤ x ^ 2 := by
    nlinarith only [hx, Nat.mul_le_mul_right x hx]
  have hq : q + x = x ^ 2 + 1 := by
    dsimp [q]
    rw [add_right_comm, Nat.sub_add_cancel (show x ≤ x ^ 2 by omega)]
  have hrel : q + 2 * (x + 1) = x * (x + 1) + 3 := by
    nlinarith only [hq]
  have hcop : Nat.Coprime a q := by
    change a.gcd q = 1
    have hg : a.gcd q ∣ a := Nat.gcd_dvd_left a q
    have hl : a.gcd q ∣ x + 1 := hg.trans ha
    have hs : a.gcd q ∣ x * (x + 1) + 3 := by
      rw [← hrel]
      exact dvd_add (Nat.gcd_dvd_right a q) (dvd_mul_of_dvd_right hl 2)
    have hd : a.gcd q ∣ 3 := by
      have h := Nat.dvd_sub hs (dvd_mul_of_dvd_right hl x)
      rwa [Nat.add_sub_cancel_left] at h
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ hd with h | h
    · exact h
    · exact (h3 (h ▸ hg)).elim
  have hf : x ^ 3 + 1 = (x + 1) * q := by
    nlinarith only [congrArg (fun n : ℕ => (x + 1) * n) hq]
  rw [hf] at hc
  have hcub : Nat.Coprime (a ^ 3) q :=
    (Nat.coprime_pow_left_iff (by decide : 0 < (3 : ℕ)) a q).mpr hcop
  have hd : a ^ 3 ∣ x + 1 := hcub.dvd_mul_right.mp hc
  exact ⟨hd, (Nat.le_of_dvd (Nat.succ_pos x) hd).trans hx2⟩
