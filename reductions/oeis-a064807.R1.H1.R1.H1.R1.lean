import OMAReductions.R_oeis_a064807_R1_H1_R1

/-!
# Reduction oeis-a064807.R1.H1.R1.H1.R1: divisor pairing forces `3 ∣ σ(n)/n`, and `6 ∣ σ(n)/n` when `n ≡ 11 (mod 12)`

The step `H1` says that no odd `n ≡ 2 (mod 9)` satisfies `n ∣ σ(n)`.

Pair each divisor `d` with `e = n / d`, so `2σ(n) = Σ_{d ∣ n} (d + n/d)`. Since `n` is odd and `n ≡ 2 (mod 9)`,
either `n ≡ 11 (mod 36)` or `n ≡ 29 (mod 36)`.

* If `n ≡ 11 (mod 36)`, then `d e ≡ 11 (mod 12)` forces `12 ∣ d + e`. So `6 ∣ σ(n)`, and since `gcd(6, n) = 1`
  the index `σ(n)/n` is a multiple of `6` (H1).
* If `n ≡ 29 (mod 36)`, then `d e ≡ 5 (mod 6)` forces `6 ∣ d + e`. So `3 ∣ σ(n)`, and the index is a
  multiple of `3` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a064807_R1_H1_R1_H1_R1

open ArithmeticFunction

/-- No `n ≡ 11 (mod 36)` with `σ(n) = 6jn`. -/
def H1 : Prop := ∀ n j : ℕ, 0 < n → n % 36 = 11 → 1 ≤ j → sigma 1 n ≠ 6 * j * n

/-- No `n ≡ 29 (mod 36)` with `σ(n) = 3jn`. -/
def H2 : Prop := ∀ n j : ℕ, 0 < n → n % 36 = 29 → 1 ≤ j → sigma 1 n ≠ 3 * j * n

theorem pair12 (d e : ℕ) (h : d * e % 12 = 11) : 12 ∣ d + e := by
  have h' : (d % 12) * (e % 12) % 12 = 11 := by rw [← Nat.mul_mod]; exact h
  have ha := Nat.mod_lt d (show 12 > 0 by norm_num)
  have hb := Nat.mod_lt e (show 12 > 0 by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  generalize d % 12 = a at h' ha ⊢
  generalize e % 12 = b at h' hb ⊢
  interval_cases a <;> interval_cases b <;> omega

theorem pair6 (d e : ℕ) (h : d * e % 6 = 5) : 6 ∣ d + e := by
  have h' : (d % 6) * (e % 6) % 6 = 5 := by rw [← Nat.mul_mod]; exact h
  have ha := Nat.mod_lt d (show 6 > 0 by norm_num)
  have hb := Nat.mod_lt e (show 6 > 0 by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  generalize d % 6 = a at h' ha ⊢
  generalize e % 6 = b at h' hb ⊢
  interval_cases a <;> interval_cases b <;> omega

theorem two_sigma (n : ℕ) : 2 * sigma 1 n = ∑ d ∈ n.divisors, (d + n / d) := by
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors n (fun x => x), sigma_one_apply]
  ring

theorem pair_dvd (n M : ℕ) (hM : ∀ d e : ℕ, d * e = n → M ∣ d + e) : M ∣ 2 * sigma 1 n := by
  rw [two_sigma]
  apply Finset.dvd_sum
  intro d hd
  exact hM d (n / d) (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H1_R1.H1 := by
  intro h1 h2 n hn hdvd hodd h9
  obtain ⟨c, hc⟩ := hdvd
  have hpos := sigma_pos 1 n hn.ne'
  have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
  rcases (by omega : n % 36 = 11 ∨ n % 36 = 29) with h36 | h36
  · have h12 : 12 ∣ 2 * sigma 1 n :=
      pair_dvd n 12 (fun d e hde => pair12 d e (by rw [hde]; omega))
    have h6 : 6 ∣ c * n := by
      rw [mul_comm, ← hc]
      omega
    have hcop : Nat.Coprime 6 n := by
      rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
      have : n % 6 = 5 := by omega
      rw [this]
      rfl
    obtain ⟨j, rfl⟩ := hcop.dvd_of_dvd_mul_right h6
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h
        simp at hc
        omega
      · exact h
    exact h1 n j hn h36 hj (by rw [hc]; ring)
  · have h6 : 6 ∣ 2 * sigma 1 n :=
      pair_dvd n 6 (fun d e hde => pair6 d e (by rw [hde]; omega))
    have h3 : 3 ∣ c * n := by
      rw [mul_comm, ← hc]
      omega
    have hcop : Nat.Coprime 3 n :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
    obtain ⟨j, rfl⟩ := hcop.dvd_of_dvd_mul_right h3
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h
        simp at hc
        omega
      · exact h
    exact h2 n j hn h36 hj (by rw [hc]; ring)

end OMA.R_oeis_a064807_R1_H1_R1_H1_R1
