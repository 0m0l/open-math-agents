import OMAReductions.R_oeis_a064807_R1_H1_R1

/-!
# Reduction oeis-a064807.R1.H1.R1.H2.R1: divisor pairing modulo 8

The step `H2` says that no odd `n ≡ 4 (mod 9)` satisfies `n ∣ σ(n)`.

Pair each divisor `d` with `e = n / d`, so `2σ(n) = Σ_{d ∣ n} (d + n/d)`. An odd `n ≡ 4 (mod 9)` lies
in one of the classes `31, 67, 13, 49 (mod 72)`, that is `n ≡ 7, 3, 5, 1 (mod 8)` respectively.

* If `n ≡ 7 (mod 8)`, then `d e ≡ 7 (mod 8)` forces `8 ∣ d + e`. So `4 ∣ σ(n)`, and since `n` is odd
  the index `σ(n)/n` is a multiple of `4` (H1).
* If `n ≡ 3 (mod 8)`, then `d e ≡ 3 (mod 4)` forces `4 ∣ d + e`. So `σ(n)` is even, and the index
  is even (H2).
* The classes `n ≡ 1 (mod 4)` stay as they are (H3).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a064807_R1_H1_R1_H2_R1

open ArithmeticFunction

/-- No `n ≡ 31 (mod 72)` with `σ(n) = 4jn`. -/
def H1 : Prop := ∀ n j : ℕ, 0 < n → n % 72 = 31 → 1 ≤ j → sigma 1 n ≠ 4 * j * n

/-- No `n ≡ 67 (mod 72)` with `σ(n) = 2jn`. -/
def H2 : Prop := ∀ n j : ℕ, 0 < n → n % 72 = 67 → 1 ≤ j → sigma 1 n ≠ 2 * j * n

/-- No `n ≡ 13` or `49 (mod 72)` with `n ∣ σ(n)`. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → (n % 72 = 13 ∨ n % 72 = 49) → ¬ n ∣ sigma 1 n

theorem pair8 (d e : ℕ) (h : d * e % 8 = 7) : 8 ∣ d + e := by
  have h' : (d % 8) * (e % 8) % 8 = 7 := by rw [← Nat.mul_mod]; exact h
  have ha := Nat.mod_lt d (show 8 > 0 by norm_num)
  have hb := Nat.mod_lt e (show 8 > 0 by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  generalize d % 8 = a at h' ha ⊢
  generalize e % 8 = b at h' hb ⊢
  interval_cases a <;> interval_cases b <;> omega

theorem pair4 (d e : ℕ) (h : d * e % 4 = 3) : 4 ∣ d + e := by
  have h' : (d % 4) * (e % 4) % 4 = 3 := by rw [← Nat.mul_mod]; exact h
  have ha := Nat.mod_lt d (show 4 > 0 by norm_num)
  have hb := Nat.mod_lt e (show 4 > 0 by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  generalize d % 4 = a at h' ha ⊢
  generalize e % 4 = b at h' hb ⊢
  interval_cases a <;> interval_cases b <;> omega

theorem two_sigma (n : ℕ) : 2 * sigma 1 n = ∑ d ∈ n.divisors, (d + n / d) := by
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors n (fun x => x), sigma_one_apply]
  ring

theorem pair_dvd (n M : ℕ) (hM : ∀ d e : ℕ, d * e = n → M ∣ d + e) : M ∣ 2 * sigma 1 n := by
  rw [two_sigma]
  apply Finset.dvd_sum
  intro d hd
  exact hM d (n / d) (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064807_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn hdvd hodd h9
  have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
  rcases (by omega : n % 72 = 31 ∨ n % 72 = 67 ∨ n % 72 = 13 ∨ n % 72 = 49) with h | h | h | h
  · obtain ⟨c, hc⟩ := hdvd
    have hpos := sigma_pos 1 n hn.ne'
    have h8 : 8 ∣ 2 * sigma 1 n :=
      pair_dvd n 8 (fun d e hde => pair8 d e (by rw [hde]; omega))
    have h4 : 4 ∣ c * n := by
      rw [mul_comm, ← hc]
      omega
    have hcop : Nat.Coprime 4 n :=
      Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hodd)
    obtain ⟨j, rfl⟩ := hcop.dvd_of_dvd_mul_right h4
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        simp at hc
        omega
      · exact h0
    exact h1 n j hn h hj (by rw [hc]; ring)
  · obtain ⟨c, hc⟩ := hdvd
    have hpos := sigma_pos 1 n hn.ne'
    have h4 : 4 ∣ 2 * sigma 1 n :=
      pair_dvd n 4 (fun d e hde => pair4 d e (by rw [hde]; omega))
    have h2' : 2 ∣ c * n := by
      rw [mul_comm, ← hc]
      omega
    have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
    obtain ⟨j, rfl⟩ := hcop.dvd_of_dvd_mul_right h2'
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        simp at hc
        omega
      · exact h0
    exact h2 n j hn h hj (by rw [hc]; ring)
  · exact h3 n hn (Or.inl h) hdvd
  · exact h3 n hn (Or.inr h) hdvd

end OMA.R_oeis_a064807_R1_H1_R1_H2_R1
