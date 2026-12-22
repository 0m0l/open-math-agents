import OMAStatements.S_oeis_a349823
open OMA.S_oeis_a349823

-- Induction on e with T = 2^e generalized; the odd case is refuted in base 2s by a three-way split closed with nlinarith and omega.
theorem D (b m : ℕ) (hb : 2 ≤ b) (hm : m < b * b) : (Nat.digits b m).sum = m / b + m % b := by
  rcases m.eq_zero_or_pos with rfl | h
  · simp
  rw [Nat.digits_def' hb h]
  rcases (m / b).eq_zero_or_pos with h0 | h0
  · simp [h0]
  · simp [Nat.digits_of_lt b _ h0.ne' (Nat.div_lt_of_lt_mul hm), add_comm]

theorem K (e : ℕ) : ∀ k, P k → 4 ^ e ≤ k → 2 ^ e ∣ k + 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    intro k hP hk
    have hT := Nat.one_le_two_pow (n := e)
    have h22 : 4 ^ e = 2 ^ e * 2 ^ e := mul_pow 2 2 e
    simp only [pow_succ, h22] at *
    generalize 2 ^ e = T at *
    obtain ⟨t, ht⟩ := ih k hP (by omega)
    obtain ⟨s, rfl | rfl⟩ := t.even_or_odd'
    · exact ⟨s, by rw [ht]; ring⟩
    have : 4 * T ≤ 2 * s := by nlinarith
    obtain ⟨m, hm⟩ := hP (2 * s) (by omega)
    rw [D (2 * s) m (by omega) (by linarith [Nat.le.intro hm, Nat.mul_le_mul_right (2 * s + 1) this, Nat.le_mul_self s])] at hm
    have := Nat.div_add_mod m (2 * s)
    have := Nat.mod_lt m (show 2 * s > 0 by omega)
    generalize m / (2 * s) = c at *
    generalize m % (2 * s) = r at *
    rcases lt_trichotomy (c + 1) T with h | rfl | h
    · nlinarith
    · ring_nf at *; omega
    · nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a349823.main := fun hinf e => ⟨4 ^ e + 1, fun n hn => by
  have h (n) (h : 4 ^ e + 1 ≤ n) : (2:ℤ) ^ e ∣ A n + 2 := by exact_mod_cast K e _ (Nat.nth_mem_of_infinite hinf _) ((Nat.nth_strictMono hinf).le_apply.trans' (by omega))
  simpa [a] using dvd_sub (h (n + 1) (by omega)) (h n hn)⟩
