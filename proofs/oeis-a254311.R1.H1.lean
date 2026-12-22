import OMAReductions.R_oeis_a254311_R1

namespace A254311Q32
open OMA.S_oeis_a254311

theorem pmod (t : ℕ) : (2 : ℤ) ^ (2 * t + 1) % 6 = 2 ∧ (2 : ℤ) ^ (2 * t + 2) % 6 = 4 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have e1 : (2 : ℤ) ^ (2 * (t + 1) + 1) = 2 ^ (2 * t + 2) * 2 := by ring
    have e2 : (2 : ℤ) ^ (2 * (t + 1) + 2) = 2 ^ (2 * t + 2) * 4 := by ring
    rw [e1, e2]
    omega

theorem pmod_even (m : ℕ) (hm : 1 ≤ m) (he : Even m) : (2 : ℤ) ^ m % 6 = 4 := by
  obtain ⟨t, rfl⟩ := he
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have := (pmod s).2
  rwa [show s + 1 + (s + 1) = 2 * s + 2 by ring]

theorem pmod_odd (m : ℕ) (ho : Odd m) : (2 : ℤ) ^ m % 6 = 2 := by
  obtain ⟨t, rfl⟩ := ho
  exact (pmod t).1

theorem a_ge (n : ℕ) : 2 * n ≤ a n := by
  unfold a
  apply Nat.le_floor
  have h0 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h1 := Real.log_le_log (by norm_num) (show ((3 : ℝ) / 2) ^ 2 ≤ 3 by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1 ⊢
  rw [le_div_iff₀ h0]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

noncomputable def C (n : ℕ) : ℤ := (3 - (-1) ^ a n) * (1 - (-1) ^ n) / 2

theorem six (n k : ℕ) (hn : 1 ≤ n) :
    6 * A n k = 2 ^ a n * (6 * (k : ℤ) - C n) - 2 ^ n + 4 := by
  have ha := a_ge n
  unfold A
  apply Int.mul_ediv_cancel'
  have e : (2 : ℤ) ^ a n * (6 * (k : ℤ) - C n) - 2 ^ n + 4 =
      6 * (2 ^ a n * k) - C n * 2 ^ a n - 2 ^ n + 4 := by ring
  show (6 : ℤ) ∣ 2 ^ a n * (6 * (k : ℤ) - C n) - 2 ^ n + 4
  rw [e]
  rcases Nat.even_or_odd n with hn' | hn'
  · have hC : C n = 0 := by simp [C, hn'.neg_one_pow]
    have := pmod_even n hn hn'
    rw [hC]
    omega
  · rcases Nat.even_or_odd (a n) with ha' | ha'
    · have hC : C n = 2 := by simp [C, hn'.neg_one_pow, ha'.neg_one_pow]
      have := pmod_odd n hn'
      have := pmod_even (a n) (by omega) ha'
      rw [hC]
      omega
    · have hC : C n = 4 := by simp [C, hn'.neg_one_pow, ha'.neg_one_pow]
      have := pmod_odd n hn'
      have := pmod_odd (a n) ha'
      rw [hC]
      omega

theorem split (n k : ℕ) (hn : 1 ≤ n) :
    ∃ o : ℤ, Odd o ∧ 6 * A n k - 4 = 2 ^ n * o := by
  have ha := a_ge n
  refine ⟨2 ^ (a n - n) * (6 * (k : ℤ) - C n) - 1, ?_, ?_⟩
  · refine ⟨2 ^ (a n - n - 1) * (6 * (k : ℤ) - C n) - 1, ?_⟩
    have : (2 : ℤ) ^ (a n - n) = 2 * 2 ^ (a n - n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  · rw [six n k hn]
    have : (2 : ℤ) ^ a n = 2 ^ n * 2 ^ (a n - n) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring

theorem lt_case (n m : ℕ) (o o' : ℤ) (ho : Odd o) (h : 2 ^ n * o = 2 ^ m * o')
    (hnm : n < m) : False := by
  have e : (2 : ℤ) ^ m = 2 ^ n * (2 * 2 ^ (m - n - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [e, mul_assoc] at h
  have h2 := mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0)) h
  have : Even o := ⟨2 ^ (m - n - 1) * o', by rw [h2]; ring⟩
  exact (Int.not_even_iff_odd.2 ho) this

theorem H1 : ∀ p q : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 → 1 ≤ q.1 → 1 ≤ q.2 →
    A p.1 p.2 = A q.1 q.2 → p = q := by
  rintro ⟨n, k⟩ ⟨m, j⟩ hn _ hm _ heq
  simp only at hn hm heq ⊢
  obtain ⟨o, ho, hon⟩ := split n k hn
  obtain ⟨o', ho', hom⟩ := split m j hm
  have h : (2 : ℤ) ^ n * o = 2 ^ m * o' := by rw [← hon, ← hom, heq]
  have hnm : n = m := by
    rcases lt_trichotomy n m with h' | h' | h'
    · exact (lt_case n m o o' ho h h').elim
    · exact h'
    · exact (lt_case m n o' o ho' h.symm h').elim
  subst hnm
  have e1 := six n k hn
  have e2 := six n j hn
  rw [heq, e2] at e1
  have hp : (0 : ℤ) < 2 ^ a n := by positivity
  have : (2 : ℤ) ^ a n * (6 * (j : ℤ) - C n) = 2 ^ a n * (6 * (k : ℤ) - C n) := by linarith
  have := mul_left_cancel₀ hp.ne' this
  have : (j : ℤ) = k := by linarith
  have : j = k := by exact_mod_cast this
  rw [this]

end A254311Q32

theorem OMA.solution : OMA.R_oeis_a254311_R1.H1 :=
  A254311Q32.H1
