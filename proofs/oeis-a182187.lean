import OMAStatements.S_oeis_a182187
import Mathlib

open OMA.S_oeis_a182187

-- Same argument as the merged proof by @caa1982 (PR #62508): peel off low bits of the Hamming distance.
theorem a182187_step (m n : ℕ) : D m n = (m + n) % 2 + D (m / 2) (n / 2) := by
  unfold D
  rw [← Nat.xor_mod_two_eq, ← Nat.xor_div_two]
  rcases Nat.eq_zero_or_pos (m ^^^ n) with h | h
  · simp [h]
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

theorem a182187_self (x : ℕ) : D x x = 0 := by
  unfold D; simp

theorem a182187_eq (A B : ℕ) (h : D A B = 0) : A = B := by
  by_contra hne
  exact Nat.getLast_digit_ne_zero 2 (Nat.xor_eq_zero_iff.not.2 hne)
    (List.sum_eq_zero_iff.1 h _ (List.getLast_mem _))

theorem a182187_exp (m n : ℕ) : D m n = (m + n) % 2 + (m / 2 + n / 2) % 2 + (m / 4 + n / 4) % 2
    + D (m / 8) (n / 8) := by
  rw [a182187_step, a182187_step (m / 2), a182187_step (m / 2 / 2)]
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul]
  omega

theorem a182187_low (m n : ℕ) (h : m / 8 = n / 8) :
    D m n = (m + n) % 2 + (m / 2 + n / 2) % 2 + (m / 4 + n / 4) % 2 := by
  rw [a182187_exp, h, a182187_self]; omega

theorem a182187_D8 (q a b : ℕ) (ha : a < 8) (hb : b < 8) : D (8 * q + a) (8 * q + b) = D a b := by
  rw [a182187_low _ _ (by omega), a182187_low a b (by omega)]
  omega

theorem a182187_bad (q a b : ℕ) (hab : a < b) (hb : b < 8) (h2 : D a b = 2)
    (hno : ∀ c, a < c → c < b → D a c ≠ 2) : ¬ S 2 (8 * q + b) := by
  intro hS
  obtain ⟨h, h1, h2', h3⟩ := hS (8 * q + a) (by omega)
    (by rw [a182187_D8 _ _ _ (by omega) hb, h2]) (by rw [a182187_D8 _ _ _ (by omega) hb, h2])
  obtain ⟨c, rfl⟩ : ∃ c, h = 8 * q + c := ⟨h - 8 * q, by omega⟩
  rw [a182187_D8 _ _ _ (by omega) (by omega), a182187_D8 _ _ _ (by omega) hb, h2] at h3
  exact hno c (by omega) (by omega) h3

theorem a182187_good (q m : ℕ) (hm : m < 8 * q + 1)
    (hD : D m (8 * q + 1) = 2) : ∃ h, m < h ∧ h < 8 * q + 1 ∧ D m h = 2 := by
  have hE := a182187_exp m (8 * q + 1)
  have hn8 : (8 * q + 1) / 8 = q := by omega
  rw [hn8] at hE
  have hpos : m / 8 = q ∨ 1 ≤ D (m / 8) q := by
    by_cases h0 : D (m / 8) q = 0
    · exact Or.inl (a182187_eq _ _ h0)
    · exact Or.inr (by omega)
  have hlow : m / 8 < q ∧ (m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5) := by
    rcases hpos with hab | hab
    · rw [hab, a182187_self] at hE
      generalize D m (8 * q + 1) = X at hE hD
      omega
    · have hne : m / 8 ≠ q := fun e => by rw [e, a182187_self] at hab; omega
      generalize D m (8 * q + 1) = X at hE hD
      generalize D (m / 8) q = Y at hE hab
      omega
  obtain ⟨hlt, hr8⟩ := hlow
  obtain ⟨A, r, hr, rfl⟩ : ∃ A r, r < 8 ∧ m = 8 * A + r := ⟨m / 8, m % 8, by omega, by omega⟩
  have hA : (8 * A + r) / 8 = A := by omega
  have hr' : (8 * A + r) % 8 = r := by omega
  rw [hA] at hlt
  rw [hr'] at hr8
  rcases hr8 with rfl | rfl | rfl | rfl
  · exact ⟨8 * A + 3, by omega, by omega, by rw [a182187_D8 _ _ _ (by omega) (by omega), a182187_low _ _ (by omega)]⟩
  · exact ⟨8 * A + 7, by omega, by omega, by rw [a182187_D8 _ _ _ (by omega) (by omega), a182187_low _ _ (by omega)]⟩
  · exact ⟨8 * A + 5, by omega, by omega, by rw [a182187_D8 _ _ _ (by omega) (by omega), a182187_low _ _ (by omega)]⟩
  · exact ⟨8 * A + 6, by omega, by omega, by rw [a182187_D8 _ _ _ (by omega) (by omega), a182187_low _ _ (by omega)]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a182187.main := by
  intro n hodd h3
  rw [show (2 : ℕ) ^ (2 * 2 - 1) = 8 by norm_num]
  obtain ⟨q, b, hb, rfl⟩ : ∃ q b, b < 8 ∧ n = 8 * q + b := ⟨n / 8, n % 8, by omega, by omega⟩
  obtain ⟨r, hr⟩ := hodd
  constructor
  · intro hS
    have hc : b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨q, by ring⟩
    · exact absurd hS (a182187_bad q 0 3 (by omega) (by omega)
        (by rw [a182187_low _ _ (by omega)])
        (fun c (h1 : 0 < c) (h2 : c < 3) => by
          rw [a182187_low _ _ (by omega)]
          interval_cases c <;> simp))
    · exact absurd hS (a182187_bad q 3 5 (by omega) (by omega)
        (by rw [a182187_low _ _ (by omega)])
        (fun c (h1 : 3 < c) (h2 : c < 5) => by
          rw [a182187_low _ _ (by omega)]
          interval_cases c <;> simp))
    · exact absurd hS (a182187_bad q 4 7 (by omega) (by omega)
        (by rw [a182187_low _ _ (by omega)])
        (fun c (h1 : 4 < c) (h2 : c < 7) => by
          rw [a182187_low _ _ (by omega)]
          interval_cases c <;> simp))
  · rintro ⟨t, ht⟩
    have hb1 : b = 1 := by omega
    have hqt : q = t := by omega
    subst hb1 hqt
    intro m hm hD1 hD2
    have hD : D m (8 * q + 1) = 2 := by omega
    rw [hD]
    exact a182187_good q m hm hD
