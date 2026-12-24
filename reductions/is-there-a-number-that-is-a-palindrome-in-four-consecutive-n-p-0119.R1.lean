import OMAStatements.S_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119
import Mathlib

-- Reduction is-there-a-number-that-is-a-palindrome-in-four-consecutive-n-p-0119.R1 (no n is a
-- palindrome with at least two digits in four consecutive bases b, b + 1, b + 2, b + 3, b >= 2).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps: a counterexample has n >= 3 (b + 3)^2, that is three or more
-- digits in every base and, with three digits in base b + 3, a leading digit of at least 3 there
-- (theorems small, lead_one and lead_two).
-- * A two-digit palindrome in base B is d (B + 1) with d < B (theorems dig2, pal2).
-- * If n < (b + 2)^2, n has two digits in bases b + 2 and b + 3, so (b + 3)(b + 4) divides n, while
--   n = d (b + 3) with d < b + 2. Impossible.
-- * If (b + 2)^2 <= n < (b + 3)^2, then in base C = b + 2 the three-digit palindrome is
--   n = C^2 + y C + 1 with y <= 1 (theorems dig3, pal3), and n = e (C + 2) from base C + 1. Then
--   C + 2 divides 5 or 3, impossible for C >= 4 (theorem arith).
-- * If (b + 3)^2 <= n < 2 (b + 3)^2, then n = B^2 + y B + 1 in base B = b + 3. Base C = b + 2 forces
--   n = 2 C^2 + 3 C + 2 (digits 2, 3, 2), so n = 2 D^2 + 7 D + 7 in base D = b + 1. For D >= 8 a
--   palindrome there would need q D = 7 D + 5; for D <= 7 the five values 46, 67, 92, 121, 154 are
--   checked directly (theorem lead_one).
-- * If 2 (b + 3)^2 <= n < 3 (b + 3)^2, then n = 2 B^2 + y B + 2. Base C forces n = 3 C^2 + 4 C + 3
--   (digits 3, 4, 3), so n = 3 D^2 + 10 D + 10 in base D, and a palindrome there would need
--   q D = 10 D + 7, impossible for D >= 11; b < 10 is checked value by value (theorem lead_two).
-- What is left (palindromes in three consecutive bases do occur in this range, e.g. 178 for b = 6):
-- H1: 3 (b + 3)^2 <= n < (b + 3)^3, three digits in base b + 3 with leading digit at least 3.
-- H2: n >= (b + 3)^3.

namespace OMA.R_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119_R1

open OMA.S_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119

/-- Counterexamples with three digits and leading digit at least 3 in the largest base. -/
def H1 : Prop :=
  ∀ n b : ℕ, 2 ≤ b → 3 * (b + 3) ^ 2 ≤ n → n < (b + 3) ^ 3 →
    ¬ ∀ i < 4, IsNontrivialPalindrome (b + i) n

/-- Counterexamples with at least four digits in the largest base. -/
def H2 : Prop :=
  ∀ n b : ℕ, 2 ≤ b → (b + 3) ^ 3 ≤ n → ¬ ∀ i < 4, IsNontrivialPalindrome (b + i) n

theorem dig2 (B n : ℕ) (hB : 2 ≤ B) (h1 : B ≤ n) (h2 : n < B * B) :
    Nat.digits B n = [n % B, n / B] := by
  rw [Nat.digits_def' (by omega) (by omega)]
  have hq0 : n / B ≠ 0 := (Nat.div_pos h1 (by omega)).ne'
  have hqB : n / B < B := (Nat.div_lt_iff_lt_mul (by omega)).2 h2
  rw [Nat.digits_of_lt B (n / B) hq0 hqB]

theorem dig3 (B n : ℕ) (hB : 2 ≤ B) (h1 : B * B ≤ n) (h2 : n < B * B * B) :
    Nat.digits B n = [n % B, n / B % B, n / B / B] := by
  rw [Nat.digits_def' (by omega) (Nat.lt_of_lt_of_le (by positivity) h1)]
  have hq1 : B ≤ n / B := (Nat.le_div_iff_mul_le (by omega)).2 h1
  have hq2 : n / B < B * B := (Nat.div_lt_iff_lt_mul (by omega)).2 h2
  rw [dig2 B (n / B) hB hq1 hq2]

theorem len_ge (B n : ℕ) (_hB : 2 ≤ B) (h : IsNontrivialPalindrome B n) : B ≤ n := by
  by_contra hc
  push Not at hc
  have := h.1
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp at this
  · rw [Nat.digits_of_lt B n h0.ne' hc] at this
    simp at this

theorem pal2 (B n : ℕ) (hB : 2 ≤ B) (h : IsNontrivialPalindrome B n) (h2 : n < B * B) :
    n % B = n / B := by
  have e := h.2
  rw [dig2 B n hB (len_ge B n hB h) h2] at e
  simp at e
  exact e.2

theorem pal3 (B n : ℕ) (hB : 2 ≤ B) (h : IsNontrivialPalindrome B n) (h1 : B * B ≤ n)
    (h2 : n < B * B * B) : n % B = n / B / B := by
  have e := h.2
  rw [dig3 B n hB h1 h2] at e
  simp at e
  first | exact e | exact e.1 | exact e.2.1 | exact e.1.symm

theorem arith (C y e n : ℕ) (hC : 4 ≤ C) (hy : y ≤ 1) (h1 : n = C * C + y * C + 1)
    (h2 : n = e * (C + 2)) : False := by
  rcases Nat.lt_or_ge (e + 1) C with ha | ha
  · have := Nat.mul_le_mul_right (C + 2) (show e + 2 ≤ C by omega)
    nlinarith
  · rcases Nat.lt_or_ge e C with hb | hb
    · obtain rfl : C = e + 1 := by omega
      interval_cases y <;> nlinarith
    · have := Nat.mul_le_mul_right (C + 2) hb
      nlinarith

theorem small (n b : ℕ) (hb : 2 ≤ b) (h2 : IsNontrivialPalindrome (b + 2) n)
    (h3 : IsNontrivialPalindrome (b + 3) n) (hn : n < (b + 3) ^ 2) : False := by
  have hge := len_ge (b + 3) n (by omega) h3
  have hn' : n < (b + 3) * (b + 3) := by nlinarith
  -- two digits in base b + 3: n = e (b + 4)
  have p3 := pal2 (b + 3) n (by omega) h3 hn'
  have e3 := Nat.div_add_mod n (b + 3)
  have he3 : n / (b + 3) < b + 3 := (Nat.div_lt_iff_lt_mul (by omega)).2 hn'
  generalize hE : n / (b + 3) = e at p3 e3 he3
  have hn3 : n = e * (b + 4) := by rw [p3] at e3; linarith
  rcases Nat.lt_or_ge n ((b + 2) * (b + 2)) with hs | hs
  · -- two digits in base b + 2 as well: n = d (b + 3)
    have p2 := pal2 (b + 2) n (by omega) h2 hs
    have e2 := Nat.div_add_mod n (b + 2)
    have hd2 : n / (b + 2) < b + 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 hs
    generalize hD : n / (b + 2) = d at p2 e2 hd2
    have hn2 : n = d * (b + 3) := by rw [p2] at e2; linarith
    have hdv : (b + 3) * (b + 4) ∣ n := by
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · have : b + 4 = (b + 3) + 1 := by ring
        rw [this]
        exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
      · exact ⟨d, by rw [hn2]; ring⟩
      · exact ⟨e, by rw [hn3]; ring⟩
    have hpos : 0 < n := by omega
    have := Nat.le_of_dvd hpos hdv
    have := Nat.mul_le_mul_right (b + 3) (show d + 1 ≤ b + 2 by omega)
    nlinarith
  · -- three digits in base b + 2: n = (b + 2)^2 + y (b + 2) + 1
    have hlt : n < (b + 2) * (b + 2) * (b + 2) := by nlinarith
    have p2 := pal3 (b + 2) n (by omega) h2 hs hlt
    have e1 := Nat.div_add_mod n (b + 2)
    have e2 := Nat.div_add_mod (n / (b + 2)) (b + 2)
    have hyC : n / (b + 2) % (b + 2) < b + 2 := Nat.mod_lt _ (by omega)
    generalize hX : n / (b + 2) / (b + 2) = x at p2 e2
    generalize hY : n / (b + 2) % (b + 2) = y at e2 hyC
    generalize hQ : n / (b + 2) = q at e1 e2
    have hnxy : n = x * ((b + 2) * (b + 2)) + y * (b + 2) + x := by
      rw [p2] at e1; rw [← e2] at e1; linarith
    have hx1 : x = 1 := by
      rcases Nat.lt_or_ge x 2 with h | h
      · have : x ≠ 0 := by
          intro h0; rw [h0] at hnxy; nlinarith
        omega
      · nlinarith
    rw [hx1] at hnxy
    have hy1 : y ≤ 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hA : n = (b + 2) * (b + 2) + y * (b + 2) + 1 := by linarith
    have hB' : n = e * ((b + 2) + 2) := by rw [hn3]
    exact arith (b + 2) y e n (by omega) hy1 hA hB'

theorem rep3 (B n : ℕ) (hB : 2 ≤ B) (h : IsNontrivialPalindrome B n) (h1 : B * B ≤ n)
    (h2 : n < B * B * B) : ∃ x y, y < B ∧ n = x * (B * B) + y * B + x := by
  have p := pal3 B n hB h h1 h2
  have e1 := Nat.div_add_mod n B
  have e2 := Nat.div_add_mod (n / B) B
  have hy : n / B % B < B := Nat.mod_lt _ (by omega)
  refine ⟨n / B / B, n / B % B, hy, ?_⟩
  rw [p] at e1
  nlinarith

theorem lead_one (n b : ℕ) (hb : 2 ≤ b) (h1 : IsNontrivialPalindrome (b + 1) n)
    (h2 : IsNontrivialPalindrome (b + 2) n) (h3 : IsNontrivialPalindrome (b + 3) n)
    (hlo : (b + 3) ^ 2 ≤ n) (hhi : n < 2 * (b + 3) ^ 2) : False := by
  -- base B = b + 3: leading digit 1
  obtain ⟨x, y, hy, hn⟩ := rep3 (b + 3) n (by omega) h3 (by nlinarith) (by nlinarith)
  have hx : x = 1 := by
    rcases Nat.lt_or_ge x 2 with h | h
    · have : x ≠ 0 := by
        intro h0; rw [h0] at hn; nlinarith
      omega
    · nlinarith
  subst hx
  -- base C = b + 2: n = 2 C^2 + 3 C + 2
  obtain ⟨u, v, hv, hn2⟩ := rep3 (b + 2) n (by omega) h2 (by nlinarith) (by nlinarith)
  have key : n = 2 * ((b + 2) * (b + 2)) + 3 * (b + 2) + 2 := by
    rcases Nat.lt_or_ge u 3 with hu | hu
    · interval_cases u
      · nlinarith
      · -- u = 1
        rcases Nat.lt_or_ge (y + 2) v with hv2 | hv2
        · have := Nat.mul_le_mul_right (b + 2) (show y + 3 ≤ v by omega)
          nlinarith
        · have := Nat.mul_le_mul_right (b + 2) hv2
          nlinarith
      · -- u = 2
        rcases Nat.lt_or_ge y (b + 3) with hy2 | hy2
        · rcases Nat.lt_or_ge (y + 2) ((b + 2) + v) with hc | hc
          · have := Nat.mul_le_mul_right (b + 2) (show y + 3 ≤ (b + 2) + v by omega)
            rcases Nat.lt_or_ge y (b + 2) with hy3 | hy3
            · nlinarith
            · have : y = b + 2 := by omega
              subst this
              nlinarith
          · have := Nat.mul_le_mul_right (b + 2) hc
            nlinarith
        · omega
    · nlinarith
  -- base D = b + 1
  rcases Nat.lt_or_ge b 7 with hb7 | hb7
  · rw [key] at h1
    interval_cases b <;> norm_num [IsNontrivialPalindrome] at h1
  · obtain ⟨p, q, hq, hn3⟩ := rep3 (b + 1) n (by omega) h1 (by nlinarith) (by nlinarith)
    have hq' : q * (b + 1) ≤ b * (b + 1) := Nat.mul_le_mul_right _ (by omega)
    have hp : p = 2 := by
      rcases Nat.lt_or_ge p 2 with h | h
      · have := Nat.mul_le_mul_right ((b + 1) * (b + 1)) (show p ≤ 1 by omega)
        nlinarith
      · rcases Nat.lt_or_ge p 3 with h' | h'
        · omega
        · have := Nat.mul_le_mul_right ((b + 1) * (b + 1)) h'
          nlinarith
    subst hp
    have hq7 : q * (b + 1) = 7 * (b + 1) + 5 := by linarith
    rcases Nat.lt_or_ge q 8 with hq8 | hq8
    · have := Nat.mul_le_mul_right (b + 1) (show q ≤ 7 by omega)
      linarith
    · have := Nat.mul_le_mul_right (b + 1) hq8
      linarith

set_option maxHeartbeats 4000000 in
theorem lead_two_small (n b : ℕ) (hb : 2 ≤ b) (hb10 : b < 10) (h0 : IsNontrivialPalindrome b n)
    (h1 : IsNontrivialPalindrome (b + 1) n)
    (h2 : IsNontrivialPalindrome (b + 2) n) (h3 : IsNontrivialPalindrome (b + 3) n)
    (hlo : 2 * (b + 3) ^ 2 ≤ n) (hhi : n < 3 * (b + 3) ^ 2) : False := by
    interval_cases b <;> interval_cases n <;>
      first
      | (norm_num [IsNontrivialPalindrome] at h3; done)
      | (norm_num [IsNontrivialPalindrome] at h2; done)
      | (norm_num [IsNontrivialPalindrome] at h1; done)
      | (norm_num [IsNontrivialPalindrome] at h0; done)

set_option maxHeartbeats 1000000 in
theorem lead_two (n b : ℕ) (hb : 2 ≤ b) (h0 : IsNontrivialPalindrome b n)
    (h1 : IsNontrivialPalindrome (b + 1) n)
    (h2 : IsNontrivialPalindrome (b + 2) n) (h3 : IsNontrivialPalindrome (b + 3) n)
    (hlo : 2 * (b + 3) ^ 2 ≤ n) (hhi : n < 3 * (b + 3) ^ 2) : False := by
  rcases Nat.lt_or_ge b 10 with hb10 | hb10
  · exact lead_two_small n b hb hb10 h0 h1 h2 h3 hlo hhi
  have hbb : 10 * b ≤ b * b := Nat.mul_le_mul_right b hb10
  -- base B = b + 3: leading digit 2
  obtain ⟨x, y, hy, hn⟩ := rep3 (b + 3) n (by omega) h3 (by nlinarith) (by nlinarith)
  have hx : x = 2 := by
    rcases Nat.lt_or_ge x 2 with h | h
    · have := Nat.mul_le_mul_right ((b + 3) * (b + 3)) (show x ≤ 1 by omega)
      nlinarith
    · rcases Nat.lt_or_ge x 3 with h' | h'
      · omega
      · have := Nat.mul_le_mul_right ((b + 3) * (b + 3)) h'
        nlinarith
  subst hx
  -- base C = b + 2: n = 3 C^2 + 4 C + 3
  obtain ⟨u, v, hv, hn2⟩ := rep3 (b + 2) n (by omega) h2 (by nlinarith) (by nlinarith)
  have hyC : y * (b + 2) ≤ (b + 2) * (b + 2) := Nat.mul_le_mul_right _ (by omega)
  have key : n = 3 * ((b + 2) * (b + 2)) + 4 * (b + 2) + 3 := by
    rcases Nat.lt_or_ge u 4 with hu | hu
    · interval_cases u
      · nlinarith
      · have := Nat.mul_le_mul_right (b + 2) (show v ≤ b + 1 by omega)
        nlinarith
      · -- u = 2: v C = (4 + y) C + y + 2
        have e : v * (b + 2) = (4 + y) * (b + 2) + (y + 2) := by linarith
        rcases Nat.lt_or_ge (4 + y) v with h4 | h4
        · have := Nat.mul_le_mul_right (b + 2) (show 5 + y ≤ v by omega)
          rcases Nat.lt_or_ge (y + 2) (b + 2) with hy2 | hy2
          · nlinarith
          · omega
        · have := Nat.mul_le_mul_right (b + 2) h4
          nlinarith
      · -- u = 3: (C + v) C = (4 + y) C + y + 1
        have e : ((b + 2) + v) * (b + 2) = (4 + y) * (b + 2) + (y + 1) := by linarith
        rcases Nat.lt_or_ge (4 + y) ((b + 2) + v) with h4 | h4
        · rcases Nat.lt_or_ge (5 + y) ((b + 2) + v) with h5 | h5
          · have := Nat.mul_le_mul_right (b + 2) (show 6 + y ≤ (b + 2) + v by omega)
            nlinarith
          · have hcv : (b + 2) + v = 5 + y := by omega
            rw [hcv] at e
            have hy1 : y + 1 = b + 2 := by linarith
            have : v = 4 := by omega
            subst this
            have : y = b + 1 := by omega
            subst this
            linarith
        · have := Nat.mul_le_mul_right (b + 2) h4
          nlinarith
    · exfalso
      have := Nat.mul_le_mul_right ((b + 2) * (b + 2)) hu
      have h12 := Nat.mul_le_mul_right (b + 2) (show 12 ≤ b + 2 by omega)
      nlinarith
  -- base D = b + 1: n = 3 D^2 + 10 D + 10
  obtain ⟨p, q, hq, hn3⟩ := rep3 (b + 1) n (by omega) h1 (by nlinarith) (by nlinarith)
  have hq' : q * (b + 1) ≤ b * (b + 1) := Nat.mul_le_mul_right _ (by omega)
  have hp : p = 3 := by
    rcases Nat.lt_or_ge p 3 with h | h
    · exfalso
      have := Nat.mul_le_mul_right ((b + 1) * (b + 1)) (show p ≤ 2 by omega)
      nlinarith
    · rcases Nat.lt_or_ge p 4 with h' | h'
      · omega
      · exfalso
        have := Nat.mul_le_mul_right ((b + 1) * (b + 1)) h'
        have h11 := Nat.mul_le_mul_right (b + 1) (show 11 ≤ b + 1 by omega)
        nlinarith
  subst hp
  have hq10 : q * (b + 1) = 10 * (b + 1) + 7 := by linarith
  rcases Nat.lt_or_ge q 11 with hq11 | hq11
  · have := Nat.mul_le_mul_right (b + 1) (show q ≤ 10 by omega)
    linarith
  · have := Nat.mul_le_mul_right (b + 1) hq11
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119.main := by
  intro h1 h2 ⟨n, b, _, hb, hp⟩
  rcases Nat.lt_or_ge n ((b + 3) ^ 2) with hs | hs
  · have p2 := hp 2 (by norm_num)
    have p3 := hp 3 (by norm_num)
    exact small n b hb p2 p3 hs
  · rcases Nat.lt_or_ge n (2 * (b + 3) ^ 2) with hl | hl
    · exact lead_one n b hb (hp 1 (by norm_num)) (hp 2 (by norm_num)) (hp 3 (by norm_num)) hs hl
    rcases Nat.lt_or_ge n (3 * (b + 3) ^ 2) with hl2 | hl2
    · exact lead_two n b hb (hp 0 (by norm_num)) (hp 1 (by norm_num)) (hp 2 (by norm_num))
        (hp 3 (by norm_num)) hl hl2
    rcases Nat.lt_or_ge n ((b + 3) ^ 3) with ht | ht
    · exact h1 n b hb hl2 ht hp
    · exact h2 n b hb ht hp

end OMA.R_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119_R1
