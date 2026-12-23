import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2

-- Credit: @huurou
-- Type I reduction credited to @KHudali17 (PR #199313).
-- Each row contains a certificate that contradicts one hypothesis of H1.
-- All finite computations below are verified by the Lean kernel.

namespace Erdos242FiniteTypeI

private structure Good (p : ℕ) : Prop where
  prime : p.Prime
  mod11 : p%11 = 1 ∨ p%11 = 2 ∨ p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 6 ∨ p%11 = 9
  mod13 : p%13 = 1 ∨ p%13 = 2 ∨ p%13 = 3 ∨ p%13 = 4 ∨ p%13 = 5 ∨ p%13 = 7 ∨ p%13 = 9 ∨ p%13 = 10 ∨ p%13 = 12
  plus : ∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3
  times : ∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3
  coprime : (p + 4).Coprime (4 * p + 1)
  noTypeI : ∀ m b c d : ℕ, m ≤ 47 → b < c → 4 * b * c * d = m * p + 1 → ¬ m ∣ b + c
  bound : p < 500000

private inductive Row where
  | above
  | mod11
  | mod13
  | divPlus (q : ℕ)
  | divTimes (q : ℕ)
  | common (q : ℕ)
  | composite (q : ℕ)
  | typeI (m b c : ℕ)

private def checkRow (p : ℕ) : Row → Bool
  | .above => decide (500000 ≤ p)
  | .mod11 => decide (¬ (p%11 = 1 ∨ p%11 = 2 ∨ p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 6 ∨ p%11 = 9))
  | .mod13 => decide (¬ (p%13 = 1 ∨ p%13 = 2 ∨ p%13 = 3 ∨ p%13 = 4 ∨ p%13 = 5 ∨ p%13 = 7 ∨ p%13 = 9 ∨ p%13 = 10 ∨ p%13 = 12))
  | .divPlus q => decide (q ∣ p + 4 ∧ q % 4 = 3)
  | .divTimes q => decide (q ∣ 4 * p + 1 ∧ q % 4 = 3)
  | .common q => decide (1 < q ∧ q ∣ p + 4 ∧ q ∣ 4 * p + 1)
  | .composite q => decide (1 < q ∧ q < p ∧ q ∣ p)
  | .typeI m b c => decide (m ≤ 47 ∧ b < c ∧ 4 * b * c ∣ m * p + 1 ∧ m ∣ b + c)

private theorem checkRow_sound {p : ℕ} {row : Row} (h : checkRow p row = true) (g : Good p) : False := by
  cases row with
  | above => exact Nat.not_lt_of_ge (of_decide_eq_true h) g.bound
  | mod11 => exact (of_decide_eq_true h) g.mod11
  | mod13 => exact (of_decide_eq_true h) g.mod13
  | divPlus q =>
    have hq : q ∣ p + 4 ∧ q % 4 = 3 := of_decide_eq_true h
    exact g.plus q hq.1 hq.2
  | divTimes q =>
    have hq : q ∣ 4 * p + 1 ∧ q % 4 = 3 := of_decide_eq_true h
    exact g.times q hq.1 hq.2
  | common q =>
    have hq : 1 < q ∧ q ∣ p + 4 ∧ q ∣ 4 * p + 1 := of_decide_eq_true h
    have hd := Nat.dvd_gcd hq.2.1 hq.2.2
    rw [show Nat.gcd (p+4) (4*p+1) = 1 from g.coprime] at hd
    have h1 : q = 1 := Nat.dvd_one.mp hd
    omega
  | composite q =>
    have hq : 1 < q ∧ q < p ∧ q ∣ p := of_decide_eq_true h
    rcases (Nat.dvd_prime g.prime).mp hq.2.2 with h1 | h2 <;> omega
  | typeI m b c =>
    have ht : m ≤ 47 ∧ b < c ∧ 4 * b * c ∣ m * p + 1 ∧ m ∣ b + c := of_decide_eq_true h
    obtain ⟨d, hd⟩ := ht.2.2.1
    exact g.noTypeI m b c d ht.1 ht.2.1 hd.symm ht.2.2.2

private def checkRows (p : ℕ) : List Row → Bool
  | [] => true
  | row :: rows => checkRow p row && checkRows (p + 840) rows

private theorem rows_sound (rows : List Row) (p k : ℕ)
    (h : checkRows p rows = true) (hk : k < rows.length) : ¬ Good (p + 840*k) := by
  induction rows generalizing p k with
  | nil => simp at hk
  | cons row rows ih =>
    simp only [checkRows, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using (checkRow_sound h.1 : ¬ Good p)
    | succ k =>
      have hk' : k < rows.length := by simpa using hk
      have hn := ih (p + 840) k h.2 hk'
      have he : p + 840 * (k+1) = (p+840) + 840*k := by omega
      rw [he]
      exact hn


private def rows_1_0 : List Row := [
  .common 5, .common 5, .common 5, .common 5, .common 5, .mod11,
  .common 5, .mod11, .mod11, .mod13, .mod11, .mod13,
  .mod13, .divPlus 19, .common 5, .common 5, .mod11, .common 5,
  .mod11, .mod11, .common 5, .mod11, .mod13, .common 5,
  .mod13, .mod13, .common 5, .mod11, .divTimes 31, .mod11,
  .mod11, .divTimes 83, .mod11, .divTimes 67, .mod13, .mod13,
  .divPlus 23, .mod13, .mod11, .common 5, .mod11, .mod11,
  .common 5, .mod11, .common 5, .common 5, .divPlus 59, .mod13,
  .mod13, .mod11, .mod13, .mod11, .mod11, .common 5,
  .mod11, .divTimes 23, .common 5, .divTimes 47, .common 5, .divPlus 23,
  .mod11, .mod13, .mod11, .mod11, .mod13, .mod11,
  .common 5, .common 5, .common 5, .common 5, .divPlus 19, .mod11,
  .common 5, .mod11, .mod11, .common 5, .mod11, .mod13,
  .divTimes 23, .common 5, .common 5, .divPlus 31, .mod11, .common 5,
  .mod11, .mod11, .mod13, .mod11, .common 5, .mod13,
  .mod13, .common 5, .common 5, .mod11, .common 5, .mod11,
  .mod11, .divPlus 43, .mod11, .mod13
]

private theorem reject_1_0 (k : ℕ) (hk : k < 100) : ¬ Good (1 + 840*k) := by
  have hc : checkRows 1 rows_1_0 = true := by decide +kernel
  have hl : rows_1_0.length = 100 := by decide +kernel
  exact rows_sound rows_1_0 1 k hc (by rw [hl]; exact hk)

private def rows_1_100 : List Row := [
  .mod13, .divPlus 71, .mod13, .mod13, .mod11, .divPlus 23,
  .mod11, .mod11, .divPlus 19, .mod11, .common 5, .common 5,
  .mod13, .mod13, .divPlus 107, .mod11, .mod13, .mod11,
  .mod11, .divTimes 211, .mod11, .divTimes 31, .divPlus 103, .common 5,
  .divPlus 83, .mod13, .mod11, .divPlus 19, .mod11, .mod11,
  .divTimes 199, .mod11, .divPlus 67, .divTimes 139, .divPlus 47, .common 5,
  .common 5, .mod11, .mod13, .mod11, .mod11, .mod13,
  .mod11, .divPlus 31, .common 5, .common 5, .divPlus 19, .divTimes 23,
  .mod11, .common 5, .mod11, .mod11, .mod13, .mod11,
  .mod13, .mod13, .divTimes 79, .common 5, .common 5, .mod11,
  .divTimes 19, .mod11, .mod11, .common 5, .mod11, .mod13,
  .divPlus 167, .mod13, .mod13, .common 5, .mod11, .common 5,
  .mod11, .mod11, .divPlus 23, .mod11, .common 5, .mod13,
  .mod13, .divTimes 19, .mod13, .mod11, .common 5, .mod11,
  .mod11, .divTimes 71, .mod11, .common 5, .common 5, .divTimes 107,
  .mod13, .mod13, .mod11, .mod13, .mod11, .mod11,
  .common 5, .mod11, .divTimes 19, .divPlus 67
]

private theorem reject_1_100 (k : ℕ) (hk : k < 100) : ¬ Good (84001 + 840*k) := by
  have hc : checkRows 84001 rows_1_100 = true := by decide +kernel
  have hl : rows_1_100.length = 100 := by decide +kernel
  exact rows_sound rows_1_100 84001 k hc (by rw [hl]; exact hk)

private def rows_1_200 : List Row := [
  .common 5, .common 5, .common 5, .mod11, .mod13, .mod11,
  .mod11, .mod13, .mod11, .common 5, .common 5, .common 5,
  .common 5, .common 5, .mod11, .common 5, .mod11, .mod11,
  .divTimes 59, .mod11, .mod13, .divPlus 107, .divPlus 19, .divPlus 59,
  .common 5, .mod11, .divPlus 43, .mod11, .mod11, .mod13,
  .mod11, .common 5, .mod13, .mod13, .divTimes 67, .divTimes 79,
  .mod11, .common 5, .mod11, .mod11, .common 5, .mod11,
  .mod13, .mod13, .common 5, .mod13, .mod13, .mod11,
  .common 5, .mod11, .mod11, .common 5, .mod11, .common 5,
  .divPlus 139, .mod13, .mod13, .common 5, .mod11, .mod13,
  .mod11, .mod11, .divTimes 23, .mod11, .common 5, .divPlus 211,
  .divPlus 23, .divPlus 31, .mod13, .mod11, .common 5, .mod11,
  .mod11, .divTimes 383, .mod11, .divPlus 47, .divTimes 31, .divTimes 59,
  .divTimes 127, .divPlus 19, .mod11, .mod13, .mod11, .mod11,
  .mod13, .mod11, .common 5, .common 5, .divTimes 103, .divPlus 23,
  .divPlus 83, .mod11, .divTimes 47, .mod11, .mod11, .mod13,
  .mod11, .mod13, .mod13, .divPlus 191
]

private theorem reject_1_200 (k : ℕ) (hk : k < 100) : ¬ Good (168001 + 840*k) := by
  have hc : checkRows 168001 rows_1_200 = true := by decide +kernel
  have hl : rows_1_200.length = 100 := by decide +kernel
  exact rows_sound rows_1_200 168001 k hc (by rw [hl]; exact hk)

private def rows_1_300 : List Row := [
  .common 5, .divTimes 67, .mod11, .common 5, .mod11, .mod11,
  .common 5, .mod11, .mod13, .common 5, .mod13, .mod13,
  .divPlus 23, .mod11, .divPlus 71, .mod11, .mod11, .divPlus 19,
  .mod11, .divTimes 463, .mod13, .mod13, .divPlus 47, .mod13,
  .mod11, .common 5, .mod11, .mod11, .divPlus 103, .mod11,
  .divTimes 211, .divTimes 19, .common 5, .mod13, .mod13, .mod11,
  .mod13, .mod11, .mod11, .divTimes 47, .mod11, .divPlus 59,
  .common 5, .common 5, .common 5, .common 5, .mod11, .mod13,
  .mod11, .mod11, .mod13, .mod11, .common 5, .common 5,
  .divTimes 23, .divPlus 19, .common 5, .mod11, .divPlus 23, .mod11,
  .mod11, .common 5, .mod11, .mod13, .divTimes 331, .common 5,
  .divTimes 419, .common 5, .mod11, .divPlus 47, .mod11, .mod11,
  .mod13, .mod11, .divPlus 19, .mod13, .mod13, .divTimes 23,
  .common 5, .mod11, .common 5, .mod11, .mod11, .divTimes 163,
  .mod11, .mod13, .mod13, .divPlus 79, .mod13, .mod13,
  .mod11, .divPlus 31, .mod11, .mod11, .common 5, .mod11,
  .common 5, .common 5, .mod13, .mod13
]

private theorem reject_1_300 (k : ℕ) (hk : k < 100) : ¬ Good (252001 + 840*k) := by
  have hc : checkRows 252001 rows_1_300 = true := by decide +kernel
  have hl : rows_1_300.length = 100 := by decide +kernel
  exact rows_sound rows_1_300 252001 k hc (by rw [hl]; exact hk)

private def rows_1_400 : List Row := [
  .divPlus 59, .mod11, .mod13, .mod11, .mod11, .divTimes 127,
  .mod11, .divTimes 19, .common 5, .divTimes 191, .common 5, .mod13,
  .mod11, .common 5, .mod11, .mod11, .divPlus 47, .mod11,
  .common 5, .divTimes 271, .common 5, .common 5, .divPlus 31, .mod11,
  .mod13, .mod11, .mod11, .mod13, .mod11, .common 5,
  .common 5, .divPlus 19, .common 5, .divTimes 47, .mod11, .divPlus 107,
  .mod11, .mod11, .mod13, .mod11, .mod13, .mod13,
  .common 5, .common 5, .common 5, .mod11, .divTimes 23, .mod11,
  .mod11, .common 5, .mod11, .mod13, .common 5, .mod13,
  .mod13, .common 5, .mod11, .common 5, .mod11, .mod11,
  .common 5, .mod11, .divTimes 31, .mod13, .mod13, .divTimes 43,
  .mod13, .mod11, .common 5, .mod11, .mod11, .common 5,
  .mod11, .divPlus 23, .common 5, .common 5, .mod13, .mod13,
  .mod11, .mod13, .mod11, .mod11, .common 5, .mod11,
  .divPlus 31, .common 5, .common 5, .common 5, .divPlus 19, .mod11,
  .mod13, .mod11, .mod11, .mod13, .mod11, .common 5,
  .divPlus 23, .common 5, .divTimes 379, .common 5
]

private theorem reject_1_400 (k : ℕ) (hk : k < 100) : ¬ Good (336001 + 840*k) := by
  have hc : checkRows 336001 rows_1_400 = true := by decide +kernel
  have hl : rows_1_400.length = 100 := by decide +kernel
  exact rows_sound rows_1_400 336001 k hc (by rw [hl]; exact hk)

private def rows_1_500 : List Row := [
  .mod11, .common 5, .mod11, .mod11, .common 5, .mod11,
  .mod13, .divPlus 19, .divTimes 43, .common 5, .divPlus 47, .mod11,
  .common 5, .mod11, .mod11, .mod13, .mod11, .common 5,
  .mod13, .mod13, .divPlus 199, .divTimes 19, .mod11, .common 5,
  .mod11, .mod11, .divPlus 19, .mod11, .mod13, .mod13,
  .common 5, .mod13, .mod13, .mod11, .divPlus 67, .mod11,
  .mod11, .common 5, .mod11, .divPlus 83, .divTimes 19, .mod13,
  .mod13, .common 5, .mod11, .mod13, .mod11, .mod11,
  .common 5, .mod11, .divTimes 139, .divTimes 43, .common 5, .common 5,
  .mod13, .mod11, .common 5, .mod11, .mod11, .divTimes 19,
  .mod11, .divPlus 307, .divPlus 263, .divTimes 239, .divPlus 19, .divPlus 23,
  .mod11, .mod13, .mod11, .mod11, .mod13, .mod11,
  .divTimes 59, .common 5, .divTimes 47, .common 5, .common 5, .mod11,
  .divTimes 19, .mod11, .mod11, .mod13, .mod11, .mod13,
  .mod13, .common 5, .divTimes 31, .common 5, .mod11, .common 5,
  .mod11, .mod11, .divPlus 271, .mod11, .mod13, .common 5
]

private theorem reject_1_500 (k : ℕ) (hk : k < 96) : ¬ Good (420001 + 840*k) := by
  have hc : checkRows 420001 rows_1_500 = true := by decide +kernel
  have hl : rows_1_500.length = 96 := by decide +kernel
  exact rows_sound rows_1_500 420001 k hc (by rw [hl]; exact hk)

private theorem reject_1 (k : ℕ) (hk : k < 596) : ¬ Good (1 + 840*k) := by
  by_cases h0 : k < 100
  · exact reject_1_0 k h0
  by_cases h100 : k < 200
  · have h := reject_1_100 (k - 100) (by omega)
    have he : 1 + 840*k = 84001 + 840*(k-100) := by omega
    rw [he]
    exact h
  by_cases h200 : k < 300
  · have h := reject_1_200 (k - 200) (by omega)
    have he : 1 + 840*k = 168001 + 840*(k-200) := by omega
    rw [he]
    exact h
  by_cases h300 : k < 400
  · have h := reject_1_300 (k - 300) (by omega)
    have he : 1 + 840*k = 252001 + 840*(k-300) := by omega
    rw [he]
    exact h
  by_cases h400 : k < 500
  · have h := reject_1_400 (k - 400) (by omega)
    have he : 1 + 840*k = 336001 + 840*(k-400) := by omega
    rw [he]
    exact h
  have h := reject_1_500 (k - 500) (by omega)
  have he : 1 + 840*k = 420001 + 840*(k-500) := by omega
  rw [he]
  exact h

private def rows_121_0 : List Row := [
  .mod11, .common 5, .mod11, .divPlus 23, .common 5, .common 5,
  .mod13, .mod13, .mod11, .mod13, .mod11, .mod11,
  .common 5, .mod11, .common 5, .common 5, .divTimes 19, .divPlus 43,
  .common 5, .mod11, .mod13, .mod11, .mod11, .mod13,
  .mod11, .common 5, .divPlus 23, .common 5, .common 5, .divPlus 59,
  .mod11, .common 5, .mod11, .mod11, .common 5, .mod11,
  .mod13, .divPlus 79, .common 5, .common 5, .divPlus 19, .mod11,
  .divTimes 127, .mod11, .mod11, .mod13, .mod11, .common 5,
  .mod13, .mod13, .divTimes 31, .common 5, .mod11, .divTimes 71,
  .mod11, .mod11, .common 5, .mod11, .mod13, .mod13,
  .divPlus 43, .mod13, .mod13, .mod11, .common 5, .mod11,
  .mod11, .common 5, .mod11, .common 5, .common 5, .mod13,
  .mod13, .divTimes 19, .mod11, .mod13, .mod11, .mod11,
  .divPlus 19, .mod11, .common 5, .divTimes 31, .common 5, .divTimes 59,
  .mod13, .mod11, .common 5, .mod11, .mod11, .common 5,
  .mod11, .divTimes 23, .divTimes 19, .common 5, .common 5, .divPlus 23,
  .mod11, .mod13, .mod11, .mod11
]

private theorem reject_121_0 (k : ℕ) (hk : k < 100) : ¬ Good (121 + 840*k) := by
  have hc : checkRows 121 rows_121_0 = true := by decide +kernel
  have hl : rows_121_0.length = 100 := by decide +kernel
  exact rows_sound rows_121_0 121 k hc (by rw [hl]; exact hk)

private def rows_121_100 : List Row := [
  .mod13, .mod11, .divPlus 131, .divPlus 31, .common 5, .common 5,
  .common 5, .mod11, .common 5, .mod11, .mod11, .mod13,
  .mod11, .mod13, .mod13, .common 5, .divPlus 19, .common 5,
  .mod11, .divTimes 67, .mod11, .mod11, .divTimes 79, .mod11,
  .mod13, .common 5, .mod13, .mod13, .common 5, .mod11,
  .divTimes 19, .mod11, .mod11, .divTimes 131, .mod11, .divPlus 19,
  .mod13, .mod13, .common 5, .mod13, .mod11, .divPlus 23,
  .mod11, .mod11, .common 5, .mod11, .divPlus 43, .divPlus 59,
  .common 5, .mod13, .mod13, .mod11, .mod13, .mod11,
  .mod11, .common 5, .mod11, .common 5, .divPlus 163, .common 5,
  .divTimes 23, .common 5, .mod11, .mod13, .mod11, .mod11,
  .mod13, .mod11, .divTimes 19, .divTimes 127, .divTimes 43, .divTimes 47,
  .common 5, .mod11, .divTimes 31, .mod11, .mod11, .common 5,
  .mod11, .mod13, .common 5, .common 5, .divPlus 71, .divTimes 23,
  .mod11, .divTimes 83, .mod11, .mod11, .mod13, .mod11,
  .common 5, .mod13, .mod13, .common 5, .common 5, .mod11,
  .divPlus 31, .mod11, .mod11, .common 5
]

private theorem reject_121_100 (k : ℕ) (hk : k < 100) : ¬ Good (84121 + 840*k) := by
  have hc : checkRows 84121 rows_121_100 = true := by decide +kernel
  have hl : rows_121_100.length = 100 := by decide +kernel
  exact rows_sound rows_121_100 84121 k hc (by rw [hl]; exact hk)

private def rows_121_200 : List Row := [
  .mod11, .mod13, .mod13, .common 5, .mod13, .mod13,
  .mod11, .common 5, .mod11, .mod11, .divPlus 23, .mod11,
  .common 5, .divTimes 43, .mod13, .mod13, .common 5, .mod11,
  .mod13, .mod11, .mod11, .common 5, .mod11, .common 5,
  .common 5, .divTimes 19, .common 5, .mod13, .mod11, .divTimes 23,
  .mod11, .mod11, .divPlus 43, .mod11, .divPlus 139, .common 5,
  .divTimes 31, .common 5, .common 5, .mod11, .mod13, .mod11,
  .mod11, .mod13, .mod11, .common 5, .divTimes 251, .common 5,
  .divPlus 47, .divPlus 19, .mod11, .common 5, .mod11, .mod11,
  .mod13, .mod11, .mod13, .mod13, .divPlus 31, .common 5,
  .divTimes 59, .mod11, .common 5, .mod11, .mod11, .divPlus 59,
  .mod11, .mod13, .divPlus 19, .mod13, .mod13, .common 5,
  .mod11, .common 5, .mod11, .mod11, .common 5, .mod11,
  .divPlus 83, .mod13, .mod13, .common 5, .mod13, .mod11,
  .common 5, .mod11, .mod11, .divPlus 19, .mod11, .divPlus 31,
  .common 5, .common 5, .mod13, .mod13, .mod11, .mod13,
  .mod11, .mod11, .divTimes 23, .mod11
]

private theorem reject_121_200 (k : ℕ) (hk : k < 100) : ¬ Good (168121 + 840*k) := by
  have hc : checkRows 168121 rows_121_200 = true := by decide +kernel
  have hl : rows_121_200.length = 100 := by decide +kernel
  exact rows_sound rows_121_200 168121 k hc (by rw [hl]; exact hk)

private def rows_121_300 : List Row := [
  .common 5, .divTimes 19, .divPlus 23, .common 5, .common 5, .mod11,
  .mod13, .mod11, .mod11, .mod13, .mod11, .common 5,
  .divTimes 47, .divTimes 163, .common 5, .common 5, .mod11, .common 5,
  .mod11, .mod11, .divPlus 31, .mod11, .mod13, .common 5,
  .divPlus 59, .divPlus 19, .common 5, .mod11, .common 5, .mod11,
  .mod11, .mod13, .mod11, .common 5, .mod13, .mod13,
  .common 5, .divTimes 71, .mod11, .divPlus 227, .mod11, .mod11,
  .divPlus 47, .mod11, .mod13, .mod13, .common 5, .mod13,
  .mod13, .mod11, .common 5, .mod11, .mod11, .divPlus 79,
  .mod11, .common 5, .common 5, .mod13, .mod13, .divTimes 47,
  .mod11, .mod13, .mod11, .mod11, .divPlus 131, .mod11,
  .common 5, .divTimes 23, .divPlus 127, .common 5, .mod13, .mod11,
  .divPlus 103, .mod11, .mod11, .common 5, .mod11, .divTimes 19,
  .divTimes 59, .common 5, .common 5, .common 5, .mod11, .mod13,
  .mod11, .mod11, .mod13, .mod11, .common 5, .divPlus 47,
  .divTimes 23, .divTimes 31, .common 5, .mod11, .divPlus 23, .mod11,
  .mod11, .mod13, .mod11, .mod13
]

private theorem reject_121_300 (k : ℕ) (hk : k < 100) : ¬ Good (252121 + 840*k) := by
  have hc : checkRows 252121 rows_121_300 = true := by decide +kernel
  have hl : rows_121_300.length = 100 := by decide +kernel
  exact rows_sound rows_121_300 252121 k hc (by rw [hl]; exact hk)

private def rows_121_400 : List Row := [
  .mod13, .divPlus 19, .common 5, .common 5, .mod11, .common 5,
  .mod11, .mod11, .divPlus 191, .mod11, .mod13, .common 5,
  .mod13, .mod13, .common 5, .mod11, .divPlus 151, .mod11,
  .mod11, .divPlus 67, .mod11, .common 5, .mod13, .mod13,
  .common 5, .mod13, .mod11, .common 5, .mod11, .mod11,
  .common 5, .mod11, .divPlus 79, .common 5, .divTimes 19, .mod13,
  .mod13, .mod11, .mod13, .mod11, .mod11, .common 5,
  .mod11, .common 5, .divPlus 31, .common 5, .common 5, .divPlus 43,
  .mod11, .mod13, .mod11, .mod11, .mod13, .mod11,
  .divTimes 67, .common 5, .common 5, .common 5, .divPlus 19, .mod11,
  .common 5, .mod11, .mod11, .divPlus 23, .mod11, .mod13,
  .divPlus 71, .common 5, .common 5, .common 5, .mod11, .divTimes 43,
  .mod11, .mod11, .mod13, .mod11, .divPlus 167, .mod13,
  .mod13, .divTimes 71, .divTimes 307, .mod11, .divTimes 23, .mod11,
  .mod11, .common 5, .mod11, .mod13, .mod13, .common 5,
  .mod13, .mod13, .mod11, .divTimes 283, .mod11, .mod11,
  .divPlus 19, .mod11, .common 5, .common 5
]

private theorem reject_121_400 (k : ℕ) (hk : k < 100) : ¬ Good (336121 + 840*k) := by
  have hc : checkRows 336121 rows_121_400 = true := by decide +kernel
  have hl : rows_121_400.length = 100 := by decide +kernel
  exact rows_sound rows_121_400 336121 k hc (by rw [hl]; exact hk)

private def rows_121_500 : List Row := [
  .mod13, .mod13, .common 5, .mod11, .mod13, .mod11,
  .mod11, .common 5, .mod11, .divPlus 23, .divTimes 19, .divPlus 79,
  .divPlus 139, .mod13, .mod11, .divPlus 19, .mod11, .mod11,
  .divTimes 191, .mod11, .common 5, .divTimes 67, .common 5, .divPlus 179,
  .common 5, .mod11, .mod13, .mod11, .mod11, .mod13,
  .mod11, .common 5, .divPlus 23, .divPlus 43, .divPlus 19, .divTimes 271,
  .mod11, .divPlus 31, .mod11, .mod11, .mod13, .mod11,
  .mod13, .mod13, .common 5, .common 5, .divTimes 31, .mod11,
  .divTimes 19, .mod11, .mod11, .divTimes 23, .mod11, .mod13,
  .common 5, .mod13, .mod13, .divTimes 43, .mod11, .common 5,
  .mod11, .mod11, .common 5, .mod11, .common 5, .mod13,
  .mod13, .divPlus 151, .mod13, .mod11, .common 5, .mod11,
  .mod11, .common 5, .mod11, .divTimes 523, .divPlus 43, .divPlus 47,
  .mod13, .mod13, .mod11, .mod13, .mod11, .mod11,
  .common 5, .mod11, .divTimes 19, .divTimes 571, .divTimes 67, .common 5,
  .divPlus 79, .mod11, .mod13, .mod11, .mod11, .mod13
]

private theorem reject_121_500 (k : ℕ) (hk : k < 96) : ¬ Good (420121 + 840*k) := by
  have hc : checkRows 420121 rows_121_500 = true := by decide +kernel
  have hl : rows_121_500.length = 96 := by decide +kernel
  exact rows_sound rows_121_500 420121 k hc (by rw [hl]; exact hk)

private theorem reject_121 (k : ℕ) (hk : k < 596) : ¬ Good (121 + 840*k) := by
  by_cases h0 : k < 100
  · exact reject_121_0 k h0
  by_cases h100 : k < 200
  · have h := reject_121_100 (k - 100) (by omega)
    have he : 121 + 840*k = 84121 + 840*(k-100) := by omega
    rw [he]
    exact h
  by_cases h200 : k < 300
  · have h := reject_121_200 (k - 200) (by omega)
    have he : 121 + 840*k = 168121 + 840*(k-200) := by omega
    rw [he]
    exact h
  by_cases h300 : k < 400
  · have h := reject_121_300 (k - 300) (by omega)
    have he : 121 + 840*k = 252121 + 840*(k-300) := by omega
    rw [he]
    exact h
  by_cases h400 : k < 500
  · have h := reject_121_400 (k - 400) (by omega)
    have he : 121 + 840*k = 336121 + 840*(k-400) := by omega
    rw [he]
    exact h
  have h := reject_121_500 (k - 500) (by omega)
  have he : 121 + 840*k = 420121 + 840*(k-500) := by omega
  rw [he]
  exact h

private def rows_169_0 : List Row := [
  .mod13, .mod11, .composite 43, .mod13, .mod13, .composite 17,
  .divTimes 67, .mod11, .composite 83, .mod11, .mod11, .composite 97,
  .mod11, .mod13, .mod13, .composite 113, .mod13, .mod13,
  .mod11, .composite 127, .mod11, .mod11, .divPlus 23, .mod11,
  .composite 29, .divPlus 31, .mod13, .mod13, .divPlus 19, .mod11,
  .mod13, .mod11, .mod11, .composite 167, .mod11, .typeI 11 1 65,
  .composite 47, .divTimes 239, .divPlus 67, .mod13, .mod11, .divTimes 23,
  .mod11, .mod11, .divPlus 71, .mod11, .composite 197, .divPlus 19,
  .composite 19, .composite 37, .typeI 7 1 76, .mod11, .mod13, .mod11,
  .mod11, .mod13, .mod11, .divTimes 71, .divTimes 167, .composite 223,
  .divPlus 103, .divTimes 19, .mod11, .typeI 3 1 29, .mod11, .mod11,
  .mod13, .mod11, .mod13, .mod13, .composite 109, .divPlus 43,
  .divPlus 131, .mod11, .divPlus 83, .mod11, .mod11, .typeI 3 1 17,
  .mod11, .mod13, .divTimes 19, .mod13, .mod13, .composite 47,
  .mod11, .divPlus 19, .mod11, .mod11, .divTimes 59, .mod11,
  .divTimes 199, .mod13, .mod13, .divPlus 59, .mod13, .mod11,
  .divPlus 211, .mod11, .mod11, .divPlus 167
]

private theorem reject_169_0 (k : ℕ) (hk : k < 100) : ¬ Good (169 + 840*k) := by
  have hc : checkRows 169 rows_169_0 = true := by decide +kernel
  have hl : rows_169_0.length = 100 := by decide +kernel
  exact rows_sound rows_169_0 169 k hc (by rw [hl]; exact hk)

private def rows_169_100 : List Row := [
  .mod11, .divPlus 151, .composite 293, .divTimes 131, .mod13, .mod13,
  .mod11, .mod13, .mod11, .mod11, .divTimes 23, .mod11,
  .composite 307, .typeI 11 1 65, .divPlus 23, .divPlus 47, .typeI 7 1 34, .mod11,
  .mod13, .mod11, .mod11, .mod13, .mod11, .divPlus 19,
  .composite 17, .composite 251, .composite 227, .divTimes 31, .mod11, .typeI 3 1 23,
  .mod11, .mod11, .divTimes 47, .mod11, .mod13, .composite 337,
  .composite 191, .divPlus 23, .divTimes 43, .mod11, .divTimes 67, .mod11,
  .mod11, .mod13, .mod11, .divPlus 283, .mod13, .mod13,
  .typeI 11 1 87, .divPlus 31, .mod11, .composite 107, .mod11, .mod11,
  .typeI 7 1 244, .mod11, .mod13, .mod13, .divTimes 31, .mod13,
  .mod13, .mod11, .divPlus 47, .mod11, .mod11, .composite 151,
  .mod11, .typeI 7 1 34, .composite 23, .mod13, .mod13, .composite 31,
  .mod11, .mod13, .mod11, .mod11, .composite 283, .mod11,
  .divPlus 107, .divTimes 23, .divPlus 19, .divTimes 43, .mod13, .mod11,
  .composite 359, .mod11, .mod11, .composite 67, .mod11, .divTimes 31,
  .typeI 11 1 5169, .composite 23, .composite 17, .typeI 3 1 59, .mod11, .mod13,
  .mod11, .mod11, .mod13, .mod11
]

private theorem reject_169_100 (k : ℕ) (hk : k < 100) : ¬ Good (84169 + 840*k) := by
  have hc : checkRows 84169 rows_169_100 = true := by decide +kernel
  have hl : rows_169_100.length = 100 := by decide +kernel
  exact rows_sound rows_169_100 84169 k hc (by rw [hl]; exact hk)

private def rows_169_200 : List Row := [
  .divPlus 43, .typeI 7 1 34, .divTimes 23, .divPlus 131, .typeI 7 1 146, .mod11,
  .divPlus 23, .mod11, .mod11, .mod13, .mod11, .mod13,
  .mod13, .divPlus 79, .composite 23, .composite 41, .mod11, .composite 43,
  .mod11, .mod11, .divTimes 31, .mod11, .mod13, .composite 433,
  .mod13, .mod13, .divPlus 139, .mod11, .typeI 23 1 68, .mod11,
  .mod11, .composite 157, .mod11, .composite 31, .mod13, .mod13,
  .typeI 43 1 859, .mod13, .mod11, .divPlus 67, .mod11, .mod11,
  .divPlus 31, .mod11, .divTimes 139, .composite 59, .composite 73, .mod13,
  .mod13, .mod11, .mod13, .mod11, .mod11, .divTimes 107,
  .mod11, .composite 463, .divPlus 19, .divPlus 71, .composite 107, .composite 239,
  .mod11, .mod13, .mod11, .mod11, .mod13, .mod11,
  .divPlus 103, .divTimes 43, .typeI 7 1 41, .typeI 7 1 34, .divPlus 59, .mod11,
  .composite 373, .mod11, .mod11, .divPlus 19, .mod11, .mod13,
  .typeI 7 1 76, .typeI 11 1 219, .typeI 15 1 1979, .divPlus 199, .mod11, .composite 23,
  .mod11, .mod11, .mod13, .mod11, .composite 109, .mod13,
  .mod13, .composite 331, .divPlus 79, .mod11, .divPlus 19, .mod11,
  .mod11, .composite 41, .mod11, .mod13
]

private theorem reject_169_200 (k : ℕ) (hk : k < 100) : ¬ Good (168169 + 840*k) := by
  have hc : checkRows 168169 rows_169_200 = true := by decide +kernel
  have hl : rows_169_200.length = 100 := by decide +kernel
  exact rows_sound rows_169_200 168169 k hc (by rw [hl]; exact hk)

private def rows_169_300 : List Row := [
  .mod13, .composite 503, .mod13, .mod13, .mod11, .typeI 3 1 47,
  .mod11, .mod11, .divTimes 19, .mod11, .divTimes 43, .composite 17,
  .mod13, .mod13, .composite 19, .mod11, .mod13, .mod11,
  .mod11, .composite 73, .mod11, .divPlus 23, .composite 89, .divPlus 83,
  .divTimes 59, .mod13, .mod11, .divTimes 19, .mod11, .mod11,
  .composite 79, .mod11, .divPlus 19, .composite 19, .divPlus 131, .divPlus 31,
  .typeI 3 1 23, .mod11, .mod13, .mod11, .mod11, .mod13,
  .mod11, .composite 29, .divPlus 23, .composite 17, .divTimes 19, .typeI 11 1 65,
  .mod11, .typeI 3 1 17, .mod11, .mod11, .mod13, .mod11,
  .mod13, .mod13, .composite 547, .composite 31, .typeI 31 1 27434, .mod11,
  .divTimes 107, .mod11, .mod11, .divTimes 23, .mod11, .mod13,
  .divPlus 31, .mod13, .mod13, .divPlus 103, .mod11, .divPlus 79,
  .mod11, .mod11, .typeI 11 1 285, .mod11, .composite 251, .mod13,
  .mod13, .composite 17, .mod13, .mod11, .composite 37, .mod11,
  .mod11, .divPlus 223, .mod11, .typeI 3 1 83, .divPlus 59, .divPlus 19,
  .mod13, .mod13, .mod11, .mod13, .mod11, .mod11,
  .divTimes 43, .mod11, .composite 23, .divPlus 71
]

private theorem reject_169_300 (k : ℕ) (hk : k < 100) : ¬ Good (252169 + 840*k) := by
  have hc : checkRows 252169 rows_169_300 = true := by decide +kernel
  have hl : rows_169_300.length = 100 := by decide +kernel
  exact rows_sound rows_169_300 252169 k hc (by rw [hl]; exact hk)

private def rows_169_400 : List Row := [
  .divPlus 379, .divTimes 307, .composite 131, .mod11, .mod13, .mod11,
  .mod11, .mod13, .mod11, .divTimes 23, .composite 587, .composite 89,
  .divTimes 71, .divPlus 23, .mod11, .divPlus 43, .mod11, .mod11,
  .typeI 15 1 18554, .mod11, .mod13, .composite 23, .divTimes 19, .composite 83,
  .divTimes 431, .mod11, .divPlus 127, .mod11, .mod11, .mod13,
  .mod11, .composite 281, .mod13, .mod13, .composite 569, .typeI 31 5 88,
  .mod11, .divTimes 31, .mod11, .mod11, .divPlus 67, .mod11,
  .mod13, .mod13, .divPlus 47, .mod13, .mod13, .mod11,
  .divTimes 163, .mod11, .mod11, .typeI 3 1 17, .mod11, .composite 617,
  .typeI 3 1 53, .mod13, .mod13, .typeI 3 1 113, .mod11, .mod13,
  .mod11, .mod11, .composite 199, .mod11, .divTimes 227, .divPlus 19,
  .composite 19, .divTimes 107, .mod13, .mod11, .divPlus 71, .mod11,
  .mod11, .divTimes 271, .mod11, .divTimes 67, .divPlus 607, .typeI 11 1 65,
  .divTimes 23, .divPlus 383, .mod11, .mod13, .mod11, .mod11,
  .mod13, .mod11, .composite 149, .composite 61, .divTimes 199, .divPlus 83,
  .divPlus 31, .mod11, .composite 643, .mod11, .mod11, .mod13,
  .mod11, .mod13, .mod13, .divPlus 107
]

private theorem reject_169_400 (k : ℕ) (hk : k < 100) : ¬ Good (336169 + 840*k) := by
  have hc : checkRows 336169 rows_169_400 = true := by decide +kernel
  have hl : rows_169_400.length = 100 := by decide +kernel
  exact rows_sound rows_169_400 336169 k hc (by rw [hl]; exact hk)

private def rows_169_500 : List Row := [
  .composite 89, .divPlus 43, .mod11, .divPlus 19, .mod11, .mod11,
  .divPlus 59, .mod11, .mod13, .composite 619, .mod13, .mod13,
  .divTimes 1063, .mod11, .typeI 7 1 41, .mod11, .mod11, .divPlus 479,
  .mod11, .composite 257, .mod13, .mod13, .divPlus 19, .mod13,
  .mod11, .divTimes 43, .mod11, .mod11, .divPlus 23, .mod11,
  .divTimes 31, .divPlus 239, .composite 17, .mod13, .mod13, .mod11,
  .mod13, .mod11, .mod11, .composite 673, .mod11, .divPlus 19,
  .divPlus 419, .composite 31, .divPlus 43, .composite 157, .mod11, .mod13,
  .mod11, .mod11, .mod13, .mod11, .divPlus 31, .divPlus 127,
  .divPlus 151, .divTimes 19, .typeI 3 1 29, .mod11, .typeI 7 1 34, .mod11,
  .mod11, .divPlus 599, .mod11, .mod13, .typeI 11 1 285, .divPlus 59,
  .composite 17, .divPlus 523, .mod11, .divPlus 647, .mod11, .mod11,
  .mod13, .mod11, .divPlus 23, .mod13, .mod13, .composite 311,
  .typeI 7 1 412, .mod11, .composite 19, .mod11, .mod11, .divPlus 31,
  .mod11, .mod13, .mod13, .divPlus 43, .mod13, .mod13,
  .mod11, .typeI 11 1 131, .mod11, .mod11, .typeI 7 1 139, .mod11
]

private theorem reject_169_500 (k : ℕ) (hk : k < 96) : ¬ Good (420169 + 840*k) := by
  have hc : checkRows 420169 rows_169_500 = true := by decide +kernel
  have hl : rows_169_500.length = 96 := by decide +kernel
  exact rows_sound rows_169_500 420169 k hc (by rw [hl]; exact hk)

private theorem reject_169 (k : ℕ) (hk : k < 596) : ¬ Good (169 + 840*k) := by
  by_cases h0 : k < 100
  · exact reject_169_0 k h0
  by_cases h100 : k < 200
  · have h := reject_169_100 (k - 100) (by omega)
    have he : 169 + 840*k = 84169 + 840*(k-100) := by omega
    rw [he]
    exact h
  by_cases h200 : k < 300
  · have h := reject_169_200 (k - 200) (by omega)
    have he : 169 + 840*k = 168169 + 840*(k-200) := by omega
    rw [he]
    exact h
  by_cases h300 : k < 400
  · have h := reject_169_300 (k - 300) (by omega)
    have he : 169 + 840*k = 252169 + 840*(k-300) := by omega
    rw [he]
    exact h
  by_cases h400 : k < 500
  · have h := reject_169_400 (k - 400) (by omega)
    have he : 169 + 840*k = 336169 + 840*(k-400) := by omega
    rw [he]
    exact h
  have h := reject_169_500 (k - 500) (by omega)
  have he : 169 + 840*k = 420169 + 840*(k-500) := by omega
  rw [he]
  exact h

private def rows_289_0 : List Row := [
  .composite 17, .mod11, .mod11, .composite 53, .mod11, .composite 67,
  .composite 73, .composite 31, .divTimes 23, .composite 47, .mod11, .mod13,
  .mod11, .mod11, .mod13, .mod11, .divPlus 31, .divPlus 19,
  .composite 19, .typeI 23 1 68, .composite 23, .mod11, .composite 137, .mod11,
  .mod11, .mod13, .mod11, .mod13, .mod13, .composite 157,
  .composite 71, .divTimes 19, .mod11, .divTimes 199, .mod11, .mod11,
  .divPlus 19, .mod11, .mod13, .typeI 7 1 76, .mod13, .mod13,
  .typeI 23 1 1149, .mod11, .composite 193, .mod11, .mod11, .divPlus 31,
  .mod11, .composite 181, .mod13, .mod13, .divTimes 83, .mod13,
  .mod11, .divPlus 19, .mod11, .mod11, .divPlus 23, .mod11,
  .divPlus 163, .composite 227, .divPlus 83, .mod13, .mod13, .mod11,
  .mod13, .mod11, .mod11, .divTimes 19, .mod11, .divTimes 59,
  .composite 67, .typeI 3 1 23, .divPlus 19, .divPlus 167, .mod11, .mod13,
  .mod11, .mod11, .mod13, .mod11, .composite 263, .typeI 11 1 1275,
  .typeI 7 1 2638, .divTimes 139, .composite 29, .mod11, .divPlus 47, .mod11,
  .mod11, .composite 277, .mod11, .mod13, .divTimes 359, .composite 283,
  .typeI 3 1 23, .divTimes 379, .mod11, .typeI 39 1 428
]

private theorem reject_289_0 (k : ℕ) (hk : k < 100) : ¬ Good (289 + 840*k) := by
  have hc : checkRows 289 rows_289_0 = true := by decide +kernel
  have hl : rows_289_0.length = 100 := by decide +kernel
  exact rows_sound rows_289_0 289 k hc (by rw [hl]; exact hk)

private def rows_289_100 : List Row := [
  .mod11, .mod11, .mod13, .mod11, .divPlus 23, .mod13,
  .mod13, .divTimes 19, .typeI 15 1 164, .mod11, .divTimes 499, .mod11,
  .mod11, .composite 19, .mod11, .mod13, .mod13, .composite 241,
  .mod13, .mod13, .mod11, .typeI 23 1 68, .mod11, .mod11,
  .divPlus 67, .mod11, .divPlus 211, .divPlus 23, .mod13, .mod13,
  .divPlus 223, .mod11, .mod13, .mod11, .mod11, .divPlus 47,
  .mod11, .composite 43, .divPlus 251, .composite 67, .divPlus 31, .mod13,
  .mod11, .composite 347, .mod11, .mod11, .divTimes 23, .mod11,
  .composite 353, .divTimes 31, .divPlus 19, .composite 19, .divTimes 47, .mod11,
  .mod13, .mod11, .mod11, .mod13, .mod11, .divTimes 67,
  .composite 367, .composite 313, .composite 31, .divPlus 43, .mod11, .typeI 3 1 23,
  .mod11, .mod11, .mod13, .mod11, .mod13, .mod13,
  .divTimes 227, .divPlus 23, .divTimes 191, .mod11, .composite 167, .mod11,
  .mod11, .divPlus 79, .mod11, .mod13, .divPlus 47, .mod13,
  .mod13, .divTimes 79, .mod11, .divTimes 43, .mod11, .mod11,
  .divPlus 127, .mod11, .divTimes 23, .mod13, .mod13, .typeI 27 17 5923,
  .mod13, .mod11, .typeI 11 1 615, .mod11
]

private theorem reject_289_100 (k : ℕ) (hk : k < 100) : ¬ Good (84289 + 840*k) := by
  have hc : checkRows 84289 rows_289_100 = true := by decide +kernel
  have hl : rows_289_100.length = 100 := by decide +kernel
  exact rows_sound rows_289_100 84289 k hc (by rw [hl]; exact hk)

private def rows_289_200 : List Row := [
  .mod11, .divTimes 167, .mod11, .typeI 19 13 139, .divTimes 151, .typeI 11 1 747,
  .mod13, .mod13, .mod11, .mod13, .mod11, .mod11,
  .composite 107, .mod11, .composite 401, .divTimes 23, .divPlus 263, .composite 79,
  .divTimes 83, .mod11, .mod13, .mod11, .mod11, .mod13,
  .mod11, .composite 73, .divPlus 19, .composite 19, .divPlus 83, .divPlus 47,
  .mod11, .composite 29, .mod11, .mod11, .composite 101, .mod11,
  .mod13, .composite 193, .divTimes 23, .divPlus 107, .divTimes 19, .mod11,
  .divPlus 23, .mod11, .mod11, .mod13, .mod11, .typeI 3 1 113,
  .mod13, .mod13, .composite 23, .typeI 31 1 154, .mod11, .divPlus 59,
  .mod11, .mod11, .typeI 7 1 146, .mod11, .mod13, .mod13,
  .divPlus 383, .mod13, .mod13, .mod11, .divPlus 19, .mod11,
  .mod11, .divPlus 71, .mod11, .composite 61, .divTimes 103, .mod13,
  .mod13, .divTimes 31, .mod11, .mod13, .mod11, .mod11,
  .divTimes 19, .mod11, .divTimes 71, .typeI 7 1 34, .composite 487, .divPlus 19,
  .mod13, .mod11, .composite 31, .mod11, .mod11, .composite 17,
  .mod11, .composite 41, .divPlus 43, .divTimes 47, .typeI 3 1 59, .divPlus 31,
  .mod11, .mod13, .mod11, .mod11
]

private theorem reject_289_200 (k : ℕ) (hk : k < 100) : ¬ Good (168289 + 840*k) := by
  have hc : checkRows 168289 rows_289_200 = true := by decide +kernel
  have hl : rows_289_200.length = 100 := by decide +kernel
  exact rows_sound rows_289_200 168289 k hc (by rw [hl]; exact hk)

private def rows_289_300 : List Row := [
  .mod13, .mod11, .divPlus 19, .composite 19, .divTimes 31, .typeI 7 1 76,
  .composite 17, .mod11, .divPlus 179, .mod11, .mod11, .mod13,
  .mod11, .mod13, .mod13, .typeI 3 1 101, .divTimes 19, .divPlus 127,
  .mod11, .composite 23, .mod11, .mod11, .composite 19, .mod11,
  .mod13, .divPlus 67, .mod13, .mod13, .composite 83, .mod11,
  .divTimes 23, .mod11, .mod11, .typeI 19 1 18733, .mod11, .divPlus 43,
  .mod13, .mod13, .divPlus 71, .mod13, .mod11, .composite 19,
  .mod11, .mod11, .typeI 3 1 17, .mod11, .divPlus 107, .divPlus 283,
  .composite 31, .mod13, .mod13, .mod11, .mod13, .mod11,
  .mod11, .divTimes 151, .mod11, .divPlus 23, .composite 241, .divPlus 19,
  .divTimes 67, .typeI 3 1 17, .mod11, .mod13, .mod11, .mod11,
  .mod13, .mod11, .divTimes 167, .composite 557, .divPlus 47, .divPlus 59,
  .divTimes 127, .mod11, .composite 17, .mod11, .mod11, .composite 563,
  .mod11, .mod13, .divPlus 23, .typeI 7 1 76, .typeI 11 1 285, .typeI 7 1 34,
  .mod11, .composite 47, .mod11, .mod11, .mod13, .mod11,
  .divPlus 131, .mod13, .mod13, .typeI 23 1 68, .divPlus 83, .mod11,
  .composite 577, .mod11, .mod11, .divTimes 23
]

private theorem reject_289_300 (k : ℕ) (hk : k < 100) : ¬ Good (252289 + 840*k) := by
  have hc : checkRows 252289 rows_289_300 = true := by decide +kernel
  have hl : rows_289_300.length = 100 := by decide +kernel
  exact rows_sound rows_289_300 252289 k hc (by rw [hl]; exact hk)

private def rows_289_400 : List Row := [
  .mod11, .mod13, .mod13, .divPlus 23, .mod13, .mod13,
  .mod11, .composite 67, .mod11, .mod11, .divTimes 647, .mod11,
  .typeI 3 1 17, .divPlus 103, .mod13, .mod13, .divPlus 19, .mod11,
  .mod13, .mod11, .mod11, .divPlus 43, .mod11, .divPlus 199,
  .typeI 7 1 10226, .divTimes 59, .divPlus 23, .mod13, .mod11, .typeI 3 1 17,
  .mod11, .mod11, .composite 47, .mod11, .divTimes 47, .divPlus 19,
  .composite 19, .typeI 15 1 3569, .composite 43, .mod11, .mod13, .mod11,
  .mod11, .mod13, .mod11, .divTimes 23, .divPlus 151, .composite 613,
  .typeI 27 1 377, .divPlus 23, .mod11, .composite 271, .mod11, .mod11,
  .mod13, .mod11, .mod13, .mod13, .composite 131, .divPlus 67,
  .typeI 7 1 2162, .mod11, .typeI 11 1 65, .mod11, .mod11, .typeI 15 1 29,
  .mod11, .mod13, .divTimes 19, .mod13, .mod13, .composite 281,
  .mod11, .divPlus 19, .mod11, .mod11, .divTimes 103, .mod11,
  .typeI 7 1 538, .mod13, .mod13, .divPlus 31, .mod13, .mod11,
  .divPlus 139, .mod11, .mod11, .divPlus 179, .mod11, .divPlus 59,
  .divTimes 31, .divPlus 271, .mod13, .mod13, .mod11, .mod13,
  .mod11, .mod11, .composite 647, .mod11
]

private theorem reject_289_400 (k : ℕ) (hk : k < 100) : ¬ Good (336289 + 840*k) := by
  have hc : checkRows 336289 rows_289_400 = true := by decide +kernel
  have hl : rows_289_400.length = 100 := by decide +kernel
  exact rows_sound rows_289_400 336289 k hc (by rw [hl]; exact hk)

private def rows_289_500 : List Row := [
  .composite 157, .divTimes 79, .divTimes 139, .divPlus 563, .divTimes 1019, .mod11,
  .mod13, .mod11, .mod11, .mod13, .mod11, .divPlus 19,
  .divPlus 31, .composite 61, .divTimes 23, .composite 227, .mod11, .composite 73,
  .mod11, .mod11, .composite 337, .mod11, .mod13, .composite 59,
  .composite 43, .divTimes 19, .divPlus 67, .mod11, .divPlus 347, .mod11,
  .mod11, .mod13, .mod11, .composite 53, .mod13, .mod13,
  .typeI 7 1 34, .divTimes 23, .mod11, .divTimes 311, .mod11, .mod11,
  .composite 103, .mod11, .mod13, .mod13, .divPlus 547, .mod13,
  .mod13, .mod11, .divPlus 43, .mod11, .mod11, .typeI 7 1 34,
  .mod11, .composite 683, .divTimes 191, .mod13, .mod13, .typeI 11 1 153,
  .mod11, .mod13, .mod11, .mod11, .divPlus 23, .mod11,
  .typeI 11 1 65, .composite 43, .divPlus 19, .composite 19, .mod13, .mod11,
  .composite 23, .mod11, .mod11, .divTimes 47, .mod11, .divTimes 223,
  .composite 17, .divTimes 103, .divTimes 79, .typeI 15 1 29, .mod11, .mod13,
  .mod11, .mod11, .mod13, .mod11, .composite 19, .divTimes 271,
  .divTimes 383, .composite 251, .composite 181, .mod11, .composite 433, .above
]

private theorem reject_289_500 (k : ℕ) (hk : k < 96) : ¬ Good (420289 + 840*k) := by
  have hc : checkRows 420289 rows_289_500 = true := by decide +kernel
  have hl : rows_289_500.length = 96 := by decide +kernel
  exact rows_sound rows_289_500 420289 k hc (by rw [hl]; exact hk)

private theorem reject_289 (k : ℕ) (hk : k < 596) : ¬ Good (289 + 840*k) := by
  by_cases h0 : k < 100
  · exact reject_289_0 k h0
  by_cases h100 : k < 200
  · have h := reject_289_100 (k - 100) (by omega)
    have he : 289 + 840*k = 84289 + 840*(k-100) := by omega
    rw [he]
    exact h
  by_cases h200 : k < 300
  · have h := reject_289_200 (k - 200) (by omega)
    have he : 289 + 840*k = 168289 + 840*(k-200) := by omega
    rw [he]
    exact h
  by_cases h300 : k < 400
  · have h := reject_289_300 (k - 300) (by omega)
    have he : 289 + 840*k = 252289 + 840*(k-300) := by omega
    rw [he]
    exact h
  by_cases h400 : k < 500
  · have h := reject_289_400 (k - 400) (by omega)
    have he : 289 + 840*k = 336289 + 840*(k-400) := by omega
    rw [he]
    exact h
  have h := reject_289_500 (k - 500) (by omega)
  have he : 289 + 840*k = 420289 + 840*(k-500) := by omega
  rw [he]
  exact h

private def rows_361_0 : List Row := [
  .common 5, .divTimes 31, .mod13, .mod11, .common 5, .mod11,
  .mod11, .common 5, .mod11, .common 5, .divTimes 43, .common 5,
  .common 5, .divTimes 19, .mod11, .mod13, .mod11, .mod11,
  .mod13, .mod11, .common 5, .common 5, .common 5, .divPlus 31,
  .common 5, .mod11, .common 5, .mod11, .mod11, .mod13,
  .mod11, .mod13, .mod13, .common 5, .common 5, .common 5,
  .mod11, .divPlus 19, .mod11, .mod11, .common 5, .mod11,
  .mod13, .common 5, .mod13, .mod13, .common 5, .mod11,
  .divPlus 79, .mod11, .mod11, .divTimes 19, .mod11, .divPlus 47,
  .mod13, .mod13, .divPlus 19, .mod13, .mod11, .common 5,
  .mod11, .mod11, .common 5, .mod11, .common 5, .common 5,
  .common 5, .mod13, .mod13, .mod11, .mod13, .mod11,
  .mod11, .divTimes 71, .mod11, .divPlus 19, .common 5, .common 5,
  .divTimes 83, .common 5, .mod11, .mod13, .mod11, .mod11,
  .mod13, .mod11, .common 5, .common 5, .divPlus 83, .divTimes 19,
  .divTimes 67, .mod11, .divTimes 179, .mod11, .mod11, .common 5,
  .mod11, .mod13, .divPlus 23, .common 5
]

private theorem reject_361_0 (k : ℕ) (hk : k < 100) : ¬ Good (361 + 840*k) := by
  have hc : checkRows 361 rows_361_0 = true := by decide +kernel
  have hl : rows_361_0.length = 100 := by decide +kernel
  exact rows_sound rows_361_0 361 k hc (by rw [hl]; exact hk)

private def rows_361_100 : List Row := [
  .divPlus 47, .common 5, .mod11, .common 5, .mod11, .mod11,
  .mod13, .mod11, .divTimes 19, .mod13, .mod13, .divTimes 103,
  .common 5, .mod11, .divTimes 131, .mod11, .mod11, .divTimes 23,
  .mod11, .mod13, .mod13, .divPlus 23, .mod13, .mod13,
  .mod11, .divTimes 31, .mod11, .mod11, .common 5, .mod11,
  .common 5, .divPlus 71, .mod13, .mod13, .common 5, .mod11,
  .mod13, .mod11, .mod11, .divTimes 43, .mod11, .common 5,
  .common 5, .common 5, .divPlus 23, .mod13, .mod11, .divPlus 31,
  .mod11, .mod11, .divPlus 127, .mod11, .common 5, .common 5,
  .common 5, .common 5, .divTimes 31, .mod11, .mod13, .mod11,
  .mod11, .mod13, .mod11, .divTimes 23, .divTimes 47, .divTimes 19,
  .common 5, .divPlus 23, .mod11, .common 5, .mod11, .mod11,
  .mod13, .mod11, .mod13, .mod13, .common 5, .common 5,
  .divPlus 31, .mod11, .common 5, .mod11, .mod11, .common 5,
  .mod11, .mod13, .divTimes 23, .mod13, .mod13, .divPlus 19,
  .mod11, .common 5, .mod11, .mod11, .divPlus 47, .mod11,
  .common 5, .mod13, .mod13, .common 5
]

private theorem reject_361_100 (k : ℕ) (hk : k < 100) : ¬ Good (84361 + 840*k) := by
  have hc : checkRows 84361 rows_361_100 = true := by decide +kernel
  have hl : rows_361_100.length = 100 := by decide +kernel
  exact rows_sound rows_361_100 84361 k hc (by rw [hl]; exact hk)

private def rows_361_200 : List Row := [
  .mod13, .mod11, .divPlus 71, .mod11, .mod11, .divTimes 127,
  .mod11, .common 5, .divPlus 19, .divPlus 31, .mod13, .mod13,
  .mod11, .mod13, .mod11, .mod11, .common 5, .mod11,
  .divTimes 31, .common 5, .divTimes 167, .common 5, .divTimes 19, .mod11,
  .mod13, .mod11, .mod11, .mod13, .mod11, .common 5,
  .common 5, .divPlus 59, .divTimes 23, .common 5, .mod11, .common 5,
  .mod11, .mod11, .common 5, .mod11, .mod13, .divPlus 47,
  .common 5, .common 5, .divPlus 43, .mod11, .divPlus 19, .mod11,
  .mod11, .mod13, .mod11, .common 5, .mod13, .mod13,
  .divPlus 83, .divTimes 23, .mod11, .common 5, .mod11, .mod11,
  .divTimes 19, .mod11, .mod13, .mod13, .common 5, .mod13,
  .mod13, .mod11, .divTimes 43, .mod11, .mod11, .divPlus 31,
  .mod11, .divPlus 71, .common 5, .mod13, .mod13, .divPlus 127,
  .mod11, .mod13, .mod11, .mod11, .divPlus 23, .mod11,
  .divPlus 19, .divPlus 79, .divTimes 71, .divPlus 43, .mod13, .mod11,
  .divPlus 59, .mod11, .mod11, .common 5, .mod11, .common 5,
  .common 5, .divPlus 107, .divTimes 19, .divTimes 311
]

private theorem reject_361_200 (k : ℕ) (hk : k < 100) : ¬ Good (168361 + 840*k) := by
  have hc : checkRows 168361 rows_361_200 = true := by decide +kernel
  have hl : rows_361_200.length = 100 := by decide +kernel
  exact rows_sound rows_361_200 168361 k hc (by rw [hl]; exact hk)

private def rows_361_300 : List Row := [
  .mod11, .mod13, .mod11, .mod11, .mod13, .mod11,
  .common 5, .common 5, .common 5, .common 5, .common 5, .mod11,
  .common 5, .mod11, .mod11, .mod13, .mod11, .mod13,
  .mod13, .common 5, .common 5, .common 5, .mod11, .divPlus 67,
  .mod11, .mod11, .common 5, .mod11, .mod13, .common 5,
  .mod13, .mod13, .divTimes 127, .mod11, .common 5, .mod11,
  .mod11, .divPlus 83, .mod11, .common 5, .mod13, .mod13,
  .divTimes 31, .mod13, .mod11, .divPlus 131, .mod11, .mod11,
  .common 5, .mod11, .common 5, .divPlus 23, .divTimes 47, .mod13,
  .mod13, .mod11, .mod13, .mod11, .mod11, .common 5,
  .mod11, .common 5, .common 5, .common 5, .divPlus 31, .common 5,
  .mod11, .mod13, .mod11, .mod11, .mod13, .mod11,
  .divTimes 107, .divPlus 43, .divPlus 23, .common 5, .divTimes 131, .mod11,
  .common 5, .mod11, .mod11, .common 5, .mod11, .mod13,
  .common 5, .common 5, .common 5, .divTimes 167, .mod11, .common 5,
  .mod11, .mod11, .mod13, .mod11, .common 5, .mod13,
  .mod13, .divPlus 23, .divPlus 19, .mod11
]

private theorem reject_361_300 (k : ℕ) (hk : k < 100) : ¬ Good (252361 + 840*k) := by
  have hc : checkRows 252361 rows_361_300 = true := by decide +kernel
  have hl : rows_361_300.length = 100 := by decide +kernel
  exact rows_sound rows_361_300 252361 k hc (by rw [hl]; exact hk)

private def rows_361_400 : List Row := [
  .common 5, .mod11, .mod11, .divTimes 59, .mod11, .mod13,
  .mod13, .common 5, .mod13, .mod13, .mod11, .divTimes 151,
  .mod11, .mod11, .common 5, .mod11, .divPlus 43, .divPlus 19,
  .mod13, .mod13, .divPlus 23, .mod11, .mod13, .mod11,
  .mod11, .divTimes 67, .mod11, .common 5, .divPlus 167, .divPlus 47,
  .common 5, .mod13, .mod11, .common 5, .mod11, .mod11,
  .divPlus 19, .mod11, .common 5, .divTimes 23, .divTimes 43, .common 5,
  .divPlus 239, .mod11, .mod13, .mod11, .mod11, .mod13,
  .mod11, .divTimes 79, .divTimes 19, .common 5, .common 5, .common 5,
  .mod11, .divPlus 19, .mod11, .mod11, .mod13, .mod11,
  .mod13, .mod13, .divTimes 23, .common 5, .common 5, .mod11,
  .divPlus 23, .mod11, .mod11, .divTimes 19, .mod11, .mod13,
  .divPlus 139, .mod13, .mod13, .common 5, .mod11, .common 5,
  .mod11, .mod11, .common 5, .mod11, .common 5, .mod13,
  .mod13, .divTimes 23, .mod13, .mod11, .divPlus 31, .mod11,
  .mod11, .common 5, .mod11, .divPlus 19, .common 5, .common 5,
  .mod13, .mod13, .mod11, .mod13
]

private theorem reject_361_400 (k : ℕ) (hk : k < 100) : ¬ Good (336361 + 840*k) := by
  have hc : checkRows 336361 rows_361_400 = true := by decide +kernel
  have hl : rows_361_400.length = 100 := by decide +kernel
  exact rows_sound rows_361_400 336361 k hc (by rw [hl]; exact hk)

private def rows_361_500 : List Row := [
  .mod11, .mod11, .divPlus 43, .mod11, .common 5, .common 5,
  .common 5, .divPlus 163, .divTimes 23, .mod11, .mod13, .mod11,
  .mod11, .mod13, .mod11, .common 5, .common 5, .divTimes 463,
  .divPlus 251, .divPlus 31, .mod11, .divTimes 59, .mod11, .mod11,
  .divPlus 67, .mod11, .mod13, .common 5, .divTimes 31, .common 5,
  .common 5, .mod11, .common 5, .mod11, .mod11, .mod13,
  .mod11, .common 5, .mod13, .mod13, .divTimes 47, .common 5,
  .mod11, .common 5, .mod11, .mod11, .common 5, .mod11,
  .mod13, .mod13, .divPlus 19, .mod13, .mod13, .mod11,
  .divTimes 23, .mod11, .mod11, .divPlus 71, .mod11, .divTimes 31,
  .common 5, .mod13, .mod13, .divPlus 103, .mod11, .mod13,
  .mod11, .mod11, .common 5, .mod11, .divPlus 47, .common 5,
  .common 5, .common 5, .mod13, .mod11, .divTimes 83, .mod11,
  .mod11, .common 5, .mod11, .divPlus 23, .common 5, .divTimes 19,
  .common 5, .divPlus 59, .mod11, .mod13, .mod11, .mod11,
  .mod13, .mod11, .common 5, .common 5, .common 5, .above
]

private theorem reject_361_500 (k : ℕ) (hk : k < 96) : ¬ Good (420361 + 840*k) := by
  have hc : checkRows 420361 rows_361_500 = true := by decide +kernel
  have hl : rows_361_500.length = 96 := by decide +kernel
  exact rows_sound rows_361_500 420361 k hc (by rw [hl]; exact hk)

private theorem reject_361 (k : ℕ) (hk : k < 596) : ¬ Good (361 + 840*k) := by
  by_cases h0 : k < 100
  · exact reject_361_0 k h0
  by_cases h100 : k < 200
  · have h := reject_361_100 (k - 100) (by omega)
    have he : 361 + 840*k = 84361 + 840*(k-100) := by omega
    rw [he]
    exact h
  by_cases h200 : k < 300
  · have h := reject_361_200 (k - 200) (by omega)
    have he : 361 + 840*k = 168361 + 840*(k-200) := by omega
    rw [he]
    exact h
  by_cases h300 : k < 400
  · have h := reject_361_300 (k - 300) (by omega)
    have he : 361 + 840*k = 252361 + 840*(k-300) := by omega
    rw [he]
    exact h
  by_cases h400 : k < 500
  · have h := reject_361_400 (k - 400) (by omega)
    have he : 361 + 840*k = 336361 + 840*(k-400) := by omega
    rw [he]
    exact h
  have h := reject_361_500 (k - 500) (by omega)
  have he : 361 + 840*k = 420361 + 840*(k-500) := by omega
  rw [he]
  exact h

private def rows_529_0 : List Row := [
  .composite 23, .composite 37, .composite 47, .divPlus 43, .divTimes 47, .mod11,
  .typeI 31 5 26, .mod11, .mod11, .divTimes 19, .mod11, .mod13,
  .composite 103, .composite 107, .divPlus 19, .divPlus 23, .mod11, .composite 59,
  .mod11, .mod11, .mod13, .mod11, .typeI 3 1 53, .mod13,
  .mod13, .typeI 15 1 74, .typeI 15 1 134, .mod11, .divPlus 67, .mod11,
  .mod11, .composite 163, .mod11, .mod13, .mod13, .composite 173,
  .mod13, .mod13, .mod11, .typeI 11 1 1077, .mod11, .mod11,
  .divPlus 59, .mod11, .typeI 11 1 87, .divTimes 139, .mod13, .mod13,
  .typeI 7 1 62, .mod11, .mod13, .mod11, .mod11, .divTimes 367,
  .mod11, .composite 83, .divTimes 179, .divTimes 23, .composite 17, .mod13,
  .mod11, .divPlus 23, .mod11, .mod11, .composite 233, .mod11,
  .divPlus 223, .divTimes 223, .typeI 7 1 146, .divTimes 31, .divTimes 43, .mod11,
  .mod13, .mod11, .mod11, .mod13, .mod11, .composite 61,
  .composite 257, .divPlus 151, .divTimes 23, .divPlus 47, .mod11, .divPlus 163,
  .mod11, .mod11, .mod13, .mod11, .mod13, .mod13,
  .divPlus 19, .divPlus 31, .composite 17, .mod11, .composite 29, .mod11,
  .mod11, .typeI 31 5 26, .mod11, .mod13
]

private theorem reject_529_0 (k : ℕ) (hk : k < 100) : ¬ Good (529 + 840*k) := by
  have hc : checkRows 529 rows_529_0 = true := by decide +kernel
  have hl : rows_529_0.length = 100 := by decide +kernel
  exact rows_sound rows_529_0 529 k hc (by rw [hl]; exact hk)

private def rows_529_100 : List Row := [
  .divTimes 31, .mod13, .mod13, .divPlus 263, .mod11, .typeI 15 1 2279,
  .mod11, .mod11, .typeI 23 1 206, .mod11, .divPlus 199, .mod13,
  .mod13, .divTimes 43, .mod13, .mod11, .composite 313, .mod11,
  .mod11, .composite 317, .mod11, .divPlus 83, .divPlus 31, .divTimes 19,
  .mod13, .mod13, .mod11, .mod13, .mod11, .mod11,
  .divPlus 23, .mod11, .divPlus 43, .typeI 3 1 29, .typeI 3 1 89, .composite 59,
  .typeI 15 1 74, .mod11, .mod13, .mod11, .mod11, .mod13,
  .mod11, .composite 17, .composite 31, .divPlus 71, .typeI 11 1 65, .divPlus 19,
  .mod11, .divTimes 23, .mod11, .mod11, .divTimes 103, .mod11,
  .mod13, .divPlus 239, .divTimes 43, .typeI 31 1 5765, .divTimes 71, .mod11,
  .divPlus 59, .mod11, .mod11, .mod13, .mod11, .composite 373,
  .mod13, .mod13, .divTimes 443, .composite 89, .mod11, .typeI 7 1 188,
  .mod11, .mod11, .composite 383, .mod11, .mod13, .mod13,
  .composite 181, .mod13, .mod13, .mod11, .typeI 19 7 2539, .mod11,
  .mod11, .divPlus 19, .mod11, .composite 397, .typeI 7 1 14594, .mod13,
  .mod13, .typeI 3 1 23, .mod11, .mod13, .mod11, .mod11,
  .divTimes 79, .mod11, .typeI 3 1 17, .divPlus 23
]

private theorem reject_529_100 (k : ℕ) (hk : k < 100) : ¬ Good (84529 + 840*k) := by
  have hc : checkRows 84529 rows_529_100 = true := by decide +kernel
  have hl : rows_529_100.length = 100 := by decide +kernel
  exact rows_sound rows_529_100 84529 k hc (by rw [hl]; exact hk)

private def rows_529_200 : List Row := [
  .composite 127, .divTimes 191, .mod13, .mod11, .divPlus 19, .mod11,
  .mod11, .composite 23, .mod11, .typeI 7 1 41, .composite 29, .composite 17,
  .typeI 7 1 2386, .composite 139, .mod11, .mod13, .mod11, .mod11,
  .mod13, .mod11, .divTimes 859, .composite 83, .divPlus 23, .divPlus 19,
  .divTimes 31, .mod11, .divPlus 127, .mod11, .mod11, .mod13,
  .mod11, .mod13, .mod13, .composite 443, .typeI 3 1 53, .divTimes 179,
  .mod11, .divTimes 19, .mod11, .mod11, .divPlus 131, .mod11,
  .mod13, .composite 19, .mod13, .mod13, .divPlus 31, .mod11,
  .composite 457, .mod11, .mod11, .divTimes 211, .mod11, .composite 23,
  .mod13, .mod13, .divTimes 19, .mod13, .mod11, .composite 467,
  .mod11, .mod11, .composite 17, .mod11, .divTimes 23, .typeI 3 1 71,
  .typeI 3 1 17, .mod13, .mod13, .mod11, .mod13, .mod11,
  .mod11, .divTimes 59, .mod11, .divTimes 19, .composite 23, .divPlus 31,
  .divPlus 59, .divTimes 271, .mod11, .mod13, .mod11, .mod11,
  .mod13, .mod11, .divTimes 31, .divPlus 71, .typeI 7 1 34, .divPlus 223,
  .divTimes 151, .mod11, .composite 409, .mod11, .mod11, .divPlus 103,
  .mod11, .mod13, .composite 53, .divPlus 19
]

private theorem reject_529_200 (k : ℕ) (hk : k < 100) : ¬ Good (168529 + 840*k) := by
  have hc : checkRows 168529 rows_529_200 = true := by decide +kernel
  have hl : rows_529_200.length = 100 := by decide +kernel
  exact rows_sound rows_529_200 168529 k hc (by rw [hl]; exact hk)

private def rows_529_300 : List Row := [
  .divTimes 71, .typeI 15 1 23174, .mod11, .typeI 3 1 197, .mod11, .mod11,
  .mod13, .mod11, .divPlus 31, .mod13, .mod13, .composite 67,
  .composite 59, .mod11, .divPlus 23, .mod11, .mod11, .divPlus 251,
  .mod11, .mod13, .mod13, .composite 43, .mod13, .mod13,
  .mod11, .composite 523, .mod11, .mod11, .divTimes 43, .mod11,
  .composite 17, .divTimes 67, .mod13, .mod13, .composite 37, .mod11,
  .mod13, .mod11, .mod11, .divPlus 31, .mod11, .composite 347,
  .composite 449, .typeI 7 1 482, .typeI 7 1 1154, .mod13, .mod11, .divPlus 43,
  .mod11, .mod11, .typeI 11 1 439, .mod11, .composite 139, .divPlus 127,
  .divTimes 79, .composite 29, .divPlus 19, .mod11, .mod13, .mod11,
  .mod11, .mod13, .mod11, .divPlus 47, .composite 17, .typeI 3 1 29,
  .divPlus 263, .typeI 11 1 65, .mod11, .typeI 19 1 3571, .mod11, .mod11,
  .mod13, .mod11, .mod13, .mod13, .composite 19, .typeI 15 1 16754,
  .divTimes 239, .mod11, .divTimes 47, .mod11, .mod11, .divPlus 23,
  .mod11, .mod13, .composite 79, .mod13, .mod13, .divTimes 19,
  .mod11, .divTimes 59, .mod11, .mod11, .divPlus 19, .mod11,
  .divPlus 59, .mod13, .mod13, .typeI 31 2 29
]

private theorem reject_529_300 (k : ℕ) (hk : k < 100) : ¬ Good (252529 + 840*k) := by
  have hc : checkRows 252529 rows_529_300 = true := by decide +kernel
  have hl : rows_529_300.length = 100 := by decide +kernel
  exact rows_sound rows_529_300 252529 k hc (by rw [hl]; exact hk)

private def rows_529_400 : List Row := [
  .mod13, .mod11, .divTimes 23, .mod11, .mod11, .composite 71,
  .mod11, .composite 43, .divTimes 19, .divPlus 163, .mod13, .mod13,
  .mod11, .mod13, .mod11, .mod11, .composite 269, .mod11,
  .composite 593, .typeI 3 1 17, .divTimes 367, .typeI 3 1 23, .typeI 3 1 449, .mod11,
  .mod13, .mod11, .mod11, .mod13, .mod11, .divPlus 23,
  .divPlus 67, .typeI 15 1 1109, .divPlus 19, .divPlus 43, .mod11, .typeI 7 1 76,
  .mod11, .mod11, .composite 607, .mod11, .mod13, .divTimes 31,
  .divTimes 71, .divTimes 83, .divPlus 139, .mod11, .divTimes 19, .mod11,
  .mod11, .mod13, .mod11, .divPlus 19, .mod13, .mod13,
  .divTimes 467, .divPlus 59, .mod11, .divPlus 47, .mod11, .mod11,
  .composite 23, .mod11, .mod13, .mod13, .typeI 11 1 153, .mod13,
  .mod13, .mod11, .divPlus 107, .mod11, .mod11, .divTimes 23,
  .mod11, .divPlus 191, .divTimes 47, .mod13, .mod13, .typeI 3 1 131,
  .mod11, .mod13, .mod11, .mod11, .composite 37, .mod11,
  .divTimes 19, .divPlus 503, .typeI 19 1 721, .divTimes 167, .mod13, .mod11,
  .composite 19, .mod11, .mod11, .composite 43, .mod11, .composite 263,
  .divTimes 227, .divPlus 67, .divPlus 23, .composite 283
]

private theorem reject_529_400 (k : ℕ) (hk : k < 100) : ¬ Good (336529 + 840*k) := by
  have hc : checkRows 336529 rows_529_400 = true := by decide +kernel
  have hl : rows_529_400.length = 100 := by decide +kernel
  exact rows_sound rows_529_400 336529 k hc (by rw [hl]; exact hk)

private def rows_529_500 : List Row := [
  .mod11, .mod13, .mod11, .mod11, .mod13, .mod11,
  .divPlus 79, .composite 653, .divPlus 19, .divTimes 59, .composite 53, .mod11,
  .divPlus 223, .mod11, .mod11, .mod13, .mod11, .mod13,
  .mod13, .divPlus 43, .composite 163, .divPlus 23, .mod11, .typeI 11 1 65,
  .mod11, .mod11, .divTimes 83, .mod11, .mod13, .composite 23,
  .mod13, .mod13, .divPlus 151, .mod11, .divTimes 31, .mod11,
  .mod11, .typeI 7 1 41, .mod11, .typeI 3 1 29, .mod13, .mod13,
  .typeI 23 2 573, .mod13, .mod11, .composite 677, .mod11, .mod11,
  .composite 59, .mod11, .divTimes 271, .divPlus 47, .composite 23, .mod13,
  .mod13, .mod11, .mod13, .mod11, .mod11, .typeI 3 1 23,
  .mod11, .typeI 19 1 113, .divPlus 43, .divTimes 23, .divPlus 67, .divPlus 19,
  .mod11, .mod13, .mod11, .mod11, .mod13, .mod11,
  .divPlus 163, .divPlus 59, .typeI 35 27 8233, .divPlus 107, .divTimes 307, .mod11,
  .composite 31, .mod11, .mod11, .composite 127, .mod11, .mod13,
  .divPlus 19, .divPlus 79, .divPlus 571, .divPlus 31, .mod11, .divPlus 179,
  .mod11, .mod11, .mod13, .mod11, .composite 307, .above
]

private theorem reject_529_500 (k : ℕ) (hk : k < 96) : ¬ Good (420529 + 840*k) := by
  have hc : checkRows 420529 rows_529_500 = true := by decide +kernel
  have hl : rows_529_500.length = 96 := by decide +kernel
  exact rows_sound rows_529_500 420529 k hc (by rw [hl]; exact hk)

private theorem reject_529 (k : ℕ) (hk : k < 596) : ¬ Good (529 + 840*k) := by
  by_cases h0 : k < 100
  · exact reject_529_0 k h0
  by_cases h100 : k < 200
  · have h := reject_529_100 (k - 100) (by omega)
    have he : 529 + 840*k = 84529 + 840*(k-100) := by omega
    rw [he]
    exact h
  by_cases h200 : k < 300
  · have h := reject_529_200 (k - 200) (by omega)
    have he : 529 + 840*k = 168529 + 840*(k-200) := by omega
    rw [he]
    exact h
  by_cases h300 : k < 400
  · have h := reject_529_300 (k - 300) (by omega)
    have he : 529 + 840*k = 252529 + 840*(k-300) := by omega
    rw [he]
    exact h
  by_cases h400 : k < 500
  · have h := reject_529_400 (k - 400) (by omega)
    have he : 529 + 840*k = 336529 + 840*(k-400) := by omega
    rw [he]
    exact h
  have h := reject_529_500 (k - 500) (by omega)
  have he : 529 + 840*k = 420529 + 840*(k-500) := by omega
  rw [he]
  exact h

end Erdos242FiniteTypeI

open Erdos242FiniteTypeI

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro p hp _ h840 h11 h13 hplus htimes hcop htype hbound
  exfalso
  have hg : Good p := ⟨hp, h11, h13, hplus, htimes, hcop, htype, hbound⟩
  have hk : p / 840 < 596 := by omega
  rcases h840 with hr | hr | hr | hr | hr | hr
  · have h := reject_1 (p / 840) hk
    have he : p = 1 + 840*(p/840) := by omega
    exact h (he ▸ hg)
  · have h := reject_121 (p / 840) hk
    have he : p = 121 + 840*(p/840) := by omega
    exact h (he ▸ hg)
  · have h := reject_169 (p / 840) hk
    have he : p = 169 + 840*(p/840) := by omega
    exact h (he ▸ hg)
  · have h := reject_289 (p / 840) hk
    have he : p = 289 + 840*(p/840) := by omega
    exact h (he ▸ hg)
  · have h := reject_361 (p / 840) hk
    have he : p = 361 + 840*(p/840) := by omega
    exact h (he ▸ hg)
  · have h := reject_529 (p / 840) hk
    have he : p = 529 + 840*(p/840) := by omega
    exact h (he ▸ hg)


