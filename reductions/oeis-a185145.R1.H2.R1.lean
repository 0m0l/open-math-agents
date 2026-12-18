import OMAReductions.R_oeis_a185145_R1
import Mathlib

/-
  For every n with 200 < n ≤ 250 there is an explicit twin-prime average s
  such that n*s is also a twin-prime average.  The leftover claims are the
  same assertion on 250 < n ≤ 1000 and on n > 1000.
-/

namespace OMA.R_oeis_a185145_R1_H2_R1

open OMA.S_oeis_a185145

private theorem block_201_210 {n : ℕ} (h1 : 200 < n) (h2 : n ≤ 210) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_211_220 {n : ℕ} (h1 : 210 < n) (h2 : n ≤ 220) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_221_230 {n : ℕ} (h1 : 220 < n) (h2 : n ≤ 230) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4050, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_231_240 {n : ℕ} (h1 : 230 < n) (h2 : n ≤ 240) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1092, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_241_250 {n : ℕ} (h1 : 240 < n) (h2 : n ≤ 250) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem mid {n : ℕ} (h1 : 200 < n) (h2 : n ≤ 250) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  rcases Nat.lt_or_ge 210 n with hgt0 | hle0
  · have hlo := hgt0
    rcases Nat.lt_or_ge 220 n with hgt1 | hle1
    · have hlo := hgt1
      rcases Nat.lt_or_ge 230 n with hgt2 | hle2
      · have hlo := hgt2
        rcases Nat.lt_or_ge 240 n with hgt3 | hle3
        · have hlo := hgt3
          exact block_241_250 hlo h2
        · exact block_231_240 hlo hle3
      · exact block_221_230 hlo hle2
    · exact block_211_220 hlo hle1
  · exact block_201_210 h1 hle0

/-- For every n with 250 < n ≤ 1000 there is a twin-prime average s such that n*s is also one. -/
def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 1000 → 1 ≤ n → ∃ s : ℕ,
    (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

/-- For every n > 1000 there is a twin-prime average s such that n*s is also one. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → 1 ≤ n → ∃ s : ℕ,
    (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a185145_R1.H2 := by
  intro h1 h2 n hn _
  rcases Nat.lt_or_ge 250 n with hgt | hle
  · rcases Nat.lt_or_ge 1000 n with hgt2 | hle2
    · exact h2 n hgt2 (by omega)
    · exact h1 n hgt hle2 (by omega)
  · exact mid hn hle

end OMA.R_oeis_a185145_R1_H2_R1
