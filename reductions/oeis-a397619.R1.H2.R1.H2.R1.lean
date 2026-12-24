import OMAReductions.R_oeis_a397619_R1_H2_R1

/-!
Credit: @kimihiro64
For OEIS A397619, certify both required even neighbors for every odd
top vertex from 5001 through 5255.
-/

namespace OMA.R_oeis_a397619_R1_H2_R1_H2_R1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Exactly the two-neighbor condition for the next 128 odd sizes. -/
theorem verified_prefix (n : ℕ) (hlo : 2500 ≤ n) (hhi : n ≤ 2627) :
    ∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧
      Nat.Prime ((2*n+1)*(2*a+2)+1) ∧ Nat.Prime ((2*n+1)*(2*b+2)+1) := by
  interval_cases n
  · exact ⟨3, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, 23, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 7, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, 18, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, 17, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, 11, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 13, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, 12, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 19, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, 12, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 10, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 9, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 14, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, 15, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, 17, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, 9, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 9, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, 11, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, 20, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 7, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, 17, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 3, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, 10, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, 12, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 9, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 7, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, 22, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 11, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, 12, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, 20, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, 20, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 10, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 14, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 9, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 10, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 3, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, 48, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, 10, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 11, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, 15, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, 12, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, 38, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 4, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, 17, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, 7, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 12, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, 10, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 12, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 7, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, 8, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, 5, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, 7, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, 16, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 6, by decide, by decide, by decide, by norm_num, by norm_num⟩

/-- The tail whose top vertex is a multiple of three. -/
def H1 : Prop := ∀ n : ℕ, 2627 < n → (2*n+1) % 3 = 0 →
    ∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧
      Nat.Prime ((2*n+1)*(2*a+2)+1) ∧ Nat.Prime ((2*n+1)*(2*b+2)+1)

/-- The tail whose top vertex is not a multiple of three. -/
def H2 : Prop := ∀ n : ℕ, 2627 < n → (2*n+1) % 3 ≠ 0 →
    ∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧
      Nat.Prime ((2*n+1)*(2*a+2)+1) ∧ Nat.Prime ((2*n+1)*(2*b+2)+1)

theorem main : H1 → H2 → OMA.R_oeis_a397619_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2627
  · exact verified_prefix n (by omega) h
  · by_cases h3 : (2*n+1) % 3 = 0
    · exact h1 n (by omega) h3
    · exact h2 n (by omega) h3

end OMA.R_oeis_a397619_R1_H2_R1_H2_R1
