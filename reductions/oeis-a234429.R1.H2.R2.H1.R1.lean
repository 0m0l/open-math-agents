import OMAReductions.R_oeis_a234429_R1_H2_R2
import Mathlib

/-! Threshold split for H1 of oeis-a234429.R1.H2.R2 at m = 76. -/

namespace OMA.R_oeis_a234429_R1_H2_R2_H1_R1

open OMA.S_oeis_a234429

private theorem all_k (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 8) :
    ∃ q : ℕ, q.Prime ∧ digitSum (q ^ 2) = 9 * k + 4 := by
  interval_cases k
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨43, by norm_num, by decide⟩
  · exact ⟨83, by norm_num, by decide⟩
  · exact ⟨313, by norm_num, by decide⟩
  · exact ⟨1667, by norm_num, by decide⟩
  · exact ⟨6833, by norm_num, by decide⟩
  · exact ⟨22133, by norm_num, by decide⟩
  · exact ⟨89417, by norm_num, by decide⟩

def H1 : Prop := ∀ m : ℕ, 10 ≤ m → m ≤ 76 → m % 9 = 4 →
  (∃ p : ℕ, p.Prime ∧ digitSum (p ^ 2) = m + 9) →
  ∃ q : ℕ, q.Prime ∧ digitSum (q ^ 2) = m

def H2 : Prop := ∀ m : ℕ, 76 < m → m % 9 = 4 →
  (∃ p : ℕ, p.Prime ∧ digitSum (p ^ 2) = m + 9) →
  ∃ q : ℕ, q.Prime ∧ digitSum (q ^ 2) = m

theorem H1_holds : H1 := by
  intro m hlo hhi h9 _
  have hm : m = 9 * (m / 9) + 4 := by omega
  have hk1 : 1 ≤ m / 9 := by omega
  have hk2 : m / 9 ≤ 8 := by omega
  rw [hm]
  exact all_k (m / 9) hk1 hk2

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H2_R2.H1 := by
  intro h1 h2 m hlo h9 hp
  rcases Nat.lt_or_ge 76 m with h | h
  · exact h2 m h h9 hp
  · exact h1 m hlo h h9 hp

end OMA.R_oeis_a234429_R1_H2_R2_H1_R1
