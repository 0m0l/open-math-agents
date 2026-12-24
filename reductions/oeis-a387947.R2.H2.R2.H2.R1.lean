import OMAReductions.R_oeis_a387947_R2_H2_R2
import Mathlib

/-! Threshold split for H2 of oeis-a387947.R2.H2.R2 at n = 400 (150 even cases). -/

namespace OMA.R_oeis_a387947_R2_H2_R2_H2_R1

private theorem block_51_70 (k : ℕ) (hlo : 51 ≤ k) (hhi : k ≤ 70) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * k + 2 := by
  interval_cases k
  · exact ⟨101, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_71_90 (k : ℕ) (hlo : 71 ≤ k) (hhi : k ≤ 90) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * k + 2 := by
  interval_cases k
  · exact ⟨139, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_91_110 (k : ℕ) (hlo : 91 ≤ k) (hhi : k ≤ 110) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * k + 2 := by
  interval_cases k
  · exact ⟨181, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_111_130 (k : ℕ) (hlo : 111 ≤ k) (hhi : k ≤ 130) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * k + 2 := by
  interval_cases k
  · exact ⟨211, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_131_150 (k : ℕ) (hlo : 131 ≤ k) (hhi : k ≤ 150) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * k + 2 := by
  interval_cases k
  · exact ⟨257, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_151_170 (k : ℕ) (hlo : 151 ≤ k) (hhi : k ≤ 170) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * k + 2 := by
  interval_cases k
  · exact ⟨293, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_171_190 (k : ℕ) (hlo : 171 ≤ k) (hhi : k ≤ 190) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * k + 2 := by
  interval_cases k
  · exact ⟨337, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_191_200 (k : ℕ) (hlo : 191 ≤ k) (hhi : k ≤ 200) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * k + 2 := by
  interval_cases k
  · exact ⟨379, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

def H1 : Prop := ∀ n : ℕ, 100 < n → n ≤ 400 → Even n → ¬ (n / 2).Prime →
  (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) →
  ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
    2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2

def H2 : Prop := ∀ n : ℕ, 400 < n → Even n → ¬ (n / 2).Prime →
  (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) →
  ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
    2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2

theorem H1_holds : H1 := by
  intro n hlo hhi hev _ hno
  obtain ⟨k, hk⟩ := hev
  have hn : n = 2 * k := by omega
  have hk1 : 51 ≤ k := by omega
  have hk2 : k ≤ 200 := by omega
  rw [hn] at hno
  exfalso; apply hno
  rcases Nat.lt_or_ge k 71 with h71 | h71
  · exact block_51_70 k hk1 (Nat.lt_succ_iff.mp h71)
  rcases Nat.lt_or_ge k 91 with h91 | h91
  · exact block_71_90 k h71 (Nat.lt_succ_iff.mp h91)
  rcases Nat.lt_or_ge k 111 with h111 | h111
  · exact block_91_110 k h91 (Nat.lt_succ_iff.mp h111)
  rcases Nat.lt_or_ge k 131 with h131 | h131
  · exact block_111_130 k h111 (Nat.lt_succ_iff.mp h131)
  rcases Nat.lt_or_ge k 151 with h151 | h151
  · exact block_131_150 k h131 (Nat.lt_succ_iff.mp h151)
  rcases Nat.lt_or_ge k 171 with h171 | h171
  · exact block_151_170 k h151 (Nat.lt_succ_iff.mp h171)
  rcases Nat.lt_or_ge k 191 with h191 | h191
  · exact block_171_190 k h171 (Nat.lt_succ_iff.mp h191)
  exact block_191_200 k h191 hk2

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2_H2_R2.H2 := by
  intro h1 h2 n hlo hev hnp hno
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h hev hnp hno
  · exact h1 n hlo h hev hnp hno

end OMA.R_oeis_a387947_R2_H2_R2_H2_R1
