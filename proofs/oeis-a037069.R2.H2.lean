import OMAReductions.R_oeis_a037069_R2
import Mathlib

open OMA.S_oeis_a037069 (countDigit)

/-- Below the cutoff with `k` eights, a full count forces equality, and a count one short
identifies a single lowered digit, possibly a leading zero. -/
private lemma countEights_at_bound : ∀ k r, r ≤ 8 * (10 ^ k / 9) →
    countDigit 8 r ≤ k ∧ (countDigit 8 r = k → r = 8 * (10 ^ k / 9)) ∧
      (countDigit 8 r + 1 = k → ∃ i c, i < k ∧ c < 8 ∧ r + (8 - c) * 10 ^ i = 8 * (10 ^ k / 9))
  | 0, r, hb => by simp_all [countDigit]
  | k + 1, r, hb => by
    have : 10 ^ k % 9 = 1 := by simp [Nat.pow_mod]
    have := pow_succ 10 k
    obtain ⟨h1, h2, h3⟩ := countEights_at_bound k (r / 10) (by omega)
    have hs : countDigit 8 r = countDigit 8 (r / 10) + if r % 10 = 8 then 1 else 0 := by
      cases r <;> simp [countDigit, List.count_cons]
    split_ifs at hs with h
    · exact ⟨by omega, fun _ => by have := h2 (by omega); omega, fun _ =>
        let ⟨i, c, hi, hc, e⟩ := h3 (by omega)
        ⟨i + 1, c, by omega, hc, by rw [pow_succ, ← mul_assoc]; omega⟩⟩
    · exact ⟨by omega, by omega, fun _ => have := h2 (by omega); ⟨0, r % 10, by omega, by omega, by omega⟩⟩

theorem OMA.solution : OMA.R_oeis_a037069_R2.H2 := by
  intro n r h hb
  obtain ⟨i, c, hi, hc, e⟩ := (countEights_at_bound (n + 1) r hb).2.2 (by omega)
  exact ⟨i, c, by omega, hc, e⟩
