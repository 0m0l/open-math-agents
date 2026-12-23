import OMAReductions.R_oeis_a135730_R2_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Finite descent certificate adapted from the merged A135730 range proof.
-- Credit: @gitprivclaude, @Genovia35
namespace A135730Descent

private def reach (f : ℕ → ℕ) (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => p n
  | k + 1, n => p n || reach f p k (f n)

private theorem reach_sound (f : ℕ → ℕ) (p : ℕ → Bool) :
    ∀ k n, reach f p k n = true → ∃ t, p (f^[t] n) = true := by
  intro k
  induction k with
  | zero => intro n h; exact ⟨0, h⟩
  | succ k ih =>
    intro n h
    simp only [reach, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih (f n) h
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

private def good (n x : ℕ) : Bool :=
  decide (0 < x ∧ x < n) || x == 1 || x == 5 || x == 17

private def check (n : ℕ) : Bool :=
  if n = 0 ∨ 10000 ≤ n then true
  else reach OMA.S_oeis_a135730.threexMinusOne (good n) 128 n

private def block (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => block f lo d && block f (lo + 2^d) d

private theorem block_sound (f : ℕ → Bool) : ∀ d lo n : ℕ,
    block f lo d = true → lo ≤ n → n < lo + 2^d → f n = true
  | 0, lo, n, h, h1, h2 => by
    have : n = lo := by omega
    simpa [block, this] using h
  | d + 1, lo, n, h, h1, h2 => by
    simp only [block, Bool.and_eq_true] at h
    by_cases hn : n < lo + 2^d
    · exact block_sound f d lo n h.1 h1 hn
    · exact block_sound f d (lo + 2^d) n h.2 (by omega)
        (by rw [pow_succ] at h2; omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem block_ok : block check 0 14 = true := by decide +kernel

private theorem finite_hit : ∀ n : ℕ, 0 < n → n < 10000 → ∃ k : ℕ,
    OMA.S_oeis_a135730.threexMinusOne^[k] n = 1 ∨
    OMA.S_oeis_a135730.threexMinusOne^[k] n = 5 ∨
    OMA.S_oeis_a135730.threexMinusOne^[k] n = 17 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hn'
    have hc : check n = true := block_sound check 14 0 n block_ok (by omega) (by omega)
    have hr : reach OMA.S_oeis_a135730.threexMinusOne (good n) 128 n = true := by
      simpa [check, show n ≠ 0 by omega, show ¬ 10000 ≤ n by omega] using hc
    obtain ⟨k, hk⟩ := reach_sound _ _ _ _ hr
    simp only [good, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    rcases hk with ((h | h) | h) | h
    · obtain ⟨j, hj⟩ := ih _ h.2 h.1 (by omega)
      exact ⟨j + k, by rwa [Function.iterate_add_apply]⟩
    · exact ⟨k, Or.inl h⟩
    · exact ⟨k, Or.inr (Or.inl h)⟩
    · exact ⟨k, Or.inr (Or.inr h)⟩

end A135730Descent

theorem OMA.solution : OMA.R_oeis_a135730_R2_H2_R1.H1 := by
  intro n hn hn'
  exact A135730Descent.finite_hit n (by omega) hn'
