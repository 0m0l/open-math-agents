import OMAReductions.R_oeis_a362527_R2

/-!
Strict increase through index 2048 suffices by `gap_barrier`. The four intervals
can be replayed independently from their initial terms. Each ending term is the
next interval's sole input, so certificates can be checked one at a time.
-/

namespace OMA.R_oeis_a362527_R2_H1_R1

open Nat OMA.S_oeis_a362527 OMA.R_oeis_a362527_R2

/-- Replay transitions from `a 1 = 2` through the first checkpoint. -/
def H1 : Prop := a 513 = 127493 ∧
  ∀ i : ℕ, 1 ≤ i → i ≤ 512 → a i < a (i + 1)

/-- Replay from the first checkpoint through the second checkpoint. -/
def H2 : Prop := a 513 = 127493 → a 1025 = 516091 ∧
  ∀ i : ℕ, 513 ≤ i → i ≤ 1024 → a i < a (i + 1)

/-- Replay from the second checkpoint through the third checkpoint. -/
def H3 : Prop := a 1025 = 516091 → a 1537 = 1166041 ∧
  ∀ i : ℕ, 1025 ≤ i → i ≤ 1536 → a i < a (i + 1)

/-- Replay from the third checkpoint through the required final index. -/
def H4 : Prop := a 1537 = 1166041 →
  ∀ i : ℕ, 1537 ≤ i → i ≤ 2047 → a i < a (i + 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a362527_R2.H1 := by
  intro h1 h2 h3 h4 k g hg hmin hmax
  obtain ⟨first, hfirst⟩ := h1
  obtain ⟨second, hsecond⟩ := h2 first
  obtain ⟨third, hthird⟩ := h3 second
  have hlast := h4 third
  have increase : a (g - 1) < a (g - 1 + 1) := by
    by_cases h₁ : g - 1 ≤ 512
    · exact hfirst _ (by omega) h₁
    by_cases h₂ : g - 1 ≤ 1024
    · exact hsecond _ (by omega) h₂
    by_cases h₃ : g - 1 ≤ 1536
    · exact hthird _ (by omega) h₃
    exact hlast _ (by omega) (by omega)
  rw [show g - 1 + 1 = g by omega] at increase
  exact increase.trans_le (gap_barrier k hg.le)

end OMA.R_oeis_a362527_R2_H1_R1
