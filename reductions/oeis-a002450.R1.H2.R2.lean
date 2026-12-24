import OMAReductions.R_oeis_a002450_R1

-- Reduction oeis-a002450.R1.H2.R2 of step oeis-a002450.R1.H2
-- Credit: @mrcoven94

namespace OMA.R_oeis_a002450_R1_H2_R2

open OMA.S_oeis_a002450 Function

def H1 : Prop := ∀ n : ℕ, n % 12 = 3 → ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop := ∀ n : ℕ, n % 12 = 7 → ∃ t : ℕ, collatz^[t] n < n

namespace Helpers

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e6b05fc53cddc6821ff9ee689262533ae72e518/reductions/CollatzConjecture.collatz_conjecture.R4.lean#L89-L98 (via LTS Wiki)
private lemma reaches_one_after_step {n : ℕ} (h : ∃ t : ℕ, collatz^[t] n = 1) :
    ∃ t : ℕ, collatz^[t] (collatz n) = 1 := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero =>
    have hn : n = 1 := by simpa using ht
    rw [hn]
    exact ⟨2, by decide⟩
  | succ t =>
    exact ⟨t, by simpa only [iterate_succ_apply] using ht⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e6b05fc53cddc6821ff9ee689262533ae72e518/reductions/CollatzConjecture.collatz_conjecture.R2.lean#L78-L91 (via LTS Wiki)
private lemma descent_mod4_1 {n : ℕ} (hn : 1 < n) (h : n % 4 = 1) :
    collatz^[3] n < n := by
  change collatz (collatz (collatz n)) < n
  simp only [collatz, if_neg (show ¬ n % 2 = 0 by omega),
    if_pos (show (3*n+1)%2 = 0 by omega),
    if_pos (show ((3*n+1)/2)%2 = 0 by omega)]
  omega

private lemma terminate (h₃ : H1) (h₇ : H2) (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, collatz^[t] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hone : n = 1
    · exact ⟨0, hone⟩
    -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e6b05fc53cddc6821ff9ee689262533ae72e518/reductions/Erdos1135.erdos_1135.R1.lean#L143-L160 (via LTS Wiki)
    by_cases hmod : n % 3 = 2
    · let a := (2*n-1)/3
      have ha : 0 < a ∧ a < n ∧ a % 2 = 1 ∧ 3*a+1 = 2*n := by dsimp [a]; omega
      have hstep : collatz (collatz a) = n := by simp [collatz, ha.2.2.1, ha.2.2.2]
      exact hstep ▸ reaches_one_after_step (reaches_one_after_step (ih a ha.2.1 ha.1))
    have drop : ∃ t : ℕ, collatz^[t] n < n := by
      by_cases heven : n % 2 = 0
      · refine ⟨1, ?_⟩
        simp [collatz, heven]
        omega
      by_cases hfour : n % 4 = 1
      · exact ⟨3, descent_mod4_1 (by omega) hfour⟩
      rcases (show n % 12 = 3 ∨ n % 12 = 7 by omega) with h | h
      · exact h₃ n h
      · exact h₇ n h
    obtain ⟨t, ht⟩ := drop
    obtain ⟨s, hs⟩ := ih _ ht (OMA.R_oeis_a002450_R1.iterPos hn t)
    exact ⟨s+t, by simpa only [iterate_add_apply] using hs⟩

end Helpers

open Helpers

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1.H2 := by
  intro h₃ h₇ n hn _
  obtain ⟨t, ht⟩ := terminate h₃ h₇ n (by omega)
  exact ⟨t, ht ▸ hn⟩

end OMA.R_oeis_a002450_R1_H2_R2
