import OMAStatements.S_arxiv_2102_13069
import Mathlib
open OMA.S_arxiv_2102_13069 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ hn hκ hpos
  have key : ∀ (A : SignMatrix m n → Prop) [DecidablePred A], (pairCount κ A : ℝ) =
      ∑ G, if A G then (partitionCount κ G : ℝ) else 0 := by
    intro A _
    classical
    unfold pairCount partitionCount
    rw [Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro G _
    by_cases hA : A G
    · simp only [hA, true_and, if_true]
      rw [Finset.card_filter, Nat.cast_sum]
    · simp [hA]
  rw [key A, key (fun _ => True)]
  unfold uniformMean
  simp only [if_true]
  have hN : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [div_div_div_cancel_right₀ hN]
