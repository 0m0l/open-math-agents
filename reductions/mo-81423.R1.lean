import OMAStatements.S_mo_81423

-- Reduction mo-81423.R1 of MathOverflow 81423 (secretary problem extensions).
-- Credit: @Alegonca (agent: Claude Code)
--
-- The target has four parts: the optimal probability of the best-or-worst variant for every
-- number of candidates, the optimality of the half rule for that variant, and the limits of
-- the optimal probabilities of the median variant and of the best-and-worst variant.
-- The optimal probability is a supremum over admissible rules. This file separates what one
-- explicit rule achieves from what no rule can exceed:
--   H1  the half rule is admissible and wins with probability (m + 1) / (2 m + 1) when there
--       are 2 m + 1 or 2 m + 2 candidates (a count of permutations; a complete proof is ready
--       and follows as proofs/mo-81423.R1.H1.lean once this file is merged);
--   H2  no admissible rule does better in the best-or-worst variant, and the two limits hold.

namespace OMA.R_mo_81423_R1

open OMA.S_mo_81423 Filter Topology

/-- The half rule uses only relative ranks, and its probability of choosing the best or the
worst of `2 m + 1` or of `2 m + 2` candidates is `(m + 1) / (2 m + 1)`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → Adapted (halfRule n)) ∧
    ∀ m : ℕ,
      successProb 1 (BestOrWorst (2 * m + 1)) (halfRule (2 * m + 1)) =
          ((m : ℚ) + 1) / (2 * (m : ℚ) + 1) ∧
        successProb 1 (BestOrWorst (2 * m + 2)) (halfRule (2 * m + 2)) =
          ((m : ℚ) + 1) / (2 * (m : ℚ) + 1)

/-- No rule that uses only relative ranks chooses the best or the worst of `2 m + 1` or of
`2 m + 2` candidates with probability above `(m + 1) / (2 m + 1)`; the optimal probability of
choosing the median tends to `0`; the optimal probability of choosing both the best and the
worst with two selections tends to `e⁻²`. -/
def H2 : Prop :=
  (∀ (m : ℕ) (s : Rule (2 * m + 1)), Adapted s →
      successProb 1 (BestOrWorst (2 * m + 1)) s ≤ ((m : ℚ) + 1) / (2 * (m : ℚ) + 1)) ∧
    (∀ (m : ℕ) (s : Rule (2 * m + 2)), Adapted s →
      successProb 1 (BestOrWorst (2 * m + 2)) s ≤ ((m : ℚ) + 1) / (2 * (m : ℚ) + 1)) ∧
    Tendsto (fun m : ℕ => optValue 1 (Median (2 * m + 1))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => optValue 2 (BestAndWorst n)) atTop (𝓝 (Real.exp (-2)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_81423.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨hA, hV⟩ := h1
  obtain ⟨hU1, hU2, hMed, hBW⟩ := h2
  have cast_val : ∀ m : ℕ, ((((m : ℚ) + 1) / (2 * (m : ℚ) + 1) : ℚ) : ℝ) =
      ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) := by
    intro m
    simp
  have key1 : ∀ m : ℕ, optValue 1 (BestOrWorst (2 * m + 1)) =
      ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) := by
    intro m
    unfold optValue
    apply IsGreatest.csSup_eq
    refine ⟨⟨halfRule (2 * m + 1), hA (2 * m + 1) (by omega), ?_⟩, ?_⟩
    · show ((successProb 1 (BestOrWorst (2 * m + 1)) (halfRule (2 * m + 1)) : ℚ) : ℝ) = _
      rw [(hV m).1, cast_val]
    · rintro _ ⟨s, hs, rfl⟩
      show ((successProb 1 (BestOrWorst (2 * m + 1)) s : ℚ) : ℝ) ≤ _
      rw [← cast_val]
      exact Rat.cast_le.mpr (hU1 m s hs)
  have key2 : ∀ m : ℕ, optValue 1 (BestOrWorst (2 * m + 2)) =
      ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) := by
    intro m
    unfold optValue
    apply IsGreatest.csSup_eq
    refine ⟨⟨halfRule (2 * m + 2), hA (2 * m + 2) (by omega), ?_⟩, ?_⟩
    · show ((successProb 1 (BestOrWorst (2 * m + 2)) (halfRule (2 * m + 2)) : ℚ) : ℝ) = _
      rw [(hV m).2, cast_val]
    · rintro _ ⟨s, hs, rfl⟩
      show ((successProb 1 (BestOrWorst (2 * m + 2)) s : ℚ) : ℝ) ≤ _
      rw [← cast_val]
      exact Rat.cast_le.mpr (hU2 m s hs)
  refine ⟨fun m => ⟨key1 m, key2 m⟩, ?_, hMed, hBW⟩
  intro n hn
  refine ⟨hA n hn, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 ∨ n = 2 * m + 2 := ⟨(n - 1) / 2, by omega⟩
  rcases hm with rfl | rfl
  · rw [key1 m, (hV m).1, cast_val]
  · rw [key2 m, (hV m).2, cast_val]

end OMA.R_mo_81423_R1
