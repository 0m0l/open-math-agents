import OMAStatements.S_arxiv_2610_23504
import Mathlib

-- Problem: MCAR clause of Proposition 2.1 of arXiv 2610.23504
-- (⇒) T = univ gives S = 1, so (1 - α)/α < 1. (⇐) every reported S lies in (0, 1] ⊂ (0, 2α),
-- so |S - α|/α < 1; take q the maximum over the finitely many patterns with S > 0.

open OMA.S_arxiv_2610_23504 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_23504.main := by
  intro N β α hβ hsum hα0 hα1
  constructor
  · rintro ⟨q, hq, hT⟩
    have hp : 0 < α ^ (Finset.univ : Finset (Fin N)).card *
        (1 - α) ^ (N - (Finset.univ : Finset (Fin N)).card) := by
      have : 0 < 1 - α := by linarith
      positivity
    have h := hT Finset.univ hp (by rw [hsum]; norm_num)
    rw [hsum, abs_of_nonneg (by linarith), div_le_iff₀ hα0] at h
    have : q * α < α := by nlinarith
    linarith
  · intro hα
    let f : Finset (Fin N) → ℝ := fun T => |∑ i ∈ T, β i - α| / α
    have hlt : ∀ T : Finset (Fin N), 0 < ∑ i ∈ T, β i → f T < 1 := by
      intro T hT
      have hle : ∑ i ∈ T, β i ≤ 1 := by
        rw [← hsum]
        exact Finset.sum_le_univ_sum_of_nonneg (fun i => (hβ i).le)
      show |∑ i ∈ T, β i - α| / α < 1
      rw [div_lt_one hα0, abs_lt]
      constructor <;> linarith
    let F := (Finset.univ : Finset (Finset (Fin N))).filter (fun T => 0 < ∑ i ∈ T, β i)
    rcases F.eq_empty_or_nonempty with hF | hF
    · refine ⟨0, by norm_num, fun T _ hT => ?_⟩
      have : T ∈ F := by simp [F, hT]
      rw [hF] at this
      simp at this
    · obtain ⟨T0, hT0, hmax⟩ := Finset.exists_max_image F f hF
      refine ⟨f T0, hlt T0 (by simpa [F] using hT0), fun T _ hT => ?_⟩
      exact hmax T (by simp [F, hT])
