import OMAStatements.S_arxiv_2406_03800
import Mathlib

open Nat

private lemma hs (k : ℕ) :
    HasSum (fun n : ℕ => 1 / ((n + k).factorial : ℝ))
      (Real.exp 1 - ∑ i ∈ Finset.range k, 1 / (i.factorial : ℝ)) := by
  have h : HasSum (fun n : ℕ => 1 / (n.factorial : ℝ)) (Real.exp 1) := by
    have := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    simpa [Real.exp_eq_exp_ℝ] using this
  exact (hasSum_nat_add_iff' k).mpr h

private lemma term (n : ℕ) :
    ((n + 3 : ℕ) : ℝ) ^ 3 / ((n + 3).factorial : ℝ) =
      1 / (n.factorial : ℝ) + 3 * (1 / ((n + 1).factorial : ℝ)) +
        1 / ((n + 2).factorial : ℝ) := by
  rw [show n + 3 = (n + 2) + 1 from rfl, Nat.factorial_succ, show n + 2 = (n + 1) + 1 from rfl,
    Nat.factorial_succ, Nat.factorial_succ]
  have := Nat.factorial_pos n
  push_cast
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03800.main := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hs 0
    have h1 := hs 1
    have h2 := hs 2
    have hsum : HasSum (fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ 3 / ((n + 3).factorial : ℝ))
        (5 * Real.exp 1 - 5) := by
      have := (h0.add (h1.mul_left 3)).add h2
      simp only [add_zero] at this
      convert this using 1
      · funext n; exact term n
      · simp [Finset.sum_range_succ]; ring
    have hfull : HasSum (fun m : ℕ => (m : ℝ) ^ 3 / (m.factorial : ℝ)) (5 * Real.exp 1) := by
      rw [← hasSum_nat_add_iff' 3]
      have e : 5 * Real.exp 1 - ∑ i ∈ Finset.range 3, (i : ℝ) ^ 3 / (i.factorial : ℝ) =
          5 * Real.exp 1 - 5 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [e]
      exact hsum
    rw [hfull.tsum_eq, ← mul_assoc, mul_comm _ (5 : ℝ), mul_assoc, ← Real.exp_add]
    simp
  · set_option maxRecDepth 100000 in decide +kernel
  · set_option maxRecDepth 100000 in decide +kernel
