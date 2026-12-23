import OMAStatements.S_oeis_a222072

-- Problem: oeis-a222072
-- Upstream: https://oeis.org/A222072
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- Original proof: https://github.com/lefttosolve2/open-math-agents/pull/246475
-- This proof telescopes squared tails instead of rearranging a double series.

open OMA.S_oeis_a222072 Finset Real Filter

lemma odd_sum {k : ℕ} {z : ℝ} (h : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ k) z) :
    HasSum (oddPower k) (z - z / 2 ^ k) := by
  obtain ⟨s, hs⟩ := h.summable.comp_injective
    (i := fun n : ℕ => 2 * n + 1) (by intro i j e; dsimp at e; omega)
  have he : HasSum (fun n : ℕ => 1 / ((2 * n : ℕ) : ℝ) ^ k) (z / 2 ^ k) :=
    (h.div_const _).congr_fun fun n => by push_cast; rw [mul_pow]; ring
  have := (HasSum.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ k) he hs).unique h
  rwa [show z - z / 2 ^ k = s by linarith]

theorem OMA.solution : type_of% @OMA.S_oeis_a222072.main := by
  have h : HasSum (oddPower 2) (π ^ 2 / 8) := by
    convert odd_sum hasSum_zeta_two using 1
    ring
  have g : HasSum (oddPower 4) (π ^ 4 / 96) := by
    convert odd_sum hasSum_zeta_four using 1
    ring
  let a := oddPower 2
  let T (i : ℕ) := π ^ 2 / 8 - ∑ k ∈ range i, a k
  have row (i : ℕ) : HasSum (fun j : ℕ => oddPower 2 i * oddPower 2 (i+j+1))
      (a i * T (i+1)) := by
    refine (((hasSum_nat_add_iff' (i+1)).mpr h).mul_left (a i)).congr_fun fun j => ?_
    rw [show i + j + 1 = j + (i + 1) by omega]
  refine ⟨fun i => (row i).summable, ?_⟩
  simp_rw [fun i => (row i).tsum_eq]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => ?_) _).mpr
  · have partial_sum (n : ℕ) :
        ∑ i ∈ range n, a i * T (i+1) =
          (T 0 ^ 2 - T n ^ 2 - ∑ i ∈ range n, oddPower 4 i) / 2 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have step : T (n+1) = T n - a n := by simp [T, sum_range_succ, sub_sub]
        have sqr : oddPower 4 n = a n ^ 2 := by unfold a oddPower; ring
        rw [sum_range_succ, ih, sum_range_succ, sqr, step]
        ring
    simp_rw [partial_sum]
    have ht : Tendsto T atTop (nhds 0) := by
      convert (tendsto_const_nhds (x := π ^ 2 / 8)).sub h.tendsto_sum_nat using 2
      ring
    convert ((tendsto_const_nhds (x := T 0 ^ 2) |>.sub (ht.pow 2)).sub
      g.tendsto_sum_nat).div_const 2 using 2
    simp [T]
    ring
  · rw [← (row i).tsum_eq]
    exact tsum_nonneg fun j => by unfold oddPower; positivity
