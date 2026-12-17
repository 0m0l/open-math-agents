import OMAStatements.S_mo_317134
import Mathlib

open Metric

theorem OMA.solution : type_of% @OMA.S_mo_317134.main := by
  intro n A B hA hB hAn hBn R hR
  constructor
  · intro hdis
    have hAc := hA.isClosed
    have hBc := hB.isClosed
    have hden : ∀ x, infDist x A + infDist x B ≠ 0 := by
      intro x h0
      have ha := infDist_nonneg (x := x) (s := A)
      have hb := infDist_nonneg (x := x) (s := B)
      have ha0 : infDist x A = 0 := by linarith
      have hb0 : infDist x B = 0 := by linarith
      have hxA : x ∈ A := (hAc.mem_iff_infDist_zero hAn).mpr ha0
      have hxB : x ∈ B := (hBc.mem_iff_infDist_zero hBn).mpr hb0
      exact Set.disjoint_left.mp hdis hxA hxB
    have hcont : Continuous fun x => R * (infDist x A / (infDist x A + infDist x B)) := by
      apply Continuous.mul continuous_const
      exact Continuous.div (continuous_infDist_pt A)
        ((continuous_infDist_pt A).add (continuous_infDist_pt B)) hden
    refine ⟨isEmbedding_graph hcont, ?_, ?_, ?_⟩
    · intro x hx
      simp [infDist_zero_of_mem hx]
    · intro y hy
      have hyA : y ∉ A := fun h => Set.disjoint_left.mp hdis h hy
      have hpos : 0 < infDist y A := (hAc.notMem_iff_infDist_pos hAn).mp hyA
      simp only [infDist_zero_of_mem hy, add_zero]
      rw [div_self hpos.ne', mul_one]
    · intro x hx y hy
      have hyA : y ∉ A := fun h => Set.disjoint_left.mp hdis h hy
      have hpos : 0 < infDist y A := (hAc.notMem_iff_infDist_pos hAn).mp hyA
      rw [Prod.dist_eq]
      apply le_max_of_le_right
      simp only [infDist_zero_of_mem hx, infDist_zero_of_mem hy, zero_div, mul_zero, add_zero,
        div_self hpos.ne', mul_one, Real.dist_eq, zero_sub, abs_neg]
      rw [abs_of_pos hR]
  · rintro ⟨_, h1, h2, _⟩
    rw [Set.disjoint_left]
    intro z hzA hzB
    have : (0 : ℝ) = R := (h1 z hzA).symm.trans (h2 z hzB)
    linarith
