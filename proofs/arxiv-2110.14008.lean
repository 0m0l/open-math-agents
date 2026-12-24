import OMAStatements.S_arxiv_2110_14008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π q hq
  have hqdef : q = ∑ ξ, joint.val (ξ, true) := rfl
  have hsum : ∑ x, joint.val x = 1 := joint.prop.2
  rw [Fintype.sum_prod_type] at hsum
  simp only [Fintype.sum_bool] at hsum
  rw [Finset.sum_add_distrib] at hsum
  have hF : 0 ≤ ∑ ξ, joint.val (ξ, false) :=
    Finset.sum_nonneg (fun i _ => joint.prop.1 _)
  have hπ : ∑ ξ, π.val ξ = 1 := π.prop.2
  calc (∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0)
      ≤ ∑ ξ, (1 - q) * π.val ξ := by
        apply Finset.sum_le_sum
        intro ξ _
        apply max_le
        · rw [hq ξ]
          have := joint.prop.1 (ξ, false)
          linarith
        · exact mul_nonneg (by linarith) (π.prop.1 ξ)
    _ = 1 - q := by rw [← Finset.mul_sum, hπ, mul_one]
    _ = ∑ ξ, joint.val (ξ, false) := by linarith
