import OMAStatements.S_mo_311198
import Mathlib
open OMA.S_mo_311198 in
theorem OMA.solution : type_of% @OMA.S_mo_311198.main := by
  classical
  intro d k M ε hε
  unfold coveringNumber
  refine le_iInf fun n => le_iInf fun hn => ?_
  obtain ⟨p, hp⟩ := hn
  apply ENNReal.div_le_of_le_mul
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i =>
    if h : i < n then Metric.closedBall (p ⟨i, h⟩) ε else ∅
  have hc : M ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hp hx)
    exact Set.mem_iUnion.mpr ⟨i.val, by simpa [U, i.isLt] using hi⟩
  have hd : ∀ i, Metric.ediam (U i) ≤ ENNReal.ofReal (2 * ε) := by
    intro i
    dsimp [U]
    split_ifs
    · apply Metric.ediam_le
      intro x hx y hy
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      calc
        dist x y ≤ dist x (p ⟨i, by assumption⟩) + dist y (p ⟨i, by assumption⟩) := dist_triangle_right _ _ _
        _ ≤ ε + ε := add_le_add hx hy
        _ = 2 * ε := by ring
    · simp
  refine le_trans (iInf_le_of_le U (iInf_le_of_le hc (iInf_le_of_le hd le_rfl))) ?_
  have hs : (∑' i, if U i = ∅ then 0 else Metric.ediam (U i) ^ k) =
      ∑ i ∈ Finset.range n, if U i = ∅ then 0 else Metric.ediam (U i) ^ k := by
    apply tsum_eq_sum
    intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    simp [U, not_lt.mpr hi]
  rw [hs]
  calc
    _ ≤ ∑ i ∈ Finset.range n, (ENNReal.ofReal (2 * ε)) ^ k := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs
      · exact zero_le
      · exact pow_le_pow_left' (hd i) k
    _ = _ := by simp [mul_comm]
