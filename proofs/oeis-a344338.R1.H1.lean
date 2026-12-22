import OMAReductions.R_oeis_a344338_R1
import Mathlib

/-! For a fixed length `l ≥ 2` and exponent `n ≥ 1`, the sum `∑ i < l, (a + i) ^ n` is strictly
increasing in the starting point `a`, so two representations of `N` with the same length have the
same starting point. -/

theorem OMA.solution : OMA.R_oeis_a344338_R1.H1 := by
  intro n N a l a' l' hn h h' hll
  unfold OMA.S_oeis_a344338.IsRep at h h'
  obtain ⟨-, hl, hN⟩ := h
  obtain ⟨-, -, hN'⟩ := h'
  subst hll
  have hne : (Finset.range l).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  by_contra hab
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hs : ∑ i ∈ Finset.range l, (a + i) ^ n < ∑ i ∈ Finset.range l, (a' + i) ^ n :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => Nat.pow_lt_pow_left (by omega) (by omega)
    rw [← hN, ← hN'] at hs
    exact lt_irrefl _ hs
  · have hs : ∑ i ∈ Finset.range l, (a' + i) ^ n < ∑ i ∈ Finset.range l, (a + i) ^ n :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => Nat.pow_lt_pow_left (by omega) (by omega)
    rw [← hN, ← hN'] at hs
    exact lt_irrefl _ hs
