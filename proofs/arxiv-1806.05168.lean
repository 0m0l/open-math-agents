import OMAStatements.S_arxiv_1806_05168
import Mathlib
open OMA.S_arxiv_1806_05168

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_05168.main := by
  intro I W T _ _ _ s ν m d hm hd x y B h
  have e1 : ∀ i, m i (merge (lowerTwo (s i) (x i))) =
      ν (m i (merge (x i))) + (m i (turnerMerge (x i)) + m i (turnerMerge (x i))) := by
    intro i
    have : merge (lowerTwo (s i) (x i)) = lowerOne (s i) (merge (x i)) + (turnerMerge (x i) + turnerMerge (x i)) := by
      simp only [merge, lowerTwo, lowerOne, turnerMerge, Prod.mk_add_mk, map_add]
      ext <;> (try simp) <;> abel
    rw [this, map_add, map_add, ← hm]
  have e2 : ∀ i, d i (split (lowerOne (s i) (y i))) =
      ν (d i (split (y i))) - (d i (turnerSplit (y i)) + d i (turnerSplit (y i))) := by
    intro i
    have : split (lowerOne (s i) (y i)) = lowerTwo (s i) (split (y i)) - (turnerSplit (y i) + turnerSplit (y i)) := by
      simp only [split, lowerTwo, lowerOne, turnerSplit, Prod.mk_add_mk, Prod.mk_sub_mk, map_add, map_zero]
      ext <;> (try simp) <;> abel
    rw [this, map_sub, map_add, ← hd]
  refine ⟨ν B + ∑ i, m i (turnerMerge (x i)) - ∑ i, d i (turnerSplit (y i)), ν B - ∑ i, d i (turnerSplit (y i)), ?_, ?_⟩
  · have hν : ν (B + B) = ∑ i, ν (m i (merge (x i))) + ∑ i, ν (d i (split (y i))) := by
      rw [← h]; simp only [differential, map_add, map_sum]
    simp only [differential, e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [map_add] at hν
    generalize ∑ i, ν (m i (merge (x i))) = A at *
    generalize ∑ i, ν (d i (split (y i))) = C at *
    generalize ∑ i, m i (turnerMerge (x i)) = P at *
    generalize ∑ i, d i (turnerSplit (y i)) = Q at *
    generalize ν B = N at *
    rw [← sub_eq_zero]
    have : A + (P + P) + (C - (Q + Q)) - (N + P - Q + (N + P - Q)) = (A + C) - (N + N) := by abel
    rw [this, hν, sub_self]
  · abel
