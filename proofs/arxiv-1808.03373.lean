import OMAStatements.S_arxiv_1808_03373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03373.main := by
  intro ι active source internal x xN sv arr turn hsrc hint harr hturn hx
  have e1 : ∑ j ∈ active, xN j ^ 2 - ∑ j ∈ active, x j ^ 2 =
      ∑ j ∈ active, (xN j - x j) ^ 2 + 2 * ∑ j ∈ active, x j * (xN j - x j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  congr 2
  have hint' : ∀ i, ∑ j ∈ active, x j * turn i j = ∑ j ∈ internal, x j * turn i j := by
    intro i
    symm
    apply Finset.sum_subset hint
    intro j hj hjn
    rw [hturn i j hj hjn, mul_zero]
  have hsrc' : ∑ j ∈ active, x j * arr j = ∑ j ∈ source, x j * arr j := by
    symm
    apply Finset.sum_subset hsrc
    intro j _ hjn
    rw [harr j hjn, mul_zero]
  have e2 : ∀ j ∈ active, x j * (xN j - x j) =
      -(sv j * x j) + ∑ i ∈ active, sv i * (x j * turn i j) + x j * arr j := by
    intro j hj
    rw [hx j hj]
    have : x j * (x j - sv j + ∑ i ∈ active, turn i j * sv i + arr j - x j) =
        -(sv j * x j) + x j * ∑ i ∈ active, turn i j * sv i + x j * arr j := by ring
    rw [this, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_comm, hsrc']
  simp only [← Finset.mul_sum, hint', mul_add, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
