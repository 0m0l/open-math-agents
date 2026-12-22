import OMAStatements.S_mo_115222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115222.main := by
  intro P I hI e H special hneg hH z hz1 hz2
  classical
  have he : z e ≠ 0 := by
    intro hze
    have : 0 ≤ OMA.S_mo_115222.degree z (I e) := by
      unfold OMA.S_mo_115222.degree
      apply Finset.sum_nonneg
      intro i hi
      have hi' : z i ≠ 0 := Finsupp.mem_support_iff.1 hi
      have hne : e ≠ i := fun h => hi' (h ▸ hze)
      exact mul_nonneg (by positivity) (hI e i hne)
    linarith
  refine ⟨he, ?_⟩
  by_contra hall
  push Not at hall
  have hz : z = Finsupp.single e (z e) := by
    ext j
    by_cases hj : j = e
    · subst hj; simp
    · simp [Finsupp.single_apply, Ne.symm hj, hall j hj]
  apply hH (z e)
  rw [← hz2, hz]
  unfold OMA.S_mo_115222.degree
  rw [Finsupp.sum_single_index (by simp)]
  simp
