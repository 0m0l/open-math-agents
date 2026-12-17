import OMAStatements.S_mo_356819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356819.main := by
  intro p k a b c
  have h10 : ∀ k, (OMA.S_mo_356819.upper p a b c ^ k) 1 0 = 0 ∧ (OMA.S_mo_356819.upper p a b c ^ k) 1 1 = b ^ k ∧ (OMA.S_mo_356819.upper p a b c ^ k) 0 0 = a ^ k ∧ (a-b) * (OMA.S_mo_356819.upper p a b c ^ k) 0 1 = c * (a ^ k-b ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have u00 : OMA.S_mo_356819.upper p a b c 0 0 = a := rfl
      have u01 : OMA.S_mo_356819.upper p a b c 0 1 = c := rfl
      have u10 : OMA.S_mo_356819.upper p a b c 1 0 = 0 := rfl
      have u11 : OMA.S_mo_356819.upper p a b c 1 1 = b := rfl
      rw [pow_succ]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, u00, u01, u10, u11]
      refine ⟨by ring, by ring, by ring, ?_⟩
      linear_combination b * h4
  exact (h10 k).2.2
