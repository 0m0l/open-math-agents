import OMAStatements.S_mo_84604
import Mathlib

lemma OMA.pt_mo84604 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b / (a + b) ≤ min a b ∧ min a b ≤ 2 * (a * b / (a + b)) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · have : a = 0 := by linarith
    have : b = 0 := by linarith
    subst a; subst b; simp
  · constructor
    · rw [div_le_iff₀ h]
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab]; nlinarith
      · rw [min_eq_right hab]; nlinarith
    · rw [mul_div_assoc', le_div_iff₀ h]
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab]; nlinarith
      · rw [min_eq_right hab]; nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_84604.main := by
  intro X _ a b ha hb
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Finset.sum_le_sum fun x _ => (OMA.pt_mo84604 _ _ (ha x) (hb x)).1
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => (OMA.pt_mo84604 _ _ (ha x) (hb x)).2
  · intro c hc; norm_num; linarith
