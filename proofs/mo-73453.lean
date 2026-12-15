import OMAStatements.S_mo_73453
import Mathlib
open OMA.S_mo_73453
 theorem OMA.solution : type_of% @OMA.S_mo_73453.main := by
  intro a b ha hb h d
  constructor
  · unfold surface radius
    fun_prop
  intro u
  let c := inner ℝ (d : V) (u : V)
  have hc : |c| ≤ 1 := by simpa [c, d.property, u.property] using abs_real_inner_le_norm d.val u.val
  obtain ⟨cl, cr⟩ := abs_le.mp hc
  obtain ⟨pa, ab⟩ := h u
  have lo : a u ≤ radius a b d u := by unfold radius; change a u ≤ (a u + b u)/2 + c * ((b u - a u)/2); nlinarith [mul_nonneg (show 0 ≤ c + 1 by linarith) (sub_nonneg.mpr ab.le)]
  have hn : ‖surface a b d u‖ = radius a b d u := by simp [surface, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pa.le.trans lo), u.property]
  rw [hn]
  refine ⟨lo, ?_, ?_, ?_, ?_, ?_⟩
  · change (a u + b u)/2 + c * ((b u - a u)/2) ≤ b u
    nlinarith [mul_nonneg (sub_nonneg.mpr cr) (sub_nonneg.mpr ab.le)]
  · intro hp
    exact lt_add_of_pos_right _ (mul_pos hp (by linarith : 0 < (b u - a u)/2))
  · intro hn'
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos hn' (by linarith : 0 < (b u - a u)/2))
  · intro he
    unfold radius
    simp only [he, real_inner_self_eq_norm_sq, d.property]
    ring
  · intro he
    unfold radius
    simp only [he, inner_neg_right, real_inner_self_eq_norm_sq, d.property]
    ring
