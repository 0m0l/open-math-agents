import OMAStatements.S_arxiv_1904_01188
import Mathlib

lemma OMA.S1904.green_abs (k y z : ℝ) :
    OMA.S_arxiv_1904_01188.greenKernel k y z = OMA.S_arxiv_1904_01188.greenKernel |k| y z := by
  unfold OMA.S_arxiv_1904_01188.greenKernel
  rcases le_total 0 k with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    simp only [neg_mul, Real.sinh_neg]
    rcases h.lt_or_eq with h' | h'
    · field_simp
    · subst h'; simp

lemma OMA.S1904.key (K y z : ℝ) (hK : 0 < K) (hyz : y ≤ z) :
    OMA.S_arxiv_1904_01188.greenKernel K y z =
      (Real.exp K * Real.exp (-K * |y - z|) +
        Real.exp (-K) * Real.exp (K * |y - z|) -
        Real.exp K * Real.exp (-K * (y + z)) -
        Real.exp (-K) * Real.exp (K * (y + z))) /
        (4 * K * Real.sinh K) := by
  unfold OMA.S_arxiv_1904_01188.greenKernel
  rw [max_eq_right hyz, min_eq_left hyz, abs_of_nonpos (by linarith : y - z ≤ 0)]
  have hs : 0 < Real.sinh K := Real.sinh_pos_iff.2 hK
  have ha := Real.exp_pos K
  have hb := Real.exp_pos (K * y)
  have hc := Real.exp_pos (K * z)
  have e1 : Real.exp (K * (1 - z)) = Real.exp K / Real.exp (K * z) := by
    rw [← Real.exp_sub]; ring_nf
  have e2 : Real.exp (-(K * (1 - z))) = Real.exp (K * z) / Real.exp K := by
    rw [← Real.exp_sub]; ring_nf
  have e3 : Real.exp (-K * -(y - z)) = Real.exp (K * y) / Real.exp (K * z) := by
    rw [← Real.exp_sub]; ring_nf
  have e4 : Real.exp (K * -(y - z)) = Real.exp (K * z) / Real.exp (K * y) := by
    rw [← Real.exp_sub]; ring_nf
  have e5 : Real.exp (-K * (y + z)) = 1 / (Real.exp (K * y) * Real.exp (K * z)) := by
    rw [← Real.exp_add, one_div, ← Real.exp_neg]; ring_nf
  have e6 : Real.exp (K * (y + z)) = Real.exp (K * y) * Real.exp (K * z) := by
    rw [← Real.exp_add]; ring_nf
  have e7 : Real.exp (-K) = 1 / Real.exp K := by rw [Real.exp_neg, one_div]
  have e8 : Real.exp (-(K * y)) = 1 / Real.exp (K * y) := by rw [Real.exp_neg, one_div]
  rw [Real.sinh_eq (K * (1 - z)), Real.sinh_eq (K * y), e1, e2, e3, e4, e5, e6, e7, e8]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_01188.main := by
  intro k hk y z _ _
  have hK : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
  rw [OMA.S1904.green_abs]
  rcases le_total y z with h | h
  · exact OMA.S1904.key _ y z hK h
  · have := OMA.S1904.key _ z y hK h
    unfold OMA.S_arxiv_1904_01188.greenKernel at this ⊢
    rw [max_comm, min_comm, this, abs_sub_comm, add_comm z y]
