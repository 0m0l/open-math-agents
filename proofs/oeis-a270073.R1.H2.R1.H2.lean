import OMAReductions.R_oeis_a270073_R1_H2_R1
import Mathlib

/- Zhi-Wei Sun, https://oeis.org/A270073. Formalization by
   @keiichisince1986-bot and tail split by @dogaozden.
   Squarefree descent as described by @AllInStride in desk note 965607.
   All four coordinates scale together, so both the sign convention
   and the absolute value bound on the last coordinate are preserved. -/
-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a270073_R1_H2_R1.H2 := by
  intro n hn
  obtain ⟨m,q,hm,_,he,hf⟩ := Nat.sq_mul_squarefree_of_pos hn
  refine ⟨m,q,hm,hf,he,?_⟩
  rintro ⟨x,y,z,w,hxy,hw,h,k,hk⟩
  refine ⟨q*x,q*y,q*z,(q:ℤ)*w,Nat.mul_le_mul_left q hxy,?_,?_,(q:ℤ)*k,?_⟩
  · rw [abs_mul,abs_of_nonneg (show 0 ≤ (q:ℤ) by omega),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hw (by omega)
  · rw [← he]
    push_cast
    rw [h]
    ring
  · push_cast
    linear_combination (q:ℤ)^2 * hk
