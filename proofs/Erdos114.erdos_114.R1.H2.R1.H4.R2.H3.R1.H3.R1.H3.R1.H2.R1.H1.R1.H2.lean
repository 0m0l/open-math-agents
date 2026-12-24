import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @para1lel
/-! A two-critical-point certificate, in the setting of Zhang, arXiv:2611.12830.
For critical points z and tz, the equation F'(tz) - t^m F'(z) = 0 has
no leading term. We use it twice, first to bound |z|, then to bound the
difference of the critical values. -/
-- Golf: same two-critical-point idea, checked with linear_combination on the expanded sums. Notes above describe the earlier proof.

open Complex renaming norm_natCast→za
open Polynomial Finset
lemma ce {A:ℕ→ℝ} {F:ℂ[X]} (H:∀t:ℂ,‖t‖≤1→∃(R:ℝ) (b a:ℂ),0< R∧(∑j∈range 5,((j+1:ℕ):ℝ)*A (j+1)*‖1+b*(t^j-t^5)‖*R^j)<6*R^5∧(∑j∈range 5,A (j+1)*‖(6:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^6+a*(t^j-t^5))‖*R^(j+1))≤6*(1999/1000:ℝ)) (M:F.Monic) (d:F.natDegree=6) (h:∀j∈range 5,‖F.coeff (j+1)‖≤ A (j+1)) (D:Metric.diam (F.eval '' {z:ℂ|F.derivative.IsRoot z})=2):False:=by
  have T:=M.coeff_natDegree
  rw [d] at T
  have k (z:ℂ):F.eval z=(∑j∈range 5,F.coeff (j+1)*z^(j+1))+F.coeff 0+z^6:=by
    rw [eval_eq_sum_range,d,sum_range_succ,T,sum_range_succ']
    simp
  have l {z:ℂ} (h:F.derivative.IsRoot z):∑j∈range 5,(j+1:ℕ)*F.coeff (j+1)*z^j=-(6*z^5):=by
    rw [IsRoot,eval_eq_sum_range' (n:=6) (by have:=natDegree_derivative_le F;omega),sum_range_succ,coeff_derivative,T] at h
    simp only [coeff_derivative,mul_comm (F.coeff _)] at h
    push_cast at *
    linear_combination h
  have o {z w:ℂ} (hz:F.derivative.IsRoot z) (hw:F.derivative.IsRoot w) (x:‖w‖≤‖z‖):dist (F.eval z) (F.eval w)≤1999/1000:=by
    obtain ⟨t,y,rfl⟩:∃t,‖t‖≤1∧w=t*z:=⟨w/z,by rw [norm_div];exact div_le_one_of_le₀ x (norm_nonneg _),(div_mul_cancel_of_imp (by rintro rfl;simpa using x)).symm⟩
    obtain ⟨R,b,a,r,h1,h2⟩:=H t y
    have l1:=l hz
    have l2:=l hw
    have e1:∑j∈range 5,(j+1:ℕ)*F.coeff (j+1)*(1+b*(t^j-t^5))*z^j=-(6*z^5):=by
      simp only [sum_range_succ,range_zero,sum_empty] at *
      linear_combination (1-b*t^5)*l1+b*l2
    have e2:∑j∈range 5,F.coeff (j+1)*(6*(1-t^(j+1))-(j+1:ℕ)*(1-t^6+a*(t^j-t^5)))*z^(j+1)=6*(F.eval z-F.eval (t*z)):=by
      rw [k,k]
      simp only [sum_range_succ,range_zero,sum_empty] at *
      push_cast at *
      linear_combination -z*((1-a*t^5-t^6)*l1+a*l2)
    have x:‖z‖< R:=by
      by_contra! x
      have p:=r.trans_le x
      refine (mul_lt_mul_of_pos_right h1 (pow_pos p 5)).not_ge ?_
      calc _=‖∑j∈range 5,(j+1:ℕ)*F.coeff (j+1)*(1+b*(t^j-t^5))*z^j‖*R^5:=by
            rw [e1]
            simp
            ring
        _≤_:=by
            refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
            rw [sum_mul,sum_mul]
            refine sum_le_sum fun j j5=>?_
            have q:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.le x (5-j)) (by positivity:0≤ R^j*‖z‖^j)
            have y:=(mem_range.1 j5).le
            have q:‖z‖^j*R^5≤ R^j*‖z‖^5:=by
              rw [←pow_sub_mul_pow R y,←pow_sub_mul_pow ‖z‖ y]
              linarith
            rw [norm_mul,norm_mul,norm_mul,norm_pow,mul_assoc,mul_assoc _ (R^j),za]
            have:=h j j5
            have:=(norm_nonneg _).trans this
            gcongr
    have:=norm_sum_le (range 5) fun j=>F.coeff (j+1)*(6*(1-t^(j+1))-(j+1:ℕ)*(1-t^6+a*(t^j-t^5)))*z^(j+1)
    rw [e2,norm_mul,←dist_eq_norm] at this
    have:=(this.trans (sum_le_sum fun j j5=>?_)).trans h2
    · norm_num at this
      linarith
    · rw [norm_mul,norm_mul,norm_pow]
      have:=h j j5
      have:=(norm_nonneg _).trans this
      gcongr
  have:=Metric.diam_le_of_forall_dist_le (C:=1999/1000) (by norm_num) (s:=F.eval '' {z:ℂ|F.derivative.IsRoot z}) (by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    rcases le_total ‖w‖ ‖z‖ with h|h
    · exact o hz hw h
    · rw [dist_comm]
      exact o hw hz h)
  linarith
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2:=by
  intro H F M d c D _ _ _
  by_contra! h
  refine ce (A:=fun k=>if k=1 then 670/1000 else if k=2 then 715/1000 else if k=3 then 3/5 else if k=4 then 3/5 else 0) H M d (fun j k=>?_) D
  have:=mem_range.1 k
  interval_cases j <;> norm_num [c] <;> linarith
