import OMAReductions.R_arxiv_1906_04971_R1
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_1906_04971_R1.H1 := by
  intro X u v B bound ray
  refine linearIndependent_iff'.mpr ?_
  intro s g he i hi
  by_contra hn
  let M := ∑ j ∈ s, |g j| * B j
  have hp := abs_pos.mpr hn
  obtain ⟨x,hx,hz⟩ := ray i (M / |g i|)
  have eq := congrFun he x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
  have row : ∑ j ∈ s, g j * (u j x - v j x) = g i * u i x := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,eq,sub_zero]
    exact sum_eq_single_of_mem i hi (fun j _ h => by rw [hz j h,mul_zero])
  have le : |g i * u i x| ≤ M := by
    rw [← row]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using bound j x) (abs_nonneg _)
  rw [abs_mul,mul_comm] at le
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (le_abs_self _) hp.le).trans le))
    ((div_lt_iff₀ hp).mp hx)
