import OMAReductions.R_Erdos1152_erdos_1152_R1_H2_R1
import Mathlib

-- Step Erdos1152.erdos_1152.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1152.erdos_1152.R1.H2.R1
-- Credit: @ehsanmok

open Polynomial Finset

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R1_H2_R1.H1 := by
  intro s t hst f p hdeg hs e he w
  have hdeg' : p.degree < (t.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : p.natDegree < t.card))
  have hzero : ∑ x ∈ t, p.eval x * w x = 0 := by
    have h := Lagrange.coeff_eq_sum (v := id) Function.injective_id.injOn hdeg'
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg] at h
    exact h ▸ sum_congr rfl fun x _ => by simp [w, div_eq_mul_inv]
  have h1 : ∑ x ∈ t, f x * w x = ∑ x ∈ t \ s, (f x - p.eval x) * w x := by
    rw [sum_subset sdiff_subset fun x hx hn => by simp [hs x (by simpa [hx] using hn)]]
    simp [sub_mul, sum_sub_distrib, hzero]
  rw [h1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (he x hx) (abs_nonneg _)
