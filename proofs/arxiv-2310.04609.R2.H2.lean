import OMAReductions.R_arxiv_2310_04609_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_arxiv_2310_04609_R2.H2 := by
  intro X inst P w p q hp row hw stat pos norm step a b
  have ha (i j) := mul_nonneg (pos i) (hp i j)
  have hq (j) : 0 ≤ q j := by
    rw [← step]
    exact sum_nonneg (fun i _ => ha i j)
  have out (i) : ∑ j, p i * P i j = p i := by rw [← mul_sum,row,mul_one]
  have mass : ∑ i, ∑ j, p i * P i j = 1 := by simp_rw [out,norm]
  have nq : ∑ j, q j = 1 := by
    simp_rw [← step]
    rw [sum_comm]
    exact mass
  have supp (i j) (h : q j = 0) : p i * P i j = 0 := by
    apply le_antisymm _ (ha i j)
    exact (single_le_sum (f := fun i => p i * P i j) (fun i _ => ha i j)
      (mem_univ i)).trans_eq ((step j).trans h)
  refine ⟨hq,nq,fun e => ha _ _,?_,?_,?_,?_,?_⟩
  · intro e
    exact mul_nonneg (mul_nonneg (hw _).le (hp _ _)) (div_nonneg (hq _) (hw _).le)
  · rintro ⟨i,j⟩ h
    change w i * P i j * (q j / w j) = 0 at h
    change p i * P i j = 0
    rcases mul_eq_zero.mp h with h|h
    · rw [(mul_eq_zero.mp h).resolve_left (hw i).ne',mul_zero]
    · exact supp i j ((div_eq_zero_iff.mp h).resolve_right (hw j).ne')
  · rw [Fintype.sum_prod_type]
    exact mass
  · rw [Fintype.sum_prod_type,sum_comm,← nq]
    apply sum_congr rfl
    intro j _
    dsimp only [b]
    rw [← sum_mul,stat,mul_div_cancel₀ _ (hw j).ne']
  · have eq (i j : X) :
        a (i,j) * Real.log (a (i,j) / b (i,j)) =
          p i * P i j * Real.log (p i / w i) - p i * P i j * Real.log (q j / w j) := by
      dsimp only [a,b]
      by_cases h : p i * P i j = 0
      · rw [h]; simp
      obtain ⟨u,v⟩ := mul_ne_zero_iff.mp h
      have z : q j ≠ 0 := fun he => h (supp i j he)
      rw [← mul_sub,← Real.log_div (div_ne_zero u (hw i).ne') (div_ne_zero z (hw j).ne')]
      congr 2
      rw [div_mul_eq_div_div, mul_div_mul_right _ _ v]
    rw [Fintype.sum_prod_type]
    simp_rw [eq,sum_sub_distrib]
    congr 1
    · simp_rw [← sum_mul,out]
    · rw [sum_comm]
      simp_rw [← sum_mul,step]
