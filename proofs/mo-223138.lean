import OMAStatements.S_mo_223138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_223138.main := by
  refine ⟨fun ι n u a x hx y hy s t hs ht hst ρ => ?_,
    fun ι n u a k hk x => forall_congr' fun ρ => by
      rw [smul_dotProduct, smul_eq_mul, ← mul_neg, mul_le_mul_iff_right₀ hk],
    fun ι n u a m x => forall_congr' fun ρ => by
      rw [add_dotProduct, neg_add', sub_le_iff_le_add],
    fun x => by simp [OMA.S_mo_223138.toricPoly, Fin.forall_fin_two, dotProduct],
    fun m => by norm_cast; omega⟩
  obtain rfl := eq_sub_of_add_eq' hst
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  linarith [mul_nonneg hs (sub_nonneg.2 (hx ρ)), mul_nonneg ht (sub_nonneg.2 (hy ρ))]
