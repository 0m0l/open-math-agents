import OMAStatements.S_mo_157999

/-!
Source: https://mathoverflow.net/questions/157999
Credit: @Kay0k1

Exact finite-height average in the structured case of Selmer groups modeled by F3 vector spaces of dimensions at most two. Formula uses rank-one and rank-two counts only; no arithmetic distribution or asymptotic asserted.
-/

open OMA.S_mo_157999

theorem OMA.solution : type_of% @OMA.S_mo_157999.main := by
  intro I _ _ r hr
  have h : ∀ i, (Fintype.card (Fin (r i) → Fin 3) : ℚ) = 1 +
      2 * (if r i = 1 then 1 else 0) + 8 * (if r i = 2 then 1 else 0) := by
    intro i
    have hi := hr i
    interval_cases e : r i <;> norm_num [Fintype.card_fun]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hn : (Fintype.card I : ℚ) ≠ 0 := by positivity
  field_simp
  <;> ring
