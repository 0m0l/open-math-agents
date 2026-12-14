import OMAStatements.S_mo_479825
-- Expand the product with Finset.prod_add and regroup the count exponents with Finset.prod_fiberwise, termwise.

open OMA.S_mo_479825

theorem OMA.solution : type_of% @OMA.S_mo_479825.main := by
  classical
  intro K _ n t x lam hx
  unfold hallLittlewood weyl
  congr 2
  simp_rw [sub_eq_neg_add, Finset.prod_add, Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, zpow_add₀ (hx _), zpow_natCast, Finset.prod_mul_distrib, count, ← Finset.prod_const,
    Finset.prod_fiberwise', apply_ite, Finset.prod_ite, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (Finset.mem_powerset.1 hA), Finset.filter_notMem_eq_sdiff, ← neg_mul]
  ring
