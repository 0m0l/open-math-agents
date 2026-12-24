import OMAStatements.S_mo_307504

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307504.main) := by
  intro h
  let x : Fin 2 → Fin 1 → ℝ := fun i _ => i.val
  have hx : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    have hval : (i.val : ℝ) = (j.val : ℝ) := congrFun hij 0
    exact_mod_cast hval
  have hy : Function.Injective (-x) := by
    intro i j hij
    apply hx
    exact neg_injective (show -(x i) = -(x j) from hij)
  have hc := h 2 1 (by decide) (by decide)
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hm := hc.midpoint_mem (x := x) (y := -x) hx hy
  rw [midpoint_eq_smul_add, add_neg_cancel, smul_zero] at hm
  have hz : Function.Injective (0 : Fin 2 → Fin 1 → ℝ) := hm
  have heq : (0 : Fin 2) = 1 := hz rfl
  exact (by decide : (0 : Fin 2) ≠ 1) heq
