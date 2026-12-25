import OMAStatements.S_mo_248759

/-!
Source: https://mathoverflow.net/questions/248759
Credit: @Kay0k1

Central involution only: for minus identity on 24 real dimensions, twelve rotation planes have odd weights. The Pontryagin weight sum vanishes modulo four, hence its half vanishes modulo two. Arithmetic of the cyclic restriction formula only, not global Co0 cohomology.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248759.main := by
  intro w h
  have e : (∑ i, (w i)^2) = 4 * (∑ i, (w i / 2 * (w i / 2 + 1))) + 12 := by
    rw [Finset.mul_sum]
    have c : (12 : ℤ) = ∑ _i : Fin 12, (1 : ℤ) := by simp
    rw [c, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    generalize hk : w i / 2 = k
    have hw : w i = 2*k+1 := by have := h i; omega
    rw [hw]
    ring
  omega
