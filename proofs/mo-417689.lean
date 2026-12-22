import OMAStatements.S_mo_417689
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417689.main) := by
  rintro ⟨C, hC, H⟩
  set K : ℝ := 7 / 2 + 5 / 2 * |Real.log C| with hK
  have hK0 : 0 ≤ K := by positivity
  set δ : ℝ := 2 / 5 * Real.exp (-K) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 2 / 5 := by
    have : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  obtain ⟨s, hs1, hs2⟩ := H 2 ![1 - δ, δ] ![3 / 5, 2 / 5]
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two])
    (by simp [Fin.sum_univ_two]; norm_num)
  have h0 : (0 : Fin 2) ∈ s := by
    by_contra h0
    have hsub : s ⊆ {1} := by
      intro i hi
      fin_cases i
      · exact absurd hi h0
      · simp
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := ![(3 : ℝ) / 5, 2 / 5])
      (by intro i _ _; fin_cases i <;> norm_num)
    simp at this
    linarith
  have hx : 1 - δ ≤ ∑ i ∈ s, ![1 - δ, δ] i := by
    have := Finset.single_le_sum (f := ![1 - δ, δ])
      (fun i _ => by fin_cases i <;> simp <;> linarith) h0
    simpa using this
  have hKL : 2 / 5 * K - 2 / 5 ≤
      ∑ i, ![(3 : ℝ) / 5, 2 / 5] i * Real.log (![(3 : ℝ) / 5, 2 / 5] i / ![1 - δ, δ] i) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have e1 : Real.log (2 / 5 / δ) = K := by
      have : 2 / 5 / δ = Real.exp K := by
        rw [hδ, Real.exp_neg]
        field_simp
      rw [this, Real.log_exp]
    have e2 : -2 / 3 ≤ Real.log (3 / 5 / (1 - δ)) := by
      have h := Real.one_sub_inv_le_log_of_pos (x := 3 / 5 / (1 - δ)) (by
        apply div_pos (by norm_num); linarith)
      rw [inv_div] at h
      have : (1 - δ) / (3 / 5) ≤ 5 / 3 := by
        rw [div_le_iff₀ (by norm_num)]; linarith
      linarith
    rw [e1]
    linarith
  have hb : C * Real.exp (-(∑ i, ![(3 : ℝ) / 5, 2 / 5] i *
      Real.log (![(3 : ℝ) / 5, 2 / 5] i / ![1 - δ, δ] i))) ≤ Real.exp (-1) := by
    calc _ ≤ C * Real.exp (-1 - Real.log C) := by
          gcongr
          linarith [le_abs_self (Real.log C)]
      _ = Real.exp (-1) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log C), Real.exp_log hC]
          field_simp
  linarith [Real.exp_neg_one_lt_half]
