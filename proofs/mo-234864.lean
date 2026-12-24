import OMAStatements.S_mo_234864

open OMA.S_mo_234864

theorem OMA.solution : type_of% @OMA.S_mo_234864.main := by
  constructor
  · intro α ha h₁ m n p q hp hp₁ hq hq₁
    have pos_sum (k : ℕ) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i)
        (hs : ∑ i, f i = 1) : 0 < ∑ i, f i ^ α := by
      have hex : ∃ i, 0 < f i := by
        by_contra hn
        push_neg at hn
        have hz : ∀ i, f i = 0 := fun i => le_antisymm (hn i) (hf i)
        simp [hz] at hs
      obtain ⟨i, hi⟩ := hex
      exact (Fintype.sum_pos_iff_of_nonneg (fun j => Real.rpow_nonneg (hf j) α)).2
        ⟨fun j => Real.rpow_nonneg (hf j) α, fun hh => (not_lt_of_ge (hh i)) (Real.rpow_pos_of_pos hi α)⟩
    have hp' := pos_sum m p hp hp₁
    have hq' := pos_sum n q hq hq₁
    unfold renyi
    rw [Fintype.sum_prod_type]
    simp_rw [Real.mul_rpow (hp _) (hq _), ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Real.log_mul hp'.ne' hq'.ne', mul_add]
  · let P : Fin 2 × Fin 2 → ℝ := fun x =>
      if x.1 = 0 then (if x.2 = 0 then 1/2 else 1/4)
      else (if x.2 = 0 then 1/4 else 0)
    refine ⟨P, ?_, ?_, ?_⟩
    · rintro ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> norm_num [P]
    · norm_num [P, Fintype.sum_prod_type, Fin.sum_univ_two]
    · have hP : ∑ x, P x ^ (2 : ℝ) = (3/8 : ℝ) := by
        norm_num [Real.rpow_two, P, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hL : ∑ i : Fin 2, (∑ j : Fin 2, P (i,j)) ^ (2 : ℝ) = (5/8 : ℝ) := by
        norm_num [Real.rpow_two, P, Fin.sum_univ_two]
      have hR : ∑ j : Fin 2, (∑ i : Fin 2, P (i,j)) ^ (2 : ℝ) = (5/8 : ℝ) := by
        norm_num [Real.rpow_two, P, Fin.sum_univ_two]
      unfold renyi
      rw [hP, hL, hR]
      have hh : Real.log (3/8 : ℝ) < Real.log ((5/8 : ℝ) * (5/8 : ℝ)) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_mul (by norm_num) (by norm_num)] at hh
      norm_num
      linarith
