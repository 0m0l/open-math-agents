import OMAStatements.S_mo_234864
import Mathlib

open OMA.S_mo_234864 in
theorem OMA.solution : type_of% @OMA.S_mo_234864.main := by
  refine ⟨?_, ?_⟩
  · intro α hα hα1 m n p q hp hps hq hqs
    have hpos : ∀ (k : ℕ) (r : Fin k → ℝ), (∀ i, 0 ≤ r i) → ∑ i, r i = 1 → 0 < ∑ i, r i ^ α := by
      intro k r hr hrs
      have hex : ∃ i, 0 < r i := by
        by_contra hne
        push_neg at hne
        have h0 : ∀ i, r i = 0 := fun i => le_antisymm (hne i) (hr i)
        simp [h0] at hrs
      obtain ⟨i, hi⟩ := hex
      calc (0 : ℝ) < r i ^ α := Real.rpow_pos_of_pos hi α
        _ ≤ ∑ j, r j ^ α :=
          Finset.single_le_sum (f := fun j => r j ^ α) (fun j _ => Real.rpow_nonneg (hr j) α) (Finset.mem_univ i)
    have hP := hpos m p hp hps
    have hQ := hpos n q hq hqs
    have hprod : ∑ x : Fin m × Fin n, (p x.1 * q x.2) ^ α = (∑ i, p i ^ α) * ∑ j, q j ^ α := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact Real.mul_rpow (hp i) (hq j)
    show (1 / (1 - α)) * Real.log (∑ x : Fin m × Fin n, (p x.1 * q x.2) ^ α)
        = (1 / (1 - α)) * Real.log (∑ i, p i ^ α) + (1 / (1 - α)) * Real.log (∑ j, q j ^ α)
    rw [hprod, Real.log_mul hP.ne' hQ.ne']
    ring
  · refine ⟨fun x => !![(1:ℝ)/2, 1/4; 1/4, 0] x.1 x.2, ?_, ?_, ?_⟩
    · rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> norm_num
    · rw [Fintype.sum_prod_type]
      norm_num [Fin.sum_univ_two]
    · have e1 : ∑ x : Fin 2 × Fin 2, (!![(1:ℝ)/2, 1/4; 1/4, 0] x.1 x.2) ^ (2:ℝ) = 3/8 := by
        rw [Fintype.sum_prod_type]
        norm_num [Fin.sum_univ_two, Real.rpow_two]
      have e2 : ∑ i : Fin 2, (∑ j : Fin 2, !![(1:ℝ)/2, 1/4; 1/4, 0] i j) ^ (2:ℝ) = 5/8 := by
        norm_num [Fin.sum_univ_two, Real.rpow_two]
      have e3 : ∑ j : Fin 2, (∑ i : Fin 2, !![(1:ℝ)/2, 1/4; 1/4, 0] i j) ^ (2:ℝ) = 5/8 := by
        norm_num [Fin.sum_univ_two, Real.rpow_two]
      show (1 / (1 - (2:ℝ))) * Real.log (∑ i : Fin 2, (∑ j : Fin 2, !![(1:ℝ)/2, 1/4; 1/4, 0] i j) ^ (2:ℝ))
          + (1 / (1 - (2:ℝ))) * Real.log (∑ j : Fin 2, (∑ i : Fin 2, !![(1:ℝ)/2, 1/4; 1/4, 0] i j) ^ (2:ℝ))
          < (1 / (1 - (2:ℝ))) * Real.log (∑ x : Fin 2 × Fin 2, (!![(1:ℝ)/2, 1/4; 1/4, 0] x.1 x.2) ^ (2:ℝ))
      rw [e1, e2, e3]
      have h1 : Real.log (3/8 : ℝ) < Real.log (5/8) + Real.log (5/8) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      have h2 : (1 / (1 - (2:ℝ))) = -1 := by norm_num
      rw [h2]
      linarith
