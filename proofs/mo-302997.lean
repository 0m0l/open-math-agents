import OMAStatements.S_mo_302997

-- Credit: Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
-- ORCID: https://orcid.org/0009-0008-8073-5416
-- Source: https://mathoverflow.net/questions/302997
-- Prior checker proof and the mixed-power recurrence: @AndrewG179, PR #164795.
-- AI assistance: OpenAI Codex.

open scoped Matrix.Norms.Frobenius

private theorem stochastic_pow_norm_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin d)) (m : ℕ) :
    ‖A ^ m‖ ≤ Real.sqrt d := by
  have h := (Matrix.rowStochastic ℝ (Fin d)).pow_mem hA m
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt ?_
  calc
    _ ≤ ∑ i, ∑ j, (A ^ m) i j := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h.1 i j)]
        simpa [pow_two] using mul_le_mul_of_nonneg_left
          (Matrix.le_one_of_mem_rowStochastic h (i := i) (j := j)) (h.1 i j)
    _ = _ := by simp [Matrix.sum_row_of_mem_rowStochastic h]

theorem OMA.solution : type_of% @OMA.S_mo_302997.main := by
  intro d n P Δ hP hQ
  let Q := P + Δ
  have hterm (m k : ℕ) : ‖Q ^ m * Δ * P ^ k‖ ≤ d * ‖Δ‖ := by
    calc
      _ ≤ ‖Q ^ m * Δ‖ * ‖P ^ k‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (Real.sqrt d * ‖Δ‖) * Real.sqrt d := by
        gcongr
        exact (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (stochastic_pow_norm_le hQ m) (norm_nonneg _))
        exact stochastic_pow_norm_le hP k
      _ = _ := by rw [mul_right_comm, Real.mul_self_sqrt (by positivity)]
  have accumulated (m k : ℕ) : ‖Q ^ m * P ^ k - P ^ m * P ^ k‖ ≤ (m : ℝ) * d * ‖Δ‖ := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      have hstep : Q ^ (m + 1) * P ^ k - P ^ (m + 1) * P ^ k =
          Q ^ m * Δ * P ^ k + (Q ^ m * P ^ (k + 1) - P ^ m * P ^ (k + 1)) := by
        rw [pow_succ Q, pow_succ P m, pow_succ' P k]
        dsimp [Q]
        noncomm_ring
      rw [hstep]
      exact (norm_add_le _ _).trans ((add_le_add (hterm m k) (ih (k + 1))).trans_eq
        (by push_cast; ring))
  refine le_min ?_ ?_
  · simpa [Q] using accumulated n 0
  · exact (norm_sub_le _ _).trans ((add_le_add (stochastic_pow_norm_le hQ n)
      (stochastic_pow_norm_le hP n)).trans_eq (by ring))
