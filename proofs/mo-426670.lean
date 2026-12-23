import OMAStatements.S_mo_426670
open Matrix
/-- The error e_r = z_r - x satisfies e_{r+1} = (1 - P A) e_r since P (y - A x) = 0; the row-sum bound contracts the sup norm by q. -/
theorem OMA.solution : type_of% @OMA.S_mo_426670.main := by
  intro m n k A S U V B hB P q hq0 hq1 hrow y x hx z hz C hC h0
  have hPx : P *ᵥ (y - A *ᵥ x) = 0 := by
    show OMA.S_mo_426670.precond A B *ᵥ (y - A *ᵥ x) = 0
    simp only [OMA.S_mo_426670.precond]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  have hstep : ∀ r, z (r+1) - x = (1 - P * A) *ᵥ (z r - x) := by
    intro r
    rw [hz r, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have : y - A *ᵥ z r = (y - A *ᵥ x) - A *ᵥ (z r - x) := by
      rw [Matrix.mulVec_sub]; abel
    rw [this, Matrix.mulVec_sub, hPx]; abel
  have key : ∀ r i, |z r i - x i| ≤ q ^ r * C := by
    intro r
    induction r with
    | zero => intro i; simpa using h0 i
    | succ r ih =>
      intro i
      have e := congrFun (hstep r) i
      simp only [Pi.sub_apply] at e
      rw [e, Matrix.mulVec, dotProduct]
      calc |∑ j, (1 - P * A : OMA.S_mo_426670.Mat n n) i j * (z r - x) j|
          ≤ ∑ j, |(1 - P * A : OMA.S_mo_426670.Mat n n) i j * (z r - x) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |(1 - P * A : OMA.S_mo_426670.Mat n n) i j| * (q ^ r * C) := by
            apply Finset.sum_le_sum; intro j _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _)
        _ = (∑ j, |(1 - P * A : OMA.S_mo_426670.Mat n n) i j|) * (q ^ r * C) := by rw [Finset.sum_mul]
        _ ≤ q * (q ^ r * C) :=
            mul_le_mul_of_nonneg_right (hrow i) (mul_nonneg (pow_nonneg hq0 _) hC)
        _ = q ^ (r+1) * C := by ring
  refine ⟨key, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  have hlim : Filter.Tendsto (fun r : ℕ => q ^ r * C) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C
  have h3 : Filter.Tendsto (fun r => z r i - x i) Filter.atTop (nhds 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2
      (squeeze_zero (fun _ => abs_nonneg _) (fun r => key r i) hlim)
  simpa using h3.add_const (x i)
