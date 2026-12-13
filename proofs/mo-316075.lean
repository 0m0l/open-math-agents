import OMAStatements.S_mo_316075

open MeasureTheory Filter OMA.S_mo_316075

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  have hupper : Tendsto (fun n => C * mean μ f (B n)) atTop (nhds 0) := by
    simpa using hlim.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro n
    unfold mean
    exact div_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hf)) (hr n).le
  · intro n
    unfold mean
    have hint_le : (∫ x in R n, f x ∂μ) ≤ ∫ x in B n, f x ∂μ :=
      setIntegral_mono_set (hfi n) (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall (hsub n))
    have hint_nn : 0 ≤ ∫ x in B n, f x ∂μ :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hf)
    dsimp only
    rw [mul_div_assoc', div_le_div_iff₀ (hr n) (hb n)]
    have h1 := mul_le_mul_of_nonneg_right hint_le (hb n).le
    have h2 := mul_le_mul_of_nonneg_left (hvol n) hint_nn
    linarith
