import OMAStatements.S_mo_171442

open MeasureTheory OMA.S_mo_171442

theorem OMA.solution : type_of% @OMA.S_mo_171442.main := by
  intro b hb hm _ s
  have add_int (u v : ℝ) :
      Psi b u + (∫ x in u..v, b x) = Psi b v :=
    intervalIntegral.integral_add_adjacent_intervals
      (hb.intervalIntegrable ..) (hb.intervalIntegrable ..)
  have hmax (r : ℝ) : b s * r - Psi b r ≤ b s * s - Psi b s := by
    rcases le_total r s with hrs | hsr
    · have h : (∫ x in r..s, b x) ≤ ∫ _ in r..s, b s :=
        intervalIntegral.integral_mono_on hrs (hb.intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..) (fun x hx => hm hx.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith [add_int r s]
    · have h : (∫ _ in s..r, b s) ≤ ∫ x in s..r, b x :=
        intervalIntegral.integral_mono_on hsr (continuous_const.intervalIntegrable ..)
          (hb.intervalIntegrable ..) (fun x hx => hm hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith [add_int s r]
  have hstar : PsiStar b (b s) = b s * s - Psi b s :=
    ciSup_eq_of_forall_le_of_forall_lt_exists_gt hmax (fun _ hw => ⟨s, hw⟩)
  rw [hstar]
  ring
