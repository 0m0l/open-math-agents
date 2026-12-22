import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1

/-! A dense sum of bounded fiber sizes forces many large fibers. -/

-- Credit: @longvvy

open scoped Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro α B f n hn hB hf hsum
  let large := fun e => ε / 2 * (n : ℝ) ≤ f e
  rw [← Finset.sum_filter_add_sum_filter_not B large] at hsum
  have hlarge : (∑ e ∈ B.filter large, (f e : ℝ)) ≤ ∑ _e ∈ B.filter large, (n : ℝ) :=
    Finset.sum_le_sum fun e he => Nat.cast_le.mpr (hf e (Finset.mem_filter.mp he).1)
  have hsmall : (∑ e ∈ B.filter (fun e => ¬ large e), (f e : ℝ)) ≤
      ∑ _e ∈ B.filter (fun e => ¬ large e), ε / 2 * (n : ℝ) :=
    Finset.sum_le_sum fun _ he => (lt_of_not_ge (Finset.mem_filter.mp he).2).le
  simp only [Finset.sum_const, nsmul_eq_mul] at hlarge hsmall
  have hcard : ((B.filter (fun e => ¬ large e)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_filter_le B (fun e => ¬ large e)).trans hB
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by positivity)
  linarith only [hsum, hlarge, hsmall,
    mul_le_mul_of_nonneg_right hcard (show 0 ≤ ε / 2 * (n : ℝ) by positivity)]
