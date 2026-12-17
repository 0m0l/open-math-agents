import OMAStatements.S_arxiv_2503_04255

/-!
Entrywise factorization of the star inner product for separable wavelets.
The two factors sharing the first variable are paired, as are the two
sharing the second. Integration over the product space then separates.
Following Tarif and Maaroufi, Proposition 3.2.
Credit: @Oceanswave
-/

open MeasureTheory OMA.S_arxiv_2503_04255

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255.main := by
  intro f g r u
  ext i j
  change (∫ z : ℝ × ℝ, (f i z.1 * g i z.2) * (r j z.1 * u j z.2)) =
    (∫ x : ℝ, f i x * r j x) * ∫ y : ℝ, g i y * u j y
  rw [Measure.volume_eq_prod]
  simpa only [mul_mul_mul_comm (f i _) (g i _) (r j _) (u j _)] using
    (integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun x => f i x * r j x) (fun y => g i y * u j y))
