import OMAStatements.S_mo_287928

-- Problem: mo-287928
-- Statement: statements/mo-287928.lean (declaration OMA.S_mo_287928.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ a b c h1 h2
  constructor
  · simp [OMA.S_mo_287928.errorSq, Fin.sum_univ_three, Matrix.diagonal, Matrix.vecMulVec]
    ring
  · intro μ ν w hw
    simp only [Fin.sum_univ_three] at hw
    simp [OMA.S_mo_287928.errorSq, Fin.sum_univ_three, Matrix.diagonal, Matrix.vecMulVec]
    have B0 : (b-μ)^2+(c-μ)^2+(a-ν)^2 ≥ (a-b)^2/2 := by nlinarith [sq_nonneg (b+c-2*μ), sq_nonneg (a-ν), h2]
    have B1 : (a-μ)^2+(c-μ)^2+(b-ν)^2 ≥ (a-b)^2/2 := by nlinarith [sq_nonneg (a+c-2*μ), sq_nonneg (b-ν), h1]
    have B2 : (a-μ)^2+(b-μ)^2+(c-ν)^2 ≥ (a-b)^2/2 := by nlinarith [sq_nonneg (a+b-2*μ), sq_nonneg (c-ν)]
    have e : (a - (μ + (ν-μ)*(w 0*w 0)))^2 + ((ν-μ)*(w 0*w 1))^2 + ((ν-μ)*(w 0*w 2))^2
        + ((ν-μ)*(w 1*w 0))^2 + (b - (μ + (ν-μ)*(w 1*w 1)))^2 + ((ν-μ)*(w 1*w 2))^2
        + ((ν-μ)*(w 2*w 0))^2 + ((ν-μ)*(w 2*w 1))^2 + (c - (μ + (ν-μ)*(w 2*w 2)))^2
        = w 0^2 * ((b-μ)^2+(c-μ)^2+(a-ν)^2) + w 1^2 * ((a-μ)^2+(c-μ)^2+(b-ν)^2)
          + w 2^2 * ((a-μ)^2+(b-μ)^2+(c-ν)^2) := by
      linear_combination ((ν-μ)^2*(w 0^2+w 1^2+w 2^2) - ((a-μ)^2+(b-μ)^2+(c-μ)^2)) * hw
    have hs : (w 0^2+w 1^2+w 2^2)*((a-b)^2/2) = (a-b)^2/2 := by rw [hw]; ring
    have p0 := mul_nonneg (sq_nonneg (w 0)) (sub_nonneg.mpr B0)
    have p1 := mul_nonneg (sq_nonneg (w 1)) (sub_nonneg.mpr B1)
    have p2 := mul_nonneg (sq_nonneg (w 2)) (sub_nonneg.mpr B2)
    linarith [e, hs, p0, p1, p2]
