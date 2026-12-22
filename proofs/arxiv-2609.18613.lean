import OMAStatements.S_arxiv_2609_18613

-- Credit: @Oceanswave
open Matrix Filter OMA.S_arxiv_2609_18613

-- The three sites form a geometric progression. After scaling the two derivative
-- rows, their determinant is the Vandermonde product (X-1)(Y-1)(Y-X).
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro b c hb hc
  obtain ⟨R,hR⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by linarith : 0 < b-1)) 40
  obtain ⟨S,hS⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by linarith : 0 < c-b)) 40
  refine ⟨max 1 (max R S),le_max_left _ _,?_⟩
  intro N hN a ha
  have h1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hpos : 0 < N := by linarith
  let X := N^(b-1)
  let Y := N^(c-1)
  have hx : 40 ≤ X := hR _ ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hr : 40 ≤ N^(c-b) := hS _ ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hx0 : 0 ≤ X := by linarith
  have hxy : 40*X ≤ Y := by
    have bound := mul_le_mul_of_nonneg_right hr hx0
    change 40 * X ≤ N ^ (c-1)
    calc
      _ ≤ N ^ (c-b) * N ^ (b-1) := bound
      _ = _ := by rw [← Real.rpow_add hpos]; ring_nf
  have hy : 40 ≤ Y := by linarith
  have x1 : (39/40:ℝ)*X ≤ X-1 := by linarith
  have y1 : (39/40:ℝ)*Y ≤ Y-1 := by linarith
  have yx : (39/40:ℝ)*Y ≤ Y-X := by linarith
  have ysmall : 0 ≤ (39/40:ℝ)*Y := by linarith
  have prod := mul_le_mul (mul_le_mul x1 y1 ysmall (by linarith)) yx ysmall
    (mul_nonneg (by linarith : 0 ≤ X-1) (by linarith : 0 ≤ Y-1))
  have vand : (9/10:ℝ)*X*Y^2 ≤ (X-1)*(Y-1)*(Y-X) := by
    nlinarith only [prod,mul_nonneg hx0 (sq_nonneg Y)]
  let t := b*c*a^(b-1)*a^(c-1)
  have tpos : 0 ≤ t := by
    dsimp [t]
    have hb0 : 0 ≤ b := by linarith
    have hc0 : 0 ≤ c := by linarith
    positivity
  have det : (linearization b c a (N*a) (N*N*a)).det = t*((X-1)*(Y-1)*(Y-X)) := by
    rw [det_fin_three]
    change 1 * (b*(N*a)^(b-1)) * (c*(N*N*a)^(c-1)) -
        1 * (b*(N*N*a)^(b-1)) * (c*(N*a)^(c-1)) -
        1 * (b*a^(b-1)) * (c*(N*N*a)^(c-1)) +
        1 * (b*(N*N*a)^(b-1)) * (c*a^(c-1)) +
        1 * (b*a^(b-1)) * (c*(N*a)^(c-1)) -
        1 * (b*(N*a)^(b-1)) * (c*a^(c-1)) = _
    simp only [Real.mul_rpow hpos.le ha.le,Real.mul_rpow (mul_nonneg hpos.le hpos.le) ha.le,
      Real.mul_rpow hpos.le hpos.le,X,Y,t]
    ring
  rw [det]
  calc
    _ = t*((9/10:ℝ)*X*Y^2) := by
      simp only [Real.mul_rpow hpos.le ha.le,Real.mul_rpow (mul_nonneg hpos.le hpos.le) ha.le,
        Real.mul_rpow hpos.le hpos.le,X,Y,t]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left vand tpos
