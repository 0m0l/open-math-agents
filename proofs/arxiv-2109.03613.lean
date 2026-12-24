import OMAStatements.S_arxiv_2109_03613

open OMA.S_arxiv_2109_03613 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613.main := by
  intro A _hA a b u z ha hb h1 h2
  have hA' := ha.hasFDerivAt
  have hB' := hb.hasFDerivAt
  have e1 := ((hA'.add_const 1).pow 2).const_mul A
  have e2 := (((hB'.add_const 1).pow 2).const_mul (1/2 : ℝ))
  have e3 := (e1.add e2).sub_const (3/2 : ℝ)
  have e4 := e3.sub (hA'.const_mul 3)
  have hd := e4.congr_of_eventuallyEq (f₁ := densityCorrection A a b)
    (Filter.Eventually.of_forall fun w => by simp [densityCorrection, effectivePressure])
  unfold materialDeriv at *
  rw [hd.fderiv]
  simp [densityCorrection, effectivePressure] at *
  linear_combination (2*A*(a z+1)-3)*h1 + (b z+1)*h2
