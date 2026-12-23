import OMAStatements.S_arxiv_2203_13468

open OMA.S_arxiv_2203_13468
open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_13468.main := by
  intro e he he1 W V hw hv
  let c : ℝ := (1 / 4) * (1 + e)^2
  let f : ℝ → ℝ := fun x => e*x^4 - (e+1)*x^2 + 1
  let g : ℝ → ℝ := fun x => 4*e*x^3 - 2*(e+1)*x
  let h : ℝ → ℝ := fun x => 12*e*x^2 - 2*(e+1)
  let k : ℝ → ℝ := fun x => 24*e*x
  let p : ℝ → ℝ := fun x => 2*c*(g x ^ 2 - f x * h x)
  let q : ℝ → ℝ := fun x => 6*e^2*x^4 - 2*e*(e+1)*x^2 + e^2 - 4*e + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    dsimp [f, g]
    apply (((((hasDerivAt_id' x).pow 4).const_mul e).sub
      (((hasDerivAt_id' x).pow 2).const_mul (e+1))).add_const 1).congr_deriv
    ring
  have dg (x : ℝ) : HasDerivAt g (h x) x := by
    dsimp [g, h]
    apply ((((hasDerivAt_id' x).pow 3).const_mul (4*e)).sub
      ((hasDerivAt_id' x).const_mul (2*(e+1)))).congr_deriv
    ring
  have dh (x : ℝ) : HasDerivAt h (k x) x := by
    dsimp [h, k]
    apply ((((hasDerivAt_id' x).pow 2).const_mul (12*e)).sub
      (hasDerivAt_const x (2*(e+1)))).congr_deriv
    ring
  have fw (x : ℝ) : f x = (x^2-1)*(e*x^2-1) := by dsimp [f]; ring
  have w0 : W = fun x => c*f x^2 := by
    funext x
    rw [hw, fw]
    dsimp [c]
    ring
  have w1 : deriv W = fun x => 2*c*f x*g x := by
    funext x
    rw [w0]
    apply HasDerivAt.deriv
    exact (((df x).pow 2).const_mul c).congr_deriv (by ring)
  have w2 (x : ℝ) : deriv (deriv W) x = 2*c*(g x^2+f x*h x) := by
    rw [w1]
    apply HasDerivAt.deriv
    exact ((((df x).const_mul (2*c)).mul (dg x))).congr_deriv (by ring)
  have vp (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : V x = p x := by
    have hx2 : x^2 < 1 := by
      have := hx.1
      have := hx.2
      nlinarith [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)]
    have he2 : e*x^2 < 1 := by
      nlinarith [mul_nonneg he (show 0 ≤ 1-x^2 by linarith)]
    have hf : f x ≠ 0 := by
      rw [fw]
      exact mul_ne_zero (by linarith) (by linarith)
    rw [hv, w2, w1, w0]
    dsimp [p]
    field_simp [hc.ne', hf]
    <;> ring
  have dp (x : ℝ) : HasDerivAt p (8*c*x*q x) x := by
    apply ((((dg x).pow 2).sub ((df x).mul (dh x))).const_mul (2*c)).congr_deriv
    dsimp [f,g,h,k,q]
    ring
  have dv (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      deriv V x = 8*c*x*q x := by
    apply HasDerivAt.deriv
    apply (dp x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact vp y hy
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hs1 : 1 < Real.sqrt 3 := by nlinarith
  have hs2 : Real.sqrt 3 < 9/5 := by nlinarith
  have factor : e^2-4*e+1 = (e-2+Real.sqrt 3)*(e-2-Real.sqrt 3) := by
    nlinarith
  have hneg : e-2-Real.sqrt 3 < 0 := by linarith
  constructor
  · intro H
    have hq0 : q 0 ≤ 0 := by
      by_contra! hp
      have hcont : ContinuousAt q 0 := by dsimp [q]; fun_prop
      have Hn : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < q x :=
        continuousAt_const.eventually_lt hcont hp
      obtain ⟨a,b,hab,hsub⟩ := Hn.exists_Ioo_subset
      let x : ℝ := min b 1 / 2
      have hx0 : 0 < x := by
        dsimp [x]
        exact div_pos (lt_min hab.2 zero_lt_one) (by norm_num)
      have hxb : x < b := by
        dsimp [x]
        have := min_le_left b (1 : ℝ)
        have := hab.2
        linarith
      have hx1 : x < 1 := by
        dsimp [x]
        have := min_le_right b (1 : ℝ)
        linarith
      have hx : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith,hx1⟩
      have hq : 0 < q x := hsub ⟨lt_trans hab.1 hx0,hxb⟩
      have hh := H x hx
      rw [dv x hx] at hh
      have hpos : 0 < x*(8*c*x*q x) := by positivity
      linarith
    have hz : e^2-4*e+1 ≤ 0 := by simpa [q] using hq0
    rw [factor] at hz
    by_contra! hn
    have hh := mul_pos_of_neg_of_neg (show e-2+Real.sqrt 3 < 0 by linarith) hneg
    linarith
  · intro H x hx
    have hq0 : e^2-4*e+1 ≤ 0 := by
      rw [factor]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
    have hq1 : 5*e^2-6*e+1 ≤ 0 := by
      have hh := mul_nonpos_of_nonpos_of_nonneg (show e-1 ≤ 0 by linarith)
        (show 0 ≤ 5*e-1 by linarith)
      nlinarith
    have hx2 : x^2 ≤ 1 := by
      have := hx.1
      have := hx.2
      nlinarith [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)]
    have hq : q x ≤ 0 := by
      have ha := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hq1
      have hb := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-x^2 by linarith) hq0
      have hd := mul_nonneg (show 0 ≤ 6*e^2*x^2 by positivity)
        (show 0 ≤ 1-x^2 by linarith)
      dsimp [q]
      nlinarith
    rw [dv x hx]
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*c*x^2 by positivity) hq
    nlinarith
