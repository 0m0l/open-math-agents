import OMAStatements.S_arxiv_2610_37520

open OMA.S_arxiv_2610_37520

private def p (x : ℝ) : ℝ := x^3 - x^2 + 2*x + 2
private def b (x : ℝ) : ℝ := 2*x^3 - 4*x^2 + 2*x + 1

private theorem ppos {x : ℝ} (hx : 27/20 ≤ x) : 0 < p x := by
  have hx0 : 0 ≤ x := by linarith
  have h : 0 ≤ x^2 * (x-1) := mul_nonneg (sq_nonneg _) (by linarith)
  unfold p
  nlinarith

private theorem db (x : ℝ) : HasDerivAt b (6*x^2 - 8*x + 2) x := by
  have h := hasDerivAt_id' x
  unfold b
  convert ((((h.pow 3).const_mul 2).sub ((h.pow 2).const_mul 4)).add
    (h.const_mul 2)).add_const 1 using 1 <;> first | rfl | ring | (ext y; simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] <;> ring)

private theorem dp (x : ℝ) : HasDerivAt p (3*x^2 - 2*x + 2) x := by
  have h := hasDerivAt_id' x
  unfold p
  convert (((h.pow 3).sub (h.pow 2)).add (h.const_mul 2)).add_const 2 using 1 <;> first | rfl | ring | (ext y; simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] <;> ring)

private theorem dβ (x : ℝ) (hx : 27/20 ≤ x) :
    HasDerivAt β
      (( (6*x^2-8*x+2) * (x*p x^2) -
          b x * (p x^2 + x*(2*p x*(3*x^2-2*x+2)))) / (x*p x^2)^2) x := by
  have h0 : 0 < x := by linarith
  have h1 := ppos hx
  have hn : x * p x ^ 2 ≠ 0 := by positivity
  have hd := (db x).fun_div ((hasDerivAt_id' x).mul ((dp x).pow 2)) hn
  unfold β
  convert hd using 1 <;> first | rfl | (simp [p, b, id] <;> ring) | (ext y; simp [p, b, Pi.mul_apply, Pi.pow_apply] <;> ring)

private theorem polyneg (x : ℝ) (hx : 27/20 ≤ x) :
    -8*x^6 + 24*x^5 - 24*x^4 + 17*x^3 - 11*x^2 - 6*x - 2 < 0 := by
  let t := x - 27/20
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  calc
    _ = -8*t^6 - (204/5)*t^5 - (807/10)*t^4 - (3443/50)*t^3 -
      (50723/4000)*t^2 + (879729/200000)*t - 70784269/8000000 := by
        dsimp [t]
        ring
    _ < 0 := by
      nlinarith only [sq_nonneg (t-1), pow_nonneg ht 6, pow_nonneg ht 5,
        pow_nonneg ht 4, pow_nonneg ht 3, sq_nonneg t]

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_37520.main := by
  refine ⟨?_, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro x hx
      exact (dβ x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 27/20 ≤ x := interior_subset hx
      rw [(dβ x hx').deriv]
      have hp := ppos hx'
      have hx0 : 0 < x := by linarith
      apply div_neg_of_neg_of_pos _ (by positivity)
      calc
        _ = p x * (-8*x^6 + 24*x^5 - 24*x^4 + 17*x^3 - 11*x^2 - 6*x - 2) := by
          unfold p b
          ring
        _ < 0 := mul_neg_of_pos_of_neg hp (polyneg x hx')
  · norm_num [β]
  · norm_num
