import OMAReductions.R_mo_233369_R2

/- Credit: @bigdegenenergy -/

theorem OMA.solution : OMA.R_mo_233369_R2.H1 := by
  classical
  intro S _ A a hn hs hm ha hd x hx hz
  let W : S → S → ℝ := fun i j => |x i| * A i j
  have hW (i j : S) : 0 ≤ W i j := mul_nonneg (abs_nonneg _) (hn i j)
  have hrow (i : S) : (∑' j, W i j) = |x i| := by
    change (∑' j, |x i| * A i j) = |x i|
    rw [(hs i).tsum_mul_left, hm i, mul_one]
  have hsum : Summable (Function.uncurry W) := by
    refine (summable_prod_of_nonneg (fun p => hW p.1 p.2)).2 ⟨?_, ?_⟩
    · exact fun i => (hs i).mul_left |x i|
    · simpa only [Function.uncurry_apply_pair, hrow] using hx
  have hcol (j : S) : Summable (fun i => W i j) := hsum.prod_symm.prod_factor j
  have htotal : (∑' j, ∑' i, W i j) = ∑' i, |x i| :=
    hsum.tsum_comm.trans (tsum_congr hrow)
  -- A vanishing signed column sum forces its off-diagonal mass to dominate
  -- the diagonal contribution in absolute value.
  have hbound (j : S) : (2 * a) * |x j| ≤ ∑' i, W i j := by
    let r : S → ℝ := fun i => if i = j then 0 else x i * A i j
    let b : S → ℝ := fun i => if i = j then 0 else W i j
    have hb : Summable b := (hcol j).of_nonneg_of_le
      (fun i => by by_cases h : i = j <;> simp [b, h, hW])
      (fun i => by by_cases h : i = j <;> simp [b, h, hW])
    have hnorm (i : S) : ‖x i * A i j‖ = W i j := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn i j)]
    have hrnorm (i : S) : ‖r i‖ ≤ b i := by
      by_cases h : i = j <;> simp [r, b, h, hnorm]
    have hsigned : Summable (fun i => x i * A i j) :=
      (hcol j).of_norm_bounded (fun i => (hnorm i).le)
    have hsplit : 0 = x j * A j j + ∑' i, r i :=
      (hz j).symm.trans (hsigned.tsum_eq_add_tsum_ite j)
    have hr : (∑' i, r i) = -(x j * A j j) := by linarith only [hsplit]
    have hdom : W j j ≤ ∑' i, b i := by
      have h := tsum_of_norm_bounded hb.hasSum hrnorm
      rwa [hr, norm_neg, hnorm j] at h
    have hmass : (∑' i, W i j) = W j j + ∑' i, b i :=
      (hcol j).tsum_eq_add_tsum_ite j
    have hdiag : a * |x j| ≤ W j j := by
      simpa only [mul_comm a |x j|] using mul_le_mul_of_nonneg_left (hd j) (abs_nonneg (x j))
    linarith only [hdiag, hdom, hmass]
  have hle : (2 * a) * (∑' i, |x i|) ≤ ∑' i, |x i| := by
    rw [← hx.tsum_mul_left (2 * a), ← htotal]
    exact (hx.mul_left (2 * a)).tsum_le_tsum hbound hsum.prod_symm.prod
  have hzero : (∑' i, |x i|) ≤ 0 := by
    by_contra! hpos
    have hf : 1 < 2 * a := by linarith only [ha]
    have hlt := mul_lt_mul_of_pos_right hf hpos
    rw [one_mul] at hlt
    exact (not_lt_of_ge hle) hlt
  intro i
  have hi : |x i| ≤ 0 := (hx.le_tsum i (fun j _ => abs_nonneg (x j))).trans hzero
  exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
