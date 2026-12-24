import OMAStatements.S_mo_283887

open OMA.S_mo_283887
open Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_283887.main := by
  constructor
  · intro samples hs C height radius hC hheight hr
    obtain ⟨a, ha, has⟩ := (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finset samples
    let P : ℝ → ℝ := fun x => ∏ s ∈ samples, (x - s)
    have hP (x : ℝ) : AnalyticAt ℝ P x := by
      apply samples.analyticAt_fun_prod
      intro s _
      fun_prop
    have hzero (s : ℝ) (h : s ∈ samples) : P s = 0 := by
      exact Finset.prod_eq_zero h (sub_self s)
    have hPa : P a ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro s h
      exact sub_ne_zero.mpr (by intro e; exact has (e ▸ h))
    have hbound (x : ℝ) (hx : x ∈ interval) : |P x| ≤ 1 := by
      unfold P
      rw [Finset.abs_prod]
      apply Finset.prod_le_one
      · intro s h
        exact abs_nonneg _
      · intro s h
        have ht := hs (show s ∈ (↑samples : Set ℝ) from h)
        change 0 ≤ x ∧ x ≤ 1 at hx
        change 0 ≤ s ∧ s ≤ 1 at ht
        exact abs_le.mpr ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.1]⟩
    let e : ℝ := min (1/4) radius
    have he : 0 < e := lt_min (by norm_num) hr
    have he1 : e ≤ 1/4 := min_le_left _ _
    have her : e ≤ radius := min_le_right _ _
    let k : ℝ := (height + 1) / (e * (P a)^2)
    let T : ℝ → ℝ := fun x => Real.sin (k * (x-a))
    have hT (x : ℝ) : AnalyticAt ℝ T x := by
      unfold T
      fun_prop
    let f : ℝ → ℝ := fun _ => 1/2
    let g : ℝ → ℝ := fun x => 1/2 + e * (P x)^2 * T x
    have hB (x : ℝ) (hx : x ∈ interval) : |e * (P x)^2 * T x| ≤ e := by
      have hp : (P x)^2 ≤ 1 := by
        have hh := abs_le.mp (hbound x hx)
        nlinarith [mul_nonneg (show 0 ≤ 1-P x by linarith [hh.2]) (show 0 ≤ 1+P x by linarith [hh.1])]
      have ht : |T x| ≤ 1 := Real.abs_sin_le_one _
      rw [abs_mul, abs_mul, abs_of_pos he, abs_of_nonneg (sq_nonneg _)]
      calc
        e * P x ^ 2 * |T x| ≤ e * P x ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left ht (mul_nonneg he.le (sq_nonneg _))
        _ ≤ e := by rw [mul_one]; nlinarith [mul_le_mul_of_nonneg_left hp he.le]
    have hd (x : ℝ) : HasDerivAt g
        ((e * (2 * P x ^ 1 * deriv P x)) * T x +
         e * (P x)^2 * (Real.cos (k * (x-a)) * k)) x := by
      have hp := (hP x).differentiableAt.hasDerivAt.pow 2
      have ht : HasDerivAt T (Real.cos (k * (x-a)) * k) x := by
        have hlin : HasDerivAt (fun y : ℝ => k * (y-a)) k x := by
          simpa using ((hasDerivAt_id' x).sub_const a).const_mul k
        exact hlin.sin
      simpa only [g, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub] using ((hp.const_mul e).mul ht).const_add (1/2)
    refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, a, ha, has, ?_⟩
    · intro x
      refine ⟨analyticAt_const, ?_⟩
      exact analyticAt_const.add ((analyticAt_const.mul ((hP x).pow 2)).mul (hT x))
    · intro x hx
      norm_num [f]
    · intro x hx
      have hb := abs_le.mp (hB x hx)
      change 0 < 1/2 + e * P x ^ 2 * T x ∧ 1/2 + e * P x ^ 2 * T x < 1
      constructor <;> linarith [hb.1, hb.2]
    · intro x hx
      change |1/2 - (1/2 + e * P x ^ 2 * T x)| ≤ radius
      rw [show 1/2 - (1/2 + e * P x ^ 2 * T x) = -(e * P x ^ 2 * T x) by ring, abs_neg]
      exact (hB x hx).trans her
    · intro s hs'
      have hz := hzero s hs'
      constructor
      · simp [f, g, hz]
      · rw [(hd s).deriv]
        simp [f, hz]
    · intro x hx
      simpa [f] using hC.le
    · rw [(hd a).deriv]
      simp [T]
      have hne : e * P a ^ 2 ≠ 0 := mul_ne_zero he.ne' (pow_ne_zero _ hPa)
      have hk : e * P a ^ 2 * k = height + 1 := by
        unfold k
        field_simp
      linarith
  · intro X _ domain samples hs d L radius C hL hLip hcov hsample x hx
    obtain ⟨s, hs', hdist⟩ := hcov x hx
    have h := hLip x hx s (hs (show s ∈ (↑samples : Set X) from hs'))
    have hh := (le_abs_self (d x - d s)).trans h
    have hm := mul_le_mul_of_nonneg_left hdist hL
    linarith [hsample s hs']
