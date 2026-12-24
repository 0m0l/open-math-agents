import OMAStatements.S_arxiv_2606_01764

open Real Set MeasureTheory
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_01764.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    have hk : 0 < a * b / c := by positivity
    refine ⟨?_, Real.rpow_pos_of_pos hk _, ?_⟩
    · intro x hx
      have hp : 0 < x ^ b := Real.rpow_pos_of_pos hx _
      have h := Real.log_le_sub_one_of_pos (mul_pos hk hp)
      rw [Real.log_mul hk.ne' hp.ne', Real.log_rpow hx] at h
      apply (le_div_iff₀ hb).2
      have hh := mul_le_mul_of_nonneg_left h hc.le
      field_simp [hc.ne'] at hh
      have hcc := mul_le_mul_of_nonneg_right
        (show c * ((Real.log (a * b / c) + b * Real.log x) - (a * b / c * x ^ b - 1)) ≤ 0 by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h)]) hc.le
      field_simp [hc.ne'] at hcc
      nlinarith [mul_le_mul_of_nonneg_left h hc.le, show c * (a * b / c) = a * b by field_simp]
    · rw [← Real.rpow_mul hk.le, show (-1 / b) * b = -1 by field_simp,
        Real.rpow_neg_one, Real.log_rpow hk]
      field_simp
      <;> ring
  · intro x y hy hy'
    have h := Int.le_ceil (x-y)
    have h' := Int.ceil_lt_add_one (x-y)
    rw [abs_le]
    constructor <;> linarith
  · intro r hr hr'
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
    have hs' := Real.sqrt_nonneg 7
    have hr1 : r < 1 := by nlinarith
    have hrq : 0 ≤ r^2 - 3*r + 1/2 := by
      nlinarith [mul_nonneg (show 0 ≤ 3 - 2*r - Real.sqrt 7 by linarith)
        (show 0 ≤ 3 - 2*r + Real.sqrt 7 by linarith)]
    let p := r-2
    let q := fun x : ℝ => 1 + p*x + x^2
    have hq : ∀ x ∈ Icc (0 : ℝ) (1/2), 0 < q x := by
      intro x hx
      have h := hx.1
      have h' := hx.2
      dsimp [q,p]
      nlinarith [mul_nonneg hr.le h, sq_nonneg (x-1)]
    have hd : ∀ x ∈ Icc (0 : ℝ) (1/2),
        HasDerivAt (fun x => Real.log (q x)) ((p+2*x)/q x) x := by
      intro x hx
      have hd₀ := ((hasDerivAt_const x (1 : ℝ)).add
        ((hasDerivAt_id x).const_mul p)).add ((hasDerivAt_id x).pow 2)
      convert hd₀.log (hq x hx).ne' using 1 <;> simp [q, div_eq_mul_inv] <;> ring
    change ConcaveOn ℝ (Icc 0 (1/2)) (fun x => Real.log (q x)) ∧
      deriv (fun x => Real.log (q x)) 0 = r-2
    constructor
    · apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
      · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx y hy hxy
        have hx' := interior_subset hx
        have hy' := interior_subset hy
        rw [(hd x hx').deriv, (hd y hy').deriv, div_le_div_iff₀ (hq y hy') (hq x hx')]
        have hxy' : 0 ≤ (1/2-x)*(1/2-y) := mul_nonneg (by linarith [hx'.2]) (by linarith [hy'.2])
        have hsum : 0 ≤ 1-x-y := by linarith [hx'.2,hy'.2]
        have hpoly : 2-p^2-p*(x+y)-2*x*y ≤ 0 := by
          dsimp [p]
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (show r-1 ≤ 0 by linarith) hsum]
        dsimp [q]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) hpoly]
    · rw [(hd 0 (by constructor <;> norm_num)).deriv]
      simp [q,p]
  · have hs : ∀ z : ℝ, 1 < z → Summable (fun n : ℕ => (1 / ((n:ℝ)+1)^z)) := by
      intro z hz
      simpa [Nat.cast_add, one_div] using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.mpr hz)
    constructor
    · intro x hx y hy hxy
      apply Summable.tsum_lt_tsum (i := 1) _ _ (hs y hy) (hs x hx)
      · intro n
        exact one_div_le_one_div_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by linarith [show 0 ≤ (n:ℝ) by positivity]) hxy.le)
      · exact one_div_lt_one_div_of_lt (by positivity)
          (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hxy)
    · intro z hz
      have hz' : -z < -1 := by linarith
      let f := fun x : ℝ => x ^ (-z)
      have he : ∀ n : ℕ, 1 / ((n:ℝ)+1)^z = f ((n:ℝ)+1) := by
        intro n
        dsimp [f]
        rw [Real.rpow_neg (by positivity), one_div]
      have hsum : Summable (fun n : ℕ => f ((n:ℝ)+1)) := by
        simpa only [he] using hs z hz
      have hsum' := (summable_nat_add_iff (f := fun n : ℕ => f ((n:ℝ)+1)) 1).2 hsum
      have hanti : AntitoneOn f (Ici 2) := by
        intro x hx y hy hxy
        exact Real.rpow_le_rpow_of_nonpos (by linarith [show 2 ≤ x from hx]) hxy (by linarith)
      have ht := hanti.tsum_comp_add_le_integral 2
        (integrableOn_Ioi_rpow_of_lt hz' (by norm_num))
        (fun x hx => Real.rpow_nonneg (by linarith [show 2 < x from hx]) _)
      have hi : (∫ x in (1:ℝ)..2, f 2) < ∫ x in (1:ℝ)..2, f x := by
        apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
        · exact continuousOn_const
        · exact fun x hx => (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
        · intro x hx
          exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
        · exact ⟨1, by constructor <;> norm_num, Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)⟩
      simp only [intervalIntegral.integral_const, sub_self, sub_zero, show (2:ℝ)-1 = 1 by norm_num, one_smul] at hi
      have hI : (∫ x in (1:ℝ)..2, f x) = (2^(-z+1)-1)/(-z+1) := by
        dsimp [f]
        rw [integral_rpow (Or.inr ⟨by linarith, by norm_num [Set.uIcc_of_le (show (1:ℝ) ≤ 2 by norm_num)]⟩)]
        simp
      rw [hI] at hi
      simp_rw [he]
      rw [hsum.tsum_eq_zero_add, hsum'.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] 
      have heq : (∑' n : ℕ, f ((n:ℝ)+1+1+1)) = ∑' n : ℕ, f (↑(n+2+1)) := by
        congr 1
        funext n
        push_cast
        ring_nf
      rw [heq]
      change (∑' n : ℕ, f (↑(n+2+1))) ≤ ∫ x in Ioi (2:ℝ), x^(-z) at ht
      rw [integral_Ioi_rpow_of_lt hz' (by norm_num : (0:ℝ)<2)] at ht
      have hh : (2^(-z+1)-1)/(-z+1) + -(2:ℝ)^(-z+1)/(-z+1) = 1/(z-1) := by
        field_simp [show -z+1 ≠ 0 by linarith, show z-1 ≠ 0 by linarith]
        <;> ring
      norm_num [f] at hi ht hh ⊢
      linarith
  · intro t ht
    let s : ℝ := 1/(1+t)
    let A : ℝ := 4*t^2+1
    have hs : 0 < s := by dsimp [s]; positivity
    have hq : s^2-A*s+t ≤ 0 := by
      dsimp [s,A]
      apply (le_of_mul_le_mul_right ?_ (show 0 < (1+t)^2 by positivity))
      field_simp
      nlinarith [sq_nonneg t, mul_nonneg ht.le (sq_nonneg t)]
    have hD : 0 ≤ A^2-4*t := by nlinarith [sq_nonneg (2*s-A)]
    have hroot := Real.sq_sqrt hD
    have hroot' := Real.sqrt_nonneg (A^2-4*t)
    have hle : s ≤ (A+Real.sqrt (A^2-4*t))/2 := by
      by_contra! hh
      nlinarith [mul_pos (show 0 < 2*s-A-Real.sqrt (A^2-4*t) by linarith)
        (show 0 < 2*s-A+Real.sqrt (A^2-4*t) by linarith)]
    change -t ≤ Real.log ((A+Real.sqrt (A^2-4*t))/2)
    rw [Real.le_log_iff_exp_le (hs.trans_le hle), Real.exp_neg]
    apply le_trans _ hle
    dsimp [s]
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp t])
