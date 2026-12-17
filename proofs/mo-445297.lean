import OMAStatements.S_mo_445297

namespace OMA.S_mo_445297

/-- On the unit interval, taking a real power `p ≥ 1` is `p`-Lipschitz. -/
private theorem power_bound {p u v : ℝ} (hp : 1 ≤ p)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |u ^ p - v ^ p| ≤ p * |u - v| := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have derivative (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hp)
  have hbound (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ‖deriv (fun t : ℝ => t ^ p) x‖ ≤ p := by
    rw [(derivative x).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hx.1 _))]
    exact mul_le_of_le_one_right hp0 (Real.rpow_le_one hx.1 hx.2 (sub_nonneg.mpr hp))
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (derivative x).differentiableAt) hbound (convex_Icc 0 1) hv hu

/-- Removing a small nonnegative kernel value changes the integrand by at most `p * f`. -/
private theorem correction_bound {p f g : ℝ} (hp : 1 ≤ p)
    (hf : f ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    |(|f - g| ^ p - g ^ p)| ≤ p * f := by
  have hf0 := hf.1
  have hf1 := hf.2
  have hg0 := hg.1
  have hg1 := hg.2
  have hdist : |f - g| ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hupper : |f - g| ≤ f + g := abs_le.mpr ⟨by linarith, by linarith⟩
  have habsDiff : |(|f - g| - g)| ≤ f :=
    abs_le.mpr ⟨by linarith [neg_abs_le (f - g)], by linarith⟩
  exact (power_bound hp hdist hg).trans
    (mul_le_mul_of_nonneg_left habsDiff (zero_le_one.trans hp))

/-- Only omitted indices contribute to the difference of the two estimators. -/
private theorem sparse_bound {k : ℕ} (hk : 0 < k) {p ε : ℝ} (hp : 1 ≤ p)
    (f g : Fin k → ℝ) (inside : Finset (Fin k))
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1)
    (htail : ∀ i ∉ inside, f i ≤ ε) :
    |quadrature p f g -
      sparseEstimate p (backgroundMean (fun i => g i ^ p)) f g
        (fun i => g i ^ p) inside| ≤
      (p * ε) * ((k : ℝ) - (inside.card : ℝ)) / (k : ℝ) := by
  let outside : Finset (Fin k) := Finset.univ \ inside
  let correction (i : Fin k) : ℝ := |f i - g i| ^ p - g i ^ p
  have hsplit :
      (∑ i ∈ outside, correction i) + (∑ i ∈ inside, correction i) =
        ∑ i, correction i :=
    Finset.sum_sdiff (Finset.subset_univ inside)
  have htotal : (∑ i, correction i) = (∑ i, |f i - g i| ^ p) - ∑ i, g i ^ p :=
    Finset.sum_sub_distrib (fun i => |f i - g i| ^ p) (fun i => g i ^ p)
  have hdelta : quadrature p f g -
      sparseEstimate p (backgroundMean (fun i => g i ^ p)) f g
        (fun i => g i ^ p) inside = (∑ i ∈ outside, correction i) / (k : ℝ) := by
    simp only [quadrature, sparseEstimate, backgroundMean, ← add_div, ← sub_div]
    congr 1
    dsimp only [correction] at hsplit htotal ⊢
    linarith
  have hcount : outside.card + inside.card = k := by
    simpa only [outside, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ inside)
  have hcountReal : (outside.card : ℝ) + (inside.card : ℝ) = (k : ℝ) := by exact_mod_cast hcount
  have hsum : |∑ i ∈ outside, correction i| ≤ (p * ε) * (outside.card : ℝ) := by
    calc
      |∑ i ∈ outside, correction i| ≤ ∑ i ∈ outside, |correction i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ outside, p * ε := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ∉ inside := (Finset.mem_sdiff.mp hi).2
        exact (correction_bound hp (hf i) (hg i)).trans
          (mul_le_mul_of_nonneg_left (htail i hi') (zero_le_one.trans hp))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hkReal : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [hdelta, abs_div, show |(k : ℝ)| = (k : ℝ) from abs_of_nonneg hkReal.le]
  apply div_le_div_of_nonneg_right _ hkReal.le
  rw [← show (outside.card : ℝ) = (k : ℝ) - (inside.card : ℝ) by linarith]
  exact hsum

/-- At positive inverse width, the Gaussian superlevel set is a closed ball. -/
private theorem gaussian_cutoff (height a ε r : ℝ) (hh : 0 ≤ height)
    (ha : 0 ≤ a) (he : 0 < ε) (hr : 0 ≤ r) :
    ε ≤ gaussian height a r ↔
      ε ≤ height ∧ (a = 0 ∨ r ≤ Real.sqrt (Real.log (height / ε)) / a) := by
  have hpeak : gaussian height a r ≤ height := by
    unfold gaussian
    apply mul_le_of_le_one_right hh
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg _))
  by_cases hheight : ε ≤ height
  · simp only [hheight, true_and]
    rcases ha.eq_or_lt with ha0 | ha'
    · simp [← ha0, gaussian, hheight]
    · have hratio : 0 < height / ε := div_pos (he.trans_le hheight) he
      have hlog : 0 ≤ Real.log (height / ε) :=
        Real.log_nonneg ((le_div_iff₀ he).2 (by simpa using hheight))
      simp only [ne_of_gt ha', false_or]
      calc
        ε ≤ gaussian height a r ↔ ε * Real.exp ((a * r) ^ 2) ≤ height := by
          rw [gaussian, Real.exp_neg, ← div_eq_mul_inv]
          exact le_div_iff₀ (Real.exp_pos _)
        _ ↔ Real.exp ((a * r) ^ 2) ≤ height / ε := by
          rw [le_div_iff₀ he, mul_comm ε]
        _ ↔ (a * r) ^ 2 ≤ Real.log (height / ε) := (Real.le_log_iff_exp_le hratio).symm
        _ ↔ a * r ≤ Real.sqrt (Real.log (height / ε)) :=
          (Real.le_sqrt (mul_nonneg ha hr) hlog).symm
        _ ↔ r ≤ Real.sqrt (Real.log (height / ε)) / a := by
          rw [le_div_iff₀ ha', mul_comm a r]
  · simp [hheight, show ¬ ε ≤ gaussian height a r from fun h => hheight (h.trans hpeak)]

end OMA.S_mo_445297

/-- Precompute the background once, then use the queried samples for each correction. -/
theorem OMA.solution : type_of% @OMA.S_mo_445297.main := by
  open OMA.S_mo_445297 in
  constructor
  · intro k hk p ε hp _hε f g inside hf hg htail
    dsimp only
    have hbound := sparse_bound hk hp f g inside hf hg htail
    refine ⟨hbound, ?_⟩
    intro target η hη
    rw [show target -
      sparseEstimate p (backgroundMean (fun i => g i ^ p)) f g (fun i => g i ^ p) inside =
        (target - quadrature p f g) +
          (quadrature p f g -
            sparseEstimate p (backgroundMean (fun i => g i ^ p)) f g
              (fun i => g i ^ p) inside) by ring]
    exact (abs_add_le _ _).trans (add_le_add hη hbound)
  · exact gaussian_cutoff
