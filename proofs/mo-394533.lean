import OMAStatements.S_mo_394533

/-!
For `n = a = 4`, the ratio of a putative solution to `g(x) = exp(-x²/2)/x` tends to infinity.
At a minimum of this ratio on a sufficiently large closed ray, subtracting the minimum
times `g` gives a nonnegative function that vanishes at the minimum and tends to zero.
The inequality `g''''(x) < x⁴ g(x)` on the ray gives the difference a positive fourth
derivative, which forces its forward difference to be negative.
-/

open Filter Set Asymptotics
open scoped Topology

namespace OMA.S_mo_394533

private def step (u : ℝ → ℝ) (x : ℝ) : ℝ := u (x + 1) - u x

private lemma hasDerivAt_step {u v : ℝ → ℝ} {b : ℝ}
    (h : ∀ x ∈ Ici b, HasDerivAt u (v x) x) :
    ∀ x ∈ Ici b, HasDerivAt (step u) (step v x) x := by
  intro x hx
  have hx' : x + 1 ∈ Ici b := by
    change b ≤ x + 1
    exact le_trans (show b ≤ x from hx) (le_add_of_nonneg_right zero_le_one)
  have hc := (h (x + 1) hx').comp x ((hasDerivAt_id x).add_const 1)
  change HasDerivAt (fun t => u (t + 1) - u t) (v (x + 1) - v x) x
  simpa [Function.comp_def] using hc.fun_sub (h x hx)

private lemma step_pos_of_deriv_pos {u v : ℝ → ℝ} {b : ℝ}
    (h : ∀ x ∈ Ici b, HasDerivAt u (v x) x) (hv : ∀ x ∈ Ici b, 0 < v x) :
    ∀ x ∈ Ici b, 0 < step u x := by
  have hm : StrictMonoOn u (Ici b) :=
    strictMonoOn_of_deriv_pos (convex_Ici b) (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (by
        intro x hx
        have hx' : x ∈ Ici b := interior_subset hx
        rw [(h x hx').deriv]
        exact hv x hx')
  intro x hx
  have hx' : x + 1 ∈ Ici b := by
    change b ≤ x + 1
    exact le_trans (show b ≤ x from hx) (le_add_of_nonneg_right zero_le_one)
  exact sub_pos.mpr (hm hx hx' (by linarith))

private lemma tendsto_step_zero {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (step u) atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  change Tendsto (fun x => u (x + 1) - u x) atTop (𝓝 0)
  simpa [Function.comp_def] using (hu.comp hs).sub hu

private lemma neg_of_step_pos {u : ℝ → ℝ} {b : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hs : ∀ x ∈ Ici b, 0 < step u x) :
    ∀ x ∈ Ici b, u x < 0 := by
  intro x hx
  have hseq : Tendsto (fun k : ℕ => x + (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hbound (k : ℕ) : u (x + 1) ≤ u (x + (k : ℝ) + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hxk : x + (k : ℝ) + 1 ∈ Ici b := by
          change b ≤ x + (k : ℝ) + 1
          have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          change b ≤ x at hx
          linarith
        have hk := le_of_lt (sub_pos.mp (hs _ hxk))
        rw [Nat.cast_succ, show x + ((k : ℝ) + 1) + 1 = x + (k : ℝ) + 1 + 1 by ring]
        exact ih.trans hk
  have hlim : Tendsto (fun k : ℕ => u (x + (k : ℝ) + 1)) atTop (𝓝 0) :=
    hu.comp (tendsto_atTop_add_const_right _ 1 hseq)
  have hle : u (x + 1) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hbound)
  exact (sub_pos.mp (hs x hx)).trans_le hle

private lemma pos_of_step_neg {u : ℝ → ℝ} {b : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hs : ∀ x ∈ Ici b, step u x < 0) :
    ∀ x ∈ Ici b, 0 < u x := by
  have hneg : Tendsto (fun x => -u x) atTop (𝓝 0) := by simpa using hu.neg
  have hstep : ∀ x ∈ Ici b, 0 < step (fun t => -u t) x := by
    intro x hx
    simpa [step, sub_neg_eq_add, add_comm, sub_eq_add_neg] using neg_pos.mpr (hs x hx)
  intro x hx
  exact neg_lt_zero.mp (neg_of_step_pos hneg hstep x hx)

/-- A function tending to zero with positive fourth derivative has a negative forward difference. -/
private lemma step_neg_of_fourth_pos {u₀ u₁ u₂ u₃ u₄ : ℝ → ℝ} {b : ℝ}
    (d₀ : ∀ x ∈ Ici b, HasDerivAt u₀ (u₁ x) x)
    (d₁ : ∀ x ∈ Ici b, HasDerivAt u₁ (u₂ x) x)
    (d₂ : ∀ x ∈ Ici b, HasDerivAt u₂ (u₃ x) x)
    (d₃ : ∀ x ∈ Ici b, HasDerivAt u₃ (u₄ x) x)
    (h₀ : Tendsto u₀ atTop (𝓝 0)) (h₄ : ∀ x ∈ Ici b, 0 < u₄ x) :
    ∀ x ∈ Ici b, step u₀ x < 0 := by
  have s₁ := step_pos_of_deriv_pos d₃ h₄
  have s₂ := step_pos_of_deriv_pos (hasDerivAt_step d₂) s₁
  have s₃ := step_pos_of_deriv_pos (hasDerivAt_step (hasDerivAt_step d₁)) s₂
  have s₄ := step_pos_of_deriv_pos (hasDerivAt_step (hasDerivAt_step (hasDerivAt_step d₀))) s₃
  have l₁ := tendsto_step_zero h₀
  have l₂ := tendsto_step_zero l₁
  have l₃ := tendsto_step_zero l₂
  exact neg_of_step_pos l₁ (pos_of_step_neg l₂ (neg_of_step_pos l₃ s₄))

private noncomputable def gaussian (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

private noncomputable def factor : ℕ → ℝ → ℝ
  | 0, x => 1 / x
  | 1, x => -(1 + 1 / x ^ 2)
  | 2, x => x + 1 / x + 2 / x ^ 3
  | 3, x => -(x ^ 2 + 3 / x ^ 2 + 6 / x ^ 4)
  | _, x => x ^ 3 - 2 * x + 3 / x + 12 / x ^ 3 + 24 / x ^ 5

private noncomputable def comparison (k : ℕ) (x : ℝ) : ℝ := factor k x * gaussian x

private lemma hasDerivAt_gaussian (x : ℝ) :
    HasDerivAt gaussian (gaussian x * (-x)) x := by
  have hd := (((hasDerivAt_id x).pow 2).neg.div_const 2).exp
  convert hd using 1
  · rfl
  · simp [gaussian, Pi.neg_apply, Pi.pow_apply]
    ring

private lemma hasDerivAt_const_div_pow (c x : ℝ) (k : ℕ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => c / t ^ k) (-(c * (k : ℝ) * x ^ (k - 1)) / (x ^ k) ^ 2) x := by
  have hd := (hasDerivAt_const x c).div ((hasDerivAt_id x).pow k) (pow_ne_zero k hx)
  change HasDerivAt (fun t : ℝ => c / t ^ k)
    ((0 * x ^ k - c * ((k : ℝ) * x ^ (k - 1) * 1)) / (x ^ k) ^ 2) x at hd
  simpa [mul_assoc] using hd

private lemma hasDerivAt_factor {k : ℕ} (hk : k < 4) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (factor k) (factor (k + 1) x + x * factor k x) x := by
  interval_cases k
  · convert! hasDerivAt_const_div_pow 1 x 1 hx using 1
    · funext t
      simp [factor]
    · norm_num [factor]
      field_simp [hx]
      ring
  · convert! ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_const_div_pow 1 x 2 hx)).neg using 1
    norm_num [factor]
    field_simp [hx]
    ring
  · convert! ((hasDerivAt_id x).add (hasDerivAt_const_div_pow 1 x 1 hx)).add
        (hasDerivAt_const_div_pow 2 x 3 hx) using 1
    · funext t
      simp [factor, Pi.add_apply]
    · norm_num [factor]
      field_simp [hx]
      ring
  · convert! (((hasDerivAt_id x).pow 2).add (hasDerivAt_const_div_pow 3 x 2 hx) |>.add
        (hasDerivAt_const_div_pow 6 x 4 hx)).neg using 1
    norm_num [factor]
    field_simp [hx]
    ring

private lemma hasDerivAt_comparison {k : ℕ} (hk : k < 4) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (comparison k) (comparison (k + 1) x) x := by
  have hd := (hasDerivAt_factor hk hx).fun_mul (hasDerivAt_gaussian x)
  have he : comparison (k + 1) x =
      (factor (k + 1) x + x * factor k x) * gaussian x + factor k x * (gaussian x * -x) := by
    unfold comparison
    ring
  rw [he]
  exact hd

private lemma comparison_pos {x : ℝ} (hx : 0 < x) : 0 < comparison 0 x :=
  mul_pos (one_div_pos.mpr hx) (Real.exp_pos _)

private lemma comparison_residual {x : ℝ} (hx : 4 ≤ x) :
    comparison 4 x < x ^ 4 * comparison 0 x := by
  have hx0 : 0 < x := by linarith
  have hb : 3 / x + 12 / x ^ 3 + 24 / x ^ 5 ≤ 3 / (4 : ℝ) + 12 / 4 ^ 3 + 24 / 4 ^ 5 := by
    gcongr
  have hr : -2 * x + 3 / x + 12 / x ^ 3 + 24 / x ^ 5 < 0 := by
    norm_num at hb
    linarith
  have hpow : x ^ 4 * (1 / x) = x ^ 3 := by
    field_simp
  simp only [comparison, factor, ← mul_assoc, hpow]
  exact mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)


private lemma profile_four (x : ℝ) :
    profile 4 4 x = x ^ (-(1 / 2 : ℝ)) * gaussian x := by
  norm_num [profile, gaussian, Real.rpow_two]

private lemma profile_four_eq_mul_comparison {x : ℝ} (hx : 0 < x) :
    profile 4 4 x = x ^ (1 / 2 : ℝ) * comparison 0 x := by
  have hp : x ^ (-(1 / 2 : ℝ)) * x = x ^ (1 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  rw [profile_four, comparison, factor, ← hp]
  field_simp

private lemma tendsto_gaussian_zero : Tendsto gaussian atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).atTop_div_const (by norm_num)
  have hn : Tendsto (fun x : ℝ => -(x ^ 2) / 2) atTop atBot := by
    simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h
  exact Real.tendsto_exp_atBot.comp hn

private lemma no_fourth_order_profile {f : ℝ → ℝ} (hf : IsHigherAiry 4 4 f) : False := by
  obtain ⟨hC, hEq, hAsympt⟩ := hf
  obtain ⟨m, hm, hmf⟩ := hAsympt.exists_eq_mul
  let r : ℝ → ℝ := fun x => f x / comparison 0 x
  have hR : Tendsto r atTop atTop := by
    refine (hm.pos_mul_atTop zero_lt_one (tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ)))).congr' ?_
    filter_upwards [hmf, eventually_gt_atTop (0 : ℝ)] with x he hx
    dsimp [r]
    rw [he, Pi.mul_apply, profile_four_eq_mul_comparison hx, ← mul_assoc,
      mul_div_cancel_right₀ _ (comparison_pos hx).ne']
  have hf₀ : Tendsto f atTop (𝓝 0) := by
    have hp : Tendsto (profile 4 4) atTop (𝓝 0) := by
      rw [funext profile_four]
      simpa only [zero_mul] using
        (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).mul tendsto_gaussian_zero
    have ht : Tendsto (fun x => m x * profile 4 4 x) atTop (𝓝 0) := by
      simpa only [one_mul] using hm.mul hp
    exact ht.congr' hmf.symm
  have hg₀ : Tendsto (comparison 0) atTop (𝓝 0) := by
    change Tendsto (fun x : ℝ => (1 / x) * gaussian x) atTop (𝓝 0)
    simpa only [one_div, zero_mul] using tendsto_inv_atTop_zero.mul tendsto_gaussian_zero
  obtain ⟨A, hA⟩ := eventually_atTop.1 (tendsto_atTop.1 hR 1)
  let b := max A 4
  have hb : (4 : ℝ) ≤ b := le_max_right _ _
  have hxpos : ∀ x ∈ Ici b, 0 < x := by
    intro x hx
    exact (by norm_num : (0 : ℝ) < 4).trans_le (hb.trans hx)
  have hc : ContinuousOn r (Ici b) :=
    (hC.continuousOn.mono fun x hx => hxpos x hx).div
      (fun x hx => ((hasDerivAt_comparison (k := 0) (by decide)
        (hxpos x hx).ne').continuousAt).continuousWithinAt)
      (fun x hx => (comparison_pos (hxpos x hx)).ne')
  obtain ⟨B, hB⟩ := eventually_atTop.1 (tendsto_atTop.1 hR (r b))
  have hbb : b ∈ Icc b (max b B) := ⟨le_rfl, le_max_left _ _⟩
  obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn ⟨b, hbb⟩
    (hc.mono (fun _ hx => hx.1) : ContinuousOn r (Icc b (max b B)))
  have hzmin' : ∀ x ∈ Ici b, r z ≤ r x := by
    intro x hx
    by_cases h : x ≤ max b B
    · exact isMinOn_iff.mp hzmin x ⟨hx, h⟩
    · exact (isMinOn_iff.mp hzmin b hbb).trans (hB x ((le_max_right b B).trans (le_of_not_ge h)))
  let c := r z
  have hcpos : 0 < c := (zero_lt_one : (0 : ℝ) < 1).trans_le (hA z ((le_max_left A 4).trans hz.1))
  let u : ℕ → ℝ → ℝ := fun k x => iteratedDerivWithin k f (Ioi 0) x - c * comparison k x
  have hu₀ (x : ℝ) : u 0 x = f x - c * comparison 0 x := by simp [u]
  have huz : u 0 z = 0 := by
    rw [hu₀, sub_eq_zero]
    exact (div_mul_cancel₀ _ (comparison_pos (hxpos z hz.1)).ne').symm
  have hunonneg : ∀ x ∈ Ici b, 0 ≤ u 0 x := by
    intro x hx
    rw [hu₀, sub_nonneg]
    exact (le_div_iff₀ (comparison_pos (hxpos x hx))).mp (hzmin' x hx)
  have ht : Tendsto (u 0) atTop (𝓝 0) := by
    change Tendsto (fun x => f x - c * comparison 0 x) atTop (𝓝 0)
    simpa only [mul_zero, sub_zero] using hf₀.sub (hg₀.const_mul c)
  have hD (k : ℕ) (hk : k < 4) (x : ℝ) (hx : x ∈ Ici b) :
      HasDerivAt (u k) (u (k + 1) x) x := by
    have hxp : x ∈ Ioi (0 : ℝ) := hxpos x hx
    have hd : DifferentiableWithinAt ℝ (iteratedDerivWithin k f (Ioi 0)) (Ioi 0) x :=
      ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Ioi 0)).mp hC).2
        k hk x hxp
    have hd' := hd.hasDerivWithinAt.hasDerivAt (isOpen_Ioi.mem_nhds hxp)
    rw [← iteratedDerivWithin_succ] at hd'
    exact hd'.fun_sub ((hasDerivAt_comparison hk (hxpos x hx).ne').const_mul c)
  have hu₄ : ∀ x ∈ Ici b, 0 < u 4 x := by
    intro x hx
    have he := hEq x (hxpos x hx)
    norm_num [Real.rpow_ofNat] at he
    have h₀ := mul_nonneg (pow_nonneg (hxpos x hx).le 4) (hunonneg x hx)
    rw [hu₀] at h₀
    have h₁ := mul_lt_mul_of_pos_left (comparison_residual (hb.trans hx)) hcpos
    dsimp [u]
    rw [he]
    nlinarith only [h₀, h₁]
  have hstep := step_neg_of_fourth_pos (hD 0 (by decide)) (hD 1 (by decide))
    (hD 2 (by decide)) (hD 3 (by decide)) ht hu₄ z hz.1
  have hz' : z + 1 ∈ Ici b := by
    change b ≤ z + 1
    exact hz.1.trans (le_add_of_nonneg_right zero_le_one)
  change u 0 (z + 1) - u 0 z < 0 at hstep
  rw [huz, sub_zero] at hstep
  exact hstep.not_ge (hunonneg _ hz')

end OMA.S_mo_394533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394533.main) := by
  intro h
  obtain ⟨f, hf, _⟩ := h 4 (by decide) 4 (by norm_num)
  exact OMA.S_mo_394533.no_fourth_order_profile hf
