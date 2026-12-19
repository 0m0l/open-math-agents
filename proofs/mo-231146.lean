import OMAStatements.S_mo_231146

namespace OMA.X_mo_231146

open OMA.S_mo_231146 Complex Set Filter MeasureTheory
open scoped Topology Real

theorem step_bounded (n : ℕ) : ∃ B : ℝ, ∀ x, |iteratedDeriv n Real.smoothTransition x| ≤ B := by
  cases n with
  | zero =>
    exact ⟨1, fun x => by simpa [abs_of_nonneg (Real.smoothTransition.nonneg x)] using
      Real.smoothTransition.le_one x⟩
  | succ k =>
    let d := iteratedDeriv (k+1) Real.smoothTransition
    have hd : Continuous d := ContDiff.continuous_iteratedDeriv (k+1)
      (Real.smoothTransition.contDiff (n := (k+1 : ℕ))) (by simp)
    obtain ⟨a, ha, hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num)) hd.abs.continuousOn
    refine ⟨|d a|, fun x => ?_⟩
    by_cases hx : x < 0
    · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hx] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
      rw [h.iteratedDeriv_eq (k+1)]
      simp [iteratedDeriv_const]
    by_cases hx' : 1 < x
    · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hx'] with y hy using Real.smoothTransition.one_of_one_le hy.le
      rw [h.iteratedDeriv_eq (k+1)]
      simp [iteratedDeriv_const]
    exact hm ⟨le_of_not_gt hx, le_of_not_gt hx'⟩

def line (s y : ℝ) : ℂ := (s : ℂ) + (y : ℂ)*I

theorem line_re (s y : ℝ) : (line s y).re = s := by simp [line]
theorem line_im (s y : ℝ) : (line s y).im = y := by simp [line]

/-- At the two flat ends of the graph, points just below the real axis have
preimages whose imaginary parts differ uniformly on a fixed compact range. -/
theorem gap {φ ψ : ℂ → ℂ} {C R : ℝ} (hC : 0 ≤ C) (hR : C+2 ≤ R)
    (hφ : ContinuousOn φ (below Real.smoothTransition))
    (hφmap : MapsTo φ (below Real.smoothTransition) lower)
    (hψmap : MapsTo ψ lower (below Real.smoothTransition))
    (hinv : LeftInvOn φ ψ lower) (hbound : ∀ w ∈ lower, ‖ψ w - w‖ ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (C+2) R,
      1/2 ≤ (ψ (line x (-δ))).im - (ψ (line (-x) (-δ))).im := by
  let K := (Icc 1 (R+C)) ×ℂ (Icc (-C-1) (1/2))
  have hk : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hn : K.Nonempty := ⟨1, ⟨by change 1 ≤ (1:ℂ).re ∧ _; simp; linarith,
    by change _ ≤ (1:ℂ).im ∧ _; simp; linarith⟩⟩
  have hs : K ⊆ below Real.smoothTransition := by
    intro z hz
    change z.im < Real.smoothTransition z.re
    rw [Real.smoothTransition.one_of_one_le hz.1.1]
    linarith [hz.2.2]
  obtain ⟨z, hz, hmax⟩ := hk.exists_isMaxOn hn (continuous_im.comp_continuousOn (hφ.mono hs))
  have hneg : (φ z).im < 0 := hφmap (hs hz)
  let δ := min (1/2 : ℝ) (-(φ z).im/2)
  have hd : 0 < δ := lt_min (by norm_num) (by linarith)
  have hd1 : δ ≤ 1/2 := min_le_left _ _
  have hdz : δ ≤ -(φ z).im/2 := min_le_right _ _
  refine ⟨δ, hd, ?_⟩
  intro x hx
  have hm (r : ℝ) : line r (-δ) ∈ lower := by change (line r (-δ)).im < 0; rw [line_im]; linarith
  have hre (r : ℝ) : |(ψ (line r (-δ))).re - r| ≤ C := by
    simpa [sub_re, line_re] using (abs_re_le_norm (ψ (line r (-δ)) - line r (-δ))).trans
      (hbound _ (hm r))
  have him : |(ψ (line x (-δ))).im - (-δ)| ≤ C := by
    simpa [sub_im, line_im] using (abs_im_le_norm (ψ (line x (-δ)) - line x (-δ))).trans
      (hbound _ (hm x))
  have hleft := hψmap (hm (-x))
  change (ψ (line (-x) (-δ))).im < Real.smoothTransition _ at hleft
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [(abs_le.mp (hre (-x))).2, hx.1])] at hleft
  have hright : 1/2 < (ψ (line x (-δ))).im := by
    by_contra! hn'
    have hmK : ψ (line x (-δ)) ∈ K :=
      ⟨⟨by linarith [(abs_le.mp (hre x)).1, hx.1], by linarith [(abs_le.mp (hre x)).2, hx.2]⟩,
       ⟨by linarith [(abs_le.mp him).1], hn'⟩⟩
    have hmax' : (φ (ψ (line x (-δ)))).im ≤ (φ z).im := hmax hmK
    rw [hinv (hm x), line_im] at hmax'
    linarith
  linarith

def strip : Set ℂ := {z | z.im ∈ Icc (-Real.pi) 0}

/-- Cauchy's theorem on a log-coordinate rectangle bounds the integral difference
on its two long sides by contributions from the two short sides. -/
theorem strip_bound (H : ℂ → ℂ) (C a b : ℝ) (hab : a ≤ b)
    (hh : DifferentiableOn ℂ H strip) (hb : ∀ z ∈ strip, ‖H z‖ ≤ C)
    (hg : ∀ s ∈ Icc a b, 1/2 ≤ (H (line s 0)).im - (H (line s (-Real.pi))).im) :
    (b-a)/2 ≤ 2 * C * Real.pi := by
  have hπ := Real.pi_pos
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn H
    (⟨a,-Real.pi⟩ : ℂ) (⟨b,0⟩ : ℂ) (hh.mono (by
      intro z hz
      change z.im ∈ Icc (-Real.pi) 0
      have h : z.im ∈ uIcc (-Real.pi) 0 := hz.2
      rwa [uIcc_of_le (by linarith)] at h))
  let top := fun x : ℝ => H (line x 0)
  let bot := fun x : ℝ => H (line x (-Real.pi))
  let side := fun (x : ℝ) => ∫ y in -Real.pi..0, H (line x y)
  change (∫ x in a..b, bot x) - (∫ x in a..b, top x) + I • side b - I • side a = 0 at hrect
  have hside (x : ℝ) : ‖side x‖ ≤ C * Real.pi := by
    have hsub : ∀ y ∈ Set.uIoc (-Real.pi) 0, ‖H (line x y)‖ ≤ C := by
      intro y hy
      apply hb
      rw [Set.uIoc_of_le (by linarith)] at hy
      change (line x y).im ∈ Icc (-Real.pi) 0
      rw [line_im]
      exact ⟨hy.1.le, hy.2⟩
    simpa [side, abs_of_nonneg Real.pi_pos.le, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const hsub
  have hc (y : ℝ) (hy : y ∈ Icc (-Real.pi) 0) : Continuous (fun x => H (line x y)) := by
    apply hh.continuousOn.comp_continuous (by unfold line; fun_prop)
    intro x
    change (line x y).im ∈ Icc (-Real.pi) 0
    rwa [line_im]
  have hct : Continuous top := hc 0 ⟨by linarith, le_rfl⟩
  have hcb : Continuous bot := hc (-Real.pi) ⟨le_rfl, by linarith⟩
  have ht : IntervalIntegrable top volume a b := (hc 0 ⟨by linarith, le_rfl⟩).intervalIntegrable _ _
  have hl : IntervalIntegrable bot volume a b := (hc (-Real.pi) ⟨le_rfl, by linarith⟩).intervalIntegrable _ _
  have hcim := Complex.imCLM.intervalIntegral_comp_comm (ht.sub hl)
  have hlow : (b-a)/2 ≤ ((∫ x in a..b, top x) - (∫ x in a..b, bot x)).im := by
    rw [← intervalIntegral.integral_sub ht hl]
    rw [← Complex.imCLM_apply, ← hcim]
    calc
      (b-a)/2 = ∫ _ in a..b, (1/2:ℝ) := by simp; ring
      _ ≤ _ := intervalIntegral.integral_mono_on hab intervalIntegrable_const
        ((continuous_im.comp (hct.sub hcb)).intervalIntegrable _ _) (fun x hx => hg x hx)
  have he : (∫ x in a..b, top x) - (∫ x in a..b, bot x) = I • side b - I • side a := by
    linear_combination -hrect
  exact hlow.trans ((le_abs_self _).trans ((abs_im_le_norm _).trans (by
    rw [he]
    calc
      ‖I • side b - I • side a‖ ≤ ‖I • side b‖ + ‖I • side a‖ := norm_sub_le _ _
      _ ≤ 2*C*Real.pi := by simp only [norm_smul, norm_I, one_mul]; linarith [hside a, hside b])))

end OMA.X_mo_231146

open OMA.X_mo_231146 OMA.S_mo_231146 Complex Set Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231146.main) := by
  intro hall
  obtain ⟨φ, ψ, hφ, hψ, hf, hp, _, hi, C, hC⟩ :=
    hall Real.smoothTransition Real.smoothTransition.contDiff step_bounded
  have hb (w : ℂ) (hw : w ∈ lower) : ‖ψ w - w‖ ≤ C := by
    simpa [hi hw, norm_sub_rev (ψ w) w] using hC (ψ w) (hp hw)
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hb (-I) (by change (-I).im < 0; simp))
  let a := C+2
  let b := a+4*C*Real.pi+2
  have hab : a ≤ b := by dsimp [b]; nlinarith [mul_nonneg hC0 Real.pi_pos.le]
  have hR : C+2 ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
  obtain ⟨δ, hd, hg⟩ := gap hC0 hR hφ.continuousOn hf hp hi hb
  let e := fun z : ℂ => Complex.exp z + ((-δ : ℝ) : ℂ)*I
  have he : MapsTo e strip lower := by
    intro z hz
    change (Complex.exp z + ((-δ : ℝ) : ℂ)*I).im < 0
    simp [Complex.exp_im, Complex.mul_im]
    linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos z.re).le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le hz.2 hz.1)]
  have he' : Differentiable ℂ e := by dsimp [e]; fun_prop
  let H := fun z => ψ (e z) - e z
  have hH : DifferentiableOn ℂ H strip := (hψ.comp he'.differentiableOn he).sub he'.differentiableOn
  have h1 (s : ℝ) : e (line s 0) = line (Real.exp s) (-δ) := by
    simp [e, line, Complex.ofReal_exp]
  have h2 (s : ℝ) : e (line s (-Real.pi)) = line (-Real.exp s) (-δ) := by
    simp [e, line, ← sub_eq_add_neg, Complex.exp_sub_pi_mul_I, Complex.ofReal_exp]
  have hg' (s : ℝ) (hs : s ∈ Icc a b) : 1/2 ≤ (H (line s 0)).im - (H (line s (-Real.pi))).im := by
    have hx : Real.exp s ∈ Icc (C+2) (Real.exp b) :=
      ⟨by linarith [hs.1, Real.add_one_le_exp s], Real.exp_le_exp.mpr hs.2⟩
    simpa [H, h1, h2, sub_im, line_im] using hg (Real.exp s) hx
  have hm := strip_bound H C a b hab hH (fun z hz => hb _ (he hz)) hg'
  dsimp [b] at hm
  linarith

