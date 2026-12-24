import OMAStatements.S_mo_403106
import Mathlib

namespace OMA_H_S
open Real

noncomputable def g (t : ℝ) : ℝ := t / cosh t
noncomputable def f (t : ℝ) : ℝ := t / (cosh t)^2 + tanh t

lemma dr (c : ℝ) (hc : c ≠ 0) : deriv (fun w => c * cosh (w / c)) = fun w => sinh (w / c) := by
  funext w
  have := (((hasDerivAt_id w).div_const c).cosh).const_mul c
  simp only [id] at this
  rw [this.deriv]; field_simp

lemma area (c h : ℝ) (hc : c ≠ 0) :
    (∫ z in (-h)..h, 2 * π * (c * cosh (z / c)) *
          sqrt (1 + (deriv (fun w => c * cosh (w / c)) z) ^ 2))
      = 2 * π * (c * cosh (h / c)) ^ 2 * f (h / c) := by
  have e : ∀ z, 2 * π * (c * cosh (z / c)) *
          sqrt (1 + (deriv (fun w => c * cosh (w / c)) z) ^ 2) = 2 * π * c * cosh (z/c)^2 := by
    intro z
    rw [dr c hc]
    have : 1 + sinh (z/c)^2 = cosh (z/c)^2 := by rw [cosh_sq]; ring
    simp only []
    rw [this, sqrt_sq (cosh_pos _).le]; ring
  simp_rw [e]
  have hd : ∀ z, HasDerivAt (fun z => π * c * (z + c * (sinh (z/c) * cosh (z/c))))
      (2 * π * c * cosh (z/c)^2) z := by
    intro z
    have h1 := (hasDerivAt_id z).div_const c
    have := ((hasDerivAt_id z).add ((h1.sinh.mul h1.cosh).const_mul c)).const_mul (π * c)
    simp only [id] at this
    refine this.congr_deriv ?_
    have : sinh (z/c)^2 = cosh (z/c)^2 - 1 := by rw [cosh_sq]; ring
    field_simp
    rw [this]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold f
  rw [neg_div, sinh_neg, cosh_neg, tanh_eq_sinh_div_cosh]
  have := (cosh_pos (h/c)).ne'
  field_simp
  ring

lemma dg (t : ℝ) : HasDerivAt g ((cosh t - t * sinh t) / cosh t ^ 2) t := by
  have := (hasDerivAt_id t).div (hasDerivAt_cosh t) (cosh_pos t).ne'
  simp only [id, one_mul] at this
  exact this

lemma df (t : ℝ) : HasDerivAt f (2 * (cosh t - t * sinh t) / cosh t ^ 3) t := by
  have hc := (cosh_pos t).ne'
  have h1 := (hasDerivAt_id t).div ((hasDerivAt_cosh t).pow 2) (pow_ne_zero 2 hc)
  have h2 := (hasDerivAt_sinh t).div (hasDerivAt_cosh t) hc
  have h3 := h1.add h2
  have e : f = fun t => t / cosh t ^ 2 + sinh t / cosh t := by
    funext s; unfold f; rw [tanh_eq_sinh_div_cosh]
  rw [e]
  refine h3.congr_deriv ?_
  have : sinh t^2 = cosh t^2 - 1 := by rw [cosh_sq]; ring
  simp only [id, Pi.pow_apply]
  field_simp
  ring_nf
  rw [this]; ring

lemma f_gt (t : ℝ) (ht : 1 ≤ t) : 1 < f t := by
  have hc := cosh_pos t
  have key : (cosh t - sinh t) * cosh t < t := by
    rw [cosh_sub_sinh, cosh_eq]
    have h1 : exp (-t) < 1 := by rw [exp_lt_one_iff]; linarith
    have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
    have h3 := exp_pos (-t)
    nlinarith
  have : f t - 1 = (t - (cosh t - sinh t) * cosh t) / cosh t ^ 2 := by
    unfold f; rw [tanh_eq_sinh_div_cosh]; field_simp; ring
  have : 0 < f t - 1 := by rw [this]; apply div_pos; linarith; positivity
  linarith

end OMA_H_S

open OMA_H_S Real in
theorem OMA.solution : type_of% @OMA.S_mo_403106.main := by
  intro g' f' catArea
  refine ⟨?_, ?_, ?_⟩
  · intro c hc z r
    have h1 : deriv r = fun w => sinh (w / c) := dr c hc
    have h2 : deriv (deriv r) z = cosh (z/c) / c := by
      rw [h1]
      have := ((hasDerivAt_id z).div_const c).sinh
      simp only [id] at this
      rw [this.deriv]; ring
    rw [h2, h1]
    simp only [r]
    have := cosh_sq (z/c)
    field_simp
    linear_combination this
  · intro c h hc _
    exact area c h hc.ne'
  have cont : Continuous (fun t => cosh t - t * sinh t) := by fun_prop
  obtain ⟨tm, htm, htm0⟩ : ∃ tm ∈ Set.Ioo (1:ℝ) 2, cosh tm - tm * sinh tm = 0 := by
    have := intermediate_value_Ioo' (show (1:ℝ) ≤ 2 by norm_num) cont.continuousOn
    apply this
    constructor
    · have : cosh 2 < 2 * sinh 2 := by
        rw [cosh_eq, sinh_eq]
        have h1 := add_one_le_exp (2:ℝ)
        have h2 : exp (-2) < 1 := by rw [exp_lt_one_iff]; norm_num
        linarith
      linarith
    · have := exp_pos (-1)
      rw [← cosh_sub_sinh] at this
      simpa using this
  have htm1 : 1 < tm := htm.1
  have mono : StrictMono (fun t : ℝ => t * sinh t - 0) → True := fun _ => trivial
  have pos : ∀ t, 0 < t → t < tm → 0 < cosh t - t * sinh t := by
    intro t ht h
    have a : sinh t < sinh tm := sinh_lt_sinh.2 h
    have b : cosh t ≥ 1 := one_le_cosh t
    have s : 0 < sinh t := sinh_pos_iff.2 ht
    have e : tanh t < tanh tm := by
      rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (cosh_pos _) (cosh_pos _)]
      have := sinh_pos_iff.2 (show 0 < tm - t by linarith)
      rw [sinh_sub] at this; linarith
    have e2 : tm * tanh tm = 1 := by
      rw [tanh_eq_sinh_div_cosh]; have := (cosh_pos tm).ne'; field_simp; linarith
    have e3 : 0 < tanh t := by rw [tanh_eq_sinh_div_cosh]; exact div_pos s (cosh_pos _)
    have : t * tanh t < 1 := by
      rw [← e2]; exact mul_lt_mul'' h e ht.le e3.le
    rw [tanh_eq_sinh_div_cosh, mul_div_assoc', div_lt_one (cosh_pos _)] at this
    linarith
  have neg : ∀ t, tm < t → cosh t - t * sinh t < 0 := by
    intro t h
    have s : 0 < sinh tm := sinh_pos_iff.2 (by linarith)
    have e : tanh tm < tanh t := by
      rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (cosh_pos _) (cosh_pos _)]
      have := sinh_pos_iff.2 (show 0 < t - tm by linarith)
      rw [sinh_sub] at this; linarith
    have e2 : tm * tanh tm = 1 := by
      rw [tanh_eq_sinh_div_cosh]; have := (cosh_pos tm).ne'; field_simp; linarith
    have e3 : 0 < tanh tm := by rw [tanh_eq_sinh_div_cosh]; exact div_pos s (cosh_pos _)
    have : 1 < t * tanh t := by
      rw [← e2]; exact mul_lt_mul'' h e (by linarith) e3.le
    rw [tanh_eq_sinh_div_cosh, mul_div_assoc', one_lt_div (cosh_pos _)] at this
    linarith
  have gc : Continuous g := continuous_iff_continuousAt.2 fun t => (dg t).continuousAt
  have fc : Continuous f := continuous_iff_continuousAt.2 fun t => (df t).continuousAt
  have gm : StrictMonoOn g (Set.Icc 0 tm) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) gc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(dg t).deriv]
    exact div_pos (pos t ht.1 ht.2) (pow_pos (cosh_pos _) _)
  have ga : StrictAntiOn g (Set.Ici tm) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) gc.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(dg t).deriv]
    exact div_neg_of_neg_of_pos (neg t ht) (pow_pos (cosh_pos _) _)
  have fm : StrictMonoOn f (Set.Icc 0 tm) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) fc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(df t).deriv]
    exact div_pos (by linarith [pos t ht.1 ht.2]) (pow_pos (cosh_pos _) _)
  have gmax : ∀ t, 0 < t → t ≠ tm → g t < g tm := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact gm ⟨ht.le, h.le⟩ ⟨by linarith, le_rfl⟩ h
    · exact ga Set.self_mem_Ici h.le h
  obtain ⟨t0, ht0, ht0f⟩ : ∃ t0 ∈ Set.Ioo 0 tm, f t0 = 1 := by
    have := intermediate_value_Ioo (show (0:ℝ) ≤ tm by linarith) fc.continuousOn
    apply this
    exact ⟨by simp [f], f_gt tm htm1.le⟩
  have fbig : ∀ u, t0 < u → 1 < f u := by
    intro u hu
    rcases le_or_gt u tm with h | h
    · rw [← ht0f]; exact fm ⟨ht0.1.le, ht0.2.le⟩ ⟨by linarith [ht0.1], h⟩ hu
    · exact f_gt u (by linarith)
  refine ⟨tm, t0, htm1, ?_, gmax, ht0.1, ht0.2, ht0f, ?_, ?_⟩
  · rw [tanh_eq_sinh_div_cosh]; have := (cosh_pos tm).ne'; field_simp; linarith
  · intro t ht h
    have h' : f t = 1 := h
    rcases lt_trichotomy t t0 with a | a | a
    · have := fm ⟨ht.le, by linarith [ht0.2]⟩ ⟨ht0.1.le, ht0.2.le⟩ a
      linarith
    · exact a
    · linarith [fbig t a]
  intro R hR h0 c0
  have hg0 : 0 < g t0 := div_pos ht0.1 (cosh_pos _)
  have h0pos : 0 < h0 := mul_pos hR hg0
  have c0pos : 0 < c0 := div_pos hR (cosh_pos _)
  have hdiv : h0 / c0 = t0 := by
    show R * (t0 / cosh t0) / (R / cosh t0) = t0
    have := (cosh_pos t0).ne'
    have := hR.ne'
    field_simp
  have span : c0 * cosh (h0 / c0) = R := by
    rw [hdiv]; show R / cosh t0 * cosh t0 = R
    have := (cosh_pos t0).ne'
    field_simp
  have A : ∀ c h, 0 < c → c * cosh (h / c) = R → catArea c h = 2 * π * R^2 * f (h/c) := by
    intro c h hc e
    have := area c h hc.ne'
    rw [e] at this
    exact this
  have G : ∀ c h, 0 < c → c * cosh (h / c) = R → R * g (h/c) = h := by
    intro c h hc e
    rw [← e]; unfold OMA_H_S.g
    have := (cosh_pos (h/c)).ne'
    field_simp
  have P : 0 < 2 * π * R^2 := by positivity
  have big : ∀ c h, 0 < c → c * cosh (h / c) = R → t0 < h/c → 2 * π * R^2 < catArea c h := by
    intro c h hc e hu
    rw [A c h hc e]
    exact lt_mul_of_one_lt_right P (fbig _ hu)
  refine ⟨h0pos, c0pos, span, ?_, ?_, ?_, ?_, ?_⟩
  · rw [A c0 h0 c0pos span, hdiv, ht0f, mul_one]
  · intro c hc hne e
    have hu : 0 < h0 / c := div_pos h0pos hc
    have eg : g (h0/c) = g t0 := mul_left_cancel₀ hR.ne' (G c h0 hc e)
    have hne' : h0/c ≠ t0 := by
      intro h
      apply hne
      rw [← hdiv, div_eq_div_iff hc.ne' c0pos.ne'] at h
      exact (mul_left_cancel₀ h0pos.ne' h).symm
    apply big c h0 hc e
    by_contra hcon
    have hlt : h0/c < t0 := lt_of_le_of_ne (not_lt.1 hcon) hne'
    have := gm ⟨hu.le, by linarith [ht0.2]⟩ ⟨ht0.1.le, ht0.2.le⟩ hlt
    linarith
  · intro h hh hlt
    have : h/R ∈ Set.Ioo (g 0) (g t0) := by
      constructor
      · simp [OMA_H_S.g]; positivity
      · rw [div_lt_iff₀ hR, mul_comm]; exact hlt
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Ioo ht0.1.le gc.continuousOn this
    have hu0 : 0 < u := hu.1
    have hc : 0 < h/u := div_pos hh hu0
    have e1 : h / (h/u) = u := by
      have := hh.ne'
      field_simp
    have e : h/u * cosh (h / (h/u)) = R := by
      rw [e1]
      unfold OMA_H_S.g at hgu
      have := (cosh_pos u).ne'
      have := hu0.ne'
      have := hR.ne'
      field_simp at hgu ⊢
      linarith
    refine ⟨h/u, hc, e, ?_⟩
    rw [A _ _ hc e, e1]
    apply mul_lt_of_lt_one_right P
    rw [← ht0f]
    exact fm ⟨hu0.le, by linarith [hu.2, ht0.2]⟩ ⟨ht0.1.le, ht0.2.le⟩ hu.2
  · intro h hlt _ c hc e
    have hu : 0 < h / c := div_pos (by linarith) hc
    apply big c h hc e
    by_contra hcon
    have hle : h/c ≤ t0 := not_lt.1 hcon
    have := gm.monotoneOn ⟨hu.le, by linarith [ht0.2]⟩ ⟨ht0.1.le, ht0.2.le⟩ hle
    have := mul_le_mul_of_nonneg_left this hR.le
    rw [G c h hc e] at this
    exact absurd hlt (not_lt.2 this)
  · rintro h hlt ⟨c, hc, e⟩
    have hh : 0 < h := lt_trans (mul_pos hR (div_pos (by linarith) (cosh_pos tm))) hlt
    have hu : 0 < h / c := div_pos hh hc
    have : g (h/c) ≤ g tm := by
      by_cases hx : h/c = tm
      · rw [hx]
      · exact (gmax _ hu hx).le
    have := mul_le_mul_of_nonneg_left this hR.le
    rw [G c h hc e] at this
    exact absurd hlt (not_lt.2 this)
