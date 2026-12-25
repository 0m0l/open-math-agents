import OMAStatements.S_mo_446578
import Mathlib

open OMA.S_mo_446578

private lemma lap2_log_normSq (x y : ℝ) (hpos : 0 < x ^ 2 + y ^ 2) :
    lap2 (fun a b => Real.log (a ^ 2 + b ^ 2)) x y = 0 := by
  have hd_x : ∀ a b : ℝ, 0 < a ^ 2 + b ^ 2 →
      HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + b ^ 2)) (2 * a / (a ^ 2 + b ^ 2)) a :=
    fun a b hab => by
      have hin : HasDerivAt (fun t : ℝ => t ^ 2 + b ^ 2) (2 * a) a := by
        simpa using (hasDerivAt_pow 2 a).add_const (b ^ 2)
      exact hin.log hab.ne'
  have hxx : deriv (fun s => deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s) x =
      (2 * (x ^ 2 + y ^ 2) - 4 * x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
    have hopen : IsOpen {s : ℝ | 0 < s ^ 2 + y ^ 2} :=
      isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)
    have hev : (fun s => deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s) =ᶠ[nhds x]
        fun s => 2 * s / (s ^ 2 + y ^ 2) := by
      filter_upwards [hopen.mem_nhds hpos] with s hs; exact (hd_x s y hs).deriv
    have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
    have hden : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    rw [hev.deriv_eq, (hnum.fun_div hden hpos.ne').deriv]; ring
  have hyy : deriv (fun s => deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s) y =
      (2 * (x ^ 2 + y ^ 2) - 4 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
    have hopen : IsOpen {s : ℝ | 0 < s ^ 2 + x ^ 2} :=
      isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)
    have hev : (fun s => deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s) =ᶠ[nhds y]
        fun s => 2 * s / (s ^ 2 + x ^ 2) := by
      filter_upwards [hopen.mem_nhds (by linarith : 0 < y ^ 2 + x ^ 2)] with s hs
      have hfn : (fun t => Real.log (x ^ 2 + t ^ 2)) = fun t => Real.log (t ^ 2 + x ^ 2) :=
        funext fun t => by congr 1; ring
      rw [hfn]; exact (hd_x s x hs).deriv
    have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 y := by simpa using (hasDerivAt_id' y).const_mul 2
    have hden : HasDerivAt (fun s : ℝ => s ^ 2 + x ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const (x ^ 2)
    rw [hev.deriv_eq, (hnum.fun_div hden (by linarith)).deriv]; ring
  unfold lap2; rw [hxx, hyy]; field_simp [hpos.ne']; ring

private lemma deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiff ℝ 2 f) (hm : IsLocalMax f x) :
    deriv (deriv f) x ≤ 0 := by
  have hd0 : deriv f x = 0 := hm.deriv_eq_zero
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  by_contra hpos
  push_neg at hpos
  have hgt : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < deriv f (x + h) := by
    have htend : Filter.Tendsto (fun h : ℝ => (deriv f (x + h) - deriv f x) / h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (deriv f) x)) := by
      have h := (hf2 x).hasDerivAt.tendsto_slope_zero_right
      simpa [div_eq_inv_mul] using h
    have hev := htend.eventually (lt_mem_nhds hpos)
    filter_upwards [hev, self_mem_nhdsWithin] with h hh hposh
    rw [hd0, sub_zero] at hh
    exact (div_pos_iff_of_pos_right hposh).mp hh
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp hgt
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hm
  obtain ⟨δ₂, hδ₂, h2⟩ := hm
  set δ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hmono : ∀ t ∈ Set.Ioo x (x + δ), 0 < deriv f t := fun t ht => by
    have hmem : t - x ∈ Metric.ball (0 : ℝ) δ₁ ∩ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, sub_pos.mpr ht.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr ht.1)]
      have : δ < δ₁ := by simp only [δ]; linarith [hδ₁, min_le_left δ₁ δ₂]
      linarith [ht.2]
    have hval : 0 < deriv f (x + (t - x)) := h1 hmem
    rwa [show x + (t - x) = t by ring] at hval
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f (show x < x + δ by linarith)
    hf1.continuous.continuousOn hf1.differentiableOn
  have hpos_c : 0 < deriv f c := hmono c hc
  have hle_end : f (x + δ) ≤ f x := h2 (by
    rw [Real.dist_eq, show x + δ - x = δ by ring, abs_of_pos hδ]
    simp only [δ]; linarith [min_le_right δ₁ δ₂])
  have hslope_le : (f (x + δ) - f x) / (x + δ - x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_446578.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Strict monotonicity of wanAuRhs in w for a ≥ 0
    intro a w₁ w₂ ha hw
    unfold wanAuRhs
    have h1 : Real.exp (2 * w₁) < Real.exp (2 * w₂) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-2 * w₂) ≤ Real.exp (-2 * w₁) := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  · -- (2) Interior local maximum principle comparison for Wan-Au PDE
    intro a w₁ w₂ x₀ y₀ ha h1x h2x h1y h2y hmx hmy hsub hsup
    have hd2x : deriv (deriv (fun t => w₁ t y₀ - w₂ t y₀)) x₀ ≤ 0 :=
      deriv2_nonpos_of_isLocalMax (h1x.sub h2x) hmx
    have hd2y : deriv (deriv (fun t => w₁ x₀ t - w₂ x₀ t)) y₀ ≤ 0 :=
      deriv2_nonpos_of_isLocalMax (h1y.sub h2y) hmy
    have hsplit_d2 : ∀ (f g : ℝ → ℝ) (z : ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
        deriv (deriv (fun t => f t - g t)) z = deriv (deriv f) z - deriv (deriv g) z :=
      fun f g z hf hg => by
        have hfn : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t :=
          funext fun t => deriv_sub ((hf.differentiable (by norm_num)) t) ((hg.differentiable (by norm_num)) t)
        rw [hfn]
        exact deriv_sub (hf.differentiable_deriv_two z) (hg.differentiable_deriv_two z)
    rw [hsplit_d2 _ _ x₀ h1x h2x] at hd2x
    rw [hsplit_d2 _ _ y₀ h1y h2y] at hd2y
    have hlap_le : lap2 w₁ x₀ y₀ ≤ lap2 w₂ x₀ y₀ := by unfold lap2; linarith
    have hrhs_le : wanAuRhs a (w₁ x₀ y₀) ≤ wanAuRhs a (w₂ x₀ y₀) := by linarith
    by_contra hgt
    push_neg at hgt
    unfold wanAuRhs at hrhs_le
    have h1 : Real.exp (2 * w₂ x₀ y₀) < Real.exp (2 * w₁ x₀ y₀) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-2 * w₁ x₀ y₀) ≤ Real.exp (-2 * w₂ x₀ y₀) := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  · -- (3) Exact constant solution for nonzero constant Hopf differential
    intro φ₀ hφ; dsimp only; intro x y
    have hn : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ
    unfold lap2 wanAuRhs
    simp only [deriv_const, add_zero]
    have he1 : Real.exp (2 * (Real.log ‖φ₀‖ / 2)) = ‖φ₀‖ := by
      rw [show 2 * (Real.log ‖φ₀‖ / 2) = Real.log ‖φ₀‖ by ring, Real.exp_log hn]
    have he2 : Real.exp (-2 * (Real.log ‖φ₀‖ / 2)) = ‖φ₀‖⁻¹ := by
      rw [show -2 * (Real.log ‖φ₀‖ / 2) = -Real.log ‖φ₀‖ by ring, Real.exp_neg, Real.exp_log hn]
    rw [he1, he2]; field_simp [hn.ne']; ring
  · -- (4) Exact monomial solution / barrier w_k = (k/4) log(x^2 + y^2) on ℂ \ {0}
    intro k x y hne
    dsimp only
    have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    set c : ℝ := (k : ℝ) / 4
    have hlap : lap2 (fun p q => c * Real.log (p ^ 2 + q ^ 2)) x y = 0 := by
      have hox : IsOpen {s : ℝ | 0 < s ^ 2 + y ^ 2} :=
        isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)
      have hoy : IsOpen {s : ℝ | 0 < x ^ 2 + s ^ 2} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_pow 2))
      have hevx : (fun s => deriv (fun t => c * Real.log (t ^ 2 + y ^ 2)) s) =ᶠ[nhds x]
          fun s => c * deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s := by
        filter_upwards [hox.mem_nhds hpos] with s hs
        exact deriv_const_mul c
          ((by simpa using (hasDerivAt_pow 2 s).add_const (y ^ 2) :
            HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * s) s).log hs.ne').differentiableAt
      have hevy : (fun s => deriv (fun t => c * Real.log (x ^ 2 + t ^ 2)) s) =ᶠ[nhds y]
          fun s => c * deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s := by
        filter_upwards [hoy.mem_nhds hpos] with s hs
        exact deriv_const_mul c
          ((by simpa using (hasDerivAt_pow 2 s).const_add (x ^ 2) :
            HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * s) s).log hs.ne').differentiableAt
      have hdx_d : DifferentiableAt ℝ (fun s => deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s) x := by
        have hev : (fun s => deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s) =ᶠ[nhds x]
            fun s => 2 * s / (s ^ 2 + y ^ 2) := by
          filter_upwards [hox.mem_nhds hpos] with s hs
          have h := (by simpa using (hasDerivAt_pow 2 s).add_const (y ^ 2) :
            HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * s) s).log hs.ne'
          rw [h.deriv]
        exact ((differentiableAt_id.const_mul 2).div
          ((differentiableAt_pow 2).add_const (y ^ 2)) hpos.ne').congr_of_eventuallyEq hev
      have hdy_d : DifferentiableAt ℝ (fun s => deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s) y := by
        have hev : (fun s => deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s) =ᶠ[nhds y]
            fun s => 2 * s / (x ^ 2 + s ^ 2) := by
          filter_upwards [hoy.mem_nhds hpos] with s hs
          have h := (by simpa using (hasDerivAt_pow 2 s).const_add (x ^ 2) :
            HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * s) s).log hs.ne'
          rw [h.deriv]
        exact ((differentiableAt_id.const_mul 2).div
          ((differentiableAt_pow 2).const_add (x ^ 2)) hpos.ne').congr_of_eventuallyEq hev
      unfold lap2
      rw [hevx.deriv_eq, hevy.deriv_eq, deriv_const_mul c hdx_d, deriv_const_mul c hdy_d, ← mul_add]
      have h0 := lap2_log_normSq x y hpos
      unfold lap2 at h0; rw [h0, mul_zero]
    have hrhs : wanAuRhs ((x ^ 2 + y ^ 2) ^ k) (c * Real.log (x ^ 2 + y ^ 2)) = 0 := by
      unfold wanAuRhs
      have hmul : (x ^ 2 + y ^ 2) ^ k = Real.exp ((k : ℝ) * Real.log (x ^ 2 + y ^ 2)) := by
        rw [← Real.rpow_natCast (x ^ 2 + y ^ 2) k, Real.rpow_def_of_pos hpos, mul_comm]
      rw [hmul, ← Real.exp_add]
      have he1 : 2 * (c * Real.log (x ^ 2 + y ^ 2)) = (k : ℝ) / 2 * Real.log (x ^ 2 + y ^ 2) := by
        dsimp only [c]; ring
      have he2 : (k : ℝ) * Real.log (x ^ 2 + y ^ 2) + -2 * (c * Real.log (x ^ 2 + y ^ 2)) =
          (k : ℝ) / 2 * Real.log (x ^ 2 + y ^ 2) := by dsimp only [c]; ring
      rw [he1, he2, sub_self]
    exact ⟨hlap, hrhs, hlap.trans hrhs.symm⟩
  · -- (5) Gaussian curvature formula and negativity criterion
    intro a w lap ha hlap
    have heq : -Real.exp (-2 * w) * lap = -1 + a * Real.exp (-4 * w) := by
      rw [hlap]; unfold wanAuRhs
      have h1 : Real.exp (-2 * w) * Real.exp (2 * w) = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-2 * w) * Real.exp (-2 * w) = Real.exp (-4 * w) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination -h1 + a * h2
    refine ⟨heq, ?_⟩
    rw [heq]
    constructor
    · intro hlt
      have h1 : a * Real.exp (-4 * w) < 1 := by linarith
      have h2 : a < Real.exp (4 * w) := by
        have hp : 0 < Real.exp (4 * w) := Real.exp_pos _
        have hm := mul_lt_mul_of_pos_right h1 hp
        have hc : Real.exp (-4 * w) * Real.exp (4 * w) = 1 := by rw [← Real.exp_add]; simp
        linarith [show a * Real.exp (-4 * w) * Real.exp (4 * w) = a by rw [mul_assoc, hc, mul_one]]
      have hlog : Real.log a < 4 * w := by
        have := Real.log_lt_log ha h2
        rwa [Real.log_exp] at this
      linarith
    · intro hw
      have hlog : Real.log a < 4 * w := by linarith
      have h2 : a < Real.exp (4 * w) := by
        rw [← Real.exp_log ha]; exact Real.exp_lt_exp.mpr hlog
      have hc : Real.exp (4 * w) * Real.exp (-4 * w) = 1 := by rw [← Real.exp_add]; simp
      have h1 : a * Real.exp (-4 * w) < 1 := by
        have := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-4 * w))
        linarith
      linarith
