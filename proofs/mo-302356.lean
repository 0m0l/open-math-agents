import OMAStatements.S_mo_302356
import Mathlib
-- Credit: @pankajarm

open scoped ContDiff

theorem OMA.mo302356_key (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hg : ∀ x, 0 ≤ u x - deriv (deriv u) x) (x : ℝ) : u x - deriv (deriv u) x = 0 := by
  obtain ⟨hud, hu1⟩ := contDiff_infty_iff_deriv.1 hu
  obtain ⟨hu1d, _⟩ := contDiff_infty_iff_deriv.1 hu1
  set w : ℝ → ℝ := fun x => (deriv u x - u x) * Real.exp x with hw
  have hder : ∀ x, HasDerivAt w (-(u x - deriv (deriv u) x) * Real.exp x) x := by
    intro x
    have h1 := ((hu1d x).hasDerivAt.sub (hud x).hasDerivAt).mul (Real.hasDerivAt_exp x)
    exact h1.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hwd : Differentiable ℝ w := fun x => (hder x).differentiableAt
  have hanti : Antitone w := by
    apply antitone_of_deriv_nonpos hwd
    intro x
    rw [(hder x).deriv]
    have := hg x
    have := Real.exp_pos x
    nlinarith
  have hwc : HasCompactSupport w := (hc.deriv.sub hc).mul_right
  obtain ⟨R, hR⟩ := hwc.isCompact.isBounded.subset_closedBall 0
  have hout : ∀ p, |R| < |p| → w p = 0 := by
    intro p hp
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hR hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have := le_abs_self R
    linarith
  have hzero : ∀ y, w y = 0 := by
    intro y
    have hpos : 0 < |y| + |R| + 1 := by positivity
    have ha := hout (-(|y| + |R| + 1)) (by
      rw [abs_neg, abs_of_pos hpos]; linarith [abs_nonneg y])
    have hb := hout (|y| + |R| + 1) (by
      rw [abs_of_pos hpos]; linarith [abs_nonneg y])
    have h1 := hanti (show -(|y| + |R| + 1) ≤ y by linarith [neg_abs_le y, abs_nonneg R])
    have h2 := hanti (show y ≤ |y| + |R| + 1 by linarith [le_abs_self y, abs_nonneg R])
    linarith
  have hw0 : w = fun _ => 0 := funext hzero
  have hd := (hder x).deriv
  rw [hw0, deriv_const] at hd
  have := Real.exp_pos x
  have : (u x - deriv (deriv u) x) * Real.exp x = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · linarith

theorem OMA.mo302356_aux : ¬ ∃ P : OMA.S_mo_302356.TestFunction → OMA.S_mo_302356.TestFunction,
    ∀ f x, (P (P f)).val x - deriv (deriv (P (P f)).val) x = f.val x := by
  rintro ⟨P, hP⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f0 : OMA.S_mo_302356.TestFunction := ⟨b, b.contDiff, b.hasCompactSupport⟩
  have hk := OMA.mo302356_key (P (P f0)).val (P (P f0)).2.1 (P (P f0)).2.2
    (fun x => by rw [hP f0 x]; exact b.nonneg) 0
  rw [hP f0 0] at hk
  have : b 0 = 1 := b.one_of_mem_closedBall (by simpa using b.rIn_pos.le)
  simp [f0, this] at hk

theorem OMA.solution : type_of% @OMA.S_mo_302356.main := OMA.mo302356_aux
