import OMAStatements.S_mo_423123
import Mathlib

open OMA.S_mo_423123 Set Complex Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_423123.main := by
  let U : Set ℂ := {z | 0 < z.im}
  let lF (h : ℂ → ℂ) (z : ℂ) : Fiber := (h z, 0, 0)
  have extL {V : Set ℂ} {g : ℂ → ℂ} (h : IsOpen V) (hu : U ⊆ V) (hz : V ⊆ star) (ha : AnalyticOnNhd ℂ g V) (he : EqOn g log U) : Ext U (lF log) V :=
    ⟨h, hu, hz, lF g, fun z hz => (ha z hz).prod (analyticAt_const.prod analyticAt_const), fun _ _ => rfl, fun z hz => by simp [lF, he hz]⟩
  have logA : AnalyticOnNhd ℂ log slitPlane := fun _ hz => analyticAt_id.clog hz
  have subA : U ⊆ slitPlane := fun _ hz => mem_slitPlane_iff.2 (.inr (ne_of_gt hz))
  have starA : slitPlane ⊆ star := fun _ hz => slitPlane_ne_zero hz
  have extA : Ext U (lF log) slitPlane := extL isOpen_slitPlane subA starA logA fun _ _ => rfl
  let B : Set ℂ := (fun z : ℂ => -z) ⁻¹' slitPlane
  have extB : Ext U (lF log) B := extL (g := fun z => log (-1) + log (-z)) (isOpen_slitPlane.preimage continuous_neg)
    (fun z hz => mem_slitPlane_iff.2 (.inr (by simpa using (ne_of_gt hz : z.im ≠ 0))))
    (fun z hz h0 => slitPlane_ne_zero hz (by simp [show z = 0 from h0]))
    (fun _ hz => analyticAt_const.add (analyticAt_id.neg.clog hz)) fun z hz => by
      have harg : (-z).arg < 0 := arg_neg_iff.2 (by simpa using (show 0 < z.im from hz))
      simpa using (log_mul (x := -1) (y := -z) (by norm_num) (neg_ne_zero.2 (slitPlane_ne_zero (subA hz)))
        (by rw [arg_neg_one]; constructor <;> linarith [neg_pi_lt_arg (-z), Real.pi_pos])).symm
  have noCof {V : Set ℂ} (hv : Ext U (lF log) V) (hfin : (star \ V).Finite) : False := by
    obtain ⟨_, _, _, g, hg, _, he⟩ := hv
    obtain ⟨M, hM⟩ := (hfin.image fun z : ℂ => Real.log ‖z‖).bddAbove
    let D : Set ℂ := {w | M < w.re}
    have hD : ∀ w ∈ D, exp w ∈ V := fun w hw => by
      by_contra hh
      have h := hM (mem_image_of_mem (fun z : ℂ => Real.log ‖z‖) (show exp w ∈ star \ V from ⟨exp_ne_zero _, hh⟩))
      simp [norm_exp] at h; exact (not_lt_of_ge h) hw
    let p : ℂ := ((M + 1 : ℝ) : ℂ) + (Real.pi / 2 : ℝ) * I
    have hp : p ∈ D := by simp [D, p]
    have hop : IsOpen {w : ℂ | 0 < w.im ∧ w.im < Real.pi} := (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
    have eq : (fun w => (g (exp w)).1) =ᶠ[𝓝 p] id := by
      filter_upwards [hop.mem_nhds (by change 0 < p.im ∧ p.im < Real.pi; rw [show p.im = Real.pi / 2 by simp [p]]; constructor <;> linarith [Real.pi_pos])] with w hw
      have hu : exp w ∈ U := by change 0 < (exp w).im; rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2)
      simpa [lF, log_exp (by linarith [hw.1, Real.pi_pos] : -Real.pi < w.im) hw.2.le] using congrArg Prod.fst (he hu)
    have H := (show AnalyticOnNhd ℂ (fun w => (g (exp w)).1) D from fun w hw => analyticAt_fst.comp ((hg _ (hD w hw)).comp analyticAt_cexp)).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_id (convex_halfSpace_re_gt M).isPreconnected hp eq
    have Hq := H (by simpa [D] using hp : p + 2 * (Real.pi : ℂ) * I ∈ D); have Hp := H hp
    simp [exp_add] at Hq Hp; have := congrArg Complex.im (Hp.symm.trans Hq); simp at this
  refine ⟨U, lF log, ⟨I, by change 0 < I.im; simp⟩, ⟨⟨I, by change 0 < I.im; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩,
    extL (isOpen_lt continuous_const continuous_im) Subset.rfl (subA.trans starA) (logA.mono subA) fun _ _ => rfl, ?_, fun ⟨_, hV, hfin⟩ => noCof hV hfin⟩
  rintro ⟨V, hV, h⟩
  refine noCof hV (finite_empty.subset fun z ⟨hn, hnV⟩ => False.elim (hnV ?_))
  by_cases ha : z ∈ slitPlane
  · exact h _ extA ha
  · refine h _ extB ?_; rw [mem_slitPlane_iff] at ha; push Not at ha
    refine mem_slitPlane_iff.2 (.inl ?_); simp only [neg_re]
    have hr : z.re ≠ 0 := fun hh => (show z ≠ 0 from hn) (Complex.ext (by simpa using hh) (by simpa using ha.2))
    linarith [lt_of_le_of_ne ha.1 hr]
