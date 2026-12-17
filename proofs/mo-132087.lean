import OMAStatements.S_mo_132087

/- Control of the Laplacian, Clement, https://mathoverflow.net/questions/132087.
   Statement and first proof by @CydeWeys (#170289), dilation by @julianibarz
   (receipt 24708). Shortening by @science-prince. Apache-2.0.
   Put the profile strictly inside (0,1) before dilating about 0. A single
   scale then controls both Sobolev errors and the curvature lower bound. -/
open OMA.S_mo_132087 Set MeasureTheory
open scoped Topology ContDiff

namespace OMA.Lap46

noncomputable def b : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
noncomputable def f (x : ℝ) := b x * x^2
noncomputable def E (g : ℝ → ℝ) := ∫ x, g x ^ 2
noncomputable def D (a r : ℝ) (g : ℝ → ℝ) (x : ℝ) := a * g (r*x)

lemma smooth : ContDiff ℝ ∞ f := b.contDiff.mul (contDiff_id.pow 2)

lemma two : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

lemma curvature : 0 < E (deriv (deriv f)) := by
  have h : f =ᶠ[𝓝 (1/2 : ℝ)] (fun x => x^2) :=
    b.eventuallyEq_one.mono fun x hx => by simp [f, show b x = 1 from hx]
  have hc : HasCompactSupport f := b.hasCompactSupport.mul_right (f' := fun x => x^2)
  have ht := smooth.continuous_iteratedDeriv 2 two
  rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at ht
  have hsq : HasCompactSupport (fun x => deriv (deriv f) x ^ 2) :=
    hc.deriv.deriv.comp_left (g := fun y : ℝ => y^2) (by norm_num)
  have hval : deriv (deriv f) (1/2) = 2 := by
    rw [h.deriv.deriv_eq, show deriv (fun x : ℝ => x^2) = fun x => 2*x by funext x; simp,
      deriv_const_mul_id]
  unfold E
  exact (ht.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1/2 : ℝ))
    hsq (fun x => sq_nonneg _) (by norm_num [hval])

lemma diff (a r : ℝ) (g : ℝ → ℝ) : deriv (D a r g) = D (a*r) r (deriv g) := by
  funext x
  unfold D
  rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, mul_assoc]

lemma mass {r a : ℝ} {g : ℝ → ℝ} (hr : 0 < r) (hs : tsupport (D a r g) ⊆ Ioo 0 1) :
    l2Sq (D a r g) = a^2 * E g / r := by
  unfold l2Sq
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold D E
    simp_rw [mul_pow]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => g x ^ 2),
      abs_of_pos (inv_pos.mpr hr), smul_eq_mul, div_eq_mul_inv]
    ring
  · exact fun x hx => by simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]

-- Only the upper side of the comparison needs integrability on the interval.
lemma compare {v W : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ W) :
    l2Sq (iteratedDeriv 2 v) ≤ 2 * (l2Sq (iteratedDeriv 2 (v+W)) + l2Sq (iteratedDeriv 2 W)) := by
  have hi {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) :
      IntegrableOn (fun x => iteratedDeriv 2 g x ^ 2) (Ioo 0 1) :=
    ((h.continuous_iteratedDeriv 2 two).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsum := hi (g := v+W) (hv.add hw)
  unfold l2Sq
  rw [← integral_add hsum (hi hw), ← integral_const_mul]
  refine setIntegral_mono_of_nonneg (fun x _ => sq_nonneg _) ?_
    ((hsum.add (hi hw)).const_mul 2)
  intro x _
  rw [iteratedDeriv_add (n := 2) (x := x) (hv.of_le two).contDiffAt (hw.of_le two).contDiffAt]
  nlinarith [sq_nonneg (iteratedDeriv 2 v x + 2 * iteratedDeriv 2 W x)]

lemma perturb (W : ℝ → ℝ) (hw : IsSmoothCompactSupport W) {ε : ℝ} (he : 0 < ε) (B : ℝ) :
    ∃ U, IsSmoothCompactSupport U ∧ h1Sq (fun x => U x - W x) ≤ ε^2 ∧
      B < l2Sq (iteratedDeriv 2 U) := by
  obtain ⟨r, hr⟩ := exists_gt (max 1 (max ((E f + E (deriv f)) / ε^2)
    (2 * (B + l2Sq (iteratedDeriv 2 W)) / E (deriv (deriv f)))))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ (sq_pos_of_pos he), div_lt_iff₀ curvature] at hr
  have hr0 : 0 < r := zero_lt_one.trans hr.1
  let v := D r⁻¹ r f
  have hv : ContDiff ℝ ∞ v := by
    unfold v D
    exact contDiff_const.mul (smooth.comp (show ContDiff ℝ ∞ (fun x : ℝ => r*x) by fun_prop))
  have hs : tsupport v ⊆ Ioo 0 1 := by
    have hsub : tsupport f ⊆ tsupport b := tsupport_mul_subset_left
    intro x hx
    have h : r*x ∈ tsupport b := hsub ((tsupport_comp_subset_preimage
      (f := fun x : ℝ => r*x) f (by fun_prop)) (tsupport_mul_subset_right hx))
    rw [b.tsupport_eq, Real.closedBall_eq_Icc] at h
    change 1/2 - 1/4 ≤ r*x ∧ r*x ≤ 1/2 + 1/4 at h
    exact ⟨pos_of_mul_pos_right (show 0 < r*x by linarith) hr0.le,
      lt_of_mul_lt_mul_left (show r*x < r*1 by linarith [hr.1]) hr0.le⟩
  have hd : deriv v = D 1 r (deriv f) := by
    unfold v
    rw [diff, inv_mul_cancel₀ hr0.ne']
  refine ⟨v+W, ⟨hv.add hw.1, (tsupport_add v W).trans (union_subset hs hw.2)⟩, ?_, ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_right, h1Sq]
    have hs' := tsupport_deriv_subset.trans hs
    rw [hd] at hs' ⊢
    rw [mass hr0 hs, mass hr0 hs', one_pow, one_mul, ← add_div, div_le_iff₀ hr0]
    have h0 : 0 ≤ E f := integral_nonneg fun _ => sq_nonneg _
    have h1 : r⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr.1.le)
    linarith [mul_le_of_le_one_left h0 h1, hr.2.1]
  · have h := compare hv hw.1
    have h2 : iteratedDeriv 2 v = D r r (deriv (deriv f)) := by
      rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd, diff, one_mul]
    have hs' : tsupport (iteratedDeriv 2 v) ⊆ Ioo 0 1 := by
      rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hs)
    rw [h2] at hs' h
    rw [mass hr0 hs', sq, mul_assoc, mul_comm r (E _), ← mul_assoc, mul_div_cancel_right₀ _ hr0.ne'] at h
    linarith [hr.2.2]

end OMA.Lap46

theorem OMA.solution : type_of% @OMA.S_mo_132087.main := by
  constructor
  · exact fun W hw _ he B => Classical.axiomOfChoice fun n => Lap46.perturb W hw (he n) (B n)
  rintro ⟨Φ, hΦ⟩
  let W : ℝ → ℝ := fun _ => 0
  have hw : IsSmoothCompactSupport W := ⟨contDiff_const, by simp [W]⟩
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he (n) : 0 < ε n := by unfold ε; positivity
  choose U hU hE hB using fun n => Lap46.perturb W hw (he n) (Φ (h1Sq W) (l2Sq (deriv W)) ε n)
  exact (hB 0).not_ge (hΦ W hw ε he tendsto_one_div_add_atTop_nhds_zero_nat U hU hE 0)
