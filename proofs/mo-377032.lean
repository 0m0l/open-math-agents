import OMAStatements.S_mo_377032
open OMA.S_mo_377032
open Set Filter Complex MeasureTheory

namespace MO377032

noncomputable def F (x : ℝ) (z : ℂ) : ℂ := z - (x : ℂ) * Complex.exp (-z)

noncomputable def G (x : ℝ) (z : ℂ) : ℂ := (1 + z) / F x z

lemma roots (x : ℝ) (z : ℂ) : F x z = 0 ↔ z * Complex.exp z = x := by
  rw [F, sub_eq_zero, Complex.exp_neg]
  constructor <;> intro h
  · rw [show z * Complex.exp z = (↑x * (Complex.exp z)⁻¹) * Complex.exp z from
      congrArg (· * Complex.exp z) h, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero z), mul_one]
  · rw [← h, mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero z), mul_one]

lemma anF (x : ℝ) (z : ℂ) : AnalyticAt ℂ (F x) z := by
  unfold F
  fun_prop

lemma derF (x : ℝ) (z : ℂ) :
    HasDerivAt (F x) (1 + (x : ℂ) * Complex.exp (-z)) z := by
  unfold F
  have he : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-Complex.exp (-z)) z := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
  convert (hasDerivAt_id z).sub (he.const_mul (x : ℂ)) using 1
  all_goals first | rfl | (funext w; rfl) | ring

lemma root_simple {x : ℝ} (hx : -Real.exp (-1) < x) {z : ℂ} (hz : F x z = 0) :
    deriv (F x) z ≠ 0 := by
  rw [(derF x z).deriv]
  have he := sub_eq_zero.mp hz
  change z = (x : ℂ) * Complex.exp (-z) at he
  rw [← he]
  intro h
  have hh : z = -1 := by linear_combination h
  have hroot := (roots x z).mp hz
  rw [hh] at hroot
  have hc : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
  rw [hc, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at hroot
  have hr : -1 * Real.exp (-1) = x := Complex.ofReal_injective hroot
  linarith

lemma finite_disk {x : ℝ} (hx : x < 0) (R : ℝ) :
    {z : ℂ | z ∈ Metric.closedBall 0 R ∧ F x z = 0}.Finite := by
  have h0 : F x 0 ≠ 0 := by simp [F, hx.ne]
  have h := (show AnalyticOnNhd ℂ (F x) univ from fun z _ => anF x z)
    |>.preimage_zero_mem_codiscrete h0
  have h' : (F x ⁻¹' ({0}ᶜ : Set ℂ)) ∈
      codiscreteWithin (Metric.closedBall (0 : ℂ) R) := by
    exact (codiscreteWithin_mono (subset_univ _)) (by change _ ∈ codiscrete ℂ; exact h)
  apply ((isCompact_closedBall (0 : ℂ) R).finite_sdiff_of_mem_codiscreteWithin h').subset
  intro z hz
  exact ⟨hz.1, by simp [hz.2]⟩

lemma finite_square {x : ℝ} (hx : x < 0) (N : ℕ) :
    (branchValuesIn x N).Finite := by
  apply (finite_disk hx (2 * side N)).subset
  rintro z ⟨hz, hr, hi⟩
  refine ⟨?_, (roots x z).mpr hz⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im z
  linarith

lemma btop : Tendsto side atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt ((b / Real.pi + 1 / 2) / 2)
  filter_upwards [eventually_ge_atTop n] with N hN
  have hh : (n : ℝ) ≤ N := by exact_mod_cast hN
  unfold side
  have ht : b / Real.pi ≤ 2 * (N : ℝ) - 1 / 2 := by linarith
  exact (div_le_iff₀ Real.pi_pos).mp ht

lemma denom_bound {x : ℝ} (hx : x < 0) :
    ∀ᶠ N in atTop, ∀ z : ℂ, side N ≤ ‖z‖ → ‖z‖ ≤ 2 * side N →
      |z.im| ≤ side N → side N / 2 ≤ ‖F x z‖ := by
  have hx' : 0 < -x := by linarith
  filter_upwards [btop.eventually_ge_atTop (max 4 (max (-2*x+1) (96/(-x)+1)))] with N hN
  let R := side N
  have hR : 4 ≤ R := le_trans (le_max_left ..) hN
  have hR₁ : -2*x+1 ≤ R := le_trans (le_trans (le_max_left ..) (le_max_right ..)) hN
  have hR₂ : 96/(-x)+1 ≤ R := le_trans (le_trans (le_max_right ..) (le_max_right ..)) hN
  intro z hz hzz hi
  change R ≤ ‖z‖ at hz
  change ‖z‖ ≤ 2 * R at hzz
  change |z.im| ≤ R at hi
  let w := (x : ℂ) * Complex.exp (-z)
  change R / 2 ≤ ‖z - w‖
  have hw : ‖w‖ = -x * Real.exp (-z.re) := by
    simp [w, Complex.norm_exp, abs_of_neg hx]
  have ha := norm_sub_norm_le z w
  have hb := norm_sub_norm_le w z
  rw [norm_sub_rev] at hb
  by_contra! h
  have hlo : R / 2 < ‖w‖ := by linarith
  have hhi : ‖w‖ < 3 * R := by linarith
  have hre : z.re < 0 := by
    by_contra! hh
    have hh' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)
    rw [hw] at hlo
    nlinarith [mul_le_mul_of_nonneg_left hh' hx'.le]
  have hpow : (-z.re)^4 / 24 ≤ Real.exp (-z.re) := by
    have hh := Real.pow_div_factorial_le_exp (-z.re) (by linarith) 4
    norm_num [Nat.factorial] at hh ⊢
    exact hh
  have hre2 : z.re ^ 2 ≤ R := by
    by_contra! hh
    have hc : 96 < (-x) * R := by
      have := (div_lt_iff₀ hx').mp (show 96 / (-x) < R by linarith)
      linarith
    have hd := mul_lt_mul_of_pos_left
      (show R^2 < (z.re^2)^2 by
        simpa [pow_two] using mul_self_lt_mul_self (show 0 ≤ R by linarith) hh) hx'
    have he := mul_le_mul_of_nonneg_left hpow hx'.le
    rw [hw] at hhi
    nlinarith [mul_lt_mul_of_pos_right hc (show 0 < R by linarith)]
  have hs : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him : R - 1 < |z.im| := by
    by_contra! hh
    have h₁ : ‖z‖^2 ≥ R^2 := by
      simpa [pow_two] using mul_self_le_mul_self (show 0 ≤ R by linarith) hz
    have h₂ : z.im^2 ≤ (R-1)^2 := by
      have := mul_self_le_mul_self (abs_nonneg z.im) hh
      simpa [← pow_two, sq_abs] using this
    nlinarith
  have hsin : Real.sin |z.im| < 0 := by
    have hc : 0 < Real.cos (|z.im| - R) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    rw [show |z.im| = (|z.im| - R - Real.pi / 2) + N * (2 * Real.pi) by
      dsimp [R, side]; ring, Real.sin_add_nat_mul_two_pi, Real.sin_sub_pi_div_two]
    linarith
  have hwi : w.im = (-x) * Real.exp (-z.re) * Real.sin z.im := by
    simp [w, Complex.mul_im, Complex.exp_im, Real.sin_neg]
    ring
  have hbi := Complex.abs_im_le_norm (z - w)
  rw [Complex.sub_im, hwi] at hbi
  rcases le_or_gt 0 z.im with hp | hp
  · rw [abs_of_nonneg hp] at him hsin
    have hh := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hx'.le (Real.exp_pos (-z.re)).le) hsin.le
    have := le_abs_self (z.im - -x * Real.exp (-z.re) * Real.sin z.im)
    linarith
  · rw [abs_of_neg hp, Real.sin_neg] at hsin
    rw [abs_of_neg hp] at him
    have hh := mul_nonneg (mul_nonneg hx'.le (Real.exp_pos (-z.re)).le)
      (show 0 ≤ Real.sin z.im by linarith)
    have := neg_le_abs (z.im - -x * Real.exp (-z.re) * Real.sin z.im)
    linarith

lemma circle_and_square {x : ℝ} (hx : x < 0) :
    ∀ᶠ N in atTop, 0 < side N ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) (side N), F x z ≠ 0) ∧
      branchValuesIn x N = {z : ℂ | z ∈ Metric.closedBall 0 (side N) ∧ F x z = 0} := by
  filter_upwards [denom_bound hx, btop.eventually_ge_atTop 1] with N h hR
  have hp : 0 < side N := by linarith
  refine ⟨hp, ?_, ?_⟩
  · intro z hz h0
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have := h z hz.ge (by linarith) ((Complex.abs_im_le_norm z).trans hz.le)
    rw [h0, norm_zero] at this
    linarith
  · ext z
    constructor
    · rintro ⟨hz, hr, hi⟩
      have hf := (roots x z).mpr hz
      refine ⟨?_, hf⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hh
      have hb := Complex.norm_le_abs_re_add_abs_im z
      have := h z hh.le (by linarith) hi.le
      rw [hf, norm_zero] at this
      linarith
    · rintro ⟨hz, hf⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hh : ‖z‖ < side N := by
        by_contra! hh
        have := h z hh (by linarith) ((Complex.abs_im_le_norm z).trans hz)
        rw [hf, norm_zero] at this
        linarith
      exact ⟨(roots x z).mp hf, (Complex.abs_re_le_norm z).trans_lt hh,
        (Complex.abs_im_le_norm z).trans_lt hh⟩

lemma local_factor (x : ℝ) (hx : -Real.exp (-1) < x) (a : ℂ) (ha : F x a = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
      F x =ᶠ[nhds a] (fun z => (z-a) * g z) := by
  have h := (anF x a).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ha (root_simple hx ha)
  obtain ⟨g, hg, hn, he⟩ := (anF x a).analyticOrderAt_eq_natCast.mp (show
    analyticOrderAt (F x) a = (1 : ℕ) from h)
  exact ⟨g, hg, hn, by change ∀ᶠ z in nhds a, _; simpa [smul_eq_mul] using he⟩

lemma log_local (x : ℝ) (hx : -Real.exp (-1) < x) (a : ℂ) (ha : F x a = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in nhds a, z ≠ a → F x z ≠ 0 ∧ G x z = (z-a)⁻¹ + g z := by
  obtain ⟨g, hg, hn, he⟩ := local_factor x hx a ha
  have he' := he.deriv
  have hgn : ∀ᶠ z in nhds a, g z ≠ 0 := hg.continuousAt.eventually_ne hn
  refine ⟨fun z => 1 + deriv g z / g z, analyticAt_const.add (hg.deriv.div hg hn), ?_⟩
  filter_upwards [he, he', hgn, hg.eventually_analyticAt] with z h1 h2 h3 h4 hza
  have hn' := sub_ne_zero.mpr hza
  refine ⟨by rw [h1]; exact mul_ne_zero hn' h3, ?_⟩
  have hd := ((hasDerivAt_id z).sub_const a).mul h4.differentiableAt.hasDerivAt
  have hd' : HasDerivAt (fun w : ℂ => (w-a)*g w) (g z + (z-a)*deriv g z) z := by
    convert hd using 1 <;> first | rfl | (funext w; rfl) | simp [id]
  rw [hd'.deriv, (derF x z).deriv] at h2
  change F x z = _ at h1
  have hh : (x : ℂ) * Complex.exp (-z) = z - (z-a)*g z := by
    unfold F at h1
    linear_combination -h1
  rw [G, h1, div_eq_iff (mul_ne_zero hn' h3)]
  field_simp
  linear_combination h2 - hh

lemma analytic_remainder (x : ℝ) (hx : -Real.exp (-1) < x) (R : ℝ)
    (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ z ∈ Metric.closedBall 0 R ∧ F x z = 0) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.closedBall 0 R) ∧
      ∀ z, z ∉ s → H z = G x z - ∑ a ∈ s, (z-a)⁻¹ := by
  classical
  have hl : ∀ a ∈ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in nhds a, z ≠ a → F x z ≠ 0 ∧ G x z = (z-a)⁻¹ + g z :=
    fun a ha => log_local x hx a ((hs a).mp ha).2
  choose L hL hE using hl
  let H := fun z => if hz : z ∈ s then L z hz z - ∑ a ∈ s.erase z, (z-a)⁻¹
    else G x z - ∑ a ∈ s, (z-a)⁻¹
  refine ⟨H, ?_, by intro z hz; simp [H, hz]⟩
  intro z hz
  have avoidance (t : Finset ℂ) (ht : z ∉ t) : ∀ᶠ w in nhds z, w ∉ t :=
    (t.finite_toSet.isClosed.isOpen_compl.mem_nhds ht)
  have summ (t : Finset ℂ) (ht : z ∉ t) :
      AnalyticAt ℂ (fun w => ∑ a ∈ t, (w-a)⁻¹) z := by
    apply Finset.analyticAt_fun_sum
    intro a ha
    apply AnalyticAt.inv (by fun_prop)
    exact sub_ne_zero.mpr (by rintro rfl; exact ht ha)
  by_cases hm : z ∈ s
  · have hf := (hL z hm).sub (summ (s.erase z) (by simp))
    apply hf.congr
    filter_upwards [hE z hm, avoidance (s.erase z) (by simp)] with w hw hn
    by_cases hwz : w = z
    · subst w
      simp [H, hm]
    · have hws : w ∉ s := fun hs' => hn (Finset.mem_erase.mpr ⟨hwz, hs'⟩)
      simp [H, hws, (hw hwz).2, ← Finset.sum_erase_add _ _ hm] <;> ring
  · have hf : F x z ≠ 0 := fun h => hm ((hs z).mpr ⟨hz,h⟩)
    have hg : AnalyticAt ℂ (G x) z := (show AnalyticAt ℂ (fun w : ℂ => 1+w) z by
      fun_prop).div (anF x z) hf
    apply (hg.sub (summ s hm)).congr
    filter_upwards [avoidance s hm] with w hw
    simp [H, hw]

noncomputable def C (k : ℕ) (f : ℂ → ℂ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial : ℂ)

noncomputable def J (R : ℝ) (k : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∮ z in C(0,R), (1 / z^(k+1)) * f z

lemma J_analytic {R : ℝ} (hR : 0 < R) (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R)) :
    J R k f = (2 * ↑Real.pi * I) * C k f := by
  unfold J C
  have hh := hf.circleIntegral_one_div_sub_center_pow_smul hR k
  simp only [sub_zero, smul_eq_mul] at hh
  rw [hh]
  ring

lemma pole_J {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : ‖a‖ < R) (ha0 : a ≠ 0) (k : ℕ) :
    J R k (fun z => (z-a)⁻¹) = 0 := by
  have ha' : a ∈ Metric.ball 0 R := by simpa [Metric.mem_ball] using ha
  have hz {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) R) : z ≠ 0 := by
    rintro rfl
    exact hR.ne' (by simpa using (Metric.mem_sphere.mp hz).symm)
  have hw {z : ℂ} (hs : z ∈ Metric.sphere (0 : ℂ) R) : z - a ≠ 0 := by
    intro hn
    have hh := sub_eq_zero.mp hn
    subst z
    rw [Metric.mem_sphere, dist_zero_right] at hs
    linarith
  have c1 (m : ℕ) : CircleIntegrable (fun z : ℂ => 1 / z^(m+1)) 0 R :=
    ((show ContinuousOn (fun _ : ℂ => (1:ℂ)) _ from continuousOn_const).div
      (show ContinuousOn (fun z : ℂ => z^(m+1)) _ by fun_prop)
      (fun z h => pow_ne_zero _ (hz h))).circleIntegrable hR.le
  have c2 : CircleIntegrable (fun z : ℂ => (z-a)⁻¹) 0 R :=
    ((show ContinuousOn (fun z : ℂ => z-a) _ by fun_prop).inv₀ (fun z hz' => hw hz')).circleIntegrable hR.le
  have hc (m : ℕ) : (∮ z in C(0,R), (1 / z^(m+1) : ℂ)) =
      (2 * ↑Real.pi * I) * C m (fun _ => 1) := by
    simpa [J] using J_analytic hR m (show DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ)) _ by fun_prop)
  induction k with
  | zero =>
    unfold J
    trans (∮ z in C(0,R), a⁻¹ * ((z-a)⁻¹ - 1/z^((0:ℕ)+1)))
    · apply circleIntegral.integral_congr hR.le
      intro z hs
      simp only [zero_add, pow_one]
      field_simp [hz hs, hw hs, ha0]
      <;> ring
    · rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub c2 (c1 0),
        circleIntegral.integral_sub_inv_of_mem_ball ha', hc 0]
      simp [C]
  | succ k ih =>
    unfold J at ih ⊢
    trans (∮ z in C(0,R), a⁻¹ * (1/z^(k+1)*(z-a)⁻¹ - 1/z^(k+1+1)))
    · apply circleIntegral.integral_congr hR.le
      intro z hs
      dsimp only
      rw [pow_succ z (k+1)]
      field_simp [hz hs, hw hs, ha0]
      <;> ring
    · have hci : CircleIntegrable (fun z : ℂ => 1/z^(k+1)*(z-a)⁻¹) 0 R := by
        apply ContinuousOn.circleIntegrable hR.le
        exact (continuousOn_const.div (show ContinuousOn (fun z : ℂ => z^(k+1)) _ by fun_prop) (fun z hz' => pow_ne_zero _ (hz hz'))).mul
          ((show ContinuousOn (fun z : ℂ => z-a) _ by fun_prop).inv₀ (fun z hz' => hw hz'))
      rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub hci (c1 (k+1)),
        ih, hc (k+1)]
      simp [C, iteratedDeriv_succ']

lemma C_sub {k : ℕ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    C k (fun z => f z - g z) = C k f - C k g := by
  unfold C
  change iteratedDeriv k (f-g) 0 / _ = _
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, sub_div]

lemma C_sum {k : ℕ} {s : Finset ℂ} {f : ℂ → ℂ → ℂ}
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    C k (fun z => ∑ a ∈ s, f a z) = ∑ a ∈ s, C k (f a) := by
  unfold C
  rw [iteratedDeriv_fun_sum (fun a ha => (hf a ha).contDiffAt), Finset.sum_div]

lemma pole_analytic {a z : ℂ} (h : z ≠ a) :
    AnalyticAt ℂ (fun w : ℂ => (w-a)⁻¹) z :=
  (show AnalyticAt ℂ (fun w : ℂ => w-a) z by fun_prop).inv (sub_ne_zero.mpr h)

lemma pole_deriv (a z : ℂ) (h : z ≠ a) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ => (w-a)⁻¹) z =
      -(k.factorial : ℂ) / (a-z)^(k+1) := by
  induction k generalizing z with
  | zero =>
    simp [iteratedDeriv_zero, div_eq_mul_inv, neg_sub]
    rw [← neg_sub a z, inv_neg]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hv : a-z ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have he : iteratedDeriv k (fun w : ℂ => (w-a)⁻¹) =ᶠ[nhds z]
        (fun w => -(k.factorial : ℂ) / (a-w)^(k+1)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({a} : Set ℂ)ᶜ from h)]
        with w hw
      exact ih w hw
    rw [he.deriv.eq_of_nhds]
    have hd := ((hasDerivAt_const z a).sub (hasDerivAt_id z)).pow (k+1)
    have hd' := (hasDerivAt_const z (-(k.factorial : ℂ))).div hd (pow_ne_zero _ hv)
    have hdd := hd'.deriv
    change deriv (fun w => -(k.factorial : ℂ) / (a-w)^(k+1)) z =
      (0 * (a-z)^(k+1) - (-(k.factorial : ℂ)) *
        (((k+1 : ℕ) : ℂ) * (a-z)^(k+1-1) * (0-1))) / ((a-z)^(k+1))^2 at hdd
    rw [hdd]
    simp only [Nat.add_one_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, zero_sub, zero_mul, pow_succ]
    field_simp
    <;> ring

lemma C_pole {a : ℂ} (ha : a ≠ 0) (k : ℕ) :
    C k (fun z => (z-a)⁻¹) = -(1/a^(k+1)) := by
  rw [C, pole_deriv a 0 (Ne.symm ha) k, sub_zero]
  have h : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

lemma hF0 {x : ℝ} (hx : x < 0) : F x 0 ≠ 0 := by simp [F, hx.ne]

lemma G_analytic {x : ℝ} {z : ℂ} (h : F x z ≠ 0) : AnalyticAt ℂ (G x) z :=
  (show AnalyticAt ℂ (fun z : ℂ => 1+z) z by fun_prop).div (anF x z) h

noncomputable def A : ℂ := 2 * ↑Real.pi * I

lemma A_ne : A ≠ 0 := by
  unfold A
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

lemma J_sum_eq {x : ℝ} (hx : x < 0) (hx' : -Real.exp (-1) < x) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, F x z ≠ 0)
    (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ z ∈ Metric.closedBall 0 R ∧ F x z = 0) (k : ℕ) :
    J R k (G x) = A * (C k (G x) + ∑ a ∈ s, 1/a^(k+1)) := by
  classical
  obtain ⟨H, hH, he⟩ := analytic_remainder x hx' R s hs
  have ha0 (a) (ha : a ∈ s) : a ≠ 0 := by
    rintro rfl
    exact hF0 hx ((hs 0).mp ha).2
  have hb (a) (ha : a ∈ s) : ‖a‖ < R := by
    obtain ⟨hb, hf⟩ := (hs a).mp ha
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    refine lt_of_le_of_ne hb (fun h => hsph a ?_ hf)
    rwa [Metric.mem_sphere, dist_zero_right]
  have hs' (z) (hz : z ∈ Metric.sphere (0 : ℂ) R) : z ∉ s :=
    fun h => hsph z hz ((hs z).mp h).2
  have hP (a) (ha : a ∈ s) : AnalyticAt ℂ (fun z : ℂ => (z-a)⁻¹) 0 :=
    pole_analytic (Ne.symm (ha0 a ha))
  have hce : C k H = C k (G x) + ∑ a ∈ s, 1/a^(k+1) := by
    have hh : H =ᶠ[nhds 0] (fun z => G x z - ∑ a ∈ s, (z-a)⁻¹) := by
      filter_upwards [s.finite_toSet.isClosed.isOpen_compl.mem_nhds
        (show (0 : ℂ) ∉ s from fun h => ha0 0 h rfl)] with z hz
      exact he z hz
    have hc : C k H = C k (fun z => G x z - ∑ a ∈ s, (z-a)⁻¹) := by
      unfold C
      rw [(hh.iteratedDeriv k).eq_of_nhds]
    rw [hc]
    rw [C_sub (G_analytic (hF0 hx)) (Finset.analyticAt_fun_sum s hP), C_sum hP]
    have hh' : (∑ a ∈ s, C k (fun z => (z-a)⁻¹)) = ∑ a ∈ s, -(1/a^(k+1)) :=
      Finset.sum_congr rfl (fun a ha => C_pole (ha0 a ha) k)
    rw [hh', Finset.sum_neg_distrib, sub_neg_eq_add]
  have hi (f : ℂ → ℂ) (hf : ContinuousOn f (Metric.sphere 0 R)) :
      CircleIntegrable (fun z => (1/z^(k+1))*f z) 0 R := by
    apply ContinuousOn.circleIntegrable hR.le
    apply (continuousOn_const.div (show ContinuousOn (fun z : ℂ => z^(k+1)) _ by fun_prop) ?_).mul hf
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact pow_ne_zero _ (by rintro rfl; simp at hz; linarith)
  have hcG : ContinuousOn (G x) (Metric.sphere 0 R) :=
    fun z hz => (G_analytic (hsph z hz)).continuousAt.continuousWithinAt
  have hcP (a) (ha : a ∈ s) : ContinuousOn (fun z : ℂ => (z-a)⁻¹) (Metric.sphere 0 R) :=
    fun z hz => (pole_analytic (a := a) (z := z) (by rintro rfl; exact hs' z hz ha)).continuousAt.continuousWithinAt
  have hp (t : Finset ℂ) (ht : t ⊆ s) :
      J R k (fun z => ∑ a ∈ t, (z-a)⁻¹) = 0 := by
    induction t using Finset.induction_on with
    | empty => simp [J, circleIntegral]
    | @insert a t ha ih =>
      have hat := ht (Finset.mem_insert_self a t)
      have htt : t ⊆ s := fun b h => ht (Finset.mem_insert_of_mem h)
      have hct : ContinuousOn (fun z : ℂ => ∑ b ∈ t, (z-b)⁻¹) (Metric.sphere 0 R) :=
        fun z hz => (Finset.analyticAt_fun_sum t (fun b hb =>
          pole_analytic (a := b) (z := z) (by rintro rfl; exact hs' z hz (htt hb)))).continuousAt.continuousWithinAt
      simp only [J, Finset.sum_insert ha, mul_add]
      rw [circleIntegral.integral_add (hi _ (hcP a hat)) (hi _ hct)]
      change J R k (fun z => (z-a)⁻¹) + J R k (fun z => ∑ b ∈ t, (z-b)⁻¹) = 0
      rw [pole_J hR (hb a hat) (ha0 a hat), ih htt, add_zero]
  have hci : ContinuousOn (fun z : ℂ => ∑ a ∈ s, (z-a)⁻¹) (Metric.sphere 0 R) :=
    fun z hz => (Finset.analyticAt_fun_sum s (fun a ha =>
      pole_analytic (a := a) (z := z) (by rintro rfl; exact hs' z hz ha))).continuousAt.continuousWithinAt
  have hJ : J R k H = J R k (G x) := by
    unfold J
    trans (∮ z in C(0,R), (1/z^(k+1))*G x z -
      (1/z^(k+1))*(∑ a ∈ s, (z-a)⁻¹))
    · apply circleIntegral.integral_congr hR.le
      intro z hz
      dsimp only
      rw [he z (hs' z hz), mul_sub]
    · rw [circleIntegral.integral_sub (hi _ hcG) (hi _ hci)]
      change J R k (G x) - J R k (fun z => ∑ a ∈ s, (z-a)⁻¹) = _
      rw [hp s (fun _ h => h), sub_zero]
      rfl
  rw [← hJ, J_analytic hR k (fun z hz => (hH z hz).differentiableAt.differentiableWithinAt), ← hce]
  rfl

lemma circle_data {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖circleMap 0 R t‖ = R ∧ (circleMap 0 R t).re = R * Real.cos t := by
  constructor
  · simpa [Metric.mem_sphere, dist_zero_right] using circleMap_mem_sphere 0 hR t
  · rw [circleMap_zero, Complex.mul_re, Complex.exp_re]
    simp

lemma lim_G {x : ℝ} (hx : x < 0) (t : ℝ) :
    Tendsto (fun N => G x (circleMap 0 (side N) t)) atTop
      (nhds (if 0 ≤ Real.cos t then 1 else 0)) := by
  let z := fun N => circleMap 0 (side N) t
  let w := fun N => (x : ℂ) * Complex.exp (-z N)
  have he : ∀ᶠ N in atTop, 1 ≤ side N := btop.eventually_ge_atTop 1
  have xi : 0 < -x := by linarith
  have wne (N) : w N ≠ 0 := mul_ne_zero (by exact_mod_cast hx.ne) (Complex.exp_ne_zero _)
  have wn (N) : ‖w N‖ = (-x) * Real.exp (-(z N).re) := by
    simp [w, Complex.norm_exp, abs_of_neg hx]
  have hi : Tendsto (fun N => (z N)⁻¹) atTop (nhds 0) := by
    apply squeeze_zero_norm' _ btop.inv_tendsto_atTop
    filter_upwards [he] with N hN
    change ‖(z N)⁻¹‖ ≤ (side N)⁻¹
    change ‖(z N)⁻¹‖ ≤ (side N)⁻¹
    rw [norm_inv, (circle_data (show 0 ≤ side N by linarith) t).1]
  have hside : Tendsto (fun N => (side N)⁻¹) atTop (nhds 0) := btop.inv_tendsto_atTop
  split_ifs with hc
  · have hh : Tendsto (fun N => w N / z N) atTop (nhds 0) := by
      have hbound : Tendsto (fun N => (-x)*(side N)⁻¹) atTop (nhds 0) := by
        simpa only [mul_zero] using (hside.const_mul (-x))
      apply squeeze_zero_norm' _ hbound
      filter_upwards [he] with N hN
      obtain ⟨hn, hr⟩ := circle_data (show 0 ≤ side N by linarith) t
      change ‖z N‖ = _ at hn
      change (z N).re = _ at hr
      have hh := Real.exp_le_one_iff.mpr (by rw [hr]; nlinarith : -(z N).re ≤ 0)
      rw [norm_div, wn, hr, hn, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left (show Real.exp (-(side N * Real.cos t)) ≤ 1 by simpa [hr] using hh) xi.le)
        (by positivity)
    have hlim := (hi.add (tendsto_const_nhds (x := (1 : ℂ)))).div
      ((tendsto_const_nhds (x := (1 : ℂ))).sub hh)
      (show (1 : ℂ) - 0 ≠ 0 by norm_num)
    have hc' : (fun N => ((z N)⁻¹ + 1) / (1 - w N / z N)) =ᶠ[atTop]
        (fun N => G x (z N)) := by
      filter_upwards [he, denom_bound hx] with N hN hd
      have hz := (circle_data (show 0 ≤ side N by linarith) t).1
      change ‖z N‖ = _ at hz
      have hz0 : z N ≠ 0 := by rintro h; rw [h, norm_zero] at hz; linarith
      have hf0 : F x (z N) ≠ 0 := by
        have h := hd (z N) hz.ge (by linarith) ((Complex.abs_im_le_norm _).trans hz.le)
        rintro h0
        rw [h0, norm_zero] at h
        linarith
      change z N - w N ≠ 0 at hf0
      have ht : 1 - w N / z N ≠ 0 := by
        rw [← div_self hz0, ← sub_div]
        exact div_ne_zero hf0 hz0
      change _ = (1 + z N) / (z N - w N)
      field_simp [hz0, hf0, ht]
      <;> ring
    change Tendsto (fun N => ((z N)⁻¹ + 1) / (1 - w N / z N)) atTop
      (nhds (((0 : ℂ) + 1) / (1 - 0))) at hlim
    simp only [zero_add, sub_zero, div_one] at hlim
    exact hlim.congr' hc'
  · let c := -Real.cos t
    have hc0 : 0 < c := by dsimp [c]; linarith
    have hconst : 0 < (-x) * c^2 := by positivity
    have hh : Tendsto (fun N => z N / w N) atTop (nhds 0) := by
      have hbound : Tendsto (fun N => (2 / ((-x)*c^2))*(side N)⁻¹) atTop (nhds 0) := by
        simpa only [mul_zero] using (hside.const_mul (2 / ((-x)*c^2)))
      apply squeeze_zero_norm' _ hbound
      filter_upwards [he] with N hN
      obtain ⟨hn, hr⟩ := circle_data (show 0 ≤ side N by linarith) t
      change ‖z N‖ = _ at hn
      change (z N).re = _ at hr
      have hp := Real.pow_div_factorial_le_exp (side N * c) (by positivity) 2
      norm_num [Nat.factorial] at hp
      have hR : 0 < side N := by linarith
      have hw : 0 < (-x)*Real.exp (side N*c) := by positivity
      rw [norm_div, wn, hn, hr, show -(side N * Real.cos t) = side N * c by dsimp [c]; ring]
      rw [← div_eq_mul_inv, div_le_div_iff₀ hw hR]
      rw [div_mul_eq_mul_div, le_div_iff₀ hconst]
      nlinarith [mul_le_mul_of_nonneg_left (show (side N * c)^2 ≤ 2 * Real.exp (side N*c) by linarith) xi.le]
    have hlim := ((hi.add (tendsto_const_nhds (x := (1 : ℂ)))).mul hh).div
      (hh.sub (tendsto_const_nhds (x := (1 : ℂ))))
      (show (0 : ℂ) - 1 ≠ 0 by norm_num)
    have hc' : (fun N => (((z N)⁻¹ + 1) * (z N / w N)) / (z N / w N - 1)) =ᶠ[atTop]
        (fun N => G x (z N)) := by
      filter_upwards [he, denom_bound hx] with N hN hd
      have hz := (circle_data (show 0 ≤ side N by linarith) t).1
      change ‖z N‖ = _ at hz
      have hz0 : z N ≠ 0 := by rintro h; rw [h, norm_zero] at hz; linarith
      have hf0 : F x (z N) ≠ 0 := by
        have h := hd (z N) hz.ge (by linarith) ((Complex.abs_im_le_norm _).trans hz.le)
        rintro h0
        rw [h0, norm_zero] at h
        linarith
      change z N - w N ≠ 0 at hf0
      have ht : z N / w N - 1 ≠ 0 := by
        rw [← div_self (wne N), ← sub_div]
        exact div_ne_zero hf0 (wne N)
      change _ = (1 + z N) / (z N - w N)
      field_simp [hz0, hf0, ht, wne N]
      <;> ring
    change Tendsto (fun N => (((z N)⁻¹ + 1) * (z N / w N)) / (z N / w N - 1)) atTop
      (nhds ((((0 : ℂ) + 1) * 0) / (0 - 1))) at hlim
    simp only [mul_zero, zero_div] at hlim
    exact hlim.congr' hc'

noncomputable def K (x : ℝ) (k N : ℕ) (t : ℝ) : ℂ :=
  let z := circleMap 0 (side N) t
  z⁻¹^k * G x z

noncomputable def L (k : ℕ) (t : ℝ) : ℂ :=
  if k = 0 then (if 0 ≤ Real.cos t then 1 else 0) else 0

lemma lim_K {x : ℝ} (hx : x < 0) (k : ℕ) (t : ℝ) :
    Tendsto (fun N => K x k N t) atTop (nhds (L k t)) := by
  have hi : Tendsto (fun N => (circleMap 0 (side N) t)⁻¹) atTop (nhds 0) := by
    apply squeeze_zero_norm' _ btop.inv_tendsto_atTop
    filter_upwards [btop.eventually_ge_atTop 0] with N hN
    change ‖(circleMap 0 (side N) t)⁻¹‖ ≤ (side N)⁻¹
    rw [norm_inv, (circle_data hN t).1]
  cases k with
  | zero => simpa [K, L] using lim_G hx t
  | succ k => simpa [K, L] using (hi.pow (k+1)).mul (lim_G hx t)

lemma bound_K {x : ℝ} (hx : x < 0) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ t, ‖K x k N t‖ ≤ 4 := by
  filter_upwards [denom_bound hx, btop.eventually_ge_atTop 1] with N hd hN t
  let z := circleMap 0 (side N) t
  have hz : ‖z‖ = side N := (circle_data (by linarith) t).1
  have hh := hd z hz.ge (by linarith) ((Complex.abs_im_le_norm z).trans hz.le)
  have hg : ‖G x z‖ ≤ 4 := by
    rw [G, norm_div, div_le_iff₀ (show 0 < ‖F x z‖ by linarith)]
    have h := norm_add_le (1 : ℂ) z
    rw [norm_one, hz] at h
    linarith
  change ‖z⁻¹^k * G x z‖ ≤ 4
  rw [norm_mul, norm_pow, norm_inv, hz]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ hN)) |>.trans hg

lemma integral_L (k : ℕ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), L k t) =
      if k = 0 then (Real.pi : ℂ) else 0 := by
  classical
  by_cases hk : k = 0
  · subst k
    simp only [if_pos rfl]
    let s : Set ℝ := {t | 0 ≤ Real.cos t}
    have hs : MeasurableSet s := measurableSet_le measurable_const Real.continuous_cos.measurable
    have hL : L 0 = s.indicator (fun _ => (1 : ℂ)) := by
      funext t
      simp [L, s, Set.indicator]
    rw [hL, intervalIntegral.integral_of_le (by positivity), integral_indicator hs,
      Measure.restrict_restrict hs, integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
    have he : s ∩ Ioc 0 (2*Real.pi) =
        Ioc 0 (Real.pi/2) ∪ Icc (3*Real.pi/2) (2*Real.pi) := by
      ext t
      constructor
      · rintro ⟨hc, ht⟩
        by_cases h : t ≤ Real.pi / 2
        · exact Or.inl ⟨ht.1,h⟩
        · right
          refine ⟨?_,ht.2⟩
          by_contra! h'
          exact (not_lt_of_ge hc) (Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_not_ge h) (by linarith))
      · rintro (ht | ht)
        · exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos],ht.2⟩,
            ht.1, by linarith [ht.2, Real.pi_pos]⟩
        · have hh := Real.cos_nonneg_of_mem_Icc (x := t - 2*Real.pi)
            ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩
          rw [Real.cos_sub_two_pi] at hh
          exact ⟨hh, by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hd : Disjoint (Ioc 0 (Real.pi/2)) (Icc (3*Real.pi/2) (2*Real.pi)) := by
      rw [Set.disjoint_left]
      intro t ht ht'
      linarith [ht.2, ht'.1, Real.pi_pos]
    rw [he, measure_union hd measurableSet_Icc, Real.volume_Ioc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi / 2 - 0 + (2 * Real.pi - 3 * Real.pi / 2) by
      linarith [Real.pi_pos]), Complex.real_smul]
    push_cast
    rw [show Real.pi / 2 + (2 * Real.pi - 3 * Real.pi / 2) = Real.pi by ring]
    exact ENNReal.toReal_ofReal Real.pi_pos.le
  · simp [L, hk]

lemma J_param {R : ℝ} (hR : 0 < R) (k : ℕ) (f : ℂ → ℂ) :
    J R k f = I * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (circleMap 0 R t)⁻¹^k * f (circleMap 0 R t) := by
  unfold J circleIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [deriv_circleMap, smul_eq_mul]
  have hz := (circle_data hR.le t).1
  have hn : circleMap 0 R t ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    linarith
  rw [inv_pow, pow_succ]
  field_simp
  <;> ring

lemma J_limit {x : ℝ} (hx : x < 0) (k : ℕ) :
    Tendsto (fun N => J (side N) k (G x)) atTop
      (nhds (A * C k (fun _ => (1 : ℂ) / 2))) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
  haveI : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have h : Tendsto (fun N => ∫ t, K x k N t ∂μ) atTop (nhds (∫ t, L k t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (4 : ℝ))
    · apply Eventually.of_forall
      intro N
      apply Measurable.aestronglyMeasurable
      change Measurable (K x k N)
      unfold K G F
      simp only [circleMap_zero]
      fun_prop
    · filter_upwards [bound_K hx k] with N hN
      exact Eventually.of_forall hN
    · exact integrable_const _
    · exact Eventually.of_forall (lim_K hx k)
  have h' : Tendsto (fun N => I * ∫ t in (0 : ℝ)..(2*Real.pi), K x k N t)
      atTop (nhds (I * if k = 0 then (Real.pi : ℂ) else 0)) := by
    rw [← integral_L k]
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2*Real.pi by positivity)]
    exact h.const_mul I
  have hh : I * (if k = 0 then (Real.pi : ℂ) else 0) =
      A * C k (fun _ => (1 : ℂ) / 2) := by
    cases k <;> simp [C, A, iteratedDeriv_const] <;> ring
  rw [hh] at h'
  apply h'.congr'
  filter_upwards [btop.eventually_ge_atTop 1] with N hN
  exact (J_param (by linarith) k (G x)).symm

lemma target_C {x : ℝ} (hx : x < 0) (k : ℕ) :
    C k (fun T : ℂ => 1 / 2 + (1 / (x : ℂ)) * (1 + T) / (Complex.exp (-T) - T / x)) =
      C k (fun _ => (1 : ℂ) / 2) - C k (G x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne
  have he : (fun T : ℂ => 1 / 2 + (1 / (x : ℂ)) * (1 + T) / (Complex.exp (-T) - T / x)) =
      (fun T : ℂ => (1 : ℂ)/2 - G x T) := by
    funext T
    have h : Complex.exp (-T) - T / x = -(F x T) / x := by
      unfold F
      field_simp
      <;> ring
    rw [h]
    by_cases hz : F x T = 0
    · simp [G, hz]
    · unfold G
      field_simp
      <;> ring
  rw [he, C_sub analyticAt_const (G_analytic (hF0 hx))]

end MO377032

open MO377032

theorem OMA.solution : type_of% @OMA.S_mo_377032.main := by
  intro x hx hx0 j hj
  refine ⟨finite_square hx0, ?_⟩
  let k := j - 1
  have hk : k + 1 = j := by dsimp [k]; omega
  change Tendsto _ atTop (nhds (C k _))
  rw [target_C hx0]
  have h := ((J_limit hx0 k).div_const A).sub (tendsto_const_nhds (x := C k (G x)))
  have hh : A * C k (fun _ => (1 : ℂ) / 2) / A = C k (fun _ => (1 : ℂ) / 2) := by
    field_simp [A_ne]
  rw [hh] at h
  apply h.congr'
  filter_upwards [circle_and_square hx0] with N hN
  obtain ⟨hp, hs, he⟩ := hN
  let s := (finite_square hx0 N).toFinset
  have hmem (z : ℂ) : z ∈ s ↔ z ∈ Metric.closedBall 0 (side N) ∧ F x z = 0 := by
    change z ∈ (finite_square hx0 N).toFinset ↔ _
    rw [Set.Finite.mem_toFinset, he]
    rfl
  change J (side N) k (G x) / A - C k (G x) = _
  rw [J_sum_eq hx0 hx hp hs s hmem, mul_div_cancel_left₀ _ A_ne, add_sub_cancel_left,
    finsum_mem_eq_finite_toFinset_sum _ (finite_square hx0 N), hk]
