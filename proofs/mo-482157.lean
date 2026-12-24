import OMAStatements.S_mo_482157

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

namespace OMA.S_mo_482157

open ModularForm UpperHalfPlane
noncomputable section


private lemma fr_sqrt {z : ℂ} (hz : z ≠ 0) {a : ℝ} (ha : 0 < a) :
    Complex.sqrt ((a : ℂ) * z) = Complex.sqrt (a : ℂ) * Complex.sqrt z := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [sqrt_eq_exp (mul_ne_zero ha' hz), sqrt_eq_exp ha', sqrt_eq_exp hz,
    Complex.log_ofReal_mul ha hz, Complex.ofReal_log ha.le, add_div, Complex.exp_add]

private lemma fr_sqrt_sq {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

private lemma fr_sqrt_nz {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  rw [sqrt_eq_exp hz]
  exact Complex.exp_ne_zero _

private lemma fr_eta {w : ℂ} (hw : 0 < w.im) :
    eta (-1/w) = (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt w * eta w) := by
  exact eta_comp_eq_csqrt_I_inv (show w ∈ upperHalfPlaneSet from hw)

set_option maxHeartbeats 800000 in
private lemma fr_id {z : ℂ} (hz : 0 < z.im) : H (fr z) * H z = 81 ∧ v z ^ 3 = T z * u z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have h2 : 0 < (2*z).im := by simp [Complex.mul_im]; linarith
  have h3 : 0 < (3*z).im := by simp [Complex.mul_im]; linarith
  have h6 : 0 < (6*z).im := by simp [Complex.mul_im]; linarith
  have s2 : Complex.sqrt (2*z) = Complex.sqrt 2 * Complex.sqrt z := by
    simpa using fr_sqrt hz0 (show (0:ℝ) < 2 by norm_num)
  have s3 : Complex.sqrt (3*z) = Complex.sqrt 3 * Complex.sqrt z := by
    simpa using fr_sqrt hz0 (show (0:ℝ) < 3 by norm_num)
  have s6 : Complex.sqrt (6*z) = Complex.sqrt 2 * (Complex.sqrt 3 * Complex.sqrt z) := by
    rw [← s3, show (6:ℂ)*z = 2*(3*z) by ring]
    simpa using fr_sqrt (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) hz0)
      (show (0:ℝ) < 2 by norm_num)
  have e1 := eta_ne_zero (show z ∈ upperHalfPlaneSet from hz)
  have e2 := eta_ne_zero (show 2*z ∈ upperHalfPlaneSet from h2)
  have e3 := eta_ne_zero (show 3*z ∈ upperHalfPlaneSet from h3)
  have e6 := eta_ne_zero (show 6*z ∈ upperHalfPlaneSet from h6)
  have r2 := fr_sqrt_nz (by norm_num : (2:ℂ) ≠ 0)
  have r3 := fr_sqrt_nz (by norm_num : (3:ℂ) ≠ 0)
  have ri := fr_sqrt_nz Complex.I_ne_zero
  have rz := fr_sqrt_nz hz0
  have e2f : 2*fr z = -1 / (3*z) := by unfold fr; field_simp; ring
  have e3f : 3*fr z = -1 / (2*z) := by unfold fr; field_simp; ring
  have e6f : 6*fr z = -1 / z := by unfold fr; field_simp
  have dh : D (fr z) * D z = 3 := by
    unfold D
    rw [e2f, e3f, e6f]
    unfold fr
    rw [fr_eta h6, fr_eta h3, fr_eta h2, fr_eta hz, s6, s2, s3]
    field_simp
    rw [fr_sqrt_sq (by norm_num : (3:ℂ) ≠ 0)]
    simp only [mul_comm z (3:ℂ), mul_comm z (2:ℂ)]
    rw [div_eq_iff (mul_ne_zero e3 e2)]
    ring
  have ch : 2 * cubic (fr z) = eta (6*z) * eta z ^ 3 / (eta (3*z) * eta (2*z)^3) := by
    unfold cubic
    rw [e2f, e3f, e6f]
    unfold fr
    rw [fr_eta h6, fr_eta h3, fr_eta h2, fr_eta hz, s6, s2, s3]
    field_simp
    rw [fr_sqrt_sq (by norm_num : (2:ℂ) ≠ 0)]
  constructor
  · unfold H
    rw [← mul_pow, dh]
    norm_num
  · unfold v u T
    rw [show (8:ℂ) = 2^3 by norm_num, ← mul_pow, ch]
    unfold cubic
    field_simp

open Filter Topology
open scoped ComplexConjugate

private lemma an_eta_real {z : ℂ} (hz : 0 < z.im) (hz' : z.re = 0) :
    conj (eta z) = eta z := by
  have hz0 : conj z = -z := by apply Complex.ext <;> simp [hz']
  have hq (b : ℝ) : conj (Function.Periodic.qParam b z) = Function.Periodic.qParam b z := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_conj]
    simp [hz0, map_ofNat]
  have hp := (multipliableLocallyUniformlyOn_eta.multipliable
    (show z ∈ upperHalfPlaneSet from hz)).hasProd
  have hp' := hp.map (starRingEnd ℂ) Complex.continuous_conj
  simp only [Function.comp_def, map_sub, map_one, eta_q, map_pow, hq] at hp'
  unfold eta
  rw [map_mul, hq, hp'.unique hp]

private lemma an_fixed :
    ∃ z : ℂ, 0 < z.im ∧ z.re = 0 ∧ fr z = z := by
  let t := Real.sqrt 6
  have ht : 0 < t := by unfold t; positivity
  have ht' : (t : ℂ)^2 = 6 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6))
  refine ⟨Complex.I / t, ?_, ?_, ?_⟩
  · simpa using (one_div_pos.mpr ht)
  · simp
  · unfold fr
    have htn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp [Complex.I_ne_zero]
    linear_combination -ht' - 6 * Complex.I_sq

private lemma an_u_diff {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ u z := by
  have hp (n : ℕ) (hn : 0 < n) : (n : ℂ) * z ∈ upperHalfPlaneSet := by
    change 0 < ((n : ℂ) * z).im
    simp only [Complex.mul_im, Complex.natCast_im, Complex.natCast_re, zero_mul, add_zero]
    positivity
  have he (n : ℕ) (hn : 0 < n) :
      DifferentiableAt ℂ (fun x : ℂ => eta (n*x)) z :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet (hp n hn)).comp
      (f := fun x : ℂ => (n : ℂ)*x) z (by fun_prop)
  have hn (n : ℕ) (h : 0 < n) : eta ((n : ℂ)*z) ≠ 0 := eta_ne_zero (hp n h)
  exact_mod_cast (((differentiableAt_eta_of_mem_upperHalfPlaneSet (show z ∈ upperHalfPlaneSet from hz)).fun_mul
    ((he 6 (by decide)).fun_pow 3)).fun_div ((he 2 (by decide)).fun_mul
      ((he 3 (by decide)).fun_pow 3)) (mul_ne_zero (hn 2 (by decide)) (pow_ne_zero 3 (hn 3 (by decide))))).fun_pow 3

private lemma an_v_diff {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ v z := by
  have h6 : 0 < ((6:ℂ)*z).im := by norm_num [Complex.mul_im]; positivity
  have hf : 0 < (fr z).im := by
    simpa only [fr, neg_div, one_div, inv_neg] using im_inv_neg_coe_pos ⟨6*z,h6⟩
  have hz0 : 6*z ≠ 0 := UpperHalfPlane.ne_zero ⟨6*z,h6⟩
  have hd : DifferentiableAt ℂ fr z := by unfold fr; fun_prop (disch := exact hz0)
  exact ((an_u_diff hf).comp (f := fr) z hd).const_mul 8

private lemma an_real_D {z : ℂ} (hz : 0 < z.im) (hz' : z.re = 0) : ∃ d : ℝ, D z = d := by
  apply Complex.conj_eq_iff_real.mp
  unfold D
  rw [map_div₀, map_mul, map_mul, an_eta_real hz hz',
      an_eta_real (z:=2*z) (by norm_num [Complex.mul_im]; positivity) (by norm_num [Complex.mul_re,hz']),
      an_eta_real (z:=3*z) (by norm_num [Complex.mul_im]; positivity) (by norm_num [Complex.mul_re,hz']),
      an_eta_real (z:=6*z) (by norm_num [Complex.mul_im]; positivity) (by norm_num [Complex.mul_re,hz'])]

private lemma an_second_factor
    (hD : ∀ z : ℂ, 0 < z.im → H z * u z = (1 + u z) * (1 - 8*u z))
    {z : ℂ} (hz : 0 < z.im) (hz' : z.re = 0) (hfr : fr z = z) :
    v z * (1 - 8*u z) + 8*(1 + u z) ≠ 0 := by
  intro he
  rw [v,hfr] at he
  have hn : u z ≠ 0 := by intro hu; rw [hu] at he; norm_num at he
  have hh : (H z + 9) * u z = 0 := by
    linear_combination (hD z hz) + he / 8
  have hh' := (mul_eq_zero.mp hh).resolve_right hn
  obtain ⟨d,hd⟩ := an_real_D hz hz'
  rw [H,hd] at hh'
  have hd0 : d^4 + 9 = 0 := by exact_mod_cast hh'
  have hpos : 0 < d^4 + 9 := by positivity
  exact hpos.ne' hd0

private lemma split_branch
    (h : ∀ z : ℂ, 0 < z.im →
      (v z * (1 + u z) - (1 - 8*u z)) * (v z * (1 - 8*u z) + 8*(1 + u z)) = 0)
    (hD : ∀ z : ℂ, 0 < z.im → H z * u z = (1 + u z) * (1 - 8*u z)) :
    ∀ z : ℂ, 0 < z.im → v z * (1 + u z) = 1 - 8*u z := by
  obtain ⟨w,hw,hw',hfr⟩ := an_fixed
  have hg : ContinuousAt (fun z : ℂ => v z * (1 - 8*u z) + 8*(1 + u z)) w := by
    have hu := (an_u_diff hw).continuousAt
    have hv := (an_v_diff hw).continuousAt
    fun_prop
  have hne := hg.eventually_ne (y := 0) (an_second_factor hD hw hw' hfr)
  have he : (fun z : ℂ => v z * (1 + u z)) =ᶠ[𝓝 w] fun z => 1 - 8*u z := by
    filter_upwards [hne, isOpen_upperHalfPlaneSet.mem_nhds (show w ∈ upperHalfPlaneSet from hw)] with z hn hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp (h z hz)).resolve_right hn)
  have hf : DifferentiableOn ℂ (fun z : ℂ => v z * (1 + u z)) upperHalfPlaneSet := by
    intro z hz
    have hu := an_u_diff hz
    have hv := an_v_diff hz
    apply DifferentiableAt.differentiableWithinAt
    fun_prop
  have hf' : DifferentiableOn ℂ (fun z : ℂ => 1 - 8*u z) upperHalfPlaneSet := by
    intro z hz
    have hu := an_u_diff hz
    apply DifferentiableAt.differentiableWithinAt
    fun_prop
  exact fun _ hz => (hf.analyticOnNhd isOpen_upperHalfPlaneSet).eqOn_of_preconnected_of_eventuallyEq
    (hf'.analyticOnNhd isOpen_upperHalfPlaneSet) (convex_halfSpace_im_gt 0).isPreconnected
    hw he hz
private lemma eta_pair {z : ℂ} (hz : 0 < z.im) :
    a z ≠ 0 ∧ b z ≠ 0 ∧ T z = (a z * b z)^24 := by
  have hn := eta_ne_zero (show z ∈ upperHalfPlaneSet from hz)
  have h₂ := eta_ne_zero (show 2*z ∈ upperHalfPlaneSet from
    (show 0 < (2*z).im by simp [Complex.mul_im]; linarith))
  have hh := eta_ne_zero (show z/2 ∈ upperHalfPlaneSet from
    (show 0 < (z/2).im by simp; positivity))
  unfold a b T
  refine ⟨div_ne_zero hh hn, div_ne_zero (pow_ne_zero 2 hn) (mul_ne_zero hh h₂), ?_⟩
  congr 1
  field_simp

private lemma weber {z : ℂ} (hz : 0 < z.im)
    (hw : (b z ^ 8 - a z ^ 8) * (b z * a z) ^ 8 = 16) :
    k z ≠ 0 ∧ k z ^ 2 - 1 ≠ 0 ∧
    T z * k z ^ 4 = 256 * (1 - k z ^ 2) ∧
    quartic (e z) (k z) = 0 ∧ octic (c z) (k z) = 0 := by
  obtain ⟨ha, hb, ht⟩ := eta_pair hz
  have h : k z ^ 2 = 1 - a z ^ 8 / b z ^ 8 := by
    unfold k
    field_simp
    linear_combination -hw
  have h₁ : k z ^ 2 - 1 ≠ 0 := by
    rw [h, sub_right_comm, sub_self, zero_sub]
    exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 8 ha) (pow_ne_zero 8 hb))
  refine ⟨?_,h₁,?_,?_,?_⟩
  · unfold k
    exact div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  · rw [h, sub_sub_cancel, ht]
    unfold k
    field_simp
    norm_num
  · unfold quartic
    rw [h]
    unfold e k
    field_simp
    ring
  · rw [show octic (c z) (k z) = 16 * (2*k z ^ 2 - 1)^4 +
        c z^4 * k z ^ 2 * (k z ^ 2 - 1) by unfold octic; ring, h]
    unfold c
    field_simp
    linear_combination -(2*a z ^ 8 - b z ^ 8)^4 * hw

private lemma cubic_branch (hC : ∀ z : ℂ, 0 < z.im → 1 / u z - 8 * u z = H z + 7) :
    (∀ z : ℂ, 0 < z.im → H z * u z = (1 + u z) * (1 - 8*u z)) ∧
    ∀ z : ℂ, 0 < z.im → T z * u z * (1 + u z)^3 = (1 - 8*u z)^3 := by
  have hD : ∀ z : ℂ, 0 < z.im → H z * u z = (1 + u z) * (1 - 8*u z) := by
    intro z hz
    have hn : u z ≠ 0 := by
      have h₂ : 0 < (2*z).im := by norm_num [Complex.mul_im]; positivity
      have h₃ : 0 < (3*z).im := by norm_num [Complex.mul_im]; positivity
      have h₆ : 0 < (6*z).im := by norm_num [Complex.mul_im]; positivity
      exact pow_ne_zero _ (div_ne_zero (mul_ne_zero (eta_ne_zero hz)
        (pow_ne_zero _ (eta_ne_zero h₆))) (mul_ne_zero (eta_ne_zero h₂)
          (pow_ne_zero _ (eta_ne_zero h₃))))
    have h := hC z hz
    field_simp at h
    linear_combination -h
  refine ⟨hD,?_⟩
  have both : ∀ z : ℂ, 0 < z.im →
      (v z * (1 + u z) - (1 - 8*u z)) * (v z * (1 - 8*u z) + 8*(1 + u z)) = 0 := by
    intro z hz
    have h6 : 0 < (6*z).im := by norm_num [Complex.mul_im]; positivity
    have hf : 0 < (fr z).im := by
      simpa only [fr, neg_div, one_div, inv_neg] using im_inv_neg_coe_pos ⟨6*z,h6⟩
    have h₂ : H (fr z) * v z = (8 + v z) * (1 - v z) := by
      unfold v
      linear_combination 8 * hD (fr z) hf
    calc
      _ = 81 * u z * v z - ((1 + u z) * (1 - 8*u z)) * ((8 + v z) * (1 - v z)) := by ring
      _ = 0 := by rw [← hD z hz, ← h₂, ← (fr_id hz).1]; ring
  intro z hz
  rw [← (fr_id hz).2, ← mul_pow, split_branch both hD z hz]

private lemma invariant {U W P : ℂ} (hu : U ≠ 0) (hw : W ≠ 0)
    (h : W * U = (1 + U) * (1 - 8*U))
    (hp : P * U * (1 + U)^3 = (1 - 8*U)^3) :
    (W + 27)^4 / W^3 = (P + 64)^2 / P := by
  have hp₁ : 1 + U ≠ 0 := (mul_ne_zero_iff.mp (h ▸ mul_ne_zero hw hu : (1 + U)*(1 - 8*U) ≠ 0)).1
  have hp₂ : 1 - 8 * U ≠ 0 := (mul_ne_zero_iff.mp (h ▸ mul_ne_zero hw hu : (1 + U)*(1 - 8*U) ≠ 0)).2
  have he := (eq_div_iff hu).mpr h
  have hf := (eq_div_iff (mul_ne_zero hu (pow_ne_zero 3 hp₁))).mpr
    (show P * (U*(1+U)^3) = (1 - 8*U)^3 by rw [← mul_assoc]; exact hp)
  rw [he, hf]
  field_simp
  ring

private lemma finishCubic {K P W : ℂ} (hk : K ≠ 0) (hk₁ : K^2 - 1 ≠ 0)
    (hp : P * K ^ 4 = 256 * (1 - K^2)) (hw : W^4 = (P+64)^2/P) :
    cubicOctic W K = 0 := by
  have hn : 1 - K^2 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hk₁))
  unfold cubicOctic
  rw [hw, (eq_div_iff (pow_ne_zero 4 hk)).mpr hp]
  field_simp
  ring

private lemma finishAll (hC : ∀ z : ℂ, 0 < z.im → 1 / u z - 8 * u z = H z + 7)
    (hW : ∀ z : ℂ, 0 < z.im → (b z ^ 8 - a z ^ 8) * (b z * a z) ^ 8 = 16)
    (z : ℂ) (hz : 0 < z.im) :
    T z * u z * (1 + u z) ^ 3 = (1 - 8 * u z) ^ 3 ∧
    T z * k z ^ 4 = 256 * (1 - k z ^ 2) ∧
    d z ^ 4 = (T z + 64) ^ 2 / T z ∧
    quartic (e z) (k z) = 0 ∧ octic (c z) (k z) = 0 ∧ cubicOctic (d z) (k z) = 0 ∧
    (∀ w : ℂ, cubicOctic w (k z) = 0 ↔ w ^ 4 = d z ^ 4) ∧
    (∀ w : ℂ, octic w (k z) = 0 ↔ w ^ 4 = c z ^ 4) := by
  obtain ⟨hq, ht⟩ := cubic_branch hC
  obtain ⟨hk,hk₁,hk₄,he,ho⟩ := weber hz (hW z hz)
  have hw : H z ≠ 0 := by
    intro h
    have h1 := (fr_id hz).1
    rw [h] at h1
    norm_num at h1
  have hu : u z ≠ 0 := by
    intro h
    have h1 := hq z hz
    rw [h] at h1
    norm_num at h1
  have hi : d z ^ 4 = (T z + 64) ^ 2 / T z := by
    rw [← invariant hu hw (hq z hz) (ht z hz), d, div_pow]
    unfold H
    ring
  have hd := finishCubic hk hk₁ hk₄ hi
  refine ⟨ht z hz, hk₄, hi, he, ho, hd, ?_, ?_⟩
  · intro w
    constructor
    · intro heq
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 4 hk) hk₁)
      unfold cubicOctic at heq hd
      linear_combination heq - hd
    · intro heq
      unfold cubicOctic at hd ⊢
      rwa [heq]
  · intro w
    constructor
    · intro heq
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hk) hk₁)
      unfold octic at heq ho
      linear_combination heq - ho
    · intro heq
      unfold octic at ho ⊢
      rwa [heq]

private lemma invert (C E t : ℂ) (h : E^4 = -(C^4)) (ht : t ≠ 0) :
    cubicOctic E t = t ^ 8 * octic C t⁻¹ := by
  unfold cubicOctic octic
  rw [h]
  field_simp
  ring

private lemma change (C E r t : ℂ) (he : E^4 = -(C^4)) (h : (t^2-1)*r^2 = t^2) :
    octic C t = (t^2-1)^4 * quartic E r * quartic E (-r) := by
  have hp : (t^2-1) * (r^2+1) = 2*t^2-1 := by linear_combination h
  have hm : (t^2-1) * (r^2-1) = 1 := by linear_combination h
  symm
  calc
    _ = 16 * ((t^2-1) * (r^2+1))^4 -
        E^4 * ((t^2-1)*r^2) * (t^2-1) * ((t^2-1)*(r^2-1))^2 := by
          unfold quartic
          ring
    _ = _ := by rw [hp, hm, h, he]; unfold octic; ring

end
end OMA.S_mo_482157

open OMA.S_mo_482157

theorem OMA.solution : type_of% @OMA.S_mo_482157.main := by
  intro hC hW
  exact ⟨finishAll hC hW, invert, change⟩
