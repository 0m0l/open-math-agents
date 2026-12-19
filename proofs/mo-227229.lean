import OMAStatements.S_mo_227229

open OMA.S_mo_227229
open Filter Set
open scoped Topology

namespace OMA.P_mo_227229

lemma oscillation (u v f g p : ℝ → ℝ) (k δ a : ℝ) (hk : 0 < k)
    (hu : ∀ r > 0, DifferentiableAt ℝ u r ∧ HasDerivAt (deriv u) (v r * u r) r)
    (hg : Tendsto g atTop atTop)
    (hfg : ∀ᶠ r in atTop, 0 ≤ f r ∧
      HasDerivAt g (f r) r ∧ HasDerivAt f (p r) r ∧
      |p r| ≤ k * f r / 4 ∧ f r ≤ a * (v r + k^2) ∧ a * (v r + k^2) ≤ 4 * f r)
    (hlim : Tendsto (fun r => u r - Real.sin (k*r+δ)) atTop (𝓝 0)) : False := by
  let s := fun r : ℝ => Real.sin (k*r+δ)
  let c := fun r : ℝ => Real.cos (k*r+δ)
  let F := fun r : ℝ => a * (deriv u r * s r - k * u r * c r) +
    f r * s r * c r / (2*k) - g r / 4
  have herr : ∀ᶠ r in atTop, |u r - s r| < 1/32 := by
    have h := hlim.eventually (Ioo_mem_nhds (show -(1/32:ℝ) < 0 by norm_num)
      (show (0:ℝ) < 1/32 by norm_num))
    filter_upwards [h] with r hr
    exact abs_lt.mpr hr
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hfg.and (herr.and (eventually_ge_atTop (1:ℝ))))
  have hd : ∀ r ∈ Ici R, ∃ z, HasDerivAt F z r ∧ 0 ≤ z := by
    intro r hr
    obtain ⟨⟨hf, hg', hf', hp, hq, hq'⟩, he, hr1⟩ := hR r hr
    have harg : HasDerivAt (fun x : ℝ => k*x+δ) k r := by
      simpa using ((hasDerivAt_id r).const_mul k).add_const δ
    have hs : HasDerivAt s (k*c r) r := by
      convert harg.sin using 1 <;> first | rfl | ring
    have hc : HasDerivAt c (-k*s r) r := by
      convert harg.cos using 1 <;> first | rfl | ring
    obtain ⟨hud, hu'⟩ := hu r (by linarith)
    have hw : HasDerivAt (fun x => a * (deriv u x * s x - k * u x * c x))
        (a*(v r+k^2)*u r*s r) r := by
      convert ((hu'.mul hs).sub ((hud.hasDerivAt.const_mul k).mul hc)).const_mul a using 1 <;> first | rfl | ring | (simp only [Pi.mul_apply, Pi.sub_apply, id_eq]; ring)
    have hc' : HasDerivAt (fun x => f x * s x * c x / (2*k))
        (p r*s r*c r/(2*k) + f r*(c r^2-s r^2)/2) r := by
      convert ((hf'.mul hs).mul hc).div_const (2*k) using 1 <;> first
      | rfl
      | (change p r*s r*c r/(2*k) + f r*(c r^2-s r^2)/2 =
          ((p r*s r+f r*(k*c r))*c r+f r*s r*(-k*s r))/(2*k)
         field_simp
         ring)
    have habs : |s r| ≤ 1 := Real.abs_sin_le_one _
    have habc : |c r| ≤ 1 := Real.abs_cos_le_one _
    have hsc : s r^2+c r^2=1 := Real.sin_sq_add_cos_sq _
    have herror : |(u r-s r)*s r| ≤ 1/32 := by
      rw [abs_mul]
      nlinarith [mul_nonneg (abs_nonneg (u r-s r)) (sub_nonneg.mpr habs)]
    have hpc : |p r*s r*c r| ≤ k*f r/4 := by
      rw [abs_mul, abs_mul]
      calc
        |p r| * |s r| * |c r| ≤ |p r| * 1 * 1 := by gcongr
        _ ≤ _ := by simpa using hp
    have hq0 : 0 ≤ a*(v r+k^2) := hf.trans hq
    have hW : f r*s r^2 - f r/8 ≤ a*(v r+k^2)*u r*s r := by
      have h1 := mul_le_mul_of_nonneg_right hq (sq_nonneg (s r))
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mp herror).1 hq0
      nlinarith
    have hC : -(f r/8) ≤ p r*s r*c r/(2*k) := by
      apply (le_div_iff₀ (by positivity)).2
      linarith [(abs_le.mp hpc).1]
    refine ⟨_, hw.add hc' |>.sub (hg'.div_const 4), ?_⟩
    nlinarith
  have hm : MonotoneOn F (Ici R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici R)
    · exact fun r hr => (hd r hr).choose_spec.1.continuousAt.continuousWithinAt
    · intro r hr
      exact (hd r (interior_subset hr)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨z,hz,hz'⟩ := hd r (interior_subset hr)
      simpa [hz.deriv] using hz'
  let x := fun n : ℕ => ((n:ℝ)*Real.pi-δ)/k
  have hx : Tendsto x atTop atTop := by
    unfold x
    exact (tendsto_div_const_atTop_of_pos hk).mpr
      (tendsto_atTop_add_const_right _ (-δ) ((tendsto_mul_const_atTop_of_pos Real.pi_pos).mpr tendsto_natCast_atTop_atTop))
  have hbig := (hg.comp hx).eventually (eventually_ge_atTop (8 + 8*|a*k| + 4*|F R|))
  have hsmall := hx.eventually (eventually_ge_atTop R)
  have hE := hx.eventually herr
  obtain ⟨n, hn, hnR, hnE⟩ := (hbig.and (hsmall.and hE)).exists
  have hzero : s (x n) = 0 := by
    unfold s x
    rw [show k*(((n:ℝ)*Real.pi-δ)/k)+δ = (n:ℝ)*Real.pi by field_simp; ring]
    exact Real.sin_nat_mul_pi n
  have hu1 : |u (x n)| ≤ 1 := by rw [hzero, sub_zero] at hnE; linarith
  have hterm : |a*k*u (x n)*c (x n)| ≤ |a*k| := by
    rw [abs_mul, abs_mul]
    have hc1 : |c (x n)| ≤ 1 := Real.abs_cos_le_one _
    have h1 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg (a*k))
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (c (x n)))
    have h3 := mul_le_mul_of_nonneg_left hc1 (abs_nonneg (a*k))
    nlinarith
  have hmon := hm (show R ∈ Ici R by simp) (show x n ∈ Ici R from hnR) hnR
  change F R ≤ a * (deriv u (x n) * s (x n) - k * u (x n) * c (x n)) +
    f (x n) * s (x n) * c (x n) / (2*k) - g (x n) / 4 at hmon
  rw [hzero] at hmon
  simp only [mul_zero, zero_mul, zero_div, add_zero] at hmon
  change 8 + 8*|a*k| + 4*|F R| ≤ g (x n) at hn
  nlinarith [(abs_le.mp hterm).1, neg_abs_le (F R), abs_nonneg (a*k)]

noncomputable def Z (r : ℝ) := 1 - Real.exp (-r) + 2 / (1 + Real.log (r+1))
noncomputable def L (r : ℝ) := 1 + Real.log (r+1)
noncomputable def f (r : ℝ) := 1 / ((r+1)*L r)
noncomputable def g (r : ℝ) := Real.log (L r)

lemma Lpos {r : ℝ} (hr : 0 ≤ r) : 0 < L r := by
  unfold L
  linarith [Real.log_nonneg (show 1 ≤ r+1 by linarith)]

lemma Vform {r : ℝ} (hr : 0 < r) : screenedPotential Z 1 r = -2/(r*L r) := by
  unfold screenedPotential Z L
  rw [div_one]
  have := Lpos hr.le
  unfold L at this
  field_simp
  <;> ring

end OMA.P_mo_227229

open OMA.P_mo_227229

theorem OMA.solution : type_of% @OMA.S_mo_227229.main := by
  have hL : Tendsto L atTop atTop := by
    unfold L
    exact tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_id))
  have hZsmooth : ContDiffOn ℝ (⊤ : ℕ∞) Z (Ioi 0) := by
    intro r hr
    have hn : r+1 ≠ 0 := by have : 0 < r := hr; linarith
    have hl : 1 + Real.log (r+1) ≠ 0 := ne_of_gt (Lpos (le_of_lt hr))
    unfold Z
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.log (x+1)) r :=
      (Real.contDiffAt_log.mpr hn).comp r (contDiffAt_id.add contDiffAt_const)
    exact (contDiffAt_const.sub (Real.contDiff_exp.contDiffAt.comp r contDiffAt_id.neg) |>.add
      (contDiffAt_const.div (contDiffAt_const.add hlog) hl)).contDiffWithinAt
  refine ⟨Z, hZsmooth, ?_, ?_, ?_, ?_⟩
  · have hlog : ContinuousAt (fun x : ℝ => Real.log (x+1)) 0 := by
      have h1 : ContinuousAt (fun x : ℝ => x+1) 0 := by fun_prop
      exact ContinuousAt.comp' (f := fun x : ℝ => x+1) (x := 0)
        (Real.continuousAt_log (by norm_num)) h1
    have hc : ContinuousAt Z 0 := by
      unfold Z
      exact (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp continuousAt_id.neg)).add
        (continuousAt_const.div (continuousAt_const.add hlog) (by norm_num))
    have hz : Z 0 = 2 := by norm_num [Z]
    rw [← hz]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hi : Tendsto (fun r => 2 / L r) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hL).const_mul (2:ℝ)
    change Tendsto (fun r : ℝ => 1 - Real.exp (-r) + 2 / L r) atTop (𝓝 1)
    simpa using (tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero).add hi
  · intro d hd r hr
    have hl : 0 < L r := Lpos hr.le
    have hlog := Real.log_le_sub_one_of_pos (show 0 < r+1 by linarith)
    have hexp := Real.add_one_le_exp r
    have he : Real.exp (-r) ≤ 2 / L r := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply (div_le_div_iff₀ (Real.exp_pos r) hl).2
      unfold L
      linarith
    have hz : 1 ≤ Z r := by unfold Z L at *; linarith
    unfold screenedPotential
    have h1 : -Z r / r + 1/r ≤ 0 := by
      rw [← add_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    have h2 : 0 < Real.exp (-r/d)/r := div_pos (Real.exp_pos _) hr
    linarith
  · intro u hu k hk δ hlim
    let v := fun r => screenedPotential Z 1 r - 1
    have hv : Tendsto (fun r => v r + k^2) atTop (𝓝 (k^2-1)) := by
      have hi : Tendsto (fun r : ℝ => r * L r) atTop atTop := by
        apply tendsto_atTop_mono' _ _ tendsto_id
        filter_upwards [eventually_ge_atTop (0:ℝ), hL.eventually (eventually_ge_atTop 1)] with r hr hl
        change r ≤ r * L r
        simpa using mul_le_mul_of_nonneg_left hl hr
      have hzero : Tendsto (fun r : ℝ => -2 / (r*L r)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hi).const_mul (-2:ℝ)
      have heq : (fun r => v r + k^2) =ᶠ[atTop] (fun r => -2/(r*L r)-1+k^2) := by
        filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
        simp [v,Vform (show 0 < r by linarith)]
      apply Tendsto.congr' heq.symm
      simpa only [zero_sub, neg_add_eq_sub] using (hzero.sub_const 1).add_const (k^2)
    by_cases hkk : k = 1
    · subst k
      let p := fun r : ℝ => -(L r+1)/((r+1)^2*(L r)^2)
      apply oscillation u v f g p 1 δ (-1) (by norm_num) hu (Real.tendsto_log_atTop.comp hL) _ hlim
      filter_upwards [eventually_ge_atTop (7:ℝ)] with r hr
      have hr1 : 0 < r+1 := by linarith
      have hl : 0 < L r := Lpos (by linarith)
      have hL1 : 1 ≤ L r := by unfold L; linarith [Real.log_nonneg (show 1 ≤ r+1 by linarith)]
      have hld : HasDerivAt L (1/(r+1)) r := by
        unfold L
        convert (((hasDerivAt_id r).add_const 1).log hr1.ne').const_add 1 using 1 <;> try rfl <;> simp [id]
      have hgd : HasDerivAt g (f r) r := by
        unfold g f
        convert hld.log hl.ne' using 1 <;> field_simp
      have hfd : HasDerivAt f (p r) r := by
        unfold f p
        convert (hasDerivAt_const r (1:ℝ)).div (((hasDerivAt_id r).add_const 1).mul hld)
          (mul_ne_zero hr1.ne' hl.ne') using 1 <;> first
        | rfl
        | (change -(L r+1)/((r+1)^2*L r^2) =
            (0*((r+1)*L r)-1*(1*L r+(r+1)*(1/(r+1))))/((r+1)*L r)^2
           field_simp
           ring)
      refine ⟨by unfold f; positivity, hgd, hfd, ?_, ?_, ?_⟩
      · unfold p f
        rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < L r+1),
          abs_of_pos (by positivity : 0 < (r+1)^2*L r^2)]
        apply (div_le_iff₀ (by positivity)).2
        field_simp
        nlinarith [mul_nonneg (show 0 ≤ r-7 by linarith) (show 0 ≤ L r-1 by linarith)]
      · simp only [v,Vform (show 0 < r by linarith), one_pow]
        unfold f
        field_simp
        nlinarith
      · simp only [v,Vform (show 0 < r by linarith), one_pow]
        unfold f
        field_simp
        nlinarith
    · let a := 2/(k^2-1)
      have ha : k^2-1 ≠ 0 := by intro h; apply hkk; nlinarith
      have ht : Tendsto (fun r => a*(v r+k^2)) atTop (𝓝 2) := by
        convert hv.const_mul a using 1
        dsimp [a]
        field_simp
      apply oscillation u v (fun _ => 1) id (fun _ => 0) k δ a hk hu tendsto_id _ hlim
      filter_upwards [ht.eventually (Ioo_mem_nhds (show (1:ℝ)<2 by norm_num)
        (show (2:ℝ)<4 by norm_num))] with r hr
      exact ⟨zero_le_one, hasDerivAt_id r, hasDerivAt_const r 1, by simp; positivity, hr.1.le, by simpa using hr.2.le⟩
