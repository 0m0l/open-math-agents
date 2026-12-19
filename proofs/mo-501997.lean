import OMAStatements.S_mo_501997

open Set Real Filter Function
open scoped Topology ContDiff

namespace OMA.S_mo_501997

section

/- If j is the positive radial Jacobi function, a scalar supersolution u
with vanishing initial jet is nonnegative. First differentiate
u′j−uj′, then use this Wronskian to control the quotient u/j. -/
theorem deriv_at {f : Curve} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt

theorem deriv_two {f : Curve} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  deriv_at (contDiff_infty_iff_deriv.mp hf).2 t

variable {j k u v : Curve} {c r : ℝ}

theorem Ray.wronskian (hj : Ray j k c r) (hu : ContDiff ℝ ∞ u) (hu₀ : u 0 = 0)
    (hb : ∀ t ∈ Ioc (0:ℝ) r, 0 ≤ deriv (deriv u) t + k t * u t)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) r) :
    0 ≤ deriv u t * j t - u t * deriv j t := by
  let W (x : ℝ) := deriv u x*j x-u x*deriv j x
  let D (x : ℝ) := deriv (deriv u) x*j x-u x*deriv (deriv j) x
  have hd (x : ℝ) : HasDerivAt W (D x) x := by
    have h := ((deriv_two hu x).mul (deriv_at hj.1 x)).sub
      ((deriv_at hu x).mul (deriv_two hj.1 x))
    convert h using 1
    all_goals first | rfl | unfold D; ring
  have hm : MonotoneOn W (Icc 0 r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have hx' := Ioo_subset_Ioc_self hx
    obtain ⟨hp,_,he⟩ := hj.2.2.2 x hx'
    unfold D
    rw [he]
    linarith [mul_nonneg (hb x hx') hp.le]
  have h₀ : W 0 = 0 := by simp [W,hu₀,hj.2.1]
  exact h₀.ge.trans (hm (left_mem_Icc.mpr (ht.1.le.trans ht.2))
    (Ioc_subset_Icc_self ht) ht.1.le)

end

section

variable {j k u v : Curve} {c r L : ℝ}

theorem Ray.compare (hj : Ray j k c r) (hu : ContDiff ℝ ∞ u) (hu₀ : u 0 = 0)
    (hu₁ : deriv u 0 = 0)
    (hb : ∀ t ∈ Ioc (0:ℝ) r, 0 ≤ deriv (deriv u) t + k t * u t)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) r) : 0 ≤ u t := by
  have hD (x : ℝ) (hx : x ∈ Ioc 0 r) :=
    (deriv_at hu x).div (deriv_at hj.1 x) (hj.2.2.2 x hx).1.ne'
  have hm : MonotoneOn (u/j) (Ioc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(hD x hx').deriv]
    exact div_nonneg (hj.wronskian hu hu₀ hb hx') (sq_nonneg _)
  have hj' : Tendsto (fun x => x⁻¹*j x) (𝓝[>] 0) (𝓝 1) := by
    simpa [hj.2.1,hj.2.2.1] using (deriv_at hj.1 0).tendsto_slope_zero_right
  have hu' : Tendsto (fun x => x⁻¹*u x) (𝓝[>] 0) (𝓝 0) := by
    simpa [hu₀,hu₁] using (deriv_at hu 0).tendsto_slope_zero_right
  have hr : Tendsto (u/j) (𝓝[>] 0) (𝓝 0) := by
    have h := hu'.div hj' one_ne_zero
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_div_mul_left _ _ (inv_ne_zero (ne_of_gt hx))
  have h₀ : 0 ≤ (u/j) t := by
    apply le_of_tendsto hr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.1)]
      with x hx hx'
    exact hm ⟨hx,(le_of_lt hx').trans ht.2⟩ ht (le_of_lt hx')
  simpa using (le_div_iff₀ (hj.2.2.2 t ht).1).mp h₀

end

section

/- The barriers t + c G t³/6 and B t⁴ compare, respectively, a Jacobi
function with the flat profile and two Jacobi functions with each other.
Here G = (1−cr²/6)⁻¹ and B = L G / (12−cr²). -/
variable {j k u v : Curve} {c r L : ℝ}

noncomputable def cubic (c r : ℝ) (j : Curve) (x : ℝ) :=
  x + c * gain c r / 6 * x^3 - j x

noncomputable def quartic (B : ℝ) (j u : Curve) (x : ℝ) := B*x^4 + j x - u x

theorem cubic_first (hj : Ray j k c r) (x : ℝ) :
    deriv (cubic c r j) x = 1+c*gain c r/2*x^2 - deriv j x := by
  have h := ((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 3).const_mul
    (c*gain c r/6))).sub (deriv_at hj.1 x)
  exact h.deriv.trans (by ring)

theorem cubic_second (hj : Ray j k c r) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) r) :
    deriv (deriv (cubic c r j)) t = c*gain c r*t + k t * j t := by
  rw [funext (cubic_first hj)]
  have h := ((((hasDerivAt_id' t).pow 2).const_mul (c*gain c r/2)).const_add 1).sub
    (deriv_two hj.1 t)
  exact h.deriv.trans (by rw [(hj.2.2.2 t ht).2.2]; ring)

theorem quartic_first (hj : Ray j k c r) (hu : Ray u v c r) (B x : ℝ) :
    deriv (quartic B j u) x = 4*B*x^3 + deriv j x - deriv u x := by
  have h := ((((hasDerivAt_id' x).pow 4).const_mul B).add (deriv_at hj.1 x)).sub
    (deriv_at hu.1 x)
  exact h.deriv.trans (by ring)

theorem quartic_second (hj : Ray j k c r) (hu : Ray u v c r) (B : ℝ)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) r) :
    deriv (deriv (quartic B j u)) t = 12*B*t^2 - k t*j t + v t*u t := by
  rw [funext (quartic_first hj hu B)]
  have h := ((((hasDerivAt_id' t).pow 3).const_mul (4*B)).add (deriv_two hj.1 t)).sub
    (deriv_two hu.1 t)
  exact h.deriv.trans (by rw [(hj.2.2.2 t ht).2.2,(hu.2.2.2 t ht).2.2]; ring)

end

section

variable {j k u v : Curve} {c r L : ℝ}

theorem gain_pos (ha : c*r^2 < 6) : 0 < gain c r :=
  inv_pos.mpr (by linarith)

theorem cubic_le (hc : 0 ≤ c) (ha : c*r^2 < 6) {x : ℝ} (hx : x ∈ Ioc 0 r) :
    x + c*gain c r/6*x^3 ≤ gain c r * x := by
  have h₁ : gain c r*(1-c*r^2/6) = 1 := inv_mul_cancel₀ (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 2)
    (mul_nonneg (mul_nonneg hc (gain_pos ha).le) hx.1.le)
  linarith [congrArg (fun a => a*x) h₁]

theorem Ray.bound (hj : Ray j k c r) (hc : 0 ≤ c) (ha : c*r^2 < 6)
    {t : ℝ} (ht : t ∈ Ioc 0 r) : j t ≤ gain c r * t := by
  have hu : ContDiff ℝ ∞ (cubic c r j) := by
    exact (contDiff_id.add (contDiff_const.mul (contDiff_id.pow 3))).sub hj.1
  have hb : ∀ x ∈ Ioc 0 r, 0 ≤ deriv (deriv (cubic c r j)) x + k x * cubic c r j x := by
    intro x hx
    rw [cubic_second hj hx,cubic]
    have h₀ : 0 ≤ x+c*gain c r/6*x^3 := by have := hx.1; have := gain_pos ha; positivity
    have h₁ := mul_le_mul_of_nonneg_right (hj.2.2.2 x hx).2.1 h₀
    have h₂ := mul_le_mul_of_nonneg_left (cubic_le hc ha hx) hc
    linarith
  have h := hj.compare hu (by simp [cubic,hj.2.1]) (by rw [cubic_first hj,hj.2.2.1]; ring)
    hb ht
  exact (sub_nonneg.mp h).trans (cubic_le hc ha ht)

noncomputable def coeff (c r L : ℝ) := L * gain c r / (12-c*r^2)

theorem coeff_nonneg (ha : c*r^2 < 6) (hL : 0 ≤ L) : 0 ≤ coeff c r L :=
  div_nonneg (mul_nonneg hL (gain_pos ha).le) (by linarith)

end

section

variable {j k u v : Curve} {c r L : ℝ}

theorem Ray.deviation (hj : Ray j k c r) (hu : Ray u v c r)
    (hc : 0 ≤ c) (ha : c*r^2 < 6) (hL : 0 ≤ L)
    (hk : ∀ x ∈ Ioc 0 r, k x - v x ≤ L*x) {t : ℝ} (ht : t ∈ Ioc 0 r) :
    u t - j t ≤ coeff c r L * t^4 := by
  let B := coeff c r L
  have hB : 0 ≤ B := coeff_nonneg ha hL
  have he : B * (12-c*r^2) = L * gain c r := div_mul_cancel₀ _ (by linarith)
  have hs : ContDiff ℝ ∞ (quartic B j u) :=
    ((contDiff_const.mul (contDiff_id.pow 4)).add hj.1).sub hu.1
  have hb (x : ℝ) (hx : x ∈ Ioc 0 r) :
      0 ≤ deriv (deriv (quartic B j u)) x + k x * quartic B j u x := by
    rw [quartic_second hj hu B hx,quartic]
    have h₁ : 12-c*r^2 ≤ 12 + k x*x^2 := by
      have h₀ := mul_le_mul_of_nonneg_right (hj.2.2.2 x hx).2.1 (sq_nonneg x)
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 2) hc]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hB (sq_nonneg x))
    have h₃ := (mul_le_mul_of_nonneg_right (hk x hx) (hu.2.2.2 x hx).1.le).trans
      (mul_le_mul_of_nonneg_left (hu.bound hc ha hx) (mul_nonneg hL hx.1.le))
    linarith only [h₂,h₃,congrArg (fun b => b*x^2) he]
  have h := hj.compare hs (by simp [quartic,hj.2.1,hu.2.1])
    (by rw [quartic_first hj hu,hj.2.2.1,hu.2.2.1]; ring) hb ht
  unfold quartic at h
  change u t - j t ≤ B * t^4
  linarith

theorem ray_compare (j k u v : Curve) (c r L : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (ha : c*r^2 < 6) (hL : 0 ≤ L) (hj : Ray j k c r) (hu : Ray u v c r)
    (hk : ∀ t ∈ Ioc (0:ℝ) r, |k t - v t| ≤ L*t) :
    (∀ t ∈ Ioc (0:ℝ) r, j t ≤ gain c r*t) ∧
    |(j r / r)^2 - (u r / r)^2| ≤
      2 * L * (gain c r)^2 * r^3 / (12-c*r^2) := by
  refine ⟨fun _ ht => hj.bound hc ha ht,?_⟩
  have ht : r ∈ Ioc (0:ℝ) r := ⟨hr,le_rfl⟩
  have hd : |j r-u r| ≤ coeff c r L * r^4 := by
    rw [abs_le]
    constructor
    · linarith [hj.deviation hu hc ha hL (fun x hx => (abs_le.mp (hk x hx)).2) ht]
    · exact hu.deviation hj hc ha hL (fun x hx => by linarith [(abs_le.mp (hk x hx)).1]) ht
  have hsum : 0 ≤ j r+u r := add_nonneg (hj.2.2.2 r ht).1.le (hu.2.2.2 r ht).1.le
  have hplus : j r+u r ≤ 2*gain c r*r := by linarith [hj.bound hc ha ht,hu.bound hc ha ht]
  rw [div_pow,div_pow,← sub_div,sq_sub_sq,abs_div,abs_of_pos (pow_pos hr 2),abs_mul,
    abs_of_nonneg hsum]
  calc
    _ ≤ ((2*gain c r*r) * (coeff c r L * r^4)) / r^2 :=
      div_le_div_of_nonneg_right (mul_le_mul hplus hd (abs_nonneg _) (hsum.trans hplus))
        (sq_nonneg _)
    _ = _ := by
      have hn : 12-c*r^2 ≠ 0 := by linarith
      unfold coeff
      field_simp

end

section

/- Insert a compactly supported bump equal to one near the prescribed
parallel. The amplitude only needs bounds for the bump and its second
radial derivative on a fixed compact annulus. -/
abbrev Annulus (r : ℝ) := Icc (r/2) (3*r/2)

theorem localized {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ g : Curve, ContDiff ℝ ∞ g ∧ (∀ t, |g t| ≤ 1) ∧
      (∀ t, t ∉ Annulus r → g =ᶠ[𝓝 t] fun _ => 0) ∧ (g =ᶠ[𝓝 r] fun _ => 1) ∧
      ∀ t, t ≤ r/2 ∨ π-r/2 ≤ t → g t = 0 := by
  let g : ContDiffBump r := ⟨r/8,r/4,by linarith [hr.1],by linarith [hr.1]⟩
  have h₀ (t : ℝ) (ht : r/4 ≤ |t-r|) : g t = 0 :=
    g.zero_of_le_dist (by rw [Real.dist_eq]; exact ht)
  refine ⟨g,g.contDiff,fun t => by rw [abs_of_nonneg g.nonneg]; exact g.le_one,?_,?_,?_⟩
  · intro t ht
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (show t ∈ (Annulus r)ᶜ from ht)] with u hu
    apply h₀
    by_contra! h
    rw [abs_lt] at h
    exact hu ⟨by linarith [hr.1],by linarith [hr.1]⟩
  · filter_upwards [Metric.closedBall_mem_nhds r g.rIn_pos] with u hu
    exact g.one_of_mem_closedBall hu
  · intro t ht
    apply h₀
    rcases ht with ht|ht
    · linarith [neg_le_abs (t-r),hr.1]
    · linarith [le_abs_self (t-r),hr.2,pi_gt_three]

theorem annulus_subset {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : Annulus r ⊆ Ioo 0 π :=
  fun _ ht => ⟨by linarith [hr.1,ht.1],by linarith [hr.2,ht.2,pi_gt_three]⟩

theorem choose_amplitude {r ε : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (he : 0 < ε)
    {g : Curve} (hg : ContDiff ℝ ∞ g) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Annulus r, d*(1+|deriv (deriv g) t|) ≤ ε*sin t/4 := by
  let b (t : ℝ) := ε*sin t/4 / (1+|deriv (deriv g) t|)
  have hc : Continuous b :=
    (((continuous_const.mul continuous_sin).div_const _).div
      (continuous_const.add (continuous_iff_continuousAt.mpr fun x =>
        (deriv_two (contDiff_infty_iff_deriv.mp hg).2 x).continuousAt).abs) (fun _ => by positivity))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Annulus r).Nonempty from ⟨r,by constructor <;> linarith [hr.1]⟩) hc.continuousOn
  have hs := sin_pos_of_pos_of_lt_pi (annulus_subset hr ht).1 (annulus_subset hr ht).2
  exact ⟨b t,by unfold b; positivity,fun u hu => (le_div_iff₀ (by positivity)).mp (hm hu)⟩

end

section

noncomputable def perturb (g f : Curve) (d : ℝ) (t θ : ℝ) :=
  sin t + d * f θ * g t

theorem perturb_smooth {g f : Curve} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (d : ℝ) :
    ContDiff ℝ ∞ (uncurry (perturb g f d)) :=
  (contDiff_sin.comp contDiff_fst).add
    ((contDiff_const.mul (hf.comp contDiff_snd)).mul (hg.comp contDiff_fst))

theorem perturb_K {g : Curve} (hg : ContDiff ℝ ∞ g) (f : Curve) (d t θ : ℝ) :
    K (perturb g f d) t θ =
      (sin t - d*f θ*deriv (deriv g) t) / (sin t + d*f θ*g t) := by
  have hh (r : ℝ) : deriv (fun r => perturb g f d r θ) r = cos r + d*f θ*deriv g r :=
    ((hasDerivAt_sin r).add ((deriv_at hg r).const_mul (d*f θ))).deriv
  rw [K,funext hh]
  have hd : deriv (fun r => cos r + d*f θ*deriv g r) t =
      -sin t + d*f θ*deriv (deriv g) t :=
    ((hasDerivAt_cos t).add ((deriv_two hg t).const_mul (d*f θ))).deriv
  rw [hd]
  unfold perturb
  ring

theorem constant_second {g : Curve} {x a : ℝ} (hg : g =ᶠ[𝓝 x] fun _ => a) :
    deriv (deriv g) x = 0 := by
  simp [hg.deriv.deriv_eq]

theorem pinched_algebra {s d ε v w z : ℝ} (hs : 0 < s) (hd : 0 < d)
    (he : ε ∈ Ioo (0:ℝ) 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (hb : d*(1+|z|) ≤ ε*s/4) :
    0 < s+d*v*w ∧ |(s-d*v*z)/(s+d*v*w)-1| ≤ ε := by
  have h₀ : d ≤ ε*s/4 := by nlinarith [abs_nonneg z]
  have h₁ : |d*v| ≤ d := by
    rw [abs_mul,abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le hv
  have h₂ : |d*v*w| ≤ d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans h₁
  have h₃ : s/2 < s+d*v*w := by nlinarith [(abs_le.mp h₂).1,he.2]
  have hp : 0 < s+d*v*w := by linarith
  refine ⟨hp,?_⟩
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h₄ : |d*v*z| ≤ d*|z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [(abs_le.mp h₂).1,(abs_le.mp h₂).2,
    (abs_le.mp h₄).1,(abs_le.mp h₄).2,he.1]

end

section

theorem profiles (r ε : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (he : ε ∈ Ioo (0:ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ f : Curve, ContDiff ℝ ∞ f →
      Periodic f (2*π) → (∀ θ, |f θ| ≤ 1) →
      ∃ J : Polar, Pinched J ε ∧ (∀ θ, J r θ = sin r + d * f θ) ∧
        ∀ θ, K J r θ = sin r / (sin r + d * f θ) := by
  obtain ⟨g,hg,hgb,hoff,hon,hend⟩ := localized hr
  obtain ⟨d,hd,hd'⟩ := choose_amplitude hr he.1 hg
  refine ⟨d,hd,?_⟩
  intro f hf hp hb
  refine ⟨perturb g f d,⟨perturb_smooth hg hf _,?_,?_,?_⟩,?_,?_⟩
  · intro t θ
    simp only [perturb,hp θ]
  · exact ⟨r/2,by linarith [hr.1],fun t θ ht => by simp [perturb,hend t ht]⟩
  · intro t ht θ
    have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    rw [perturb_K hg]
    by_cases hx : t ∈ Annulus r
    · exact pinched_algebra hs hd he (hb θ) (hgb t) (hd' t hx)
    · have hg₀ := hoff t hx
      simp [perturb,hg₀.eq_of_nhds,constant_second hg₀,hs,hs.ne',he.1.le]
  · intro θ
    simp [perturb,hon.eq_of_nhds]
  · intro θ
    rw [perturb_K hg,constant_second hon,hon.eq_of_nhds]
    ring

noncomputable def harmonic (n : ℕ) (θ : ℝ) := sin (n * θ)

theorem harmonic_periodic (n : ℕ) : Periodic (harmonic n) (2*π) := by
  intro θ
  rw [harmonic,mul_add,sin_add_nat_mul_two_pi]
  rfl

theorem harmonic_deriv (n : ℕ) : HasDerivAt (harmonic n) (n:ℝ) 0 := by
  unfold harmonic
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (n:ℝ)).sin)

end

section

theorem high_derivative (r ε M : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (he : ε ∈ Ioo (0:ℝ) 1) :
    ∃ J : Polar, Pinched J ε ∧ (∃ t ∈ Ioo (0:ℝ) π, ∃ θ, K J t θ ≠ 1) ∧
      M < deriv (coefficient J r) 0 := by
  obtain ⟨d,hd,hf⟩ := profiles r ε hr he
  have hrs : r ∈ Ioo (0:ℝ) π := ⟨hr.1,by linarith [hr.2,pi_gt_three]⟩
  have hs := sin_pos_of_pos_of_lt_pi hrs.1 hrs.2
  let C := 2*sin r*d/r^2
  have hc : 0 < C := by have := hr.1; unfold C; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (M/C))
  have hn₀ : (0:ℝ) < n := (le_max_left _ _).trans_lt hn
  obtain ⟨J,hJ,hval,hK⟩ := hf (harmonic n)
    (contDiff_sin.comp (contDiff_const.mul contDiff_id))
    (harmonic_periodic n) (fun _ => abs_sin_le_one _)
  refine ⟨J,hJ,⟨r,hrs,π/2/n,?_⟩,?_⟩
  · rw [hK,harmonic,mul_div_cancel₀ _ hn₀.ne',sin_pi_div_two,mul_one]
    exact (div_lt_one (by positivity)).mpr (by linarith) |>.ne
  · have hD := ((((harmonic_deriv n).const_mul d).const_add (sin r)).div_const r).pow 2
    have hEq : coefficient J r = fun θ => ((sin r + d*harmonic n θ)/r)^2 := by
      funext θ
      rw [coefficient,hval]
    rw [hEq]
    have heq : deriv (fun θ => ((sin r + d*harmonic n θ)/r)^2) 0 = n*C := by
      exact hD.deriv.trans (by simp [harmonic,C]; ring)
    rw [heq]
    exact (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hn)

end

section

/- Apply the two-ray estimate after bounding the angular oscillation of
curvature along the full arc by the curvature gradient hypothesis. -/
theorem angular_bound (J : Polar) (c r B : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (ha : c*r^2 < 6) (hB : 0 ≤ B)
    (hj : ∀ θ, Ray (fun t => J t θ) (fun t => K J t θ) c r)
    (hk : ∀ t ∈ Ioc (0:ℝ) r, Differentiable ℝ (K J t) ∧
      ∀ θ, |deriv (K J t) θ| ≤ B * J t θ) (θ : ℝ) :
    |deriv (coefficient J r) θ| ≤ 2 * B * (gain c r)^3 * r^3 / (12-c*r^2) := by
  have hg := gain_pos ha
  have hd : 0 < 12-c*r^2 := by linarith
  let A : NNReal := ⟨2 * B * (gain c r)^3 * r^3 / (12-c*r^2), by positivity⟩
  have hl : LipschitzWith A (coefficient J r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let L := B*gain c r*|x-y|
    have hL : 0 ≤ L := by unfold L; positivity
    have he (t : ℝ) (ht : t ∈ Ioc 0 r) :
        |K J t x-K J t y| ≤ L*t := by
      obtain ⟨hf,hb⟩ := hk t ht
      have hK (z : ℝ) (_ : z ∈ (univ : Set ℝ)) :
          ‖deriv (K J t) z‖ ≤ B * (gain c r*t) := by
        rw [norm_eq_abs]
        exact (hb z).trans (mul_le_mul_of_nonneg_left ((hj z).bound hc ha ht) hB)
      have he := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => hf z) hK (mem_univ y) (mem_univ x)
      rw [norm_eq_abs,norm_eq_abs] at he
      unfold L
      linarith
    have hu := (ray_compare _ _ _ _ c r L hc hr ha hL (hj x) (hj y) he).2
    rw [Real.dist_eq,Real.dist_eq]
    unfold coefficient
    apply hu.trans_eq
    change _ = 2 * B * (gain c r)^3 * r^3 / (12-c*r^2) * |x-y|
    unfold L
    ring
  rw [← Real.norm_eq_abs]
  exact norm_deriv_le_of_lipschitz hl

end

end OMA.S_mo_501997

open OMA.S_mo_501997

theorem OMA.solution : type_of% @OMA.S_mo_501997.main := by
  refine ⟨?_,high_derivative,ray_compare,angular_bound⟩
  intro r ε hr he
  obtain ⟨d,hd,hf⟩ := profiles r ε hr he
  refine ⟨d,hd,?_⟩
  intro f hs hp hb
  obtain ⟨J,hJ,hval,_⟩ := hf f hs hp hb
  exact ⟨J,hJ,hval⟩
