import OMAReductions.R_arxiv_2502_13411_R1
import Mathlib

/-!
# Proof of step H2 of reduction R1 for arXiv:2502.13411

Proves conditional grow-up and full-mass concentration (`m = 20 * pi > 8 * pi`, `f = 0`,
`t_n = n + 1`) for every positive radially symmetric classical solution starting from the
explicit Neumann-compatible initial triple `(u₀, u₀, w₀)` on the unit disk `B_1`.
Assembled from the verified barrier, comparison, radial disk-mass, signal-cap, and
weak-star concentration modules in our shared biomedical workspace.
-/

section Mod_Barrier
noncomputable section

/- Numerical and algebraic steps of a lower mass barrier on the unit disk.
   The classical PDE existence and comparison theorems are not assumed here. -/
namespace SogaBarrier

abbrev s : ℝ := 1 / 400
abbrev K : ℝ := 5120000000
abbrev a₀ : ℝ := 1 / 1000000000000
abbrev rate : ℝ := 1 / 100

def amp (a : ℝ) : ℝ := (20 - K*a*(1-s))*(1+a/s^2)
def ampSlope (a : ℝ) : ℝ := -K*(1-s)*(1+a/s^2) + (20-K*a*(1-s))/s^2
def core (q a : ℝ) : ℝ := q^2/(q^2+a)

theorem amp_deriv (a : ℝ) : HasDerivAt amp (ampSlope a) a := by
  unfold amp ampSlope
  apply HasDerivAt.congr_deriv (((hasDerivAt_const a (20:ℝ)).sub
    (((hasDerivAt_id a).const_mul K).mul_const (1-s))).mul
      ((hasDerivAt_const a (1:ℝ)).add ((hasDerivAt_id a).div_const (s^2)))) 
  simp only [Pi.add_apply, Pi.sub_apply, id_eq]
  ring

theorem amp_bounds {a : ℝ} (ha : 0 ≤ a) (ht : a ≤ a₀) :
    19 ≤ amp a ∧ amp a ≤ 21 ∧ |ampSlope a| ≤ 2*K := by
  have ha2 := mul_le_mul_of_nonneg_right ht ha
  norm_num [a₀] at ht ha2
  unfold amp ampSlope
  norm_num [s,K,abs_le]
  constructor
  · nlinarith [sq_nonneg a]
  constructor
  · nlinarith [sq_nonneg a]
  · constructor <;> nlinarith

theorem inner_time_bound {a q : ℝ} (ha : 0 < a) (ht : a ≤ a₀)
    (hq : 0 ≤ q) (hs : q ≤ s) :
    rate*q/2*(1-ampSlope a/amp a*(q^2+a)) ≤ 1 := by
  obtain ⟨hc,_,hm⟩ := amp_bounds ha.le ht
  have hcpos : 0 < amp a := by linarith
  have hlow := (abs_le.mp hm).1
  have hratio : -(ampSlope a) / amp a ≤ 2*K/19 := by
    apply (div_le_iff₀ hcpos).2
    norm_num [K] at hlow ⊢
    linarith
  have hqq : q^2+a ≤ s^2+a₀ := by nlinarith [sq_le_sq' (by linarith : -s ≤ q) hs]
  have hh := mul_le_mul hratio hqq (by positivity) (by norm_num [K])
  have hinner : 1 - ampSlope a/amp a*(q^2+a) ≤ 1+(2*K/19)*(s^2+a₀) := by
    rw [neg_div] at hh
    linarith
  have hfactor : rate*q/2 ≤ rate*s/2 := by gcongr
  calc
    _ ≤ rate*q/2*(1+(2*K/19)*(s^2+a₀)) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    _ ≤ rate*s/2*(1+(2*K/19)*(s^2+a₀)) :=
      mul_le_mul_of_nonneg_right hfactor (by norm_num [K,s,a₀])
    _ ≤ 1 := by norm_num [rate,s,K,a₀]

theorem capped_growth {a : ℝ} (ha : 0 < a) (ht : a ≤ a₀) :
    |a*ampSlope a| ≤ amp a := by
  obtain ⟨hc,_,hm⟩ := amp_bounds ha.le ht
  rw [abs_mul, abs_of_pos ha]
  calc
    _ ≤ a * (2*K) := mul_le_mul_of_nonneg_left hm ha.le
    _ ≤ a₀*(2*K) := mul_le_mul_of_nonneg_right ht (by norm_num [K])
    _ ≤ amp a := by norm_num [a₀,K]; linarith

theorem upward_slope {a : ℝ} (ha : 0 < a) (ht : a ≤ a₀) :
    2*amp a*s*a/(s^2+a)^2 < K*a := by
  have hc := (amp_bounds ha.le ht).2.1
  have hpos : 0 < s := by norm_num [s]
  have hden : s^4 ≤ (s^2+a)^2 := by nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg s) ha.le]
  apply (div_lt_iff₀ (by positivity)).2
  calc
    _ ≤ 2*21*s*a := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hpos.le ha.le)]
    _ < K*a*s^4 := by norm_num [K,s]; linarith
    _ ≤ K*a*(s^2+a)^2 := mul_le_mul_of_nonneg_left hden (by positivity)

theorem joint_value (a : ℝ) (ha : 0 < a) :
    amp a * core s a = 20-K*a*(1-s) := by
  unfold amp core
  field_simp [show s^2+a ≠ 0 by positivity, show s ≠ 0 by norm_num [s]]

theorem scalar_cap_residual (y U : ℝ) (hy : 0 < y) (hU : U ≤ 20) :
    -20/y - 20*y + U < 0 := by
  have hh : 20 < 20/y + 20*y := by
    field_simp [hy.ne']
    nlinarith [sq_nonneg (y-1)]
  rw [neg_div]
  linarith

theorem inner_margin (h D Z speed : ℝ) (hD : 16*h ≤ D)
    (hZ : Z ≤ 1) (ht : speed ≤ 1) : 2 ≤ 4-16*h+D-Z-speed := by linarith

theorem delayed_margin (a h : ℝ) (ha : 0 ≤ a) (ht : a ≤ a₀) (hh : 0 ≤ h) :
    16*h ≤ amp a*h/(1+2*rate) := by
  have hc := (amp_bounds ha ht).1
  apply (le_div_iff₀ (by norm_num [rate])).2
  norm_num [rate]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hh]

theorem outer_margin (q D Z : ℝ) (hq : q ≤ 1)
    (hD : 20-(1-q) ≤ D) (hZ : Z ≤ 20-10*(1-q)) :
    rate*(1-q) ≤ D-Z := by unfold rate; linarith

theorem shell_mass (a q : ℝ) (ha : 0 < a) (ht : a ≤ a₀) (hq : q^2 = a) :
    9 < amp a * core q a := by
  have hc := (amp_bounds ha.le ht).1
  have hhalf : core q a = 1/2 := by unfold core; rw [hq]; field_simp; ring
  rw [hhalf]
  linarith

/-- The time lag in the settling equation preserves a quantitative mass floor. -/
theorem relaxation_lower (B D : ℝ → ℝ) (L T : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hB₀ : 0 ≤ B 0) (h₀ : D 0 = B 0)
    (hb : ∀ t ∈ Set.Ici (0:ℝ), ∃ d, HasDerivAt B d t ∧ d ≤ L*B t)
    (hd : ∀ t ∈ Set.Ici (0:ℝ), HasDerivAt D (B t-D t) t) :
    B T ≤ (1+L)*D T := by
  let F := fun t : ℝ => Real.exp t * ((1+L)*D t - B t)
  have slope (t : ℝ) (ht : t ∈ Set.Ici (0:ℝ)) :
      ∃ b, HasDerivAt F b t ∧ 0 ≤ b := by
    obtain ⟨d,h,hle⟩ := hb t ht
    refine ⟨_, (Real.hasDerivAt_exp t).mul (((hd t ht).const_mul (1+L)).sub h), ?_⟩
    change 0 ≤ Real.exp t*((1+L)*D t-B t) + Real.exp t*((1+L)*(B t-D t)-d)
    have H := mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr hle)
    nlinarith only [H]
  have mono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (slope t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht => (slope t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨b,h,hb'⟩ := slope t (interior_subset ht)
        rw [h.deriv]
        exact hb')
  have hFT := mono (show (0:ℝ) ∈ Set.Ici 0 by simp) hT hT
  have base : 0 ≤ F 0 := by
    dsimp [F]
    rw [Real.exp_zero, h₀]
    nlinarith [mul_nonneg hL hB₀]
  have fin : 0 ≤ Real.exp T * ((1+L)*D T-B T) := base.trans hFT
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right fin (Real.exp_pos T))

/-- At the joining radius U minus the barrier has a downward jump of its slope.
    Such a point cannot be the first contact from above. -/
theorem no_min_at_downward_corner (f : ℝ → ℝ) (x left right : ℝ)
    (hl : HasDerivWithinAt f left (Set.Iio x) x)
    (hr : HasDerivWithinAt f right (Set.Ioi x) x)
    (jump : right < left) : ¬ IsLocalMin f x := by
  intro h
  have near : ∀ᶠ y in nhds x, f x ≤ f y := h
  have l : left ≤ 0 := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hl)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) (sub_nonpos.mpr (le_of_lt hxy))
  have r : 0 ≤ right := by
    apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hr)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (le_of_lt hxy))
  linarith

open Filter MeasureTheory Topology

def width (t : ℝ) : ℝ := a₀ * Real.exp (-rate*t)
def lowerMass (q a : ℝ) : ℝ :=
  if q ≤ s then amp a * core q a else 20-K*a*(1-q)

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  change Tendsto (fun t : ℝ => a₀ * Real.exp (-rate*t)) atTop (𝓝 0)
  simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -rate < 0 by norm_num [rate]))).const_mul a₀

theorem full_mass_at_fixed_radius (q : ℝ) (hq : 0 < q) (U : ℝ → ℝ)
    (hb : ∀ᶠ t in atTop, lowerMass q (width t) ≤ U t)
    (hm : ∀ᶠ t in atTop, U t ≤ 20) : Tendsto U atTop (𝓝 20) := by
  have hq2 : q^2 ≠ 0 := by positivity
  have cont : ContinuousAt (lowerMass q) 0 := by
    change ContinuousAt (fun a : ℝ => if q ≤ s then amp a * core q a else 20-K*a*(1-q)) 0
    by_cases h : q ≤ s
    · simp only [if_pos h,amp,core]
      fun_prop (disch := simp [hq2])
    · simp only [if_neg h]
      fun_prop
  have initial : lowerMass q 0 = 20 := by
    simp [lowerMass,amp,core,hq2]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds hb hm
  simpa [Function.comp_def, initial] using cont.tendsto.comp width_zero

/-- A disk mass bound at every fixed radius gives full weak convergence,
    without assuming in advance the existence of a subsequential limit. -/
theorem weak_dirac_of_ball_mass {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (o : X) (μ : ℕ → ProbabilityMeasure X)
    (balls : ∀ r > 0, Tendsto (fun n => (μ n : Measure X) (Metric.ball o r))
      atTop (𝓝 1)) : Tendsto μ atTop (𝓝 (diracProba o)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  by_cases ho : o ∈ G
  · obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hG o ho
    rw [diracProba_toMeasure_apply_of_mem ho, ← (balls r hr).liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun n => measure_mono (μ := (μ n : Measure X)) hsub) (by isBoundedDefault) (by isBoundedDefault)
  · simp [diracProba_toMeasure_apply' o hG.measurableSet, ho]

/-- Spatial derivatives of the inner profile on the actual squared-radius coordinate. -/
theorem core_derivatives (q a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun x => core x a) (2*a*q/(q^2+a)^2) q ∧
    HasDerivAt (fun x : ℝ => 2*a*x/(x^2+a)^2)
      (2*a*(a-3*q^2)/(q^2+a)^3) q := by
  have hz : q^2+a ≠ 0 := by positivity
  have dz := (hasDerivAt_pow 2 q).add_const a
  constructor
  · apply HasDerivAt.congr_deriv ((hasDerivAt_pow 2 q).div dz hz)
    field_simp
    ring
  · apply HasDerivAt.congr_deriv (((hasDerivAt_id q).const_mul (2*a)).div (dz.pow 2) (pow_ne_zero 2 hz))
    simp only [Pi.pow_apply, id_eq]
    field_simp
    ring

theorem diffusion_value (q a : ℝ) (hq : 0 < q) (ha : 0 < a) :
    4*q*(2*a*(a-3*q^2)/(q^2+a)^3) / (2*a*q/(q^2+a)^2) =
      4-16*core q a := by
  unfold core
  field_simp [ne_of_gt hq,ne_of_gt ha,show q^2+a ≠ 0 by positivity]
  ring

end SogaBarrier




end
end Mod_Barrier

section Mod_Comparison
noncomputable section

/-! Comparison of two cumulative mass differences on a finite space–time strip.
The spatial derivative of the first component may jump at one interface. -/
open Set Filter Topology
namespace SogaComparison

abbrev Strip (T : ℝ) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 T
abbrev Field := ℝ × ℝ → ℝ
def dx (F : Field) (q t : ℝ) := deriv (fun x => F (x,t)) q
def dxx (F : Field) (q t : ℝ) := deriv (deriv (fun x => F (x,t))) q

/-- The top edge of the strip only requires a derivative from earlier times. -/
theorem time_slope_at_min {f : ℝ → ℝ} {t T v : ℝ} (ht : 0 < t) (hT : t ≤ T)
    (hm : ∀ τ ∈ Icc 0 T, f t ≤ f τ) (hd : HasDerivAt f v t) : v ≤ 0 := by
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio t) (by simp)).1
    hd.hasDerivWithinAt)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds ht).filter_mono (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)] with τ hτ hτ0
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm τ ⟨hτ0.le, hτ.le.trans hT⟩))
    (sub_nonpos.mpr hτ.le)

/-- At a local minimum the second derivative cannot be negative. -/
theorem curvature_at_min {f : ℝ → ℝ} {q : ℝ} (hm : IsLocalMin f q)
    (hc : ContinuousAt f q) : 0 ≤ deriv (deriv f) q := by
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 q] (fun _ => f q) := by
    filter_upwards [show ∀ᶠ y in 𝓝 q, f q ≤ f y from hm,
      show ∀ᶠ y in 𝓝 q, f y ≤ f q from hmax] with y hy hz
    exact le_antisymm hz hy
  have hzero := heq.deriv.deriv_eq
  simp at hzero
  linarith

/-- A downward corner in a difference cannot be a local spatial minimum. -/
theorem exclude_corner {f : ℝ → ℝ} {q l r : ℝ}
    (hl : HasDerivWithinAt f l (Iio q) q)
    (hr : HasDerivWithinAt f r (Ioi q) q) (hj : r < l) : ¬ IsLocalMin f q := by
  intro hm
  have near : ∀ᶠ y in 𝓝 q, f q ≤ f y := hm
  have hleft : l ≤ 0 := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hl)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) (sub_nonpos.mpr hxy.le)
  have hright : 0 ≤ r := by
    apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hr)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hxy.le)
  linarith

/-- A minimum argument for the exponentially weighted mass differences.
The diffusion may vanish at the origin. Only the first field needs spatial derivatives. -/
theorem weighted_comparison {T s k : ℝ} (hT : 0 ≤ T) (hk : 0 < k)
    (F G : Field) (hF : ContinuousOn F (Strip T)) (hG : ContinuousOn G (Strip T))
    (edges : ∀ p ∈ Strip T, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 →
      0 ≤ F p ∧ 0 ≤ G p)
    (corner : ∀ t ∈ Ioc 0 T, ¬ IsLocalMin (fun x => F (x,t)) s)
    (flow : ∀ q ∈ Ioo 0 1, ∀ t ∈ Ioc 0 T, q ≠ s →
      ∃ a b c v : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ c < k ∧
        HasDerivAt (fun τ => F (q,τ)) v t ∧
        a*dxx F q t + b*dx F q t + c*G (q,t) - k*F (q,t) ≤ v)
    (lag : ∀ q ∈ Ioo 0 1, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun τ => G (q,τ)) (F (q,t)-(1+k)*G (q,t)) t) :
    ∀ p ∈ Strip T, 0 ≤ F p ∧ 0 ≤ G p := by
  have compact : IsCompact (Strip T) := isCompact_Icc.prod isCompact_Icc
  have nonempty : (Strip T).Nonempty := ⟨(0,0), ⟨by norm_num, by simpa⟩⟩
  obtain ⟨⟨q,t⟩, hqt, hm⟩ := compact.exists_isMinOn nonempty (hF.inf hG)
  let m := min (F (q,t)) (G (q,t))
  have floors (p : ℝ × ℝ) (hp : p ∈ Strip T) : m ≤ F p ∧ m ≤ G p := by
    have h : m ≤ min (F p) (G p) := hm hp
    exact le_min_iff.mp h
  suffices h : 0 ≤ m by
    exact fun p hp => ⟨h.trans (floors p hp).1, h.trans (floors p hp).2⟩
  by_contra! hneg
  have interior : ¬ (q=0 ∨ q=1 ∨ t=0) := by
    intro h
    obtain ⟨hf,hg⟩ := edges (q,t) hqt h
    exact (not_le.mpr hneg) (le_min hf hg)
  have qi : q ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hqt.1.1 (fun h => interior (Or.inl h.symm)),
     lt_of_le_of_ne hqt.1.2 (fun h => interior (Or.inr (Or.inl h)))⟩
  have ti : t ∈ Ioc (0:ℝ) T :=
    ⟨lt_of_le_of_ne hqt.2.1 (fun h => interior (Or.inr (Or.inr h.symm))), hqt.2.2⟩
  by_cases hfg : F (q,t) ≤ G (q,t)
  · have em : m = F (q,t) := min_eq_left hfg
    have spatial : IsMinOn (fun x => F (x,t)) (Icc 0 1) q :=
      isMinOn_iff.mpr fun x hx => em.ge.trans (floors (x,t) ⟨hx,hqt.2⟩).1
    have loc := spatial.isLocalMin (Icc_mem_nhds qi.1 qi.2)
    have hqs : q ≠ s := fun he => corner t ti (he ▸ loc)
    obtain ⟨a,b,c,v,ha,hc,hck,hv,hpde⟩ := flow q qi t ti hqs
    have hv' := time_slope_at_min ti.1 ti.2
      (fun τ hτ => em.ge.trans (floors (q,τ) ⟨hqt.1,hτ⟩).1) hv
    have hmaps : MapsTo (fun x : ℝ => (x,t)) (Icc 0 1) (Strip T) :=
      fun x hx => ⟨hx,hqt.2⟩
    have hs : ContinuousOn (fun x => F (x,t)) (Icc 0 1) :=
      hF.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
    have hcurv := curvature_at_min loc ((hs q hqt.1).continuousAt (Icc_mem_nhds qi.1 qi.2))
    have d1 : dx F q t = 0 := loc.deriv_eq_zero
    have d2 : 0 ≤ dxx F q t := hcurv
    rw [d1, mul_zero, add_zero] at hpde
    rw [em] at hneg
    nlinarith only [hpde,hv',mul_nonneg ha d2,
      mul_nonneg hc (sub_nonneg.mpr hfg),mul_pos (sub_pos.mpr hck) (neg_pos.mpr hneg)]
  · have hgf := (lt_of_not_ge hfg).le
    have em : m = G (q,t) := min_eq_right hgf
    have hv := time_slope_at_min ti.1 ti.2
      (fun τ hτ => em.ge.trans (floors (q,τ) ⟨hqt.1,hτ⟩).2) (lag q qi t ti)
    rw [em] at hneg
    nlinarith only [hv,hgf,mul_pos hk (neg_pos.mpr hneg)]

def weight (k t : ℝ) := Real.exp (-k*t)
def weighted (k : ℝ) (F : Field) (p : ℝ × ℝ) := weight k p.2 * F p

private theorem weight_diff (k t : ℝ) :
    HasDerivAt (weight k) ((-k)*weight k t) t := by
  change HasDerivAt (fun x : ℝ => Real.exp (-k*x)) ((-k)*Real.exp (-k*t)) t
  simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-k)).exp)

private theorem spatial_weight (F : Field) (k q t : ℝ) :
    dx (weighted k F) q t = weight k t * dx F q t ∧
    dxx (weighted k F) q t = weight k t * dxx F q t := by
  simp [dx,dxx,weighted,deriv_const_mul_field',deriv_const_mul_field]

/-- Unweighted comparison with the original relaxation derivative G_t = F-G.
The slope cap k may depend on the chosen finite strip. -/
theorem mass_comparison {T s k : ℝ} (hT : 0 ≤ T) (hk : 0 < k)
    (F G : Field) (hF : ContinuousOn F (Strip T)) (hG : ContinuousOn G (Strip T))
    (edges : ∀ p ∈ Strip T, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 →
      0 ≤ F p ∧ 0 ≤ G p)
    (corner : ∀ t ∈ Ioc 0 T, ∃ l r : ℝ, r < l ∧
      HasDerivWithinAt (fun x => F (x,t)) l (Iio s) s ∧
      HasDerivWithinAt (fun x => F (x,t)) r (Ioi s) s)
    (flow : ∀ q ∈ Ioo 0 1, ∀ t ∈ Ioc 0 T, q ≠ s →
      ∃ a b c v : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ c < k ∧
        HasDerivAt (fun τ => F (q,τ)) v t ∧
        a*dxx F q t + b*dx F q t + c*G (q,t) ≤ v)
    (lag : ∀ q ∈ Ioo 0 1, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun τ => G (q,τ)) (F (q,t)-G (q,t)) t) :
    ∀ p ∈ Strip T, 0 ≤ F p ∧ 0 ≤ G p := by
  have wpos (t : ℝ) : 0 < weight k t := Real.exp_pos _
  have cw : Continuous (fun p : ℝ × ℝ => weight k p.2) := by unfold weight; fun_prop
  have shift := weighted_comparison (s := s) hT hk (weighted k F) (weighted k G)
    (cw.continuousOn.mul hF) (cw.continuousOn.mul hG)
  have checked : ∀ p ∈ Strip T, 0 ≤ weighted k F p ∧ 0 ≤ weighted k G p := by
    apply shift
    · intro p hp he
      obtain ⟨h₁,h₂⟩ := edges p hp he
      exact ⟨mul_nonneg (wpos _).le h₁, mul_nonneg (wpos _).le h₂⟩
    · intro t ht
      obtain ⟨l,r,hjump,hl,hr⟩ := corner t ht
      exact exclude_corner (hl.const_mul (weight k t)) (hr.const_mul (weight k t))
        (mul_lt_mul_of_pos_left hjump (wpos t))
    · intro q hq t ht hqs
      obtain ⟨a,b,c,v,ha,hc,hck,hv,hbound⟩ := flow q hq t ht hqs
      refine ⟨a,b,c,_,ha,hc,hck,(weight_diff k t).mul hv,?_⟩
      obtain ⟨h₁,h₂⟩ := spatial_weight F k q t
      rw [h₁,h₂]
      dsimp [weighted]
      nlinarith only [mul_le_mul_of_nonneg_left hbound (wpos t).le]
    · intro q hq t ht
      apply HasDerivAt.congr_deriv ((weight_diff k t).mul (lag q hq t ht))
      dsimp [weighted]
      ring
  intro p hp
  exact ⟨nonneg_of_mul_nonneg_right (checked p hp).1 (wpos _),
    nonneg_of_mul_nonneg_right (checked p hp).2 (wpos _)⟩

/-- Uniqueness of the zero residual R when R' + R = 0. Derivatives need only
exist at positive times; continuity at the initial endpoint suffices. -/
theorem zero_relaxation {R : ℝ → ℝ} (hc : ContinuousOn R (Ici 0)) (h0 : R 0 = 0)
    (hd : ∀ t > 0, HasDerivAt R (-R t) t) (t : ℝ) (ht : 0 ≤ t) : R t = 0 := by
  let P := fun x : ℝ => Real.exp x * R x
  have cp : ContinuousOn P (Ici 0) := Real.continuous_exp.continuousOn.mul hc
  have hp (x : ℝ) (hx : 0 < x) : HasDerivAt P 0 x := by
    apply HasDerivAt.congr_deriv ((Real.hasDerivAt_exp x).mul (hd x hx))
    ring
  have diff : DifferentiableOn ℝ P (interior (Ici 0)) := by
    intro x hx
    rw [interior_Ici] at hx
    exact (hp x hx).differentiableAt.differentiableWithinAt
  have dz (x : ℝ) (hx : x ∈ interior (Ici (0:ℝ))) : deriv P x = 0 := by
    rw [interior_Ici] at hx
    exact (hp x hx).deriv
  have lo := monotoneOn_of_deriv_nonneg (convex_Ici _) cp diff (fun x hx => (dz x hx).ge)
  have hi := antitoneOn_of_deriv_nonpos (convex_Ici _) cp diff (fun x hx => (dz x hx).le)
  have e := le_antisymm (hi (show (0:ℝ) ∈ Ici 0 by simp) ht ht)
    (lo (show (0:ℝ) ∈ Ici 0 by simp) ht ht)
  simpa [P,h0,Real.exp_ne_zero] using e

private theorem deriv_sub_twice {f g : ℝ → ℝ} {q : ℝ}
    (hf : ContDiffAt ℝ 2 f q) (hg : ContDiffAt ℝ 2 g q) :
    deriv (deriv (fun x => f x - g x)) q = deriv (deriv f) q - deriv (deriv g) q := by
  have e : deriv (fun x => f x-g x) =ᶠ[𝓝 q] (fun x => deriv f x-deriv g x) := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with x hu hb
    exact deriv_sub (hu.differentiableAt (by decide)) (hb.differentiableAt (by decide))
  rw [e.deriv_eq]
  exact deriv_sub ((hf.derivWithin (m := 1) (by decide)).differentiableAt (by decide))
    ((hg.derivWithin (m := 1) (by decide)).differentiableAt (by decide))

/-- Apply comparison to the cumulative mass equations themselves. Z is the cumulative
auxiliary signal and Y any pointwise upper envelope. The input inequalities are local
or initial/boundary conditions; the conclusion controls the whole finite strip. -/
theorem radial_mass_barrier {T s k : ℝ} (hT : 0 ≤ T) (hk : 0 < k)
    (U V Z B D Y : Field)
    (hu : ContinuousOn U (Strip T)) (hv : ContinuousOn V (Strip T))
    (hb : ContinuousOn B (Strip T)) (hd : ContinuousOn D (Strip T))
    (edge : ∀ p ∈ Strip T, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 → B p ≤ U p ∧ D p ≤ V p)
    (join_deriv : ∀ t ∈ Ioc 0 T, ∃ u l r : ℝ, l < r ∧
      HasDerivAt (fun x => U (x,t)) u s ∧
      HasDerivWithinAt (fun x => B (x,t)) l (Iio s) s ∧
      HasDerivWithinAt (fun x => B (x,t)) r (Ioi s) s)
    (spatial : ∀ q ∈ Ioo 0 1, ∀ t ∈ Ioc 0 T, q ≠ s →
      ContDiffAt ℝ 2 (fun x => U (x,t)) q ∧ ContDiffAt ℝ 2 (fun x => B (x,t)) q)
    (local_flow : ∀ q ∈ Ioo 0 1, ∀ t ∈ Ioc 0 T, q ≠ s →
      HasDerivAt (fun τ => U (q,τ))
        (4*q*dxx U q t+dx U q t*(V (q,t)-Z (q,t))) t ∧
      ∃ b : ℝ, HasDerivAt (fun τ => B (q,τ)) b t ∧
        b ≤ 4*q*dxx B q t+dx B q t*(D (q,t)-Y (q,t)) ∧
        0 ≤ dx B q t ∧ dx B q t < k ∧ Z (q,t) ≤ Y (q,t))
    (relax : ∀ q ∈ Ioo 0 1, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun τ => V (q,τ)) (U (q,t)-V (q,t)) t ∧
      HasDerivAt (fun τ => D (q,τ)) (B (q,t)-D (q,t)) t) :
    ∀ p ∈ Strip T, B p ≤ U p ∧ D p ≤ V p := by
  let F : Field := fun p => U p - B p
  let G : Field := fun p => V p - D p
  have H : ∀ p ∈ Strip T, 0 ≤ F p ∧ 0 ≤ G p := by
    apply mass_comparison (k := k) (s := s) hT hk F G (hu.sub hb) (hv.sub hd)
    · intro p hp h
      exact ⟨sub_nonneg.mpr (edge p hp h).1,sub_nonneg.mpr (edge p hp h).2⟩
    · intro t ht
      obtain ⟨du,l,r,hj,hdu,hl,hr⟩ := join_deriv t ht
      exact ⟨du-l,du-r,by linarith,hdu.hasDerivWithinAt.sub hl,hdu.hasDerivWithinAt.sub hr⟩
    · intro q hq t ht hqs
      obtain ⟨hU,b,hB,hsub,hn,hk',hZY⟩ := local_flow q hq t ht hqs
      obtain ⟨cu,cb⟩ := spatial q hq t ht hqs
      have dxF : dx F q t = dx U q t - dx B q t :=
        deriv_sub (cu.differentiableAt (by decide)) (cb.differentiableAt (by decide))
      have dxxF : dxx F q t = dxx U q t - dxx B q t := deriv_sub_twice cu cb
      refine ⟨4*q,V (q,t)-Z (q,t),dx B q t,_,by linarith [hq.1],hn,hk',hU.sub hB,?_⟩
      rw [dxF,dxxF]
      dsimp only [G]
      nlinarith only [hsub,mul_nonneg hn (sub_nonneg.mpr hZY)]
    · intro q hq t ht
      obtain ⟨hV,hD⟩ := relax q hq t ht
      apply HasDerivAt.congr_deriv (hV.sub hD)
      dsimp [F,G]
      ring
  exact fun p hp => ⟨sub_nonneg.mp (H p hp).1,sub_nonneg.mp (H p hp).2⟩

/-- The actual square-root cap is a supersolution for any source mass at most 20. -/
theorem sqrt_cap_curvature {q : ℝ} (hq : 0 < q) :
    4*q*deriv (deriv (fun x : ℝ => 20 * Real.sqrt x)) q = -20 / Real.sqrt q := by
  have e : deriv (fun x : ℝ => 20*Real.sqrt x) =ᶠ[𝓝 q] (fun x => 10/Real.sqrt x) := by
    filter_upwards [eventually_gt_nhds hq] with x hx
    rw [((Real.hasDerivAt_sqrt hx.ne').const_mul 20).deriv]
    ring
  have hr := Real.hasDerivAt_sqrt hq.ne'
  have hpos := Real.sqrt_pos.mpr hq
  have hd := (hasDerivAt_const q (10:ℝ)).div hr hpos.ne'
  change HasDerivAt (fun x : ℝ => 10 / Real.sqrt x) _ q at hd
  rw [e.deriv_eq, hd.deriv]
  field_simp
  nlinarith [Real.sq_sqrt hq.le]

/-- No smoothness of the square-root cap at q=0 is required. -/
theorem signal_cap {T : ℝ} (hT : 0 ≤ T) (Z U : Field) (hz : ContinuousOn Z (Strip T))
    (edge : ∀ p ∈ Strip T, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 → Z p ≤ 20*Real.sqrt p.1)
    (pde : ∀ q ∈ Ioo 0 1, ∀ t ∈ Ioc 0 T, U (q,t) ≤ 20 ∧
      ContDiffAt ℝ 2 (fun x => Z (x,t)) q ∧
      HasDerivAt (fun τ => Z (q,τ)) (4*q*dxx Z q t-Z (q,t)+U (q,t)) t) :
    ∀ p ∈ Strip T, Z p ≤ 20*Real.sqrt p.1 := by
  let Y : ℝ → ℝ := fun q => 20*Real.sqrt q
  let F : Field := fun p => Y p.1 - Z p
  have cy : Continuous (fun p : ℝ × ℝ => Y p.1) := by unfold Y; fun_prop
  have cf : ContinuousOn F (Strip T) := cy.continuousOn.sub hz
  have compact : IsCompact (Strip T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨q,t⟩, hqt, hm⟩ := compact.exists_isMinOn
    (show (Strip T).Nonempty from ⟨(0,0),⟨by norm_num,by simpa⟩⟩) cf
  suffices h : 0 ≤ F (q,t) by
    exact fun p hp => sub_nonneg.mp (h.trans (hm hp))
  by_contra! hn
  have interior : ¬ (q=0 ∨ q=1 ∨ t=0) := by
    intro h
    exact hn.not_ge (sub_nonneg.mpr (edge (q,t) hqt h))
  have qi : q ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hqt.1.1 (fun h => interior (Or.inl h.symm)),
     lt_of_le_of_ne hqt.1.2 (fun h => interior (Or.inr (Or.inl h)))⟩
  have ti : t ∈ Ioc (0:ℝ) T :=
    ⟨lt_of_le_of_ne hqt.2.1 (fun h => interior (Or.inr (Or.inr h.symm))),hqt.2.2⟩
  obtain ⟨hum,cz,hzt⟩ := pde q qi t ti
  have discr : ContDiffAt ℝ 2 Y q :=
    contDiffAt_const.mul (Real.contDiffAt_sqrt qi.1.ne')
  have loc : IsLocalMin (fun x => F (x,t)) q :=
    (show IsMinOn (fun x => F (x,t)) (Icc 0 1) q from
      fun x hx => hm (show (x,t) ∈ Strip T from ⟨hx,hqt.2⟩)).isLocalMin (Icc_mem_nhds qi.1 qi.2)
  have cmin := curvature_at_min loc (discr.continuousAt.sub cz.continuousAt)
  change 0 ≤ deriv (deriv (fun x => Y x-Z (x,t))) q at cmin
  rw [deriv_sub_twice discr cz] at cmin
  have temporal := time_slope_at_min ti.1 ti.2
    (f := fun τ => F (q,τ)) (fun τ hτ => hm (show (q,τ) ∈ Strip T from ⟨hqt.1,hτ⟩))
    ((hasDerivAt_const t (Y q)).sub hzt)
  have curve : 4*q*deriv (deriv Y) q = -20/Real.sqrt q := sqrt_cap_curvature qi.1
  have hs := Real.sqrt_pos.mpr qi.1
  have strict : 20 < 20/Real.sqrt q+20*Real.sqrt q := by
    field_simp
    nlinarith [sq_nonneg (Real.sqrt q-1)]
  change Y q - Z (q,t) < 0 at hn
  dsimp [Y] at hn
  change 0 - (4*q*deriv (deriv (fun x => Z (x,t))) q - Z (q,t)+U (q,t)) ≤ 0 at temporal
  rw [neg_div] at curve
  nlinarith only [hn,temporal,hum,strict,curve,mul_nonneg qi.1.le cmin]

end SogaComparison
end
end Mod_Comparison

section Mod_DiskMass
noncomputable section

/-! Local mass identities for the classical solution in the registered Soga problem.
The imported conjecture is never invoked. The evolution statements take its
classical solution predicate as a hypothesis. -/

open MeasureTheory Set Metric Filter Topology
open OMA.S_arxiv_2502_13411

namespace SogaDiskMass

/-- Physical mass divided by π inside the open subdisk of radius r. -/
def mass (f : R2 → ℝ → ℝ) (r t : ℝ) : ℝ :=
  (∫ x in disk r, f x t) / Real.pi

theorem spaceSlice {R τ : ℝ} {f : R2 → ℝ → ℝ}
    (h : ContinuousOn (fun p : R2 × ℝ => f p.1 p.2) (closedDisk R ×ˢ Ioi 0))
    (ht : 0 < τ) : ContinuousOn (fun x => f x τ) (closedDisk R) :=
  h.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx,ht⟩

theorem diskIntegrable {r R : ℝ} (hr : r ≤ R) {f : R2 → ℝ}
    (hc : ContinuousOn f (closedDisk R)) : IntegrableOn f (disk r) :=
  (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ((ball_subset_ball hr).trans ball_subset_closedBall)

/-- Time differentiation on a fixed subdisk, including the full open disk.
The integrable bound follows from continuity on a compact time cylinder. -/
theorem diskIntegral_time {r R t : ℝ} (hr : r ≤ R) (ht : 0 < t)
    (f df : R2 → ℝ → ℝ)
    (hf : ContinuousOn (fun p : R2 × ℝ => f p.1 p.2) (closedDisk R ×ˢ Ioi 0))
    (hdf : ContinuousOn (fun p : R2 × ℝ => df p.1 p.2) (closedDisk R ×ˢ Ioi 0))
    (hd : ∀ x ∈ disk R, ∀ τ > 0, HasDerivAt (f x) (df x τ) τ) :
    HasDerivAt (fun τ => ∫ x in disk r, f x τ) (∫ x in disk r, df x t) t := by
  let J := Icc (t/2) (t+1)
  have hj : J ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hjpos {τ : ℝ} (h : τ ∈ J) : 0 < τ := lt_of_lt_of_le (half_pos ht) h.1
  have contJ := hdf.mono (prod_mono (Subset.rfl) (fun _ h => hjpos h : J ⊆ Ioi 0))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : R2) R).prod (isCompact_Icc (a := t/2)
    (b := t+1))).exists_bound_of_continuousOn contJ
  have ha : ∀ᵐ x ∂volume.restrict (disk r), x ∈ disk R :=
    (ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0 : R2)) (ε := r))).mono
      (fun _ h => ball_subset_ball hr h)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (disk r))
    (F := fun τ x => f x τ) (F' := fun τ x => df x τ) (bound := fun _ => C) hj ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hj] with τ hτ
    exact (diskIntegrable hr (spaceSlice hf (hjpos hτ))).aestronglyMeasurable
  · exact diskIntegrable hr (spaceSlice hf ht)
  · exact (diskIntegrable hr (spaceSlice hdf ht)).aestronglyMeasurable
  · filter_upwards [ha] with x hx
    exact fun τ hτ => hC (x,τ) ⟨ball_subset_closedBall hx,hτ⟩
  · exact integrableOn_const (measure_ball_lt_top.ne)
  · filter_upwards [ha] with x hx
    exact fun τ hτ => hd x hx τ (hjpos hτ)

/-- The relaxation equation holds for the actual normalized disk integrals. -/
theorem classical_mass_relaxation {r R t : ℝ} (hr : r ≤ R) (ht : 0 < t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution R u₀ v₀ w₀ u v w) :
    HasDerivAt (mass v r) (mass u r t - mass v r t) t := by
  obtain ⟨cu,_,cv,_,_,_,_,_,_,_,_,_,pde,_,_⟩ := h
  have hd := diskIntegral_time hr ht v (fun x τ => u x τ - v x τ) cv.1 (cu.1.sub cv.1) (by
    intro x hx τ hτ
    have diff := ((cv.2.2.2.1 x (ball_subset_closedBall hx)).contDiffAt
      (Ioi_mem_nhds hτ)).differentiableAt (by norm_num)
    apply diff.hasDerivAt.congr_deriv
    rw [(pde x hx τ hτ).2.1]
    ring)
  rw [integral_sub (diskIntegrable hr (spaceSlice cu.1 ht))
    (diskIntegrable hr (spaceSlice cv.1 ht))] at hd
  unfold mass
  rw [← sub_div]
  exact hd.div_const Real.pi

/-- The first evolution equation integrated over a disk, before the spatial flux reduction. -/
theorem classical_mass_diffusion {r R t : ℝ} (hr : r ≤ R) (ht : 0 < t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution R u₀ v₀ w₀ u v w) :
    HasDerivAt (mass u r)
      ((∫ x in disk r, laplacian (fun y => u y t) x -
        chemotaxisDiv (fun y => u y t) (fun y => w y t) x) / Real.pi) t := by
  obtain ⟨cu,_,_,_,_,_,_,_,_,_,_,_,pde,_,_⟩ := h
  obtain ⟨hc,_,_,_,diff,dc⟩ := cu
  have hd := diskIntegral_time hr ht u (fun x τ => deriv (u x) τ) hc dc (by
    intro x hx τ hτ
    exact (((diff x (ball_subset_closedBall hx)).contDiffAt (Ioi_mem_nhds hτ)).differentiableAt
      (by norm_num)).hasDerivAt)
  have eq := setIntegral_congr_fun (μ := (volume : Measure R2))
    (f := fun x => deriv (u x) t) (g := fun x => laplacian (fun y => u y t) x -
      chemotaxisDiv (fun y => u y t) (fun y => w y t) x)
    (measurableSet_ball (x := (0 : R2)) (ε := r))
    (fun x hx => (pde x (ball_subset_ball hr hx) t ht).1)
  unfold mass disk at *
  rw [eq] at hd
  exact hd.div_const Real.pi


private def axis (s : ℝ) : R2 := s • basisVec 0

private theorem norm_axis (s : ℝ) : ‖axis s‖ = |s| := by
  simp [axis,basisVec,norm_smul,EuclideanSpace.single,Real.norm_eq_abs]

/-- Polar integration with its exact planar constant; valid also at radius zero. -/
theorem radial_disk_integral (g : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in disk r, g ‖x‖) = 2 * Real.pi * ∫ s in 0..r, s * g s := by
  let f := (Iio r).indicator g
  have point (x : R2) : (disk r).indicator (fun y : R2 => g ‖y‖) x = f ‖x‖ := by
    simp [disk, f, Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [← integral_indicator (show MeasurableSet (disk r) from measurableSet_ball)]
  simp_rw [point]
  rw [integral_fun_norm_addHaar (volume : Measure R2) f]
  have hunit : (volume : Measure R2).real (ball 0 1) = Real.pi := by
    simp [Measure.real, R2,ENNReal.toReal_ofReal Real.pi_pos.le]
  have fin : Module.finrank ℝ R2 = 2 := finrank_euclideanSpace_fin
  rw [hunit,fin]
  simp only [Nat.reduceSub,pow_one,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  have masked (s : ℝ) : s * f s = (Iio r).indicator (fun z => z * g z) s := by
    by_cases h : s < r <;> simp [f,Set.indicator,h]
  simp_rw [masked]
  rw [setIntegral_indicator measurableSet_Iio,show Ioi (0:ℝ) ∩ Iio r = Ioo 0 r from rfl,
    intervalIntegral.integral_of_le hr,integral_Ioc_eq_integral_Ioo]
  ring

/-- Read the radial function along a ray, clamped to the closed disk so that
the resulting one-variable function is continuous on the entire real line. -/
private def trace (R : ℝ) (g : R2 → ℝ) (s : ℝ) := g (axis (min R (max 0 s)))

private theorem trace_continuous {R : ℝ} (hR : 0 ≤ R) {g : R2 → ℝ}
    (hc : ContinuousOn g (closedDisk R)) : Continuous (trace R g) := by
  apply hc.comp_continuous (f := fun s : ℝ => axis (min R (max 0 s)))
  · unfold axis
    fun_prop
  · intro s
    change dist (axis _) 0 ≤ R
    rw [dist_zero_right,norm_axis,abs_of_nonneg (le_min hR (le_max_left _ _))]
    exact min_le_left _ _

private theorem trace_recovers {r R : ℝ} (hr : r ≤ R) {g : R2 → ℝ} (hg : IsRadial R g)
    {x : R2} (hx : x ∈ disk r) : g x = trace R g ‖x‖ := by
  have hnorm : ‖x‖ ≤ R := (mem_ball_zero_iff.mp hx).le.trans hr
  rw [trace, max_eq_right (norm_nonneg x), min_eq_right hnorm]
  apply hg x (ball_subset_closedBall (ball_subset_ball hr hx)) (axis ‖x‖)
  · simpa only [closedDisk,mem_closedBall,dist_zero_right,norm_axis,abs_norm] using hnorm
  · simp [norm_axis]

/-- Differentiating a genuine disk mass with respect to the squared radius
recovers the density at every point of that circle. -/
theorem density_from_disk_mass {R q : ℝ} (hq : 0 < q) (hr : Real.sqrt q < R)
    {g : R2 → ℝ} (hg : IsRadial R g) (hc : ContinuousOn g (closedDisk R))
    (x : R2) (hx : ‖x‖ = Real.sqrt q) :
    HasDerivAt (fun z => (∫ y in disk (Real.sqrt z), g y) / Real.pi) (g x) q := by
  let F := trace R g
  have cF : Continuous F := trace_continuous ((Real.sqrt_nonneg q).trans hr.le) hc
  have H (z : ℝ) (hz : Real.sqrt z ≤ R) :
      (∫ y in disk (Real.sqrt z), g y) / Real.pi =
      2 * ∫ s in 0..Real.sqrt z, s * F s := by
    have e := setIntegral_congr_fun (μ := (volume : Measure R2))
      (f := g) (g := fun y => F ‖y‖)
      (show MeasurableSet (disk (Real.sqrt z)) from measurableSet_ball)
      (fun _ hy => trace_recovers hz hg hy)
    rw [e,radial_disk_integral F (Real.sqrt_nonneg _)]
    field_simp
  have cH : Continuous (fun s : ℝ => s * F s) := continuous_id.mul cF
  have derivH := (intervalIntegral.integral_hasDerivAt_right
    (cH.intervalIntegrable 0 (Real.sqrt q)) cH.stronglyMeasurable.stronglyMeasurableAtFilter
    cH.continuousAt).comp q (Real.hasDerivAt_sqrt hq.ne')
  have close : (fun z => (∫ y in disk (Real.sqrt z), g y) / Real.pi) =ᶠ[𝓝 q]
      (fun z => 2 * ∫ s in 0..Real.sqrt z, s * F s) := by
    filter_upwards [Real.continuous_sqrt.continuousAt.eventually_lt
      (continuousAt_const (y := R)) hr] with z hz using H z hz.le
  have gx : g x = F (Real.sqrt q) := by
    rw [← hx]
    exact trace_recovers (le_refl R) hg (mem_ball_zero_iff.mpr (hx ▸ hr))
  apply ((derivH.const_mul 2).congr_of_eventuallyEq close).congr_deriv
  rw [gx]
  field_simp


/-- Squared-radius profile, evaluated on the positive coordinate ray. -/
def profile (g : R2 → ℝ) (q : ℝ) := g (axis (Real.sqrt q))

private theorem pointRec {R : ℝ} {g : R2 → ℝ} (hg : IsRadial R g)
    {x : R2} (hx : x ∈ disk R) : g x = profile g (‖x‖ ^ 2) := by
  rw [profile, Real.sqrt_sq (norm_nonneg x)]
  apply hg x (ball_subset_closedBall hx)
  · simpa [closedDisk,mem_closedBall,norm_axis] using (mem_ball_zero_iff.mp hx).le
  · simp [norm_axis]

private theorem profile_smooth {R q : ℝ} {g : R2 → ℝ} (hc : ContDiffOn ℝ 2 g (closedDisk R))
    (hq : 0 < q) (hr : Real.sqrt q < R) : ContDiffAt ℝ 2 (profile g) q := by
  have hi : axis (Real.sqrt q) ∈ disk R := mem_ball_zero_iff.mpr (by
    simpa [norm_axis,abs_of_nonneg (Real.sqrt_nonneg q)] using hr)
  have ha : ContDiff ℝ 2 axis := by unfold axis; fun_prop
  exact (hc.contDiffAt (mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall)).comp q
    ((ha.contDiffAt).comp q (Real.contDiffAt_sqrt hq.ne'))

theorem radial_fderiv {R : ℝ} {g : R2 → ℝ} (hg : IsRadial R g)
    (hc : ContDiffOn ℝ 2 g (closedDisk R)) {x : R2} (hx : x ∈ disk R) (h0 : 0 < ‖x‖) :
    fderiv ℝ g x = deriv (profile g) (‖x‖^2) • (2 • innerSL ℝ x) := by
  have eq : g =ᶠ[𝓝 x] (fun y => profile g (‖y‖ ^ 2)) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) (fun _ hy => pointRec hg hy)
  rw [eq.fderiv_eq]
  apply HasFDerivAt.fderiv
  have hs := profile_smooth hc (sq_pos_of_pos h0) (by
    rw [Real.sqrt_sq (norm_nonneg x)]
    exact mem_ball_zero_iff.mp hx)
  exact (hs.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt

private theorem radial_partial {R : ℝ} {g : R2 → ℝ} (hg : IsRadial R g)
    (hc : ContDiffOn ℝ 2 g (closedDisk R)) {x : R2} (hx : x ∈ disk R) (h0 : 0 < ‖x‖)
    (i : Fin 2) : partialDeriv i g x = (2 * x i) * deriv (profile g) (‖x‖^2) := by
  rw [partialDeriv,radial_fderiv hg hc hx h0]
  simp [basisVec,innerSL_apply_apply,EuclideanSpace.inner_single_right]
  ring

/-- The flux coefficient in the squared-radius coordinate. -/
def fluxCoeff (g w : R2 → ℝ) (q : ℝ) :=
  deriv (profile g) q - profile g q * deriv (profile w) q

private theorem coeff_diff {R q : ℝ} {g w : R2 → ℝ}
    (cg : ContDiffOn ℝ 2 g (closedDisk R)) (cw : ContDiffOn ℝ 2 w (closedDisk R))
    (hq : 0 < q) (hr : Real.sqrt q < R) : DifferentiableAt ℝ (fluxCoeff g w) q := by
  have a := profile_smooth cg hq hr
  have b := profile_smooth cw hq hr
  exact ((a.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).sub
    ((a.differentiableAt (by norm_num)).mul
      ((b.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)))

private theorem flux_partial {R : ℝ} {g w : R2 → ℝ} (hg : IsRadial R g) (hw : IsRadial R w)
    (cg : ContDiffOn ℝ 2 g (closedDisk R)) (cw : ContDiffOn ℝ 2 w (closedDisk R))
    {x : R2} (hx : x ∈ disk R) (h0 : 0 < ‖x‖) (i : Fin 2) :
    partialDeriv i (partialDeriv i g) x - partialDeriv i (fun y => g y * partialDeriv i w y) x =
      2 * fluxCoeff g w (‖x‖^2) + 4 * (x i)^2 * deriv (fluxCoeff g w) (‖x‖^2) := by
  let H := fluxCoeff g w
  have eq : (fun y => partialDeriv i g y - g y * partialDeriv i w y) =ᶠ[𝓝 x]
      (fun y : R2 => (2 * y i) * H (‖y‖^2)) := by
    filter_upwards [isOpen_ball.mem_nhds hx,(continuousAt_const (y := (0:ℝ))).eventually_lt continuous_norm.continuousAt h0]
      with y hy hy0
    rw [radial_partial hg cg hy hy0,radial_partial hw cw hy hy0,pointRec hg hy]
    dsimp [H,fluxCoeff]
    ring
  have nb : closedDisk R ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have pd {f : R2 → ℝ} (cf : ContDiffOn ℝ 2 f (closedDisk R)) :
      DifferentiableAt ℝ (partialDeriv i f) x := by
    have cfd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      (cf.contDiffAt nb).fderiv_right (by norm_num)
    exact (cfd.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  have hd := coeff_diff cg cw (sq_pos_of_pos h0) (by
    rw [Real.sqrt_sq (norm_nonneg x)]; exact mem_ball_zero_iff.mp hx)
  have dH := hd.hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have dcoord := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt (x := x)
  have prodD := (dcoord.const_mul 2).mul dH
  have e := congrArg (fun L : R2 →L[ℝ] ℝ => L (basisVec i)) (eq.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_fun_sub (pd cg) (g := fun y => g y * partialDeriv i w y) (((cg.contDiffAt nb).differentiableAt (by norm_num)).mul (pd cw)),
    show fderiv ℝ (fun y : R2 => 2*y i*H (‖y‖^2)) x = _ from prodD.fderiv] at e
  simp [basisVec,innerSL_apply_apply,EuclideanSpace.inner_single_right,EuclideanSpace.proj,
    EuclideanSpace.single,smul_eq_mul] at e
  exact e.trans (by ring)

/-- Pointwise spatial operator of the registered PDE, in conservative form
on every interior circle of positive radius. -/
theorem classical_radial_operator {R : ℝ} {g w : R2 → ℝ} (hg : IsRadial R g) (hw : IsRadial R w)
    (cg : ContDiffOn ℝ 2 g (closedDisk R)) (cw : ContDiffOn ℝ 2 w (closedDisk R))
    {x : R2} (hx : x ∈ disk R) (h0 : 0 < ‖x‖) :
    laplacian g x - chemotaxisDiv g w x =
      4 * deriv (fun q => q * fluxCoeff g w q) (‖x‖^2) := by
  have d := coeff_diff cg cw (sq_pos_of_pos h0) (by rw [Real.sqrt_sq (norm_nonneg x)]
                                                    exact mem_ball_zero_iff.mp hx)
  rw [laplacian,chemotaxisDiv,← Finset.sum_sub_distrib]
  simp_rw [flux_partial hg hw cg cw hx h0]
  rw [deriv_fun_mul (c := fun z : ℝ => z) (d := fluxCoeff g w) differentiableAt_id d]
  simp only [Fin.sum_univ_two,deriv_id'']
  have hs := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at hs
  linear_combination 4 * deriv (fluxCoeff g w) (‖x‖^2) * (hs.symm)


private def edgePoint (q : ℝ) := axis (Real.sqrt q)

private theorem edgeNorm (q : ℝ) : ‖edgePoint q‖ = Real.sqrt q := by
  simp [edgePoint,norm_axis,abs_of_nonneg (Real.sqrt_nonneg q)]

private theorem edgeCont : Continuous edgePoint := by unfold edgePoint axis; fun_prop

/-- Outward flux times circumference, divided by π. Its expression at the
origin and at the unit circle uses derivatives within the closed disk. -/
def boundaryFlux (g w : R2 → ℝ) (q : ℝ) :=
  let x := edgePoint q
  2 * (fderivWithin ℝ g (closedDisk 1) x x - g x * fderivWithin ℝ w (closedDisk 1) x x)

private theorem edgeInterior {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : edgePoint q ∈ disk 1 := by
  rw [disk,mem_ball_zero_iff,edgeNorm]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hq.2)

theorem flux_eq_profile {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    {g w : R2 → ℝ} (hg : IsRadial 1 g) (hw : IsRadial 1 w)
    (cg : ContDiffOn ℝ 2 g (closedDisk 1)) (cw : ContDiffOn ℝ 2 w (closedDisk 1)) :
    boundaryFlux g w q = 4 * (q * fluxCoeff g w q) := by
  have x := edgeInterior hq
  have hn : closedDisk 1 ∈ 𝓝 (edgePoint q) := mem_of_superset (isOpen_ball.mem_nhds x) ball_subset_closedBall
  have hp : 0 < ‖edgePoint q‖ := (edgeNorm q).symm ▸ Real.sqrt_pos.mpr hq.1
  dsimp only [boundaryFlux]
  rw [fderivWithin_of_mem_nhds hn, fderivWithin_of_mem_nhds hn, radial_fderiv hg cg x hp,
    radial_fderiv hw cw x hp, pointRec hg x]
  simp [innerSL_apply_apply,edgeNorm,Real.sq_sqrt hq.1.le,
    fluxCoeff]
  ring

private theorem diskIntegral_rep {R r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    {g : R2 → ℝ} (hg : IsRadial R g) :
    (∫ y in disk r, g y) / Real.pi = 2 * ∫ s in 0..r, s * trace R g s := by
  have e := setIntegral_congr_fun (μ := (volume : Measure R2)) (f := g)
    (g := fun y => trace R g ‖y‖) (show MeasurableSet (disk r) from measurableSet_ball)
    (fun _ hy => trace_recovers hrR hg hy)
  rw [e,radial_disk_integral _ hr]
  field_simp

private theorem eq_initial_of_zero_deriv {f : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hc : ContinuousOn f (Icc 0 s)) (hd : ∀ x ∈ Ioo 0 s, HasDerivAt f 0 x) :
    f s = f 0 := by
  rcases hs.eq_or_lt with e|h
  · rw [e]
  obtain ⟨z,hz,hv⟩ := exists_deriv_eq_slope f h hc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
  rw [(hd z hz).deriv,sub_zero] at hv
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hv.symm).resolve_right h.ne')

/-- A disk flux identity including the degenerate center and the physical
boundary. No differentiability of the squared-radius profile at zero is used. -/
theorem integrated_spatial_flux {g w d : R2 → ℝ}
    (hg : IsRadial 1 g) (hw : IsRadial 1 w) (hd : IsRadial 1 d)
    (cg : ContDiffOn ℝ 2 g (closedDisk 1)) (cw : ContDiffOn ℝ 2 w (closedDisk 1))
    (cd : ContinuousOn d (closedDisk 1))
    (gradg : ContinuousOn (fderivWithin ℝ g (closedDisk 1)) (closedDisk 1))
    (gradw : ContinuousOn (fderivWithin ℝ w (closedDisk 1)) (closedDisk 1))
    (pde : ∀ x ∈ disk 1, d x = laplacian g x - chemotaxisDiv g w x)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ x in disk (Real.sqrt s), d x) / Real.pi = boundaryFlux g w s := by
  let A := fun q : ℝ => (∫ x in disk (Real.sqrt q), d x) / Real.pi
  have maps : MapsTo edgePoint (Icc 0 s) (closedDisk 1) := by
    intro q hq
    simpa only [closedDisk,mem_closedBall,dist_zero_right,edgeNorm,Real.sqrt_le_one] using
      hq.2.trans hs.2
  have cJ : ContinuousOn (boundaryFlux g w) (Icc 0 s) := by
    unfold boundaryFlux
    exact continuousOn_const.mul (((gradg.clm_apply continuousOn_id).comp edgeCont.continuousOn maps).sub
      ((cg.continuousOn.comp edgeCont.continuousOn maps).mul
        ((gradw.clm_apply continuousOn_id).comp edgeCont.continuousOn maps)))
  have ct : Continuous (fun r : ℝ => r * trace 1 d r) :=
    continuous_id.mul (trace_continuous (by norm_num) cd)
  have cP : Continuous (fun r : ℝ => ∫ z in 0..r, z * trace 1 d z) :=
    continuous_iff_continuousAt.mpr fun r => (intervalIntegral.integral_hasDerivAt_right
      (ct.intervalIntegrable 0 r) ct.stronglyMeasurable.stronglyMeasurableAtFilter ct.continuousAt).continuousAt
  have cA : ContinuousOn A (Icc 0 s) :=
    (continuous_const.mul (cP.comp Real.continuous_sqrt)).continuousOn.congr
      fun q hq => diskIntegral_rep (Real.sqrt_nonneg q) (Real.sqrt_le_one.mpr (hq.2.trans hs.2)) hd
  have hconst := eq_initial_of_zero_deriv (f := fun q => A q - boundaryFlux g w q) hs.1
    (cA.sub cJ) (by
      intro q hq
      have qi : q ∈ Ioo (0:ℝ) 1 := ⟨hq.1,hq.2.trans_le hs.2⟩
      have xi := edgeInterior qi
      have pos := Real.sqrt_pos.mpr hq.1
      have hr : Real.sqrt q < 1 := by simpa [edgeNorm] using mem_ball_zero_iff.mp xi
      have dA := density_from_disk_mass hq.1 hr hd cd _ (edgeNorm q)
      have dH := coeff_diff cg cw hq.1 hr
      have dj := ((hasDerivAt_id q).mul dH.hasDerivAt).const_mul 4
      have loc : boundaryFlux g w =ᶠ[𝓝 q] (fun z => 4 * (z * fluxCoeff g w z)) :=
        (Ioo_mem_nhds qi.1 qi.2 : Ioo (0:ℝ) 1 ∈ 𝓝 q) |> fun hb =>
          Filter.mem_of_superset hb (fun _ hz => flux_eq_profile hz hg hw cg cw)
      have act := dA.sub (dj.congr_of_eventuallyEq loc)
      apply act.congr_deriv
      rw [pde _ xi,classical_radial_operator hg hw cg cw xi (by simpa [edgeNorm] using pos),
        edgeNorm,Real.sq_sqrt hq.1.le,deriv_fun_mul (c := fun z : ℝ => z) differentiableAt_id dH]
      simp)
  have a0 : A 0 = 0 := by simp [A,disk]
  have j0 : boundaryFlux g w 0 = 0 := by simp [boundaryFlux,edgePoint,axis]
  rw [a0,j0,sub_self] at hconst
  exact sub_eq_zero.mp hconst

theorem deriv_radial {f : R2 → ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h : ∀ τ ∈ Ici (0:ℝ), IsRadial 1 (fun x => f x τ)) :
    IsRadial 1 (fun x => deriv (f x) t) := by
  intro x hx y hy eq
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [eventually_gt_nhds ht] with τ hτ using h τ hτ.le x hx y hy eq

/-- For any registered classical solution on the unit disk, the time derivative
of the actual mass in each subdisk is its flux, including the full disk. -/
theorem classical_mass_flux {t q : ℝ} (ht : 0 < t) (hq : q ∈ Icc (0:ℝ) 1)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) :
    HasDerivAt (mass u (Real.sqrt q)) (boundaryFlux (fun y => u y t) (fun y => w y t) q) t := by
  obtain ⟨cu,_,_,_,_,_,cw,_,_,_,rad,_,pde,_,_⟩ := h
  obtain ⟨hcu,scu,gcu,_,td,dtc⟩ := cu
  have hd := diskIntegral_time (Real.sqrt_le_one.mpr hq.2) ht u (fun x τ => deriv (u x) τ) hcu dtc (by
    intro x hx τ hτ
    exact (((td x (ball_subset_closedBall hx)).contDiffAt (Ioi_mem_nhds hτ)).differentiableAt
      (by norm_num)).hasDerivAt)
  apply (hd.div_const Real.pi).congr_deriv
  apply integrated_spatial_flux (rad t ht.le).1 (rad t ht.le).2.2
    (deriv_radial ht (fun τ hτ => (rad τ hτ).1)) (scu t ht) (cw.2.1 t ht) (spaceSlice dtc ht)
  · exact gcu.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx,ht⟩
  · exact cw.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx,ht⟩
  · exact fun y hy => (pde y hy t ht).1
  · exact hq

/-- Unit-disk mass written in the coordinate q = radius squared. -/
def cum (f : R2 → ℝ → ℝ) (q t : ℝ) := mass f (Real.sqrt q) t

/-- The auxiliary signal at positive times. Its definition uses only the
time derivative supplied by the registered classical-solution predicate. -/
def signal (w : R2 → ℝ → ℝ) (x : R2) (t : ℝ) := deriv (w x) t + w x t

private theorem interior_profile_derivative {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    {g : R2 → ℝ} (hg : IsRadial 1 g) (cg : ContinuousOn g (closedDisk 1)) :
    HasDerivAt (fun s => (∫ x in disk (Real.sqrt s), g x) / Real.pi) (profile g q) q :=
  density_from_disk_mass hq.1 (by simpa [edgeNorm] using mem_ball_zero_iff.mp (edgeInterior hq))
    hg cg (edgePoint q) (edgeNorm q)

/-- For each positive time, the second derivative of a true disk mass
in q is the first derivative of its density profile away from the endpoints. -/
theorem curvature_from_disk_mass {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    {g : R2 → ℝ} (hg : IsRadial 1 g) (cg : ContinuousOn g (closedDisk 1)) :
    deriv (deriv (fun s => (∫ x in disk (Real.sqrt s), g x) / Real.pi)) q =
      deriv (profile g) q := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with s hs using
    (interior_profile_derivative hs hg cg).deriv

/-- Integrating the signal equation recovers the radial signal gradient
from the difference of two genuine disk masses. -/
theorem classical_signal_flux {q t : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (ht : 0 < t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) :
    cum (signal w) q t - cum v q t = boundaryFlux (fun x => w x t) (fun _ => 0) q := by
  obtain ⟨_,_,cv,_,_,_,cw,_,_,_,rad,_,pde,_,_⟩ := h
  let g := fun x => w x t
  let d := fun x => signal w x t - v x t
  have rg := (rad t ht.le).2.2
  have cg := cw.2.1 t ht
  have rv := (rad t ht.le).2.1
  have rt := deriv_radial ht (fun τ hτ => (rad τ hτ).2.2)
  have rd : IsRadial 1 d := by
    intro x hx y hy eq
    simp only [d,signal,rt x hx y hy eq,rg x hx y hy eq,rv x hx y hy eq]
  have cs : ContinuousOn (signal w · t) (closedDisk 1) :=
    (spaceSlice cw.2.2.2.2.2 ht).add (spaceSlice cw.1 ht)
  have cd := cs.sub (spaceSlice cv.1 ht)
  have hz : IsRadial 1 (fun _ : R2 => (0 : ℝ)) := fun _ _ _ _ _ => rfl
  have cz : ContDiffOn ℝ 2 (fun _ : R2 => (0 : ℝ)) (closedDisk 1) := contDiffOn_const
  have gz : ContinuousOn (fderivWithin ℝ (fun _ : R2 => (0 : ℝ)) (closedDisk 1)) (closedDisk 1) := by
    have e : fderivWithin ℝ (fun _ : R2 => (0 : ℝ)) (closedDisk 1) = fun _ => 0 := by
      funext x
      simp
    rw [e]
    exact continuousOn_const
  have eq := integrated_spatial_flux (g := g) (d := d) rg hz rd cg cz cd
    (cw.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx,ht⟩)) gz (by
      intro x hx
      have e := (pde x hx t ht).2.2
      simp [d,signal,g,chemotaxisDiv,partialDeriv] at e ⊢
      linarith) hq
  have i₁ := diskIntegrable (Real.sqrt_le_one.mpr hq.2) cs
  have i₂ := diskIntegrable (Real.sqrt_le_one.mpr hq.2) (spaceSlice cv.1 ht)
  change (∫ x in disk (Real.sqrt q), signal w x t - v x t) / Real.pi = _ at eq
  rw [integral_sub i₁ i₂, sub_div] at eq
  exact eq

/-- On an interior circle, the integrated signal equation determines the
gradient of the pheromone profile. -/
theorem classical_signal_gradient {q t : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (ht : 0 < t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) :
    cum (signal w) q t - cum v q t = 4 * q * deriv (profile (fun x => w x t)) q := by
  have eq := classical_signal_flux ⟨hq.1.le,hq.2.le⟩ ht h
  obtain ⟨_,_,_,_,_,_,cw,_,_,_,rad,_,_,_,_⟩ := h
  have hz : IsRadial 1 (fun _ : R2 => (0 : ℝ)) := fun _ _ _ _ _ => rfl
  rw [flux_eq_profile hq (rad t ht.le).2.2 hz (cw.2.1 t ht) contDiffOn_const] at eq
  have pz : profile (fun _ : R2 => (0:ℝ)) = (fun _ : ℝ => (0:ℝ)) := rfl
  simpa [fluxCoeff,pz,mul_assoc] using eq

/-- The first mass equation in the precise q-coordinate form needed for the
barrier comparison. All three cumulative functions are actual disk integrals. -/
theorem classical_cumulative_evolution {q t : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (ht : 0 < t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) :
    HasDerivAt (cum u q)
      (4 * q * deriv (deriv (fun s => cum u s t)) q +
       deriv (fun s => cum u s t) q * (cum v q t - cum (signal w) q t)) t := by
  have sig := classical_signal_gradient hq ht h
  have hd := classical_mass_flux ht ⟨hq.1.le,hq.2.le⟩ h
  obtain ⟨cu,_,_,_,_,_,cw,_,_,_,rad,_,_,_,_⟩ := h
  have ru := (rad t ht.le).1
  have c := spaceSlice cu.1 ht
  apply hd.congr_deriv
  rw [flux_eq_profile hq ru (rad t ht.le).2.2 (cu.2.1 t ht) (cw.2.1 t ht)]
  unfold cum mass
  rw [curvature_from_disk_mass hq ru c,(interior_profile_derivative hq ru c).deriv]
  change _ = _ + _ * (cum v q t - cum (signal w) q t)
  rw [show cum v q t - cum (signal w) q t = -(4 * q * deriv (profile (fun x => w x t)) q) by linarith [sig]]
  unfold fluxCoeff
  ring

/-- The physical boundary conditions give zero full-disk flux at every
positive time. -/
theorem full_mass_stationary {t : ℝ} (ht : 0 < t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) : HasDerivAt (mass u 1) 0 t := by
  have hd := classical_mass_flux (q := 1) ht ⟨by norm_num, le_rfl⟩ h
  rw [Real.sqrt_one] at hd
  apply hd.congr_deriv
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,bc,_⟩ := h
  have xb : edgePoint 1 ∈ boundaryCircle 1 := by simp [boundaryCircle,edgeNorm]
  obtain ⟨hn,hm⟩ := bc _ xb t ht
  simp only [outwardNormalDeriv,inv_one,one_smul] at hn hm
  simp [boundaryFlux,hn,hm]

/-- The actual cumulative mass is jointly continuous all the way to the
center, boundary and initial time. -/
theorem cumulative_continuous {f : R2 → ℝ → ℝ}
    (hc : ContinuousOn (fun p : R2 × ℝ => f p.1 p.2) (closedDisk 1 ×ˢ Ici 0))
    (hr : ∀ t ∈ Ici (0:ℝ), IsRadial 1 (fun x => f x t)) :
    ContinuousOn (fun p : ℝ × ℝ => cum f p.1 p.2) (Icc 0 1 ×ˢ Ici 0) := by
  let P := fun z : (ℝ × ℝ) × ℝ => (axis (min 1 (max 0 z.2)), max 0 z.1.2)
  have cP : Continuous P := by unfold P axis; fun_prop
  have mp : ∀ z, P z ∈ closedDisk 1 ×ˢ Ici 0 := by
    intro z
    refine ⟨?_,show 0 ≤ max 0 z.1.2 from le_max_left _ _⟩
    change dist (axis _) 0 ≤ 1
    rw [dist_zero_right,norm_axis,abs_of_nonneg (le_min (by norm_num) (le_max_left _ _))]
    exact min_le_left _ _
  let k := fun (p : ℝ × ℝ) (s : ℝ) => s * f (axis (min 1 (max 0 s))) (max 0 p.2)
  have ck : Continuous k.uncurry := continuous_snd.mul (hc.comp_continuous cP mp)
  have ci := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) ck (Real.continuous_sqrt.comp (continuous_fst (Y := ℝ)))
  apply ((continuous_const (y := (2:ℝ))).mul ci).continuousOn.congr
  intro p hp
  have htime : 0 ≤ p.2 := hp.2
  simpa [cum,mass,k,trace,max_eq_right htime] using
    diskIntegral_rep (Real.sqrt_nonneg p.1) (Real.sqrt_le_one.mpr hp.1.2) (hr p.2 hp.2)

/-- Conservation includes the initial instant, for which the registered
solution supplies continuity but does not require a classical time derivative. -/
theorem full_mass_conserved {t : ℝ} (ht : 0 ≤ t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) :
    mass u 1 t = (∫ x in disk 1, u₀ x) / Real.pi := by
  have hd := fun τ hτ => full_mass_stationary (t := τ) hτ h
  obtain ⟨_,cu,_,_,_,_,_,_,_,_,rad,_,_,_,ic⟩ := h
  have cc := cumulative_continuous cu (fun τ hτ => (rad τ hτ).1)
  have c : ContinuousOn (mass u 1) (Icc 0 t) := by
    simpa [Function.comp_def,cum] using cc.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun τ : ℝ => ((1:ℝ),τ)) (Icc 0 t) (Icc 0 1 ×ˢ Ici 0) from
        fun _ hτ => ⟨⟨by norm_num,le_rfl⟩,hτ.1⟩)
  have e := eq_initial_of_zero_deriv ht c (fun τ hτ => hd τ hτ.1)
  rw [e,mass]
  congr 1
  exact setIntegral_congr_fun measurableSet_ball (fun x hx => (ic x hx).1)

/-- Positivity and conservation give the uniform bound in the signal comparison. -/
theorem subdisk_mass_le_initial_total {q t : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (ht : 0 < t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) :
    cum u q t ≤ (∫ x in disk 1, u₀ x) / Real.pi := by
  rw [← full_mass_conserved ht.le h]
  obtain ⟨cu,_,_,_,_,_,_,_,_,_,_,pos,_,_,_⟩ := h
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply setIntegral_mono_set (diskIntegrable le_rfl (spaceSlice cu.1 ht))
  · filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (disk 1) from measurableSet_ball)]
      with x hx using (pos x (ball_subset_closedBall hx) t ht).1.le
  · exact Filter.Eventually.of_forall fun x hx => ball_subset_ball (Real.sqrt_le_one.mpr hq.2) hx

/-- Differentiation of the pheromone mass uses only first-order time
regularity. In particular, it also identifies W_t + W with the mass of z. -/
theorem classical_pheromone_mass {q t : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (ht : 0 < t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) :
    HasDerivAt (cum w q) (cum (signal w) q t - cum w q t) t := by
  obtain ⟨_,_,_,_,_,_,cw,_,_,_,_,_,_,_,_⟩ := h
  have hr := Real.sqrt_le_one.mpr hq.2
  have hd := diskIntegral_time hr ht w (fun x τ => deriv (w x) τ) cw.1 cw.2.2.2.2.2 (by
    intro x hx τ hτ
    exact (((cw.2.2.2.2.1 x (ball_subset_closedBall hx)).contDiffAt (Ioi_mem_nhds hτ)).differentiableAt
      (by norm_num)).hasDerivAt)
  apply (hd.div_const Real.pi).congr_deriv
  simp only [cum,mass,signal,integral_add (diskIntegrable hr (spaceSlice (f := fun x τ => deriv (w x) τ) cw.2.2.2.2.2 ht))
    (diskIntegrable hr (spaceSlice cw.1 ht)),add_div,add_sub_cancel_right]

/-- Closed evolution equation for the pheromone mass W on interior circles. -/
theorem classical_pheromone_evolution {q t : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (ht : 0 < t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) :
    HasDerivAt (cum w q) (4 * q * deriv (deriv (fun s => cum w s t)) q - cum w q t + cum v q t) t := by
  have hd := classical_pheromone_mass ⟨hq.1.le,hq.2.le⟩ ht h
  have e := classical_signal_gradient hq ht h
  obtain ⟨_,_,_,_,_,_,cw,_,_,_,rad,_,_,_,_⟩ := h
  have dr := curvature_from_disk_mass hq (rad t ht.le).2.2 (spaceSlice cw.1 ht)
  apply hd.congr_deriv
  change deriv (deriv (fun s => cum w s t)) q = _ at dr
  rw [dr]
  linarith

/-- At the full boundary the pheromone mass obeys the scalar relaxation law. -/
theorem full_pheromone_evolution {t : ℝ} (ht : 0 < t)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (h : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) :
    HasDerivAt (cum w 1) (cum v 1 t - cum w 1 t) t := by
  have hq : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hd := classical_pheromone_mass hq ht h
  have e := classical_signal_flux hq ht h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,bc,_⟩ := h
  have xb : edgePoint 1 ∈ boundaryCircle 1 := by simp [boundaryCircle,edgeNorm]
  have hn := (bc _ xb t ht).2
  simp only [outwardNormalDeriv,inv_one,one_smul] at hn
  have zero : boundaryFlux (fun x => w x t) (fun _ => 0) 1 = 0 := by
    simp [boundaryFlux,hn]
  rw [zero] at e
  exact hd.congr_deriv (by linarith)

/-- Interior spatial regularity of the mass profiles entering the comparison.
The physical profile does not have to be extended differentiably at q = 0. -/
theorem cumulative_smooth {g : R2 → ℝ} (hg : IsRadial 1 g)
    (cg : ContDiffOn ℝ 2 g (closedDisk 1)) :
    ContDiffOn ℝ 2 (fun s => (∫ x in disk (Real.sqrt s), g x) / Real.pi) (Ioo (0:ℝ) 1) := by
  let A := fun s => (∫ x in disk (Real.sqrt s), g x) / Real.pi
  have ider (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivAt A (profile g q) q :=
    interior_profile_derivative hq hg cg.continuousOn
  have hp : ContDiffOn ℝ 1 (profile g) (Ioo (0:ℝ) 1) := by
    intro q hq
    exact ((profile_smooth cg hq.1 (by simpa [edgeNorm] using mem_ball_zero_iff.mp (edgeInterior hq))).of_le
      (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mpr
  exact ⟨fun q hq => (ider q hq).differentiableAt.differentiableWithinAt,
    (fun bad => ((by decide : (1 : WithTop ℕ∞) ≠ ⊤) bad).elim), hp.congr (fun q hq => (ider q hq).deriv)⟩

/-- An exponential time difference of the nesting-population mass is bounded
by the flying population's initial total mass, even if the two initial densities differ. -/
theorem relaxation_increment_bound {q t h : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) (hh : 0 < h)
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (sol : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w) :
    Real.exp h * cum v q (t+h) - cum v q t ≤ (Real.exp h - 1) * ((∫ x in disk 1, u₀ x)/Real.pi) := by
  let M := (∫ x in disk 1, u₀ x)/Real.pi
  let F := fun τ => Real.exp τ * (cum v q τ - M)
  have hb := fun τ (hτ : 0 < τ) => subdisk_mass_le_initial_total hq hτ sol
  have hd := fun τ (hτ : 0 < τ) => classical_mass_relaxation (Real.sqrt_le_one.mpr hq.2) hτ sol
  obtain ⟨_,_,_,cv,_,_,_,_,_,_,rad,_,_,_,_⟩ := sol
  have cc := cumulative_continuous cv (fun τ hτ => (rad τ hτ).2.1)
  have c : ContinuousOn (cum v q) (Ici 0) := by
    simpa [Function.comp_def] using cc.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun τ : ℝ => (q,τ)) (Ici 0) (Icc 0 1 ×ˢ Ici 0) from fun _ hy => ⟨hq,hy⟩)
  have df (τ : ℝ) (hτ : 0 < τ) : HasDerivAt F (Real.exp τ * (cum u q τ - M)) τ := by
    apply ((Real.hasDerivAt_exp τ).mul ((hd τ hτ).sub_const M)).congr_deriv
    change _ * (cum v q τ - M) + _ * (cum u q τ - cum v q τ) = _
    ring
  have anti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (f := F) (convex_Ici 0) (Real.continuous_exp.continuousOn.mul (c.sub continuousOn_const))
    · intro τ hτ
      rw [interior_Ici] at hτ
      exact (df τ hτ).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Ici] at hτ
      rw [(df τ hτ).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hb τ hτ))
  have bound := anti (show t ∈ Ici 0 from ht) (show t+h ∈ Ici 0 from add_nonneg ht hh.le)
    (le_add_of_nonneg_right hh.le)
  change Real.exp (t+h) * _ ≤ Real.exp t * _ at bound
  rw [Real.exp_add,mul_assoc] at bound
  have lim := (mul_le_mul_iff_right₀ (Real.exp_pos t)).mp bound
  change _ ≤ _ * M
  linarith only [lim]

/-- Recover a first-derivative bound directly from upper bounds on positive
time increments. The unknown needs no second time derivative. -/
theorem signal_bound_of_increments {f : ℝ → ℝ} {t b z : ℝ} (hd : HasDerivAt f z t)
    (inc : ∀ h > 0, Real.exp h * f (t+h) - f t ≤ (Real.exp h - 1) * b) :
    z + f t ≤ b := by
  let F := fun τ => Real.exp τ * (f τ-b)
  have dF := (Real.hasDerivAt_exp t).mul (hd.sub_const b)
  have d : HasDerivAt F (Real.exp t * (z+f t-b)) t := dF.congr_deriv (by ring)
  have hdnonpos : Real.exp t * (z+f t-b) ≤ 0 := by
    apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp d).2)
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have pos : 0 < τ - t := sub_pos.mpr hτ
    have hb := inc (τ-t) pos
    rw [add_sub_cancel] at hb
    rw [slope_def_field]
    apply div_nonpos_of_nonpos_of_nonneg _ pos.le
    change Real.exp τ * (f τ-b) - Real.exp t * (f t-b) ≤ 0
    have ex : Real.exp τ = Real.exp t * Real.exp (τ-t) := by rw [← Real.exp_add,add_sub_cancel]
    rw [ex,mul_assoc]
    apply sub_nonpos.mpr
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
    linarith only [hb]
  have x : z+f t-b ≤ 0 := le_of_not_gt (fun hz => (not_lt_of_ge hdnonpos) (mul_pos (Real.exp_pos _) hz))
  linarith

/-- Lower bound for the supersolution residual of the first, initial-time
comparison. Here e represents exp(-t). -/
theorem initial_signal_residual {q M e : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    (hM : 0 ≤ M) (he : e ≤ 1) :
    0 ≤ M * Real.sqrt q - e*M*q + (1-e)*M*(1/Real.sqrt q-1) := by
  have a := Real.sqrt_pos.mpr hq.1
  have b := Real.sqrt_le_one.mpr hq.2.le
  have c : q ≤ Real.sqrt q := by nlinarith [Real.sq_sqrt hq.1.le,mul_nonneg a.le (sub_nonneg.mpr b)]
  have d : e*q ≤ Real.sqrt q := (mul_le_of_le_one_left hq.1.le he).trans c
  have j : 0 ≤ M*Real.sqrt q-e*M*q := by nlinarith only [mul_le_mul_of_nonneg_left d hM]
  have k : 1 ≤ 1/Real.sqrt q := (le_div_iff₀ a).mpr (by simpa using b)
  exact add_nonneg j (mul_nonneg (mul_nonneg (sub_nonneg.mpr he) hM) (sub_nonneg.mpr k))

end SogaDiskMass





end
end Mod_DiskMass

section Mod_SignalCap
noncomputable section

/-! Two parabolic comparisons for the cumulative pheromone mass in Soga's
unit disk. Only the first time derivative at positive times is used. -/
open Set Filter Topology MeasureTheory
open SogaDiskMass SogaComparison OMA.S_arxiv_2502_13411
namespace SogaSignalCap

private abbrev domain := Icc (0:ℝ) 1 ×ˢ Ici (0:ℝ)
private abbrev Y (q : ℝ) := 20 * Real.sqrt q
private abbrev L (f : ℝ → ℝ) (q : ℝ) := 4*q*deriv (deriv f) q

private theorem L_linear (a b : ℝ) {f g : ℝ → ℝ} {q : ℝ}
    (hf : ContDiffAt ℝ 2 f q) (hg : ContDiffAt ℝ 2 g q) :
    L (fun x => a*f x+b*g x) q = a*L f q+b*L g q := by
  have e : deriv (fun x => a*f x+b*g x) =ᶠ[𝓝 q] (fun x => a*deriv f x+b*deriv g x) := by
    filter_upwards [hf.eventually (by decide),hg.eventually (by decide)] with x hx hy
    exact (((hx.differentiableAt (by decide)).hasDerivAt.const_mul a).add
      ((hy.differentiableAt (by decide)).hasDerivAt.const_mul b)).deriv
  unfold L
  have hd := ((((hf.derivWithin (m:=1) (by decide)).differentiableAt (by decide)).hasDerivAt.const_mul a).add
    (((hg.derivWithin (m:=1) (by decide)).differentiableAt (by decide)).hasDerivAt.const_mul b)).deriv
  change deriv (fun y => a * deriv f y + b * deriv g y) q = _ at hd
  rw [e.deriv_eq,hd]
  ring

private theorem cmp (F : Field) (hc : ContinuousOn F domain)
    (edge : ∀ q ∈ Icc (0:ℝ) 1, ∀ t ≥ 0, q=0 ∨ q=1 ∨ t=0 → 0 ≤ F (q,t))
    (pde : ∀ q ∈ Ioo (0:ℝ) 1, ∀ t > 0, ∃ d,
      HasDerivAt (fun τ => F (q,τ)) d t ∧ L (fun x => F (x,t)) q - F (q,t) ≤ d) :
    ∀ q ∈ Icc (0:ℝ) 1, ∀ t ≥ 0, 0 ≤ F (q,t) := by
  intro q' hq' T hT
  have cc := hc.mono (prod_mono (Subset.rfl) (show Icc 0 T ⊆ Ici 0 from fun _ hx => hx.1))
  obtain ⟨⟨q,t⟩,hmn,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show (Strip T).Nonempty from ⟨(0,0),⟨by norm_num,by simpa⟩⟩) cc
  apply le_trans _ (hm (show (q',T) ∈ Strip T from ⟨hq',hT,le_rfl⟩))
  by_contra! hn
  have noedge : ¬(q=0 ∨ q=1 ∨ t=0) := fun hh => hn.not_ge (edge q hmn.1 t hmn.2.1 hh)
  have qi : q ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hmn.1.1 (fun x => noedge (Or.inl x.symm)),
      lt_of_le_of_ne hmn.1.2 (fun x => noedge (Or.inr (Or.inl x)))⟩
  have ti : 0 < t := lt_of_le_of_ne hmn.2.1 (fun x => noedge (Or.inr (Or.inr x.symm)))
  obtain ⟨d,hd,hineq⟩ := pde q qi t ti
  have tm := time_slope_at_min ti hmn.2.2 (f := fun τ => F (q,τ))
    (fun τ hτ => hm (show (q,τ) ∈ Strip T from ⟨hmn.1,hτ⟩)) hd
  have loc : IsLocalMin (fun x => F (x,t)) q :=
    (show IsMinOn (fun x => F (x,t)) (Icc 0 1) q from
      fun _ hx => hm (show (_,t) ∈ Strip T from ⟨hx,hmn.2⟩)).isLocalMin (Icc_mem_nhds qi.1 qi.2)
  have cs : ContinuousOn (fun x => F (x,t)) (Icc 0 1) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,ti.le⟩)
  have curv := curvature_at_min loc (cs.continuousAt (Icc_mem_nhds qi.1 qi.2))
  dsimp only [L] at hineq
  nlinarith only [hineq,tm,hn,mul_nonneg qi.1.le curv]

private theorem init_comparison (W V : ℝ → ℝ → ℝ)
    (cc : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) domain)
    (cs : ∀ q ∈ Ioo (0:ℝ) 1, ∀ t ≥ 0, ContDiffAt ℝ 2 (fun x => W x t) q)
    (evo : ∀ q ∈ Ioo (0:ℝ) 1, ∀ t > 0,
      HasDerivAt (W q) (L (fun x => W x t) q - W q t + V q t) t)
    (init : ∀ q ∈ Ioo (0:ℝ) 1, L (fun x => W x 0) q = 20*q - V q 0)
    (vb : ∀ q ∈ Ioo (0:ℝ) 1, ∀ t > 0,
      V q t ≤ Real.exp (-t)*V q 0 + (1-Real.exp (-t))*20)
    (edges : ∀ q ∈ Icc (0:ℝ) 1, ∀ t ≥ 0, q=0 ∨ q=1 →
      W q t ≤ Real.exp (-t)*W q 0 + (1-Real.exp (-t))*Y q) :
    ∀ q ∈ Icc (0:ℝ) 1, ∀ t ≥ 0,
      W q t ≤ Real.exp (-t)*W q 0 + (1-Real.exp (-t))*Y q := by
  let E := fun q t => Real.exp (-t)*W q 0 + (1-Real.exp (-t))*Y q
  let F : Field := fun p => E p.1 p.2 - W p.1 p.2
  have cW₀ : ContinuousOn (fun p : ℝ × ℝ => W p.1 0) domain :=
    cc.comp (continuous_fst.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp.1,show (0:ℝ) ≤ 0 from le_rfl⟩)
  have ce : Continuous (fun p : ℝ × ℝ => Real.exp (-p.2)) := by fun_prop
  have cy : Continuous (fun p : ℝ × ℝ => Y p.1) := by unfold Y; fun_prop
  apply fun q hq t ht => sub_nonneg.mp (cmp F
    (((ce.continuousOn.mul cW₀).add ((continuousOn_const.sub ce.continuousOn).mul cy.continuousOn)).sub cc)
    ?_ ?_ q hq t ht)
  · intro q hq t ht he
    rcases he with z|z|rfl
    · exact sub_nonneg.mpr (edges q hq t ht (Or.inl z))
    · exact sub_nonneg.mpr (edges q hq t ht (Or.inr z))
    · simp [F,E]
  · intro q hq t ht
    let e := Real.exp (-t)
    have de : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-e) t := by
      convert ((hasDerivAt_id t).neg.exp) using 1 <;> simp [e]
    have dE := ((de.mul_const (W q 0)).add (((hasDerivAt_const t (1:ℝ)).sub de).mul_const (Y q)))
    refine ⟨_,dE.sub (evo q hq t ht),?_⟩
    have c0 := cs q hq 0 le_rfl
    have ct := cs q hq t ht.le
    have cY : ContDiffAt ℝ 2 Y q := contDiffAt_const.mul (Real.contDiffAt_sqrt hq.1.ne')
    have cE : ContDiffAt ℝ 2 (fun x => E x t) q :=
      (contDiffAt_const.mul c0).add (contDiffAt_const.mul cY)
    have lf : L (fun x => F (x,t)) q = L (fun x => E x t) q - L (fun x => W x t) q := by
      simpa [F,sub_eq_add_neg] using L_linear 1 (-1) cE ct
    have leq := L_linear e (1-e) c0 cY
    change L (fun x => E x t) q = _ at leq
    have curY : L Y q = -20/Real.sqrt q := sqrt_cap_curvature hq.1
    rw [lf,leq,init q hq,curY]
    have re := initial_signal_residual (M:=20) hq (by norm_num) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
    have vs := vb q hq t ht
    dsimp only [e,Y,E,F]
    simp only [div_eq_mul_inv,one_mul] at re ⊢
    linarith only [re,vs]

/-- Propagate the initial-time bound to exponential increments starting at every
later time. Division by exp(h)-1 is confined to positive time steps. -/
private theorem increment_comparison (W V : ℝ → ℝ → ℝ)
    (cc : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) domain)
    (cs : ∀ q ∈ Ioo (0:ℝ) 1, ∀ t > 0, ContDiffAt ℝ 2 (fun x => W x t) q)
    (evo : ∀ q ∈ Ioo (0:ℝ) 1, ∀ t > 0,
      HasDerivAt (W q) (L (fun x => W x t) q - W q t + V q t) t)
    (vb : ∀ q ∈ Icc (0:ℝ) 1, ∀ t ≥ 0, ∀ h > 0,
      Real.exp h * V q (t+h) - V q t ≤ (Real.exp h - 1)*20)
    (edge : ∀ q ∈ Icc (0:ℝ) 1, ∀ t ≥ 0, ∀ h > 0, q=0 ∨ q=1 ∨ t=0 →
      Real.exp h * W q (t+h) - W q t ≤ (Real.exp h - 1)*Y q) :
    ∀ q ∈ Icc (0:ℝ) 1, ∀ t ≥ 0, ∀ h > 0,
      Real.exp h * W q (t+h) - W q t ≤ (Real.exp h - 1)*Y q := by
  intro q hq T hT h hh
  let a := Real.exp h
  let c := a-1
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_exp_iff.mpr hh)
  let H : Field := fun p => (a * W p.1 (p.2+h) - W p.1 p.2)/c
  let S : Field := fun p => (a * V p.1 (p.2+h) - V p.1 p.2)/c
  have shift : ContinuousOn (fun p : ℝ × ℝ => W p.1 (p.2+h)) (Strip T) :=
    cc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      (fun _ hp => ⟨hp.1,add_nonneg hp.2.1 hh.le⟩)
  have base := cc.mono (prod_mono (Subset.rfl) (show Icc 0 T ⊆ Ici 0 from fun _ hx => hx.1))
  have cont : ContinuousOn H (Strip T) := ((continuousOn_const.mul shift).sub base).div_const c
  have ep : ∀ p ∈ Strip T, p.1=0 ∨ p.1=1 ∨ p.2=0 → H p ≤ Y p.1 := by
    intro p hp he
    exact (div_le_iff₀ hc).mpr (by simpa [a,c,mul_comm] using edge _ hp.1 _ hp.2.1 h hh he)
  have sol := signal_cap hT H S cont ep (by
    intro x hx t ht
    have ts := add_pos ht.1 hh
    have ft := cs x hx t ht.1
    have fs := cs x hx (t+h) ts
    have sm : ContDiffAt ℝ 2 (fun r => H (r,t)) x :=
      ((contDiffAt_const.mul fs).sub ft).div_const c
    have hb := vb x ⟨hx.1.le,hx.2.le⟩ t ht.1.le h hh
    refine ⟨(div_le_iff₀ hc).mpr (by simpa [a,c,mul_comm] using hb), sm, ?_⟩
    have ds := ((evo x hx (t+h) ts).comp t ((hasDerivAt_id t).add_const h))
    have dt := evo x hx t ht.1
    have cur : L (fun r => H (r,t)) x =
        (a * L (fun r => W r (t+h)) x - L (fun r => W r t) x)/c := by
      have heq : (fun r => H (r,t)) =
          (fun r => (a/c)*W r (t+h) + (-1/c)*W r t) := by funext r; dsimp [H]; ring
      rw [heq,L_linear _ _ fs ft]
      ring
    apply HasDerivAt.congr_deriv (((ds.const_mul a).sub dt).div_const c)
    change _ = L (fun r => H (r,t)) x - H (x,t) + S (x,t)
    rw [cur]
    dsimp only [H,S, id_eq]
    ring)
  have bd := (div_le_iff₀ hc).mp (sol (q,T) ⟨hq,hT,le_rfl⟩)
  simpa [a,c,mul_comm] using bd

private theorem relax_formula {f : ℝ → ℝ} {b : ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt f (b-f t) t) {t : ℝ} (ht : 0 ≤ t) :
    f t = b + Real.exp (-t)*(f 0-b) := by
  let R := fun s => f s - (b + Real.exp (-s)*(f 0-b))
  have c : ContinuousOn R (Ici 0) := hc.sub (by
    apply Continuous.continuousOn
    fun_prop)
  have e := zero_relaxation (R:=R) c (by simp [R]) (by
    intro s hs
    have d : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
      convert ((hasDerivAt_id s).neg.exp) using 1 <;> simp
    exact ((hd s hs).sub ((hasDerivAt_const s b).add (d.mul_const (f 0-b)))).congr_deriv
      (by dsimp [R]; ring)) t ht
  exact sub_eq_zero.mp e

private theorem unweight {t x y b : ℝ} (h : Real.exp t*x-y ≤ (Real.exp t-1)*b) :
    x ≤ Real.exp (-t)*y + (1-Real.exp (-t))*b := by
  have ex : Real.exp (-t)*Real.exp t=1 := by rw [← Real.exp_add]; simp
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-t)).le
  nlinarith only [hh,congrArg (· * x) ex,congrArg (· * b) ex]

private theorem reweight {t x y b : ℝ} (h : x ≤ Real.exp (-t)*y + (1-Real.exp (-t))*b) :
    Real.exp t*x-y ≤ (Real.exp t-1)*b := by
  have ex : Real.exp t*Real.exp (-t)=1 := by rw [← Real.exp_add]; simp
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos t).le
  nlinarith only [hh,congrArg (· * y) ex,congrArg (· * b) ex]

/-- The signal in the actual radial drift is bounded by 20 sqrt(q) at all
positive times, provided the initial mass profiles satisfy the displayed
smoothness, curvature and total-mass conditions. Existence is a hypothesis. -/
theorem classical_signal_cap_of_initial_mass
    {u₀ v₀ w₀ : R2 → ℝ} {u v w : R2 → ℝ → ℝ}
    (sol : IsRadialClassicalSolution 1 u₀ v₀ w₀ u v w)
    (massU : (∫ x in disk 1, u₀ x)/Real.pi = 20)
    (massV : cum v 1 0 = 20)
    (smooth0 : ContDiffOn ℝ 2 (fun q => cum w q 0) (Ioo (0:ℝ) 1))
    (initial : ∀ q ∈ Ioo (0:ℝ) 1,
      4*q*deriv (deriv (fun x => cum w x 0)) q = 20*q-cum v q 0) :
    ∀ q ∈ Icc (0:ℝ) 1, ∀ t > 0, cum (signal w) q t ≤ 20*Real.sqrt q := by
  let W := cum w
  let V := cum v
  obtain ⟨_,_,_,cv,_,_,cw,ctw,_,_,rad,_,_,_,_⟩ := id sol
  have cc := cumulative_continuous ctw (fun t ht => (rad t ht).2.2)
  have cV := cumulative_continuous cv (fun t ht => (rad t ht).2.1)
  have slice (A : ℝ → ℝ → ℝ) (ca : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) domain) :
      ContinuousOn (A 1) (Ici 0) :=
    ca.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨show (1:ℝ) ∈ Icc 0 1 from ⟨by norm_num,le_rfl⟩,ht⟩)
  have v1 (t : ℝ) (ht : 0 ≤ t) : V 1 t = 20 := by
    have dv (s : ℝ) (hs : 0 < s) : HasDerivAt (V 1) (20-V 1 s) s := by
      have h := classical_mass_relaxation (r:=1) (R:=1) le_rfl hs sol
      rw [full_mass_conserved hs.le sol,massU] at h
      change HasDerivAt (mass v (Real.sqrt 1)) (20-mass v (Real.sqrt 1) s) s
      simpa only [Real.sqrt_one] using h
    simpa [V,massV] using relax_formula (slice V cV) dv ht
  have w1 (t : ℝ) (ht : 0 ≤ t) : W 1 t = 20+Real.exp (-t)*(W 1 0-20) :=
    relax_formula (slice W cc) (fun s hs => (full_pheromone_evolution hs sol).congr_deriv
      (by change V 1 s-W 1 s=20-W 1 s; rw [v1 s hs.le])) ht
  have w0 (t : ℝ) : W 0 t = 0 := by simp [W,cum,mass,disk]
  have vb (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : 0 ≤ t) (h : ℝ) (hh : 0 < h) :
      Real.exp h * V q (t+h)-V q t ≤ (Real.exp h-1)*20 := by
    simpa only [massU,V] using relaxation_increment_bound hq ht hh sol
  have reg (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) (t : ℝ) (ht : 0 ≤ t) :
      ContDiffAt ℝ 2 (fun x => W x t) q := by
    rcases ht.eq_or_lt with rfl|ht
    · exact smooth0.contDiffAt (isOpen_Ioo.mem_nhds hq)
    · exact (cumulative_smooth (rad t ht.le).2.2 (cw.2.1 t ht)).contDiffAt (isOpen_Ioo.mem_nhds hq)
  have evo (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (W q) (L (fun x => W x t) q - W q t + V q t) t :=
    classical_pheromone_evolution hq ht sol
  have upper := init_comparison W V cc reg evo initial
    (fun q hq t ht => unweight (by simpa using vb q ⟨hq.1.le,hq.2.le⟩ 0 le_rfl t ht)) (by
      intro q _ t ht he
      rcases he with rfl|rfl
      · simp [w0,Y]
      · rw [w1 t ht]
        simp [Y]
        linarith)
  have inc := increment_comparison W V cc (fun q hq t ht => reg q hq t ht.le) evo vb (by
    intro q hq t ht h hh he
    rcases he with rfl|rfl|rfl
    · simp [w0,Y]
    · have e : Real.exp h * Real.exp (-(t+h)) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [w1 (t+h) (add_nonneg ht hh.le),w1 t ht]
      simp only [Y,Real.sqrt_one,mul_one]
      nlinarith only [congrArg (· * (W 1 0-20)) e]
    · simpa using reweight (upper q hq h hh.le))
  intro q hq t ht
  have bound := signal_bound_of_increments (classical_pheromone_mass hq ht sol) (inc q hq t ht.le)
  simpa using bound


end SogaSignalCap
end
end Mod_SignalCap

section Mod_InitialData
noncomputable section

/-! An explicit smooth initial triple for the radial barrier comparison.
All disk masses are normalized by π. -/
open Set Filter Topology MeasureTheory Metric
open OMA.S_arxiv_2502_13411 SogaDiskMass SogaBarrier
namespace SogaInitialData

private abbrev d : ℝ := a₀
private theorem dpos : 0 < d := by norm_num [d,a₀]

def populationMass (q : ℝ) := 20*(1+d)*q/(q+d)
def densityAt (q : ℝ) := 20*(1+d)*d/(q+d)^2
def pheromoneAt (q : ℝ) := 11+5*(q-(1+d)*Real.log (q+d))

def density (x : R2) := densityAt (‖x‖^2)
def pheromone (x : R2) := pheromoneAt (‖x‖^2)

private theorem dp {q : ℝ} (hq : 0 ≤ q) : HasDerivAt populationMass (densityAt q) q := by
  have hp := add_pos_of_nonneg_of_pos hq dpos
  apply (((hasDerivAt_id q).const_mul (20*(1+d))).div ((hasDerivAt_id q).add_const d) hp.ne').congr_deriv
  dsimp [densityAt]
  ring

private theorem dw {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt pheromoneAt (5*(q-1)/(q+d)) q := by
  have hp := add_pos_of_nonneg_of_pos hq dpos
  apply ((hasDerivAt_const q (11:ℝ)).add (((hasDerivAt_id q).sub
    ((((hasDerivAt_id q).add_const d).log hp.ne').const_mul (1+d))).const_mul 5)).congr_deriv
  dsimp
  field_simp
  ring

private theorem regular_density : ContDiff ℝ 2 density := by
  have h : ContDiff ℝ 2 (fun x : R2 => ‖x‖^2) := contDiff_norm_sq ℝ
  exact contDiff_const.div ((h.add contDiff_const).pow 2)
    (fun x => pow_ne_zero 2 (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) dpos).ne')
private theorem regular_pheromone : ContDiff ℝ 2 pheromone := by
  have h : ContDiff ℝ 2 (fun x : R2 => ‖x‖^2) := contDiff_norm_sq ℝ
  have l := (h.add (contDiff_const (c:=d))).log
    (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) dpos).ne')
  exact contDiff_const.add (contDiff_const.mul (h.sub (contDiff_const.mul l)))

/-- The two equal population densities and the pheromone profile meet all
registered initial regularity, radiality and sign requirements. -/
theorem valid_data : IsValidRadialInitialData 1 density density pheromone := by
  have rd : IsRadial 1 density := fun _ _ _ _ e => by simp only [density,e]
  have rw' : IsRadial 1 pheromone := fun _ _ _ _ e => by simp only [pheromone,e]
  have pos (x : R2) : 0 < density x := by
    unfold density densityAt
    have hδ := dpos
    positivity
  refine ⟨rd,rd,rw',regular_density.continuous.continuousOn,fun x _ => (pos x).le,
    ⟨0, by simp [disk],(pos _).ne'⟩,(regular_density.of_le (by norm_num)).contDiffOn,
    fun x _ => (pos x).le,regular_pheromone.contDiffOn,?_⟩
  intro x hx
  have hr : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hq : ‖x‖^2 ≤ 1 := by nlinarith [sq_nonneg ‖x‖,norm_nonneg x]
  have hl := Real.log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) dpos)
  have hh : Real.log (‖x‖^2+d) ≤ 1 := by norm_num [d,a₀] at hl; linarith
  have hb := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+d by linarith [dpos])
  unfold pheromone pheromoneAt
  norm_num [d,a₀] at hb ⊢
  nlinarith [sq_nonneg ‖x‖]

/-- Exact integral for every radius, including both endpoints of the disk. -/
theorem disk_population {q : ℝ} (hq : 0 ≤ q) :
    (∫ x in disk (Real.sqrt q), density x)/Real.pi = populationMass q := by
  let f := fun s : ℝ => s*densityAt (s^2)
  have cf : Continuous f := by
    unfold f densityAt
    have hδ := dpos
    fun_prop (disch := first | positivity | intro x; positivity)
  have hd (s : ℝ) : HasDerivAt (fun y : ℝ => populationMass (y^2)/2) (f s) s := by
    have ds : HasDerivAt (fun y : ℝ => y^2) (2*s) s := by
      simpa using hasDerivAt_pow 2 s
    exact (((dp (sq_nonneg s)).comp (h:=fun y : ℝ => y^2) s ds).div_const 2).congr_deriv (by dsimp [f]; ring)
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0:ℝ) (Real.sqrt q)) => hd s) (cf.intervalIntegrable _ _)
  have polar := radial_disk_integral (fun s => densityAt (s^2)) (Real.sqrt_nonneg q)
  change (∫ x in disk (Real.sqrt q), density x) = 2*Real.pi*(∫ s in 0..Real.sqrt q,f s) at polar
  rw [polar,integ,Real.sq_sqrt hq]
  have zero : populationMass (0^2) = 0 := by simp [populationMass]
  rw [zero]
  field_simp
  ring

/-- The explicit initial mass dominates both pieces of the lower barrier.
The second inequality holds all the way to the physical boundary. -/
theorem initial_barrier {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    amp a₀ * core q a₀ ≤ populationMass q ∧
    (s ≤ q → 20-K*a₀*(1-q) ≤ populationMass q) := by
  have hp := add_pos_of_nonneg_of_pos hq.1 dpos
  have hp₂ := add_pos_of_nonneg_of_pos (sq_nonneg q) dpos
  have hc : amp a₀ ≤ 20 := by norm_num [amp,a₀,s,K]
  constructor
  · have hcore : core q a₀ ≤ q/(q+d) := by
      apply (div_le_div_iff₀ hp₂ hp).mpr
      nlinarith only [mul_nonneg (mul_nonneg hq.1 dpos.le) (sub_nonneg.mpr hq.2)]
    calc
      _ ≤ 20 * core q a₀ := mul_le_mul_of_nonneg_right hc (div_nonneg (sq_nonneg q) hp₂.le)
      _ ≤ 20 * (q/(q+d)) := mul_le_mul_of_nonneg_left hcore (by norm_num)
      _ ≤ populationMass q := by
        unfold populationMass
        rw [← mul_div_assoc,div_le_div_iff_of_pos_right hp]
        nlinarith only [mul_nonneg hq.1 dpos.le]
  · intro hs
    apply (le_div_iff₀ hp).mpr
    have left : 20 ≤ K*(q+d) := by norm_num [s,K,d,a₀] at hs ⊢; linarith
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) dpos.le) (sub_nonneg.mpr left)
    linarith only [h]

/-- On the initial pheromone profile, the elliptic compatibility identity is
a consequence of a one-variable derivative of an explicit logarithm. -/
theorem initial_curvature {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    4*q*deriv (deriv (fun s => (∫ x in disk (Real.sqrt s), pheromone x)/Real.pi)) q =
    20*q-populationMass q := by
  have radial := valid_data.2.2.1
  have he : profile pheromone =ᶠ[𝓝 q] pheromoneAt := by
    filter_upwards [eventually_gt_nhds hq.1] with y hy
    change pheromoneAt (‖Real.sqrt y • basisVec 0‖^2) = pheromoneAt y
    simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg y),basisVec,
      EuclideanSpace.single,Real.sq_sqrt hy.le]
  rw [curvature_from_disk_mass hq radial regular_pheromone.continuous.continuousOn,
    he.deriv_eq,(dw hq.1.le).deriv]
  unfold populationMass
  have hp := add_pos_of_nonneg_of_pos hq.1.le dpos
  generalize d = a at hp ⊢
  field_simp
  ring

private theorem cumulative_initial (g : R2 → ℝ → ℝ) (g₀ : R2 → ℝ) (hi : ∀ x ∈ disk 1, g x 0 = g₀ x)
    (q : ℝ) (hq : q ≤ 1) :
    cum g q 0 = (∫ x in disk (Real.sqrt q), g₀ x)/Real.pi := by
  unfold cum mass
  congr 1
  exact setIntegral_congr_fun measurableSet_ball (fun x hx =>
    hi x (ball_subset_ball (Real.sqrt_le_one.mpr hq) hx))

/-- Both cumulative populations dominate the same initial barrier on the
whole disk, including its seam and the two endpoints. -/
theorem initial_comparison_for_data {u v w : R2 → ℝ → ℝ}
    (sol : IsRadialClassicalSolution 1 density density pheromone u v w)
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    let b := if q ≤ s then amp a₀ * core q a₀ else 20-K*a₀*(1-q)
    b ≤ cum u q 0 ∧ b ≤ cum v q 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ic⟩ := sol
  have hu := cumulative_initial u density (fun x hx => (ic x hx).1) q hq.2
  have hv := cumulative_initial v density (fun x hx => (ic x hx).2.1) q hq.2
  rw [disk_population hq.1] at hu hv
  rw [hu,hv]
  have hb := initial_barrier hq
  split_ifs with hqs
  · exact ⟨hb.1,hb.1⟩
  · exact ⟨hb.2 (le_of_not_ge hqs),hb.2 (le_of_not_ge hqs)⟩

/-- For the explicit data, the registered positive radial classical solution
alone implies the cap for the precise signal used by the flight equation. -/
theorem signal_cap_for_data {u v w : R2 → ℝ → ℝ}
    (sol : IsRadialClassicalSolution 1 density density pheromone u v w) :
    ∀ q ∈ Icc (0:ℝ) 1, ∀ t > 0, cum (signal w) q t ≤ 20*Real.sqrt q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ic⟩ := id sol
  have iv := cumulative_initial v density (fun x hx => (ic x hx).2.1)
  have iw := cumulative_initial w pheromone (fun x hx => (ic x hx).2.2)
  have m : populationMass 1 = 20 := by norm_num [populationMass,d,a₀]
  have mm := disk_population (q:=1) (by norm_num)
  apply SogaSignalCap.classical_signal_cap_of_initial_mass sol
  · simpa only [Real.sqrt_one,m] using mm
  · rw [iv 1 le_rfl,mm,m]
  · exact (cumulative_smooth valid_data.2.2.1 regular_pheromone.contDiffOn).congr
      (fun q hq => iw q hq.2.le)
  · intro q hq
    have ew : (fun x => cum w x 0) =ᶠ[𝓝 q]
        (fun s => (∫ x in disk (Real.sqrt s), pheromone x)/Real.pi) := by
      filter_upwards [eventually_lt_nhds hq.2] with x hx using iw x hx.le
    rw [ew.deriv.deriv_eq, iv q hq.2.le, disk_population hq.1.le, initial_curvature hq]

end SogaInitialData

end
end Mod_InitialData

section Mod_CompatibleData
noncomputable section

/-! Neumann-compatible witnesses for Soga's radial concentration argument.
The perturbation of the cumulative population is k q (1-q)^2. Its slope
correction at the rim exactly cancels the original normal derivative. -/
open Set Filter Topology MeasureTheory Metric
open OMA.S_arxiv_2502_13411 SogaDiskMass SogaBarrier
namespace SogaCompatibleData

private abbrev d : ℝ := a₀
private theorem dpos : 0 < d := by norm_num [d,a₀]
def k : ℝ := 20*d/(1+d)^2
private theorem kpos : 0 < k := by norm_num [k,d,a₀]

def populationMass (q : ℝ) := SogaInitialData.populationMass q + k*q*(1-q)^2
def densityAt (q : ℝ) := SogaInitialData.densityAt q + k*(1-4*q+3*q^2)
def pheromoneAt (q : ℝ) := SogaInitialData.pheromoneAt q + k*(1-q)^3/12
def density (x : R2) := densityAt (‖x‖^2)
def pheromone (x : R2) := pheromoneAt (‖x‖^2)

private theorem dp {q : ℝ} (hq : 0 ≤ q) : HasDerivAt populationMass (densityAt q) q := by
  have hp := add_pos_of_nonneg_of_pos hq dpos
  have i := hasDerivAt_id q
  have j := (hasDerivAt_const q (1:ℝ)).sub i
  apply (((i.const_mul (20*(1+d))).div (i.add_const d) hp.ne').add
    ((i.const_mul k).mul (j.pow 2))).congr_deriv
  dsimp [densityAt,SogaInitialData.densityAt]
  ring

private theorem dw {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt pheromoneAt (5*(q-1)/(q+d)-k*(1-q)^2/4) q := by
  have hp := add_pos_of_nonneg_of_pos hq dpos
  have i := hasDerivAt_id q
  have raw := (hasDerivAt_const q (11:ℝ)).add
    ((i.sub (((i.add_const d).log hp.ne').const_mul (1+d))).const_mul 5)
  have j := (hasDerivAt_const q (1:ℝ)).sub i
  apply (raw.add (((j.pow 3).const_mul k).div_const 12)).congr_deriv
  dsimp
  field_simp
  ring

private theorem dslope_one : HasDerivAt densityAt 0 1 := by
  have i := hasDerivAt_id (1:ℝ)
  have hp : (1+d)^2 ≠ 0 := by have := dpos; positivity
  have b := (hasDerivAt_const (1:ℝ) (20*(1+d)*d)).div ((i.add_const d).pow 2) hp
  have c := (((hasDerivAt_const (1:ℝ) (1:ℝ)).sub (i.const_mul 4)).add
    ((i.pow 2).const_mul 3)).const_mul k
  apply (b.add c).congr_deriv
  norm_num [k,d,a₀]

private theorem normal_of_flat_profile {f : ℝ → ℝ} (hf : HasDerivAt f 0 1)
    {x : R2} (hx : x ∈ boundaryCircle 1) :
    outwardNormalDeriv 1 (fun y => f (‖y‖^2)) x = 0 := by
  have hn : ‖x‖ = 1 := by simpa [boundaryCircle, mem_sphere] using hx
  have hi : (interior (closedDisk 1)).Nonempty :=
    ⟨0, (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall) (mem_ball_self (by norm_num : (0:ℝ)<1))⟩
  have uniq := uniqueDiffOn_convex (convex_closedBall (0:R2) 1) hi
  have hmem : x ∈ closedDisk 1 := by simp [closedDisk,mem_closedBall,hn] 
  have h : HasDerivAt f 0 (‖x‖^2) := by simpa [hn] using hf
  have df := (h.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).hasFDerivWithinAt
    (s:=closedDisk 1)
  change (fderivWithin ℝ (f ∘ (fun y : R2 => ‖y‖^2)) (closedDisk 1) x) (1⁻¹ • x) = 0
  rw [df.fderivWithin (uniq x hmem)]
  simp

/-- Both normal derivatives are zero in the definition used by the registered statement. -/
theorem initial_neumann {x : R2} (hx : x ∈ boundaryCircle 1) :
    outwardNormalDeriv 1 density x = 0 ∧ outwardNormalDeriv 1 pheromone x = 0 := by
  constructor
  · exact normal_of_flat_profile dslope_one hx
  · apply normal_of_flat_profile (f:=pheromoneAt) _ hx
    simpa using (dw (q:=1) (by norm_num))

/-- The data are smooth across the entire closed disk. -/
theorem regular_data : ContDiff ℝ ⊤ density ∧ ContDiff ℝ ⊤ pheromone := by
  have h : ContDiff ℝ ⊤ (fun x : R2 => ‖x‖^2) := contDiff_norm_sq ℝ
  have hn := fun x : R2 => (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) dpos).ne'
  have b : ContDiff ℝ ⊤ SogaInitialData.density := contDiff_const.div
    ((h.add contDiff_const).pow 2) (fun x => pow_ne_zero 2 (hn x))
  have l := (h.add (contDiff_const (c:=d))).log hn
  have w : ContDiff ℝ ⊤ SogaInitialData.pheromone :=
    contDiff_const.add (contDiff_const.mul (h.sub (contDiff_const.mul l)))
  exact ⟨b.add (contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul h)).add
    (contDiff_const.mul (h.pow 2)))), w.add ((contDiff_const.mul ((contDiff_const.sub h).pow 3)).div_const 12)⟩

private theorem density_pos {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : 0 < densityAt q := by
  have hp := add_pos_of_nonneg_of_pos hq.1 dpos
  have hd : 0 < 1+d := by linarith [dpos]
  have hsq : (q+d)^2 ≤ (1+d)^2 := by nlinarith [sq_le_sq' (by linarith) (show q+d ≤ 1+d by linarith [hq.2])]
  have base : k ≤ SogaInitialData.densityAt q := by
    unfold k SogaInitialData.densityAt
    change 20*d/(1+d)^2 ≤ 20*(1+d)*d/(q+d)^2
    calc
      _ ≤ 20*d/(q+d)^2 := div_le_div_of_nonneg_left (by have := dpos; positivity) (sq_pos_of_pos hp) hsq
      _ ≤ _ := (div_le_div_iff_of_pos_right (sq_pos_of_pos hp)).mpr (by nlinarith [sq_nonneg d])
  unfold densityAt
  nlinarith only [base,kpos,mul_nonneg kpos.le (sq_nonneg (3*q-2))]

theorem valid_data : IsValidRadialInitialData 1 density density pheromone := by
  have rd : IsRadial 1 density := fun _ _ _ _ e => by simp only [density,e]
  have rw' : IsRadial 1 pheromone := fun _ _ _ _ e => by simp only [pheromone,e]
  have pos {x : R2} (hx : x ∈ disk 1) : 0 < density x := by
    have h := mem_ball_zero_iff.mp hx
    exact density_pos ⟨sq_nonneg _,by nlinarith [norm_nonneg x]⟩
  refine ⟨rd,rd,rw',regular_data.1.continuous.continuousOn,fun _ hx => (pos hx).le,
    ⟨0, by simp [disk],(pos (x:=0) (by simp [disk])).ne'⟩,
    (regular_data.1.of_le le_top).contDiffOn,fun _ hx => (pos hx).le,
    (regular_data.2.of_le le_top).contDiffOn,?_⟩
  intro x hx
  have h := mem_ball_zero_iff.mp hx
  have hq : 0 ≤ 1-‖x‖^2 := by nlinarith [norm_nonneg x]
  change 0 ≤ SogaInitialData.pheromone x + k*(1-‖x‖^2)^3/12
  exact add_nonneg (SogaInitialData.valid_data.2.2.2.2.2.2.2.2.2 x hx) (by have := kpos; positivity)
/-- Exact integral for every radius, including both endpoints of the disk. -/
theorem disk_population {q : ℝ} (hq : 0 ≤ q) :
    (∫ x in disk (Real.sqrt q), density x)/Real.pi = populationMass q := by
  let f := fun s : ℝ => s*densityAt (s^2)
  have cf : Continuous f := by
    unfold f densityAt SogaInitialData.densityAt
    have hδ := dpos
    fun_prop (disch := first | positivity | intro x; positivity)
  have hd (s : ℝ) : HasDerivAt (fun y : ℝ => populationMass (y^2)/2) (f s) s := by
    have ds : HasDerivAt (fun y : ℝ => y^2) (2*s) s := by
      simpa using hasDerivAt_pow 2 s
    exact (((dp (sq_nonneg s)).comp (h:=fun y : ℝ => y^2) s ds).div_const 2).congr_deriv (by dsimp [f]; ring)
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0:ℝ) (Real.sqrt q)) => hd s) (cf.intervalIntegrable _ _)
  have polar := radial_disk_integral (fun s => densityAt (s^2)) (Real.sqrt_nonneg q)
  change (∫ x in disk (Real.sqrt q), density x) = 2*Real.pi*(∫ s in 0..Real.sqrt q,f s) at polar
  rw [polar,integ,Real.sq_sqrt hq]
  have zero : populationMass (0^2) = 0 := by simp [populationMass,SogaInitialData.populationMass]
  rw [zero]
  field_simp
  ring

theorem initial_barrier {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    amp a₀ * core q a₀ ≤ populationMass q ∧
    (s ≤ q → 20-K*a₀*(1-q) ≤ populationMass q) := by
  have lift : SogaInitialData.populationMass q ≤ populationMass q :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg kpos.le hq.1) (sq_nonneg _))
  have old := SogaInitialData.initial_barrier hq
  exact ⟨old.1.trans lift,fun h => (old.2 h).trans lift⟩

/-- On the initial pheromone profile, the elliptic compatibility identity is
a consequence of a one-variable derivative of an explicit logarithm. -/
theorem initial_curvature {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    4*q*deriv (deriv (fun s => (∫ x in disk (Real.sqrt s), pheromone x)/Real.pi)) q =
    20*q-populationMass q := by
  have radial := valid_data.2.2.1
  have he : profile pheromone =ᶠ[𝓝 q] pheromoneAt := by
    filter_upwards [eventually_gt_nhds hq.1] with y hy
    change pheromoneAt (‖Real.sqrt y • basisVec 0‖^2) = pheromoneAt y
    simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg y),basisVec,
      EuclideanSpace.single,Real.sq_sqrt hy.le]
  rw [curvature_from_disk_mass hq radial regular_data.2.continuous.continuousOn,
    he.deriv_eq,(dw hq.1.le).deriv]
  unfold populationMass SogaInitialData.populationMass
  have hp := add_pos_of_nonneg_of_pos hq.1.le dpos
  change 4*q*(5*(q-1)/(q+d)-k*(1-q)^2/4) = 20*q-(20*(1+d)*q/(q+d)+k*q*(1-q)^2)
  generalize d = a at hp ⊢
  field_simp
  ring

private theorem cumulative_initial (g : R2 → ℝ → ℝ) (g₀ : R2 → ℝ) (hi : ∀ x ∈ disk 1, g x 0 = g₀ x)
    (q : ℝ) (hq : q ≤ 1) :
    cum g q 0 = (∫ x in disk (Real.sqrt q), g₀ x)/Real.pi := by
  unfold cum mass
  congr 1
  exact setIntegral_congr_fun measurableSet_ball (fun x hx =>
    hi x (ball_subset_ball (Real.sqrt_le_one.mpr hq) hx))

/-- Both cumulative populations dominate the same initial barrier on the
whole disk, including its seam and the two endpoints. -/
theorem initial_comparison_for_data {u v w : R2 → ℝ → ℝ}
    (sol : IsRadialClassicalSolution 1 density density pheromone u v w)
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    let b := if q ≤ s then amp a₀ * core q a₀ else 20-K*a₀*(1-q)
    b ≤ cum u q 0 ∧ b ≤ cum v q 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ic⟩ := sol
  have hu := cumulative_initial u density (fun x hx => (ic x hx).1) q hq.2
  have hv := cumulative_initial v density (fun x hx => (ic x hx).2.1) q hq.2
  rw [disk_population hq.1] at hu hv
  rw [hu,hv]
  have hb := initial_barrier hq
  split_ifs with hqs
  · exact ⟨hb.1,hb.1⟩
  · exact ⟨hb.2 (le_of_not_ge hqs),hb.2 (le_of_not_ge hqs)⟩

/-- For the explicit data, the registered positive radial classical solution
alone implies the cap for the precise signal used by the flight equation. -/
theorem signal_cap_for_data {u v w : R2 → ℝ → ℝ}
    (sol : IsRadialClassicalSolution 1 density density pheromone u v w) :
    ∀ q ∈ Icc (0:ℝ) 1, ∀ t > 0, cum (signal w) q t ≤ 20*Real.sqrt q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ic⟩ := id sol
  have iv := cumulative_initial v density (fun x hx => (ic x hx).2.1)
  have iw := cumulative_initial w pheromone (fun x hx => (ic x hx).2.2)
  have m : populationMass 1 = 20 := by norm_num [populationMass,SogaInitialData.populationMass,d,a₀]
  have mm := disk_population (q:=1) (by norm_num)
  apply SogaSignalCap.classical_signal_cap_of_initial_mass sol
  · simpa only [Real.sqrt_one,m] using mm
  · rw [iv 1 le_rfl,mm,m]
  · exact (cumulative_smooth valid_data.2.2.1 (regular_data.2.of_le le_top).contDiffOn).congr
      (fun q hq => iw q hq.2.le)
  · intro q hq
    have ew : (fun x => cum w x 0) =ᶠ[𝓝 q]
        (fun s => (∫ x in disk (Real.sqrt s), pheromone x)/Real.pi) := by
      filter_upwards [eventually_lt_nhds hq.2] with x hx using iw x hx.le
    rw [ew.deriv.deriv_eq, iv q hq.2.le, disk_population hq.1.le, initial_curvature hq]

end SogaCompatibleData


end
end Mod_CompatibleData

section Mod_MovingMass
noncomputable section

open Set Filter Topology MeasureTheory SogaBarrier SogaComparison SogaDiskMass
namespace SogaMovingMass

def B (q t : ℝ) := lowerMass q (width t)
def D (q t : ℝ) := Real.exp (-t) * (B q 0 + ∫ r in 0..t, Real.exp r * B q r)

private lemma wp (t : ℝ) : 0 < width t := by unfold width; positivity
private lemma wt {t : ℝ} (ht : 0 ≤ t) : width t ≤ a₀ := by
  unfold width
  apply mul_le_of_le_one_right (by norm_num [a₀])
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num [rate]) ht)
private lemma dw (t : ℝ) : HasDerivAt width (-rate*width t) t := by
  unfold width
  apply HasDerivAt.congr_deriv ((((hasDerivAt_id t).const_mul (-rate)).exp).const_mul a₀)
  simp only [id_eq]
  ring

theorem continuous_B : Continuous B.uncurry := by
  change Continuous fun p : ℝ × ℝ => if p.1 ≤ s then amp (width p.2)*core p.1 (width p.2) else 20-K*width p.2*(1-p.1)
  apply continuous_if_le continuous_fst continuous_const
  · apply Continuous.continuousOn
    unfold amp core width
    fun_prop (disch := (intros; positivity))
  · apply Continuous.continuousOn
    unfold width
    fun_prop
  · intro p hp
    change p.1 = s at hp
    rw [hp]
    exact joint_value _ (wp _)

private lemma sliceB (q : ℝ) : Continuous (B q) :=
  continuous_B.comp (continuous_const.prodMk continuous_id)

theorem continuous_D : Continuous D.uncurry := by
  let f := fun (p : ℝ × ℝ) (r : ℝ) => Real.exp r * B p.1 r
  have cf : Continuous f.uncurry := (Real.continuous_exp.comp continuous_snd).mul
    (continuous_B.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have ci := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) cf (continuous_snd (X := ℝ) (Y := ℝ))
  exact (Real.continuous_exp.comp continuous_snd.neg).mul
    ((continuous_B.comp (continuous_fst.prodMk continuous_const)).add ci)

theorem delay_evolution (q t : ℝ) : HasDerivAt (D q) (B q t - D q t) t := by
  have c := Real.continuous_exp.mul (sliceB q)
  have di := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply HasDerivAt.congr_deriv ((((hasDerivAt_id t).neg).exp).mul (di.const_add (B q 0)))
  simp only [id_eq,Pi.neg_apply,Pi.mul_apply]
  unfold D
  have he : Real.exp (-t)*Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination B q t * he

@[simp] theorem delay_zero (q : ℝ) : D q 0 = B q 0 := by simp [D]

private lemma core_width (q t : ℝ) : HasDerivAt (fun τ => core q (width τ))
    (rate*width t*q^2/(q^2+width t)^2) t := by
  unfold core
  apply HasDerivAt.congr_deriv ((hasDerivAt_const t (q^2)).div ((dw t).const_add (q^2))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (wp _)).ne')
  ring

def innerSpeed (q a : ℝ) :=
  ampSlope a*(-rate*a)*core q a + amp a*(rate*a*q^2/(q^2+a)^2)

private lemma inner_dt {q : ℝ} (hq : q ≤ s) (t : ℝ) :
    HasDerivAt (B q) (innerSpeed q (width t)) t := by
  unfold B lowerMass
  simp only [if_pos hq]
  exact
    (((amp_deriv (width t)).comp t (dw t)).mul (core_width q t))

theorem inner_delay_lower {q t : ℝ} (hq : q ≤ s) (ht : 0 ≤ t) :
    16*core q (width t) ≤ D q t := by
  have ch (τ : ℝ) : 0 ≤ core q (width τ) := by unfold core; have := wp τ; positivity
  have hb (τ : ℝ) (hτ : 0 ≤ τ) : innerSpeed q (width τ) ≤ 2*rate*B q τ := by
    let a := width τ
    have ha : 0 < a := wp τ
    have cc := (amp_bounds ha.le (wt hτ)).1
    have haz := (abs_le.mp (capped_growth ha (wt hτ))).1
    have frac : a*q^2/(q^2+a)^2 ≤ core q a := by
      have den := add_pos_of_nonneg_of_pos (sq_nonneg q) ha
      unfold core
      rw [div_le_div_iff₀ (sq_pos_of_pos den) den]
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg q) (sq_nonneg q)) den.le]
    have c₁ := mul_le_mul_of_nonneg_right (show -(a*ampSlope a) ≤ amp a by linarith) (ch τ)
    have c₂ := mul_le_mul_of_nonneg_left frac (show 0 ≤ amp a by linarith)
    change innerSpeed q a ≤ 2*rate*lowerMass q a
    rw [lowerMass,if_pos hq]
    unfold innerSpeed
    rw [show rate*a*q^2/(q^2+a)^2 = rate*(a*q^2/(q^2+a)^2) by ring]
    unfold rate
    nlinarith only [c₁,c₂]
  have base : 0 ≤ B q 0 := by
    rw [B,lowerMass,if_pos hq]
    exact mul_nonneg (by linarith [(amp_bounds (wp 0).le (wt (t:=0) le_rfl)).1]) (ch 0)
  have h := relaxation_lower (B q) (D q) (2*rate) t (by norm_num [rate]) ht base (delay_zero q)
    (fun τ hτ => ⟨_,inner_dt hq τ,hb τ hτ⟩) (fun τ _ => delay_evolution q τ)
  have margin := delayed_margin (width t) (core q (width t)) (wp t).le (wt ht) (ch t)
  exact margin.trans ((div_le_iff₀ (by norm_num [rate])).mpr (by rw [B,lowerMass,if_pos hq] at h; rwa [mul_comm (D q t)]))

private lemma delay_floor {q t c : ℝ} (ht : 0 ≤ t) (h : ∀ τ ∈ Icc 0 t, c ≤ B q τ) : c ≤ D q t := by
  have cb := Real.continuous_exp.mul (sliceB q)
  have lo := intervalIntegral.integral_mono_on (μ := volume) ht ((Real.continuous_exp.mul continuous_const).intervalIntegrable 0 t)
    (cb.intervalIntegrable 0 t) (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (Real.exp_pos x).le)
  simp only [Pi.mul_apply] at lo
  rw [intervalIntegral.integral_mul_const,integral_exp,Real.exp_zero] at lo
  have e : Real.exp (-t)*Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have v := mul_le_mul_of_nonneg_left (show c*Real.exp t ≤ B q 0 + ∫ r in 0..t, Real.exp r*B q r by
    nlinarith only [h 0 ⟨le_rfl,ht⟩,lo]) (Real.exp_pos (-t)).le
  unfold D
  calc c = Real.exp (-t)*(c*Real.exp t) := by linear_combination -c*e
       _ ≤ _ := v

theorem outer_delay_lower {q t : ℝ} (hq : s < q) (h1 : q ≤ 1) (ht : 0 ≤ t) :
    20-(1-q) ≤ D q t := by
  apply delay_floor ht
  intro τ hτ
  rw [B,lowerMass,if_neg (not_le.mpr hq)]
  have cap : K*width τ ≤ 1 := (mul_le_mul_of_nonneg_left (wt hτ.1) (by norm_num [K])).trans (by norm_num [K,a₀])
  linarith only [mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr h1)]

def innerSlope (q a : ℝ) := amp a * (2*a*q/(q^2+a)^2)
def innerCurvature (q a : ℝ) := amp a * (2*a*(a-3*q^2)/(q^2+a)^3)

private lemma inner_slope_pos {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) : 0 < innerSlope q (width t) := by
  have hp := wp t
  have hc := (amp_bounds hp.le (wt ht)).1
  unfold innerSlope
  exact mul_pos (by linarith) (by positivity)

private lemma normalized_speed {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    innerSpeed q (width t) / innerSlope q (width t) =
      rate*q/2*(1-ampSlope (width t)/amp (width t)*(q^2+width t)) := by
  let a := width t
  have ha : 0 < a := wp t
  have hc : amp a ≠ 0 := by linarith [(amp_bounds ha.le (wt ht)).1]
  change innerSpeed q a / innerSlope q a = _
  change innerSpeed q a / innerSlope q a = rate*q/2*(1-ampSlope a/amp a*(q^2+a))
  unfold innerSpeed innerSlope core
  field_simp [hc,ha.ne',hq.ne', (add_pos_of_nonneg_of_pos (sq_nonneg q) ha).ne']
  ring

private lemma inner_eq {q : ℝ} (hq : q < s) (t : ℝ) :
    (fun x => B x t) =ᶠ[𝓝 q] (fun x => amp (width t)*core x (width t)) := by
  filter_upwards [eventually_lt_nhds hq] with x hx using if_pos hx.le

private lemma outer_eq {q : ℝ} (hq : s < q) (t : ℝ) :
    (fun x => B x t) =ᶠ[𝓝 q] (fun x => 20-K*width t*(1-x)) := by
  filter_upwards [eventually_gt_nhds hq] with x hx using if_neg (not_le.mpr hx)

private lemma inner_space (q t : ℝ) (hq : q < s) :
    dx B.uncurry q t = innerSlope q (width t) ∧ dxx B.uncurry q t = innerCurvature q (width t) := by
  let a := width t
  have ha : 0 < a := wp t
  have first (x : ℝ) := ((core_derivatives x a ha).1.const_mul (amp a)).deriv
  have e : (fun x => deriv (fun y => amp a*core y a) x) = (fun x => innerSlope x a) :=
    funext first
  have h := inner_eq hq t
  exact ⟨h.deriv_eq.trans (first q), h.deriv.deriv_eq.trans (by
    change deriv (fun x => deriv (fun y => amp a * core y a) x) q = _
    rw [e]
    exact ((core_derivatives q a ha).2.const_mul (amp a)).deriv)⟩

private lemma outer_space (q t : ℝ) (hq : s < q) :
    dx B.uncurry q t = K*width t ∧ dxx B.uncurry q t = 0 := by
  have d (x : ℝ) : HasDerivAt (fun y => 20-K*width t*(1-y)) (K*width t) x := by
    apply HasDerivAt.congr_deriv ((((hasDerivAt_id x).const_sub 1).const_mul (K*width t)).const_sub 20)
    ring
  have h := outer_eq hq t
  exact ⟨h.deriv_eq.trans (d q).deriv,h.deriv.deriv_eq.trans (by
    rw [show deriv (fun y => 20-K*width t*(1-y)) = fun _ => K*width t from funext fun x => (d x).deriv]
    simp)⟩

theorem local_subsolution {q t : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) (hs : q ≠ s) :
    ∃ b, HasDerivAt (B q) b t ∧ 0 ≤ dx B.uncurry q t ∧
    b ≤ 4*q*dxx B.uncurry q t + dx B.uncurry q t*(D q t-20*Real.sqrt q) := by
  let a := width t
  have ha : 0 < a := wp t
  rcases lt_or_gt_of_ne hs with hi|ho
  · obtain ⟨dxB,dxxB⟩ := inner_space q t hi
    rw [dxB,dxxB]
    have sl : 0 < innerSlope q a := inner_slope_pos hq.1 ht
    refine ⟨_, inner_dt hi.le t, sl.le, ?_⟩
    have speed : innerSpeed q a / innerSlope q a ≤ 1 :=
      (normalized_speed hq.1 ht).le.trans (inner_time_bound ha (wt ht) hq.1.le hi.le)
    have sig : 20*Real.sqrt q ≤ 1 := by
      have sq := Real.sq_sqrt hq.1.le
      norm_num [s] at hi
      nlinarith [Real.sqrt_nonneg q,sq_nonneg (Real.sqrt q - 1/20)]
    have margin := inner_margin (core q a) (D q t) (20*Real.sqrt q)
      (innerSpeed q a / innerSlope q a) (inner_delay_lower hi.le ht) sig speed
    have diff : 4*q*innerCurvature q a = (4-16*core q a)*innerSlope q a := by
      have e := (div_eq_iff (show 2*a*q/(q^2+a)^2 ≠ 0 by have := hq.1; positivity)).mp
        (diffusion_value q a hq.1 ha)
      unfold innerCurvature innerSlope
      linear_combination amp a * e
    change innerSpeed q a ≤ 4*q*innerCurvature q a + innerSlope q a*(D q t-20*Real.sqrt q)
    rw [diff]
    have m : innerSpeed q a / innerSlope q a ≤ 4-16*core q a+D q t-20*Real.sqrt q := by linarith
    have := (div_le_iff₀ sl).mp m
    linarith only [this]
  · obtain ⟨dxB,dxxB⟩ := outer_space q t ho
    rw [dxB,dxxB]
    have d : HasDerivAt (B q) (K*a*rate*(1-q)) t := by
      unfold B lowerMass
      simp only [if_neg (not_le.mpr ho)]
      apply HasDerivAt.congr_deriv ((((dw t).const_mul K).mul_const (1-q)).const_sub 20)
      change _ = K*width t*rate*(1-q)
      ring
    have sig : 20*Real.sqrt q ≤ 20-10*(1-q) := by
      nlinarith only [sq_nonneg (1-Real.sqrt q), Real.sq_sqrt hq.1.le]
    have m := outer_margin q (D q t) (20*Real.sqrt q) hq.2.le (outer_delay_lower ho hq.2.le ht) sig
    refine ⟨_,d, mul_nonneg (by norm_num [K]) ha.le,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left m (mul_nonneg (show 0 ≤ K by norm_num [K]) ha.le)]

private lemma seam (t : ℝ) (ht : 0 ≤ t) :
    ∃ l r : ℝ, l < r ∧ HasDerivWithinAt (fun x => B x t) l (Iio s) s ∧
      HasDerivWithinAt (fun x => B x t) r (Ioi s) s := by
  let a := width t
  have ha : 0 < a := wp t
  refine ⟨innerSlope s a,K*a,?_,?_,?_⟩
  · have h := upward_slope ha (wt ht)
    unfold innerSlope
    convert h using 1; ring
  · apply (((core_derivatives s a ha).1.const_mul (amp a)).hasDerivWithinAt).congr
    · intro x hx
      exact if_pos (le_of_lt hx)
    · exact if_pos le_rfl
  · have dr : HasDerivAt (fun x => 20-K*a*(1-x)) (K*a) s := by
      apply HasDerivAt.congr_deriv ((((hasDerivAt_id s).const_sub 1).const_mul (K*a)).const_sub 20)
      ring
    apply dr.hasDerivWithinAt.congr
    · intro x hx
      exact if_neg (not_le.mpr hx)
    · exact (if_pos le_rfl).trans (joint_value a ha)

private lemma smooth_off {q : ℝ} (h : q ≠ s) (t : ℝ) : ContDiffAt ℝ 2 (fun x => B x t) q := by
  rcases lt_or_gt_of_ne h with hi|ho
  · apply ContDiffAt.congr_of_eventuallyEq _ (inner_eq hi t)
    unfold core
    fun_prop (disch := exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (wp _)).ne')
  · apply ContDiffAt.congr_of_eventuallyEq _ (outer_eq ho t)
    fun_prop

private lemma slope_budget {T : ℝ} (hT : 0 ≤ T) :
    ∃ k : ℝ, 0 < k ∧ ∀ q ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) T, q ≠ s → dx B.uncurry q t < k := by
  let g := fun p : ℝ × ℝ => max (innerSlope p.1 (width p.2)) (K*width p.2)
  have cg : Continuous g := by
    unfold g innerSlope amp width
    fun_prop (disch := (intros; positivity))
  have compact : IsCompact (Strip T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,_,high⟩ := compact.exists_isMaxOn (show (Strip T).Nonempty from
    ⟨(0,0),⟨by norm_num,⟨le_rfl,hT⟩⟩⟩) cg.continuousOn
  refine ⟨max 0 (g p)+1,by linarith [le_max_left 0 (g p)],?_⟩
  intro q hq t ht hs
  have h := isMaxOn_iff.mp high (q,t) (show (q,t) ∈ Strip T from ⟨⟨hq.1.le,hq.2.le⟩,⟨ht.1.le,ht.2⟩⟩)
  have b : dx B.uncurry q t ≤ g (q,t) := by
    rcases lt_or_gt_of_ne hs with hi|ho
    · rw [(inner_space q t hi).1]
      exact le_max_left _ _
    · rw [(outer_space q t ho).1]
      exact le_max_right _ _
  linarith [le_max_right 0 (g p)]

open OMA.S_arxiv_2502_13411
open SogaCompatibleData

private lemma bzero (t : ℝ) : B 0 t = 0 := by simp [B,lowerMass,s,core]
private lemma bone (t : ℝ) : B 1 t = 20 := by norm_num [B,lowerMass,s]
private lemma dedge (q : ℝ) (c : ℝ) (h : ∀ t, B q t = c) (t : ℝ) : D q t = c := by
  simp only [D,h,intervalIntegral.integral_mul_const,integral_exp,Real.exp_zero]
  have e : Real.exp (-t)*Real.exp t = 1 := by rw [← Real.exp_add]; simp
  linear_combination c * e

private lemma total_density : (∫ x in disk 1, density x)/Real.pi = 20 := by
  have h := disk_population (q:=1) (by norm_num)
  norm_num [populationMass,SogaInitialData.populationMass,a₀] at h
  exact h

/-- Both moving mass lower bounds follow from the official solution predicate for the compatible data. -/
theorem classical_barrier {u v w : R2 → ℝ → ℝ}
    (sol : IsRadialClassicalSolution 1 density density pheromone u v w)
    {q t : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    B q t ≤ cum u q t ∧ D q t ≤ cum v q t := by
  obtain ⟨cu,ctu,_,ctv,_,_,_,_,_,_,rad,_,_,_,ic⟩ := id sol
  let U : Field := fun p => cum u p.1 p.2
  let V : Field := fun p => cum v p.1 p.2
  have cU := cumulative_continuous ctu (fun τ hτ => (rad τ hτ).1)
  have cV := cumulative_continuous ctv (fun τ hτ => (rad τ hτ).2.1)
  have sub : Strip t ⊆ Icc (0:ℝ) 1 ×ˢ Ici 0 := fun _ hp => ⟨hp.1,hp.2.1⟩
  have oneU (τ : ℝ) (hτ : 0 ≤ τ) : cum u 1 τ = 20 := by
    simpa only [cum,Real.sqrt_one,total_density] using full_mass_conserved hτ sol
  have oneV₀ : cum v 1 0 = 20 := by
    unfold cum mass
    rw [Real.sqrt_one]
    rw [← total_density]
    congr 1
    exact setIntegral_congr_fun measurableSet_ball (fun x hx => (ic x hx).2.1)
  have oneV (τ : ℝ) (hτ : 0 ≤ τ) : cum v 1 τ = 20 := by
    have c : ContinuousOn (cum v 1) (Ici 0) := cV.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨by norm_num,le_rfl⟩,hy⟩)
    apply sub_eq_zero.mp
    apply zero_relaxation (R:=fun y => cum v 1 y - 20) (c.sub continuousOn_const) (by rw [oneV₀,sub_self]) _ τ hτ
    intro y hy
    have d := (classical_mass_relaxation (r:=1) (R:=1) le_rfl hy sol).sub_const 20
    have m := full_mass_conserved hy.le sol
    rw [total_density] at m
    simpa only [cum,Real.sqrt_one,m,neg_sub] using d
  have reg (x τ : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hτ : 0 < τ) :
      ContDiffAt ℝ 2 (fun y => U (y,τ)) x :=
    (cumulative_smooth (rad τ hτ.le).1 (cu.2.1 τ hτ)).contDiffAt (isOpen_Ioo.mem_nhds hx)
  obtain ⟨k,hk,budget⟩ := slope_budget ht
  apply radial_mass_barrier (T:=t) (s:=s) (k:=k) ht hk U V (fun p => cum (signal w) p.1 p.2)
    B.uncurry D.uncurry (fun p => 20*Real.sqrt p.1) (cU.mono sub) (cV.mono sub)
    continuous_B.continuousOn continuous_D.continuousOn _ _ _ _ _ (q,t) ⟨hq,ht,le_rfl⟩
  · rintro ⟨x,τ⟩ hp (hx|hx|hτ)
    · change x = 0 at hx
      subst x
      simp [Function.uncurry,U,V,bzero,dedge 0 0 bzero,cum,mass,disk]
    · change x = 1 at hx
      subst x
      simp [Function.uncurry,U,V,bone,dedge 1 20 bone,oneU τ hp.2.1,oneV τ hp.2.1]
    · change τ = 0 at hτ
      subst τ
      change B x 0 ≤ cum u x 0 ∧ D x 0 ≤ cum v x 0
      rw [delay_zero]
      simpa only [B,width,mul_zero,Real.exp_zero,mul_one,lowerMass] using
        initial_comparison_for_data sol hp.1
  · intro τ hτ
    obtain ⟨l,r,hj,hl,hr⟩ := seam τ hτ.1.le
    exact ⟨_,l,r,hj,(reg s τ (by norm_num [s,Set.mem_Ioo]) hτ.1).differentiableAt (by decide) |>.hasDerivAt,hl,hr⟩
  · intro x hx τ hτ hs
    exact ⟨reg x τ hx hτ.1,smooth_off hs τ⟩
  · intro x hx τ hτ hs
    obtain ⟨b,d,hn,ineq⟩ := local_subsolution hx hτ.1.le hs
    exact ⟨classical_cumulative_evolution hx hτ.1 sol,b,d,ineq,hn,budget x hx τ hτ hs,
      signal_cap_for_data sol x ⟨hx.1.le,hx.2.le⟩ τ hτ.1⟩
  · intro x hx τ hτ
    exact ⟨classical_mass_relaxation (Real.sqrt_le_one.mpr hx.2.le) hτ.1 sol,delay_evolution x τ⟩

/-- On every fixed positive subdisk the true mass divided by π tends to 20 along the full time axis. -/
theorem classical_fixed_disk_limit {u v w : R2 → ℝ → ℝ}
    (sol : IsRadialClassicalSolution 1 density density pheromone u v w)
    {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) :
    Tendsto (cum u q) atTop (𝓝 20) := by
  apply full_mass_at_fixed_radius q hq.1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using (classical_barrier sol ⟨hq.1.le,hq.2⟩ ht).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simpa only [total_density] using subdisk_mass_le_initial_total ⟨hq.1.le,hq.2⟩ ht sol

end SogaMovingMass
end
end Mod_MovingMass

section Mod_Concentration
noncomputable section

open Set Filter Topology MeasureTheory Metric
open OMA.S_arxiv_2502_13411 SogaCompatibleData SogaDiskMass SogaMovingMass

namespace SogaConcentration

private lemma initial_total : (∫ x in disk 1, density x) / Real.pi = 20 := by
  have h := disk_population (q:=1) (by norm_num)
  norm_num [populationMass,SogaInitialData.populationMass,SogaBarrier.a₀] at h
  exact h

variable {u v w : R2 → ℝ → ℝ}

private lemma integral_mass (sol : IsRadialClassicalSolution 1 density density pheromone u v w)
    {t : ℝ} (ht : 0 ≤ t) : (∫ x in disk 1, u x t) = 20*Real.pi :=
  (div_eq_iff Real.pi_ne_zero).mp ((full_mass_conserved ht sol).trans initial_total)

private lemma integrable_slice {f : R2 → ℝ} (hf : ContinuousOn f (closedDisk 1)) :
    IntegrableOn f (disk 1) :=
  (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

private lemma continuous_slice (sol : IsRadialClassicalSolution 1 density density pheromone u v w)
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun x => u x t) (closedDisk 1) :=
  sol.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx,ht⟩

/-- The unnormalized population inside any fixed positive disk converges along all real times. -/
theorem disk_limit (sol : IsRadialClassicalSolution 1 density density pheromone u v w)
    {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) :
    Tendsto (fun t => ∫ x in disk r, u x t) atTop (𝓝 (20*Real.pi)) := by
  have hq : r^2 ∈ Ioc (0:ℝ) 1 := ⟨sq_pos_of_pos hr,by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ 1+r)]⟩
  have lim := (classical_fixed_disk_limit sol hq).mul_const Real.pi
  simpa [cum,mass,Real.sqrt_sq hr.le,Real.pi_ne_zero] using lim

theorem grows (sol : IsRadialClassicalSolution 1 density density pheromone u v w) : IsGrowUp 1 u := by
  intro M T
  let q := 1/(|M|+1)
  have hp : 0 < |M|+1 := by positivity
  have qp : 0 < q := by unfold q; positivity
  have q1 : q ≤ 1 := (div_le_one hp).mpr (by linarith [abs_nonneg M])
  let r := Real.sqrt q
  have rp : 0 < r := Real.sqrt_pos.mpr qp
  have r1 : r ≤ 1 := Real.sqrt_le_one.mpr q1
  have ub : q*|M| ≤ 1 := by
    unfold q
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp).mpr
    linarith
  have hi := (disk_limit sol rp r1).eventually (eventually_gt_nhds
    (show Real.pi < 20*Real.pi by linarith [Real.pi_pos]))
  obtain ⟨t,ht,hT,hp'⟩ := (hi.and ((eventually_gt_atTop T).and (eventually_gt_atTop (0:ℝ)))).exists
  refine ⟨t,hT,?_⟩
  by_contra! small
  have sub : disk r ⊆ disk 1 := ball_subset_ball r1
  have ci := (integrable_slice (continuous_slice sol hp'.le)).mono_set sub
  have ck := (integrable_slice (f:=fun _ => |M|) continuousOn_const).mono_set sub
  have le := setIntegral_mono_on ci ck (show MeasurableSet (disk r) from measurableSet_ball)
    (fun x hx => (small x (sub hx)).trans (le_abs_self M))
  have ar := radial_disk_integral (fun _ => |M|) rp.le
  rw [intervalIntegral.integral_mul_const,integral_id] at ar
  have rs : r^2=q := Real.sq_sqrt qp.le
  rw [rs] at ar
  linarith only [le,ar,ht,mul_le_mul_of_nonneg_left ub Real.pi_pos.le]

/-- A uniform time limit for every test function continuous on the closed disk. -/
theorem test_limit (sol : IsRadialClassicalSolution 1 density density pheromone u v w)
    (ξ : R2 → ℝ) (cξ : ContinuousOn ξ (closedDisk 1)) :
    Tendsto (fun t => ∫ x in disk 1, u x t*ξ x) atTop (𝓝 (20*Real.pi*ξ 0)) := by
  let g := fun x : R2 => ξ x-ξ 0
  have cg : ContinuousOn g (closedDisk 1) := cξ.sub continuousOn_const
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:R2) (1:ℝ)).exists_bound_of_continuousOn cg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(2*(20*Real.pi))
  have hη : 0 < η := by unfold η; positivity
  have zero : (0:R2) ∈ closedDisk 1 := by simp [closedDisk]
  obtain ⟨δ,hδ,near⟩ := Metric.continuousWithinAt_iff.mp (cξ 0 zero) η hη
  let r := min 1 δ
  have hr : 0 < r := lt_min (by norm_num) hδ
  have r1 : r ≤ 1 := min_le_left _ _
  have sub : disk r ⊆ disk 1 := ball_subset_ball r1
  have mn : MeasurableSet (disk r) := measurableSet_ball
  have mo : MeasurableSet (disk 1) := measurableSet_ball
  let shell := disk 1 \ disk r
  have far : Tendsto (fun t => C*(20*Real.pi - ∫ x in disk r, u x t)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=20*Real.pi)).sub (disk_limit sol hr r1)).const_mul C
  filter_upwards [eventually_gt_atTop (0:ℝ),far.eventually (eventually_lt_nhds (show 0 < ε/2 by positivity))] with t ht small
  let f := fun x : R2 => u x t
  have cf : ContinuousOn f (closedDisk 1) := continuous_slice sol ht.le
  have pos (x : R2) (hx : x ∈ disk 1) : 0 ≤ f x :=
    (sol.2.2.2.2.2.2.2.2.2.2.2.1 x (ball_subset_closedBall hx) t ht).1.le
  have fi := integrable_slice cf
  have fgi : IntegrableOn (fun x => f x*g x) (disk 1) := integrable_slice (cf.mul cg)
  have fabs : IntegrableOn (fun x => |f x*g x|) (disk 1) := fgi.abs
  have mi : (∫ x in disk r, f x) ≤ 20*Real.pi := by
    rw [← integral_mass sol ht.le]
    exact setIntegral_mono_set fi (ae_restrict_mem mo |>.mono fun x hx => pos x hx)
      (Eventually.of_forall fun _ hx => sub hx)
  have center := setIntegral_mono_on (fabs.mono_set sub) ((fi.mono_set sub).mul_const η) mn (fun x hx => by
    have e := near (ball_subset_closedBall (sub hx)) (lt_of_lt_of_le (show dist x 0 < r from hx) (min_le_right 1 δ))
    rw [abs_mul,abs_of_nonneg (pos x (sub hx))]
    exact mul_le_mul_of_nonneg_left (le_of_lt (show |g x| < η from e)) (pos x (sub hx)))
  have outer := setIntegral_mono_on (fabs.mono_set (sdiff_subset : shell ⊆ disk 1))
    ((fi.mono_set (sdiff_subset : shell ⊆ disk 1)).mul_const C) (mo.diff mn) (fun x hx => by
      rw [abs_mul,abs_of_nonneg (pos x hx.1)]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hC x (ball_subset_closedBall hx.1)) (pos x hx.1))
  rw [integral_mul_const] at center outer
  have outmass := setIntegral_sdiff mn fi sub
  change (∫ x in shell, f x) = (∫ x in disk 1, f x) - ∫ x in disk r, f x at outmass
  rw [integral_mass sol ht.le] at outmass
  have split := setIntegral_sdiff mn fabs sub
  have total := abs_integral_le_integral_abs (μ:=volume.restrict (disk 1)) (f:=fun x => f x*g x)
  have err : (∫ x in disk 1, f x*g x) = (∫ x in disk 1, f x*ξ x) - 20*Real.pi*ξ 0 := by
    simp only [g,mul_sub]
    have hprod : IntegrableOn (fun x => f x*ξ x) (disk 1) := integrable_slice (cf.mul cξ)
    rw [integral_sub hprod (fi.mul_const (ξ 0)), integral_mul_const, integral_mass sol ht.le]
  rw [Real.dist_eq,← err]
  have scale : (20*Real.pi)*η = ε/2 := by unfold η; field_simp [Real.pi_ne_zero]
  have center' := mul_le_mul_of_nonneg_right mi hη.le
  rw [scale] at center'
  change (∫ x in shell, |f x*g x|) ≤ (∫ x in shell, f x)*C at outer
  rw [outmass] at outer
  linarith only [total,split,center,center',outer,small]

def times (n : ℕ) : ℝ := (n:ℝ)+1
theorem classical_concentration {u v w : R2 → ℝ → ℝ}
    (sol : IsRadialClassicalSolution 1 density density pheromone u v w) :
    IsGrowUp 1 u ∧ (∀ n, 0 < times n) ∧ Tendsto times atTop atTop ∧
    8*Real.pi < 20*Real.pi ∧
    WeakStarConcentratesAtOrigin 1 u times (20*Real.pi) (fun _ => 0) := by
  have lim : Tendsto times atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  refine ⟨grows sol,fun n => by unfold times; positivity,lim,by linarith [Real.pi_pos],?_⟩
  intro ξ cξ
  simpa only [zero_mul,integral_zero,add_zero,Function.comp_def] using (test_limit sol ξ cξ).comp lim

/-- With global existence for the compatible data, the conclusion is literally the registered main statement. -/
theorem target_of_existence
    (h : ∃ u v w : R2 → ℝ → ℝ, IsRadialClassicalSolution 1 density density pheromone u v w) :
    ∃ (R : ℝ), 0 < R ∧
    ∃ (u₀ v₀ w₀ : R2 → ℝ) (u v w : R2 → ℝ → ℝ),
      IsValidRadialInitialData R u₀ v₀ w₀ ∧
      IsRadialClassicalSolution R u₀ v₀ w₀ u v w ∧
      IsGrowUp R u ∧
      ∃ (t : ℕ → ℝ) (m : ℝ) (f : R2 → ℝ),
        (∀ k, 0 < t k) ∧
        Tendsto t atTop atTop ∧
        8 * Real.pi < m ∧
        IntegrableOn f (disk R) volume ∧
        ContinuousOn f (closedDisk R \ {0}) ∧
        (∀ x ∈ disk R, 0 ≤ f x) ∧
        WeakStarConcentratesAtOrigin R u t m f := by
  obtain ⟨u,v,w,sol⟩ := h
  obtain ⟨gu,pt,tt,gt,weak⟩ := classical_concentration sol
  exact ⟨1,by norm_num,density,density,pheromone,u,v,w,valid_data,sol,gu,times,20*Real.pi,
    fun _ => 0,pt,tt,gt,integrable_zero _ _ _,continuousOn_const,fun _ _ => le_rfl,weak⟩

end SogaConcentration


end
end Mod_Concentration

theorem OMA.solution : OMA.R_arxiv_2502_13411_R1.H2 := by
  intro u v w hsol
  have hconc := SogaConcentration.classical_concentration hsol
  exact ⟨hconc.1, hconc.2.2.2.2⟩
