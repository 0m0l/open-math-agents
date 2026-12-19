import OMAStatements.S_mo_347232
import Mathlib

-- Credit: @pankajarm
-- Proof: h(z) = (1/2) z f(z) with a bump f; explicit flow calculus, odd-profile integrals vanish
-- over symmetric windows and full periods, Wiedersehen for cap points, Blaschke via Comparison.

open Real Set Filter
open scoped ContDiff Topology ComplexConjugate

namespace X276W3B

open OMA.S_mo_347232

noncomputable def zc (x : State) (s : ℝ) : ℝ := cos s * x.1.2 + sin s * x.2.2

lemma roll_z (x : State) (s : ℝ) : (roll x s).1.2 = zc x s := by
  simp [roll, zc]

lemma zc_cont (x : State) : Continuous (zc x) := by unfold zc; fun_prop

lemma zc_add_pi (x : State) (s : ℝ) : zc x (s + π) = -zc x s := by
  simp [zc, cos_add_pi, sin_add_pi]; ring

lemma roll_add (x : State) (t s : ℝ) : roll (roll x t) s = roll x (t + s) := by
  simp only [roll, cos_add, sin_add]
  ext <;> simp <;> ring

lemma rot_lin (a b c : ℝ) (p q : Pt) : rot a (b • p + c • q) = b • rot a p + c • rot a q := by
  simp only [rot]
  ext <;> simp <;> ring

lemma roll_spin (θ : ℝ) (w : State) (s : ℝ) : roll (spin θ w) s = spin θ (roll w s) := by
  simp only [roll, spin]
  rw [rot_lin, rot_lin]

lemma spin_spin (a b : ℝ) (w : State) : spin a (spin b w) = spin (a + b) w := by
  simp only [spin, rot]
  ext <;> simp [add_mul, Complex.exp_add, mul_assoc]

lemma spin_zero (w : State) : spin 0 w = w := by
  simp [spin, rot]

lemma spin_z (θ : ℝ) (w : State) : (spin θ w).1.2 = w.1.2 := rfl

lemma conj_exp_mul (a : ℝ) (p q : ℂ) :
    conj (Complex.exp (a * Complex.I) * p) * (Complex.exp (a * Complex.I) * q) = conj p * q := by
  have h : conj (Complex.exp (a * Complex.I)) * Complex.exp (a * Complex.I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  calc conj (Complex.exp (a * Complex.I) * p) * (Complex.exp (a * Complex.I) * q)
      = (conj (Complex.exp (a * Complex.I)) * Complex.exp (a * Complex.I)) * (conj p * q) := by
        rw [map_mul]; ring
    _ = conj p * q := by rw [h, one_mul]

lemma J_spin (θ : ℝ) (w : State) : J (spin θ w) = J w := by
  simp only [J, spin, rot, conj_exp_mul]

lemma J_roll (w : State) (s : ℝ) : J (roll w s) = J w := by
  simp only [J, roll]
  simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_neg, Complex.real_smul, map_add, map_mul,
    Complex.conj_ofReal, map_neg]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.add_re]
  have := sin_sq_add_cos_sq s
  linear_combination (w.1.1.re * w.2.1.im - w.1.1.im * w.2.1.re) * this

lemma norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma sphere_rot (a : ℝ) (p : Pt) : Sphere (rot a p) ↔ Sphere p := by
  simp [Sphere, rot, norm_mul, Complex.norm_exp_ofReal_mul_I]

lemma frame_spin (θ : ℝ) (w : State) : Frame (spin θ w) ↔ Frame w := by
  simp only [Frame, spin, sphere_rot]
  simp only [rot, conj_exp_mul]

lemma frame_roll (w : State) (hw : Frame w) (s : ℝ) : Frame (roll w s) := by
  obtain ⟨h1, h2, h3⟩ := hw
  simp only [Sphere, norm_sq_eq] at h1 h2
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h3
  have hs := sin_sq_add_cos_sq s
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Sphere, roll, norm_sq_eq] <;>
    simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_neg, Prod.smul_snd, Prod.snd_add,
      Prod.snd_neg, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      smul_eq_mul, map_add, map_mul, map_neg, Complex.conj_re, Complex.conj_im, Complex.conj_ofReal]
  · linear_combination (cos s) ^ 2 * h1 + (sin s) ^ 2 * h2 + 2 * cos s * sin s * h3 + hs
  · linear_combination (sin s) ^ 2 * h1 + (cos s) ^ 2 * h2 - 2 * cos s * sin s * h3 + hs
  · linear_combination (-(cos s * sin s)) * h1 + (cos s * sin s) * h2 + ((cos s) ^ 2 - (sin s) ^ 2) * h3

lemma roll_flow_z (h : ℝ → ℝ) (x : State) (t σ : ℝ) :
    (roll (flow h x t) σ).1.2 = zc x (t + σ) := by
  simp only [flow, roll_spin, spin_z, roll_add, roll_z]

lemma J_flow (h : ℝ → ℝ) (x : State) (t : ℝ) : J (flow h x t) = J x := by
  simp only [flow, J_spin, J_roll]

lemma int_shift (f : ℝ → ℝ) (hf : Continuous f) (t s : ℝ) :
    ∫ σ in (0:ℝ)..(t + s), f σ = (∫ σ in (0:ℝ)..t, f σ) + ∫ σ in (0:ℝ)..s, f (t + σ) := by
  rw [intervalIntegral.integral_comp_add_left f t, add_zero,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

lemma twist_cont {h : ℝ → ℝ} (hP : Profile h) : Continuous (twist h) := by
  have hc : Continuous h := hP.1.continuous
  rw [continuous_iff_continuousAt]
  intro z0
  by_cases hz : |z0| < 1
  · have hne : 1 - z0 ^ 2 ≠ 0 := by
      have : z0 ^ 2 < 1 := by
        have := sq_abs z0; nlinarith [abs_nonneg z0]
      linarith
    exact hc.continuousAt.div (by fun_prop) hne
  · push Not at hz
    have hev : twist h =ᶠ[𝓝 z0] fun _ => 0 := by
      have ho : IsOpen {z : ℝ | 1 / 2 < |z|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [ho.mem_nhds (by show 1 / 2 < |z0|; linarith)] with z hz'
      simp only [twist, hP.2.2.1 z (le_of_lt hz'), zero_div]
    exact (continuousAt_const).congr hev.symm

lemma twist_odd (h : ℝ → ℝ) (hP : Profile h) (z : ℝ) : twist h (-z) = -twist h z := by
  simp only [twist, hP.2.1 z, neg_sq]; ring

lemma twist_zero (h : ℝ → ℝ) (hP : Profile h) (z : ℝ) (hz : 1 / 2 ≤ |z|) : twist h z = 0 := by
  simp [twist, hP.2.2.1 z hz]

lemma clock_add {h : ℝ → ℝ} (hP : Profile h) (x : State) (t s : ℝ) :
    clock h x (t + s) = clock h x t + clock h (flow h x t) s := by
  have hc : Continuous (fun σ => 1 + h (zc x σ)) := by
    have := hP.1.continuous; have := zc_cont x; fun_prop
  have e1 : clock h (flow h x t) s = ∫ σ in (0:ℝ)..s, 1 + h (zc x (t + σ)) := by
    unfold clock; simp_rw [roll_flow_z]
  have e2 : ∀ u, clock h x u = ∫ σ in (0:ℝ)..u, 1 + h (zc x σ) := by
    intro u; unfold clock; simp_rw [roll_z]
  rw [e1, e2, e2]
  exact int_shift _ hc t s

lemma turn_add {h : ℝ → ℝ} (hP : Profile h) (x : State) (t s : ℝ) :
    turn h x (t + s) = turn h x t + turn h (flow h x t) s := by
  have hc : Continuous (fun σ => twist h (zc x σ)) := (twist_cont hP).comp (zc_cont x)
  have e1 : turn h (flow h x t) s = J x * ∫ σ in (0:ℝ)..s, twist h (zc x (t + σ)) := by
    unfold turn; simp_rw [roll_flow_z, J_flow]
  have e2 : ∀ u, turn h x u = J x * ∫ σ in (0:ℝ)..u, twist h (zc x σ) := by
    intro u; unfold turn; simp_rw [roll_z]
  rw [e1, e2, e2, int_shift _ hc t s]; ring

lemma flow_add {h : ℝ → ℝ} (hP : Profile h) (x : State) (t s : ℝ) :
    flow h (flow h x t) s = flow h x (t + s) := by
  show spin (turn h (flow h x t) s) (roll (flow h x t) s) = _
  rw [show roll (flow h x t) s = spin (turn h x t) (roll x (t + s)) by
    rw [flow, roll_spin, roll_add], spin_spin, add_comm, ← turn_add hP x t s]
  rfl

lemma odd_period_int (k : ℝ → ℝ) (hk : Continuous k) (hodd : ∀ z, k (-z) = -k z) (x : State) :
    ∫ σ in (0:ℝ)..(2 * π), k (zc x σ) = 0 := by
  have hc : Continuous (fun σ => k (zc x σ)) := hk.comp (zc_cont x)
  rw [two_mul, int_shift _ hc π π]
  have : ∀ σ, k (zc x (π + σ)) = -k (zc x σ) := by
    intro σ; rw [add_comm, zc_add_pi, hodd]
  simp_rw [this, intervalIntegral.integral_neg]
  ring

lemma clock_2pi {h : ℝ → ℝ} (hP : Profile h) (x : State) : clock h x (2 * π) = 2 * π := by
  simp only [clock, roll_z]
  rw [intervalIntegral.integral_add (f := fun _ => (1:ℝ)) (g := fun σ => h (zc x σ))
    intervalIntegrable_const
    ((hP.1.continuous.comp (zc_cont x)).intervalIntegrable _ _),
    odd_period_int h hP.1.continuous hP.2.1 x]
  simp

lemma turn_2pi {h : ℝ → ℝ} (hP : Profile h) (x : State) : turn h x (2 * π) = 0 := by
  simp only [turn, roll_z]
  rw [odd_period_int (twist h) (twist_cont hP) (twist_odd h hP) x, mul_zero]

lemma roll_2pi (x : State) : roll x (2 * π) = x := by
  simp [roll]

lemma flow_2pi {h : ℝ → ℝ} (hP : Profile h) (x : State) : flow h x (2 * π) = x := by
  simp only [flow, turn_2pi hP, roll_2pi, spin_zero]

lemma flow_periodic {h : ℝ → ℝ} (hP : Profile h) (x : State) (u : ℝ) :
    flow h x (u + 2 * π) = flow h x u := by
  rw [add_comm, ← flow_add hP, flow_2pi hP]

lemma clock_periodic {h : ℝ → ℝ} (hP : Profile h) (x : State) (u : ℝ) :
    clock h x (u + 2 * π) = clock h x u + 2 * π := by
  rw [add_comm, clock_add hP, flow_2pi hP, clock_2pi hP]; ring

lemma turn_fun (h : ℝ → ℝ) (x : State) :
    turn h x = fun u => J x * ∫ σ in (0:ℝ)..u, twist h (zc x σ) := by
  funext u; unfold turn; simp_rw [roll_z]

lemma clock_fun (h : ℝ → ℝ) (x : State) :
    clock h x = fun u => ∫ σ in (0:ℝ)..u, 1 + h (zc x σ) := by
  funext u; unfold clock; simp_rw [roll_z]

lemma turn_deriv {h : ℝ → ℝ} (hP : Profile h) (x : State) (u : ℝ) :
    HasDerivAt (turn h x) (J x * twist h (zc x u)) u := by
  rw [turn_fun]
  exact ((((twist_cont hP).comp (zc_cont x)).integral_hasStrictDerivAt 0 u).hasDerivAt).const_mul (J x)

lemma clock_deriv {h : ℝ → ℝ} (hP : Profile h) (x : State) (u : ℝ) :
    HasDerivAt (clock h x) (1 + h (zc x u)) u := by
  rw [clock_fun]
  have hc : Continuous (fun σ => 1 + h (zc x σ)) := by
    have := hP.1.continuous; have := zc_cont x; fun_prop
  exact (hc.integral_hasStrictDerivAt 0 u).hasDerivAt

lemma flow_eq (h : ℝ → ℝ) (x : State) (u : ℝ) : flow h x u =
    ((Complex.exp (turn h x u * Complex.I) * ((cos u : ℂ) * x.1.1 + (sin u : ℂ) * x.2.1),
      cos u * x.1.2 + sin u * x.2.2),
     (Complex.exp (turn h x u * Complex.I) * (-(sin u : ℂ) * x.1.1 + (cos u : ℂ) * x.2.1),
      -sin u * x.1.2 + cos u * x.2.2)) := by
  simp [flow, spin, rot, roll]

lemma flow_deriv {h : ℝ → ℝ} (hP : Profile h) (x : State) (u : ℝ) :
    HasDerivAt (flow h x)
      ((flow h x u).2 + axial (J (flow h x u) * twist h (flow h x u).1.2) (flow h x u).1,
       -(flow h x u).1 + axial (J (flow h x u) * twist h (flow h x u).1.2) (flow h x u).2) u := by
  rw [J_flow, show (flow h x u).1.2 = zc x u from roll_z x u]
  have hfe : flow h x = fun u =>
    ((Complex.exp (turn h x u * Complex.I) * ((cos u : ℂ) * x.1.1 + (sin u : ℂ) * x.2.1),
      cos u * x.1.2 + sin u * x.2.2),
     (Complex.exp (turn h x u * Complex.I) * (-(sin u : ℂ) * x.1.1 + (cos u : ℂ) * x.2.1),
      -sin u * x.1.2 + cos u * x.2.2)) := funext (flow_eq h x)
  rw [hfe]
  set a := J x * twist h (zc x u)
  have hθ := turn_deriv hP x u
  have hE : HasDerivAt (fun u => Complex.exp (turn h x u * Complex.I))
      (Complex.exp (turn h x u * Complex.I) * (a * Complex.I)) u :=
    ((hθ.ofReal_comp).mul_const Complex.I).cexp
  have hc : HasDerivAt (fun u : ℝ => ((cos u : ℝ) : ℂ)) ((-sin u : ℝ) : ℂ) u :=
    (hasDerivAt_cos u).ofReal_comp
  have hs : HasDerivAt (fun u : ℝ => ((sin u : ℝ) : ℂ)) ((cos u : ℝ) : ℂ) u :=
    (hasDerivAt_sin u).ofReal_comp
  have h1 := hE.mul ((hc.mul_const x.1.1).add (hs.mul_const x.2.1))
  have h2 := ((hasDerivAt_cos u).mul_const x.1.2).add ((hasDerivAt_sin u).mul_const x.2.2)
  have h3 := hE.mul ((hs.neg.mul_const x.1.1).add (hc.mul_const x.2.1))
  have h4 := ((hasDerivAt_sin u).neg.mul_const x.1.2).add ((hasDerivAt_cos u).mul_const x.2.2)
  refine ((h1.prodMk h2).prodMk (h3.prodMk h4)).congr_deriv ?_
  simp only [axial, Prod.mk_add_mk, Prod.neg_mk, add_zero]
  ext <;> (try simp only [Pi.add_apply, Pi.neg_apply]) <;> push_cast <;> ring

lemma equations {h : ℝ → ℝ} (hP : Profile h) : Equations h := by
  intro x hx
  refine ⟨?_, ?_, ?_, fun u => ?_⟩
  · simp [flow, turn, roll, spin_zero]
  · simp [clock]
  · exact strictMono_of_hasDerivAt_pos (fun u => clock_deriv hP x u)
      (fun u => by linarith [hP.2.2.2 (zc x u)])
  · dsimp only
    refine ⟨(frame_spin _ _).2 (frame_roll x hx u), ?_, flow_deriv hP x u⟩
    rw [show (flow h x u).1.2 = zc x u from roll_z x u]
    exact clock_deriv hP x u

noncomputable def bump : ContDiffBump (0:ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def h0 (z : ℝ) : ℝ := (1 / 2) * z * bump z

lemma h0_profile : Profile h0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul contDiff_id).mul bump.contDiff
  · intro z; simp only [h0, bump.neg]; ring
  · intro z hz
    have : bump z = 0 := bump.zero_of_le_dist (by simpa [bump, Real.dist_eq] using hz)
    simp [h0, this]
  · intro z
    have h1 := bump.nonneg (x := z)
    have h2 := bump.le_one (x := z)
    by_cases hz : 1 / 2 ≤ |z|
    · have : bump z = 0 := bump.zero_of_le_dist (by simpa [bump, Real.dist_eq] using hz)
      simp [h0, this]
    · push Not at hz
      have := abs_lt.mp hz
      simp only [h0]
      nlinarith

lemma curv_ne : curvature h0 0 ≠ curvature h0 (1 / 8) := by
  have hev : h0 =ᶠ[𝓝 (1/8 : ℝ)] fun z => z / 2 := by
    have ho : IsOpen {z : ℝ | |z| < 1 / 4} := isOpen_lt continuous_abs continuous_const
    filter_upwards [ho.mem_nhds (by show |(1/8:ℝ)| < 1 / 4; rw [abs_of_pos (by norm_num)]; norm_num)]
      with z hz
    have hz' : |z| < 1 / 4 := hz
    have : bump z = 1 := bump.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, bump]; linarith)
    simp [h0, this]; ring
  have hd : deriv h0 (1 / 8) = 1 / 2 := by
    rw [hev.deriv_eq]
    have := ((hasDerivAt_id (1/8 : ℝ)).div_const 2).deriv
    simpa using this
  have hv : h0 (1 / 8) = 1 / 16 := by
    rw [hev.eq_of_nhds]; norm_num
  have hz : h0 0 = 0 := by simp [h0]
  simp only [curvature, hd, hv, hz]
  norm_num

lemma sin_ge (m x : ℝ) (hm0 : 0 ≤ m) (hm : m ≤ π / 2) (hx1 : m ≤ x) (hx2 : x ≤ π - m) :
    sin m ≤ sin x := by
  by_cases hx : x ≤ π / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx hx1
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

lemma odd_sym (f : ℝ → ℝ) (hodd : ∀ z, f (-z) = -f z) (c : ℝ) :
    ∫ s in (-c)..c, f s = 0 := by
  have h1 := intervalIntegral.integral_comp_neg (a := -c) (b := c) f
  simp only [neg_neg] at h1
  simp_rw [hodd, intervalIntegral.integral_neg] at h1
  linarith

lemma sym_int (k : ℝ → ℝ) (hodd : ∀ z, k (-z) = -k z) (B t0 c : ℝ) :
    ∫ s in (t0 - c)..(t0 + c), k (B * sin (s - t0)) = 0 := by
  rw [intervalIntegral.integral_comp_sub_right (fun s => k (B * sin s)) t0]
  simp only [sub_sub_cancel_left, add_sub_cancel_left]
  exact odd_sym _ (fun z => by simp only [sin_neg, mul_neg, hodd]) c

lemma cap_int (k : ℝ → ℝ) (hodd : ∀ z, k (-z) = -k z)
    (hzero : ∀ z, 1 / 2 ≤ |z| → k z = 0) (hk : Continuous k) (B t0 : ℝ) (ht0 : 0 < t0)
    (ht1 : t0 < π) (hB : 1 / 2 < |B| * sin t0) :
    ∫ s in (0:ℝ)..π, k (B * sin (s - t0)) = 0 := by
  have hc : Continuous (fun s => k (B * sin (s - t0))) := by fun_prop
  have hsin : 0 < sin t0 := Real.sin_pos_of_pos_of_lt_pi ht0 ht1
  have kz : ∀ s, sin t0 ≤ |sin (s - t0)| → k (B * sin (s - t0)) = 0 := by
    intro s hs
    apply hzero
    rw [abs_mul]
    calc 1 / 2 ≤ |B| * sin t0 := hB.le
      _ ≤ |B| * |sin (s - t0)| := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  by_cases hh : t0 ≤ π / 2
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2 * t0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have e1 : ∫ s in (0:ℝ)..(2 * t0), k (B * sin (s - t0)) = 0 := by
      have := sym_int k hodd B t0 t0
      simp only [sub_self] at this
      rw [two_mul]; exact this
    rw [e1, zero_add]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      apply kz
      have := sin_ge t0 (s - t0) ht0.le hh (by linarith [hs.1]) (by linarith [hs.2])
      exact this.trans (le_abs_self _)
  · push Not at hh
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2 * t0 - π)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have e1 : ∫ s in (2 * t0 - π)..π, k (B * sin (s - t0)) = 0 := by
      have := sym_int k hodd B t0 (π - t0)
      rw [show t0 - (π - t0) = 2 * t0 - π by ring, show t0 + (π - t0) = π by ring] at this
      exact this
    rw [e1, add_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      apply kz
      have := sin_ge (π - t0) (t0 - s) (by linarith) (by linarith) (by linarith [hs.2])
        (by linarith [hs.1])
      rw [Real.sin_pi_sub] at this
      rw [show s - t0 = -(t0 - s) by ring, sin_neg, abs_neg]
      exact this.trans (le_abs_self _)

lemma zc_rep (x : State) (hp : x.1.2 ≠ 0) :
    ∃ t0 B : ℝ, 0 < t0 ∧ t0 < π ∧ ∀ s, zc x s = B * sin (s - t0) := by
  have hc := zc_cont x
  have h0 : zc x 0 = x.1.2 := by simp [zc]
  have hpi : zc x π = -x.1.2 := by simp [zc]
  obtain ⟨t0, ⟨ht0, ht1⟩, hz⟩ : ∃ t0 ∈ Ioo 0 π, zc x t0 = 0 := by
    rcases lt_or_gt_of_ne hp with hn | hpos
    · have := intermediate_value_Ioo pi_pos.le hc.continuousOn
      exact this ⟨by rw [h0]; exact hn, by rw [hpi]; linarith⟩
    · have := intermediate_value_Ioo' pi_pos.le hc.continuousOn
      exact this ⟨by rw [hpi]; linarith, by rw [h0]; exact hpos⟩
  refine ⟨t0, -x.1.2 * sin t0 + x.2.2 * cos t0, ht0, ht1, fun s => ?_⟩
  have H : x.1.2 * cos t0 + x.2.2 * sin t0 = 0 := by
    have := hz; simp only [zc] at this; linarith
  have pyth := sin_sq_add_cos_sq t0
  simp only [zc, sin_sub]
  linear_combination (cos t0 * cos s + sin t0 * sin s) * H -
    (x.1.2 * cos s + x.2.2 * sin s) * pyth

lemma inner_roll (x : State) (hx : Frame x) (u : ℝ) :
    (conj x.1.1 * (roll x u).1.1).re + x.1.2 * (roll x u).1.2 = cos u := by
  obtain ⟨h1, h2, h3⟩ := hx
  simp only [Sphere, norm_sq_eq] at h1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h3
  simp only [roll, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, Complex.real_smul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, smul_eq_mul, Complex.conj_re, Complex.conj_im]
  linear_combination cos u * h1 + sin u * h3

lemma wiedersehen {h : ℝ → ℝ} (hP : Profile h) (p : Pt) (hs : Sphere p) (hp : 1 / 2 < |p.2|) :
    Wiedersehen h p := by
  intro x hx hxp
  have hne : x.1.2 ≠ 0 := by
    rw [hxp]; intro h; rw [h] at hp; norm_num at hp
  obtain ⟨t0, B, ht0, ht1, hrep⟩ := zc_rep x hne
  have hsin : 0 < sin t0 := Real.sin_pos_of_pos_of_lt_pi ht0 ht1
  have hz0 : x.1.2 = -(B * sin t0) := by
    have := hrep 0; simp only [zc, cos_zero, sin_zero, zero_sub, sin_neg] at this; linarith
  have hB : 1 / 2 < |B| * sin t0 := by
    rw [hxp] at hz0
    rw [hz0, abs_neg, abs_mul, abs_of_pos hsin] at hp; exact hp
  have hrepf : zc x = fun s => B * sin (s - t0) := funext hrep
  have hclock : clock h x π = π := by
    rw [clock_fun, hrepf]
    simp only
    rw [intervalIntegral.integral_add (f := fun _ => (1:ℝ)) (g := fun s => h (B * sin (s - t0)))
      intervalIntegrable_const (by apply Continuous.intervalIntegrable; have := hP.1.continuous; fun_prop),
      cap_int h hP.2.1 hP.2.2.1 hP.1.continuous B t0 ht0 ht1 hB]
    simp
  have hturn : turn h x π = 0 := by
    rw [turn_fun, hrepf]
    simp only
    rw [cap_int (twist h) (twist_odd h hP) (twist_zero h hP) (twist_cont hP) B t0 ht0 ht1 hB,
      mul_zero]
  refine ⟨hclock, ?_, ?_⟩
  · simp only [pos, flow, hturn, spin_zero, roll, cos_pi, sin_pi, hxp]
    ext <;> simp
  · intro u hu hcu hpos
    have hmono := (equations hP x hx).2.2.1
    have hu1 : u < π := by
      by_contra hc; push Not at hc
      have := hmono.monotone hc; linarith
    have hzu : zc x u = -x.1.2 := by
      have := congrArg Prod.snd hpos
      simp only [pos, Prod.snd_neg] at this
      rw [← roll_z, ← spin_z (turn h x u), hxp]; exact this
    have hBne : B ≠ 0 := by intro h; rw [h] at hB; simp at hB; linarith
    have hsu : sin (u - t0) = sin t0 := by
      rw [hrep, hz0] at hzu
      have := mul_left_cancel₀ hBne (by linarith : B * sin (u - t0) = B * sin t0)
      exact this
    obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.mp hsu
    · have hk1 : (k:ℝ) * π < 1 * π := by linarith
      have hk2 : (-1:ℝ) * π < k * π := by linarith
      have hk1' : (k:ℝ) < 1 := lt_of_mul_lt_mul_right hk1 pi_pos.le
      have hk2' : (-1:ℝ) < k := lt_of_mul_lt_mul_right hk2 pi_pos.le
      have hk0 : k = 0 := by
        have a1 : k < 1 := by exact_mod_cast hk1'
        have a2 : -1 < k := by exact_mod_cast hk2'
        omega
      rw [hk0] at hk
      simp at hk
      have hu2 : u = 2 * t0 := by linarith
      have hturnu : turn h x u = 0 := by
        rw [turn_fun, hrepf]
        simp only
        have := sym_int (twist h) (twist_odd h hP) B t0 t0
        rw [sub_self, ← two_mul, ← hu2] at this
        rw [this, mul_zero]
      have hroll : (roll x u).1 = -p := by
        have := hpos
        simp only [pos, flow, hturnu, spin_zero] at this
        exact this
      have hin := inner_roll x hx u
      rw [hroll, hxp] at hin
      obtain ⟨hs1, -, -⟩ := hx
      rw [hxp] at hs1
      simp only [Sphere, norm_sq_eq] at hs1
      simp only [Prod.fst_neg, Prod.snd_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.neg_re, Complex.neg_im] at hin
      have hcos : cos u = -1 := by linarith
      have hu0 : 0 < u := by linarith
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hu0.le le_rfl hu1
      rw [cos_pi] at this; linarith
    · have hk1 : ((2 * k + 1 : ℤ) : ℝ) * π < 1 * π := by push_cast; linarith
      have hk2 : (0:ℝ) * π ≤ ((2 * k + 1 : ℤ) : ℝ) * π := by push_cast; linarith
      have a1 : ((2 * k + 1 : ℤ) : ℝ) < 1 := lt_of_mul_lt_mul_right hk1 pi_pos.le
      have a2 : (0:ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) := le_of_mul_le_mul_right hk2 pi_pos
      have b1 : 2 * k + 1 < 1 := by exact_mod_cast a1
      have b2 : 0 ≤ 2 * k + 1 := by exact_mod_cast a2
      omega

lemma sphere_pos {h : ℝ → ℝ} (hP : Profile h) (x : State) (hx : Frame x) (u : ℝ) :
    Sphere (pos h x u) := ((equations hP x hx).2.2.2 u).1.1

lemma pos_zero {h : ℝ → ℝ} (hP : Profile h) (x : State) (hx : Frame x) : pos h x 0 = x.1 := by
  simp only [pos, (equations hP x hx).1]

lemma clock_zero (h : ℝ → ℝ) (x : State) : clock h x 0 = 0 := by simp [clock]

lemma sphere_neg (p : Pt) (hs : Sphere p) : Sphere (-p) := by
  simpa [Sphere] using hs

lemma blaschke {h : ℝ → ℝ} (hP : Profile h) (p : Pt) (hs : Sphere p) (hp : 1 / 2 < |p.2|)
    (d : Pt → Pt → ℝ) (hC : Comparison h d) : Blaschke h d p := by
  obtain ⟨hsymm, htri, hex, hlen, hcorner⟩ := hC
  have W := wiedersehen hP p hs hp
  have hsn := sphere_neg p hs
  have hpp : d p (-p) = π := by
    obtain ⟨x, hx, hx1, u, hu, hpu, hdu⟩ := hex p (-p) hs hsn
    obtain ⟨hcπ, hposπ, hno⟩ := W x hx hx1
    apply le_antisymm
    · have := hlen x hx 0 π pi_pos.le
      rw [pos_zero hP x hx, hx1, hposπ, hcπ, clock_zero] at this; linarith
    · rw [hdu]
      by_contra hc; push Not at hc
      exact hno u hu hc hpu
  refine ⟨hpp, ?_, ?_⟩
  · intro q r hq hr
    obtain ⟨x, hx, hx1, u, hu, hpu, hdu⟩ := hex q r hq hr
    by_cases h2 : 2 * π ≤ u
    · exfalso
      have e1 : pos h x (u - 2 * π) = r := by
        rw [← hpu, pos, pos, ← flow_periodic hP x (u - 2 * π)]; ring_nf
      have e2 : clock h x (u - 2 * π) = clock h x u - 2 * π := by
        have := clock_periodic hP x (u - 2 * π); rw [sub_add_cancel] at this; linarith
      have := hlen x hx 0 (u - 2 * π) (by linarith)
      rw [pos_zero hP x hx, hx1, e1, e2, clock_zero] at this
      linarith [pi_pos]
    · push Not at h2
      have := hlen x hx u (2 * π) h2.le
      have e3 : pos h x (2 * π) = q := by simp only [pos, flow_2pi hP, hx1]
      rw [hpu, e3, clock_2pi hP, hsymm r q hr hq] at this
      linarith
  · intro x hx hx1 a b ha hab hcb
    obtain ⟨hcπ, hposπ, hno⟩ := W x hx hx1
    have hmono := (equations hP x hx).2.2.1
    have hb : b < π := by
      by_contra hc; push Not at hc
      have := hmono.monotone hc; linarith
    have hA := sphere_pos hP x hx a
    have hBs := sphere_pos hP x hx b
    have dpa : d p (pos h x a) ≤ clock h x a := by
      have := hlen x hx 0 a ha
      rwa [pos_zero hP x hx, hx1, clock_zero, sub_zero] at this
    have dAm : d (pos h x a) (-p) = π - clock h x a := by
      apply le_antisymm
      · have := hlen x hx a π (by linarith)
        rwa [hposπ, hcπ] at this
      · have := htri p (pos h x a) (-p) hs hA hsn
        linarith
    have dbm : d (pos h x b) (-p) ≤ π - clock h x b := by
      have := hlen x hx b π hb.le
      rwa [hposπ, hcπ] at this
    refine ⟨?_, ?_⟩
    · apply le_antisymm (hlen x hx a b hab)
      have := htri (pos h x a) (pos h x b) (-p) hA hBs hsn
      linarith
    · intro y hy hy1 u hu hpu hcu
      rcases hu.lt_or_eq with hu0 | hu0
      · have hd : d (pos h y 0) (pos h x π) =
            (clock h y u - clock h y 0) + (clock h x π - clock h x b) := by
          rw [pos_zero hP y hy, hy1, hposπ, dAm, clock_zero, hcu, hcπ]; ring
        have hc2 := hcorner y x hy hx 0 u b π hu0 hb hpu hd
        have hfl : flow h y u = flow h x b := Prod.ext hpu hc2
        have hy' : y = flow h x (b - u) := by
          have e := flow_add hP y u (-u)
          rw [hfl, flow_add hP, add_neg_cancel, (equations hP y hy).1] at e
          rw [← sub_eq_add_neg] at e
          exact e.symm
        have hcl : clock h x (b - u) = clock h x a := by
          have := clock_add hP x (b - u) u
          rw [sub_add_cancel, ← hy'] at this
          linarith
        have hba : b - u = a := hmono.injective hcl
        refine ⟨by linarith, fun s _ => ?_⟩
        rw [hy', hba]
        simp only [pos, flow_add hP]
      · subst hu0
        rw [clock_zero] at hcu
        have hab' : a = b := hmono.injective (by linarith)
        refine ⟨by linarith, fun s hs' => ?_⟩
        have : s = 0 := le_antisymm hs'.2 hs'.1
        subst this
        rw [pos_zero hP y hy, hy1, add_zero]

end X276W3B

open X276W3B OMA.S_mo_347232 in
theorem OMA.solution : type_of% @OMA.S_mo_347232.main := by
  refine ⟨h0, h0_profile, curv_ne, equations h0_profile,
    fun p hs hp => ⟨wiedersehen h0_profile p hs hp, fun d hC => blaschke h0_profile p hs hp d hC⟩,
    fun n => ?_⟩
  let zf : Fin n → ℝ := fun i => ((i : ℝ) + 2) / ((i : ℝ) + 3)
  have hz1 : ∀ i, 1 / 2 < |zf i| := by
    intro i
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg _
    rw [abs_of_pos (by positivity)]
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hz2 : ∀ i, zf i ^ 2 ≤ 1 := by
    intro i
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have h1 : zf i ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 : 0 ≤ zf i := by positivity
    nlinarith
  refine ⟨fun i => ((Real.sqrt (1 - zf i ^ 2) : ℂ), zf i), ?_, fun i => ?_⟩
  · intro i j hij
    have := congrArg Prod.snd hij
    simp only [zf] at this
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
    rw [div_eq_div_iff (by positivity) (by positivity)] at this
    have : (i : ℝ) = j := by linarith
    exact Fin.ext (by exact_mod_cast this)
  · have hsph : Sphere (((Real.sqrt (1 - zf i ^ 2) : ℂ), zf i)) := by
      simp only [Sphere, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (by linarith [hz2 i])]; ring
    exact ⟨hsph, wiedersehen h0_profile _ hsph (hz1 i),
      fun d hC => blaschke h0_profile _ hsph (hz1 i) d hC⟩
