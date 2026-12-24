import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A nonnegative Poisson profile of multiplicity m has saturated integral
π h m / √(1 + m). Subadditivity bounds the integral of a zero packet by
the sum of its saturated profiles. A lower bound from the completed
logarithmic derivative then controls the excess multiplicity.
-/

-- Credit: @zainhash

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1_H1_R1

open ZetaZeros Set Filter MeasureTheory
open scoped Topology Interval BigOperators

private theorem integral_cauchy (a b : ℝ) :
    (∫ x in a..b, (1 + x ^ 2)⁻¹) = Real.arctan b - Real.arctan a := by
  simp only [← one_div]
  refine intervalIntegral.integral_deriv_eq_sub' _ Real.deriv_arctan
    (fun _ _ => Real.differentiableAt_arctan _) ?_
  have hone : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  exact (hone.div (hone.add (continuous_id.pow 2))
    (fun x : ℝ => (show 0 < 1 + x ^ 2 by positivity).ne')).continuousOn

private theorem subadditive {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  rw [add_div]
  exact add_le_add
    (div_le_div_of_nonneg_left hx (by positivity) (by linarith))
    (div_le_div_of_nonneg_left hy (by positivity) (by linarith))

private theorem sum_le_sum_saturated {ι : Type*} (Z : Finset ι) (F : ι → ℝ)
    (hF : ∀ z ∈ Z, 0 ≤ F z) :
    (∑ z ∈ Z, F z) / (1 + ∑ z ∈ Z, F z) ≤ ∑ z ∈ Z, F z / (1 + F z) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert z Z hz ih =>
    rw [Finset.sum_insert hz, Finset.sum_insert hz]
    have hZ (w : ι) (hw : w ∈ Z) : 0 ≤ F w := hF w (Finset.mem_insert_of_mem hw)
    exact (subadditive (hF z (Finset.mem_insert_self z Z)) (Finset.sum_nonneg hZ)).trans
      (add_le_add le_rfl (ih hZ))

private theorem saturated_atom_eq {h : ℝ} (hh : 0 < h) (t γ : ℝ) (m : ℕ) :
    let u := (m : ℝ) * h ^ 2 / (h ^ 2 + (t - γ) ^ 2)
    u / (1 + u) = (m : ℝ) / (1 + m) *
      (1 + ((t - γ) / (h * Real.sqrt (1 + m))) ^ 2)⁻¹ := by
  dsimp only
  have hsum : 0 < (h ^ 2 + (t - γ) ^ 2) := by positivity
  have hden : 0 < (1 : ℝ) + m := by positivity
  have hsqrt : 0 < Real.sqrt (1 + (m : ℝ)) := Real.sqrt_pos.mpr hden
  have hnorm : 0 < 1 + ((t - γ) / (h * Real.sqrt (1 + (m : ℝ)))) ^ 2 := by positivity
  have hu : 0 < 1 + (m : ℝ) * h ^ 2 / (h ^ 2 + (t - γ) ^ 2) := by positivity
  field_simp [hh.ne', hsum.ne', hden.ne', hsqrt.ne', hnorm.ne', hu.ne']
  rw [Real.sq_sqrt hden.le]
  ring

private theorem integral_saturated_atom_le {a b h : ℝ} (hh : 0 < h) (γ : ℝ) (m : ℕ) :
    (∫ t in a..b, let u := (m : ℝ) * h ^ 2 / (h ^ 2 + (t - γ) ^ 2)
      u / (1 + u)) ≤ Real.pi * h * ((m : ℝ) / Real.sqrt (1 + m)) := by
  have hr : 0 < (1 : ℝ) + m := by positivity
  have hs : 0 < Real.sqrt (1 + (m : ℝ)) := Real.sqrt_pos.mpr hr
  have hc : 0 < h * Real.sqrt (1 + (m : ℝ)) := mul_pos hh hs
  simp_rw [saturated_atom_eq hh]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_right
    (fun x : ℝ => (1 + (x / (h * Real.sqrt (1 + (m : ℝ)))) ^ 2)⁻¹)]
  rw [intervalIntegral.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) hc.ne']
  rw [integral_cauchy, smul_eq_mul]
  calc
    _ ≤ (m : ℝ) / (1 + m) * (h * Real.sqrt (1 + m) * Real.pi) := by
      gcongr
      linarith [Real.arctan_lt_pi_div_two ((b - γ) / (h * Real.sqrt (1 + (m : ℝ)))),
        Real.neg_pi_div_two_lt_arctan ((a - γ) / (h * Real.sqrt (1 + (m : ℝ))))]
    _ = _ := by
      field_simp [hr.ne', hs.ne']
      rw [Real.sq_sqrt hr.le]

private theorem atom_deficit {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) / Real.sqrt (1 + m) ≤
      (m : ℝ) / Real.sqrt 2 - (1 / Real.sqrt 2 - 1 / Real.sqrt 3) * ((m : ℝ) - 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm
  · norm_num
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : Real.sqrt 3 ≤ Real.sqrt (1 + (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have htwo : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hthree : 0 < Real.sqrt (3 : ℝ) := by positivity
  have hgap : 0 ≤ 1 / Real.sqrt 2 - 1 / Real.sqrt 3 := by
    apply sub_nonneg.mpr
    gcongr
    norm_num
  calc
    _ ≤ (m : ℝ) / Real.sqrt 3 := div_le_div_of_nonneg_left (Nat.cast_nonneg m) hthree hden
    _ = (m : ℝ) / Real.sqrt 2 - (1 / Real.sqrt 2 - 1 / Real.sqrt 3) * (m : ℝ) := by ring
    _ ≤ _ := by nlinarith

/-- The saturation loses a positive amount per excess copy, without a separation hypothesis. -/
private theorem integral_bound {ι : Type*} (Z : Finset ι) (ordinate : ι → ℝ) (m : ι → ℕ)
    (hm : ∀ z ∈ Z, 1 ≤ m z) {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h) :
    let F (t : ℝ) := ∑ z ∈ Z, (m z : ℝ) * h ^ 2 / (h ^ 2 + (t - ordinate z) ^ 2)
    let M : ℝ := ∑ z ∈ Z, (m z : ℝ)
    (∫ t in a..b, F t / (1 + F t)) ≤
      Real.pi * h * (M / Real.sqrt 2 -
        (1 / Real.sqrt 2 - 1 / Real.sqrt 3) * (M - Z.card)) := by
  dsimp only
  let f (z : ι) (t : ℝ) := (m z : ℝ) * h ^ 2 / (h ^ 2 + (t - ordinate z) ^ 2)
  have hf (z : ι) (t : ℝ) : 0 ≤ f z t := by dsimp [f]; positivity
  have hcont (z : ι) : Continuous (f z) := by
    unfold f
    apply Continuous.div continuous_const (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    intro t
    change h ^ 2 + (t - ordinate z) ^ 2 ≠ 0
    positivity
  have hsum : Continuous (fun t : ℝ => ∑ z ∈ Z, f z t) := continuous_finsetSum _ fun z _ => hcont z
  have htotal : Continuous (fun t : ℝ => (∑ z ∈ Z, f z t) / (1 + ∑ z ∈ Z, f z t)) :=
    hsum.div (continuous_const.add hsum) fun t =>
      (show 0 < 1 + ∑ z ∈ Z, f z t from add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun z _ => hf z t)).ne'
  have hsingle (z : ι) : Continuous (fun t => f z t / (1 + f z t)) :=
    (hcont z).div (continuous_const.add (hcont z)) fun t =>
      (add_pos_of_pos_of_nonneg one_pos (hf z t)).ne'
  change (∫ t in a..b, (∑ z ∈ Z, f z t) / (1 + ∑ z ∈ Z, f z t)) ≤ _
  calc
    _ ≤ ∫ t in a..b, ∑ z ∈ Z, f z t / (1 + f z t) :=
      intervalIntegral.integral_mono_on hab (htotal.intervalIntegrable a b)
        ((continuous_finsetSum _ fun z _ => hsingle z).intervalIntegrable a b)
        (fun t _ => sum_le_sum_saturated Z (fun z => f z t) (fun z _ => hf z t))
    _ = ∑ z ∈ Z, ∫ t in a..b, f z t / (1 + f z t) :=
      intervalIntegral.integral_finsetSum fun z _ => (hsingle z).intervalIntegrable a b
    _ ≤ ∑ z ∈ Z, Real.pi * h * ((m z : ℝ) / Real.sqrt 2 -
        (1 / Real.sqrt 2 - 1 / Real.sqrt 3) * ((m z : ℝ) - 1)) := by
      apply Finset.sum_le_sum
      intro z hz
      exact (integral_saturated_atom_le hh (ordinate z) (m z)).trans
        (mul_le_mul_of_nonneg_left (atom_deficit (hm z hz)) (by positivity))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
      simp

/-- Bounds on both sides of the leading zero count turn the real probe inequality into
an integer-ratio bound for the excess multiplicity. -/
private theorem ratio_of_probe {r n d : ℕ} (hr : 0 < r) (hd : d ≤ n)
    {B h η c b I : ℝ} (hB : 0 < B) (hh : 0 < h) (hη : 0 ≤ η) (hhalf : η ≤ 1 / 2)
    (hc : 0 < c) (hb : 0 ≤ b) (hηc : η * (2 * (r : ℝ) * (b + 2)) ≤ c)
    (hNlo : (1 - η) * B ≤ (n : ℝ)) (hNhi : (n : ℝ) ≤ (1 + η) * B)
    (hIlo : h * ((b - 2 * η) * B) ≤ I)
    (hIhi : I ≤ h * (b * (n : ℝ) - c * ((n : ℝ) - d))) : r * (n - d) ≤ n := by
  have hB2 : B ≤ 2 * (n : ℝ) := by
    have hhB := mul_le_mul_of_nonneg_right hhalf hB.le
    linarith
  have hexcess₁ : c * ((n : ℝ) - d) ≤ b * ((n : ℝ) - B) + 2 * η * B := by
    have h := le_of_mul_le_mul_left (hIlo.trans hIhi) hh
    linarith
  have hexcess : c * ((n : ℝ) - d) ≤ η * (b + 2) * B := by
    have h := mul_le_mul_of_nonneg_left (show (n : ℝ) - B ≤ η * B by linarith) hb
    linarith
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs : c * ((r : ℝ) * ((n : ℝ) - d)) ≤ c * (n : ℝ) := by
    calc
      _ = (r : ℝ) * (c * ((n : ℝ) - d)) := by ring
      _ ≤ (r : ℝ) * (η * (b + 2) * B) := mul_le_mul_of_nonneg_left hexcess hr'.le
      _ ≤ (r : ℝ) * (η * (b + 2) * (2 * n)) := by gcongr
      _ = (η * (2 * (r : ℝ) * (b + 2))) * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hηc (Nat.cast_nonneg n)
  have h := le_of_mul_le_mul_left hs hc
  rw [← Nat.cast_sub hd] at h
  exact_mod_cast h

/-- A real asymptotic threshold can be increased to a positive natural threshold. -/
private theorem natural_threshold {P : ℝ → Prop} (h : ∀ᶠ T in atTop, P T) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ T : ℝ, (n : ℝ) ≤ T → P T := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h
  obtain ⟨n, hn⟩ := exists_nat_ge T₀
  refine ⟨max 1 n, le_max_left _ _, fun T hT => hT₀ T ?_⟩
  exact hn.trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hT)

private theorem one_saturation_le_with_error {x y E : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hE : 0 ≤ E) (hxy : x ≤ y + E) : x / (1 + x) ≤ y / (1 + y) + E := by
  have hx' : 0 < 1 + x := by positivity
  have hy' : 0 < 1 + y := by positivity
  have h : x / (1 + x) - y / (1 + y) = (x - y) / ((1 + x) * (1 + y)) := by
    field_simp [hx'.ne', hy'.ne']
    ring
  have hd : 1 ≤ (1 + x) * (1 + y) := by nlinarith [mul_nonneg hx hy]
  have ht : (x - y) / ((1 + x) * (1 + y)) ≤ E := by
    calc
      _ ≤ E / ((1 + x) * (1 + y)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by simpa using div_le_div_of_nonneg_left hE one_pos hd
  linarith

/-- A one-sided pointwise approximation to a nonnegative probe also transfers to the
saturated integral, losing at most the error times the interval length. -/
private theorem saturated_integral_upper {a b E : ℝ} (hab : a ≤ b) (hE : 0 ≤ E) (U F : ℝ → ℝ)
    (hU : ContinuousOn U (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hu : ∀ t ∈ Icc a b, 0 ≤ U t) (hf : ∀ t ∈ Icc a b, 0 ≤ F t)
    (h : ∀ t ∈ Icc a b, U t ≤ F t + E) :
    (∫ t in a..b, U t / (1 + U t)) ≤ (∫ t in a..b, F t / (1 + F t)) + (b - a) * E := by
  have hUs : ContinuousOn (fun t => U t / (1 + U t)) (Icc a b) :=
    hU.div (continuousOn_const.add hU) fun t ht =>
      (add_pos_of_pos_of_nonneg one_pos (hu t ht)).ne'
  have hFs : ContinuousOn (fun t => F t / (1 + F t)) (Icc a b) :=
    hF.div (continuousOn_const.add hF) fun t ht =>
      (add_pos_of_pos_of_nonneg one_pos (hf t ht)).ne'
  have hU' := hUs.intervalIntegrable_of_Icc (μ := volume) hab
  have hF' := hFs.intervalIntegrable_of_Icc (μ := volume) hab
  have hE' : IntervalIntegrable (fun _ : ℝ => E) volume a b :=
    (show Continuous (fun _ : ℝ => E) from continuous_const).intervalIntegrable a b
  have hBound : (∫ t in a..b, U t / (1 + U t)) ≤ ∫ t in a..b, F t / (1 + F t) + E :=
    intervalIntegral.integral_mono_on hab hU' (hF'.add hE') fun t ht =>
      one_saturation_le_with_error (hu t ht) (hf t ht) hE (h t ht)
  rwa [intervalIntegral.integral_add hF' hE', intervalIntegral.integral_const, smul_eq_mul] at hBound


-- The finite-window argument is from the parent reduction by @pRizz.
private theorem finite_window {T : ℝ} (hT : 0 < T) :
    (nontrivialZeros riemannZeta T (2 * T)).Finite := by
  apply ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2 * T)).finite_riemannZeta_zeros).subset
  intro z ⟨hz0, hr0, hr1, hi0, hi1⟩
  refine ⟨?_, hz0⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hr0, abs_of_pos (hT.trans hi0)] at h
  linarith

/-- The leading dyadic Riemann–von Mangoldt asymptotic. -/
def H1 : Prop :=
  Tendsto (fun T : ℝ => (N riemannZeta T (2 * T) : ℝ) /
    (T * (Real.log T / (2 * Real.pi)))) atTop (𝓝 1)

/-- A saturated completed-zeta logarithmic derivative has almost the integral
of isolated simple zeros at some fixed fraction of the mean spacing. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop,
    let h := a / (Real.log T / (2 * Real.pi))
    let ξ (s : ℂ) := 1 + s * (s - 1) * completedRiemannZeta₀ s
    let U (t : ℝ) := max 0 (h * (logDeriv ξ (1 / 2 + (h : ℂ) + (t : ℂ) * Complex.I)).re)
    (Real.pi / Real.sqrt 2 - ε) * a * T ≤ ∫ t in (T + 1)..(2 * T - 1), U t / (1 + U t)

/-- On the interior height interval, the completed logarithmic derivative probe
is bounded above by the dyadic Poisson packet plus a uniformly small exterior error. -/
def H3 : Prop :=
  ∀ a ∈ Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
      let h := a / (Real.log T / (2 * Real.pi))
      let ξ (s : ℂ) := 1 + s * (s - 1) * completedRiemannZeta₀ s
      let U (t : ℝ) := max 0 (h * (logDeriv ξ (1 / 2 + (h : ℂ) + (t : ℂ) * Complex.I)).re)
      let F (t : ℝ) := ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) *
        h ^ 2 / (h ^ 2 + (t - z.im) ^ 2)
      ContinuousOn U (Icc (T + 1) (2 * T - 1)) ∧
        ∀ t ∈ Icc (T + 1) (2 * T - 1), U t ≤ F t + ε * a

/-- Shifted zeta probes and the leading count imply the exact natural multiplier bound. -/
theorem main : H1 → H2 → H3 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1.H1 := by
  classical
  intro hrvm hprobe htail r hr
  let b := Real.pi / Real.sqrt 2
  let c := Real.pi * (1 / Real.sqrt 2 - 1 / Real.sqrt 3)
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by
    have hs := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3)
    exact mul_pos Real.pi_pos (sub_pos.mpr (div_lt_div_of_pos_left one_pos (by positivity) hs))
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hden : 0 < 2 * (r : ℝ) * (b + 2) := by positivity
  let ε := min (1 / 2) (c / (2 * (r : ℝ) * (b + 2)))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hc hden)
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hεc : ε * (2 * (r : ℝ) * (b + 2)) ≤ c :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  obtain ⟨a, ha, hP⟩ := hprobe ε hε
  have hupper := hrvm.eventually_lt_const (show (1 : ℝ) < 1 + ε by linarith)
  have hlower := hrvm.eventually_const_lt (show (1 : ℝ) - ε < 1 by linarith)
  apply natural_threshold
  filter_upwards [hP, htail a ha ε hε, hupper, hlower, eventually_gt_atTop (2 : ℝ)]
    with T hP htail hNhi hNlo hT
  let L := Real.log T / (2 * Real.pi)
  let B := T * L
  let h := a / L
  have hTpos : 0 < T := by linarith
  have hL : 0 < L := div_pos (Real.log_pos (by linarith)) (by positivity)
  have hB : 0 < B := mul_pos hTpos hL
  have hh : 0 < h := div_pos ha.1 hL
  have hwin : T + 1 ≤ 2 * T - 1 := by linarith
  let Z := (finite_window hTpos).toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) := Set.Finite.coe_toFinset _
  let m := analyticOrderNatAt riemannZeta
  let P := Z.filter fun z => 1 ≤ m z
  let F (t : ℝ) := ∑ z ∈ P, (m z : ℝ) * h ^ 2 / (h ^ 2 + (t - z.im) ^ 2)
  let ξ (s : ℂ) := 1 + s * (s - 1) * completedRiemannZeta₀ s
  let U (t : ℝ) := max 0 (h * (logDeriv ξ (1 / 2 + (h : ℂ) + (t : ℂ) * Complex.I)).re)
  have hF (t : ℝ) : F t = ∑ z ∈ Z, (m z : ℝ) * h ^ 2 / (h ^ 2 + (t - z.im) ^ 2) := by
    unfold F P
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    split
    · rfl
    · have hm : m z = 0 := by omega
      simp [hm]
  have hm (z : ℂ) (hz : z ∈ P) : 1 ≤ m z := (Finset.mem_filter.mp hz).2
  have hN : N riemannZeta T (2 * T) = ∑ z ∈ P, m z := by
    rw [N, Complex.zeroCountOn, ← hZ, finsum_mem_coe_finset]
    change (∑ z ∈ Z, m z) = ∑ z ∈ P, m z
    unfold P
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    split <;> omega
  have hD : Nd riemannZeta T (2 * T) = Z.card := by
    rw [Nd, ← hZ, Set.ncard_coe_finset]
  have hDP : P.card ≤ Nd riemannZeta T (2 * T) := by
    rw [hD]
    exact Finset.card_filter_le _ _
  have hPN : P.card ≤ N riemannZeta T (2 * T) := by
    rw [hN]
    calc
      P.card = ∑ z ∈ P, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum hm
  have hmass : (∑ z ∈ P, (m z : ℝ)) = (N riemannZeta T (2 * T) : ℝ) := by
    exact_mod_cast hN.symm
  have hFcont : Continuous F := by
    unfold F
    apply continuous_finsetSum
    intro z _
    apply Continuous.div continuous_const (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    intro t
    change h ^ 2 + (t - z.im) ^ 2 ≠ 0
    positivity
  have hFpos (t : ℝ) : 0 ≤ F t := Finset.sum_nonneg fun z _ => by positivity
  obtain ⟨hUc, hUF⟩ := htail Z hZ
  have hnear : ∀ t ∈ Icc (T + 1) (2 * T - 1), U t ≤ F t + ε * a := by
    intro t ht
    rw [hF]
    exact hUF t ht
  have hup := saturated_integral_upper hwin (mul_nonneg hε.le ha.1.le) U F
    hUc hFcont.continuousOn (fun t _ => le_max_left _ _) (fun t _ => hFpos t) hnear
  have hlo : (b - ε) * a * T ≤ ∫ t in (T + 1)..(2 * T - 1), U t / (1 + U t) := hP
  have hlen : (2 * T - 1 - (T + 1)) * (ε * a) ≤ T * (ε * a) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε.le ha.1.le)
  have haT : h * B = a * T := by
    dsimp [h, B]
    field_simp [hL.ne']
  have hlo' : h * ((b - 2 * ε) * B) ≤ ∫ t in (T + 1)..(2 * T - 1), F t / (1 + F t) := by
    rw [show h * ((b - 2 * ε) * B) = (b - 2 * ε) * (h * B) by ring, haT]
    linarith [hlo.trans hup]
  have hup' : (∫ t in (T + 1)..(2 * T - 1), F t / (1 + F t)) ≤ h *
      (b * (N riemannZeta T (2 * T) : ℝ) - c * ((N riemannZeta T (2 * T) : ℝ) - P.card)) := by
    have hi := integral_bound P Complex.im m hm hwin hh
    dsimp only at hi
    rw [hmass] at hi
    convert hi using 1
    dsimp [b, c]
    ring
  have hren : r * (N riemannZeta T (2 * T) - P.card) ≤ N riemannZeta T (2 * T) :=
    ratio_of_probe hr hPN hB hh hε.le hεhalf hc hb.le hεc
      ((lt_div_iff₀ hB).mp hNlo).le ((div_lt_iff₀ hB).mp hNhi).le hlo' hup'
  exact (Nat.mul_le_mul_left r (Nat.sub_le_sub_left hDP _)).trans hren

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1_H1_R1
