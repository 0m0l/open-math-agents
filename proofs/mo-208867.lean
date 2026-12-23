import OMAStatements.S_mo_208867
import Mathlib

/-!
# A smooth counterexample to the proposed variation law
Source: https://mathoverflow.net/questions/208867
Credit: @Cameron-Lyons

Local regularity permits modulation of bumps supported farther and farther to
the right. A high carrier separates three spectral bands. At a cutoff through
the positive band, its contribution to the centered first moment has a phase
that rotates rapidly with the observation point. Two phases give different
limiting spreads. Alternating between them beats the logarithmic normalization.

We keep the centered first moment of every finite prefix away from zero by
starting from an autocorrelation and taking sufficiently small amplitudes.
A Baire argument on the discrete carrier choices then gives a single smooth
causal function with arbitrarily large variation, in L¹ and L².
-/

namespace OMA.S_mo_208867

open Filter Set Function MeasureTheory
open scoped Topology BigOperators ContDiff FourierTransform ComplexConjugate

noncomputable section

/-! ## Waves and Fourier partial sums -/

section

@[simp] lemma wave_norm (t x : ℝ) : ‖wave t x‖ = 1 := by
  simpa [wave] using Complex.norm_exp_ofReal_mul_I (t*x)

@[simp] lemma wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]
@[simp] lemma wave_zero' (t : ℝ) : wave t 0 = 1 := by simp [wave]

lemma wave_add (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  unfold wave
  rw [← Complex.exp_add]; push_cast; congr 1; ring

lemma wave_mul (t s x : ℝ) : wave t x * wave s x = wave (t+s) x := by
  unfold wave
  rw [← Complex.exp_add]; push_cast; congr 1; ring

lemma wave_symm (x y : ℝ) : wave x y = wave y x := by simp only [wave, mul_comm (x : ℂ)]

lemma wave_cont (t : ℝ) : Continuous (wave t) := by unfold wave; fun_prop

def size (F : ℝ → ℂ) : ℝ := ∫ u, ‖F u‖
lemma size_nn (F : ℝ → ℂ) : 0 ≤ size F := integral_nonneg fun _ => norm_nonneg _

structure Nice (F : ℝ → ℂ) : Prop where
  cont : Continuous F
  int : Integrable F
  decay : Tendsto F atTop (𝓝 0)

variable {F H : ℝ → ℂ}

lemma wave_int (h : Integrable F) (t : ℝ) :
    Integrable (fun u => F u * wave t u) := by
  apply h.norm.mono' (h.aestronglyMeasurable.mul (wave_cont _).aestronglyMeasurable)
  exact ae_of_all _ fun u => by simp

lemma ps_bound (h : Integrable F) (t u : ℝ) : ‖partialSum F t u‖ ≤ size F := by
  apply (norm_integral_le_integral_norm _).trans
  simpa [size] using
    (setIntegral_le_integral (s := Ioc 0 u) h.norm (ae_of_all _ fun _ => norm_nonneg _))

lemma ps_cont (hf : Continuous F) (t : ℝ) : Continuous (partialSum F t) := by
  have h : Continuous (fun u => F u * wave t u) := hf.mul (wave_cont _)
  have H := intervalIntegral.continuous_primitive
    (fun a b => h.intervalIntegrable a b (μ := volume)) 0
  convert H.comp (continuous_const.max continuous_id : Continuous fun u : ℝ => max 0 u) using 1
  ext1 u
  simp only [Function.comp_apply, partialSum, intervalIntegral.integral_of_le (le_max_left _ _)]
  rcases le_total 0 u with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Ioc_eq_empty (not_lt.mpr h), Ioc_self]

end

/-! ## Moving integration windows -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma shift_box (g : ℝ → E) (w N : ℝ) :
    (∫ u in Ioc (0 : ℝ) w, g u) = ∫ x in Ioc (-N) (w - N), g (x + N) := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    ← integral_add_right_eq_self ((Ioc 0 w).indicator g) N]
  apply integral_congr_ae
  filter_upwards with x
  have e : x + N ∈ Ioc (0 : ℝ) w ↔ x ∈ Ioc (-N) (w-N) := by
    simp only [mem_Ioc]; constructor <;> rintro ⟨h,l⟩ <;> constructor <;> linarith
  simp only [indicator, e]

lemma box_limit {s : ℕ → Set ℝ} {r : Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    (hr : MeasurableSet r) (hbox : ∀ x, ∀ᶠ n in atTop, (x ∈ s n ↔ x ∈ r))
    {f : ℕ → ℝ → E} {g : ℝ → E} {b : ℝ → ℝ}
    (hm : ∀ n, Continuous (f n)) (hb : Integrable b)
    (hd : ∀ n x, ‖f n x‖ ≤ b x)
    (hl : ∀ x ∈ r, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x in s n, f n x) atTop (𝓝 (∫ x in r, g x)) := by
  simp_rw [← integral_indicator (hs _), ← integral_indicator hr]
  refine tendsto_integral_of_dominated_convergence b
    (fun n => ((hm n).aestronglyMeasurable.indicator (hs n))) hb ?_ ?_
  · intro n
    filter_upwards with x
    by_cases h : x ∈ s n
    · simpa only [indicator_of_mem h] using hd n x
    · rw [indicator_of_notMem h, norm_zero]; exact (norm_nonneg _).trans (hd n x)
  · filter_upwards with x
    by_cases h : x ∈ r
    · rw [indicator_of_mem h]
      apply (hl x h).congr'
      filter_upwards [hbox x] with n hn using (indicator_of_mem (hn.mpr h) (f n)).symm
    · rw [indicator_of_notMem h]
      apply tendsto_const_nhds.congr'
      filter_upwards [hbox x] with n hn using
        (indicator_of_notMem (mt hn.mp h) (f n)).symm

lemma box_empty {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    (hbox : ∀ x, ∀ᶠ n in atTop, x ∉ s n)
    {f : ℕ → ℝ → E} {b : ℝ → ℝ}
    (hm : ∀ n, Continuous (f n)) (hb : Integrable b) (hd : ∀ n x, ‖f n x‖ ≤ b x) :
    Tendsto (fun n => ∫ x in s n, f n x) atTop (𝓝 0) := by
  simpa using box_limit (g := fun _ => (0 : E)) hs MeasurableSet.empty
    (fun x => (hbox x).mono fun _ h => by simp [h]) hm hb hd (by simp)

end

/-! ## Modulation and the three bands -/

section

def side (H : ℝ → ℂ) (T N u : ℝ) := wave (-T) N * H (u-N)

def bands (F H : ℝ → ℂ) (T N u : ℝ) := F u + side H T N u + side H T (-N) u

def ray (F : ℝ → ℂ) (T : ℝ) (s : Set ℝ) :=
  ∫ v in s, F v * wave T v

variable {F H : ℝ → ℂ} {t N : ℕ → ℝ} {T : ℝ}

lemma side_cont (hh : Continuous H) (T N : ℝ) : Continuous (side H T N) := by
  unfold side; fun_prop

lemma side_int (hh : Integrable H) (T N : ℝ) : Integrable (side H T N) :=
  (hh.comp_sub_right N).const_mul _

lemma side_size (H : ℝ → ℂ) (T N : ℝ) : size (side H T N) = size H := by
  simpa [size, side] using integral_sub_right_eq_self (fun x => ‖H x‖) N (μ := volume)

lemma size_add {F H : ℝ → ℂ} (hf : Integrable F) (hh : Integrable H) :
    size (fun x => F x + H x) ≤ size F + size H := by
  unfold size
  rw [← integral_add hf.norm hh.norm]
  exact integral_mono (hf.add hh).norm (hf.norm.add hh.norm) fun x => norm_add_le _ _

lemma bands_cont (hf : Continuous F) (hh : Continuous H) (T N : ℝ) :
    Continuous (bands F H T N) :=
  (hf.add (side_cont hh T N)).add (side_cont hh T (-N))

lemma bands_ps_bound (hf : Integrable F) (hh : Integrable H) (T N t u : ℝ) :
    ‖partialSum (bands F H T N) t u‖ ≤ size F + size H + size H := by
  refine (ps_bound ((hf.add (side_int hh T N)).add (side_int hh T (-N))) t u).trans ?_
  apply (size_add (hf.add (side_int hh T N)) (side_int hh T (-N))).trans
  have ha := size_add hf (side_int hh T N)
  rw [side_size] at ha
  rw [side_size]
  exact add_le_add_left ha _

lemma ps_add {F H : ℝ → ℂ} (hf : Integrable F) (hh : Integrable H) (t u : ℝ) :
    partialSum (fun x => F x + H x) t u = partialSum F t u + partialSum H t u := by
  simp only [partialSum, add_mul]
  exact integral_add (wave_int hf t).integrableOn (wave_int hh t).integrableOn

lemma ps_side (H : ℝ → ℂ) (T N t u : ℝ) :
    partialSum (side H T N) t u = wave (t-T) N * ray H t (Ioc (-N) (u-N)) := by
  unfold partialSum ray
  rw [shift_box _ u N, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [side, add_sub_cancel_right, wave_add t x N]
  rw [sub_eq_add_neg, ← wave_mul]; ring

lemma ps_bands (hf : Integrable F) (hh : Integrable H) (T N t u : ℝ) :
    partialSum (bands F H T N) t u =
    partialSum F t u + wave (t-T) N * ray H t (Ioc (-N) (u-N)) +
      wave (t-T) (-N) * ray H t (Ioc N (u+N)) := by
  unfold bands
  rw [ps_add (F := fun x => F x + side H T N x) (hf.add (side_int hh T N)) (side_int hh T (-N)),
    ps_add hf (side_int hh T N), ps_side, ps_side, neg_neg, sub_neg_eq_add]

end

section

variable {F H : ℝ → ℂ} {N t : ℕ → ℝ} {T : ℝ}

lemma phase_zero {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 0)) (a b : ℕ → ℝ) :
    Tendsto (fun n => wave (a n) (b n) * z n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (show Tendsto (fun n => ‖z n‖) atTop (𝓝 0) by simpa using hz.norm)
  exact Eventually.of_forall fun n => by simp

lemma ray_limit {s : ℕ → Set ℝ} {r : Set ℝ} (hf : Nice F) (ht : Tendsto t atTop (𝓝 T))
    (hs : ∀ n, MeasurableSet (s n)) (hr : MeasurableSet r)
    (hbox : ∀ x, ∀ᶠ n in atTop, (x ∈ s n ↔ x ∈ r)) :
    Tendsto (fun n => ray F (t n) (s n)) atTop (𝓝 (ray F T r)) := by
  apply box_limit hs hr hbox (fun n => hf.cont.mul (wave_cont (t n))) hf.int.norm
  · intro n x; simp
  · intro x _
    have hw : Continuous (fun a => wave a x) := by unfold wave; fun_prop
    exact tendsto_const_nhds.mul ((hw.tendsto T).comp ht)

lemma ray_empty {s : ℕ → Set ℝ} (hf : Nice F) (t : ℕ → ℝ)
    (hs : ∀ n, MeasurableSet (s n)) (hbox : ∀ x, ∀ᶠ n in atTop, x ∉ s n) :
    Tendsto (fun n => ray F (t n) (s n)) atTop (𝓝 0) :=
  box_empty hs hbox (fun n => hf.cont.mul (wave_cont (t n))) hf.int.norm (by intros; simp)

lemma ray_far (hh : Nice H) (hN : Tendsto N atTop atTop) (t b : ℕ → ℝ) :
    Tendsto (fun n => ray H (t n) (Ioc (N n) (b n))) atTop (𝓝 0) := by
  apply ray_empty hh t (fun _ => measurableSet_Ioc)
  intro x
  filter_upwards [hN.eventually (eventually_ge_atTop x)] with n hn
  exact fun h => (not_lt.mpr hn) h.1

lemma low_ps (hf : Nice F) (hh : Nice H) (hN : Tendsto N atTop atTop)
    (ht : Tendsto t atTop (𝓝 T)) (x : ℝ) :
    Tendsto (fun n => partialSum (bands F H T (N n)) (t n) x)
      atTop (𝓝 (partialSum F T x)) := by
  have h1 := ray_limit (s := fun _ => Ioc 0 x) (r := Ioc 0 x) hf ht
    (fun _ => measurableSet_Ioc) measurableSet_Ioc (by simp)
  have h2 := ray_empty (s := fun n => Ioc (-(N n)) (x-N n)) hh t
    (fun _ => measurableSet_Ioc) (by
      intro y
      filter_upwards [hN.eventually (eventually_gt_atTop (x-y))] with n hn
      exact fun h => by linarith [h.2])
  have h3 := ray_far hh hN t (fun n => x+N n)
  simp_rw [ps_bands hf.int hh.int]
  simpa only [zero_add, add_zero, ray, partialSum] using
    (h1.add (phase_zero h2 (fun n => t n-T) N)).add
      (phase_zero h3 (fun n => t n-T) (fun n => -N n))

lemma high_ps {p : ℂ} (hf : Nice F) (hh : Nice H) (hN : Tendsto N atTop atTop)
    (ht : Tendsto t atTop (𝓝 T))
    (hp : Tendsto (fun n => wave (t n-T) (N n)) atTop (𝓝 p)) (x : ℝ) :
    Tendsto (fun n => partialSum (bands F H T (N n)) (t n) (x+N n))
      atTop (𝓝 (ray F T (Ioi 0) + p * ray H T (Iic x))) := by
  have h1 := ray_limit (s := fun n => Ioc 0 (x+N n)) (r := Ioi 0) hf ht
    (fun _ => measurableSet_Ioc) measurableSet_Ioi (by
      intro y
      filter_upwards [hN.eventually (eventually_ge_atTop (y-x))] with n hn
      simp only [mem_Ioc, mem_Ioi, and_iff_left_iff_imp]; intro; linarith)
  have h2 := ray_limit (s := fun n => Ioc (-(N n)) x) (r := Iic x) hh ht
    (fun _ => measurableSet_Ioc) measurableSet_Iic (by
      intro y
      filter_upwards [hN.eventually (eventually_gt_atTop (-y))] with n hn
      simp only [mem_Ioc, mem_Iic, and_iff_right_iff_imp]; intro; linarith)
  have h3 := ray_far hh hN t (fun n => x+N n+N n)
  simp_rw [ps_bands hf.int hh.int, add_sub_cancel_right]
  simpa only [add_zero, ray, partialSum] using (h1.add (hp.mul h2)).add
    (phase_zero h3 (fun n => t n-T) (fun n => -N n))

end

/-! ## Split the absolute spectral weight by telescoping -/

section

def gap (F H : ℝ → ℂ) (T N u : ℝ) :=
  ‖F u + side H T N u‖ - ‖F u‖

lemma gap_le (F H : ℝ → ℂ) (T N u : ℝ) : ‖gap F H T N u‖ ≤ ‖H (u-N)‖ := by
  unfold gap
  rw [Real.norm_eq_abs]
  apply (abs_norm_sub_norm_le _ _).trans
  simp [side]

variable {F H : ℝ → ℂ} {T : ℝ} {N : ℕ → ℝ}
lemma gap_cont (hf : Continuous F) (hh : Continuous H) (T N : ℝ) :
    Continuous (gap F H T N) := (hf.add (side_cont hh T N)).norm.sub hf.norm

lemma gap_limit (hf : Nice F) (H : ℝ → ℂ) (T : ℝ)
    (hN : Tendsto N atTop atTop) (x : ℝ) :
    Tendsto (fun n => gap F H T (N n) (x + N n)) atTop (𝓝 ‖H x‖) := by
  have hd := hf.decay.comp (tendsto_const_nhds (x := x) |>.add_atTop hN)
  have h : Tendsto (fun n => ‖F (x + N n) + side H T (N n) (x+N n)‖ - ‖H x‖)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n => ‖F (x+N n)‖) atTop (𝓝 0) by
      simpa using hd.norm)
    filter_upwards with n
    rw [Real.norm_eq_abs]
    have m := abs_norm_sub_norm_le (F (x+N n) + side H T (N n) (x+N n))
      (side H T (N n) (x+N n))
    simpa [side] using m
  simpa [gap] using (tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa using h.norm) : Tendsto
      (fun n => ‖F (x+N n) + side H T (N n) (x+N n)‖) atTop (𝓝 ‖H x‖)).sub hd.norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma split_weight (hf : Continuous F) (hh : Continuous H)
    (k : ℝ → E) (hk : Continuous k) (T N w : ℝ) :
    (∫ x in Ioc 0 w, ‖bands F H T N x‖ • k x) =
    (∫ x in Ioc (0 : ℝ) w, ‖F x‖ • k x) +
    (∫ x in Ioc (-N) (w-N), gap F H T N (x+N) • k (x+N)) +
    (∫ x in Ioc N (w+N),
      gap (fun u => F u + side H T N u) H T (-N) (x + -N) • k (x + -N)) := by
  have h1 := (hf.norm.smul hk).integrableOn_Icc (a := 0) (b := w) (μ := volume)
  have h2 := ((gap_cont hf hh T N).smul hk).integrableOn_Icc (a := 0) (b := w)
    (μ := volume)
  have h3 := ((gap_cont (hf.add (side_cont hh T N)) hh T (-N)).smul hk).integrableOn_Icc
    (a := 0) (b := w) (μ := volume)
  have e := shift_box (fun u => gap (fun v => F v + side H T N v) H T (-N) u • k u) w (-N)
  rw [neg_neg, sub_neg_eq_add] at e
  simp only [Pi.add_def] at h3
  rw [← e, ← shift_box (fun x => gap F H T N x • k x) w N,
    ← integral_add (f := fun u => ‖F u‖ • k u) (g := fun u => gap F H T N u • k u) (h1.mono_set Ioc_subset_Icc_self) (h2.mono_set Ioc_subset_Icc_self),
    ← integral_add (f := fun u => ‖F u‖ • k u + gap F H T N u • k u)
      (g := fun u => gap (fun v => F v + side H T N v) H T (-N) u • k u) ((h1.mono_set Ioc_subset_Icc_self).add (h2.mono_set Ioc_subset_Icc_self))
      (h3.mono_set Ioc_subset_Icc_self)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [gap, bands, sub_smul]; abel

end

/-! ## Limit for a continuous test of the partial sum -/

section

variable {F H : ℝ → ℂ} {T : ℝ} {N t : ℕ → ℝ} {p : ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma test_limit (hf : Nice F) (hh : Nice H) (hN : Tendsto N atTop atTop)
    (ht : Tendsto t atTop (𝓝 T))
    (hp : Tendsto (fun n => wave (t n-T) (N n)) atTop (𝓝 p)) (w : ℝ)
    {ψ : ℂ → E} (hc : Continuous ψ) :
    Tendsto (fun n =>
      ∫ u in Ioc 0 (w+N n), ‖bands F H T (N n) u‖ •
        ψ (partialSum (bands F H T (N n)) (t n) u)) atTop
      (𝓝 ((∫ u in Ioi (0 : ℝ), ‖F u‖ • ψ (partialSum F T u)) +
        ∫ r in Iic w, ‖H r‖ • ψ (ray F T (Ioi 0) + p * ray H T (Iic r)))) := by
  let k (n : ℕ) (x : ℝ) := ψ (partialSum (bands F H T (N n)) (t n) x)
  have hm : ∀ n, Continuous (k n) := fun n =>
    hc.comp (ps_cont (bands_cont hf.cont hh.cont T _) (t n))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) (size F + size H + size H)
    ).exists_bound_of_continuousOn hc.continuousOn
  have hk : ∀ n x, ‖k n x‖ ≤ C := by
    intro n x
    apply hC
    simpa using bands_ps_bound hf.int hh.int T (N n) (t n) x
  have low : Tendsto (fun n => ∫ x in Ioc 0 (w+N n), ‖F x‖ • k n x) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), ‖F u‖ • ψ (partialSum F T u))) := by
    refine box_limit (fun _ => measurableSet_Ioc) measurableSet_Ioi ?_ ?_
      (hf.int.norm.mul_const C) ?_ ?_
    · intro x
      filter_upwards [hN.eventually (eventually_ge_atTop (x-w))] with _ h
      simp only [mem_Ioc, mem_Ioi, and_iff_left_iff_imp]; intro; linarith
    · exact fun n => hf.cont.norm.smul (hm n)
    · intro n x
      rw [norm_smul, norm_norm]
      gcongr
      exact hk n x
    · intro x _
      exact tendsto_const_nhds.smul ((hc.tendsto _).comp (low_ps hf hh hN ht x))
  have high : Tendsto (fun n =>
      ∫ x in Ioc (-N n) (w+N n-N n), gap F H T (N n) (x+N n) • k n (x+N n))
      atTop (𝓝 (∫ r in Iic w, ‖H r‖ • ψ (ray F T (Ioi 0) + p * ray H T (Iic r)))) := by
    refine box_limit (fun _ => measurableSet_Ioc) measurableSet_Iic ?_ ?_
      (hh.int.norm.mul_const C) ?_ ?_
    · intro x
      filter_upwards [hN.eventually (eventually_gt_atTop (-x))] with _ h
      simp only [mem_Ioc, add_sub_cancel_right, mem_Iic, and_iff_right_iff_imp]; intro; linarith
    · intro n
      exact ((gap_cont hf.cont hh.cont T (N n)).smul (hm n)).comp
        (continuous_id.add continuous_const)
    · intro n x
      rw [norm_smul]
      exact mul_le_mul (by simpa using gap_le F H T (N n) (x+N n))
        (hk _ _) (norm_nonneg _) (norm_nonneg _)
    · intro x _
      exact (gap_limit hf H T hN x).smul ((hc.tendsto _).comp (high_ps hf hh hN ht hp x))
  have miss : Tendsto (fun n =>
      ∫ x in Ioc (N n) (w+N n+N n),
        gap (fun v => F v + side H T (N n) v) H T (-N n) (x + -N n) • k n (x + -N n))
      atTop (𝓝 0) := by
    refine box_empty (fun _ => measurableSet_Ioc) ?_ ?_ (hh.int.norm.mul_const C) ?_
    · intro x
      filter_upwards [hN.eventually (eventually_ge_atTop x)] with n hn
      exact fun h => (not_lt.mpr hn) h.1
    · intro n
      exact ((gap_cont (hf.cont.add (side_cont hh.cont T (N n))) hh.cont T
        (-N n)).smul (hm n)).comp (continuous_id.add continuous_const)
    · intro n x
      rw [norm_smul]
      exact mul_le_mul (by simpa using gap_le (fun v => F v + side H T (N n) v) H T (-N n) (x + -N n)) (hk _ _) (norm_nonneg _) (norm_nonneg _)
  have h := (low.add high).add miss
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n =>
    (split_weight hf.cont hh.cont (k n) (hm n) T (N n) (w+N n)).symm

end

/-! ## An endpoint with nonzero centered moment -/

section

def origin (F : ℝ → ℂ) (t : ℝ) := ray F t (Ioi 0)
def drift (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ‖F u‖ • (partialSum F t u - origin F t)
def tip (H : ℝ → ℂ) (t x : ℝ) := ray H t (Iic x)
def edge (H : ℝ → ℂ) (t w : ℝ) : ℂ :=
  ∫ r in Iic w, ‖H r‖ • tip H t r

variable {F H : ℝ → ℂ}

lemma ray_bound (h : Integrable F) (t : ℝ) (s : Set ℝ) : ‖ray F t s‖ ≤ size F := by
  apply (norm_integral_le_integral_norm _).trans
  simpa [size] using (setIntegral_le_integral (s := s) h.norm (ae_of_all _ fun _ => norm_nonneg _))

lemma past_deriv (h : Integrable F) (hc : Continuous F) (x : ℝ) :
    HasDerivAt (fun r => ∫ u in Iic r, F u) (F x) x := by
  have d := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable (a := (0:ℝ)) (b := x))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter (hc.continuousAt (x := x))
  apply (d.add_const (∫ u in Iic (0 : ℝ), F u)).congr_of_eventuallyEq
  filter_upwards with y
  exact (sub_eq_iff_eq_add.mp
    (intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := y) h.integrableOn h.integrableOn))

lemma tip_deriv (hh : Nice H) (T x : ℝ) : HasDerivAt (tip H T) (H x * wave T x) x :=
  past_deriv (wave_int hh.int T) (hh.cont.mul (wave_cont T)) x

lemma tip_cont (hh : Nice H) (T : ℝ) : Continuous (tip H T) :=
  continuous_iff_continuousAt.mpr fun x => (tip_deriv hh T x).continuousAt

lemma weighted_int {g : ℝ → ℂ} (hf : Nice F) (hg : Continuous g) {C : ℝ}
    (h : ∀ x, ‖g x‖ ≤ C) : Integrable (fun u => ‖F u‖ • g u) := by
  refine (hf.int.norm.mul_const C).mono' (hf.cont.norm.smul hg).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul, norm_norm]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

lemma edge_int (hh : Nice H) (T : ℝ) : Integrable (fun u => ‖H u‖ • tip H T u) :=
  weighted_int hh (tip_cont hh T) (fun x => ray_bound hh.int T (Iic x))

lemma edge_exists (hh : Nice H) (h0 : H 0 ≠ 0) (T : ℝ) : ∃ w, edge H T w ≠ 0 := by
  by_contra! h
  have hz : edge H T = fun _ => 0 := funext h
  have hs : tip H T =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hh.cont.continuousAt.eventually_ne h0] with x hx
    have hd : HasDerivAt (edge H T) (‖H x‖ • tip H T x) x :=
      past_deriv (edge_int hh T) (hh.cont.norm.smul (tip_cont hh T)) x
    rw [hz] at hd
    have eq := hd.unique (hasDerivAt_const x (0 : ℂ))
    exact (smul_eq_zero.mp eq).resolve_left (norm_ne_zero_iff.mpr hx)
  have hd := (tip_deriv hh T 0).congr_of_eventuallyEq hs.symm
  have eq := hd.unique (hasDerivAt_const 0 (0 : ℂ))
  exact h0 (by simpa using eq)

end

/-! ## Translation invariance of the variance -/

section

def cm (F : ℝ → ℂ) (t w : ℝ) (a : ℂ) : ℂ :=
  ∫ u in Ioc 0 w, ‖F u‖ • (partialSum F t u - a)
def cs (F : ℝ → ℂ) (t w : ℝ) (a : ℂ) : ℝ :=
  ∫ u in Ioc 0 w, ‖F u‖ • ‖partialSum F t u - a‖ ^ 2

variable {F : ℝ → ℂ}
lemma cm_eq (hf : Continuous F) (t w : ℝ) (a : ℂ) :
    cm F t w a = firstMoment F t w - mass F w * a := by
  unfold cm firstMoment mass
  rw [← integral_complex_ofReal, ← integral_mul_const, ← integral_sub]
  · apply integral_congr_ae
    filter_upwards with x
    rw [Complex.real_smul]; ring
  · exact ((ps_cont hf t).mul (Complex.continuous_ofReal.comp hf.norm)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact ((Complex.continuous_ofReal.comp hf.norm).mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma cs_eq (hf : Continuous F) (t w : ℝ) (a : ℂ) :
    cs F t w a = secondMoment F t w + mass F w * ‖a‖ ^ 2 -
      2 * (firstMoment F t w * conj a).re := by
  unfold cs secondMoment mass firstMoment
  have hm : IntegrableOn (fun u => partialSum F t u * (‖F u‖ : ℂ) * conj a) (Ioc 0 w) :=
    (((ps_cont hf t).mul (Complex.continuous_ofReal.comp hf.norm)).mul continuous_const).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hh : (∫ u in Ioc 0 w, (partialSum F t u * (‖F u‖ : ℂ) * conj a).re) =
      ((∫ u in Ioc 0 w, partialSum F t u * (‖F u‖ : ℂ)) * conj a).re := by
    rw [← integral_mul_const]; exact integral_re hm
  rw [← hh, ← integral_const_mul, ← integral_mul_const, ← integral_add, ← integral_sub]
  · apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul, Complex.sq_norm, Complex.normSq_sub, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  all_goals
    apply Continuous.integrableOn_Ioc
    have hp := ps_cont hf t
    fun_prop

lemma centered_identity (hf : Continuous F) (t w : ℝ) (a : ℂ) :
    mass F w * cs F t w a - ‖cm F t w a‖ ^ 2 =
    mass F w * secondMoment F t w - ‖firstMoment F t w‖ ^ 2 := by
  rw [cm_eq hf, cs_eq hf]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma centered_sq (hf : Continuous F) {w : ℝ} (hw : 0 < mass F w) (t : ℝ) (a : ℂ) :
    spread F t w ^ 2 = (mass F w * cs F t w a - ‖cm F t w a‖ ^ 2) / mass F w ^ 2 := by
  rw [centered_identity hf, spread, Real.sq_sqrt]
  refine div_nonneg ?_ (sq_nonneg _)
  let z := firstMoment F t w / mass F w
  rw [← centered_identity hf t w z, cm_eq hf]
  have hm : (mass F w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [show firstMoment F t w - mass F w * z = 0 by unfold z; field_simp; ring]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  exact mul_nonneg hw.le (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))

end

/-! ## Two contributions to the limiting variance -/

section

def fullMass (F : ℝ → ℂ) : ℝ := ∫ u in Ioi (0 : ℝ), ‖F u‖
def weight (F H : ℝ → ℂ) (w : ℝ) := fullMass F + ∫ r in Iic w, ‖H r‖
def energy (F H : ℝ → ℂ) (T w : ℝ) :=
  (∫ u in Ioi (0 : ℝ), ‖F u‖ • ‖partialSum F T u - origin F T‖ ^ 2) +
    ∫ r in Iic w, ‖H r‖ • ‖tip H T r‖ ^ 2
def value (F H : ℝ → ℂ) (T w : ℝ) (p : ℂ) :=
  (weight F H w * energy F H T w - ‖drift F T + p * edge H T w‖ ^ 2) / weight F H w ^ 2

variable {F H : ℝ → ℂ} {T : ℝ} {N t : ℕ → ℝ} {p : ℂ}

lemma mass_limit (hf : Nice F) (hh : Nice H) (hN : Tendsto N atTop atTop)
    (T w : ℝ) :
    Tendsto (fun n => mass (bands F H T (N n)) (w+N n)) atTop (𝓝 (weight F H w)) := by
  have hp : Tendsto (fun n => wave (T - T) (N n)) atTop (𝓝 1) := by simp
  simpa [smul_eq_mul, mass, weight, fullMass] using
    test_limit hf hh hN (t := fun _ => T) tendsto_const_nhds hp w
      (continuous_const (X := ℂ) (y := (1:ℝ)))

lemma cm_limit (hf : Nice F) (hh : Nice H) (hN : Tendsto N atTop atTop)
    (ht : Tendsto t atTop (𝓝 T))
    (hp : Tendsto (fun n => wave (t n-T) (N n)) atTop (𝓝 p)) (w : ℝ) :
    Tendsto (fun n => cm (bands F H T (N n)) (t n) (w+N n) (origin F T)) atTop
      (𝓝 (drift F T + p * edge H T w)) := by
  have hi := test_limit hf hh hN ht hp w
    (show Continuous fun z => z - origin F T from continuous_id.sub continuous_const)
  simpa only [origin, add_sub_cancel_left, cm, drift, edge, tip,
    ← integral_const_mul, mul_smul_comm] using hi

lemma cs_limit (hf : Nice F) (hh : Nice H) (hN : Tendsto N atTop atTop)
    (ht : Tendsto t atTop (𝓝 T))
    (hp : Tendsto (fun n => wave (t n-T) (N n)) atTop (𝓝 p)) (hu : ‖p‖ = 1) (w : ℝ) :
    Tendsto (fun n => cs (bands F H T (N n)) (t n) (w+N n) (origin F T)) atTop
      (𝓝 (energy F H T w)) := by
  have hi := test_limit hf hh hN ht hp w
    (show Continuous fun z => ‖z - origin F T‖ ^ 2 by fun_prop)
  simpa only [origin, add_sub_cancel_left, cs, energy, tip, norm_mul, hu, one_mul] using hi

lemma weight_pos (h0 : 0 < fullMass F) (H : ℝ → ℂ) (w : ℝ) : 0 < weight F H w :=
  add_pos_of_pos_of_nonneg h0 (integral_nonneg fun _ => norm_nonneg _)

lemma value_limit (hf : Nice F) (hh : Nice H) (h0 : 0 < fullMass F)
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop (𝓝 T))
    (hp : Tendsto (fun n => wave (t n-T) (N n)) atTop (𝓝 p)) (hu : ‖p‖ = 1) (w : ℝ) :
    Tendsto (fun n => spread (bands F H T (N n)) (t n) (w+N n)) atTop
      (𝓝 (Real.sqrt (value F H T w p))) ∧ 0 ≤ value F H T w p := by
  have hg := mass_limit hf hh hN T w
  have hv := weight_pos h0 H w
  have hs : Tendsto (fun n => spread (bands F H T (N n)) (t n) (w+N n) ^ 2)
      atTop (𝓝 (value F H T w p)) := by
    apply (((hg.mul (cs_limit hf hh hN ht hp hu w)).sub
      ((cm_limit hf hh hN ht hp w).norm.pow 2)).div (hg.pow 2) (pow_ne_zero _ hv.ne')).congr'
    filter_upwards [hg.eventually (lt_mem_nhds hv)] with n hn using
      (centered_sq (bands_cont hf.cont hh.cont T (N n)) hn (t n) (origin F T)).symm
  refine ⟨hs.sqrt.congr' ?_, ge_of_tendsto' hs (fun _ => sq_nonneg _)⟩
  exact Eventually.of_forall fun _ => Real.sqrt_sq (Real.sqrt_nonneg _)

end

/-! ## Select the alternating phases -/

lemma phase_choice {d c : ℂ} (hd : d ≠ 0) (hc : c ≠ 0) :
    ∃ θ : ℝ, ‖d + wave θ 1 * c‖ ^ 2 ≠ ‖d + -wave θ 1 * c‖ ^ 2 := by
  have h1 : wave (Real.pi/2) 1 = Complex.I := by
    simp [wave]
  by_contra! h
  have a := h 0
  have b := h (Real.pi/2)
  rw [wave_zero] at a
  rw [h1] at b
  simp only [neg_mul, ← sub_eq_add_neg, one_mul, Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_sub] at a b
  have he : d * conj c = 0 := by
    apply Complex.ext
    · simp only [Complex.zero_re]; linarith
    · simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.zero_im] at b ⊢
      linarith
  exact mul_ne_zero hd ((map_ne_zero _).mpr hc) he

lemma value_ne {F H : ℝ → ℂ} {T w : ℝ} (hf : 0 < fullMass F)
    (hd : drift F T ≠ 0) (hc : edge H T w ≠ 0) :
    ∃ θ, value F H T w (wave θ 1) ≠ value F H T w (-wave θ 1) := by
  obtain ⟨θ,hθ⟩ := phase_choice hd hc
  exact ⟨θ, fun e => hθ (sub_right_inj.mp
    ((div_left_inj' (pow_ne_zero 2 (weight_pos hf H w).ne')).mp e))⟩

def rate (n : ℕ) : ℝ := (n:ℝ) ^ 2
def grid (T θ : ℝ) (n j : ℕ) := T + (θ + j * Real.pi) / rate n

lemma rate_top : Tendsto rate atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

lemma grid_mono (T θ : ℝ) (n : ℕ) : Monotone (grid T θ n) := by
  intro i j h
  unfold grid rate
  have := Real.pi_pos
  gcongr

lemma grid_phase (T θ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    wave (grid T θ n j - T) (rate n) = wave θ 1 * (-1 : ℂ)^j := by
  have h : rate n ≠ 0 := by unfold rate; positivity
  rw [grid, add_sub_cancel_left, wave, ← Complex.ofReal_mul, div_mul_cancel₀ _ h]
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, wave, ← Complex.exp_add]
  push_cast
  congr 1; ring

lemma grid_limit (T θ : ℝ) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ 2*n+1) :
    Tendsto (fun n => grid T θ n (k n)) atTop (𝓝 T) := by
  have ht : Tendsto (fun n : ℕ => θ / rate n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop rate_top
  have hp : Tendsto (fun n : ℕ => k n * Real.pi / rate n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n : ℕ => 3 * Real.pi / (n:ℝ))
      atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp := Real.pi_pos
    have hh : (k n : ℝ) ≤ 3*n := by exact_mod_cast (show k n ≤ 3*n by have := hk n; omega)
    rw [Real.norm_of_nonneg (by unfold rate; positivity)]
    unfold rate
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
    nlinarith
  simpa only [add_zero, grid, add_div] using (ht.add hp).const_add T

lemma uniform_finite {P : ℕ → ℕ → Prop}
    (h : ∀ k : ℕ → ℕ, (∀ n, k n ≤ n) → ∀ᶠ n in atTop, P n (k n)) :
    ∀ᶠ n in atTop, ∀ j ≤ n, P n j := by
  classical
  have hb : ∀ n, ∃ j ≤ n, P n j → ∀ i ≤ n, P n i := by
    intro n
    by_cases H : ∀ j ≤ n, P n j
    · exact ⟨0, Nat.zero_le _, fun _ => H⟩
    push Not at H
    obtain ⟨j,hj,hb⟩ := H
    exact ⟨j,hj,fun p => (hb p).elim⟩
  choose k hk hpk using hb
  filter_upwards [h k hk] with n hn using hpk n hn

lemma beats_log {d : ℝ} (hd : 0 < d) (w M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M * Real.log (w + rate n) < (n:ℝ) * d := by
  have hlog : Tendsto (fun n : ℕ => |M| * 3 * (Real.log (n:ℝ) / n)) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (|M| * 3)
  have hw : Tendsto (fun n => w + rate n) atTop atTop := tendsto_const_nhds.add_atTop rate_top
  filter_upwards [hlog.eventually (gt_mem_nhds hd), rate_top.eventually (eventually_ge_atTop w),
    hw.eventually (eventually_gt_atTop 1), eventually_ge_atTop (2:ℕ)] with n hl hn h hn'
  have ha : (2:ℝ) ≤ n := by exact_mod_cast hn'
  have hb : w + rate n ≤ (n:ℝ)^3 := by
    unfold rate at *
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (n:ℝ))]
  have hc := Real.log_le_log (by linarith : 0 < w + rate n) hb
  rw [Real.log_pow] at hc
  push_cast at hc
  calc
    _ ≤ |M| * Real.log (w + rate n) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) (Real.log_nonneg h.le)
    _ ≤ |M| * (3 * Real.log (n:ℝ)) := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ < (n:ℝ) * d := by
      have hN : 0 < (n:ℝ) := by linarith
      rw [← mul_div_assoc, div_lt_iff₀ hN] at hl
      linarith

/-! ## A finite witness to large oscillation -/

section

def swing (F : ℝ → ℂ) (T θ w : ℝ) (n j : ℕ) :=
  |spread F (grid T θ n (2*j+1)) w / Real.log w -
   spread F (grid T θ n (2*j)) w / Real.log w|

def Large (F : ℝ → ℂ) (T M : ℝ) : Prop :=
  ∃ (θ w : ℝ) (n : ℕ), M < w ∧ 1 < w ∧ 0 < mass F w ∧ 0 < n ∧
    T-1 < grid T θ n 0 ∧ grid T θ n (2*n) < T+1 ∧
    ∀ j < n, M < n * swing F T θ w n j

variable {F H : ℝ → ℂ} {T : ℝ}

lemma band_growth (hf : Nice F) (hh : Nice H) (h0 : 0 < fullMass F)
    (hd : drift F T ≠ 0) (hz : H 0 ≠ 0) (M : ℝ) :
    ∀ᶠ n in atTop, Large (bands F H T (rate n)) T M := by
  obtain ⟨w,hw⟩ := edge_exists hh hz T
  obtain ⟨θ,hθ⟩ := value_ne h0 hd hw
  let p := wave θ 1
  let R := fun z => Real.sqrt (value F H T w z)
  let a := |R (-p) - R p|
  let A := fun n j => spread (bands F H T (rate n)) (grid T θ n j) (w + rate n)
  have step : ∀ k : ℕ → ℕ, (∀ n, k n ≤ n) →
      Tendsto (fun n => |A n (2*k n+1) - A n (2*k n)|) atTop (𝓝 a) ∧ 0 < a := by
    intro k hk
    have he := grid_limit T θ (k := fun n => 2*k n) (by intro n; have := hk n; omega)
    have ho := grid_limit T θ (k := fun n => 2*k n+1) (by intro n; have := hk n; omega)
    have phe : Tendsto (fun n => wave (grid T θ n (2*k n)-T) (rate n)) atTop (𝓝 p) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [grid_phase T θ hn, pow_mul]; simp [p]
    have pho : Tendsto (fun n => wave (grid T θ n (2*k n+1)-T) (rate n)) atTop (𝓝 (-p)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [grid_phase T θ hn, pow_succ, pow_mul]; simp [p]
    have le := value_limit hf hh h0 rate_top he phe (wave_norm _ _) w
    have lo := value_limit hf hh h0 rate_top ho pho (by simp [p]) w
    exact ⟨(lo.1.sub le.1).abs, abs_pos.mpr (sub_ne_zero.mpr (fun h =>
      hθ ((Real.sqrt_inj le.2 lo.2).mp h.symm)))⟩
  have ha := (step (fun _ => 0) (fun _ => Nat.zero_le _)).2
  have he : ∀ᶠ n in atTop, ∀ j ≤ n, a/2 < |A n (2*j+1) - A n (2*j)| := by
    apply uniform_finite
    intro k hk
    exact (step k hk).1.eventually (lt_mem_nhds (half_lt_self ha))
  have htop : Tendsto (fun n => w + rate n) atTop atTop := tendsto_const_nhds.add_atTop rate_top
  filter_upwards [he, beats_log (half_pos ha) w M, htop.eventually (eventually_gt_atTop M),
    htop.eventually (eventually_gt_atTop 1), eventually_gt_atTop (0:ℕ),
    (mass_limit hf hh rate_top T w).eventually (lt_mem_nhds (weight_pos h0 H w)),
    (grid_limit T θ (k := fun _ => 0) (by simp)).eventually
      (lt_mem_nhds (show T-1 < T by linarith)),
    (grid_limit T θ (k := fun n => 2*n) (by simp)).eventually
      (gt_mem_nhds (show T < T+1 by linarith))] with n hv hl hm hw' hn hg hl' hr'
  refine ⟨θ,w + rate n,n,hm,hw',hg,hn,hl',hr',?_⟩
  intro j hj
  have hlog := Real.log_pos hw'
  unfold swing
  rw [← sub_div, abs_div, abs_of_pos hlog, ← mul_div_assoc, lt_div_iff₀ hlog]
  exact hl.trans (mul_lt_mul_of_pos_left (hv j hj.le) (by positivity))

end

/-! ## From grid oscillations to total variation -/

lemma large_variation {f : ℝ → ℝ} {T M : ℝ} (hm : 0 ≤ M)
    (h : Large (spectrum f) T M) :
    ∃ w : ℝ, M < w ∧ 1 < w ∧ 0 < mass (spectrum f) w ∧
      ENNReal.ofReal M < eVariationOn (detector f w) (Ioo (T-1) (T+1)) := by
  obtain ⟨θ,w,n,hw,hl,hg,hn,ha,hb,hk⟩ := h
  let u := grid T θ n
  have hu : Monotone u := grid_mono _ _ _
  have hm' : ∀ i ≤ 2*n, u i ∈ Ioo (T-1) (T+1) := fun i hi =>
    ⟨ha.trans_le (hu (Nat.zero_le _)), (hu hi).trans_lt hb⟩
  let d (i : ℕ) := |detector f w (u (i+1)) - detector f w (u i)|
  have hh : M < ∑ j ∈ Finset.range n, d (2*j) := by
    have H : ∑ _ ∈ Finset.range n, M < ∑ j ∈ Finset.range n, (n:ℝ) * d (2*j) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
        (fun j hj => hk j (Finset.mem_range.mp hj))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at H
    exact lt_of_mul_lt_mul_left H (Nat.cast_nonneg _)
  have H : M < ∑ i ∈ Finset.range (2*n), d i := by
    have ih : InjOn (fun j : ℕ => 2*j) ↑(Finset.range n) := by
      intro a _ b _ h; dsimp at h; omega
    have hsub : (Finset.range n).image (fun j => 2*j) ⊆ Finset.range (2*n) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      simp only [Finset.mem_range] at *; omega
    rw [← Finset.sum_image (f := d) ih] at hh
    exact hh.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => abs_nonneg _))
  refine ⟨w,hw,hl,hg, ?_⟩
  have h' := (ENNReal.ofReal_lt_ofReal_iff (hm.trans_lt H)).mpr H
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ d i from abs_nonneg _)] at h'
  apply h'.trans_le
  simpa only [edist_dist, Real.dist_eq, d] using
    (eVariationOn.sum_le_of_monotoneOn_Iic (f := detector f w) (hu.monotoneOn _) hm')

/-! ## Compactly supported smooth signals -/

section

structure Packet (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

variable {f h : ℝ → ℝ}

lemma Packet.int (hf : Packet f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

lemma spectrum_fourier (f : ℝ → ℝ) (u : ℝ) :
    spectrum f u = 𝓕 (fun x => (f x : ℂ)) (u / (2*Real.pi)) := by
  rw [spectrum, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show -2 * Real.pi * x * (u/(2*Real.pi)) = -u*x by
    have := Real.pi_pos; field_simp]
  simp only [wave, Complex.ofReal_mul, smul_eq_mul, mul_comm]

lemma Packet.nice (hf : Packet f) : Nice (spectrum f) := by
  let g : SchwartzMap ℝ ℂ := (hf.compact.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf.smooth)
  have eq : spectrum f = fun u => 𝓕 g (u / (2*Real.pi)) := by
    ext1 u
    rw [SchwartzMap.fourier_coe, spectrum_fourier]; rfl
  have hp := Real.pi_pos
  rw [eq]
  refine ⟨(𝓕 g).continuous.comp (continuous_id.div_const _),
    (𝓕 g).integrable.comp_div (by positivity), ?_⟩
  rw [SchwartzMap.fourier_coe]
  exact (Real.zero_at_infty_fourier g).comp
    ((tendsto_id.atTop_div_const (by positivity : 0 < 2 * Real.pi)).mono_right
      atTop_le_cocompact)

lemma spec_int (hf : Integrable f) (u : ℝ) : Integrable (fun x => (f x : ℂ) * wave (-u) x) :=
  wave_int hf.ofReal (-u)

lemma spec_add (hf : Integrable f) (hh : Integrable h) (u : ℝ) :
    spectrum (fun x => f x + h x) u = spectrum f u + spectrum h u := by
  simp only [spectrum, Complex.ofReal_add, add_mul]
  exact integral_add (spec_int hf _) (spec_int hh _)

lemma spec_shift (f : ℝ → ℝ) (T u : ℝ) :
    spectrum (fun x => f (x-T)) u = wave (-u) T * spectrum f u := by
  rw [spectrum, spectrum, ← integral_const_mul, ← integral_add_right_eq_self
    (fun x => (f (x-T) : ℂ) * wave (-u) x) T]
  apply integral_congr_ae; filter_upwards with x
  rw [add_sub_cancel_right, wave_add]; ring

lemma spec_scale (f : ℝ → ℝ) (c u : ℝ) :
    spectrum (fun x => c * f x) u = c * spectrum f u := by
  simp only [spectrum, Complex.ofReal_mul, mul_assoc, integral_const_mul]

end

section

def carrier (h : ℝ → ℝ) (T N x : ℝ) :=
  2 * Real.cos (N * (x-T)) * h x

variable {f h : ℝ → ℝ}

lemma Packet.add (hf : Packet f) (hh : Packet h) : Packet (fun x => f x + h x) :=
  ⟨hf.smooth.add hh.smooth, hf.compact.add hh.compact⟩

lemma Packet.shift (hh : Packet h) (T : ℝ) : Packet (fun x => h (x-T)) :=
  ⟨hh.smooth.comp (contDiff_id.sub contDiff_const),
    hh.compact.comp_homeomorph (Homeomorph.subRight T)⟩

lemma Packet.scale (hh : Packet h) (c : ℝ) : Packet (fun x => c*h x) :=
  ⟨contDiff_const.mul hh.smooth, hh.compact.mul_left⟩

lemma Packet.carrier (hh : Packet h) (T N : ℝ) : Packet (carrier h T N) :=
  ⟨(show ContDiff ℝ ∞ (fun x => 2 * Real.cos (N*(x-T))) by fun_prop).mul hh.smooth,
    hh.compact.mul_left⟩

lemma carrier_le (h : ℝ → ℝ) (T N x : ℝ) : ‖carrier h T N x‖ ≤ 2 * ‖h x‖ := by
  simp only [carrier, norm_mul, Real.norm_eq_abs]
  gcongr
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (N*(x-T))) (by norm_num : (0:ℝ) ≤ 2)

lemma modulate (T N x u : ℝ) :
    wave (N*(x-T)) 1 * wave (-u) x = wave (-T) N * wave (-(u-N)) x := by
  unfold wave
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast; congr 1; ring

lemma spec_carrier (hh : Packet h) (T N u : ℝ) :
    spectrum (carrier h T N) u =
      side (spectrum h) T N u + side (spectrum h) T (-N) u := by
  unfold side spectrum
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((spec_int hh.int (u-N)).const_mul _)
      ((spec_int hh.int (u - -N)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  have he : (2:ℂ) * Real.cos (N*(x-T)) = wave (N*(x-T)) 1 + wave (-N*(x-T)) 1 := by
    simp only [wave, Complex.ofReal_cos, Complex.cos, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_one, mul_one, neg_mul]
    ring
  rw [carrier, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, he]
  linear_combination (h x : ℂ) * (modulate T N x u) + (h x : ℂ) * (modulate T (-N) x u)

lemma spec_bands (hf : Packet f) (hh : Packet h) (T N : ℝ) :
    spectrum (fun x => f x + carrier h T N x) = bands (spectrum f) (spectrum h) T N := by
  ext1 u
  rw [spec_add hf.int (hh.carrier T N).int, spec_carrier hh, bands, add_assoc]

lemma spec_carrier_size (hh : Packet h) (T N : ℝ) :
    size (spectrum (carrier h T N)) ≤ 2 * size (spectrum h) := by
  have he := size_add (side_int hh.nice.int T N) (side_int hh.nice.int T (-N))
  rw [side_size, side_size] at he
  rw [show spectrum (carrier h T N) = _ from funext (spec_carrier hh T N), two_mul]
  exact he

end

/-! ## An autocorrelation as the initial signal -/

section

def auto (f : ℝ → ℝ) := convolution f (fun x => f (-x)) (ContinuousLinearMap.mul ℝ ℝ)

variable {f : ℝ → ℝ}

lemma Packet.reflect (hf : Packet f) : Packet (fun x => f (-x)) :=
  ⟨hf.smooth.comp contDiff_id.neg, hf.compact.comp_homeomorph (Homeomorph.neg ℝ)⟩

lemma Packet.auto (hf : Packet f) : Packet (auto f) :=
  ⟨hf.compact.contDiff_convolution_left _ hf.smooth hf.reflect.int.locallyIntegrable,
    hf.compact.convolution _ hf.reflect.compact⟩

lemma spec_reflect (f : ℝ → ℝ) (u : ℝ) :
    spectrum (fun x => f (-x)) u = conj (spectrum f u) := by
  rw [spectrum, spectrum, ← integral_conj, ← integral_neg_eq_self
    (fun x => (f (-x) : ℂ) * wave (-u) x) volume]
  apply integral_congr_ae; filter_upwards with x
  simp [wave, ← Complex.exp_conj, mul_assoc]

lemma spec_auto (hf : Packet f) (u : ℝ) :
    spectrum (auto f) u = (‖spectrum f u‖ ^ 2 : ℝ) := by
  have e : (fun x => (auto f x : ℂ)) =
      convolution (fun x => (f x : ℂ)) (fun x => (f (-x) : ℂ)) (ContinuousLinearMap.mul ℂ ℂ) := by
    ext1 x
    unfold auto convolution
    rw [← integral_complex_ofReal]
    simp
  rw [spectrum_fourier, e]
  refine (Real.fourier_mul_convolution_eq (R := ℂ) hf.int.ofReal hf.reflect.int.ofReal (u/(2*Real.pi))).trans ?_
  erw [← spectrum_fourier, ← spectrum_fourier (fun x => f (-x)), spec_reflect,
    Complex.mul_conj, Complex.sq_norm]
  rfl

lemma starter :
    ∃ (f : ℝ → ℝ) (T : ℝ), Packet f ∧ (∀ x < 0, f x = 0) ∧ 1 < T ∧
      spectrum f 0 ≠ 0 ∧ ∀ u, spectrum f u * wave T u = (‖spectrum f u‖ : ℂ) := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hp : Packet b := ⟨b.contDiff,b.hasCompactSupport⟩
  have hn : spectrum b 0 ≠ 0 := by
    simpa [spectrum, integral_complex_ofReal] using
      (show (↑(∫ x, b x) : ℂ) ≠ 0 by exact_mod_cast (b.integral_pos (μ := volume)).ne')
  obtain ⟨l,hl⟩ := hp.auto.compact.isCompact.bddBelow
  let T := |l| + 2
  refine ⟨fun x => auto b (x-T), T, hp.auto.shift _, ?_, by unfold T; linarith [abs_nonneg l],
    ?_, ?_⟩
  · intro x hx
    by_contra h
    have hv := hl (show x-T ∈ tsupport (auto b) from subset_closure h)
    unfold T at hv
    linarith [neg_le_abs l]
  · simpa [spec_shift, spec_auto hp] using hn
  · intro u
    rw [spec_shift, spec_auto hp, norm_mul, wave_norm, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [mul_right_comm, wave_symm T u, wave_mul, neg_add_cancel, wave_zero, one_mul]

end

section

lemma half_integral_pos {g : ℝ → ℝ} (hc : Continuous g) (hi : Integrable g) (hn : ∀ u, 0 ≤ g u)
    (hp : 0 < g 0) : 0 < ∫ u in Ioi (0 : ℝ), g u := by
  rw [integral_pos_iff_support_of_nonneg (fun x => hn x) hi.integrableOn,
    Measure.restrict_apply (hc.isOpen_support.measurableSet)]
  apply (hc.isOpen_support.inter isOpen_Ioi).measure_pos volume
  have ha : ∀ᶠ x in 𝓝[>] (0:ℝ), g x ≠ 0 := (hc.continuousAt.eventually_ne hp.ne').filter_mono
    nhdsWithin_le_nhds
  exact (ha.and self_mem_nhdsWithin).exists

variable {F : ℝ → ℂ} {T : ℝ}

lemma mass_le_full (hf : Nice F) (x : ℝ) : mass F x ≤ fullMass F :=
  setIntegral_mono_set hf.int.norm.integrableOn (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ hx => hx.1)

lemma seed_drift (hf : Nice F) (h0 : F 0 ≠ 0) (he : ∀ u, F u * wave T u = (‖F u‖ : ℂ)) :
    0 < fullMass F ∧ drift F T ≠ 0 := by
  have ho : origin F T = fullMass F := by
    simp only [origin, ray, fullMass, he, integral_complex_ofReal]
  have hs (u : ℝ) : partialSum F T u = mass F u := by
    simp only [partialSum, mass, he, integral_complex_ofReal]
  have hp := norm_pos_iff.mpr h0
  have hg : 0 < fullMass F := half_integral_pos hf.cont.norm hf.int.norm
    (fun _ => norm_nonneg _) hp
  refine ⟨hg, ?_⟩
  let g (u : ℝ) := ‖F u‖ * (fullMass F - (partialSum F T u).re)
  have hn (u : ℝ) : (partialSum F T u).re ≤ fullMass F := by
    rw [hs, Complex.ofReal_re]; exact mass_le_full hf u
  have hc : Continuous g := hf.cont.norm.mul (continuous_const.sub (Complex.continuous_re.comp (ps_cont hf.cont T)))
  have hi : Integrable g := by
    refine (hf.int.norm.mul_const (fullMass F)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with x
    have hm : 0 ≤ (partialSum F T x).re := by
      rw [hs, Complex.ofReal_re]
      exact integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_of_nonneg (show 0 ≤ g x from mul_nonneg
      (norm_nonneg _) (sub_nonneg.mpr (hn x)))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hm) (norm_nonneg _)
  have hx : 0 < g 0 := by simpa [g, partialSum] using mul_pos hp hg
  have hh := half_integral_pos hc hi
    (fun u => mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hn u))) hx
  have hh' : -drift F T = ((∫ u in Ioi (0:ℝ), g u : ℝ) : ℂ) := by
    rw [drift, ← integral_neg, ← integral_complex_ofReal]
    apply integral_congr_ae; filter_upwards with x
    simp only [g, hs, ho, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_mul,
      Complex.ofReal_sub]; ring
  intro h
  rw [h, neg_zero] at hh'
  exact hh.ne' (by exact_mod_cast hh'.symm)

end

/-! ## Stability under small perturbations in Fourier L¹ -/

section

def residual (F : ℝ → ℂ) (T x : ℝ) := partialSum F T x - origin F T

variable {F G : ℝ → ℂ}

lemma residual_bound (hf : Nice F) (T x : ℝ) : ‖residual F T x‖ ≤ 2 * size F := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ps_bound hf.int T x)
    (ray_bound hf.int T (Ioi 0)))

lemma drift_int (hf : Nice F) (T : ℝ) :
    Integrable (fun u => ‖F u‖ • residual F T u) :=
  weighted_int hf ((ps_cont hf.cont T).sub continuous_const) (residual_bound hf T)

lemma drift_mass (hf : Nice F) {T : ℝ} (hd : drift F T ≠ 0) : 0 < fullMass F := by
  by_contra! hn
  have h : ‖drift F T‖ ≤ fullMass F * (2*size F) := by
    rw [fullMass, ← integral_mul_const]
    apply norm_integral_le_of_norm_le (hf.int.norm.mul_const _).integrableOn
    filter_upwards with u
    rw [norm_smul, norm_norm]
    exact mul_le_mul_of_nonneg_left (residual_bound hf T u) (norm_nonneg _)
  exact (not_le.mpr (norm_pos_iff.mpr hd)) (h.trans
    (mul_nonpos_of_nonpos_of_nonneg hn (by have := size_nn F; positivity)))

lemma residual_gap (hf : Nice F) (hg : Nice G) (T x : ℝ) :
    ‖residual G T x - residual F T x‖ ≤ 2 * size (G - F) := by
  let R := G - F
  have hr : Nice R := ⟨hg.cont.sub hf.cont, hg.int.sub hf.int, by
    simpa only [sub_zero] using! hg.decay.sub hf.decay⟩
  rw [show residual G T x - residual F T x = residual R T x by
    unfold residual partialSum origin ray
    rw [sub_sub_sub_comm, ← integral_sub (wave_int hg.int T).integrableOn
      (wave_int hf.int T).integrableOn, ← integral_sub (wave_int hg.int T).integrableOn
      (wave_int hf.int T).integrableOn]
    simp only [R, Pi.sub_apply, sub_mul]]
  exact residual_bound hr T x

lemma drift_gap (hf : Nice F) (hg : Nice G) (T : ℝ) :
    ‖drift G T - drift F T‖ ≤ size (G-F) * (2*size F) + size G * (2*size (G-F)) := by
  change ‖(∫ u in Ioi (0 : ℝ), ‖G u‖ • residual G T u) -
    ∫ u in Ioi (0 : ℝ), ‖F u‖ • residual F T u‖ ≤ _
  rw [← integral_sub ((drift_int hg T).integrableOn) ((drift_int hf T).integrableOn)]
  have he := ((hg.int.sub hf.int).norm.mul_const (2*size F)).add
    (hg.int.norm.mul_const (2*size (G-F)))
  apply le_trans _ (setIntegral_le_integral (s := Ioi 0) he (ae_of_all _ fun u =>
    add_nonneg (mul_nonneg (norm_nonneg _) (by have := size_nn F; positivity))
      (mul_nonneg (norm_nonneg _) (by have := size_nn (G-F); positivity))) |>.trans (le_of_eq
        (by rw [integral_add' ((hg.int.sub hf.int).norm.mul_const (2*size F))
          (hg.int.norm.mul_const (2*size (G-F))), integral_mul_const, integral_mul_const]; rfl)))
  apply norm_integral_le_of_norm_le he.integrableOn
  filter_upwards with u
  rw [show ‖G u‖ • residual G T u - ‖F u‖ • residual F T u =
    (‖G u‖ - ‖F u‖) • residual F T u + ‖G u‖ • (residual G T u - residual F T u) by
      rw [sub_smul, smul_sub]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, norm_norm, Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul (abs_norm_sub_norm_le _ _) (residual_bound hf T u)
      (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (residual_gap hf hg T u) (norm_nonneg _))

end

lemma tolerance {F : ℝ → ℂ} {T : ℝ} (hf : Nice F) (hd : drift F T ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ G, Nice G → size (G-F) ≤ 4*c * size F → drift G T ≠ 0 := by
  let V (c : ℝ) := 4*c * size F
  let B (c : ℝ) := V c * (2*size F) + (size F + V c) * (2*V c)
  have hb : Continuous B := by unfold B V; fun_prop
  have hi : B 0 < ‖drift F T‖ := by simpa [B,V] using norm_pos_iff.mpr hd
  obtain ⟨c,hc,h⟩ := (Eventually.and (show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin)
      ((hb.continuousAt.eventually (gt_mem_nhds hi)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨c,hc,?_⟩
  intro G hg hu he
  have hv : size G ≤ size F + V c := by
    have q : size G ≤ size F + size (G-F) := by
      have e := size_add hf.int (hg.int.sub hf.int)
      simpa only [Pi.sub_apply, add_sub_cancel] using e
    exact q.trans (add_le_add_right hu _)
  have hr : ‖drift G T - drift F T‖ ≤ B c := by
    apply (drift_gap hf hg T).trans
    unfold B
    exact add_le_add
      (mul_le_mul_of_nonneg_right hu (by have := size_nn F; positivity))
      (mul_le_mul hv (mul_le_mul_of_nonneg_left hu (by norm_num))
        (by have := size_nn (G-F); positivity) ((size_nn G).trans hv))
  rw [he, zero_sub, norm_neg] at hr
  exact (not_le.mpr h) hr

/-! ## An infinite family with locally finite supports -/

section

def amp (c : ℝ) (j : ℕ) := c * (1/2:ℝ)^j
def layer (f : ℝ → ℝ) (c : ℝ) (j : ℕ) (x : ℝ) := amp c j * f (x-j)

def slot (f : ℝ → ℝ) (T c : ℝ) (j : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | m+1 => carrier (layer f c j) T (rate m)

def stack (f : ℝ → ℝ) (T c : ℝ) (q : ℕ → ℕ) (n : ℕ) (x : ℝ) :=
  f x + ∑ j ∈ Finset.range n, slot f T c j (q j) x

def signal (f : ℝ → ℝ) (T c : ℝ) (q : ℕ → ℕ) (x : ℝ) :=
  f x + ∑' j, slot f T c j (q j) x

variable {f : ℝ → ℝ} {c : ℝ}

lemma amp_pos (hc : 0 < c) (j : ℕ) : 0 < amp c j := by unfold amp; positivity

lemma amp_sum (hc : 0 < c) (n : ℕ) : (∑ j ∈ Finset.range n, amp c j) ≤ c*2 := by
  have h : HasSum (amp c) (c*2) := hasSum_geometric_two.mul_left c
  simpa only [h.tsum_eq] using h.summable.sum_le_tsum (Finset.range n)
    (fun j _ => (amp_pos hc j).le)

lemma Packet.layer (hf : Packet f) (c : ℝ) (j : ℕ) : Packet (layer f c j) :=
  (hf.shift j).scale _

lemma Packet.slot (hf : Packet f) (T c : ℝ) (j m : ℕ) : Packet (slot f T c j m) := by
  cases m with
  | zero => exact ⟨contDiff_const, HasCompactSupport.zero⟩
  | succ m => exact (hf.layer c j).carrier _ _

lemma layer_spec (f : ℝ → ℝ) (c : ℝ) (j : ℕ) (u : ℝ) :
    spectrum (layer f c j) u = (amp c j : ℂ) * (wave (-u) j * spectrum f u) := by
  unfold layer; rw [spec_scale, spec_shift]

lemma layer_zero (h : spectrum f 0 ≠ 0) (hc : 0 < c) (j : ℕ) : spectrum (layer f c j) 0 ≠ 0 := by
  rw [layer_spec]; simp [h, (amp_pos hc j).ne']

lemma slot_size (hf : Packet f) (T : ℝ) (hc : 0 < c) (j m : ℕ) :
    size (spectrum (slot f T c j m)) ≤ 2 * amp c j * size (spectrum f) := by
  have h := amp_pos hc j
  cases m with
  | zero =>
    simp [slot, size, spectrum]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  | succ m =>
    apply (spec_carrier_size (hf.layer c j) T (rate m)).trans
    rw [mul_assoc]
    refine le_of_eq ?_
    simp only [size, layer_spec, norm_mul, wave_norm, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h, integral_const_mul]

lemma stack_add (f : ℝ → ℝ) (T c : ℝ) (q : ℕ → ℕ) (n x) :
    stack f T c q (n+1) x = stack f T c q n x + slot f T c n (q n) x := by
  simp [stack, Finset.sum_range_succ, add_assoc]

lemma Packet.stack (hf : Packet f) (T c : ℝ) (q : ℕ → ℕ) (n : ℕ) :
    Packet (stack f T c q n) := by
  induction n with
  | zero => rw [show OMA.S_mo_208867.stack f T c q 0 = f by ext; simp [OMA.S_mo_208867.stack]]
            exact hf
  | succ n ih =>
    rw [funext (stack_add f T c q n)]
    exact ih.add (hf.slot T c n _)

end

section

variable {f : ℝ → ℝ} {c : ℝ}

lemma stack_gap (hf : Packet f) (T : ℝ) (hc : 0 < c) (q : ℕ → ℕ) (n : ℕ) :
    size (spectrum (stack f T c q n) - spectrum f) ≤ 4*c * size (spectrum f) := by
  refine le_trans (b := 2 * (∑ j ∈ Finset.range n, amp c j) * size (spectrum f)) ?_ ?_
  · induction n with
    | zero =>
      rw [show stack f T c q 0 = f by ext; simp [stack]]
      simp [size]
    | succ n ih =>
      let s := slot f T c n (q n)
      have hs : Packet s := hf.slot _ _ _ _
      have hg := hf.stack T c q n
      have he : spectrum (stack f T c q (n+1)) - spectrum f =
          fun x => (spectrum (stack f T c q n) - spectrum f) x + spectrum s x := by
        rw [funext (stack_add f T c q n)]
        ext1 u
        simp only [Pi.sub_apply, spec_add hg.int hs.int, s]
        ring
      rw [he, Finset.sum_range_succ]
      apply (size_add (hg.nice.int.sub hf.nice.int) hs.nice.int).trans
      exact (add_le_add ih (slot_size hf T hc n (q n))).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (by linarith [amp_sum hc n]) (size_nn _)

lemma slot_off (hz : ∀ x < 0, f x = 0) (T c : ℝ) (j m : ℕ) {x : ℝ} (hx : x < j) :
    slot f T c j m x = 0 := by
  cases m <;> simp [slot, carrier, layer, hz _ (sub_neg.mpr hx)]

lemma signal_local (hz : ∀ x < 0, f x = 0) (T c : ℝ) (q : ℕ → ℕ) {x : ℝ} {n : ℕ}
    (hx : x < n) : signal f T c q x = stack f T c q n x := by
  unfold signal stack
  rw [tsum_eq_sum (s := Finset.range n)]
  intro j hj
  rw [Finset.mem_range, not_lt] at hj
  exact slot_off hz T c j (q j) (hx.trans_le (by exact_mod_cast hj))

lemma signal_smooth (hf : Packet f) (hz : ∀ x < 0, f x = 0) (T c : ℝ) (q : ℕ → ℕ) :
    ContDiff ℝ ∞ (signal f T c q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt x
  apply (hf.stack T c q n).smooth.contDiffAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hn] with y hy using signal_local hz T c q hy

lemma signal_causal (hz : ∀ x < 0, f x = 0) (T c : ℝ) (q : ℕ → ℕ) (x : ℝ) (hx : x < 0) :
    signal f T c q x = 0 := by
  rw [signal_local hz T c q (n := 0) (by simpa using hx)]
  simp [stack, hz x hx]

end

/-! ## An integrable majorant independent of all carrier choices -/

section

def major (f : ℝ → ℝ) (c : ℝ) (j : ℕ) (x : ℝ) :=
  2 * amp c j * ‖f (x-j)‖

def envelope (f : ℝ → ℝ) (c : ℝ) (x : ℝ) := ‖f x‖ + ∑' j, major f c j x

variable {f : ℝ → ℝ} {c : ℝ}

lemma major_nn (f : ℝ → ℝ) (hc : 0 < c) (j : ℕ) (x : ℝ) : 0 ≤ major f c j x :=
  mul_nonneg (by have := amp_pos hc j; positivity) (norm_nonneg _)

lemma major_int (hf : Packet f) (h0 : spectrum f 0 ≠ 0) (hc : 0 < c) :
    Integrable (envelope f c) := by
  have hp : 0 < ∫ x, ‖f x‖ := by
    apply (norm_pos_iff.mpr h0).trans_le
    exact norm_integral_le_of_norm_le hf.int.norm (ae_of_all _ fun x => by simp)
  let B := ∫ x, ‖f x‖
  have hi (j : ℕ) : Integrable (major f c j) :=
    (hf.int.norm.comp_sub_right j).const_mul _
  have he (j : ℕ) : (∫ x, major f c j x) = 2 * amp c j * B := by
    unfold major B
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖f x‖)]
  have hs : HasSum (fun j => ∫ x, major f c j x) (2*(c*2)*B) := by
    simp_rw [he]
    exact ((hasSum_geometric_two.mul_left c).mul_left 2).mul_right B
  have hs' : Summable (fun j => ∫ x, ‖major f c j x‖) := by
    simp_rw [Real.norm_of_nonneg (major_nn f hc _ _)]
    exact hs.summable
  have ht : 0 < ∫ x, ∑' j, major f c j x := by
    rw [← integral_tsum_of_summable_integral_norm hi hs', hs.tsum_eq]
    change 0 < B at hp
    positivity
  have hv : Integrable (fun x => ∑' j, major f c j x) := by
    by_contra hh
    exact ht.ne' (integral_undef hh)
  exact hf.int.norm.add hv

lemma envelope_local (hz : ∀ x < 0, f x = 0) (c : ℝ) {x : ℝ} {n : ℕ}
    (hx : x < n) : envelope f c x = ‖f x‖ + ∑ j ∈ Finset.range n, major f c j x := by
  unfold envelope
  rw [tsum_eq_sum (s := Finset.range n)]
  intro j hj
  rw [Finset.mem_range, not_lt] at hj
  have he : x < j := hx.trans_le (by exact_mod_cast hj)
  simp [major, hz _ (sub_neg.mpr he)]

lemma slot_bound (f : ℝ → ℝ) (T : ℝ) (hc : 0 < c) (j m : ℕ) (x : ℝ) :
    ‖slot f T c j m x‖ ≤ major f c j x := by
  cases m with
  | zero => simpa [slot] using major_nn f hc j x
  | succ m =>
    apply (carrier_le _ _ _ _).trans
    simp [layer, major, abs_of_pos (amp_pos hc j), mul_assoc]

lemma envelope_bound (hz : ∀ x < 0, f x = 0) (T : ℝ) (hc : 0 < c) (q : ℕ → ℕ) (x : ℝ) :
    ‖signal f T c q x‖ ≤ envelope f c x := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  rw [signal_local hz _ _ _ hn, envelope_local hz _ hn, stack]
  apply (norm_add_le _ _).trans
  exact add_le_add le_rfl ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => slot_bound _ _ hc _ _ _))

end

section

variable {f : ℝ → ℝ} {c : ℝ}

lemma envelope_bdd (hf : Packet f) (hz : ∀ x < 0, f x = 0) (hc : 0 < c) :
    ∃ C, ∀ x, envelope f c x ≤ C := by
  obtain ⟨B,hB⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B + 2 * (c*2) * B, ?_⟩
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt x
  rw [envelope_local hz c hn]
  apply add_le_add (hB x)
  calc
    _ ≤ ∑ j ∈ Finset.range n, 2 * amp c j * B := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hB _) (by have := amp_pos hc j; positivity)
    _ = 2 * (∑ j ∈ Finset.range n, amp c j) * B := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := by gcongr; exact amp_sum hc n

lemma signal_mem (hf : Packet f) (hz : ∀ x < 0, f x = 0) (h0 : spectrum f 0 ≠ 0)
    (T : ℝ) (hc : 0 < c) (q : ℕ → ℕ) :
    Integrable (signal f T c q) ∧ MemLp (signal f T c q) 2 volume := by
  have hm := (signal_smooth hf hz T c q).continuous.aestronglyMeasurable (μ := volume)
  have hi := (major_int hf h0 hc).mono' hm (ae_of_all _ (envelope_bound hz T hc q))
  refine ⟨hi, (memLp_two_iff_integrable_sq_norm hm).mpr ?_⟩
  obtain ⟨C,hC⟩ := envelope_bdd hf hz hc
  simp_rw [sq]
  apply hi.norm.bdd_mul hm.norm (c := C)
  filter_upwards with x
  rw [norm_norm]; exact (envelope_bound hz T hc q x).trans (hC x)

lemma signal_point (hz : ∀ x < 0, f x = 0) (T c x : ℝ) :
    Continuous (fun q : ℕ → ℕ => signal f T c q x) := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  simp_rw [signal_local hz T c _ hn, stack]
  apply continuous_const.add
  apply continuous_finsetSum
  intro j _
  exact (continuous_of_discreteTopology (f := fun m => slot f T c j m x)).comp
    (continuous_apply j)

lemma signal_joint (hf : Packet f) (hz : ∀ x < 0, f x = 0) (h0 : spectrum f 0 ≠ 0)
    (T : ℝ) (hc : 0 < c) :
    Continuous (fun z : (ℕ → ℕ) × ℝ => spectrum (signal f T c z.1) z.2) := by
  unfold spectrum
  refine continuous_of_dominated ?_ ?_ (major_int hf h0 hc) ?_
  · intro z
    exact (spec_int (signal_mem hf hz h0 T hc z.1).1 z.2).aestronglyMeasurable
  · intro z
    exact ae_of_all _ fun x => by simpa using envelope_bound hz T hc z.1 x
  · filter_upwards with x
    exact (Complex.continuous_ofReal.comp ((signal_point hz T c x).comp continuous_fst)).mul
      (by unfold wave; fun_prop)

end

/-! ## The finite witnesses form open sets -/

section

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : X → ℝ → ℂ}

lemma window_cont {g : X → ℝ → E} (hg : Continuous (fun z : X × ℝ => g z.1 z.2)) :
    Continuous (fun z : X × ℝ => ∫ v in Ioc 0 z.2, g z.1 v) := by
  have h := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) (f := g) hg
  convert h.comp (show Continuous fun z : X × ℝ => (z.1, max 0 z.2) by fun_prop) using 1
  ext1 z
  simp only [comp_apply, intervalIntegral.integral_of_le (le_max_left _ _)]
  rcases le_total 0 z.2 with l|l
  · rw [max_eq_right l]
  · rw [max_eq_left l, Ioc_eq_empty (not_lt.mpr l), Ioc_self]

lemma fixed_cont {g : X → ℝ → E} (hg : Continuous (fun z : X × ℝ => g z.1 z.2)) (w : ℝ) :
    Continuous (fun x => ∫ v in Ioc 0 w, g x v) :=
  (window_cont (g := g) hg).comp (continuous_id.prodMk continuous_const)

lemma mass_cont (hf : Continuous (fun z : X × ℝ => F z.1 z.2)) (w : ℝ) :
    Continuous fun x => mass (F x) w :=
  fixed_cont (g := fun x u => ‖F x u‖) hf.norm w

lemma spread_cont (hf : Continuous (fun z : X × ℝ => F z.1 z.2)) (w t : ℝ)
    {x : X} (hx : 0 < mass (F x) w) :
    ContinuousAt (fun y => spread (F y) t w) x := by
  have h : Continuous (fun z : X × ℝ => partialSum (F z.1) t z.2) :=
    window_cont (g := fun x v => F x v * wave t v) (hf.mul ((wave_cont _).comp continuous_snd))
  have hm : Continuous (fun y => firstMoment (F y) t w) :=
    fixed_cont (g := fun x v => partialSum (F x) t v * (‖F x v‖ : ℂ))
      (h.mul (Complex.continuous_ofReal.comp hf.norm)) w
  have hs : Continuous (fun y => secondMoment (F y) t w) :=
    fixed_cont (g := fun x v => ‖partialSum (F x) t v‖^2 * ‖F x v‖)
      ((h.norm.pow 2).mul hf.norm) w
  have hg := mass_cont hf w
  exact (((hg.mul hs).sub (hm.norm.pow 2)).continuousAt.div
    (hg.pow 2).continuousAt (pow_ne_zero _ hx.ne')).sqrt

lemma large_open (hf : Continuous (fun z : X × ℝ => F z.1 z.2)) (T M : ℝ) :
    IsOpen {x | Large (F x) T M} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨θ,w,n,hw,hl,hg,hn,ha,hb,hk⟩
  have hh : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range n, M < n * swing (F y) T θ w n i := by
    apply (Finset.eventually_all _).mpr
    intro i hi
    have hc : ContinuousAt (fun y => (n:ℝ) * swing (F y) T θ w n i) x :=
      continuousAt_const.mul (((spread_cont hf w _ hg).div_const _).sub
        ((spread_cont hf w _ hg).div_const _)).abs
    exact hc.eventually (lt_mem_nhds (hk i (Finset.mem_range.mp hi)))
  filter_upwards [hh, (mass_cont hf w).continuousAt.eventually (lt_mem_nhds hg)]
    with y hy hp
  exact ⟨θ,w,n,hw,hl,hp,hn,ha,hb, fun i hi => hy i (Finset.mem_range.mpr hi)⟩

end

/-! ## Density of every threshold and the simultaneous construction -/

def extend (q : ℕ → ℕ) (n m j : ℕ) : ℕ :=
  if j < n then q j else if j = n then m+1 else 0

lemma extend_eq (f : ℝ → ℝ) (T c : ℝ) (q : ℕ → ℕ) (n m : ℕ) :
    signal f T c (extend q n m) =
      fun x => stack f T c q n x + carrier (layer f c n) T (rate m) x := by
  ext1 x
  unfold signal stack
  rw [tsum_eq_sum (s := Finset.range (n+1)), Finset.sum_range_succ, ← add_assoc]
  · have he : (∑ j ∈ Finset.range n, slot f T c j (extend q n m j) x) =
        ∑ j ∈ Finset.range n, slot f T c j (q j) x :=
      Finset.sum_congr rfl fun j hj => by rw [extend, if_pos (Finset.mem_range.mp hj)]
    rw [he]; simp [extend, slot]
  · intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [extend, slot, show ¬ j < n by omega, show j ≠ n by omega]

lemma extension_dense (f : ℝ → ℝ) (T c M : ℝ) (hf : Packet f)
    (hc : 0 < c) (h0 : spectrum f 0 ≠ 0)
    (safe : ∀ G, Nice G → size (G - spectrum f) ≤ 4*c * size (spectrum f) → drift G T ≠ 0) :
    Dense {q | Large (spectrum (signal f T c q)) T M} := by
  intro q
  have hs : ∀ n, ∃ m : ℕ, Large (spectrum (signal f T c (extend q n m))) T M := by
    intro n
    have hn := (hf.stack T c q n).nice
    have hd := safe _ hn (stack_gap hf T hc q n)
    obtain ⟨m,hm⟩ := (band_growth hn (hf.layer c n).nice
      (drift_mass hn hd) hd (layer_zero h0 hc n) M).exists
    refine ⟨m, ?_⟩
    rw [extend_eq, spec_bands (hf.stack T c q n) (hf.layer c n)]
    exact hm
  choose m hm using hs
  refine mem_closure_of_tendsto (b := atTop) (f := fun n => extend q n (m n)) ?_
    (Eventually.of_forall hm)
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  rw [extend, if_pos hn]

lemma baire_signal (f : ℝ → ℝ) (T : ℝ) (hf : Packet f) (hz : ∀ x < 0, f x = 0)
    (h0 : spectrum f 0 ≠ 0) (hd : drift (spectrum f) T ≠ 0) :
    ∃ g, ContDiff ℝ ∞ g ∧ (∀ x < 0, g x = 0) ∧ Integrable g ∧ MemLp g 2 volume ∧
      ∀ m : ℕ, Large (spectrum g) T m := by
  obtain ⟨c,hc,safe⟩ := tolerance hf.nice hd
  let S (m : ℕ) := {q | Large (spectrum (signal f T c q)) T m}
  have ho (m : ℕ) : IsOpen (S m) :=
    large_open (F := fun q => spectrum (signal f T c q)) (signal_joint hf hz h0 T hc) T m
  have hde (m : ℕ) : Dense (S m) := extension_dense f T c m hf hc h0 safe
  obtain ⟨q,hq⟩ := (dense_iInter_of_isOpen ho hde).nonempty
  have hm := signal_mem hf hz h0 T hc q
  exact ⟨_, signal_smooth hf hz T c q, signal_causal hz T c q, hm.1, hm.2, mem_iInter.mp hq⟩

end

end OMA.S_mo_208867

open OMA.S_mo_208867
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_208867.main := by
  obtain ⟨f,T,hf,hz,hT,h0,he⟩ := starter
  have hd := (seed_drift hf.nice h0 he).2
  obtain ⟨g,hg,hc,hi,hp,h⟩ := baire_signal f T hf hz h0 hd
  refine ⟨g,T-1,T+1,hg,hc,hi,hp,?_,by linarith,by linarith,?_⟩
  · intro k c d
    have hs : ContDiff ℝ ∞ (iteratedDeriv k g) := by
      induction k with
      | zero => rwa [iteratedDeriv_zero]
      | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
    have hl : ContDiff ℝ 1 (iteratedDeriv k g) := hs.of_le (by simp)
    exact (hl.contDiffOn.absolutelyContinuousOnInterval (a := c) (b := d)).boundedVariationOn.mono
      Set.Icc_subset_uIcc
  · intro M W
    obtain ⟨m,hm⟩ := exists_nat_gt (max M W)
    obtain ⟨w,hw,hl,hg,hv⟩ := large_variation (Nat.cast_nonneg m) (h m)
    exact ⟨w, lt_trans ((le_max_right M W).trans_lt hm) hw,
      hl,hg, (ENNReal.ofReal_le_ofReal ((le_max_left M W).trans hm.le)).trans_lt hv⟩
