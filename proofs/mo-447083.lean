import OMAStatements.S_mo_447083
import Mathlib

namespace OMA.S_mo_447083

open MeasureTheory Set Filter
open scoped Topology

noncomputable def height (s : ℝ) : ℝ := (9 / 2) * s
noncomputable def mass (s : ℝ) : ℝ := (81 / 32) * s ^ 3
noncomputable def areaSq (s x : ℝ) : ℝ := (27 / 4) * s ^ 2 * x * (1 - x) ^ 2
noncomputable def speed (s x : ℝ) : ℝ := (3 / 2) * s * (1 - x) * (1 - 3 * x)
noncomputable def lengthFactor (s x : ℝ) : ℝ := (3 / 2) * s * (1 - x) * (1 + 3 * x)
noncomputable def remaining (s x : ℝ) : ℝ := mass s * (1 - x) ^ 3 * (1 + 3 * x)
noncomputable def cumulative (s x : ℝ) : ℝ := mass s - remaining s x
noncomputable def momentum (s x : ℝ) : ℝ := mass s * (1 - x) ^ 3 * (1 - 3 * x)
noncomputable def coefficient (s x : ℝ) : ℝ := (81 / 8) * s ^ 2 * (1 - x) ^ 2
noncomputable def curvature (x : ℝ) : ℝ := 1 / (2 * x)
noncomputable def potential (s x : ℝ) : ℝ :=
  (19683 / 64) * s ^ 5 * (1 / 30 - (1 - x) ^ 5 / 5 + (1 - x) ^ 6 / 6)
noncomputable def sharpEnergy (s : ℝ) : ℝ := (6561 / 640) * s ^ 5

lemma height_pos {s : ℝ} (hs : 0 < s) : 0 < height s := by unfold height; positivity
lemma mass_pos {s : ℝ} (hs : 0 < s) : 0 < mass s := by unfold mass; positivity

lemma areaSq_pos {s x : ℝ} (hs : 0 < s) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < areaSq s x := by
  have hx0 := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  unfold areaSq
  positivity

lemma areaSq_nonneg {s x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ areaSq s x := by
  have hx0 := hx.1
  unfold areaSq
  positivity

lemma lengthFactor_pos {s x : ℝ} (hs : 0 < s) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < lengthFactor s x := by
  have hx0 := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  unfold lengthFactor
  positivity

lemma lengthFactor_sq (s x : ℝ) :
    lengthFactor s x ^ 2 = 4 * areaSq s x + speed s x ^ 2 := by
  unfold lengthFactor areaSq speed
  ring

lemma momentum_zero (s : ℝ) : momentum s 0 = mass s := by simp [momentum]
lemma momentum_one (s : ℝ) : momentum s 1 = 0 := by simp [momentum]
lemma cumulative_zero (s : ℝ) : cumulative s 0 = 0 := by simp [cumulative, remaining]
lemma cumulative_one (s : ℝ) : cumulative s 1 = mass s := by simp [cumulative, remaining]
lemma potential_zero (s : ℝ) : potential s 0 = 0 := by norm_num [potential]
lemma potential_one (s : ℝ) : potential s 1 = sharpEnergy s := by
  norm_num [potential, sharpEnergy]
  ring

lemma deriv_areaSq (s x : ℝ) :
    HasDerivAt (areaSq s) (height s * speed s x) x := by
  unfold areaSq
  convert! (((hasDerivAt_id x).const_mul ((27 / 4) * s ^ 2)).mul
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2)) using 1
  · unfold height speed
    try simp only [id_eq, Pi.sub_apply, Pi.pow_apply]
    ring

lemma deriv_remaining (s x : ℝ) :
    HasDerivAt (remaining s) (-(height s * areaSq s x)) x := by
  unfold remaining
  convert! ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 3).const_mul
    (mass s)).mul ((hasDerivAt_id x).const_mul 3 |>.const_add 1) using 1
  · unfold height areaSq mass
    try simp only [id_eq, Pi.sub_apply, Pi.pow_apply]
    ring

lemma deriv_cumulative (s x : ℝ) :
    HasDerivAt (cumulative s) (height s * areaSq s x) x := by
  convert! (hasDerivAt_const x (mass s)).sub (deriv_remaining s x) using 1
  simp

lemma deriv_momentum (s x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (momentum s) ((1 - curvature x) * (height s * areaSq s x)) x := by
  unfold momentum
  convert! ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 3).const_mul
    (mass s)).mul ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 3)) using 1
  · unfold height areaSq mass curvature
    try simp only [id_eq, Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring

lemma deriv_potential (s x : ℝ) :
    HasDerivAt (potential s) (coefficient s x * (height s * areaSq s x)) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  unfold potential
  convert! (((hasDerivAt_const x (1 / 30 : ℝ)).sub ((h.pow 5).div_const 5)).add
    ((h.pow 6).div_const 6)).const_mul ((19683 / 64) * s ^ 5) using 1
  · unfold coefficient height areaSq
    simp only [id_eq, Pi.sub_apply]
    ring

lemma momentum_factor {s x : ℝ} (hs : 0 < s) (hx : x ∈ Ioo (0 : ℝ) 1) :
    momentum s x = remaining s x / lengthFactor s x * speed s x := by
  rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt (lengthFactor_pos hs hx))]
  unfold momentum remaining lengthFactor speed
  ring

lemma remaining_factor {s x : ℝ} (hs : 0 < s) (hx : x ∈ Ioo (0 : ℝ) 1) :
    remaining s x / lengthFactor s x = curvature x * areaSq s x / 2 := by
  apply (div_eq_iff (ne_of_gt (lengthFactor_pos hs hx))).2
  unfold remaining lengthFactor curvature areaSq mass
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  field_simp
  ring

lemma coefficient_factor {s x : ℝ} (hx : x ≠ 0) :
    coefficient s x = 3 * curvature x * areaSq s x := by
  unfold coefficient curvature areaSq
  field_simp
  ring

lemma momentum_abs_le {s x : ℝ} (hs : 0 ≤ s) (hx : x ∈ Icc (0 : ℝ) 1) :
    |momentum s x| ≤ remaining s x := by
  have hf : 0 ≤ mass s * (1 - x) ^ 3 := by
    have := sub_nonneg.mpr hx.2
    unfold mass
    positivity
  rw [momentum, abs_mul, abs_of_nonneg hf, remaining]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith [hx.1]⟩) hf

lemma dot_le (a b c d : ℝ) :
    a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  simpa [Fin.sum_univ_two] using
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ ![a,b] ![c,d])

noncomputable def gap (s x r : ℝ) : ℝ :=
  curvature x * r * (r - Real.sqrt (areaSq s x)) ^ 2 * (r + 2 * Real.sqrt (areaSq s x))

lemma gap_nonneg {s x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) : 0 ≤ gap s x r := by
  unfold gap curvature
  positivity

lemma gap_pos {s x r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hne : r ≠ Real.sqrt (areaSq s x)) : 0 < gap s x r := by
  unfold gap curvature
  have : 0 < (r - Real.sqrt (areaSq s x)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  positivity

/-- Support the length factor at the candidate with the same cumulative mass. -/
lemma support_bound {s x r d : ℝ} (hs : 0 < s) (hx : x ∈ Ioo (0 : ℝ) 1) :
    momentum s x * d + (1 - curvature x) * r ^ 4 + coefficient s x * r ^ 2 + gap s x r ≤
      r ^ 4 + remaining s x * Real.sqrt (4 * r ^ 2 + d ^ 2) := by
  let y := Real.sqrt (areaSq s x)
  have hy : y ^ 2 = areaSq s x := Real.sq_sqrt (areaSq_pos hs hx).le
  have hlen : Real.sqrt (speed s x ^ 2 + (2 * y) ^ 2) = lengthFactor s x := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (lengthFactor_pos hs hx).le).2
    rw [lengthFactor_sq]
    linear_combination 4 * hy
  have hrad : d ^ 2 + (2 * r) ^ 2 = 4 * r ^ 2 + d ^ 2 := by ring
  have haux := dot_le (speed s x) (2 * y) d (2 * r)
  rw [hlen, hrad] at haux
  have hq : 0 ≤ remaining s x := (abs_nonneg _).trans (momentum_abs_le hs.le ⟨hx.1.le, hx.2.le⟩)
  have h := mul_le_mul_of_nonneg_left haux (div_nonneg hq (lengthFactor_pos hs hx).le)
  rw [show remaining s x / lengthFactor s x * (lengthFactor s x *
        Real.sqrt (4 * r ^ 2 + d ^ 2)) = remaining s x * Real.sqrt (4 * r ^ 2 + d ^ 2) by
          rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt (lengthFactor_pos hs hx))]] at h
  rw [mul_add, ← mul_assoc, ← momentum_factor hs hx, remaining_factor hs hx] at h
  rw [coefficient_factor (ne_of_gt hx.1)]
  unfold gap
  change _ + curvature x * r * (r - y) ^ 2 * (r + 2 * y) ≤ _
  linear_combination h + curvature x * r * (2 * y - 3 * r) * hy


noncomputable def accumulated (r : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ t in 0..z, r t ^ 2

noncomputable def energy (h : ℝ) (r : ℝ → ℝ) (z : ℝ) : ℝ :=
  r z ^ 4 + 2 * side h r z

lemma side_as_norm {h z : ℝ} {r : ℝ → ℝ} (hr : 0 ≤ r z) :
    2 * side h r z = (∫ t in z..h, r t ^ 2) *
      Real.sqrt (4 * r z ^ 2 + (2 * r z * deriv r z) ^ 2) := by
  rw [show 4 * r z ^ 2 + (2 * r z * deriv r z) ^ 2 =
      (2 * r z) ^ 2 * (1 + deriv r z ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  unfold side
  ring

lemma integral_pow_on {h a b : ℝ} {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 h))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h) (n : ℕ) :
    IntervalIntegrable (fun z => r z ^ n) volume a b :=
  ((hr.pow n).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

lemma tail_eq {h z : ℝ} {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 h))
    (hz : z ∈ Icc 0 h) :
    (∫ t in z..h, r t ^ 2) = accumulated r h - accumulated r z := by
  exact (intervalIntegral.integral_interval_sub_left
    (integral_pow_on hr le_rfl (hz.1.trans hz.2) le_rfl 2)
    (integral_pow_on hr le_rfl hz.1 hz.2 2)).symm

lemma coordinate_mem {s z : ℝ} (hs : 0 < s) (hz : z ∈ Icc 0 (height s)) :
    z / height s ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hz.1 (height_pos hs).le, (div_le_iff₀ (height_pos hs)).2 (by simpa using hz.2)⟩

lemma coordinate_mem_open {s z : ℝ} (hs : 0 < s) (hz : z ∈ Ioo 0 (height s)) :
    z / height s ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hz.1 (height_pos hs), (div_lt_iff₀ (height_pos hs)).2 (by simpa using hz.2)⟩

lemma profile_cont (s : ℝ) : Continuous (profile s) := by unfold profile; fun_prop

lemma profile_nonneg {s z : ℝ} (hs : 0 < s) (hz : z ∈ Icc 0 (height s)) :
    0 ≤ profile s z := by
  have hu := (div_le_iff₀ hs).2 hz.2
  have : 0 ≤ 9 - 2 * (z / s) := by linarith
  unfold profile
  positivity

lemma profile_diff {s : ℝ} (hs : 0 < s) : DifferentiableOn ℝ (profile s) (Ioo 0 (height s)) := by
  intro z hz
  have hp : 0 < (z / s) / 54 := by have := hz.1; positivity
  unfold profile
  exact (show DifferentiableAt ℝ (fun t : ℝ => s * (9 - 2 * (t / s))) z by fun_prop).mul
    ((show DifferentiableAt ℝ (fun t : ℝ => (t / s) / 54) z by fun_prop).sqrt hp.ne') |>.differentiableWithinAt

lemma profile_sq {s z : ℝ} (hs : 0 < s) (hz : 0 ≤ z) :
    profile s z ^ 2 = areaSq s (z / height s) := by
  unfold profile areaSq
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  unfold height
  field_simp
  ring

lemma profile_zero (s : ℝ) : profile s 0 = 0 := by simp [profile]

lemma candidate_mass {s z : ℝ} (hs : 0 < s) (hz : z ∈ Icc 0 (height s)) :
    accumulated (profile s) z = cumulative s (z / height s) := by
  have hD (u : ℝ) :
      HasDerivAt (fun t => cumulative s (t / height s)) (areaSq s (u / height s)) u := by
    convert! (deriv_cumulative s (u / height s)).comp u ((hasDerivAt_id u).div_const (height s)) using 1
    field_simp [ne_of_gt (height_pos hs)]
  have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
    (show ContinuousOn (fun t => cumulative s (t / height s)) (Icc 0 z) by
      unfold cumulative remaining
      fun_prop)
    (fun u hu => by rw [profile_sq hs hu.1.le]; exact hD u)
    (integral_pow_on (profile_cont s).continuousOn le_rfl hz.1 hz.2 2)
  simpa [accumulated, cumulative_zero] using hFT

lemma candidate_velocity {s z : ℝ} (hs : 0 < s) (hz : z ∈ Ioo 0 (height s)) :
    2 * profile s z * deriv (profile s) z = speed s (z / height s) := by
  have hD (u : ℝ) :
      HasDerivAt (fun t => areaSq s (t / height s)) (speed s (u / height s)) u := by
    convert! (deriv_areaSq s (u / height s)).comp u ((hasDerivAt_id u).div_const (height s)) using 1
    field_simp [ne_of_gt (height_pos hs)]
  have hEq : (fun t => areaSq s (t / height s)) =ᶠ[𝓝 z] fun t => profile s t ^ 2 := by
    filter_upwards [Ioi_mem_nhds hz.1] with t ht
    exact (profile_sq hs (le_of_lt ht)).symm
  have hd := ((profile_diff hs z hz).differentiableAt (isOpen_Ioo.mem_nhds hz)).hasDerivAt
  have hEq' := (hD z |>.congr_of_eventuallyEq hEq.symm).deriv.symm.trans (hd.pow 2).deriv
  linear_combination -hEq'

lemma candidate_tail {s z : ℝ} (hs : 0 < s) (hz : z ∈ Icc 0 (height s)) :
    (∫ t in z..height s, profile s t ^ 2) = remaining s (z / height s) := by
  have h := height_pos hs
  rw [tail_eq (profile_cont s).continuousOn hz,
    candidate_mass hs ⟨h.le, le_rfl⟩, candidate_mass hs hz,
    div_self h.ne', cumulative_one, cumulative, sub_sub_cancel]

lemma candidate_side {s z : ℝ} (hs : 0 < s) (hz : z ∈ Ioo 0 (height s)) :
    side (height s) (profile s) z =
      remaining s (z / height s) * lengthFactor s (z / height s) / 2 := by
  have hZ : z ∈ Icc 0 (height s) := Ioo_subset_Icc_self hz
  have h := side_as_norm (h := height s) (profile_nonneg hs hZ)
  rw [candidate_tail hs hZ, candidate_velocity hs hz, profile_sq hs hz.1.le,
    ← lengthFactor_sq, Real.sqrt_sq (lengthFactor_pos hs (coordinate_mem_open hs hz)).le] at h
  linarith

lemma interval_ae_eq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (heq : ∀ z ∈ Ioo a b, f z = g z) : f =ᵐ[volume.restrict (uIoc a b)] g := by
  rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall heq)

lemma candidate_admissible {s : ℝ} (hs : 0 < s) :
    Admissible (Real.pi * mass s) (height s) (profile s) := by
  have hh := height_pos hs
  refine ⟨hh, (profile_cont s).continuousOn, fun _ hz => profile_nonneg hs hz,
    profile_diff hs, ?_, ?_⟩
  · have hc : Continuous fun z =>
        remaining s (z / height s) * lengthFactor s (z / height s) / 2 := by
      unfold remaining lengthFactor
      fun_prop
    exact (hc.intervalIntegrable 0 (height s)).congr_ae
      (interval_ae_eq hh.le (fun z hz => (candidate_side hs hz).symm))
  · change Real.pi * accumulated (profile s) (height s) = _
    rw [candidate_mass hs ⟨hh.le, le_rfl⟩, div_self hh.ne', cumulative_one]

lemma candidate_energy {s : ℝ} (hs : 0 < s) :
    (∫ z in 0..height s, energy (height s) (profile s) z) = sharpEnergy s := by
  let e : ℝ → ℝ := fun x => areaSq s x ^ 2 + remaining s x * lengthFactor s x
  let f : ℝ → ℝ := fun x => momentum s x * areaSq s x + potential s x
  have hh := height_pos hs
  have hFc : Continuous f := by unfold f momentum areaSq potential; fun_prop
  have hEc : Continuous e := by unfold e areaSq remaining lengthFactor; fun_prop
  have hFd (x : ℝ) (hx : x ≠ 0) : HasDerivAt f (height s * e x) x := by
    convert! ((deriv_momentum s x hx).mul (deriv_areaSq s x)).add (deriv_potential s x) using 1
    unfold e height areaSq speed momentum coefficient remaining lengthFactor mass curvature
    field_simp
    ring
  have hFd' (z : ℝ) (hz : z ∈ Ioo 0 (height s)) :
      HasDerivAt (fun t => f (t / height s)) (e (z / height s)) z := by
    convert! (hFd (z / height s) (ne_of_gt (coordinate_mem_open hs hz).1)).comp z
      ((hasDerivAt_id z).div_const (height s)) using 1
    field_simp [hh.ne']
  calc
    _ = ∫ z in 0..height s, e (z / height s) := by
      apply intervalIntegral.integral_congr_ae_restrict (interval_ae_eq hh.le ?_)
      intro z hz
      unfold energy e
      rw [candidate_side hs hz, show profile s z ^ 4 = (profile s z ^ 2) ^ 2 by ring,
        profile_sq hs hz.1.le]
      ring
    _ = f (height s / height s) - f (0 / height s) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le
        (hFc.comp (continuous_id.div_const _)).continuousOn hFd'
        ((hEc.comp (continuous_id.div_const _)).intervalIntegrable _ _)
    _ = _ := by
      rw [div_self hh.ne', zero_div]
      simp [f, momentum_one, potential_one, potential_zero, areaSq]

lemma areaSq_bound {s x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    areaSq s x ≤ s ^ 2 := by
  have hf : s ^ 2 - areaSq s x = s ^ 2 * (3 * x - 1) ^ 2 * (4 - 3 * x) / 4 := by
    unfold areaSq
    ring
  have hnon : 0 ≤ 4 - 3 * x := by linarith [hx.2]
  apply sub_nonneg.mp
  rw [hf]
  positivity

lemma areaSq_peak (s : ℝ) : areaSq s (1 / 3) = s ^ 2 := by unfold areaSq; ring

lemma candidate_peak {s : ℝ} (hs : 0 < s) :
    IsGreatest (profile s '' Icc 0 (height s)) s := by
  have hh := height_pos hs
  have hm : height s / 3 ∈ Icc 0 (height s) := ⟨by positivity, by linarith⟩
  refine ⟨⟨height s / 3, hm, ?_⟩, ?_⟩
  · apply (sq_eq_sq₀ (profile_nonneg hs hm) hs.le).mp
    rw [profile_sq hs hm.1, show height s / 3 / height s = 1 / 3 by field_simp, areaSq_peak]
  · rintro _ ⟨z, hz, rfl⟩
    apply (sq_le_sq₀ (profile_nonneg hs hz) hs.le).mp
    rw [profile_sq hs hz.1]
    exact areaSq_bound (coordinate_mem hs hz)

lemma cumulative_cont (s : ℝ) : Continuous (cumulative s) := by
  unfold cumulative remaining
  fun_prop

lemma cumulative_strictMono {s : ℝ} (hs : 0 < s) : StrictMonoOn (cumulative s) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cumulative_cont s).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(deriv_cumulative s x).deriv]
  exact mul_pos (height_pos hs) (areaSq_pos hs hx)

lemma cumulative_image {s : ℝ} (hs : 0 < s) : cumulative s '' Icc 0 1 = Icc 0 (mass s) := by
  rw [(cumulative_cont s).continuousOn.image_Icc_of_monotoneOn zero_le_one
    (cumulative_strictMono hs).monotoneOn, cumulative_zero, cumulative_one]

noncomputable def cumulativeIso (s : ℝ) (hs : 0 < s) : Icc (0 : ℝ) 1 ≃o Icc 0 (mass s) :=
  ((cumulative_strictMono hs).orderIso _ _).trans (OrderIso.setCongr _ _ (cumulative_image hs))

noncomputable def coordinate (s : ℝ) (hs : 0 < s) (t : ℝ) : ℝ :=
  if ht : t ∈ Icc 0 (mass s) then ↑((cumulativeIso s hs).symm ⟨t, ht⟩) else 0

lemma coordinate_closed {s t : ℝ} (hs : 0 < s) (ht : t ∈ Icc 0 (mass s)) :
    coordinate s hs t ∈ Icc (0 : ℝ) 1 := by
  rw [coordinate, dif_pos ht]
  exact Subtype.property _

lemma cumulative_coordinate {s t : ℝ} (hs : 0 < s) (ht : t ∈ Icc 0 (mass s)) :
    cumulative s (coordinate s hs t) = t := by
  rw [coordinate, dif_pos ht]
  exact congrArg Subtype.val ((cumulativeIso s hs).apply_symm_apply ⟨t, ht⟩)

lemma coordinate_unique {s t x : ℝ} (hs : 0 < s) (ht : t ∈ Icc 0 (mass s))
    (hx : x ∈ Icc 0 1) (heq : cumulative s x = t) : coordinate s hs t = x :=
  (cumulative_strictMono hs).injOn (coordinate_closed hs ht) hx
    ((cumulative_coordinate hs ht).trans heq.symm)

lemma coordinate_zero {s : ℝ} (hs : 0 < s) : coordinate s hs 0 = 0 :=
  coordinate_unique hs ⟨le_rfl, (mass_pos hs).le⟩ ⟨le_rfl, zero_le_one⟩ (cumulative_zero s)

lemma coordinate_one {s : ℝ} (hs : 0 < s) : coordinate s hs (mass s) = 1 :=
  coordinate_unique hs ⟨(mass_pos hs).le, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ (cumulative_one s)

lemma coordinate_open {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo 0 (mass s)) :
    coordinate s hs t ∈ Ioo (0 : ℝ) 1 := by
  have ht' := Ioo_subset_Icc_self ht
  have h := coordinate_closed hs ht'
  have e := cumulative_coordinate hs ht'
  refine ⟨lt_of_le_of_ne h.1 ?_, lt_of_le_of_ne h.2 ?_⟩
  · intro he
    rw [← he, cumulative_zero] at e
    exact ht.1.ne e
  · intro he
    rw [he, cumulative_one] at e
    exact ht.2.ne e.symm

lemma coordinate_cont {s : ℝ} (hs : 0 < s) :
    ContinuousOn (coordinate s hs) (Icc 0 (mass s)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun t : Icc 0 (mass s) => ↑((cumulativeIso s hs).symm t) : _ → ℝ) :=
    continuous_subtype_val.comp (cumulativeIso s hs).symm.toHomeomorph.continuous
  convert hc using 1
  funext t
  simp [coordinate, t.property]

lemma coordinate_deriv {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo 0 (mass s)) :
    HasDerivAt (coordinate s hs) (height s * areaSq s (coordinate s hs t))⁻¹ t := by
  have hx := coordinate_open hs ht
  have hc := (coordinate_cont hs).continuousAt
    (Icc_mem_nhds ht.1 ht.2)
  refine HasDerivAt.of_local_left_inverse hc (deriv_cumulative s (coordinate s hs t))
    (mul_pos (height_pos hs) (areaSq_pos hs hx)).ne' ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact cumulative_coordinate hs hu

lemma accumulated_cont {H : ℝ} {r : ℝ → ℝ} (hH : 0 ≤ H) (hr : ContinuousOn r (Icc 0 H)) :
    ContinuousOn (accumulated r) (Icc 0 H) := by
  change ContinuousOn (fun z => ∫ t in 0..z, r t ^ 2) (Icc 0 H)
  simpa only [uIcc_of_le hH] using
    (intervalIntegral.continuousOn_primitive_interval' (integral_pow_on hr le_rfl hH le_rfl 2) left_mem_uIcc)

lemma accumulated_zero (r : ℝ → ℝ) : accumulated r 0 = 0 := by simp [accumulated]

lemma accumulated_sub {H a b : ℝ} {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 H))
    (ha : a ∈ Icc 0 H) (hb : b ∈ Icc 0 H) :
    accumulated r b - accumulated r a = ∫ z in a..b, r z ^ 2 :=
  intervalIntegral.integral_interval_sub_left
    (integral_pow_on hr le_rfl hb.1 hb.2 2) (integral_pow_on hr le_rfl ha.1 ha.2 2)

lemma accumulated_mono {H : ℝ} {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 H)) :
    MonotoneOn (accumulated r) (Icc 0 H) := by
  intro a ha b hb hab
  apply sub_nonneg.mp
  rw [accumulated_sub hr ha hb]
  exact intervalIntegral.integral_nonneg_of_forall hab (fun z => sq_nonneg (r z))

lemma accumulated_deriv {H : ℝ} {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 H))
    {z : ℝ} (hz : z ∈ Ioo 0 H) : HasDerivAt (accumulated r) (r z ^ 2) z := by
  have hc := (hr.pow 2).continuousAt (Icc_mem_nhds hz.1 hz.2)
  refine intervalIntegral.integral_hasDerivAt_right
    (integral_pow_on hr le_rfl hz.1.le hz.2.le 2) ?_ hc
  exact AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
    ((hr.pow 2).aestronglyMeasurable (μ := volume) measurableSet_Icc) (Icc_mem_nhds hz.1 hz.2)

lemma radius_zero_of_constant_mass {H a b : ℝ} {r : ℝ → ℝ}
    (hc : ContinuousOn r (Icc 0 H)) (ha : a ∈ Icc 0 H) (hb : b ∈ Icc 0 H)
    (hab : a < b) (heq : accumulated r a = accumulated r b) :
    ∀ z ∈ Icc a b, r z = 0 := by
  intro z hz
  by_contra hn
  have hp := intervalIntegral.integral_pos hab ((hc.pow 2).mono (Icc_subset_Icc ha.1 hb.2))
    (fun y _ => sq_nonneg (r y)) ⟨z, hz, sq_pos_of_ne_zero hn⟩
  change 0 < (∫ z in a..b, r z ^ 2) at hp
  rw [← accumulated_sub hc ha hb, heq, sub_self] at hp
  exact (lt_irrefl _) hp

lemma energy_integrable {V H : ℝ} {r : ℝ → ℝ} (hr : Admissible V H r) :
    IntervalIntegrable (energy H r) volume 0 H := by
  obtain ⟨hH, hc, _, _, hi, _⟩ := hr
  exact (integral_pow_on hc le_rfl hH.le le_rfl 4).add (hi.const_mul 2)

lemma average_eq_energy {s H : ℝ} {r : ℝ → ℝ} (hs : 0 < s)
    (hr : Admissible (Real.pi * mass s) H r) :
    averageArea (Real.pi * mass s) H r =
      Real.pi / mass s * (mass s * r 0 ^ 2 + ∫ z in 0..H, energy H r z) := by
  obtain ⟨hH, hc, _, _, hi, _⟩ := hr
  simp only [averageArea, energy]
  rw [intervalIntegral.integral_add
    (integral_pow_on hc le_rfl hH.le le_rfl 4) (hi.const_mul 2),
    intervalIntegral.integral_const_mul]
  field_simp [Real.pi_ne_zero, (mass_pos hs).ne']
  ring

lemma candidate_average {s : ℝ} (hs : 0 < s) :
    averageArea (Real.pi * mass s) (height s) (profile s) =
      (81 / 20 : ℝ) * Real.pi * s ^ 2 := by
  rw [average_eq_energy hs (candidate_admissible hs), candidate_energy hs, profile_zero]
  unfold sharpEnergy mass
  field_simp
  ring


lemma total_mass {s H : ℝ} {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) : accumulated r H = mass s := by
  exact mul_left_cancel₀ Real.pi_ne_zero hr.2.2.2.2.2

lemma accumulated_mem {s H : ℝ} {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) {z : ℝ} (hz : z ∈ Icc 0 H) :
    accumulated r z ∈ Icc 0 (mass s) := by
  have hm := accumulated_mono hr.2.1
  have hf := total_mass hr
  exact ⟨accumulated_zero r ▸ hm ⟨le_rfl, hz.1.trans hz.2⟩ hz hz.1,
    hf ▸ hm hz ⟨hz.1.trans hz.2, le_rfl⟩ hz.2⟩

lemma energy_nonneg {V H : ℝ} {r : ℝ → ℝ} (hr : Admissible V H r)
    {z : ℝ} (hz : z ∈ Icc 0 H) : 0 ≤ energy H r z := by
  have hrz := hr.2.2.1 z hz
  have ht := intervalIntegral.integral_nonneg_of_forall (μ := volume) hz.2 (fun t => sq_nonneg (r t))
  unfold energy side
  positivity

noncomputable def matchedHeight (s : ℝ) (hs : 0 < s) (r : ℝ → ℝ) (z : ℝ) : ℝ :=
  coordinate s hs (accumulated r z)

noncomputable def calibratedPotential (s : ℝ) (hs : 0 < s) (r : ℝ → ℝ) (z : ℝ) : ℝ :=
  momentum s (matchedHeight s hs r z) * r z ^ 2 + potential s (matchedHeight s hs r z)

noncomputable def energyMinusPotential (s : ℝ) (hs : 0 < s) (H : ℝ)
    (r : ℝ → ℝ) (z : ℝ) : ℝ :=
  (∫ u in 0..z, energy H r u) - calibratedPotential s hs r z

lemma matched_cont {s H : ℝ} (hs : 0 < s) {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) :
    ContinuousOn (matchedHeight s hs r) (Icc 0 H) :=
  (coordinate_cont hs).comp (accumulated_cont hr.1.le hr.2.1) (fun _ hz => accumulated_mem hr hz)

lemma calibrated_cont {s H : ℝ} (hs : 0 < s) {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) :
    ContinuousOn (calibratedPotential s hs r) (Icc 0 H) := by
  have hX := matched_cont hs hr
  have hm : Continuous (momentum s) := by unfold momentum; fun_prop
  have hp : Continuous (potential s) := by unfold potential; fun_prop
  exact ((hm.comp_continuousOn hX).mul (hr.2.1.pow 2)).add (hp.comp_continuousOn hX)

lemma energyMinusPotential_cont {s H : ℝ} (hs : 0 < s) {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) :
    ContinuousOn (energyMinusPotential s hs H r) (Icc 0 H) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' (energy_integrable hr) left_mem_uIcc
  rw [uIcc_of_le hr.1.le] at hc
  exact hc.sub (calibrated_cont hs hr)

lemma calibrated_deriv {s H z : ℝ} (hs : 0 < s) {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) (hz : z ∈ Ioo 0 H)
    (hP : accumulated r z ∈ Ioo 0 (mass s)) :
    let x := matchedHeight s hs r z
    HasDerivAt (calibratedPotential s hs r)
      (momentum s x * (2 * r z * deriv r z) +
        ((1 - curvature x) * r z ^ 4 + coefficient s x * r z ^ 2)) z := by
  let x := matchedHeight s hs r z
  have hx : x ∈ Ioo 0 1 := coordinate_open hs hP
  have hX := (coordinate_deriv hs hP).comp z (accumulated_deriv hr.2.1 hz)
  have hR := ((hr.2.2.2.1 z hz).differentiableAt (isOpen_Ioo.mem_nhds hz)).hasDerivAt
  have hden := (mul_pos (height_pos hs) (areaSq_pos hs hx)).ne'
  change HasDerivAt (matchedHeight s hs r) ((height s * areaSq s x)⁻¹ * r z ^ 2) z at hX
  have hp := (deriv_momentum s x hx.1.ne').comp z hX
  have hb := (deriv_potential s x).comp z hX
  convert! (hp.mul (hR.pow 2)).add hb using 1
  change _ = (1 - curvature x) * (height s * areaSq s x) *
      ((height s * areaSq s x)⁻¹ * r z ^ 2) * r z ^ 2 + _ +
      coefficient s x * (height s * areaSq s x) * ((height s * areaSq s x)⁻¹ * r z ^ 2)
  rw [← mul_assoc ((1 - curvature x) * _) _ _, mul_assoc (1 - curvature x), mul_inv_cancel₀ hden,
    ← mul_assoc (coefficient s x * _) _ _, mul_assoc (coefficient s x), mul_inv_cancel₀ hden]
  simp only [Function.comp_apply]
  dsimp only [x]
  ring

lemma matched_tail {s H z : ℝ} (hs : 0 < s) {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) (hz : z ∈ Icc 0 H) :
    (∫ t in z..H, r t ^ 2) = remaining s (matchedHeight s hs r z) := by
  have heq := cumulative_coordinate hs (accumulated_mem hr hz)
  change cumulative s (matchedHeight s hs r z) = accumulated r z at heq
  rw [tail_eq hr.2.1 hz, total_mass hr, ← heq, cumulative, sub_sub_cancel]

lemma momentum_velocity_bound {s H z : ℝ} (hs : 0 < s) {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) (hz : z ∈ Icc 0 H) :
    |momentum s (matchedHeight s hs r z) * (2 * r z * deriv r z)| ≤ 2 * side H r z := by
  rw [abs_mul, side_as_norm (hr.2.2.1 z hz), matched_tail hs hr hz]
  apply mul_le_mul (momentum_abs_le hs.le (coordinate_closed hs (accumulated_mem hr hz))) ?_
    (abs_nonneg _) ((abs_nonneg _).trans
      (momentum_abs_le hs.le (coordinate_closed hs (accumulated_mem hr hz))))
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith [sq_nonneg (r z)]

lemma gap_continuousOn {s H : ℝ} (hs : 0 < s) {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc 0 H)
    (hactive : ∀ z ∈ Icc a b, accumulated r z ∈ Ioo 0 (mass s)) :
    ContinuousOn (fun z => gap s (matchedHeight s hs r z) (r z)) (Icc a b) := by
  have hx := (matched_cont hs hr).mono hsub
  have hR := hr.2.1.mono hsub
  have hA : Continuous (areaSq s) := by unfold areaSq; fun_prop
  have hY := Real.continuous_sqrt.comp_continuousOn (hA.comp_continuousOn hx)
  have hK : ContinuousOn (fun z => curvature (matchedHeight s hs r z)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.mul hx)
      (fun z hz => mul_ne_zero (by norm_num) (coordinate_open hs (hactive z hz)).1.ne')
  exact ((hK.mul hR).mul ((hR.sub hY).pow 2)).mul (hR.add (continuousOn_const.mul hY))

lemma local_calibration {s H a b : ℝ} (hs : 0 < s) {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
    (hactive : ∀ z ∈ Icc a b, accumulated r z ∈ Ioo 0 (mass s)) :
    (∫ z in a..b, gap s (matchedHeight s hs r z) (r z)) ≤
      energyMinusPotential s hs H r b - energyMinusPotential s hs H r a := by
  let X := matchedHeight s hs r
  let D : ℝ → ℝ := fun z => momentum s (X z) * (2 * r z * deriv r z)
  let C : ℝ → ℝ := fun z => (1 - curvature (X z)) * r z ^ 4 + coefficient s (X z) * r z ^ 2
  let G : ℝ → ℝ := fun z => gap s (X z) (r z)
  have hsub := Icc_subset_Icc ha hb
  have hX : ContinuousOn X (Icc a b) := (matched_cont hs hr).mono hsub
  have hXpos (z : ℝ) (hz : z ∈ Icc a b) : 0 < X z :=
    (coordinate_open hs (hactive z hz)).1
  have hR : ContinuousOn r (Icc a b) := hr.2.1.mono hsub
  have hcurv : ContinuousOn (fun z => curvature (X z)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.mul hX)
      (fun z hz => mul_ne_zero (by norm_num) (hXpos z hz).ne')
  have hcoeff : Continuous (coefficient s) := by unfold coefficient; fun_prop
  have hC : ContinuousOn C (Icc a b) :=
    ((continuousOn_const.sub hcurv).mul (hR.pow 4)).add
      ((hcoeff.comp_continuousOn hX).mul (hR.pow 2))
  have hG : ContinuousOn G (Icc a b) := gap_continuousOn hs hr hsub hactive
  have hIcc : uIcc a b ⊆ uIcc 0 H := by simpa only [uIcc_of_le hab, uIcc_of_le hr.1.le] using hsub
  have hD : IntervalIntegrable D volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1
      ((hr.2.2.2.2.1.const_mul 2).mono_set hIcc)
    refine hi.mono' ?_ ?_
    · have hm : Continuous (momentum s) := by unfold momentum; fun_prop
      exact ((hm.comp_continuousOn hX).aestronglyMeasurable measurableSet_Icc).mul
        ((aestronglyMeasurable_const.mul (hR.aestronglyMeasurable measurableSet_Icc)).mul
          (measurable_deriv r).aestronglyMeasurable)
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun z hz => ?_)
      rw [Real.norm_eq_abs]
      exact momentum_velocity_bound hs hr (hsub hz)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((calibrated_cont hs hr).mono hsub)
    (fun z (hz : z ∈ Ioo a b) => calibrated_deriv hs hr
      ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩ (hactive z (Ioo_subset_Icc_self hz)))
    (hD.add (hC.intervalIntegrable_of_Icc hab))
  change (∫ z in a..b, D z + C z) = _ at hF
  have hGint : IntervalIntegrable G volume a b := hG.intervalIntegrable_of_Icc hab
  have hE := energy_integrable hr
  have hI := intervalIntegral.integral_mono_on hab
    ((hD.add (hC.intervalIntegrable_of_Icc hab)).add hGint) (hE.mono_set hIcc)
    (fun z hz => by
      have hx : matchedHeight s hs r z ∈ Ioo 0 1 := coordinate_open hs (hactive z hz)
      have he := support_bound (r := r z) (d := 2 * r z * deriv r z) hs hx
      rw [← matched_tail hs hr (hsub hz), ← side_as_norm (hr.2.2.1 z (hsub hz))] at he
      unfold energy
      change D z + C z + G z ≤ _
      unfold D C G
      linarith only [he])
  rw [intervalIntegral.integral_add (hD.add (hC.intervalIntegrable_of_Icc hab)) hGint, hF] at hI
  have hE0b : IntervalIntegrable (energy H r) volume 0 b :=
    hE.mono_set (by
      simp only [uIcc_of_le (ha.trans hab), uIcc_of_le hr.1.le]
      exact Icc_subset_Icc le_rfl hb)
  have hE0a : IntervalIntegrable (energy H r) volume 0 a :=
    hE.mono_set (by
      simp only [uIcc_of_le ha, uIcc_of_le hr.1.le]
      exact Icc_subset_Icc le_rfl (hab.trans hb))
  rw [← intervalIntegral.integral_interval_sub_left hE0b hE0a] at hI
  unfold energyMinusPotential
  linarith only [hI]

lemma monotoneOn_closed_interval {a b : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hm : MonotoneOn f (Ioo a b)) : MonotoneOn f (Icc a b) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | huv
  · exact le_rfl
  have hleft (w : ℝ) (hw : w ∈ Ioo u b) : f u ≤ f w := by
    have hcl : closure (Ioo a w) = Icc a w := closure_Ioo (ne_of_lt (hu.1.trans_lt hw.1))
    have hcont : ContinuousOn f (closure (Ioo a w)) := hcl ▸ hc.mono (Icc_subset_Icc le_rfl hw.2.le)
    have hmem : u ∈ closure (Ioo a w) := hcl ▸ ⟨hu.1, hw.1.le⟩
    apply le_on_closure (f := f) (g := fun _ => f w) ?_ hcont continuousOn_const hmem
    intro x hx
    exact hm ⟨hx.1, hx.2.trans hw.2⟩ ⟨hu.1.trans_lt hw.1, hw.2⟩ hx.2.le
  have hcl : closure (Ioo u b) = Icc u b := closure_Ioo (ne_of_lt (huv.trans_le hv.2))
  have hcont : ContinuousOn f (closure (Ioo u b)) := hcl ▸ hc.mono (Icc_subset_Icc hu.1 le_rfl)
  have hmem : v ∈ closure (Ioo u b) := hcl ▸ ⟨huv.le, hv.2⟩
  exact le_on_closure hleft continuousOn_const hcont hmem

lemma mass_level_compact {H t : ℝ} {r : ℝ → ℝ} (hH : 0 ≤ H) (hc : ContinuousOn r (Icc 0 H)) :
    IsCompact {z ∈ Icc 0 H | accumulated r z = t} := by
  have hclosed : IsClosed {z ∈ Icc 0 H | accumulated r z = t} :=
    (accumulated_cont hH hc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact isCompact_Icc.of_isClosed_subset hclosed (fun _ hz => hz.1)

lemma positive_branch {a b : ℝ} {r y : ℝ → ℝ}
    (hr : ContinuousOn r (Ioo a b)) (hy : ContinuousOn y (Ioo a b))
    (hyp : ∀ z ∈ Ioo a b, 0 < y z)
    (hbranch : ∀ z ∈ Ioo a b, r z = 0 ∨ r z = y z)
    {w : ℝ} (hw : w ∈ Ioo a b) (hwn : r w ≠ 0) :
    ∀ z ∈ Ioo a b, r z = y z := by
  let ratio : ℝ → ℝ := fun z => r z / y z
  have hc : ContinuousOn ratio (Ioo a b) := hr.div hy (fun z hz => (hyp z hz).ne')
  have hrange (z : ℝ) (hz : z ∈ Ioo a b) : ratio z = 0 ∨ ratio z = 1 := by
    rcases hbranch z hz with hz₀ | hzy
    · left
      simp [ratio, hz₀]
    · right
      simp [ratio, hzy, (hyp z hz).ne']
  have hw₁ : ratio w = 1 := by
    simp [ratio, (hbranch w hw).resolve_left hwn, (hyp w hw).ne']
  intro z hz
  refine (hbranch z hz).resolve_left ?_
  intro hz₀
  have hz₀' : ratio z = 0 := by simp [ratio, hz₀]
  obtain ⟨t, ht, ht'⟩ := (isPreconnected_Ioo.intermediate_value hz hw hc)
    (show (1 / 2 : ℝ) ∈ Icc (ratio z) (ratio w) by rw [hz₀', hw₁]; norm_num)
  rcases hrange t ht with h | h <;> linarith

lemma competitor_bound {s H : ℝ} (hs : 0 < s) {r : ℝ → ℝ}
    (hr : Admissible (Real.pi * mass s) H r) :
    let E := mass s * r 0 ^ 2 + ∫ z in 0..H, energy H r z
    sharpEnergy s ≤ E ∧ (E = sharpEnergy s → IsGreatest (r '' Icc 0 H) s) := by
  let P := accumulated r
  let X := matchedHeight s hs r
  let Y : ℝ → ℝ := fun z => Real.sqrt (areaSq s (X z))
  let W := energyMinusPotential s hs H r
  let I : ℝ → ℝ := fun z => ∫ u in 0..z, energy H r u
  have h0 : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hr.1.le⟩
  have hH : H ∈ Icc 0 H := ⟨hr.1.le, le_rfl⟩
  have hP0 : P 0 = 0 := accumulated_zero r
  have hPH : P H = mass s := total_mass hr
  have hPc : ContinuousOn P (Icc 0 H) := accumulated_cont hr.1.le hr.2.1
  have hPm : MonotoneOn P (Icc 0 H) := accumulated_mono hr.2.1
  obtain ⟨a, ha⟩ := (mass_level_compact hr.1.le hr.2.1 (t := 0)).exists_isGreatest ⟨0, h0, hP0⟩
  obtain ⟨b, hb⟩ := (mass_level_compact hr.1.le hr.2.1 (t := mass s)).exists_isLeast ⟨H, hH, hPH⟩
  have haH : a ∈ Icc 0 H := ha.1.1
  have hbH : b ∈ Icc 0 H := hb.1.1
  have ha0 : P a = 0 := ha.1.2
  have hbM : P b = mass s := hb.1.2
  have hab : a < b := by
    by_contra! hn
    have h := hPm hbH haH hn
    rw [ha0, hbM] at h
    exact (mass_pos hs).not_ge h
  have hsub : Icc a b ⊆ Icc 0 H := Icc_subset_Icc haH.1 hbH.2
  have hcore (z : ℝ) (hz : z ∈ Ioo a b) : P z ∈ Ioo 0 (mass s) := by
    have hZ := hsub (Ioo_subset_Icc_self hz)
    have hzP := accumulated_mem hr hZ
    exact ⟨lt_of_le_of_ne hzP.1 (fun he => hz.1.not_ge (ha.2 ⟨hZ, he.symm⟩)),
      lt_of_le_of_ne hzP.2 (fun he => hz.2.not_ge (hb.2 ⟨hZ, he⟩))⟩
  have hLoc (u v : ℝ) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (huv : u ≤ v) :
      (∫ z in u..v, gap s (X z) (r z)) ≤ W v - W u :=
    local_calibration hs hr (haH.1.trans hu.1.le) huv (hv.2.le.trans hbH.2)
      (fun z hz => hcore z ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩)
  have hMono : MonotoneOn W (Icc a b) := by
    apply monotoneOn_closed_interval ((energyMinusPotential_cont hs hr).mono hsub)
    intro u hu v hv huv
    have hn : 0 ≤ ∫ z in u..v, gap s (X z) (r z) :=
      intervalIntegral.integral_nonneg huv (fun z hz =>
        gap_nonneg (coordinate_open hs (hcore z ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩)).1
          (hr.2.2.1 z (hsub ⟨hu.1.le.trans hz.1, hz.2.trans hv.2.le⟩)))
    exact sub_nonneg.mp (hn.trans (hLoc u v hu hv huv))
  have hra : r a = r 0 := by
    rcases eq_or_lt_of_le haH.1 with he | he
    · exact congrArg r he.symm
    · have hflat := radius_zero_of_constant_mass hr.2.1 h0 haH he (hP0.trans ha0.symm)
      rw [hflat a ⟨he.le, le_rfl⟩, hflat 0 ⟨le_rfl, he.le⟩]
  have hWa : W a = I a - mass s * r 0 ^ 2 := by
    change I a - _ = _
    rw [calibratedPotential, matchedHeight, show accumulated r a = 0 from ha0,
      coordinate_zero hs, momentum_zero, potential_zero, add_zero, hra]
  have hWb : W b = I b - sharpEnergy s := by
    change I b - _ = _
    rw [calibratedPotential, matchedHeight, show accumulated r b = mass s from hbM,
      coordinate_one hs, momentum_one, potential_one, zero_mul, zero_add]
  have hEb := energy_integrable hr
  have hIm : MonotoneOn I (Icc 0 H) := by
    intro u hu v hv huv
    have hI (z : ℝ) (hz : z ∈ Icc 0 H) : IntervalIntegrable (energy H r) volume 0 z :=
      hEb.mono_set (by
        simp only [uIcc_of_le hz.1, uIcc_of_le hr.1.le]
        exact Icc_subset_Icc le_rfl hz.2)
    have hEq : I v - I u = ∫ z in u..v, energy H r z :=
      intervalIntegral.integral_interval_sub_left (hI v hv) (hI u hu)
    apply sub_nonneg.mp
    rw [hEq]
    exact intervalIntegral.integral_nonneg huv
      (fun z hz => energy_nonneg hr (Icc_subset_Icc hu.1 hv.2 hz))
  have hIa : 0 ≤ I a := by simpa [I] using hIm h0 haH haH.1
  have hIb : I b ≤ I H := hIm hbH hH hbH.2
  have hWab := hMono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  change sharpEnergy s ≤ mass s * r 0 ^ 2 + I H ∧ _
  refine ⟨by linarith only [hIa, hIb, hWab, hWa, hWb], ?_⟩
  intro heq
  have heq' : mass s * r 0 ^ 2 + I H = sharpEnergy s := heq
  have hWsame : W a = W b := by linarith only [hIa, hIb, hWab, hWa, hWb, heq']
  have hWconst (z : ℝ) (hz : z ∈ Icc a b) : W z = W a :=
    le_antisymm ((hMono hz ⟨hab.le, le_rfl⟩ hz.2).trans_eq hWsame.symm)
      (hMono ⟨le_rfl, hab.le⟩ hz hz.1)
  have hYpos (z : ℝ) (hz : z ∈ Ioo a b) : 0 < Y z :=
    Real.sqrt_pos.2 (areaSq_pos hs (coordinate_open hs (hcore z hz)))
  have hbr (z : ℝ) (hz : z ∈ Ioo a b) : r z = 0 ∨ r z = Y z := by
    by_contra! hn
    let u := (a + z) / 2
    let v := (z + b) / 2
    have hu : u ∈ Ioo a b := ⟨by dsimp [u]; linarith [hz.1], by dsimp [u]; linarith [hz.1, hz.2]⟩
    have hv : v ∈ Ioo a b := ⟨by dsimp [v]; linarith [hz.1, hz.2], by dsimp [v]; linarith [hz.2]⟩
    have hz' : z ∈ Icc u v := ⟨by dsimp [u]; linarith [hz.1], by dsimp [v]; linarith [hz.2]⟩
    have huv : u < v := by dsimp [u, v]; linarith
    have hsub' : Icc u v ⊆ Icc 0 H := Icc_subset_Icc (haH.1.trans hu.1.le) (hv.2.le.trans hbH.2)
    have hac (w : ℝ) (hw : w ∈ Icc u v) : P w ∈ Ioo 0 (mass s) :=
      hcore w ⟨hu.1.trans_le hw.1, hw.2.trans_lt hv.2⟩
    have hGc := gap_continuousOn hs hr hsub' hac
    have hGpos : 0 < gap s (X z) (r z) :=
      gap_pos (coordinate_open hs (hcore z hz)).1
        (lt_of_le_of_ne (hr.2.2.1 z (hsub (Ioo_subset_Icc_self hz))) (Ne.symm hn.1)) hn.2
    have hInt := intervalIntegral.integral_pos huv hGc
      (fun w hw => gap_nonneg (coordinate_open hs (hac w (Ioc_subset_Icc_self hw))).1
        (hr.2.2.1 w (hsub' (Ioc_subset_Icc_self hw)))) ⟨z, hz', hGpos⟩
    have hIneq := hLoc u v hu hv huv.le
    rw [hWconst u (Ioo_subset_Icc_self hu), hWconst v (Ioo_subset_Icc_self hv), sub_self] at hIneq
    exact hInt.not_ge hIneq
  have hnonzero : ∃ z ∈ Ioo a b, r z ≠ 0 := by
    by_contra! hn
    have hi : (∫ z in a..b, r z ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr_ae_restrict (g := fun _ => (0 : ℝ))
        (interval_ae_eq hab.le (fun z hz => by simp [hn z hz])), intervalIntegral.integral_zero]
    rw [← accumulated_sub hr.2.1 haH hbH, show accumulated r b = mass s from hbM,
      show accumulated r a = 0 from ha0, sub_zero] at hi
    exact (mass_pos hs).ne' hi
  obtain ⟨w, hw, hwn⟩ := hnonzero
  have hA : Continuous (areaSq s) := by unfold areaSq; fun_prop
  have hY : ContinuousOn Y (Icc 0 H) :=
    Real.continuous_sqrt.comp_continuousOn (hA.comp_continuousOn (matched_cont hs hr))
  have hrY := positive_branch (hr.2.1.mono (Ioo_subset_Icc_self.trans hsub))
    (hY.mono (Ioo_subset_Icc_self.trans hsub)) hYpos hbr hw hwn
  have hPeak : ∃ z ∈ Ioo a b, X z = 1 / 3 := by
    have hx : (1 / 3 : ℝ) ∈ Ioo 0 1 := by norm_num
    have ht : cumulative s (1 / 3) ∈ Ioo 0 (mass s) := by
      have h₁ := cumulative_strictMono hs (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
        (Ioo_subset_Icc_self hx) hx.1
      have h₂ := cumulative_strictMono hs (Ioo_subset_Icc_self hx)
        (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hx.2
      exact ⟨cumulative_zero s ▸ h₁, cumulative_one s ▸ h₂⟩
    obtain ⟨z, hz, hzt⟩ := intermediate_value_Icc hab.le (hPc.mono hsub)
      (show cumulative s (1 / 3) ∈ Icc (P a) (P b) by rw [ha0, hbM]; exact Ioo_subset_Icc_self ht)
    have hz' : z ∈ Ioo a b := by
      have hza : a ≠ z := fun h => ht.1.ne (by rwa [← h, ha0] at hzt)
      have hzb : z ≠ b := fun h => ht.2.ne (by rw [h, hbM] at hzt; exact hzt.symm)
      exact ⟨lt_of_le_of_ne hz.1 hza, lt_of_le_of_ne hz.2 hzb⟩
    exact ⟨z, hz', coordinate_unique hs (Ioo_subset_Icc_self (hcore z hz')) (Ioo_subset_Icc_self hx) hzt.symm⟩
  obtain ⟨z, hz, hzX⟩ := hPeak
  refine ⟨⟨z, hsub (Ioo_subset_Icc_self hz), ?_⟩, ?_⟩
  · rw [hrY z hz]
    change Real.sqrt (areaSq s (X z)) = s
    rw [hzX, areaSq_peak, Real.sqrt_sq hs.le]
  · have hbound (u : ℝ) (hu : u ∈ Icc a b) : r u ≤ s := by
      have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
      apply le_on_closure (f := r) (g := fun _ => s) ?_
        (hcl ▸ hr.2.1.mono hsub) continuousOn_const (hcl ▸ hu)
      intro v hv
      rw [hrY v hv]
      change Real.sqrt (areaSq s (X v)) ≤ s
      exact (Real.sqrt_le_iff).2 ⟨hs.le,
        areaSq_bound (coordinate_closed hs (Ioo_subset_Icc_self (hcore v hv)))⟩
    rintro _ ⟨u, hu, rfl⟩
    by_cases hua : u < a
    · have hflat := radius_zero_of_constant_mass hr.2.1 h0 haH (hu.1.trans_lt hua)
        (hP0.trans ha0.symm)
      rw [hflat u ⟨hu.1, hua.le⟩]
      exact hs.le
    by_cases hub : b < u
    · have hflat := radius_zero_of_constant_mass hr.2.1 hbH hH (hub.trans_le hu.2)
        (hbM.trans hPH.symm)
      rw [hflat u ⟨hub.le, hu.2⟩]
      exact hs.le
    exact hbound u ⟨le_of_not_gt hua, le_of_not_gt hub⟩

lemma main_proof (V : ℝ) (hV : 0 < V) :
    let s := (V / (81 * Real.pi / 32)) ^ (1 / 3 : ℝ)
    let h := (9 / 2 : ℝ) * s
    let r := profile s
    Admissible V h r ∧
      (∀ H f, Admissible V H f → averageArea V h r ≤ averageArea V H f) ∧
      IsGreatest (r '' Icc 0 h) s ∧
      averageArea V h r = (81 / 20 : ℝ) * Real.pi * s ^ 2 ∧
      (∀ H f R, Admissible V H f → averageArea V H f = averageArea V h r →
        IsGreatest (f '' Icc 0 H) R →
        R = s ∧ 4 * Real.pi * R ^ 2 < averageArea V H f) := by
  let t := V / (81 * Real.pi / 32)
  let s := t ^ (1 / 3 : ℝ)
  have ht : 0 < t := div_pos hV (by positivity [Real.pi_pos])
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hs3 : s ^ 3 = t := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hvol : Real.pi * mass s = V := by
    rw [mass, hs3]
    dsimp only [t]
    field_simp [Real.pi_ne_zero]
  change Admissible V (height s) (profile s) ∧ _
  have hAdm := candidate_admissible hs
  have havg := candidate_average hs
  rw [hvol] at hAdm havg
  refine ⟨hAdm, ?_, candidate_peak hs, havg, ?_⟩
  · intro H f hf
    change averageArea V (height s) (profile s) ≤ averageArea V H f
    rw [← hvol] at hf ⊢
    rw [average_eq_energy hs (candidate_admissible hs), average_eq_energy hs hf,
      candidate_energy hs, profile_zero]
    have hB := (competitor_bound hs hf).1
    have hfac : 0 ≤ Real.pi / mass s := by positivity [Real.pi_pos, mass_pos hs]
    simpa using mul_le_mul_of_nonneg_left hB hfac
  · intro H f R hf heq hR
    change averageArea V H f = averageArea V (height s) (profile s) at heq
    have hfa := heq.trans havg
    have hf' : Admissible (Real.pi * mass s) H f := by rw [hvol]; exact hf
    rw [← hvol, average_eq_energy hs hf', average_eq_energy hs (candidate_admissible hs),
      candidate_energy hs, profile_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_add] at heq
    have hfac : Real.pi / mass s ≠ 0 := div_ne_zero Real.pi_ne_zero (mass_pos hs).ne'
    have hB := (competitor_bound hs hf').2 (mul_left_cancel₀ hfac heq)
    have hRs : R = s := hR.unique hB
    refine ⟨hRs, ?_⟩
    rw [hRs, hfa]
    nlinarith only [mul_pos Real.pi_pos (sq_pos_of_pos hs)]

end OMA.S_mo_447083

theorem OMA.solution : type_of% @OMA.S_mo_447083.main := OMA.S_mo_447083.main_proof
