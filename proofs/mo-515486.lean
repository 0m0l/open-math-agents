import OMAStatements.S_mo_515486

open OMA.S_mo_515486
open Set Filter
open scoped Topology

namespace MO515486

noncomputable def pospart (s : ℝ) : ℝ := max s 0

lemma pospart_nonneg (s : ℝ) : 0 ≤ pospart s := le_max_right _ _

lemma pospart_le_one {s : ℝ} (hs : s ≤ 1) : pospart s ≤ 1 :=
  max_le hs zero_le_one

lemma pospart_cont : Continuous pospart := continuous_id.max continuous_const

lemma hp (k : ℕ) (s : ℝ) :
    HasDerivAt (fun x => pospart x ^ (k + 2))
      ((k + 2 : ℕ) * pospart s ^ (k + 1)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have he : ∀ᶠ x : ℝ in 𝓝 s, x < 0 := Iio_mem_nhds hs
    have hh := hasDerivAt_const s (c := (0 : ℝ))
    have hj : (fun x => pospart x ^ (k + 2)) =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [he] with x hx
      simp [pospart, max_eq_right hx.le]
    simpa [pospart, max_eq_right hs.le] using hh.congr_of_eventuallyEq hj
  · have he : slope (fun x => pospart x ^ (k + 2)) 0 =
        (fun x => pospart x ^ (k + 1)) := by
      funext x
      by_cases hx : 0 < x
      · simp [slope_def_field, pospart, max_eq_left hx.le, pow_succ _ (k + 1),
          hx.ne', mul_div_cancel_right₀]
      · simp [slope_def_field, pospart, max_eq_right (le_of_not_gt hx)]
    have hz : ((k + 2 : ℕ) : ℝ) * pospart 0 ^ (k + 1) = 0 := by simp [pospart]
    rw [hz]
    apply hasDerivAt_iff_tendsto_slope.mpr
    rw [he]
    have ht : ContinuousAt (fun x => pospart x ^ (k + 1)) 0 :=
      (pospart_cont.pow (k + 1)).continuousAt
    simpa [pospart] using ht.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  · have he : ∀ᶠ x : ℝ in 𝓝 s, 0 < x := Ioi_mem_nhds hs
    have hh := (hasDerivAt_id s).pow (k + 2)
    have hj : (fun x => pospart x ^ (k + 2)) =ᶠ[𝓝 s] (fun x => id x ^ (k + 2)) := by
      filter_upwards [he] with x hx
      simp [pospart, max_eq_left hx.le]
    simpa [pospart, max_eq_left hs.le] using hh.congr_of_eventuallyEq hj

noncomputable def amp : ℕ → ℝ
  | 0 => 1
  | n + 1 => amp n / (8 * (n + 3 : ℕ))

lemma amp_pos (n : ℕ) : 0 < amp n := by
  induction n with
  | zero => norm_num [amp]
  | succ n ih => rw [amp]; positivity

lemma amp_step (n : ℕ) : amp (n + 1) ≤ amp n / 8 := by
  rw [amp, div_le_div_iff₀ (by positivity) (by norm_num)]
  have := (amp_pos n).le
  push_cast
  nlinarith [mul_nonneg this (Nat.cast_nonneg (α := ℝ) n)]

lemma amp_pow (n : ℕ) : amp n ≤ (1 / 8 : ℝ) ^ n := by
  induction n with
  | zero => simp [amp]
  | succ n ih =>
    rw [pow_succ]
    linarith [amp_step n]

lemma amp_le_one (n : ℕ) : amp n ≤ 1 :=
  (amp_pow n).trans (pow_le_one₀ (by norm_num) (by norm_num))

lemma amp_lim : Tendsto amp atTop (𝓝 0) :=
  squeeze_zero (fun n => (amp_pos n).le) amp_pow
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

noncomputable def mark (n : ℕ) (s : ℝ) : ℝ := amp n * pospart s ^ (n + 2)

noncomputable def tag (n : ℕ) (s : ℝ) : ℝ := 8 * mark (n + 1) s

noncomputable def markD (n : ℕ) (s : ℝ) : ℝ :=
  amp n * ((n + 2 : ℕ) * pospart s ^ (n + 1))

lemma mark_deriv (n : ℕ) (s : ℝ) : HasDerivAt (mark n) (markD n s) s :=
  (hp n s).const_mul (amp n)

lemma mark_succ_deriv (n : ℕ) (s : ℝ) : HasDerivAt (mark (n + 1)) (mark n s / 8) s := by
  convert mark_deriv (n + 1) s using 1
  unfold markD mark
  rw [amp]
  push_cast
  field_simp
  <;> ring

lemma tag_deriv (n : ℕ) (s : ℝ) : HasDerivAt (tag n) (mark n s) s := by
  have h := (mark_succ_deriv n s).const_mul 8
  rw [show (8 : ℝ) * (mark n s / 8) = mark n s by ring] at h
  exact h

lemma tag_eq (n : ℕ) (s : ℝ) : mark (n + 1) s = tag n s / 8 := by
  unfold tag
  ring

lemma mark_cont (n : ℕ) : Continuous (mark n) :=
  continuous_const.mul (pospart_cont.pow _)

lemma tag_cont (n : ℕ) : Continuous (tag n) :=
  continuous_const.mul (mark_cont _)

lemma mark_smooth (n : ℕ) : ContDiff ℝ 1 (mark n) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (mark_deriv n s).differentiableAt, ?_⟩
  have he : deriv (mark n) = markD n := funext fun s => (mark_deriv n s).deriv
  rw [he]
  exact continuous_const.mul (continuous_const.mul (pospart_cont.pow _))

lemma tag_smooth (n : ℕ) : ContDiff ℝ 1 (tag n) := by
  exact contDiff_const.mul (mark_smooth _)

lemma mark_bounds (n : ℕ) {s : ℝ} (hs : s ≤ 1) : 0 ≤ mark n s ∧ mark n s ≤ amp n := by
  refine ⟨mul_nonneg (amp_pos n).le (pow_nonneg (pospart_nonneg s) _), ?_⟩
  exact mul_le_of_le_one_right (amp_pos n).le
    (pow_le_one₀ (pospart_nonneg s) (pospart_le_one hs))

lemma tag_bounds (n : ℕ) {s : ℝ} (hs : s ≤ 1) : 0 ≤ tag n s ∧ tag n s ≤ amp n := by
  have h := mark_bounds (n + 1) hs
  unfold tag
  constructor <;> linarith [amp_step n]

lemma mark_lim {s : ℝ} (hs : s ≤ 1) : Tendsto (fun n => mark n s) atTop (𝓝 0) :=
  squeeze_zero (fun n => (mark_bounds n hs).1) (fun n => (mark_bounds n hs).2) amp_lim

lemma tag_lim {s : ℝ} (hs : s ≤ 1) : Tendsto (fun n => tag n s) atTop (𝓝 0) :=
  squeeze_zero (fun n => (tag_bounds n hs).1) (fun n => (tag_bounds n hs).2) amp_lim

lemma tag_zero (n : ℕ) {s : ℝ} (hs : s ≤ 0) : tag n s = 0 := by
  simp [tag, mark, pospart, max_eq_right hs]

lemma mark_zero (n : ℕ) {s : ℝ} (hs : s ≤ 0) : mark n s = 0 := by
  simp [mark, pospart, max_eq_right hs]

lemma mark_one (n : ℕ) : mark n 1 = amp n := by
  simp [mark, pospart, max_eq_left zero_le_one]

lemma markD_bound (n : ℕ) {s : ℝ} (hs : s ≤ 1) : |markD n s| ≤ 2 := by
  cases n with
  | zero =>
    simp [markD, amp, abs_of_nonneg (pospart_nonneg s)]
    linarith [pospart_le_one hs]
  | succ n =>
    have h := (mark_succ_deriv n s).deriv
    rw [(mark_deriv (n + 1) s).deriv] at h
    rw [h, abs_of_nonneg (div_nonneg (mark_bounds n hs).1 (by norm_num))]
    linarith [(mark_bounds n hs).2, amp_le_one n]

noncomputable def den (r c : ℝ) : ℝ := r ^ 2 + c ^ 2

noncomputable def numerator (r c m : ℝ) : ℝ :=
  2 * c * m * r ^ 3 + c ^ 2 * r ^ 2 - c ^ 4

noncomputable def slopePulse (r c m : ℝ) : ℝ :=
  numerator r c m / (8 * den r c ^ 2)

noncomputable def pulse (n : ℕ) (s : ℝ) : ℝ :=
  tag n s ^ 2 * (1 - s) / (8 * den (1 - s) (tag n s))

lemma den_pos (n : ℕ) (s : ℝ) : 0 < den (1 - s) (tag n s) := by
  by_cases hs : s = 1
  · subst s
    have hp : 0 < tag n 1 := by rw [tag, mark_one]; positivity [amp_pos (n + 1)]
    unfold den
    positivity
  · unfold den
    have hh : 1 - s ≠ 0 := by contrapose! hs; linarith
    positivity

lemma pulse_zero (n : ℕ) {s : ℝ} (hs : s ≤ 0) : pulse n s = 0 := by
  simp [pulse, tag_zero n hs]

lemma pulse_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (pulse n) (slopePulse (1 - s) (tag n s) (mark n s)) s := by
  have hr : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
    exact (hasDerivAt_id s).const_sub 1
  have hc := tag_deriv n s
  have hd := (((hr.pow 2).add (hc.pow 2)).const_mul 8)
  have h := ((hc.pow 2).mul hr).div hd (mul_pos (by norm_num) (den_pos n s)).ne'
  have he : ((2 * tag n s ^ (2 - 1) * mark n s * (1 - s) + tag n s ^ 2 * (-1)) *
        (8 * ((1 - s) ^ 2 + tag n s ^ 2)) -
        tag n s ^ 2 * (1 - s) *
          (8 * (2 * (1 - s) ^ (2 - 1) * (-1) + 2 * tag n s ^ (2 - 1) * mark n s))) /
          (8 * ((1 - s) ^ 2 + tag n s ^ 2)) ^ 2 = slopePulse (1 - s) (tag n s) (mark n s) := by
    unfold slopePulse numerator den
    have hd0 := (den_pos n s).ne'
    unfold den at hd0
    dsimp
    field_simp
    <;> ring
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.div_apply, Nat.cast_ofNat] at h
  rw [he] at h
  exact h

lemma pulse_smooth (n : ℕ) : ContDiff ℝ 1 (pulse n) := by
  unfold pulse den
  apply ContDiff.div
  · exact ((tag_smooth n).pow 2).mul (contDiff_const.sub contDiff_id)
  · exact contDiff_const.mul (((contDiff_const.sub contDiff_id).pow 2).add ((tag_smooth n).pow 2))
  · intro s
    exact (mul_pos (by norm_num) (den_pos n s)).ne'

lemma abs_mul_le_den (r c : ℝ) : |r * c| ≤ den r c := by
  rw [abs_le]
  unfold den
  constructor <;> nlinarith [sq_nonneg (r + c), sq_nonneg (r - c), sq_nonneg r, sq_nonneg c]

lemma pulse_bound (n : ℕ) {s : ℝ} (hs : s ≤ 1) : |pulse n s| ≤ amp n / 8 := by
  have hc := tag_bounds n hs
  have hd := den_pos n s
  unfold pulse
  rw [abs_div, abs_of_pos (mul_pos (by norm_num) hd)]
  apply (div_le_iff₀ (mul_pos (by norm_num) hd)).2
  rw [show tag n s ^ 2 * (1 - s) = tag n s * ((1 - s) * tag n s) by ring,
    abs_mul, abs_of_nonneg hc.1]
  have h := mul_le_mul (abs_mul_le_den (1 - s) (tag n s)) hc.2 hc.1 hd.le
  linarith

lemma slope_bound {r c m : ℝ} (hd : 0 < den r c) (hm : |m| ≤ 1) :
    |slopePulse r c m| ≤ 1 := by
  have hr : r ^ 2 ≤ den r c := by unfold den; nlinarith
  have hc : c ^ 2 ≤ den r c := by unfold den; nlinarith
  have h₁ : |2 * c * m * r ^ 3| ≤ 2 * den r c ^ 2 := by
    rw [show 2 * c * m * r ^ 3 = 2 * (((r * c) * m) * r ^ 2) by ring,
      abs_mul (2 : ℝ), abs_mul ((r * c) * m), abs_mul (r * c) m,
      abs_of_nonneg (sq_nonneg r), show |(2 : ℝ)| = 2 by norm_num, pow_two (den r c)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul _ hr (sq_nonneg r) hd.le
    simpa using mul_le_mul (abs_mul_le_den r c) hm (abs_nonneg m) hd.le
  have h₂ : |c ^ 2 * r ^ 2| ≤ den r c ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg c) (sq_nonneg r)), pow_two (den r c)]
    exact mul_le_mul hc hr (sq_nonneg _) hd.le
  have h₃ : |c ^ 4| ≤ den r c ^ 2 := by
    rw [show c ^ 4 = c ^ 2 * c ^ 2 by ring, abs_of_nonneg (by positivity), pow_two (den r c)]
    exact mul_le_mul hc hc (sq_nonneg _) hd.le
  unfold slopePulse numerator
  have hh : 0 < 8 * den r c ^ 2 := by positivity
  rw [abs_div, abs_of_pos hh]
  apply (div_le_iff₀ hh).2
  calc
    _ ≤ |2 * c * m * r ^ 3 + c ^ 2 * r ^ 2| + |c ^ 4| := abs_sub _ _
    _ ≤ (|2 * c * m * r ^ 3| + |c ^ 2 * r ^ 2|) + |c ^ 4| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ (2 * den r c ^ 2 + den r c ^ 2) + den r c ^ 2 :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ ≤ _ := by linarith only [sq_nonneg (den r c)]

lemma slope_one (n : ℕ) : slopePulse (1 - 1) (tag n 1) (mark n 1) = -(1 / 8) := by
  have h : tag n 1 ≠ 0 := by rw [tag, mark_one]; positivity [amp_pos (n + 1)]
  norm_num [slopePulse, numerator, den] at *
  field_simp
  <;> ring

lemma slope_lim {s : ℝ} (hs : s < 1) :
    Tendsto (fun n => slopePulse (1 - s) (tag n s) (mark n s)) atTop (𝓝 0) := by
  let f : ℝ × ℝ → ℝ := fun q => slopePulse (1 - s) q.1 q.2
  have hf : ContinuousAt f (0, 0) := by
    unfold f slopePulse numerator den
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · dsimp
      positivity
  have h := hf.tendsto.comp ((tag_lim hs.le).prodMk_nhds (mark_lim hs.le))
  have hz : f (0, 0) = 0 := by simp [f, slopePulse, numerator]
  rw [hz] at h
  exact h

abbrev cyl : Set Point := Icc 0 1 ×ˢ Icc 0 3

noncomputable def ray : Point →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] lemma ray_apply (p : Point) : ray p = p.1 - p.2 := rfl

lemma ray_le {p : Point} (hp : p ∈ cyl) : ray p ≤ 1 := by
  rw [ray_apply]
  linarith [hp.1.2, hp.2.1]

lemma ray_norm (p : Point) : |ray p| ≤ 2 * ‖p‖ := by
  rw [ray_apply, Prod.norm_def, ← Real.norm_eq_abs]
  linarith [norm_sub_le p.1 p.2, le_max_left ‖p.1‖ ‖p.2‖, le_max_right ‖p.1‖ ‖p.2‖]

noncomputable def shape : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n + 1 => pulse n

noncomputable def shapeD : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun s => slopePulse (1 - s) (tag n s) (mark n s)

lemma shape_deriv (n : ℕ) (s : ℝ) : HasDerivAt (shape n) (shapeD n s) s := by
  cases n with
  | zero => exact hasDerivAt_const s 0
  | succ n => exact pulse_deriv n s

lemma shape_smooth (n : ℕ) : ContDiff ℝ 1 (shape n) := by
  cases n with
  | zero => exact contDiff_const
  | succ n => exact pulse_smooth n

lemma shape_zero (n : ℕ) {s : ℝ} (hs : s ≤ 0) : shape n s = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact pulse_zero n hs

noncomputable def profile (n : ℕ) (s : ℝ) : State :=
  ![tag n s, 0, mark n s, shape n s, 0]

noncomputable def profileD (n : ℕ) (s : ℝ) : State :=
  ![mark n s, 0, markD n s, shapeD n s, 0]

noncomputable def iter (n : ℕ) (p : Point) : State := profile n (ray p)

lemma profile_deriv (n : ℕ) (s : ℝ) : HasDerivAt (profile n) (profileD n s) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact tag_deriv n s
  · exact hasDerivAt_const s 0
  · exact mark_deriv n s
  · exact shape_deriv n s
  · exact hasDerivAt_const s 0

lemma iter_smooth (n : ℕ) : ContDiff ℝ 1 (iter n) := by
  apply ContDiff.comp (g := profile n) (f := ray)
  · apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact tag_smooth n
    · exact contDiff_const
    · exact mark_smooth n
    · exact shape_smooth n
    · exact contDiff_const
  · exact ray.contDiff

noncomputable def iterD (n : ℕ) (s : ℝ) : Point →L[ℝ] State :=
  (ContinuousLinearMap.toSpanSingleton ℝ (profileD n s)).comp ray

lemma iter_fderiv (n : ℕ) {p : Point} (hp : p ∈ cyl) :
    fderivWithin ℝ (iter n) cyl p = iterD n (ray p) := by
  have h := (profile_deriv n (ray p)).hasFDerivAt.comp p ray.hasFDerivAt
  exact h.hasFDerivWithinAt.fderivWithin
    ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)).prod
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 3)) p hp)

@[simp] lemma iterD_apply (n : ℕ) (s : ℝ) (p : Point) :
    iterD n s p = ray p • profileD n s := rfl

lemma spatial_iter (n : ℕ) {p : Point} (hp : p ∈ cyl) :
    spatial cyl (iter n) p = (-1 : ℝ) • profileD n (ray p) := by
  rw [spatial, iter_fderiv n hp]
  norm_num

lemma temporal_iter (n : ℕ) {p : Point} (hp : p ∈ cyl) :
    temporal cyl (iter n) p = profileD n (ray p) := by
  rw [temporal, iter_fderiv n hp]
  norm_num

lemma profile_bound (n : ℕ) {s : ℝ} (hs : s ≤ 1) : ‖profile n s‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  fin_cases i
  · change |tag n s| ≤ 1
    rw [abs_of_nonneg (tag_bounds n hs).1]
    exact (tag_bounds n hs).2.trans (amp_le_one n)
  · norm_num [profile]
  · change |mark n s| ≤ 1
    rw [abs_of_nonneg (mark_bounds n hs).1]
    exact (mark_bounds n hs).2.trans (amp_le_one n)
  · change |shape n s| ≤ 1
    cases n with
    | zero => norm_num [shape]
    | succ n => exact (pulse_bound n hs).trans (by linarith [amp_le_one n])
  · norm_num [profile]

lemma profileD_bound (n : ℕ) {s : ℝ} (hs : s ≤ 1) : ‖profileD n s‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  fin_cases i
  · change |mark n s| ≤ 2
    rw [abs_of_nonneg (mark_bounds n hs).1]
    linarith [(mark_bounds n hs).2, amp_le_one n]
  · norm_num [profileD]
  · exact markD_bound n hs
  · change |shapeD n s| ≤ 2
    cases n with
    | zero => norm_num [shapeD]
    | succ n =>
      apply (slope_bound (den_pos n s) _).trans (by norm_num)
      rw [abs_of_nonneg (mark_bounds n hs).1]
      exact (mark_bounds n hs).2.trans (amp_le_one n)
  · norm_num [profileD]

lemma iter_uniform (n : ℕ) {p : Point} (hp : p ∈ cyl) :
    ‖iter n p‖ + ‖fderivWithin ℝ (iter n) cyl p‖ ≤ 5 := by
  have h := profile_bound n (ray_le hp)
  rw [iter_fderiv n hp]
  have hD : ‖iterD n (ray p)‖ ≤ 4 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro q
    rw [iterD_apply, norm_smul, Real.norm_eq_abs]
    have := mul_le_mul (ray_norm q) (profileD_bound n (ray_le hp))
      (norm_nonneg _) (by positivity : 0 ≤ 2 * ‖q‖)
    linarith
  change ‖profile n (ray p)‖ + _ ≤ _
  linarith

lemma spatial_bound (n : ℕ) {p : Point} (hp : p ∈ cyl) :
    ‖spatial cyl (iter n) p‖ ≤ 2 := by
  rw [spatial_iter n hp, norm_smul]
  simpa using profileD_bound n (ray_le hp)

noncomputable def proj (i : Fin 5) : Row := ContinuousLinearMap.proj i

@[simp] lemma proj_apply (i : Fin 5) (z : State) : proj i z = z i := rfl

noncomputable def coupling : Operator := (proj 3).smulRight (mode 1)

noncomputable def matrixB (v : Point × State) : Operator :=
  den (1 - ray v.1) (v.2 0) ^ 2 • coupling +
    (proj 3).smulRight (mode 3) - (proj 4).smulRight (mode 4)

noncomputable def frame (v : Point × State) : Operator :=
  ContinuousLinearMap.id ℝ State + den (1 - ray v.1) (v.2 0) ^ 2 • coupling

noncomputable def source (v : Point × State) : State :=
  ![v.2 0 / 8, -numerator (1 - ray v.1) (v.2 0) (v.2 2) / 8, v.2 2 / 8, 0, 0]

noncomputable def rightRow : Row := proj 3 + proj 4

@[simp] lemma rightRow_apply (z : State) : rightRow z = z 3 + z 4 := rfl

lemma matrixB_smooth : ContDiff ℝ 1 matrixB := by
  unfold matrixB den
  fun_prop

lemma frame_smooth : ContDiff ℝ 1 frame := by
  unfold frame den
  fun_prop

lemma source_smooth : ContDiff ℝ 1 source := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [source, numerator] <;> fun_prop

lemma matrixB_apply (v : Point × State) (z : State) : matrixB v z =
    ![0, den (1 - ray v.1) (v.2 0) ^ 2 * z 3, 0, z 3, -z 4] := by
  funext i
  fin_cases i <;> norm_num [matrixB, coupling, mode, Pi.single_apply, Fin.ext_iff, smul_eq_mul] <;> ring

lemma frame_apply (v : Point × State) (z : State) : frame v z =
    z + (den (1 - ray v.1) (v.2 0) ^ 2 * z 3) • mode 1 := by
  simp [frame, coupling, smul_smul]

lemma frame_bijective (v : Point × State) : Function.Bijective (frame v) := by
  let d := den (1 - ray v.1) (v.2 0) ^ 2
  let inv : State → State := fun z => z - (d * z 3) • mode 1
  have hi (z : State) : inv (frame v z) = z := by
    rw [frame_apply]
    have hh : (z + (d * z 3) • mode 1) 3 = z 3 := by
      norm_num [mode, Pi.single_apply, Fin.ext_iff]
    change z + (d * z 3) • mode 1 - (d * (z + (d * z 3) • mode 1) 3) • mode 1 = z
    rw [hh, add_sub_cancel_right]
  have hj (z : State) : frame v (inv z) = z := by
    rw [frame_apply]
    have hh : inv z 3 = z 3 := by norm_num [inv, mode, Pi.single_apply, Fin.ext_iff]
    rw [hh]
    exact sub_add_cancel z _
  exact ⟨(show Function.LeftInverse inv (frame v) from hi).injective,
    (show Function.RightInverse inv (frame v) from hj).surjective⟩

lemma modes_stationary (v : Point × State) (i : Fin 5) (hi : i.val < 3) :
    matrixB v (frame v (mode i)) = 0 := by
  fin_cases i <;> norm_num at hi
  all_goals funext j; fin_cases j <;> norm_num [frame_apply, matrixB_apply, mode, Pi.single_apply, Fin.ext_iff]

lemma mode_plus (v : Point × State) : matrixB v (frame v (mode 3)) = frame v (mode 3) := by
  funext i
  fin_cases i <;> norm_num [frame_apply, matrixB_apply, mode, Pi.single_apply, Fin.ext_iff, smul_eq_mul]

lemma mode_minus (v : Point × State) :
    matrixB v (frame v (mode 4)) = (-1 : ℝ) • frame v (mode 4) := by
  funext i
  fin_cases i <;> norm_num [frame_apply, matrixB_apply, mode, Pi.single_apply, Fin.ext_iff, smul_eq_mul]

lemma boundary_left_plus (n : ℕ) (p : Point) :
    proj 1 (matrixB (p, iter n p) (frame (p, iter n p) (mode 3))) =
      den (1 - ray p) (tag n (ray p)) ^ 2 := by
  norm_num [matrixB_apply, frame_apply, mode, Pi.single_apply, iter, profile, Fin.ext_iff, smul_eq_mul]

lemma boundary_left_minus (v : Point × State) :
    proj 1 (matrixB v (frame v (mode 4))) = 0 := by
  norm_num [matrixB_apply, frame_apply, mode, Pi.single_apply, Fin.ext_iff, smul_eq_mul]

lemma boundary_right_plus (v : Point × State) :
    rightRow (matrixB v (frame v (mode 3))) = 1 := by
  rw [mode_plus, rightRow_apply, frame_apply]
  norm_num [mode, Pi.single_apply, Fin.ext_iff, smul_eq_mul]

lemma boundary_right_minus (v : Point × State) :
    rightRow (matrixB v (frame v (mode 4))) = -1 := by
  rw [mode_minus, rightRow_apply, frame_apply]
  norm_num [mode, Pi.single_apply, Fin.ext_iff, smul_eq_mul]

lemma iter_equation (n : ℕ) {p : Point} (hp : p ∈ cyl) :
    temporal cyl (iter (n + 1)) p + matrixB (p, iter n p) (spatial cyl (iter (n + 1)) p) =
      source (p, iter n p) := by
  rw [temporal_iter _ hp, spatial_iter _ hp, matrixB_apply]
  have hm : markD (n + 1) (ray p) = mark n (ray p) / 8 := by
    rw [← (mark_deriv (n + 1) (ray p)).deriv, (mark_succ_deriv n (ray p)).deriv]
  funext i
  fin_cases i
  · simpa [source, iter, profileD, profile, -ray_apply] using tag_eq n (ray p)
  · simp [source, iter, profileD, profile, shapeD, slopePulse, smul_eq_mul, -ray_apply]
    have hd := (den_pos n (ray p)).ne'
    field_simp
    <;> ring
  · simpa [source, iter, profileD, profile, -ray_apply] using hm
  · simp [profileD, smul_eq_mul, source]
  · simp [profileD, source]

lemma cyl_corner : (1, 0) ∈ cyl := by
  exact ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩

lemma distance_upper (n : ℕ) {p : Point} (hp : p ∈ cyl) :
    ‖iter (n + 2) p - iter (n + 1) p‖ ≤ amp n / 4 := by
  have hs := ray_le hp
  have ha := amp_step n
  have hb := amp_step (n + 1)
  have hc := (amp_pos n).le
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  fin_cases i
  · change |tag (n + 2) (ray p) - tag (n + 1) (ray p)| ≤ _
    have h₁ := tag_bounds (n + 2) hs
    have h₂ := tag_bounds (n + 1) hs
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · change |(0 : ℝ) - 0| ≤ _
    simpa using div_nonneg hc (by norm_num : (0 : ℝ) ≤ 4)
  · change |mark (n + 2) (ray p) - mark (n + 1) (ray p)| ≤ _
    have h₁ := mark_bounds (n + 2) hs
    have h₂ := mark_bounds (n + 1) hs
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · change |pulse (n + 1) (ray p) - pulse n (ray p)| ≤ _
    have h := abs_sub (pulse (n + 1) (ray p)) (pulse n (ray p))
    linarith only [h, pulse_bound (n + 1) hs, pulse_bound n hs, ha, hc]
  · change |(0 : ℝ) - 0| ≤ _
    simpa using div_nonneg hc (by norm_num : (0 : ℝ) ≤ 4)

lemma distance_lower (n : ℕ) :
    amp n - amp (n + 1) ≤ supDistance cyl (iter (n + 1)) (iter n) := by
  have hb : BddAbove (range (fun p : cyl => ‖iter (n + 1) p - iter n p‖)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (norm_sub_le _ _).trans
      (by
        change ‖profile (n + 1) (ray p)‖ + ‖profile n (ray p)‖ ≤ 2
        linarith [profile_bound (n + 1) (ray_le p.2), profile_bound n (ray_le p.2)])
  have h := le_ciSup hb (⟨(1, 0), cyl_corner⟩ : cyl)
  apply le_trans _ h
  apply le_trans _ (norm_le_pi_norm (iter (n + 1) (1, 0) - iter n (1, 0)) 2)
  change amp n - amp (n + 1) ≤ |mark (n + 1) (ray (1, 0)) - mark n (ray (1, 0))|
  rw [show ray (1, 0) = 1 by norm_num, mark_one, mark_one]
  simpa only [neg_sub] using neg_le_abs (amp (n + 1) - amp n)

lemma iter_contract (n : ℕ) : supDistance cyl (iter (n + 2)) (iter (n + 1)) ≤
    (1 / 2) * supDistance cyl (iter (n + 1)) (iter n) := by
  haveI : Nonempty (↑cyl) := ⟨⟨(1, 0), cyl_corner⟩⟩
  have h : supDistance cyl (iter (n + 2)) (iter (n + 1)) ≤ amp n / 4 :=
    ciSup_le fun p => distance_upper n p.2
  linarith [distance_lower n, amp_step n, (amp_pos n).le]

lemma osc_data (n : ℕ) (h : ℝ) :
    BddAbove ({0} ∪ {v | ∃ p ∈ cyl, ∃ q ∈ cyl,
      dist p q ≤ h ∧ v = ‖spatial cyl (iter n) p - spatial cyl (iter n) q‖}) ∧
    oscillation cyl (spatial cyl (iter n)) h ≤ 4 := by
  let S : Set ℝ := {0} ∪ {v | ∃ p ∈ cyl, ∃ q ∈ cyl,
      dist p q ≤ h ∧ v = ‖spatial cyl (iter n) p - spatial cyl (iter n) q‖}
  have hub : ∀ v ∈ S, v ≤ 4 := by
    rintro v (hv | ⟨p, hp, q, hq, _, rfl⟩)
    · rw [mem_singleton_iff.mp hv]
      norm_num
    · exact (norm_sub_le _ _).trans (by linarith [spatial_bound n hp, spatial_bound n hq])
  exact ⟨⟨4, hub⟩, csSup_le ⟨0, Or.inl rfl⟩ hub⟩

lemma osc_pair (n : ℕ) {p q : Point} {h : ℝ} (hp : p ∈ cyl) (hq : q ∈ cyl)
    (hd : dist p q ≤ h) :
    ‖spatial cyl (iter n) p - spatial cyl (iter n) q‖ ≤
      oscillation cyl (spatial cyl (iter n)) h := by
  apply le_csSup (osc_data n h).1
  exact Or.inr ⟨p, hp, q, hq, hd, rfl⟩

lemma spatial_pulse (n : ℕ) {p : Point} (hp : p ∈ cyl) :
    spatial cyl (iter (n + 1)) p 3 = -slopePulse (1 - ray p) (tag n (ray p)) (mark n (ray p)) := by
  rw [spatial_iter _ hp]
  change (-1 : ℝ) * slopePulse (1 - ray p) (tag n (ray p)) (mark n (ray p)) = _
  ring

lemma no_modulus :
    ¬ ∃ (C θ : ℝ) (η : ℝ → ℝ),
      1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ Monotone η ∧ η 0 = 0 ∧ ContinuousAt η 0 ∧
      (∃ M : ℝ, ∀ h ≥ 0, η h ≤ M) ∧
      ∀ (n : ℕ) (h : ℝ), 0 ≤ h →
        oscillation cyl (spatial cyl (iter (n + 1))) h ≤
          η (C * h) + θ * oscillation cyl (spatial cyl (iter n)) (C * h) := by
  rintro ⟨C, θ, η, hC, hθ, hθ₁, _, hη₀, hη, _, hrec⟩
  have hCpos : 0 < C := by linarith
  obtain ⟨δ, hδ, hηsmall⟩ := Metric.continuousAt_iff.mp hη
    ((1 - θ) / 64) (by linarith)
  have he (x : ℝ) (hx : 0 ≤ x) (h : x ≤ δ / 2) : η x ≤ (1 - θ) / 64 := by
    have hh := hηsmall (x := x) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx]
      linarith)
    rw [hη₀, Real.dist_eq, sub_zero] at hh
    exact (le_abs_self _).trans hh.le
  have hiter (k n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hks : C ^ k * s ≤ δ / 2) :
      oscillation cyl (spatial cyl (iter (n + k))) s ≤ 1 / 64 + 4 * θ ^ k := by
    induction k generalizing s with
    | zero =>
      have hh := (osc_data n s).2
      simp only [Nat.add_zero, pow_zero]
      linarith
    | succ k ih =>
      have hks' : C ^ k * (C * s) ≤ δ / 2 := by
        simpa only [pow_succ, mul_assoc] using hks
      have hpow : 1 ≤ C ^ k := one_le_pow₀ hC
      have hcs : 0 ≤ C * s := mul_nonneg hCpos.le hs
      have hcd : C * s ≤ δ / 2 := (le_mul_of_one_le_left hcs hpow).trans hks'
      have hi := ih (C * s) hcs hks'
      have hm := mul_le_mul_of_nonneg_left hi hθ.le
      have hr := hrec (n + k) s hs
      have hh := he (C * s) hcs hcd
      rw [pow_succ]
      change oscillation cyl (spatial cyl (iter (n + k + 1))) s ≤ _
      nlinarith only [hm, hr, hh]
  have hθlim := tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hθlim (1 / 256) (by norm_num)
  have hK' := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hθ.le K)] at hK'
  let s : ℝ := min (1 / 2) (δ / (2 * C ^ K))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs₁ : s ≤ 1 / 2 := min_le_left _ _
  have hsK : C ^ K * s ≤ δ / 2 := by
    have hh := min_le_right (1 / 2 : ℝ) (δ / (2 * C ^ K))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2 * C ^ K)).mp hh
    dsimp [s]
    nlinarith only [hh']
  let q : Point := (1 - s, 0)
  have hq : q ∈ cyl := ⟨⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩,
    ⟨le_rfl, by norm_num⟩⟩
  have hqd : dist ((1, 0) : Point) q ≤ s := by
    dsimp [q]
    rw [dist_prod_same_right, Real.dist_eq, show (1 : ℝ) - (1 - s) = s by ring,
      abs_of_nonneg hs.le]
  have hrayq : ray q = 1 - s := by simp [q]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (slope_lim (s := 1 - s) (by linarith))
    (1 / 32) (by norm_num)
  let n : ℕ := N + K
  have hsmall := hN n (by dsimp [n]; omega)
  rw [Real.dist_eq, sub_zero] at hsmall
  have hupper := hiter K (N + 1) s hs.le hsK
  rw [show N + 1 + K = n + 1 by dsimp [n]; omega] at hupper
  have hlower := osc_pair (n + 1) cyl_corner hq hqd
  have hn := norm_le_pi_norm
    (spatial cyl (iter (n + 1)) (1, 0) - spatial cyl (iter (n + 1)) q) 3
  change |spatial cyl (iter (n + 1)) (1, 0) 3 - spatial cyl (iter (n + 1)) q 3| ≤ _ at hn
  rw [spatial_pulse _ cyl_corner, spatial_pulse _ hq, hrayq,
    show ray (1, 0) = 1 by norm_num, slope_one] at hn
  have hb := (le_abs_self _).trans (hn.trans (hlower.trans hupper))
  have hc := neg_le_abs (slopePulse (1 - (1 - s)) (tag n (1 - s)) (mark n (1 - s)))
  linarith only [hb, hc, hsmall, hK']

lemma init_zero (n : ℕ) {s : ℝ} (hs : s ≤ 0) : profile n s = 0 := by
  funext i
  fin_cases i <;> simp [profile, tag_zero n hs, mark_zero n hs, shape_zero n hs]

lemma source_zero (p : Point) : source (p, 0) = 0 := by
  funext i
  fin_cases i <;> simp [source, numerator]

end MO515486

open MO515486

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515486.main) := by
  intro h
  apply no_modulus
  refine h 1 0 3 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    matrixB frame source (fun _ => 1) (proj 1) rightRow 0 0 (fun _ => 0) iter
    matrixB_smooth.contDiffOn frame_smooth.contDiffOn source_smooth.contDiffOn
    contDiff_const.contDiffOn contDiff_const.contDiffOn
    (fun n => (iter_smooth n).contDiffOn) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx n
    exact init_zero n (by rw [ray_apply]; linarith [hx.1])
  · intro t ht n
    constructor
    · rfl
    · change shape n (ray (t, 3)) + 0 = 0
      rw [shape_zero n (by rw [ray_apply]; linarith [ht.2]), add_zero]
  · rfl
  · simp
  · simp [source_zero, derivWithin_const]
  · simp [source_zero, derivWithin_const]
  · intro n p hp
    exact ⟨frame_bijective _, le_rfl, le_rfl, modes_stationary _, by simpa using mode_plus (p, iter n p),
      mode_minus _, iter_equation n hp⟩
  · intro n t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [boundary_left_plus]
      exact pow_ne_zero _ (den_pos n _).ne'
    · rw [boundary_right_minus]
      norm_num
    · rw [reflection, boundary_left_minus]
      simp
    · rw [reflection, boundary_right_plus, boundary_right_minus]
      norm_num
  · exact ⟨5, fun n p hp => iter_uniform n hp⟩
  · exact ⟨1 / 2, by norm_num, by norm_num, iter_contract⟩
