import OMAReductions.R_mo_14303_R1

open Set Filter Topology MeasureTheory

namespace OMA.P29Slab

noncomputable def Pf (d u : ℝ) : ℝ := u + d^2 / 2 * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋) * (u - ⌊u⌋ - 1)

noncomputable def Wf (d u : ℝ) : ℝ := 1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)

theorem key (v : ℝ) :
    (-1 : ℝ) ^ ⌊v⌋ * ((v - ⌊v⌋) * (v - ⌊v⌋ - 1)) =
      (2 * Int.fract (v / 2) - 1) * (1 - |2 * Int.fract (v / 2) - 1|) ∧
    (-1 : ℝ) ^ ⌊v⌋ * (v - ⌊v⌋ - 1 / 2) = 1 / 2 - |2 * Int.fract (v / 2) - 1| := by
  set k := ⌊v / 2⌋ with hk
  set r := Int.fract (v / 2) with hr
  have hv : v = 2 * (k : ℝ) + 2 * r := by
    have := Int.floor_add_fract (v / 2)
    rw [← hk, ← hr] at this
    linarith
  have r0 : 0 ≤ r := Int.fract_nonneg _
  have r1 : r < 1 := Int.fract_lt_one _
  rcases lt_or_ge r (1 / 2) with h | h
  · have hf : ⌊v⌋ = 2 * k := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hs : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [zpow_mul]; norm_num
    have ha : |2 * r - 1| = 1 - 2 * r := by
      rw [abs_of_neg (by linarith)]; ring
    rw [hf, hs, ha]
    push_cast
    constructor <;> rw [hv] <;> ring
  · have hf : ⌊v⌋ = 2 * k + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hs : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
    have ha : |2 * r - 1| = 2 * r - 1 := abs_of_nonneg (by linarith)
    rw [hf, hs, ha]
    push_cast
    constructor <;> rw [hv] <;> ring

theorem Pf_eq (d : ℝ) : Pf d = fun u => u + d^2 / 2 *
    ((fun x : ℝ => (2 * x - 1) * (1 - |2 * x - 1|)) ∘ Int.fract) (u / 2) := by
  funext u
  simp only [Pf, Function.comp]
  rw [← (key u).1]
  ring

theorem Wf_eq (d : ℝ) : Wf d = fun u => 1 / d + d *
    ((fun x : ℝ => 1 / 2 - |2 * x - 1|) ∘ Int.fract) (u / 2) := by
  funext u
  simp only [Wf, Function.comp]
  rw [← (key u).2]
  ring

theorem Pf_cont (d : ℝ) : Continuous (Pf d) := by
  rw [Pf_eq]
  have h : Continuous ((fun x : ℝ => (2 * x - 1) * (1 - |2 * x - 1|)) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)
  have h2 := h.comp (continuous_id.div_const 2)
  exact continuous_id.add (continuous_const.mul h2)

theorem Wf_cont (d : ℝ) : Continuous (Wf d) := by
  rw [Wf_eq]
  have h : Continuous ((fun x : ℝ => 1 / 2 - |2 * x - 1|) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)
  have h2 := h.comp (continuous_id.div_const 2)
  exact continuous_const.add (continuous_const.mul h2)

theorem floor_Pf {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (u : ℝ) : ⌊Pf d u⌋ = ⌊u⌋ := by
  rw [Int.floor_eq_iff]
  set f := u - ⌊u⌋ with hf
  have f0 : 0 ≤ f := by rw [hf]; linarith [Int.floor_le u]
  have f1 : f < 1 := by rw [hf]; linarith [Int.lt_floor_add_one u]
  have hP : Pf d u = ⌊u⌋ + f + d^2 / 2 * (-1 : ℝ) ^ ⌊u⌋ * f * (f - 1) := by
    simp only [Pf, hf]; ring
  have hd2 : d^2 < 1 := by nlinarith
  have hd3 : 0 < d^2 := by positivity
  rcases Int.even_or_odd ⌊u⌋ with he | ho
  · rw [hP, he.neg_one_zpow]
    have : 0 ≤ f * (1 - f) := mul_nonneg f0 (by linarith)
    constructor <;> nlinarith [mul_nonneg (mul_nonneg f0 (by linarith : (0:ℝ) ≤ 1 - f)) hd3.le]
  · rw [hP, ho.neg_one_zpow]
    have : 0 ≤ f * (1 - f) := mul_nonneg f0 (by linarith)
    constructor
    · nlinarith [mul_nonneg this hd3.le]
    · nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - f) (by nlinarith : (0:ℝ) < 1 - d^2 * f / 2)]

theorem eventually_floor {d θ n : ℝ} (h0 : 0 < d) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] t, ⌊θ + (s - n) / d⌋ = ⌊θ + (t - n) / d⌋ := by
  set k := ⌊θ + (t - n) / d⌋
  have hlt : θ + (t - n) / d < k + 1 := Int.lt_floor_add_one _
  have hle : (k : ℝ) ≤ θ + (t - n) / d := Int.floor_le _
  have hpos : t < t + d * (k + 1 - (θ + (t - n) / d)) := by
    have : 0 < d * (k + 1 - (θ + (t - n) / d)) := mul_pos h0 (by linarith)
    linarith
  filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
  rw [Int.floor_eq_iff]
  have e : θ + (s - n) / d = θ + (t - n) / d + (s - t) / d := by field_simp; ring
  have a1 : 0 < (s - t) / d := div_pos (by linarith [hs.1]) h0
  have a2 : (s - t) / d < k + 1 - (θ + (t - n) / d) := by
    rw [div_lt_iff₀ h0]; linarith [hs.2]
  constructor <;> linarith

theorem hu (d θ n t : ℝ) : HasDerivAt (fun s : ℝ => θ + (s - n) / d) (1 / d) t := by
  have := (((hasDerivAt_id t).sub_const n).div_const d).const_add θ
  simpa using this

theorem derivX {d θ n : ℝ} (h0 : 0 < d) (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ => n + Pf d (θ + (s - n) / d))
      (Wf d (θ + (t - n) / d)) (Ioi t) t := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ⌊θ + (t - n) / d⌋ = k := ⟨_, rfl⟩
  have h1 := (hu d θ n t).sub_const (k : ℝ)
  have h2 := h1.sub_const 1
  have h3 := (h1.mul h2).const_mul (d^2 / 2 * (-1 : ℝ) ^ k)
  have h4 := ((hu d θ n t).add h3).const_add n
  have e : 1 / d + d ^ 2 / 2 * (-1 : ℝ) ^ k * (1 / d * (θ + (t - n) / d - k - 1) +
      (θ + (t - n) / d - k) * (1 / d)) = Wf d (θ + (t - n) / d) := by
    rw [Wf, hk]
    field_simp
    ring
  rw [e] at h4
  have h5 : HasDerivAt (fun s : ℝ => n + ((θ + (s - n) / d) + d^2 / 2 * (-1 : ℝ) ^ k *
      (((θ + (s - n) / d) - k) * ((θ + (s - n) / d) - k - 1)))) (Wf d (θ + (t - n) / d)) t := h4
  apply h5.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [eventually_floor (θ := θ) (n := n) h0 t] with s hs
    rw [hk] at hs
    simp only [Pf, hs]
    ring
  · simp only [Pf, hk]
    ring

theorem derivV {d θ n : ℝ} (h0 : 0 < d) (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ => Wf d (θ + (s - n) / d))
      ((-1 : ℝ) ^ ⌊θ + (t - n) / d⌋) (Ioi t) t := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ⌊θ + (t - n) / d⌋ = k := ⟨_, rfl⟩
  have h1 := (((hu d θ n t).sub_const (k : ℝ)).sub_const (1 / 2)).const_mul (d * (-1 : ℝ) ^ k)
  have h2 := h1.const_add (1 / d)
  have e : d * (-1 : ℝ) ^ k * (1 / d) = (-1 : ℝ) ^ ⌊θ + (t - n) / d⌋ := by
    rw [hk]
    field_simp
  rw [e] at h2
  have h5 : HasDerivAt (fun s : ℝ => 1 / d + d * (-1 : ℝ) ^ k * ((θ + (s - n) / d) - k - 1 / 2))
      ((-1 : ℝ) ^ ⌊θ + (t - n) / d⌋) t := h2
  apply h5.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [eventually_floor (θ := θ) (n := n) h0 t] with s hs
    rw [hk] at hs
    simp only [Wf, hs]
  · simp only [Wf, hk]

end OMA.P29Slab

open OMA.P29Slab in
theorem OMA.solution : OMA.R_mo_14303_R1.H2 := by
  intro n d θ hd0 hd1
  have hX : Continuous (fun t : ℝ => (n : ℝ) + Pf d (θ + (t - n) / d)) :=
    continuous_const.add ((Pf_cont d).comp (by fun_prop))
  have hV : Continuous (fun t : ℝ => Wf d (θ + (t - n) / d)) :=
    (Wf_cont d).comp (by fun_prop)
  refine ⟨fun t => (n : ℝ) + Pf d (θ + (t - n) / d), fun t => Wf d (θ + (t - n) / d),
    hX, hV, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Pf]
  · show (n : ℝ) + Pf d (θ + ((n : ℝ) + 1 - n) / d) = n + Pf d (θ + 1 / d)
    ring_nf
  · simp [Wf]
  · show Wf d (θ + ((n : ℝ) + 1 - n) / d) = Wf d (θ + 1 / d)
    ring_nf
  intro a b ha hb hab
  constructor
  · exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hX.continuousOn
      (fun x _ => derivX hd0 x) (hV.intervalIntegrable a b)
  · apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hV.continuousOn
    · intro x hx
      have hfx : ⌊x⌋ = n := by
        rw [Int.floor_eq_iff]
        constructor <;> linarith [ha.1, hb.2, hx.1, hx.2]
      have hfX : ⌊(n : ℝ) + Pf d (θ + (x - n) / d)⌋ = n + ⌊θ + (x - n) / d⌋ := by
        rw [Int.floor_intCast_add, floor_Pf hd0 hd1]
      have he : (-1 : ℝ) ^ (⌊x⌋ + ⌊(n : ℝ) + Pf d (θ + (x - n) / d)⌋) =
          (-1 : ℝ) ^ ⌊θ + (x - n) / d⌋ := by
        rw [hfx, hfX, ← add_assoc, zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
        norm_num
      rw [he]
      exact derivV hd0 x
    · have hm : Measurable (fun t : ℝ => (-1 : ℝ) ^ (⌊t⌋ + ⌊(n : ℝ) + Pf d (θ + (t - n) / d)⌋)) :=
        (measurable_of_countable (fun k : ℤ => (-1 : ℝ) ^ k)).comp
          (Int.measurable_floor.add (Int.measurable_floor.comp hX.measurable))
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
        (ae_of_all _ (fun t => ?_))
      simp
