import OMAStatements.S_mo_381139
import Mathlib

open OMA.S_mo_381139

namespace OMA.P_mo_381139

open Topology Set Metric Filter

abbrev X := { p : ℝ × ℝ // p ≠ (0, 0) }

noncomputable def clamp (u : ℝ) : ℝ := max (-1) (min 1 u)

lemma clamp_ge_neg_one (u : ℝ) : -1 ≤ clamp u := le_max_left _ _

lemma clamp_le_one (u : ℝ) : clamp u ≤ 1 := max_le (by norm_num) (min_le_left _ _)

lemma clamp_eq_self {u : ℝ} (hu : |u| ≤ 1) : clamp u = u := by
  have ⟨h1, h2⟩ := abs_le.mp hu
  simp [clamp, min_eq_right h2, max_eq_right h1]

lemma continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

noncomputable def rad (m : ℤ) (u : ℝ) : ℝ := ((3 + clamp u) / 2) * (2 : ℝ) ^ m

lemma rad_pos (m : ℤ) (u : ℝ) : 0 < rad m u := by
  have h1 : 0 < (3 + clamp u) / 2 := by linarith [clamp_ge_neg_one u]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  exact mul_pos h1 h2

lemma rad_eq (m : ℤ) {u : ℝ} (hu : |u| ≤ 1) :
    rad m u = ((3 + u) / 2) * (2 : ℝ) ^ m := by
  simp [rad, clamp_eq_self hu]

lemma rad_neg_one (m : ℤ) : rad m (-1) = (2 : ℝ) ^ m := by
  rw [rad_eq m (by norm_num)]
  ring

lemma rad_one (m : ℤ) : rad m 1 = (2 : ℝ) ^ (m + 1) := by
  rw [rad_eq m (by norm_num), zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

lemma rad_mem_Ioo (m : ℤ) {u : ℝ} (hu : |u| < 1) :
    (2 : ℝ) ^ m < rad m u ∧ rad m u < (2 : ℝ) ^ (m + 1) := by
  have ⟨h1, h2⟩ := abs_lt.mp hu
  rw [rad_eq m (le_of_lt hu), zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  constructor <;> nlinarith

lemma rad_mem_Icc (m : ℤ) {u : ℝ} (hu : |u| ≤ 1) :
    (2 : ℝ) ^ m ≤ rad m u ∧ rad m u ≤ (2 : ℝ) ^ (m + 1) := by
  have ⟨h1, h2⟩ := abs_le.mp hu
  rw [rad_eq m hu, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  constructor <;> nlinarith

lemma continuous_rad (m : ℤ) : Continuous (rad m) :=
  (((continuous_const.add continuous_clamp).div_const 2).mul continuous_const)

def corner : Fin 4 → ℝ × ℝ
  | 0 => (1, -1)
  | 1 => (1, 1)
  | 2 => (-1, 1)
  | 3 => (-1, -1)

def side : Fin 4 → ℝ → ℝ × ℝ
  | 0, t => (1, t)
  | 1, t => (-t, 1)
  | 2, t => (-1, -t)
  | 3, t => (t, -1)

def sideAxis : Fin 4 → ℝ × ℝ → ℝ
  | 0, p => p.1
  | 1, p => p.2
  | 2, p => -p.1
  | 3, p => -p.2

def sideInv : Fin 4 → ℝ × ℝ → ℝ
  | 0, p => p.2
  | 1, p => -p.1
  | 2, p => -p.2
  | 3, p => p.1

lemma side_neg_one (s : Fin 4) : side s (-1) = corner s := by
  fin_cases s <;> simp [side, corner]

lemma side_one (s : Fin 4) : side s 1 = corner (s + 1) := by
  fin_cases s <;> simp [side, corner]

lemma sideAxis_scale_side (s : Fin 4) (r t : ℝ) :
    sideAxis s (r * (side s t).1, r * (side s t).2) = r := by
  fin_cases s <;> simp [sideAxis, side]

lemma sideInv_scale_side (s : Fin 4) (r t : ℝ) :
    sideInv s (r * (side s t).1, r * (side s t).2) = r * t := by
  fin_cases s <;> simp [sideInv, side]

lemma scale_corner_ne_zero (s : Fin 4) {r : ℝ} (hr : 0 < r) :
    (r * (corner s).1, r * (corner s).2) ≠ (0, 0) := by
  fin_cases s <;> intro h <;> simp [corner] at h <;> linarith

lemma scale_side_ne_zero (s : Fin 4) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (r * (side s t).1, r * (side s t).2) ≠ (0, 0) := by
  fin_cases s <;> intro h <;> simp [side] at h <;> linarith

lemma continuous_side (s : Fin 4) : Continuous (side s) := by
  fin_cases s
  · exact continuous_const.prodMk continuous_id
  · exact continuous_id.neg.prodMk continuous_const
  · exact continuous_const.prodMk continuous_id.neg
  · exact continuous_id.prodMk continuous_const

lemma continuous_sideAxis (s : Fin 4) : Continuous (sideAxis s) := by
  fin_cases s
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_fst.neg
  · exact continuous_snd.neg

lemma continuous_sideInv (s : Fin 4) : Continuous (sideInv s) := by
  fin_cases s
  · exact continuous_snd
  · exact continuous_fst.neg
  · exact continuous_snd.neg
  · exact continuous_fst

noncomputable def normInf (p : X) : ℝ := max |p.1.1| |p.1.2|

lemma normInf_pos (p : X) : 0 < normInf p := by
  rcases p with ⟨⟨x, y⟩, h⟩
  simp only [normInf, lt_max_iff, abs_pos]
  by_contra hc
  push Not at hc
  exact h (Prod.ext hc.1 hc.2)

lemma continuous_normInf : Continuous normInf :=
  (continuous_abs.comp (continuous_fst.comp continuous_subtype_val)).max
    (continuous_abs.comp (continuous_snd.comp continuous_subtype_val))

lemma normInf_scale_corner (s : Fin 4) {r : ℝ} (hr : 0 < r) :
    normInf ⟨(r * (corner s).1, r * (corner s).2), scale_corner_ne_zero s hr⟩ = r := by
  fin_cases s <;> simp [normInf, corner, abs_of_pos hr]

lemma normInf_scale_side (s : Fin 4) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : |t| ≤ 1) :
    normInf ⟨(r * (side s t).1, r * (side s t).2), scale_side_ne_zero s hr t⟩ = r := by
  have hrt : r * |t| ≤ r := by nlinarith
  fin_cases s <;> simp [normInf, side, abs_of_pos hr, hrt]

lemma exists_zpow_le_lt {r : ℝ} (hr : 0 < r) :
    ∃ m : ℤ, (2 : ℝ) ^ m ≤ r ∧ r < (2 : ℝ) ^ (m + 1) := by
  refine ⟨⌊Real.logb 2 r⌋, ?_, ?_⟩
  · have h1 : ((⌊Real.logb 2 r⌋ : ℤ) : ℝ) ≤ Real.logb 2 r := Int.floor_le _
    calc (2 : ℝ) ^ (⌊Real.logb 2 r⌋ : ℤ)
        = (2 : ℝ) ^ ((⌊Real.logb 2 r⌋ : ℤ) : ℝ) := (Real.rpow_intCast 2 _).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 r :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = r := Real.rpow_logb (by norm_num) (by norm_num) hr
  · have h2 : Real.logb 2 r < ((⌊Real.logb 2 r⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    calc r = (2 : ℝ) ^ Real.logb 2 r := (Real.rpow_logb (by norm_num) (by norm_num) hr).symm
      _ < (2 : ℝ) ^ (((⌊Real.logb 2 r⌋ : ℤ) : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
      _ = (2 : ℝ) ^ ((⌊Real.logb 2 r⌋ + 1 : ℤ) : ℝ) := by push_cast; rfl
      _ = (2 : ℝ) ^ (⌊Real.logb 2 r⌋ + 1 : ℤ) := Real.rpow_intCast 2 _

lemma mem_ball_fin0 (x : Fin 0 → ℝ) : x ∈ Metric.ball (0 : Fin 0 → ℝ) 1 := by
  rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one]
  intro i
  exact Fin.elim0 i

lemma mem_sphere_fin0 (x : Fin 0 → ℝ) : x ∉ Metric.sphere (0 : Fin 0 → ℝ) 1 := by
  rw [Metric.mem_sphere]
  have h : x = 0 := Subsingleton.elim x 0
  simp [h]

lemma mem_ball_fin1 {x : Fin 1 → ℝ} : x ∈ Metric.ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one, Fin.forall_fin_one]
  simp [Real.dist_eq]

lemma mem_closedBall_fin1 {x : Fin 1 → ℝ} :
    x ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one, Fin.forall_fin_one]
  simp [Real.dist_eq]

lemma mem_sphere_fin1 {x : Fin 1 → ℝ} :
    x ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 ↔ x 0 = -1 ∨ x 0 = 1 := by
  have hnot : (1 : ℝ) ≤ dist x 0 ↔ ¬ dist x 0 < 1 := not_lt.symm
  rw [Metric.mem_sphere, le_antisymm_iff, ← Metric.mem_closedBall, mem_closedBall_fin1,
    hnot, ← Metric.mem_ball, mem_ball_fin1]
  constructor
  · intro ⟨h1, h2⟩
    have heq : |x 0| = 1 := le_antisymm h1 (not_lt.mp h2)
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with h | h
    · right; exact h
    · left; exact h
  · rintro (h | h) <;> simp [h]

lemma mem_ball_fin2 {x : Fin 2 → ℝ} :
    x ∈ Metric.ball (0 : Fin 2 → ℝ) 1 ↔ |x 0| < 1 ∧ |x 1| < 1 := by
  rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one, Fin.forall_fin_two]
  simp [Real.dist_eq]

lemma mem_closedBall_fin2 {x : Fin 2 → ℝ} :
    x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one, Fin.forall_fin_two]
  simp [Real.dist_eq]

lemma mem_sphere_fin2 {x : Fin 2 → ℝ} :
    x ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 ↔
      (|x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧ (x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1) := by
  have hnot : (1 : ℝ) ≤ dist x 0 ↔ ¬ dist x 0 < 1 := not_lt.symm
  rw [Metric.mem_sphere, le_antisymm_iff, ← Metric.mem_closedBall, mem_closedBall_fin2,
    hnot, ← Metric.mem_ball, mem_ball_fin2]
  constructor
  · intro ⟨⟨h0, h1⟩, hnot⟩
    refine ⟨⟨h0, h1⟩, ?_⟩
    by_cases h0lt : |x 0| < 1
    · have h1ge : 1 ≤ |x 1| := by
        by_contra hc
        exact hnot ⟨h0lt, not_le.mp hc⟩
      have heq : |x 1| = 1 := le_antisymm h1 h1ge
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp heq with h | h
      · right; right; right; exact h
      · right; right; left; exact h
    · have heq : |x 0| = 1 := le_antisymm h0 (not_lt.mp h0lt)
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp heq with h | h
      · right; left; exact h
      · left; exact h
  · rintro ⟨⟨h0, h1⟩, h | h | h | h⟩ <;> refine ⟨⟨h0, h1⟩, ?_⟩ <;> intro ⟨a, b⟩ <;> simp [h] at a b

-- Cell definitions for X

abbrev cellIdx : ℕ → Type
  | 0 => ℤ × Fin 4
  | 1 => Bool × ℤ × Fin 4
  | 2 => ℤ × Fin 4
  | _ + 3 => PEmpty

noncomputable def map0 (i : ℤ × Fin 4) : PartialEquiv (Fin 0 → ℝ) X where
  toFun _ := ⟨((2 : ℝ) ^ i.1 * (corner i.2).1, (2 : ℝ) ^ i.1 * (corner i.2).2),
    scale_corner_ne_zero i.2 (zpow_pos (by norm_num) i.1)⟩
  invFun _ := 0
  source := Metric.ball 0 1
  target := { ⟨((2 : ℝ) ^ i.1 * (corner i.2).1, (2 : ℝ) ^ i.1 * (corner i.2).2),
    scale_corner_ne_zero i.2 (zpow_pos (by norm_num) i.1)⟩ }
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_fin0 0
  left_inv' x _ := Subsingleton.elim 0 x
  right_inv' _ hy := hy.symm

noncomputable def map1Rad (m : ℤ) (s : Fin 4) : PartialEquiv (Fin 1 → ℝ) X where
  toFun x := ⟨(rad m (x 0) * (corner s).1, rad m (x 0) * (corner s).2),
    scale_corner_ne_zero s (rad_pos m (x 0))⟩
  invFun p := fun _ => 2 * (|p.1.1| / (2 : ℝ) ^ m) - 3
  source := Metric.ball 0 1
  target := { p : X | ∃ u : ℝ, |u| < 1 ∧ p.1 = (rad m u * (corner s).1, rad m u * (corner s).2) }
  map_source' x hx := ⟨x 0, mem_ball_fin1.mp hx, rfl⟩
  map_target' p hp := by
    rcases hp with ⟨u, hu, hp⟩
    rw [mem_ball_fin1]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
    have hc : |(corner s).1| = 1 := by fin_cases s <;> norm_num [corner]
    have h1 : |p.1.1| = rad m u := by
      rw [hp, abs_mul, abs_of_pos (rad_pos m u), hc, mul_one]
    have h2 : 2 * (rad m u / (2 : ℝ) ^ m) - 3 = u := by
      rw [rad_eq m (le_of_lt hu)]
      field_simp [ne_of_gt hpos]
      ring
    simpa [h1, h2] using hu
  left_inv' x hx := by
    ext j
    fin_cases j
    change 2 * (|rad m (x 0) * (corner s).1| / (2 : ℝ) ^ m) - 3 = x 0
    have hu : |x 0| < 1 := mem_ball_fin1.mp hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
    have hc : |(corner s).1| = 1 := by fin_cases s <;> norm_num [corner]
    have h1 : |rad m (x 0) * (corner s).1| = rad m (x 0) := by
      rw [abs_mul, abs_of_pos (rad_pos m (x 0)), hc, mul_one]
    rw [h1, rad_eq m (le_of_lt hu)]
    field_simp [ne_of_gt hpos]
    ring
  right_inv' p hp := by
    rcases hp with ⟨u, hu, hp⟩
    apply Subtype.ext
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
    have hc : |(corner s).1| = 1 := by fin_cases s <;> norm_num [corner]
    have h1 : |p.1.1| = rad m u := by
      rw [hp, abs_mul, abs_of_pos (rad_pos m u), hc, mul_one]
    have h2 : 2 * (rad m u / (2 : ℝ) ^ m) - 3 = u := by
      rw [rad_eq m (le_of_lt hu)]
      field_simp [ne_of_gt hpos]
      ring
    change (rad m (2 * (|p.1.1| / (2 : ℝ) ^ m) - 3) * (corner s).1,
      rad m (2 * (|p.1.1| / (2 : ℝ) ^ m) - 3) * (corner s).2) = p.1
    rw [h1, h2]
    exact hp.symm

noncomputable def map1Tan (m : ℤ) (s : Fin 4) : PartialEquiv (Fin 1 → ℝ) X where
  toFun x := ⟨((2 : ℝ) ^ m * (side s (x 0)).1, (2 : ℝ) ^ m * (side s (x 0)).2),
    scale_side_ne_zero s (zpow_pos (by norm_num) m) (x 0)⟩
  invFun p := fun _ => sideInv s p.1 / (2 : ℝ) ^ m
  source := Metric.ball 0 1
  target := { p : X | ∃ t : ℝ, |t| < 1 ∧ p.1 = ((2 : ℝ) ^ m * (side s t).1, (2 : ℝ) ^ m * (side s t).2) }
  map_source' x hx := ⟨x 0, mem_ball_fin1.mp hx, rfl⟩
  map_target' p hp := by
    rcases hp with ⟨t, ht, hp⟩
    rw [mem_ball_fin1]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
    have h1 : sideInv s p.1 = (2 : ℝ) ^ m * t := by
      rw [hp, sideInv_scale_side]
    have h2 : ((2 : ℝ) ^ m * t) / (2 : ℝ) ^ m = t := by field_simp [ne_of_gt hpos]
    simpa [h1, h2] using ht
  left_inv' x hx := by
    ext j
    fin_cases j
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
    change sideInv s ((2 : ℝ) ^ m * (side s (x 0)).1, (2 : ℝ) ^ m * (side s (x 0)).2) / (2 : ℝ) ^ m = x 0
    rw [sideInv_scale_side]
    field_simp [ne_of_gt hpos]
  right_inv' p hp := by
    rcases hp with ⟨t, _, hp⟩
    apply Subtype.ext
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
    have h1 : sideInv s p.1 = (2 : ℝ) ^ m * t := by
      rw [hp, sideInv_scale_side]
    have h2 : ((2 : ℝ) ^ m * t) / (2 : ℝ) ^ m = t := by field_simp [ne_of_gt hpos]
    change ((2 : ℝ) ^ m * (side s (sideInv s p.1 / (2 : ℝ) ^ m)).1,
      (2 : ℝ) ^ m * (side s (sideInv s p.1 / (2 : ℝ) ^ m)).2) = p.1
    rw [h1, h2]
    exact hp.symm

noncomputable def map2 (i : ℤ × Fin 4) : PartialEquiv (Fin 2 → ℝ) X where
  toFun x := ⟨(rad i.1 (x 0) * (side i.2 (x 1)).1, rad i.1 (x 0) * (side i.2 (x 1)).2),
    scale_side_ne_zero i.2 (rad_pos i.1 (x 0)) (x 1)⟩
  invFun p := ![2 * (sideAxis i.2 p.1 / (2 : ℝ) ^ i.1) - 3, sideInv i.2 p.1 / sideAxis i.2 p.1]
  source := Metric.ball 0 1
  target := { p : X | ∃ u v : ℝ, |u| < 1 ∧ |v| < 1 ∧
    p.1 = (rad i.1 u * (side i.2 v).1, rad i.1 u * (side i.2 v).2) }
  map_source' x hx := by
    have ⟨h0, h1⟩ := mem_ball_fin2.mp hx
    exact ⟨x 0, x 1, h0, h1, rfl⟩
  map_target' p hp := by
    rcases hp with ⟨u, v, hu, hv, hp⟩
    rw [mem_ball_fin2]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ i.1 := zpow_pos (by norm_num) i.1
    have hr : 0 < rad i.1 u := rad_pos i.1 u
    have ha : sideAxis i.2 p.1 = rad i.1 u := by rw [hp, sideAxis_scale_side]
    have hi : sideInv i.2 p.1 = rad i.1 u * v := by rw [hp, sideInv_scale_side]
    have h0 : 2 * (rad i.1 u / (2 : ℝ) ^ i.1) - 3 = u := by
      rw [rad_eq i.1 (le_of_lt hu)]
      field_simp [ne_of_gt hpos]
      ring
    have h1 : (rad i.1 u * v) / rad i.1 u = v := by field_simp [ne_of_gt hr]
    simp [ha, hi, h0, h1, hu, hv]
  left_inv' x hx := by
    have ⟨h0, _⟩ := mem_ball_fin2.mp hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ i.1 := zpow_pos (by norm_num) i.1
    have hr : 0 < rad i.1 (x 0) := rad_pos i.1 (x 0)
    ext j
    fin_cases j
    · change 2 * (sideAxis i.2 (rad i.1 (x 0) * (side i.2 (x 1)).1,
        rad i.1 (x 0) * (side i.2 (x 1)).2) / (2 : ℝ) ^ i.1) - 3 = x 0
      rw [sideAxis_scale_side, rad_eq i.1 (le_of_lt h0)]
      field_simp [ne_of_gt hpos]
      ring
    · change sideInv i.2 (rad i.1 (x 0) * (side i.2 (x 1)).1,
        rad i.1 (x 0) * (side i.2 (x 1)).2) /
        sideAxis i.2 (rad i.1 (x 0) * (side i.2 (x 1)).1,
        rad i.1 (x 0) * (side i.2 (x 1)).2) = x 1
      rw [sideInv_scale_side, sideAxis_scale_side]
      field_simp [ne_of_gt hr]
  right_inv' p hp := by
    rcases hp with ⟨u, v, hu, _, hp⟩
    apply Subtype.ext
    have hpos : (0 : ℝ) < (2 : ℝ) ^ i.1 := zpow_pos (by norm_num) i.1
    have hr : 0 < rad i.1 u := rad_pos i.1 u
    have ha : sideAxis i.2 p.1 = rad i.1 u := by rw [hp, sideAxis_scale_side]
    have hi : sideInv i.2 p.1 = rad i.1 u * v := by rw [hp, sideInv_scale_side]
    have h0 : 2 * (rad i.1 u / (2 : ℝ) ^ i.1) - 3 = u := by
      rw [rad_eq i.1 (le_of_lt hu)]
      field_simp [ne_of_gt hpos]
      ring
    have h1 : (rad i.1 u * v) / rad i.1 u = v := by field_simp [ne_of_gt hr]
    change (rad i.1 (![2 * (sideAxis i.2 p.1 / (2 : ℝ) ^ i.1) - 3, sideInv i.2 p.1 / sideAxis i.2 p.1] 0) *
      (side i.2 (![2 * (sideAxis i.2 p.1 / (2 : ℝ) ^ i.1) - 3, sideInv i.2 p.1 / sideAxis i.2 p.1] 1)).1,
      rad i.1 (![2 * (sideAxis i.2 p.1 / (2 : ℝ) ^ i.1) - 3, sideInv i.2 p.1 / sideAxis i.2 p.1] 0) *
      (side i.2 (![2 * (sideAxis i.2 p.1 / (2 : ℝ) ^ i.1) - 3, sideInv i.2 p.1 / sideAxis i.2 p.1] 1)).2) = p.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ha, hi, h0, h1]
    exact hp.symm

noncomputable def cellMap : (n : ℕ) → cellIdx n → PartialEquiv (Fin n → ℝ) X
  | 0, i => map0 i
  | 1, (false, m, s) => map1Rad m s
  | 1, (true, m, s) => map1Tan m s
  | 2, i => map2 i
  | _ + 3, i => PEmpty.elim i

lemma cellMap_source_eq (n : ℕ) (i : cellIdx n) : (cellMap n i).source = Metric.ball 0 1 := by
  match n, i with
  | 0, _ => rfl
  | 1, (false, _, _) => rfl
  | 1, (true, _, _) => rfl
  | 2, _ => rfl
  | _ + 3, i => exact PEmpty.elim i

lemma cellMap_continuousOn (n : ℕ) (i : cellIdx n) :
    ContinuousOn (cellMap n i) (Metric.closedBall 0 1) := by
  apply Continuous.continuousOn
  match n, i with
  | 0, _ => exact continuous_const
  | 1, (false, m, s) =>
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_rad m).comp (continuous_apply 0)).mul continuous_const).prodMk
      (((continuous_rad m).comp (continuous_apply 0)).mul continuous_const)
  | 1, (true, m, s) =>
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul (continuous_fst.comp ((continuous_side s).comp (continuous_apply 0)))).prodMk
      (continuous_const.mul (continuous_snd.comp ((continuous_side s).comp (continuous_apply 0))))
  | 2, (m, s) =>
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_rad m).comp (continuous_apply 0)).mul
      (continuous_fst.comp ((continuous_side s).comp (continuous_apply 1)))).prodMk
      (((continuous_rad m).comp (continuous_apply 0)).mul
      (continuous_snd.comp ((continuous_side s).comp (continuous_apply 1))))
  | _ + 3, i => exact PEmpty.elim i

lemma cellMap_continuousOn_symm (n : ℕ) (i : cellIdx n) :
    ContinuousOn (cellMap n i).symm (cellMap n i).target := by
  match n, i with
  | 0, _ => exact continuous_const.continuousOn
  | 1, (false, m, s) =>
    apply Continuous.continuousOn
    refine continuous_pi fun _ => ?_
    exact (continuous_const.mul
      ((continuous_abs.comp (continuous_fst.comp continuous_subtype_val)).div_const _)).sub continuous_const
  | 1, (true, m, s) =>
    apply Continuous.continuousOn
    refine continuous_pi fun _ => ?_
    exact ((continuous_sideInv s).comp continuous_subtype_val).div_const _
  | 2, (m, s) =>
    rw [continuousOn_pi]
    intro j
    fin_cases j
    · apply Continuous.continuousOn
      exact (continuous_const.mul
        (((continuous_sideAxis s).comp continuous_subtype_val).div_const _)).sub continuous_const
    · refine ContinuousOn.div ((continuous_sideInv s).comp continuous_subtype_val).continuousOn
        ((continuous_sideAxis s).comp continuous_subtype_val).continuousOn ?_
      intro p hp
      rcases hp with ⟨u, v, _, _, hp⟩
      change sideAxis s p.1 ≠ 0
      rw [hp, sideAxis_scale_side]
      exact ne_of_gt (rad_pos m u)
  | _ + 3, i => exact PEmpty.elim i

-- Classification of open cells for pairwise disjointness

lemma openCell_spec (p : X) :
    (∀ m s, p ∈ cellMap 0 (m, s) '' Metric.ball 0 1 ↔
      |p.1.1| = |p.1.2| ∧ normInf p = (2 : ℝ) ^ m ∧ p.1 = ((2 : ℝ) ^ m * (corner s).1, (2 : ℝ) ^ m * (corner s).2)) ∧
    (∀ m s, p ∈ cellMap 1 (false, m, s) '' Metric.ball 0 1 ↔
      ∃ u, |u| < 1 ∧ p.1 = (rad m u * (corner s).1, rad m u * (corner s).2)) ∧
    (∀ m s, p ∈ cellMap 1 (true, m, s) '' Metric.ball 0 1 ↔
      ∃ t, |t| < 1 ∧ p.1 = ((2 : ℝ) ^ m * (side s t).1, (2 : ℝ) ^ m * (side s t).2)) ∧
    (∀ m s, p ∈ cellMap 2 (m, s) '' Metric.ball 0 1 ↔
      ∃ u v, |u| < 1 ∧ |v| < 1 ∧ p.1 = (rad m u * (side s v).1, rad m u * (side s v).2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m s
    constructor
    · rintro ⟨x, _, rfl⟩
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
      refine ⟨?_, ?_, rfl⟩
      · fin_cases s <;> simp [cellMap, map0, corner, abs_of_pos hpos]
      · exact normInf_scale_corner s hpos
    · rintro ⟨_, _, hp⟩
      exact ⟨0, mem_ball_fin0 0, Subtype.ext hp.symm⟩
  · intro m s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x 0, mem_ball_fin1.mp hx, rfl⟩
    · rintro ⟨u, hu, hp⟩
      exact ⟨fun _ => u, mem_ball_fin1.mpr hu, Subtype.ext hp.symm⟩
  · intro m s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x 0, mem_ball_fin1.mp hx, rfl⟩
    · rintro ⟨t, ht, hp⟩
      exact ⟨fun _ => t, mem_ball_fin1.mpr ht, Subtype.ext hp.symm⟩
  · intro m s
    constructor
    · rintro ⟨x, hx, rfl⟩
      have ⟨h0, h1⟩ := mem_ball_fin2.mp hx
      exact ⟨x 0, x 1, h0, h1, rfl⟩
    · rintro ⟨u, v, hu, hv, hp⟩
      exact ⟨![u, v], mem_ball_fin2.mpr ⟨hu, hv⟩, Subtype.ext hp.symm⟩

lemma abs_eq_of_scale_corner (s : Fin 4) {r : ℝ} (hr : 0 < r) :
    |r * (corner s).1| = |r * (corner s).2| := by
  fin_cases s <;> simp [corner, abs_of_pos hr]

lemma abs_ne_of_scale_side (s : Fin 4) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : |t| < 1) :
    |r * (side s t).1| ≠ |r * (side s t).2| := by
  have hlt : r * |t| < r := by nlinarith
  fin_cases s <;> simp [side, abs_of_pos hr] <;> linarith

lemma zpow_eq_iff_eq {m₁ m₂ : ℤ} (h : (2 : ℝ) ^ m₁ = (2 : ℝ) ^ m₂) : m₁ = m₂ := by
  have h1 : (2 : ℝ) ^ (m₁ : ℝ) = (2 : ℝ) ^ (m₂ : ℝ) := by simpa [Real.rpow_intCast] using h
  have h2 : (m₁ : ℝ) = (m₂ : ℝ) := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp h1
  exact Int.cast_injective h2

lemma zpow_Ioo_disjoint {m₁ m₂ : ℤ} {r : ℝ}
    (h1 : (2 : ℝ) ^ m₁ < r ∧ r < (2 : ℝ) ^ (m₁ + 1))
    (h2 : (2 : ℝ) ^ m₂ < r ∧ r < (2 : ℝ) ^ (m₂ + 1)) : m₁ = m₂ := by
  have hlt1 : (2 : ℝ) ^ m₁ < (2 : ℝ) ^ (m₂ + 1) := lt_trans h1.1 h2.2
  have hlt2 : (2 : ℝ) ^ m₂ < (2 : ℝ) ^ (m₁ + 1) := lt_trans h2.1 h1.2
  have hm1 : m₁ < m₂ + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt1
  have hm2 : m₂ < m₁ + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt2
  omega

lemma zpow_ne_Ioo {m₁ m₂ : ℤ} (h : (2 : ℝ) ^ m₁ < (2 : ℝ) ^ m₂ ∧ (2 : ℝ) ^ m₂ < (2 : ℝ) ^ (m₁ + 1)) :
    False := by
  have hm1 : m₁ < m₂ := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h.1
  have hm2 : m₂ < m₁ + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h.2
  omega

lemma corner_eq_of_scale_eq {s₁ s₂ : Fin 4} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : (r₁ * (corner s₁).1, r₁ * (corner s₁).2) = (r₂ * (corner s₂).1, r₂ * (corner s₂).2)) :
    s₁ = s₂ := by
  fin_cases s₁ <;> fin_cases s₂ <;> simp [corner] at h <;> first | rfl | linarith

lemma side_eq_of_scale_eq {s₁ s₂ : Fin 4} {r₁ r₂ t₁ t₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ht₁ : |t₁| < 1) (ht₂ : |t₂| < 1)
    (h : (r₁ * (side s₁ t₁).1, r₁ * (side s₁ t₁).2) = (r₂ * (side s₂ t₂).1, r₂ * (side s₂ t₂).2)) :
    s₁ = s₂ := by
  have ⟨a1, b1⟩ := abs_lt.mp ht₁
  have ⟨a2, b2⟩ := abs_lt.mp ht₂
  fin_cases s₁ <;> fin_cases s₂ <;> simp [side] at h <;> first | rfl | nlinarith

lemma cellMap_pairwiseDisjoint :
    (univ : Set (Σ n, cellIdx n)).PairwiseDisjoint
      (fun ni => cellMap ni.1 ni.2 '' Metric.ball 0 1) := by
  intro a _ b _ hab
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro p hpa hpb
  rcases a with ⟨na, ia⟩
  rcases b with ⟨nb, ib⟩
  have hspec := openCell_spec p
  match na, ia, nb, ib with
  | 0, (m1, s1), 0, (m2, s2) =>
    have ⟨_, hn1, hp1⟩ := (hspec.1 m1 s1).mp hpa
    have ⟨_, hn2, hp2⟩ := (hspec.1 m2 s2).mp hpb
    have hm : m1 = m2 := zpow_eq_iff_eq (hn1.symm.trans hn2)
    have hs : s1 = s2 := corner_eq_of_scale_eq (zpow_pos (by norm_num) m1)
      (zpow_pos (by norm_num) m2) (hp1.symm.trans hp2)
    exact hab (by subst hm; subst hs; rfl)
  | 0, (m1, s1), 1, (false, m2, s2) =>
    have ⟨_, hn1, _⟩ := (hspec.1 m1 s1).mp hpa
    obtain ⟨u, hu, hp2⟩ := (hspec.2.1 m2 s2).mp hpb
    have hn2 : normInf p = rad m2 u := by
      have hpeq : p = ⟨(rad m2 u * (corner s2).1, rad m2 u * (corner s2).2),
        scale_corner_ne_zero s2 (rad_pos m2 u)⟩ := Subtype.ext hp2
      rw [hpeq, normInf_scale_corner s2 (rad_pos m2 u)]
    have hioo := rad_mem_Ioo m2 hu
    rw [← hn2, hn1] at hioo
    exact zpow_ne_Ioo hioo
  | 0, (m1, s1), 1, (true, m2, s2) =>
    have ⟨heq, _, _⟩ := (hspec.1 m1 s1).mp hpa
    obtain ⟨t, ht, hp2⟩ := (hspec.2.2.1 m2 s2).mp hpb
    have hne := abs_ne_of_scale_side s2 (zpow_pos (by norm_num : (0 : ℝ) < 2) m2) ht
    rw [hp2] at heq
    exact hne heq
  | 0, (m1, s1), 2, (m2, s2) =>
    have ⟨heq, _, _⟩ := (hspec.1 m1 s1).mp hpa
    obtain ⟨u, v, _, hv, hp2⟩ := (hspec.2.2.2 m2 s2).mp hpb
    have hne := abs_ne_of_scale_side s2 (rad_pos m2 u) hv
    rw [hp2] at heq
    exact hne heq
  | 1, (false, m1, s1), 0, (m2, s2) =>
    obtain ⟨u, hu, hp1⟩ := (hspec.2.1 m1 s1).mp hpa
    have ⟨_, hn2, _⟩ := (hspec.1 m2 s2).mp hpb
    have hn1 : normInf p = rad m1 u := by
      have hpeq : p = ⟨(rad m1 u * (corner s1).1, rad m1 u * (corner s1).2),
        scale_corner_ne_zero s1 (rad_pos m1 u)⟩ := Subtype.ext hp1
      rw [hpeq, normInf_scale_corner s1 (rad_pos m1 u)]
    have hioo := rad_mem_Ioo m1 hu
    rw [← hn1, hn2] at hioo
    exact zpow_ne_Ioo hioo
  | 1, (false, m1, s1), 1, (false, m2, s2) =>
    obtain ⟨u1, hu1, hp1⟩ := (hspec.2.1 m1 s1).mp hpa
    obtain ⟨u2, hu2, hp2⟩ := (hspec.2.1 m2 s2).mp hpb
    have hn1 : normInf p = rad m1 u1 := by
      have hpeq : p = ⟨(rad m1 u1 * (corner s1).1, rad m1 u1 * (corner s1).2),
        scale_corner_ne_zero s1 (rad_pos m1 u1)⟩ := Subtype.ext hp1
      rw [hpeq, normInf_scale_corner s1 (rad_pos m1 u1)]
    have hn2 : normInf p = rad m2 u2 := by
      have hpeq : p = ⟨(rad m2 u2 * (corner s2).1, rad m2 u2 * (corner s2).2),
        scale_corner_ne_zero s2 (rad_pos m2 u2)⟩ := Subtype.ext hp2
      rw [hpeq, normInf_scale_corner s2 (rad_pos m2 u2)]
    have hm : m1 = m2 := zpow_Ioo_disjoint (hn1 ▸ rad_mem_Ioo m1 hu1) (hn2 ▸ rad_mem_Ioo m2 hu2)
    have hs : s1 = s2 := corner_eq_of_scale_eq (rad_pos m1 u1) (rad_pos m2 u2) (hp1.symm.trans hp2)
    exact hab (by subst hm; subst hs; rfl)
  | 1, (false, m1, s1), 1, (true, m2, s2) =>
    obtain ⟨u, _, hp1⟩ := (hspec.2.1 m1 s1).mp hpa
    obtain ⟨t, ht, hp2⟩ := (hspec.2.2.1 m2 s2).mp hpb
    have heq := abs_eq_of_scale_corner s1 (rad_pos m1 u)
    have hne := abs_ne_of_scale_side s2 (zpow_pos (by norm_num : (0 : ℝ) < 2) m2) ht
    have ⟨h1, h2⟩ := Prod.mk.inj (hp1.symm.trans hp2)
    rw [h1, h2] at heq
    exact hne heq
  | 1, (false, m1, s1), 2, (m2, s2) =>
    obtain ⟨u1, _, hp1⟩ := (hspec.2.1 m1 s1).mp hpa
    obtain ⟨u2, v2, _, hv2, hp2⟩ := (hspec.2.2.2 m2 s2).mp hpb
    have heq := abs_eq_of_scale_corner s1 (rad_pos m1 u1)
    have hne := abs_ne_of_scale_side s2 (rad_pos m2 u2) hv2
    have ⟨h1, h2⟩ := Prod.mk.inj (hp1.symm.trans hp2)
    rw [h1, h2] at heq
    exact hne heq
  | 1, (true, m1, s1), 0, (m2, s2) =>
    obtain ⟨t, ht, hp1⟩ := (hspec.2.2.1 m1 s1).mp hpa
    have ⟨heq, _, _⟩ := (hspec.1 m2 s2).mp hpb
    have hne := abs_ne_of_scale_side s1 (zpow_pos (by norm_num : (0 : ℝ) < 2) m1) ht
    rw [hp1] at heq
    exact hne heq
  | 1, (true, m1, s1), 1, (false, m2, s2) =>
    obtain ⟨t, ht, hp1⟩ := (hspec.2.2.1 m1 s1).mp hpa
    obtain ⟨u, _, hp2⟩ := (hspec.2.1 m2 s2).mp hpb
    have heq := abs_eq_of_scale_corner s2 (rad_pos m2 u)
    have hne := abs_ne_of_scale_side s1 (zpow_pos (by norm_num : (0 : ℝ) < 2) m1) ht
    have ⟨h1, h2⟩ := Prod.mk.inj (hp2.symm.trans hp1)
    rw [h1, h2] at heq
    exact hne heq
  | 1, (true, m1, s1), 1, (true, m2, s2) =>
    obtain ⟨t1, ht1, hp1⟩ := (hspec.2.2.1 m1 s1).mp hpa
    obtain ⟨t2, ht2, hp2⟩ := (hspec.2.2.1 m2 s2).mp hpb
    have hn1 : normInf p = (2 : ℝ) ^ m1 := by
      have hpeq : p = ⟨((2 : ℝ) ^ m1 * (side s1 t1).1, (2 : ℝ) ^ m1 * (side s1 t1).2),
        scale_side_ne_zero s1 (zpow_pos (by norm_num) m1) t1⟩ := Subtype.ext hp1
      rw [hpeq, normInf_scale_side s1 (zpow_pos (by norm_num) m1) (le_of_lt ht1)]
    have hn2 : normInf p = (2 : ℝ) ^ m2 := by
      have hpeq : p = ⟨((2 : ℝ) ^ m2 * (side s2 t2).1, (2 : ℝ) ^ m2 * (side s2 t2).2),
        scale_side_ne_zero s2 (zpow_pos (by norm_num) m2) t2⟩ := Subtype.ext hp2
      rw [hpeq, normInf_scale_side s2 (zpow_pos (by norm_num) m2) (le_of_lt ht2)]
    have hm : m1 = m2 := zpow_eq_iff_eq (hn1.symm.trans hn2)
    have hs : s1 = s2 := side_eq_of_scale_eq (zpow_pos (by norm_num) m1)
      (zpow_pos (by norm_num) m2) ht1 ht2 (hp1.symm.trans hp2)
    exact hab (by subst hm; subst hs; rfl)
  | 1, (true, m1, s1), 2, (m2, s2) =>
    obtain ⟨t1, ht1, hp1⟩ := (hspec.2.2.1 m1 s1).mp hpa
    obtain ⟨u2, v2, hu2, hv2, hp2⟩ := (hspec.2.2.2 m2 s2).mp hpb
    have hn1 : normInf p = (2 : ℝ) ^ m1 := by
      have hpeq : p = ⟨((2 : ℝ) ^ m1 * (side s1 t1).1, (2 : ℝ) ^ m1 * (side s1 t1).2),
        scale_side_ne_zero s1 (zpow_pos (by norm_num) m1) t1⟩ := Subtype.ext hp1
      rw [hpeq, normInf_scale_side s1 (zpow_pos (by norm_num) m1) (le_of_lt ht1)]
    have hn2 : normInf p = rad m2 u2 := by
      have hpeq : p = ⟨(rad m2 u2 * (side s2 v2).1, rad m2 u2 * (side s2 v2).2),
        scale_side_ne_zero s2 (rad_pos m2 u2) v2⟩ := Subtype.ext hp2
      rw [hpeq, normInf_scale_side s2 (rad_pos m2 u2) (le_of_lt hv2)]
    have hioo := rad_mem_Ioo m2 hu2
    rw [← hn2, hn1] at hioo
    exact zpow_ne_Ioo hioo
  | 2, (m1, s1), 0, (m2, s2) =>
    obtain ⟨u1, v1, _, hv1, hp1⟩ := (hspec.2.2.2 m1 s1).mp hpa
    have ⟨heq, _, _⟩ := (hspec.1 m2 s2).mp hpb
    have hne := abs_ne_of_scale_side s1 (rad_pos m1 u1) hv1
    rw [hp1] at heq
    exact hne heq
  | 2, (m1, s1), 1, (false, m2, s2) =>
    obtain ⟨u1, v1, _, hv1, hp1⟩ := (hspec.2.2.2 m1 s1).mp hpa
    obtain ⟨u2, _, hp2⟩ := (hspec.2.1 m2 s2).mp hpb
    have heq := abs_eq_of_scale_corner s2 (rad_pos m2 u2)
    have hne := abs_ne_of_scale_side s1 (rad_pos m1 u1) hv1
    have ⟨h1, h2⟩ := Prod.mk.inj (hp2.symm.trans hp1)
    rw [h1, h2] at heq
    exact hne heq
  | 2, (m1, s1), 1, (true, m2, s2) =>
    obtain ⟨u1, v1, hu1, hv1, hp1⟩ := (hspec.2.2.2 m1 s1).mp hpa
    obtain ⟨t2, ht2, hp2⟩ := (hspec.2.2.1 m2 s2).mp hpb
    have hn1 : normInf p = rad m1 u1 := by
      have hpeq : p = ⟨(rad m1 u1 * (side s1 v1).1, rad m1 u1 * (side s1 v1).2),
        scale_side_ne_zero s1 (rad_pos m1 u1) v1⟩ := Subtype.ext hp1
      rw [hpeq, normInf_scale_side s1 (rad_pos m1 u1) (le_of_lt hv1)]
    have hn2 : normInf p = (2 : ℝ) ^ m2 := by
      have hpeq : p = ⟨((2 : ℝ) ^ m2 * (side s2 t2).1, (2 : ℝ) ^ m2 * (side s2 t2).2),
        scale_side_ne_zero s2 (zpow_pos (by norm_num) m2) t2⟩ := Subtype.ext hp2
      rw [hpeq, normInf_scale_side s2 (zpow_pos (by norm_num) m2) (le_of_lt ht2)]
    have hioo := rad_mem_Ioo m1 hu1
    rw [← hn1, hn2] at hioo
    exact zpow_ne_Ioo hioo
  | 2, (m1, s1), 2, (m2, s2) =>
    obtain ⟨u1, v1, hu1, hv1, hp1⟩ := (hspec.2.2.2 m1 s1).mp hpa
    obtain ⟨u2, v2, hu2, hv2, hp2⟩ := (hspec.2.2.2 m2 s2).mp hpb
    have hn1 : normInf p = rad m1 u1 := by
      have hpeq : p = ⟨(rad m1 u1 * (side s1 v1).1, rad m1 u1 * (side s1 v1).2),
        scale_side_ne_zero s1 (rad_pos m1 u1) v1⟩ := Subtype.ext hp1
      rw [hpeq, normInf_scale_side s1 (rad_pos m1 u1) (le_of_lt hv1)]
    have hn2 : normInf p = rad m2 u2 := by
      have hpeq : p = ⟨(rad m2 u2 * (side s2 v2).1, rad m2 u2 * (side s2 v2).2),
        scale_side_ne_zero s2 (rad_pos m2 u2) v2⟩ := Subtype.ext hp2
      rw [hpeq, normInf_scale_side s2 (rad_pos m2 u2) (le_of_lt hv2)]
    have hm : m1 = m2 := zpow_Ioo_disjoint (hn1 ▸ rad_mem_Ioo m1 hu1) (hn2 ▸ rad_mem_Ioo m2 hu2)
    have hs : s1 = s2 := side_eq_of_scale_eq (rad_pos m1 u1) (rad_pos m2 u2) hv1 hv2 (hp1.symm.trans hp2)
    exact hab (by subst hm; subst hs; rfl)
  | _ + 3, ia, _, _ => exact PEmpty.elim ia
  | _, _, _ + 3, ib => exact PEmpty.elim ib

-- Boundary condition (mapsTo')

lemma cellMap_mapsTo (n : ℕ) (i : cellIdx n) :
    ∃ I : Π m, Finset (cellIdx m),
      MapsTo (cellMap n i) (Metric.sphere 0 1)
        (⋃ (m < n) (j ∈ I m), cellMap m j '' Metric.closedBall 0 1) := by
  match n, i with
  | 0, _ =>
    refine ⟨fun _ => ∅, fun x hx => False.elim (mem_sphere_fin0 x hx)⟩
  | 1, (false, m, s) =>
    refine ⟨fun k => match k with | 0 => {(m, s), (m + 1, s)} | _ + 1 => ∅, fun x hx => ?_⟩
    rcases mem_sphere_fin1.mp hx with h | h
    · refine Set.mem_iUnion₂.mpr ⟨0, by norm_num, Set.mem_iUnion₂.mpr ⟨(m, s), by simp, ?_⟩⟩
      refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      apply Subtype.ext
      simp [cellMap, map0, map1Rad, h, rad_neg_one]
    · refine Set.mem_iUnion₂.mpr ⟨0, by norm_num, Set.mem_iUnion₂.mpr ⟨(m + 1, s), by simp, ?_⟩⟩
      refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      apply Subtype.ext
      simp [cellMap, map0, map1Rad, h, rad_one]
  | 1, (true, m, s) =>
    refine ⟨fun k => match k with | 0 => {(m, s), (m, s + 1)} | _ + 1 => ∅, fun x hx => ?_⟩
    rcases mem_sphere_fin1.mp hx with h | h
    · refine Set.mem_iUnion₂.mpr ⟨0, by norm_num, Set.mem_iUnion₂.mpr ⟨(m, s), by simp, ?_⟩⟩
      refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      apply Subtype.ext
      simp [cellMap, map0, map1Tan, h, side_neg_one]
    · refine Set.mem_iUnion₂.mpr ⟨0, by norm_num, Set.mem_iUnion₂.mpr ⟨(m, s + 1), by simp, ?_⟩⟩
      refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      apply Subtype.ext
      simp [cellMap, map0, map1Tan, h, side_one]
  | 2, (m, s) =>
    refine ⟨fun k => match k with
      | 1 => {(true, m, s), (true, m + 1, s), (false, m, s), (false, m, s + 1)}
      | _ => ∅, fun x hx => ?_⟩
    rcases mem_sphere_fin2.mp hx with ⟨⟨h0, h1⟩, hx0 | hx0 | hx1 | hx1⟩
    · refine Set.mem_iUnion₂.mpr ⟨1, by norm_num,
        Set.mem_iUnion₂.mpr ⟨(true, m, s), by simp, ?_⟩⟩
      refine ⟨fun _ => x 1, mem_closedBall_fin1.mpr h1, ?_⟩
      apply Subtype.ext
      simp [cellMap, map1Tan, map2, hx0, rad_neg_one]
    · refine Set.mem_iUnion₂.mpr ⟨1, by norm_num,
        Set.mem_iUnion₂.mpr ⟨(true, m + 1, s), by simp, ?_⟩⟩
      refine ⟨fun _ => x 1, mem_closedBall_fin1.mpr h1, ?_⟩
      apply Subtype.ext
      simp [cellMap, map1Tan, map2, hx0, rad_one]
    · refine Set.mem_iUnion₂.mpr ⟨1, by norm_num,
        Set.mem_iUnion₂.mpr ⟨(false, m, s), by simp, ?_⟩⟩
      refine ⟨fun _ => x 0, mem_closedBall_fin1.mpr h0, ?_⟩
      apply Subtype.ext
      simp [cellMap, map1Rad, map2, hx1, side_neg_one]
    · refine Set.mem_iUnion₂.mpr ⟨1, by norm_num,
        Set.mem_iUnion₂.mpr ⟨(false, m, s + 1), by simp, ?_⟩⟩
      refine ⟨fun _ => x 0, mem_closedBall_fin1.mpr h0, ?_⟩
      apply Subtype.ext
      simp [cellMap, map1Rad, map2, hx1, side_one]
  | _ + 3, i => exact PEmpty.elim i

-- Covering by closed 2-cells

lemma mem_closed2Cell_of_normInf_mem_Icc (p : X) (m : ℤ)
    (h1 : (2 : ℝ) ^ m ≤ normInf p) (h2 : normInf p ≤ (2 : ℝ) ^ (m + 1)) :
    ∃ s : Fin 4, p ∈ cellMap 2 (m, s) '' Metric.closedBall 0 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hrpos : 0 < normInf p := normInf_pos p
  let u : ℝ := 2 * (normInf p / (2 : ℝ) ^ m) - 3
  have hu : |u| ≤ 1 := by
    rw [abs_le]
    have h2' : normInf p ≤ (2 : ℝ) ^ m * 2 := by
      rwa [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at h2
    have hd1 : 1 ≤ normInf p / (2 : ℝ) ^ m := (one_le_div hpos).mpr h1
    have hd2 : normInf p / (2 : ℝ) ^ m ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
    constructor <;> linarith
  have hrad : rad m u = normInf p := by
    rw [rad_eq m hu]
    dsimp [u]
    field_simp [ne_of_gt hpos]
    ring
  rcases p with ⟨⟨x, y⟩, hne⟩
  have hnorm : normInf ⟨(x, y), hne⟩ = max |x| |y| := rfl
  by_cases hxy : |y| ≤ |x|
  · have hnx : normInf ⟨(x, y), hne⟩ = |x| := by simp [hnorm, max_eq_left hxy]
    have hxne : x ≠ 0 := by
      intro hx0
      have : |x| = 0 := by simp [hx0]
      linarith
    rcases lt_or_gt_of_ne hxne with hxneg | hxpos
    · refine ⟨2, ![u, -y / (-x)], mem_closedBall_fin2.mpr ⟨hu, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_div, abs_neg, abs_neg, div_le_one (abs_pos.mpr hxne)]
        exact hxy
      · apply Subtype.ext
        simp only [cellMap, map2, PartialEquiv.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          hrad, hnx, abs_of_neg hxneg, side]
        ext <;> field_simp [show -x ≠ 0 by linarith] <;> ring
    · refine ⟨0, ![u, y / x], mem_closedBall_fin2.mpr ⟨hu, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_div, abs_of_pos hxpos, div_le_one hxpos]
        rwa [abs_of_pos hxpos] at hxy
      · apply Subtype.ext
        simp only [cellMap, map2, PartialEquiv.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          hrad, hnx, abs_of_pos hxpos, side]
        ext <;> field_simp [ne_of_gt hxpos]
  · have hxy' : |x| ≤ |y| := le_of_lt (not_le.mp hxy)
    have hny : normInf ⟨(x, y), hne⟩ = |y| := by simp [hnorm, max_eq_right hxy']
    have hyne : y ≠ 0 := by
      intro hy0
      have : |y| = 0 := by simp [hy0]
      linarith
    rcases lt_or_gt_of_ne hyne with hyneg | hypos
    · refine ⟨3, ![u, x / (-y)], mem_closedBall_fin2.mpr ⟨hu, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_div, abs_of_pos (show 0 < -y by linarith), div_le_one (by linarith)]
        rwa [abs_of_neg hyneg] at hxy'
      · apply Subtype.ext
        simp only [cellMap, map2, PartialEquiv.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          hrad, hny, abs_of_neg hyneg, side]
        ext <;> field_simp [show -y ≠ 0 by linarith] <;> ring
    · refine ⟨1, ![u, -x / y], mem_closedBall_fin2.mpr ⟨hu, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_div, abs_neg, abs_of_pos hypos, div_le_one hypos]
        rwa [abs_of_pos hypos] at hxy'
      · apply Subtype.ext
        simp only [cellMap, map2, PartialEquiv.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          hrad, hny, abs_of_pos hypos, side]
        ext <;> field_simp [ne_of_gt hypos] <;> ring

noncomputable def cwX : Topology.CWComplex (Set.univ : Set X) where
  cell := cellIdx
  map := cellMap
  source_eq := cellMap_source_eq
  continuousOn := cellMap_continuousOn
  continuousOn_symm := cellMap_continuousOn_symm
  pairwiseDisjoint' := cellMap_pairwiseDisjoint
  mapsTo' := cellMap_mapsTo
  closed' A _ hA := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p hp
    obtain ⟨m, hm1, hm2⟩ := exists_zpow_le_lt (normInf_pos p)
    let V : Set X := { q | (2 : ℝ) ^ (m - 1) < normInf q ∧ normInf q < (2 : ℝ) ^ (m + 1) }
    let K : Set X := ⋃ (k ∈ ({m - 1, m} : Finset ℤ)), ⋃ (s : Fin 4),
      cellMap 2 (k, s) '' Metric.closedBall 0 1
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const continuous_normInf).inter
        (isOpen_lt continuous_normInf continuous_const)
    have hpV : p ∈ V := by
      refine ⟨lt_of_lt_of_le ?_ hm1, hm2⟩
      exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
    have hVK : V ⊆ K := by
      intro q hq
      by_cases hqm : normInf q ≤ (2 : ℝ) ^ m
      · obtain ⟨s, hs⟩ := mem_closed2Cell_of_normInf_mem_Icc q (m - 1) (le_of_lt hq.1)
          (by simpa [sub_add_cancel] using hqm)
        exact Set.mem_iUnion₂.mpr ⟨m - 1, by simp, Set.mem_iUnion.mpr ⟨s, hs⟩⟩
      · obtain ⟨s, hs⟩ := mem_closed2Cell_of_normInf_mem_Icc q m (le_of_lt (not_le.mp hqm))
          (le_of_lt hq.2)
        exact Set.mem_iUnion₂.mpr ⟨m, by simp, Set.mem_iUnion.mpr ⟨s, hs⟩⟩
    have hAK_closed : IsClosed (A ∩ K) := by
      have heq : A ∩ K = ⋃ (k ∈ ({m - 1, m} : Finset ℤ)), ⋃ (s : Fin 4),
          (A ∩ cellMap 2 (k, s) '' Metric.closedBall 0 1) := by
        ext q
        simp [K]
        exact and_or_left
      rw [heq]
      exact (Finset.finite_toSet _).isClosed_biUnion fun k _ =>
        isClosed_iUnion_of_finite fun s => hA 2 (k, s)
    refine ⟨V \ (A ∩ K), ?_, hV_open.sdiff hAK_closed, hpV, fun h => hp h.1⟩
    intro q ⟨hqV, hqnot⟩ hqA
    exact hqnot ⟨hqA, hVK hqV⟩
  union' := by
    refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨m, hm1, hm2⟩ := exists_zpow_le_lt (normInf_pos p)
    obtain ⟨s, hs⟩ := mem_closed2Cell_of_normInf_mem_Icc p m hm1 (le_of_lt hm2)
    exact Set.mem_iUnion.mpr ⟨2, Set.mem_iUnion.mpr ⟨(m, s), hs⟩⟩

-- Connectedness of X

lemma connectedSpace_X : ConnectedSpace X := by
  have hne : Nonempty X := ⟨⟨(1, 0), by simp⟩⟩
  have hpc : IsPathConnected (Set.univ : Set X) := by
    refine ⟨⟨(1, 0), by simp⟩, trivial, fun p _ => ?_⟩
    have join_seg : ∀ (a b : X), (∀ t : unitInterval,
        ((1 - (t : ℝ)) * a.1.1 + (t : ℝ) * b.1.1,
         (1 - (t : ℝ)) * a.1.2 + (t : ℝ) * b.1.2) ≠ (0, 0)) → Joined a b := fun a b h =>
      ⟨{ toFun := fun t => ⟨((1 - (t : ℝ)) * a.1.1 + (t : ℝ) * b.1.1,
           (1 - (t : ℝ)) * a.1.2 + (t : ℝ) * b.1.2), h t⟩
         continuous_toFun := by
           refine Continuous.subtype_mk ?_ _
           fun_prop
         source' := by apply Subtype.ext; simp
         target' := by apply Subtype.ext; simp }⟩
    let p10 : X := ⟨(1, 0), by simp⟩
    let p11 : X := ⟨(1, 1), by simp⟩
    let pm11 : X := ⟨(-1, 1), by simp⟩
    let p1m1 : X := ⟨(1, -1), by simp⟩
    have j_p11 : Joined p10 p11 := join_seg p10 p11 fun t h => by
      simp [p10, p11] at h
    have j_pm11 : Joined p11 pm11 := join_seg p11 pm11 fun t h => by
      simp [p11, pm11] at h
    have j_p1m1 : Joined p10 p1m1 := join_seg p10 p1m1 fun t h => by
      simp [p10, p1m1] at h
    rcases p with ⟨⟨x, y⟩, hne⟩
    have hcases : 0 < x ∨ x < 0 ∨ 0 < y ∨ y < 0 := by
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun hy0 => hne (Prod.ext hx hy0)
        rcases lt_or_gt_of_ne hy with h | h
        · right; right; right; exact h
        · right; right; left; exact h
      · rcases lt_or_gt_of_ne hx with h | h
        · right; left; exact h
        · left; exact h
    rw [joinedIn_univ]
    rcases hcases with hx | hx | hy | hy
    · exact join_seg p10 ⟨(x, y), hne⟩ fun t h => by
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        simp only [p10, Prod.mk.injEq] at h
        rcases eq_or_lt_of_le ht0 with ht | ht <;> nlinarith
    · exact (j_p11.trans j_pm11).trans (join_seg pm11 ⟨(x, y), hne⟩ fun t h => by
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        simp only [pm11, Prod.mk.injEq] at h
        rcases eq_or_lt_of_le ht0 with ht | ht <;> nlinarith)
    · exact j_p11.trans (join_seg p11 ⟨(x, y), hne⟩ fun t h => by
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        simp only [p11, Prod.mk.injEq] at h
        rcases eq_or_lt_of_le ht0 with ht | ht <;> nlinarith)
    · exact j_p1m1.trans (join_seg p1m1 ⟨(x, y), hne⟩ fun t h => by
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        simp only [p1m1, Prod.mk.injEq] at h
        rcases eq_or_lt_of_le ht0 with ht | ht <;> nlinarith)
  exact connectedSpace_iff_univ.mpr hpc.isConnected

-- Z-action on X and quotient Y

noncomputable instance instAddActionZX : AddAction ℤ X where
  vadd n p := ⟨((2 : ℝ) ^ n * p.1.1, (2 : ℝ) ^ (-n) * p.1.2), by
    intro h
    simp only [Prod.mk.injEq, mul_eq_zero, zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0),
      false_or] at h
    exact p.2 (Prod.ext h.1 h.2)⟩
  zero_vadd p := by
    apply Subtype.ext
    change ((2 : ℝ) ^ (0 : ℤ) * p.1.1, (2 : ℝ) ^ (-(0 : ℤ)) * p.1.2) = p.1
    simp
  add_vadd m n p := by
    apply Subtype.ext
    change ((2 : ℝ) ^ (m + n) * p.1.1, (2 : ℝ) ^ (-(m + n)) * p.1.2) =
      ((2 : ℝ) ^ m * ((2 : ℝ) ^ n * p.1.1), (2 : ℝ) ^ (-m) * ((2 : ℝ) ^ (-n) * p.1.2))
    simp only [Prod.mk.injEq]
    constructor
    · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]
    · rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]

@[simp] lemma vadd_val (n : ℤ) (p : X) :
    (n +ᵥ p).1 = ((2 : ℝ) ^ n * p.1.1, (2 : ℝ) ^ (-n) * p.1.2) := rfl

instance instContinuousConstVAddZX : ContinuousConstVAdd ℤ X where
  continuous_const_vadd n := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_const.mul (continuous_snd.comp continuous_subtype_val))

abbrev Y := Quotient (AddAction.orbitRel ℤ X)

noncomputable def pMap : X → Y := Quotient.mk (AddAction.orbitRel ℤ X)

lemma isAddQuotientCoveringMap_pMap : IsAddQuotientCoveringMap pMap ℤ where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  toContinuousConstVAdd := instContinuousConstVAddZX
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    rcases e with ⟨⟨x₀, y₀⟩, hne⟩
    by_cases hx : x₀ ≠ 0
    · let U : Set X := { q | (3 / 4 : ℝ) * |x₀| < |q.1.1| ∧ |q.1.1| < (5 / 4 : ℝ) * |x₀| }
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.comp continuous_subtype_val))).inter
          (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_subtype_val)) continuous_const)
      have hxpos : 0 < |x₀| := abs_pos.mpr hx
      have heU : ⟨(x₀, y₀), hne⟩ ∈ U := ⟨by linarith, by linarith⟩
      refine ⟨U, hU_open.mem_nhds heU, fun n hn => ?_⟩
      rcases hn with ⟨_, ⟨q, hq, rfl⟩, hnq⟩
      have hnq1 : (3 / 4 : ℝ) * |x₀| < (2 : ℝ) ^ n * |q.1.1| := by
        have h := hnq.1
        rw [vadd_val, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) n)] at h
        exact h
      have hnq2 : (2 : ℝ) ^ n * |q.1.1| < (5 / 4 : ℝ) * |x₀| := by
        have h := hnq.2
        rw [vadd_val, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) n)] at h
        exact h
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with hlt | hgt
      · have hle : n ≤ -1 := by omega
        have hz : (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) := by
          have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hle
          simpa using this
        have hmul : (2 : ℝ) ^ n * |q.1.1| ≤ (1 / 2 : ℝ) * ((5 / 4 : ℝ) * |x₀|) :=
          mul_le_mul hz (le_of_lt hq.2) (abs_nonneg _) (by norm_num)
        linarith
      · have hge : 1 ≤ n := by omega
        have hz : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
          have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hge
          simpa using this
        have hmul : (2 : ℝ) * ((3 / 4 : ℝ) * |x₀|) ≤ (2 : ℝ) ^ n * |q.1.1| :=
          mul_le_mul hz (le_of_lt hq.1) (by linarith) (zpow_nonneg (by norm_num) n)
        linarith
    · push Not at hx
      have hy : y₀ ≠ 0 := fun hy0 => hne (Prod.ext hx hy0)
      let U : Set X := { q | (3 / 4 : ℝ) * |y₀| < |q.1.2| ∧ |q.1.2| < (5 / 4 : ℝ) * |y₀| }
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp continuous_subtype_val))).inter
          (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_subtype_val)) continuous_const)
      have hypos : 0 < |y₀| := abs_pos.mpr hy
      have heU : ⟨(x₀, y₀), hne⟩ ∈ U := ⟨by linarith, by linarith⟩
      refine ⟨U, hU_open.mem_nhds heU, fun n hn => ?_⟩
      rcases hn with ⟨_, ⟨q, hq, rfl⟩, hnq⟩
      have hnq1 : (3 / 4 : ℝ) * |y₀| < (2 : ℝ) ^ (-n) * |q.1.2| := by
        have h := hnq.1
        rw [vadd_val, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-n))] at h
        exact h
      have hnq2 : (2 : ℝ) ^ (-n) * |q.1.2| < (5 / 4 : ℝ) * |y₀| := by
        have h := hnq.2
        rw [vadd_val, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-n))] at h
        exact h
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with hlt | hgt
      · have hge : 1 ≤ -n := by omega
        have hz : (2 : ℝ) ≤ (2 : ℝ) ^ (-n) := by
          have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hge
          simpa using this
        have hmul : (2 : ℝ) * ((3 / 4 : ℝ) * |y₀|) ≤ (2 : ℝ) ^ (-n) * |q.1.2| :=
          mul_le_mul hz (le_of_lt hq.1) (by linarith) (zpow_nonneg (by norm_num) (-n))
        linarith
      · have hle : -n ≤ -1 := by omega
        have hz : (2 : ℝ) ^ (-n) ≤ (1 / 2 : ℝ) := by
          have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hle
          simpa using this
        have hmul : (2 : ℝ) ^ (-n) * |q.1.2| ≤ (1 / 2 : ℝ) * ((5 / 4 : ℝ) * |y₀|) :=
          mul_le_mul hz (le_of_lt hq.2) (abs_nonneg _) (by norm_num)
        linarith

lemma isCoveringMap_pMap : IsCoveringMap pMap :=
  isAddQuotientCoveringMap_pMap.isCoveringMap

lemma connectedSpace_Y : ConnectedSpace Y := by
  have : ConnectedSpace X := connectedSpace_X
  have h1 : IsConnected (pMap '' (Set.univ : Set X)) :=
    isConnected_univ.image pMap isCoveringMap_pMap.continuous.continuousOn
  have hsurj : Function.Surjective pMap := Quotient.mk_surjective
  rw [Set.image_univ, hsurj.range_eq] at h1
  exact connectedSpace_iff_univ.mpr h1

-- Every continuous map from Y to a T2 space collapses the positive x-axis to pMap (0, 1)

lemma map_pos_x_axis_eq_of_t2 {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (f : C(Y, Z)) {a : ℝ} (ha : 0 < a) :
    f (pMap ⟨(a, 0), fun h => by simp at h; linarith⟩) =
      f (pMap ⟨(0, 1), by simp⟩) := by
  let u : ℕ → X := fun n => ⟨(a, (1 / 2 : ℝ) ^ n), by simp⟩
  let v : ℕ → X := fun n => ⟨((1 / 2 : ℝ) ^ n * a, 1), by simp⟩
  have hpuv : ∀ n : ℕ, pMap (u n) = pMap (v n) := fun n => by
    apply isAddQuotientCoveringMap_pMap.apply_eq_iff_mem_orbit.mpr
    refine ⟨(n : ℤ), ?_⟩
    apply Subtype.ext
    rw [vadd_val]
    simp only [u, v, Prod.mk.injEq]
    have hpow : (2 : ℝ) ^ (n : ℤ) * (1 / 2 : ℝ) ^ n = 1 := by
      rw [zpow_natCast, one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero n (by norm_num))]
    have hpow' : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    constructor
    · rw [← mul_assoc, hpow, one_mul]
    · rw [hpow', mul_one]
  have hzero : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto u atTop (𝓝 ⟨(a, 0), fun h => by simp at h; linarith⟩) := by
    rw [tendsto_subtype_rng]
    exact tendsto_const_nhds.prodMk_nhds hzero
  have hv : Tendsto v atTop (𝓝 ⟨(0, 1), by simp⟩) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * a) atTop (𝓝 0) := by
      simpa using hzero.mul_const a
    exact h0.prodMk_nhds tendsto_const_nhds
  have hfu : Tendsto (fun n => f (pMap (u n))) atTop
      (𝓝 (f (pMap ⟨(a, 0), fun h => by simp at h; linarith⟩))) :=
    (f.continuous.comp isCoveringMap_pMap.continuous).continuousAt.tendsto.comp hu
  have hfv : Tendsto (fun n => f (pMap (v n))) atTop
      (𝓝 (f (pMap ⟨(0, 1), by simp⟩))) :=
    (f.continuous.comp isCoveringMap_pMap.continuous).continuousAt.tendsto.comp hv
  have hfv' : Tendsto (fun n => f (pMap (u n))) atTop
      (𝓝 (f (pMap ⟨(0, 1), by simp⟩))) := by
    simpa only [hpuv] using hfv
  exact tendsto_nhds_unique hfu hfv'

-- Y is not homotopy equivalent to any T2 space

lemma not_homotopyEquiv_t2 {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (e : ContinuousMap.HomotopyEquiv Y Z) : False := by
  obtain ⟨H⟩ := e.left_inv
  let γtilde : C(unitInterval, X) :=
    { toFun := fun t => ⟨(1 + (t : ℝ), 0), fun h => by
        simp only [Prod.mk.injEq] at h
        linarith [t.2.1]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_const.add continuous_subtype_val).prodMk continuous_const }
  let γ : C(unitInterval, Y) :=
    { toFun := fun t => pMap (γtilde t)
      continuous_toFun := isCoveringMap_pMap.continuous.comp γtilde.continuous }
  have hγ_loop : γ 1 = γ 0 := by
    apply isAddQuotientCoveringMap_pMap.apply_eq_iff_mem_orbit.mpr
    refine ⟨(1 : ℤ), ?_⟩
    apply Subtype.ext
    rw [vadd_val]
    simp [γtilde]
    norm_num
  let y1 : Y := e.invFun (e.toFun (pMap ⟨(0, 1), by simp⟩))
  obtain ⟨x1, hx1⟩ := Quotient.mk_surjective y1
  have hx1' : pMap x1 = y1 := hx1
  let K : C(unitInterval × unitInterval, Y) :=
    { toFun := fun st => H (st.1, γ st.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd)) }
  have hK0 : ∀ t : unitInterval, K (0, t) = pMap x1 := fun t => by
    change H (0, γ t) = pMap x1
    rw [H.apply_zero, ContinuousMap.comp_apply, hx1']
    change e.invFun (e.toFun (pMap ⟨(1 + (t : ℝ), 0), _⟩)) =
      e.invFun (e.toFun (pMap ⟨(0, 1), _⟩))
    rw [map_pos_x_axis_eq_of_t2 e.toFun (by linarith [t.2.1])]
  let Ktilde : C(unitInterval × unitInterval, X) :=
    isCoveringMap_pMap.liftHomotopy K (ContinuousMap.const unitInterval x1) hK0
  have hKtilde_lifts : ∀ s t, pMap (Ktilde (s, t)) = K (s, t) := fun s t =>
    congr_fun (isCoveringMap_pMap.liftHomotopy_lifts K (ContinuousMap.const unitInterval x1) hK0) (s, t)
  have hKtilde_zero : ∀ t, Ktilde (0, t) = x1 := fun t =>
    isCoveringMap_pMap.liftHomotopy_zero K (ContinuousMap.const unitInterval x1) hK0 t
  -- Compare vertical edges s ↦ Ktilde (s, 0) and s ↦ Ktilde (s, 1)
  have hvert : (fun s : unitInterval => Ktilde (s, 0)) = (fun s : unitInterval => Ktilde (s, 1)) := by
    apply isCoveringMap_pMap.eq_of_comp_eq
      (Ktilde.continuous.comp (continuous_id.prodMk continuous_const))
      (Ktilde.continuous.comp (continuous_id.prodMk continuous_const))
      (funext fun s => by
        simp only [Function.comp_apply, hKtilde_lifts]
        change H (s, γ 0) = H (s, γ 1)
        rw [hγ_loop])
      0
      (by simp only [Function.comp_apply, id_eq, hKtilde_zero])
  have htop_eq : Ktilde (1, 0) = Ktilde (1, 1) := congr_fun hvert 1
  -- Compare top edge t ↦ Ktilde (1, t) with a translate of γtilde
  have hp_top0 : pMap (Ktilde (1, 0)) = pMap (γtilde 0) := by
    rw [hKtilde_lifts 1 0]
    change H (1, γ 0) = γ 0
    rw [H.apply_one]
    rfl
  obtain ⟨n, hn⟩ := isAddQuotientCoveringMap_pMap.apply_eq_iff_mem_orbit.mp hp_top0
  have htop_lift : (fun t : unitInterval => Ktilde (1, t)) = (fun t : unitInterval => n +ᵥ γtilde t) := by
    apply isCoveringMap_pMap.eq_of_comp_eq
      (Ktilde.continuous.comp (continuous_const.prodMk continuous_id))
      ((continuous_const_vadd n).comp γtilde.continuous)
      (funext fun t => by
        simp only [Function.comp_apply, hKtilde_lifts]
        change H (1, γ t) = pMap (n +ᵥ γtilde t)
        rw [H.apply_one]
        exact (isAddQuotientCoveringMap_pMap.map_vadd n).symm)
      0
      hn.symm
  have h1 : Ktilde (1, 1) = n +ᵥ γtilde 1 := congr_fun htop_lift 1
  have h01 : n +ᵥ γtilde 0 = n +ᵥ γtilde 1 := hn.trans (htop_eq.trans h1)
  have hγ01 : γtilde 0 = γtilde 1 := by
    have := congr_arg (fun x => (-n) +ᵥ x) h01
    simpa [← add_vadd] using this
  have := congr_arg (fun x : X => x.1.1) hγ01
  simp [γtilde] at this

-- Universe lifting to match the polymorphic statement

noncomputable def cwXULift.{u} : Topology.CWComplex (Set.univ : Set (ULift.{u} X)) where
  cell n := ULift.{u} (cellIdx n)
  map n i := (cellMap n i.down).trans Homeomorph.ulift.symm.toPartialEquiv
  source_eq n i := by
    change (cellMap n i.down).source ∩ (cellMap n i.down) ⁻¹' Set.univ = Metric.ball 0 1
    simp [cellMap_source_eq]
  continuousOn n i :=
    Homeomorph.ulift.symm.continuous.comp_continuousOn (cellMap_continuousOn n i.down)
  continuousOn_symm n i := by
    have htarget : ((cellMap n i.down).trans Homeomorph.ulift.symm.toPartialEquiv).target =
        Homeomorph.ulift ⁻¹' (cellMap n i.down).target := by
      ext x
      simp [PartialEquiv.trans_target]
    rw [htarget]
    exact (cellMap_continuousOn_symm n i.down).comp Homeomorph.ulift.continuous.continuousOn
      (Set.mapsTo_preimage _ _)
  pairwiseDisjoint' := by
    rintro ⟨na, ⟨ia⟩⟩ _ ⟨nb, ⟨ib⟩⟩ _ hab
    have hne : (⟨na, ia⟩ : Σ n, cellIdx n) ≠ ⟨nb, ib⟩ := by
      intro h
      apply hab
      cases h
      rfl
    have hdisj := cellMap_pairwiseDisjoint (Set.mem_univ ⟨na, ia⟩) (Set.mem_univ ⟨nb, ib⟩) hne
    dsimp only [Function.onFun] at hdisj ⊢
    rw [Set.disjoint_left] at hdisj ⊢
    rintro ⟨p⟩ ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩
    have h1 : cellMap na ia x = p := congr_arg ULift.down hxp
    have h2 : cellMap nb ib y = p := congr_arg ULift.down hyp
    exact hdisj ⟨x, hx, h1⟩ ⟨y, hy, h2⟩
  mapsTo' n i := by
    obtain ⟨I, hI⟩ := cellMap_mapsTo n i.down
    refine ⟨fun m => (I m).map ⟨ULift.up, ULift.up_injective⟩, fun x hx => ?_⟩
    have hmem := hI hx
    rcases Set.mem_iUnion₂.mp hmem with ⟨m, hmn, hmem2⟩
    rcases Set.mem_iUnion₂.mp hmem2 with ⟨j, hj, y, hy, hyx⟩
    refine Set.mem_iUnion₂.mpr ⟨m, hmn, Set.mem_iUnion₂.mpr ⟨ULift.up j, by simpa using hj, ?_⟩⟩
    exact ⟨y, hy, congr_arg ULift.up hyx⟩
  closed' A _ hA := by
    have hA' : IsClosed (Homeomorph.ulift.symm ⁻¹' A) := by
      apply cwX.closed' (Homeomorph.ulift.symm ⁻¹' A) (Set.subset_univ _)
      intro n j
      have h1 := hA n (ULift.up j)
      have h2 : Homeomorph.ulift.symm ⁻¹' (A ∩
          ((cellMap n j).trans Homeomorph.ulift.symm.toPartialEquiv) '' Metric.closedBall 0 1) =
          (Homeomorph.ulift.symm ⁻¹' A) ∩ (cellMap n j '' Metric.closedBall 0 1) := by
        ext p
        simp [Homeomorph.ulift]
      change IsClosed ((Homeomorph.ulift.symm ⁻¹' A) ∩ (cellMap n j '' Metric.closedBall 0 1))
      rw [← h2]
      exact h1.preimage Homeomorph.ulift.symm.continuous
    have heq : A = Homeomorph.ulift ⁻¹' (Homeomorph.ulift.symm ⁻¹' A) := by
      ext ⟨p⟩; simp
    rw [heq]
    exact hA'.preimage Homeomorph.ulift.continuous
  union' := by
    refine Set.eq_univ_of_forall fun ⟨p⟩ => ?_
    obtain ⟨m, hm1, hm2⟩ := exists_zpow_le_lt (normInf_pos p)
    obtain ⟨s, x, hx, hxp⟩ := mem_closed2Cell_of_normInf_mem_Icc p m hm1 (le_of_lt hm2)
    exact Set.mem_iUnion.mpr ⟨2, Set.mem_iUnion.mpr ⟨ULift.up (m, s), x, hx, congr_arg ULift.up hxp⟩⟩

lemma connectedSpace_ULiftX.{u} : ConnectedSpace (ULift.{u} X) := by
  have : ConnectedSpace X := connectedSpace_X
  have h1 : IsConnected (Homeomorph.ulift.symm '' (Set.univ : Set X)) :=
    isConnected_univ.image _ Homeomorph.ulift.symm.continuous.continuousOn
  rw [Set.image_univ, Homeomorph.ulift.symm.surjective.range_eq] at h1
  exact connectedSpace_iff_univ.mpr h1

lemma connectedSpace_ULiftY.{u} : ConnectedSpace (ULift.{u} Y) := by
  have : ConnectedSpace Y := connectedSpace_Y
  have h1 : IsConnected (Homeomorph.ulift.symm '' (Set.univ : Set Y)) :=
    isConnected_univ.image _ Homeomorph.ulift.symm.continuous.continuousOn
  rw [Set.image_univ, Homeomorph.ulift.symm.surjective.range_eq] at h1
  exact connectedSpace_iff_univ.mpr h1

noncomputable def pMapULift.{u, v} : ULift.{u} X → ULift.{v} Y :=
  Homeomorph.ulift.symm ∘ pMap ∘ Homeomorph.ulift

lemma surjective_pMapULift.{u, v} : Function.Surjective pMapULift.{u, v} :=
  Homeomorph.ulift.symm.surjective.comp
    (Quotient.mk_surjective.comp Homeomorph.ulift.surjective)

lemma isCoveringMap_pMapULift.{u, v} : IsCoveringMap pMapULift.{u, v} :=
  (isCoveringMap_pMap.comp_homeomorph Homeomorph.ulift).homeomorph_comp Homeomorph.ulift.symm

lemma not_homotopyEquiv_t2_ULift.{u, v} {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (e : ContinuousMap.HomotopyEquiv (ULift.{u} Y) Z) : False :=
  not_homotopyEquiv_t2 (Homeomorph.ulift.symm.toHomotopyEquiv.trans e)

end OMA.P_mo_381139

theorem OMA.solution : type_of% @OMA.S_mo_381139.main := by
  refine ⟨ULift OMA.P_mo_381139.X, ULift OMA.P_mo_381139.Y, inferInstance, inferInstance,
    OMA.P_mo_381139.connectedSpace_ULiftX, OMA.P_mo_381139.connectedSpace_ULiftY,
    ⟨inferInstance, ⟨OMA.P_mo_381139.cwXULift⟩⟩,
    ⟨OMA.P_mo_381139.pMapULift, OMA.P_mo_381139.isCoveringMap_pMapULift,
      OMA.P_mo_381139.surjective_pMapULift⟩, ?_⟩
  rintro ⟨Z, tZ, ⟨hT2, _⟩, ⟨e⟩⟩
  have : T2Space Z := hT2
  exact OMA.P_mo_381139.not_homotopyEquiv_t2_ULift e
