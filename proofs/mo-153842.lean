/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @wtho704 (upstream commit 48b761427fa76321108ce84e2657f6e09ff0103a).
Proof from @apullin (PR #165294, commit 0bc1e9002442ea93e4e6ce30225dc6324e17bd35).
Source: https://github.com/apullin/open-math-agents/blob/0bc1e9002442ea93e4e6ce30225dc6324e17bd35/proofs/mo-153842.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_153842

-- Problem: Lower-Hölder embeddings of the sphere
-- Upstream: formal-conjectures statements/mo-153842.lean:0 (declaration OMA.S_mo_153842.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Background: David and Toro, Reifenberg flat metric spaces, snowballs, and embeddings,
-- DOI 10.1007/s002080050332. The construction below proves the needed estimates directly.

section

open Set Function intervalIntegral
open scoped Interval

namespace Mo153842

/-- The two components of the displacement in the plane of a corrugation. -/
structure Wave where
  stretch : ℝ
  stretch_gt : 1 < stretch
  stretch_le : stretch ≤ 2
  angle : ℝ → ℝ
  angle_lip : ∀ x y, |angle y - angle x| ≤ (1 / 4) * |y - x|
  tang : ℝ → ℝ
  orth : ℝ → ℝ
  bounded : ∀ t, |tang t| + |orth t| ≤ 1 / 100
  error : ∀ x y,
    |tang y - tang x - (stretch * Real.cos (angle x) - 1) * (y - x)| +
      |orth y - orth x - stretch * Real.sin (angle x) * (y - x)| ≤
      (1 / 100) * |y - x| ^ 2

/-- A bound for the primitive of a mean-zero function of period one. -/
theorem primitive_bound {u : ℝ → ℝ} (hu : Continuous u)
    (hp : Periodic u 1) (hm : (∫ t in (0 : ℝ)..1, u t) = 0)
    {M : ℝ} (hM : ∀ t, |u t| ≤ M) (x : ℝ) :
    |∫ t in (0 : ℝ)..x, u t| ≤ M := by
  have hp' : Periodic (fun x ↦ ∫ t in (0 : ℝ)..x, u t) 1 := by
    intro t
    change (∫ z in (0 : ℝ)..t + 1, u z) = ∫ z in (0 : ℝ)..t, u z
    rw [hp.intervalIntegral_add_eq_add 0 t (fun a b ↦ hu.intervalIntegrable a b), zero_add,
      hm, add_zero]
  have he : Int.fract x + ⌊x⌋ • (1 : ℝ) = x := by
    rw [Int.fract, zsmul_eq_mul, mul_one, sub_add_cancel]
  have hs : (∫ t in (0 : ℝ)..(Int.fract x + ⌊x⌋ • 1), u t) =
      ∫ t in (0 : ℝ)..Int.fract x, u t := hp'.zsmul ⌊x⌋ (Int.fract x)
  rw [he] at hs
  rw [hs]
  have hint := norm_integral_le_of_norm_le_const
    (a := 0) (b := Int.fract x) (f := u) (C := M) (fun t _ ↦ by simpa using hM t)
  simp only [Real.norm_eq_abs, sub_zero, Int.abs_fract] at hint
  exact hint.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (hM 0))
    (Int.fract_lt_one _).le)

/-- Finite difference estimate for a primitive with Lipschitz integrand. -/
theorem primitive_error {u : ℝ → ℝ} (hu : Continuous u)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ x y, |u y - u x| ≤ L * |y - x|)
    (x y : ℝ) :
    |(∫ t in (0 : ℝ)..y, u t) - (∫ t in (0 : ℝ)..x, u t) - u x * (y - x)| ≤
      L * |y - x| ^ 2 := by
  rw [integral_interval_sub_left (hu.intervalIntegrable _ _) (hu.intervalIntegrable _ _)]
  have he : (∫ t in x..y, u t) - u x * (y - x) = ∫ t in x..y, u t - u x := by
    rw [integral_sub (hu.intervalIntegrable _ _) intervalIntegrable_const, integral_const,
      smul_eq_mul, mul_comm (y - x)]
  rw [he]
  have hb := norm_integral_le_of_norm_le_const (a := x) (b := y)
    (f := fun t ↦ u t - u x) (C := L * |y - x|) (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact (hL x t).trans (mul_le_mul_of_nonneg_left
        (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)) hL₀))
  simpa only [Real.norm_eq_abs, pow_two, ← mul_assoc] using hb

noncomputable def wave : Wave := by
  let e : ℝ := 1 / 10000
  let a : ℝ → ℝ := fun t ↦ e * Real.sin (2 * Real.pi * t)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hap : Periodic a 1 := by
    intro t
    change e * Real.sin (2 * Real.pi * (t + 1)) = _
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  have han (t : ℝ) : a (t + 1 / 2) = -a t := by
    change e * Real.sin (2 * Real.pi * (t + 1 / 2)) = -(e * Real.sin (2 * Real.pi * t))
    rw [show 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi by ring,
      Real.sin_add_pi, mul_neg]
  have hab (t : ℝ) : |a t| ≤ e := by
    change |e * Real.sin (2 * Real.pi * t)| ≤ e
    rw [abs_mul, abs_of_nonneg (show 0 ≤ e by norm_num [e])]
    exact mul_le_of_le_one_right (by norm_num [e]) (Real.abs_sin_le_one _)
  have hal (x y : ℝ) : |a y - a x| ≤ (8 * e) * |y - x| := by
    change |e * Real.sin (2 * Real.pi * y) - e * Real.sin (2 * Real.pi * x)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ e by norm_num [e])]
    have h := Real.abs_sin_sub_sin_le (2 * Real.pi * y) (2 * Real.pi * x)
    rw [← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)] at h
    calc
      _ ≤ e * (2 * Real.pi * |y - x|) := mul_le_mul_of_nonneg_left h (by norm_num [e])
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm e]
        gcongr
        linarith [Real.pi_lt_four]
  let c : ℝ → ℝ := Real.cos ∘ a
  let v : ℝ → ℝ := Real.sin ∘ a
  have hc : Continuous c := Real.continuous_cos.comp ha
  have hv : Continuous v := Real.continuous_sin.comp ha
  have hcb (t : ℝ) : |c t - 1| ≤ e := by
    simpa [c] using (Real.abs_cos_sub_cos_le (a t) 0).trans (by simpa using hab t)
  have hvb (t : ℝ) : |v t| ≤ e := by
    simpa [v] using (Real.abs_sin_sub_sin_le (a t) 0).trans (by simpa using hab t)
  have hvm : (∫ t in (0 : ℝ)..1, v t) = 0 := by
    have h₂ : (∫ t in (1 / 2 : ℝ)..1, v t) = -(∫ t in (0 : ℝ)..(1 / 2), v t) := by
      have hshift := integral_comp_add_right (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) v (1 / 2)
      rw [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hshift
      rw [← hshift, ← integral_neg]
      congr 1
      ext t
      change Real.sin (a (t + (1 : ℝ) / 2)) = -Real.sin (a t)
      rw [han, Real.sin_neg]
    rw [← integral_add_adjacent_intervals (hv.intervalIntegrable 0 (1 / 2))
      (hv.intervalIntegrable (1 / 2) 1), h₂, add_neg_cancel]
  let m : ℝ := ∫ t in (0 : ℝ)..1, c t
  have hm₀ : 1 - e ≤ m := by
    have h := integral_mono_on (μ := MeasureTheory.volume) zero_le_one (f := fun _ ↦ 1 - e) (g := c)
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun t _ ↦ by
        have := (abs_le.mp (hcb t)).1
        linarith)
    simpa [m] using h
  have hm₁ : m < 1 := by
    have h := integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (f := c) (g := fun _ ↦ 1) hc.continuousOn continuousOn_const
      (fun t _ ↦ Real.cos_le_one _) (by
        refine ⟨1 / 4, by norm_num, ?_⟩
        change Real.cos (e * Real.sin (2 * Real.pi * (1 / 4))) < 1
        rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
          ← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
          (by dsimp [e]; linarith [Real.pi_gt_three]) (by norm_num [e]))
    simpa [m] using h
  have hm : 0 < m := by dsimp [e] at hm₀; linarith
  let l : ℝ := m⁻¹
  have hl₀ : 1 < l := (one_lt_inv₀ hm).2 hm₁
  have hl₁ : l ≤ 2 := (inv_le_iff_one_le_mul₀' hm).2 (by dsimp [e] at hm₀; linarith)
  have hlm : l * m = 1 := inv_mul_cancel₀ hm.ne'
  have hle : l - 1 ≤ 2 * e := by
    calc
      _ = l * (1 - m) := by rw [mul_sub, mul_one, hlm]
      _ ≤ 2 * e := by gcongr; linarith
  let u : ℝ → ℝ := fun t ↦ l * c t - 1
  let w : ℝ → ℝ := fun t ↦ l * v t
  have hu : Continuous u := (continuous_const.mul hc).sub continuous_const
  have hw : Continuous w := continuous_const.mul hv
  have hup : Periodic u 1 := fun t ↦ by simp [u, c, hap t]
  have hwp : Periodic w 1 := fun t ↦ by simp [w, v, hap t]
  have hum : (∫ t in (0 : ℝ)..1, u t) = 0 := by
    change (∫ t in (0 : ℝ)..1, l * c t - 1) = 0
    have hcont : Continuous (fun t ↦ l * c t) := continuous_const.mul hc
    rw [integral_sub (hcont.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := (1 : ℝ))), integral_const_mul, integral_const]
    simp [show (∫ t in (0 : ℝ)..1, c t) = m from rfl, hlm]
  have hwm : (∫ t in (0 : ℝ)..1, w t) = 0 := by
    change (∫ t in (0 : ℝ)..1, l * v t) = 0
    rw [integral_const_mul, hvm, mul_zero]
  have hub (t : ℝ) : |u t| ≤ 4 * e := by
    change |l * c t - 1| ≤ _
    rw [show l * c t - 1 = l * (c t - 1) + (l - 1) by ring]
    calc
      _ ≤ |l * (c t - 1)| + |l - 1| := abs_add_le _ _
      _ ≤ 4 * e := by
        rw [abs_mul, abs_of_pos (zero_lt_one.trans hl₀), abs_of_nonneg (sub_nonneg.mpr hl₀.le)]
        have h := mul_le_mul hl₁ (hcb t) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
        linarith
  have hwb (t : ℝ) : |w t| ≤ 2 * e := by
    change |l * v t| ≤ _
    rw [abs_mul, abs_of_pos (zero_lt_one.trans hl₀)]
    exact mul_le_mul hl₁ (hvb t) (abs_nonneg _) (by norm_num)
  have hul (x y : ℝ) : |u y - u x| ≤ (16 * e) * |y - x| := by
    change |(l * c y - 1) - (l * c x - 1)| ≤ _
    rw [show (l * c y - 1) - (l * c x - 1) = l * (c y - c x) by ring,
      abs_mul, abs_of_pos (zero_lt_one.trans hl₀)]
    have h : |c y - c x| ≤ (8 * e) * |y - x| :=
      (Real.abs_cos_sub_cos_le (a y) (a x)).trans (hal x y)
    calc
      _ ≤ 2 * ((8 * e) * |y - x|) := mul_le_mul hl₁ h (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hwl (x y : ℝ) : |w y - w x| ≤ (16 * e) * |y - x| := by
    change |l * v y - l * v x| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (zero_lt_one.trans hl₀)]
    have h : |v y - v x| ≤ (8 * e) * |y - x| :=
      (Real.abs_sin_sub_sin_le (a y) (a x)).trans (hal x y)
    calc
      _ ≤ 2 * ((8 * e) * |y - x|) := mul_le_mul hl₁ h (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  refine ⟨l, hl₀, hl₁, a, ?_, (fun t ↦ ∫ z in (0 : ℝ)..t, u z),
    (fun t ↦ ∫ z in (0 : ℝ)..t, w z), ?_, ?_⟩
  · intro x y
    exact (hal x y).trans (mul_le_mul_of_nonneg_right (by norm_num [e]) (abs_nonneg _))
  · intro t
    have H := add_le_add (primitive_bound hu hup hum hub t) (primitive_bound hw hwp hwm hwb t)
    exact H.trans (by norm_num [e])
  · intro x y
    have H := add_le_add (primitive_error hu (by positivity) hul x y)
      (primitive_error hw (by positivity) hwl x y)
    change _ ≤ _
    refine H.trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [e]) (sq_nonneg _)

end Mo153842
end

section

namespace Mo153842

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def axis {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i 1

@[simp] theorem axis_apply {n : ℕ} (i j : Fin n) :
    axis i j = if j = i then 1 else 0 := by simp [axis, PiLp.single_apply]

@[simp] theorem norm_axis {n : ℕ} (i : Fin n) : ‖axis i‖ = 1 := by
  simp [axis, PiLp.norm_single]

theorem abs_coord_le_norm {n : ℕ} (z : E n) (i : Fin n) :
    |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i

noncomputable def pair {n : ℕ} (i j : Fin n) (a b : ℝ) : E n :=
  a • axis i + b • axis j

theorem norm_pair_le {n : ℕ} (i j : Fin n) (a b : ℝ) :
    ‖pair i j a b‖ ≤ |a| + |b| := by
  simpa [pair, norm_smul, Real.norm_eq_abs] using norm_add_le (a • axis i) (b • axis j)

noncomputable def rotate {n : ℕ} (i j : Fin n) (t : ℝ) : E n →ₗ[ℝ] E n :=
  LinearMap.id +
    LinearMap.smulRight ((Real.cos t - 1) • EuclideanSpace.projₗ (𝕜 := ℝ) i -
      Real.sin t • EuclideanSpace.projₗ (𝕜 := ℝ) j) (axis i) +
    LinearMap.smulRight (Real.sin t • EuclideanSpace.projₗ (𝕜 := ℝ) i +
      (Real.cos t - 1) • EuclideanSpace.projₗ (𝕜 := ℝ) j) (axis j)

theorem rotate_formula {n : ℕ} (i j : Fin n) (t : ℝ) (z : E n) :
    rotate i j t z =
      z + ((Real.cos t - 1) * z i - Real.sin t * z j) • axis i +
        (Real.sin t * z i + (Real.cos t - 1) * z j) • axis j := rfl

theorem rotate_coord_left {n : ℕ} {i j : Fin n} (h : i ≠ j) (t : ℝ) (z : E n) :
    rotate i j t z i = Real.cos t * z i - Real.sin t * z j := by
  rw [rotate_formula]
  simp [PiLp.add_apply, PiLp.smul_apply, h]
  ring

theorem rotate_coord_right {n : ℕ} {i j : Fin n} (h : i ≠ j) (t : ℝ) (z : E n) :
    rotate i j t z j = Real.sin t * z i + Real.cos t * z j := by
  rw [rotate_formula]
  simp [PiLp.add_apply, PiLp.smul_apply, h.symm]
  ring

theorem rotate_coord_other {n : ℕ} {i j k : Fin n}
    (hi : k ≠ i) (hj : k ≠ j) (t : ℝ) (z : E n) :
    rotate i j t z k = z k := by
  rw [rotate_formula]
  simp [PiLp.add_apply, PiLp.smul_apply, hi, hj]

theorem norm_rotate {n : ℕ} {i j : Fin n} (h : i ≠ j) (t : ℝ) (z : E n) :
    ‖rotate i j t z‖ = ‖z‖ := by
  let S := ((Finset.univ : Finset (Fin n)).erase i).erase j
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [h.symm]
  have hsplit (v : E n) :
      ‖v‖ ^ 2 = (∑ k ∈ S, (v k) ^ 2) + (v j) ^ 2 + (v i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_erase_add _ _ hi,
      ← Finset.sum_erase_add _ _ hj]
  have hsum : (∑ k ∈ S, (rotate i j t z k) ^ 2) = ∑ k ∈ S, (z k) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [rotate_coord_other hk.2.1 hk.1]
  have hsq : ‖rotate i j t z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [hsplit, hsplit z, hsum, rotate_coord_left h, rotate_coord_right h]
    linear_combination (z i ^ 2 + z j ^ 2) * Real.sin_sq_add_cos_sq t
  nlinarith [norm_nonneg (rotate i j t z), norm_nonneg z]

theorem norm_rotate_sub_rotate {n : ℕ} (i j : Fin n) (t s : ℝ) (z : E n) :
    ‖rotate i j t z - rotate i j s z‖ ≤ 4 * |t - s| * ‖z‖ := by
  let a := Real.cos t - Real.cos s
  let b := Real.sin t - Real.sin s
  have h : rotate i j t z - rotate i j s z =
      pair i j (a * z i - b * z j) (b * z i + a * z j) := by
    ext k
    simp only [rotate_formula, pair, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, a, b]
    ring
  have hab : |a| ≤ |t - s| := Real.abs_cos_sub_cos_le t s
  have hbb : |b| ≤ |t - s| := Real.abs_sin_sub_sin_le t s
  have hmul (u : ℝ) (hu : |u| ≤ |t - s|) (k : Fin n) : |u * z k| ≤ |t - s| * ‖z‖ := by
    rw [abs_mul]
    exact mul_le_mul hu (abs_coord_le_norm z k) (abs_nonneg _) (abs_nonneg _)
  rw [h]
  refine (norm_pair_le ..).trans ?_
  have hleft : |a * z i - b * z j| ≤ |a * z i| + |b * z j| := by
    simpa [sub_eq_add_neg] using abs_add_le (a * z i) (-(b * z j))
  have hright := abs_add_le (b * z i) (a * z j)
  linarith [hmul a hab i, hmul a hab j, hmul b hbb i, hmul b hbb j]

/-- Extend a vector by a last coordinate. -/
noncomputable def append {n : ℕ} (z : E n) (c : ℝ) : E (n + 1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) (fun i ↦ z i) c)

@[simp] theorem append_castSucc {n : ℕ} (z : E n) (c : ℝ) (i : Fin n) :
    append z c i.castSucc = z i := by
  change Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) (fun j ↦ z j) c i.castSucc = z i
  simp

@[simp] theorem append_last {n : ℕ} (z : E n) (c : ℝ) :
    append z c (Fin.last n) = c := by
  change Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) (fun j ↦ z j) c (Fin.last n) = c
  simp

theorem norm_append_sq {n : ℕ} (z : E n) (c : ℝ) :
    ‖append z c‖ ^ 2 = ‖z‖ ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq z]
  simp

@[simp] theorem norm_append_zero {n : ℕ} (z : E n) : ‖append z 0‖ = ‖z‖ := by
  have h := norm_append_sq z 0
  nlinarith [norm_nonneg (append z 0), norm_nonneg z]

theorem append_sub {n : ℕ} (x y : E n) (a b : ℝ) :
    append x a - append y b = append (x - y) (a - b) := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [PiLp.sub_apply]

end Mo153842
end

section

namespace Mo153842

/-- Each complete round of n rotations stretches all n tangent coordinates equally. -/
structure Corrugation (n : ℕ) where
  hn : 0 < n
  w : Wave
  q : ℝ
  R : ℝ
  q_gt : 1 < q
  R_ge : 4 ≤ R
  q_pow : q ^ n = w.stretch
  product_ge : 1 ≤ (R - 1) * (q - 1)

namespace Corrugation

variable {n : ℕ} (C : Corrugation n)

theorem R_gt : 1 < C.R := by linarith [C.R_ge]

theorem q_le : C.q ≤ 2 := by
  calc
    C.q = C.q ^ 1 := (pow_one _).symm
    _ ≤ C.q ^ n := pow_le_pow_right₀ C.q_gt.le C.hn
    _ ≤ 2 := C.q_pow ▸ C.w.stretch_le

def stepAxis (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ C.hn⟩

noncomputable def weight (k : ℕ) (i : Fin n) : ℝ :=
  C.w.stretch ^ (k / n) * (if i.val < k % n then C.w.stretch else 1)

@[simp] theorem weight_zero (i : Fin n) : C.weight 0 i = 1 := by simp [weight]

theorem weight_succ (k : ℕ) (i : Fin n) :
    C.weight (k + 1) i =
      if i = C.stepAxis k then C.w.stretch * C.weight k i else C.weight k i := by
  have hm := Nat.mod_lt k C.hn
  have hd := Nat.div_add_mod k n
  have hix : i = C.stepAxis k ↔ i.val = k % n := Fin.ext_iff
  by_cases h : k % n + 1 < n
  · have H : (k + 1) / n = k / n ∧ (k + 1) % n = k % n + 1 :=
      (Nat.div_mod_unique C.hn).mpr ⟨by omega, h⟩
    rw [weight, H.1, H.2]
    simp only [hix]
    rcases lt_trichotomy i.val (k % n) with hh | hh | hh
    · simp [weight, hh, hh.ne, show i.val < k % n + 1 by omega]
    · simp [weight, hh, mul_comm]
    · simp [weight, hh.ne', hh.not_gt, show ¬ i.val < k % n + 1 by omega]
  · have hb : k % n + 1 = n := by omega
    have H : (k + 1) / n = k / n + 1 ∧ (k + 1) % n = 0 :=
      (Nat.div_mod_unique C.hn).mpr ⟨by rw [mul_add, mul_one]; omega, by omega⟩
    rw [weight, H.1, H.2]
    simp only [hix]
    by_cases hh : i.val = k % n
    · simp [weight, hh, pow_succ, mul_comm]
    · have ht : i.val < k % n := by have := i.isLt; omega
      simp [weight, hh, ht, pow_succ]

theorem weight_bounds (k : ℕ) (i : Fin n) :
    C.q ^ k / 2 ≤ C.weight k i ∧ C.weight k i ≤ 2 * C.q ^ k := by
  let a := C.w.stretch ^ (k / n)
  have ha : 0 ≤ a := by dsimp [a]; exact pow_nonneg (by linarith [C.w.stretch_gt]) _
  have hpow : C.q ^ k = a * C.q ^ (k % n) := by
    calc
      _ = C.q ^ (n * (k / n) + k % n) := by rw [Nat.div_add_mod]
      _ = _ := by rw [pow_add, pow_mul, C.q_pow]
  have H : 1 ≤ C.q ^ (k % n) ∧ C.q ^ (k % n) ≤ 2 :=
    ⟨one_le_pow₀ C.q_gt.le, (pow_le_pow_right₀ C.q_gt.le (Nat.mod_lt _ C.hn).le).trans
      (C.q_pow ▸ C.w.stretch_le)⟩
  have H' : a ≤ C.weight k i ∧ C.weight k i ≤ 2 * a := by
    change a ≤ a * _ ∧ a * _ ≤ 2 * a
    split_ifs
    · exact ⟨le_mul_of_one_le_right ha C.w.stretch_gt.le,
        mul_comm 2 a ▸ mul_le_mul_of_nonneg_left C.w.stretch_le ha⟩
    · rw [mul_one]; constructor <;> linarith
  constructor
  · rw [hpow]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by
      calc
        _ ≤ a * 2 := mul_le_mul_of_nonneg_left H.2 ha
        _ ≤ _ := mul_le_mul_of_nonneg_right H'.1 (by norm_num))
  · rw [hpow]
    exact H'.2.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ha H.1) (by norm_num))

noncomputable def scale (k : ℕ) (z : E n) : E n :=
  WithLp.toLp 2 (fun i ↦ C.weight k i * z i)

@[simp] theorem scale_apply (k : ℕ) (z : E n) (i : Fin n) :
    C.scale k z i = C.weight k i * z i := rfl

@[simp] theorem scale_zero (z : E n) : C.scale 0 z = z := by ext; simp

theorem norm_scale (k : ℕ) (z : E n) :
    C.q ^ k / 2 * ‖z‖ ≤ ‖C.scale k z‖ ∧ ‖C.scale k z‖ ≤ 2 * C.q ^ k * ‖z‖ := by
  have hq : 0 < C.q := zero_lt_one.trans C.q_gt
  have hq' : 0 ≤ C.q ^ k := pow_nonneg hq.le _
  have aux (a : ℝ) :
      (a * ‖z‖) ^ 2 = ∑ i : Fin n, (a * z i) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    simp only [mul_pow]
  have ha (i : Fin n) : 0 ≤ C.weight k i :=
    (by positivity : 0 ≤ C.q ^ k / 2).trans (C.weight_bounds k i).1
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
    rw [aux, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    have H := mul_le_mul_of_nonneg_right (C.weight_bounds k i).1 (abs_nonneg (z i))
    have H' := (sq_le_sq₀ (by positivity) (mul_nonneg (ha i) (abs_nonneg _))).2 H
    simpa [mul_pow, sq_abs] using H'
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [aux, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    have H := mul_le_mul_of_nonneg_right (C.weight_bounds k i).2 (abs_nonneg (z i))
    have H' := (sq_le_sq₀ (mul_nonneg (ha i) (abs_nonneg _)) (by positivity)).2 H
    simpa [mul_pow, sq_abs] using H'

noncomputable def phase (k : ℕ) (x : E n) : ℝ := C.R ^ k * x (C.stepAxis k)

noncomputable def frame (C : Corrugation n) : ℕ → E n → E (n + 1) →ₗ[ℝ] E (n + 1)
  | 0, _ => LinearMap.id
  | k + 1, x =>
      (frame C k x).comp (rotate (C.stepAxis k).castSucc (Fin.last n) (C.w.angle (C.phase k x)))

@[simp] theorem norm_frame (k : ℕ) (x : E n) (v : E (n + 1)) : ‖C.frame k x v‖ = ‖v‖ := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [frame, LinearMap.comp_apply, ih]
    exact norm_rotate (Fin.castSucc_ne_last _) _ _

theorem phase_bound (k : ℕ) (x y : E n) :
    |C.phase k y - C.phase k x| ≤ C.R ^ k * ‖y - x‖ := by
  have hR : 0 ≤ C.R := by linarith [C.R_ge]
  rw [phase, phase, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hR _)]
  exact mul_le_mul_of_nonneg_left (abs_coord_le_norm (y - x) (C.stepAxis k)) (pow_nonneg hR _)

theorem norm_frame_diff (k : ℕ) (x y : E n) (v : E (n + 1)) :
    ‖C.frame k y v - C.frame k x v‖ ≤ C.R ^ k / (C.R - 1) * ‖y - x‖ * ‖v‖ := by
  have hR : 1 < C.R := C.R_gt
  have hR' : 0 < C.R := zero_lt_one.trans hR
  induction k generalizing v with
  | zero => simpa [frame] using
      (show 0 ≤ C.R ^ 0 / (C.R - 1) * ‖y - x‖ * ‖v‖ by positivity)
  | succ k ih =>
    let u := rotate (C.stepAxis k).castSucc (Fin.last n) (C.w.angle (C.phase k y)) v
    let z := rotate (C.stepAxis k).castSucc (Fin.last n) (C.w.angle (C.phase k x)) v
    have hz : ‖z‖ = ‖v‖ := norm_rotate (Fin.castSucc_ne_last _) _ _
    have hu : ‖u - z‖ ≤ C.R ^ k * ‖y - x‖ * ‖v‖ := by
      have h := C.w.angle_lip (C.phase k x) (C.phase k y)
      have h' := C.phase_bound k x y
      have hh : 4 * |C.w.angle (C.phase k y) - C.w.angle (C.phase k x)| ≤ C.R ^ k * ‖y - x‖ := by
        linarith
      exact (norm_rotate_sub_rotate ..).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    have he : C.R ^ k + C.R ^ k / (C.R - 1) = C.R ^ (k + 1) / (C.R - 1) := by
      rw [pow_succ]
      field_simp [sub_ne_zero.mpr hR.ne']
      ring
    change ‖C.frame k y u - C.frame k x z‖ ≤ _
    calc
      _ ≤ ‖C.frame k y u - C.frame k y z‖ + ‖C.frame k y z - C.frame k x z‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ C.R ^ k * ‖y - x‖ * ‖v‖ + C.R ^ k / (C.R - 1) * ‖y - x‖ * ‖v‖ := by
        rw [← map_sub, norm_frame]
        exact add_le_add hu (by simpa only [hz] using ih z)
      _ = _ := by rw [← add_mul, ← add_mul, he]

noncomputable def star (k : ℕ) (t : ℝ) : E (n + 1) :=
  pair (C.stepAxis k).castSucc (Fin.last n) (C.w.tang t) (C.w.orth t)

noncomputable def starTangent (k : ℕ) (t : ℝ) : E (n + 1) :=
  pair (C.stepAxis k).castSucc (Fin.last n)
    (C.w.stretch * Real.cos (C.w.angle t) - 1) (C.w.stretch * Real.sin (C.w.angle t))

theorem star_bound (k : ℕ) (t : ℝ) : ‖C.star k t‖ ≤ 1 / 100 :=
  (norm_pair_le ..).trans (C.w.bounded t)

theorem star_error (k : ℕ) (t s : ℝ) :
    ‖C.star k s - C.star k t - (s - t) • C.starTangent k t‖ ≤ (1 / 100) * |s - t| ^ 2 := by
  have he : C.star k s - C.star k t - (s - t) • C.starTangent k t =
      pair (C.stepAxis k).castSucc (Fin.last n)
        (C.w.tang s - C.w.tang t - (C.w.stretch * Real.cos (C.w.angle t) - 1) * (s - t))
        (C.w.orth s - C.w.orth t - C.w.stretch * Real.sin (C.w.angle t) * (s - t)) := by
    ext i
    simp only [star, starTangent, pair, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul]
    ring
  rw [he]
  exact (norm_pair_le ..).trans (C.w.error t s)

noncomputable def move (k : ℕ) (x : E n) : E (n + 1) :=
  (C.weight k (C.stepAxis k) / C.R ^ k) • C.frame k x (C.star k (C.phase k x))

noncomputable def stage (C : Corrugation n) : ℕ → E n → E (n + 1)
  | 0, x => append x 0
  | k + 1, x => stage C k x + C.move k x

noncomputable def model (k : ℕ) (x z : E n) : E (n + 1) :=
  C.frame k x (append (C.scale k z) 0)

theorem model_norm (k : ℕ) (x z : E n) :
    C.q ^ k / 2 * ‖z‖ ≤ ‖C.model k x z‖ ∧ ‖C.model k x z‖ ≤ 2 * C.q ^ k * ‖z‖ := by
  simpa [model] using C.norm_scale k z

theorem model_succ (k : ℕ) (x z : E n) :
    C.model (k + 1) x z = C.model k x z +
      (C.weight k (C.stepAxis k) * z (C.stepAxis k)) •
        C.frame k x (C.starTangent k (C.phase k x)) := by
  let i := C.stepAxis k
  let j := i.castSucc
  let l := Fin.last n
  let a := C.w.angle (C.phase k x)
  have hij : j ≠ l := Fin.castSucc_ne_last i
  have h :
      rotate j l a (append (C.scale (k + 1) z) 0) =
        append (C.scale k z) 0 +
          (C.weight k i * z i) • C.starTangent k (C.phase k x) := by
    ext t
    refine Fin.lastCases ?_ (fun p ↦ ?_) t
    · change rotate j l a (append (C.scale (k + 1) z) 0) l = _
      rw [rotate_coord_right hij]
      simp [PiLp.add_apply, PiLp.smul_apply, starTangent, pair, hij.symm, weight_succ,
        j, l, i, a]
      ring
    · by_cases hp : p = i
      · subst p
        change rotate j l a (append (C.scale (k + 1) z) 0) j = _
        rw [rotate_coord_left hij]
        simp [PiLp.add_apply, PiLp.smul_apply, starTangent, pair, hij, weight_succ, j, l, i, a]
        ring
      · have hp' : p.castSucc ≠ j := fun he ↦ hp (Fin.castSucc_injective n he)
        rw [rotate_coord_other hp' (Fin.castSucc_ne_last p)]
        simp [PiLp.add_apply, PiLp.smul_apply, starTangent, pair, hp', weight_succ, hp,
          Fin.castSucc_ne_last, j, i]
  change C.frame k x (rotate j l a (append (C.scale (k + 1) z) 0)) = _
  rw [h, map_add, map_smul]
  rfl

end Corrugation
end Mo153842
end

section

open Filter Set Topology

namespace Mo153842
namespace Corrugation

variable {n : ℕ} (C : Corrugation n)

theorem move_bound (k : ℕ) (x : E n) :
    ‖C.move k x‖ ≤ (1 / 50) * (C.q / C.R) ^ k := by
  have hR : 0 < C.R := zero_lt_one.trans C.R_gt
  have hq : 0 < C.q := zero_lt_one.trans C.q_gt
  have hw := C.weight_bounds k (C.stepAxis k)
  have hw₀ : 0 ≤ C.weight k (C.stepAxis k) := (by positivity : 0 ≤ C.q ^ k / 2).trans hw.1
  rw [move, norm_smul, norm_frame, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hw₀ (pow_nonneg hR.le _))]
  calc
    _ ≤ (2 * C.q ^ k / C.R ^ k) * (1 / 100) :=
      mul_le_mul (div_le_div_of_nonneg_right hw.2 (pow_nonneg hR.le _))
        (C.star_bound k _) (norm_nonneg _) (by positivity)
    _ = _ := by rw [div_pow]; ring

theorem remainder_step (k : ℕ) (x y : E n) :
    ‖C.move k y - C.move k x -
      (C.weight k (C.stepAxis k) * (y - x) (C.stepAxis k)) •
        C.frame k x (C.starTangent k (C.phase k x))‖ ≤
      (1 / 50) * C.q ^ k * (C.R ^ k * ‖y - x‖ ^ 2 + ‖y - x‖ / (C.R - 1)) := by
  let K := C.R ^ k
  let δ := ‖y - x‖
  let m := C.weight k (C.stepAxis k)
  let u := C.star k (C.phase k x)
  let v := C.star k (C.phase k y)
  let t := C.starTangent k (C.phase k x)
  let Δ := C.phase k y - C.phase k x
  have hK : 0 < K := pow_pos (zero_lt_one.trans C.R_gt) _
  have hR : 0 < C.R - 1 := sub_pos.mpr C.R_gt
  have hq : 0 < C.q := zero_lt_one.trans C.q_gt
  have hm : 0 ≤ m := (by positivity : 0 ≤ C.q ^ k / 2).trans (C.weight_bounds ..).1
  have hδ : 0 ≤ δ := norm_nonneg _
  have hΔ : |Δ| ≤ K * δ := C.phase_bound k x y
  have hmΔ : m / K * Δ = m * (y - x) (C.stepAxis k) := by
    have h : Δ = K * (y - x) (C.stepAxis k) := by
      change K * y (C.stepAxis k) - K * x (C.stepAxis k) = _
      rw [PiLp.sub_apply, mul_sub]
    rw [h]
    field_simp
  have he₁ : ‖C.frame k x (v - u - Δ • t)‖ ≤ (1 / 100) * (K * δ) ^ 2 := by
    rw [norm_frame]
    exact (C.star_error k (C.phase k x) (C.phase k y)).trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hΔ) (by norm_num))
  have he₂ : ‖C.frame k y v - C.frame k x v‖ ≤ K / (C.R - 1) * δ * (1 / 100) := by
    exact (C.norm_frame_diff k x y v).trans
      (mul_le_mul_of_nonneg_left (C.star_bound k _) (by positivity))
  have he : C.move k y - C.move k x -
      (m * (y - x) (C.stepAxis k)) • C.frame k x t =
      (m / K) • (C.frame k x (v - u - Δ • t) + (C.frame k y v - C.frame k x v)) := by
    change (m / K) • C.frame k y v - (m / K) • C.frame k x u -
      (m * (y - x) (C.stepAxis k)) • C.frame k x t = _
    simp only [map_sub, map_smul, smul_add, smul_sub, smul_smul, hmΔ]
    abel
  change ‖C.move k y - C.move k x -
      (m * (y - x) (C.stepAxis k)) • C.frame k x t‖ ≤ _
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm hK.le)]
  calc
    _ ≤ (m / K) * ((1 / 100) * (K * δ) ^ 2 + K / (C.R - 1) * δ * (1 / 100)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add he₁ he₂)) (by positivity)
    _ ≤ (2 * C.q ^ k / K) * ((1 / 100) * (K * δ) ^ 2 + K / (C.R - 1) * δ * (1 / 100)) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (C.weight_bounds k _).2 hK.le) (by positivity)
    _ = _ := by
      change _ = (1 / 50) * C.q ^ k * (K * δ ^ 2 + δ / (C.R - 1))
      field_simp
      ring

noncomputable def budget (k : ℕ) (δ : ℝ) : ℝ :=
  (1 / 50) * ((C.q * C.R) ^ k / (C.q * C.R - 1) * δ ^ 2 +
    C.q ^ k / (C.q - 1) * (δ / (C.R - 1)))

theorem geom_step (a : ℝ) (ha : 1 < a) (k : ℕ) :
    a ^ k / (a - 1) + a ^ k = a ^ (k + 1) / (a - 1) := by
  have h : 0 < a - 1 := sub_pos.mpr ha
  rw [pow_succ]
  field_simp
  ring

theorem budget_succ (k : ℕ) (δ : ℝ) :
    C.budget (k + 1) δ =
      C.budget k δ + (1 / 50) * C.q ^ k * (C.R ^ k * δ ^ 2 + δ / (C.R - 1)) := by
  have hm : 1 < C.q * C.R := by
    have h := mul_pos (sub_pos.mpr C.q_gt) (sub_pos.mpr C.R_gt)
    nlinarith [C.q_gt, C.R_gt]
  unfold budget
  rw [← geom_step _ hm k, ← geom_step _ C.q_gt k, mul_pow]
  ring

theorem approx (k : ℕ) (x y : E n) :
    ‖C.stage k y - C.stage k x - C.model k x (y - x)‖ ≤ C.budget k ‖y - x‖ := by
  have hq := C.q_gt
  have hR := C.R_gt
  have h₁ : 0 < C.q - 1 := sub_pos.mpr hq
  have h₂ : 0 < C.R - 1 := sub_pos.mpr hR
  have h₃ : 0 < C.q * C.R - 1 := by nlinarith [mul_pos h₁ h₂]
  induction k with
  | zero =>
    simpa [stage, model, frame, append_sub] using
      (show 0 ≤ C.budget 0 ‖y - x‖ by unfold budget; positivity)
  | succ k ih =>
    rw [budget_succ, model_succ, stage, stage]
    have he :
        C.stage k y + C.move k y - (C.stage k x + C.move k x) -
            (C.model k x (y - x) +
              (C.weight k (C.stepAxis k) * (y - x) (C.stepAxis k)) •
                C.frame k x (C.starTangent k (C.phase k x))) =
          (C.stage k y - C.stage k x - C.model k x (y - x)) +
            (C.move k y - C.move k x -
              (C.weight k (C.stepAxis k) * (y - x) (C.stepAxis k)) •
                C.frame k x (C.starTangent k (C.phase k x))) := by abel
    rw [he]
    exact (norm_add_le ..).trans (add_le_add ih (C.remainder_step k x y))

theorem budget_le (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hscale : C.R ^ k * δ ≤ C.R) :
    C.budget k δ ≤ (3 / 50) * C.q ^ k * δ := by
  have hq : 0 < C.q := zero_lt_one.trans C.q_gt
  have hR : 0 < C.R := zero_lt_one.trans C.R_gt
  have hp : 0 < C.q * C.R - 1 := by
    nlinarith [C.R_ge, mul_pos (sub_pos.mpr C.q_gt) hR]
  have h₁ : (C.q * C.R) ^ k / (C.q * C.R - 1) * δ ^ 2 ≤ 2 * (C.q ^ k * δ) := by
    have hh : C.R ^ k * δ / (C.q * C.R - 1) ≤ 2 :=
      (div_le_iff₀ hp).2 (hscale.trans (by
        nlinarith [C.R_ge, mul_pos (sub_pos.mpr C.q_gt) hR]))
    calc
      _ = (C.R ^ k * δ / (C.q * C.R - 1)) * (C.q ^ k * δ) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  have h₂ : C.q ^ k / (C.q - 1) * (δ / (C.R - 1)) ≤ C.q ^ k * δ := by
    calc
      _ = (C.q ^ k * δ) / ((C.R - 1) * (C.q - 1)) := by rw [div_mul_div_comm]; ring
      _ ≤ _ := div_le_self (by positivity) C.product_ge
  unfold budget
  nlinarith only [h₁, h₂]

theorem stage_separation (k : ℕ) (x y : E n) (hscale : C.R ^ k * dist x y ≤ C.R) :
    (22 / 50) * C.q ^ k * dist x y ≤ dist (C.stage k x) (C.stage k y) ∧
      dist (C.stage k x) (C.stage k y) ≤ (103 / 50) * C.q ^ k * dist x y := by
  have he : ‖y - x‖ = dist x y := by rw [dist_comm, dist_eq_norm]
  have hab := (C.approx k x y).trans (C.budget_le k (norm_nonneg _) (he ▸ hscale))
  have hb := C.model_norm k x (y - x)
  have hdis := abs_le.mp ((abs_norm_sub_norm_le
    (C.stage k y - C.stage k x) (C.model k x (y - x))).trans hab)
  rw [he] at hb hdis
  have he' : ‖C.stage k y - C.stage k x‖ = dist (C.stage k x) (C.stage k y) := by
    rw [dist_comm, dist_eq_norm]
  rw [he'] at hdis
  exact ⟨by linarith [hb.1, hdis.1], by linarith [hb.2, hdis.2]⟩

noncomputable def build (n : ℕ) (hn : 0 < n) : Corrugation n := by
  let q := wave.stretch ^ ((n : ℝ)⁻¹)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 1 < q := Real.one_lt_rpow wave.stretch_gt (inv_pos.mpr hn')
  let R := 4 + (q - 1)⁻¹
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  refine ⟨hn, wave, q, R, hq, ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_right (inv_nonneg.mpr hq'.le)
  · change (wave.stretch ^ ((n : ℝ)⁻¹)) ^ n = wave.stretch
    rw [← Real.rpow_natCast, Real.rpow_inv_rpow (by linarith [wave.stretch_gt]) hn'.ne']
  · change 1 ≤ (4 + (q - 1)⁻¹ - 1) * (q - 1)
    have he : (q - 1)⁻¹ * (q - 1) = 1 := inv_mul_cancel₀ hq'.ne'
    nlinarith only [he, hq']

theorem local_bounds (C : Corrugation n) :
    ∃ (s : ℝ) (F : E n → E (n + 1)), 0 < s ∧ s < 1 ∧
      ∀ x y, dist x y ≤ 1 →
        (1 / 4) * dist x y ^ s ≤ dist (F x) (F y) ∧ dist (F x) (F y) ≤ 6 * dist x y ^ s := by
  have hR := C.R_gt
  have hq := C.q_gt
  have hR₀ : 0 < C.R := zero_lt_one.trans hR
  have hq₀ : 0 < C.q := zero_lt_one.trans hq
  have hqr : C.q / C.R ≤ 1 / 2 := (div_le_iff₀ hR₀).2 (by linarith [C.q_le, C.R_ge])
  have hqr₁ : C.q / C.R < 1 := by linarith
  have hstep (x : E n) (k : ℕ) :
      dist (C.stage k x) (C.stage (k + 1) x) ≤ (1 / 50) * (C.q / C.R) ^ k := by
    rw [dist_comm, dist_eq_norm, stage, add_sub_cancel_left]
    exact C.move_bound k x
  let F (x : E n) := limUnder atTop (fun k ↦ C.stage k x)
  have hF (x : E n) : Tendsto (fun k ↦ C.stage k x) atTop (𝓝 (F x)) :=
    (cauchySeq_of_le_geometric _ _ hqr₁ (hstep x)).tendsto_limUnder
  have htail (k : ℕ) (x : E n) :
      dist (C.stage k x) (F x) ≤ (1 / 25) * (C.q / C.R) ^ k := by
    apply (dist_le_of_le_geometric_of_tendsto _ _ hqr₁ (hstep x) (hF x) k).trans
    apply (div_le_iff₀ (sub_pos.mpr hqr₁)).2
    have h := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - C.q / C.R by linarith)
      (show 0 ≤ (C.q / C.R) ^ k by positivity)
    nlinarith only [h]
  let p : ℝ := Real.log C.q / Real.log C.R
  have hp₀ : 0 < p := div_pos (Real.log_pos hq) (Real.log_pos hR)
  have hp₁ : p < 1 := (div_lt_one (Real.log_pos hR)).2
    (Real.strictMonoOn_log hq₀ hR₀ (by linarith [C.q_le, C.R_ge]))
  have hp : C.R ^ p = C.q := by
    rw [Real.rpow_def_of_pos hR₀]
    change Real.exp (Real.log C.R * (Real.log C.q / Real.log C.R)) = C.q
    rw [mul_div_cancel₀ _ (Real.log_pos hR).ne', Real.exp_log hq₀]
  let s := 1 - p
  have hs : 0 < s := by dsimp [s]; linarith
  refine ⟨s, F, hs, by dsimp [s]; linarith, fun x y hd ↦ ?_⟩
  by_cases he : x = y
  · simp [he, Real.zero_rpow hs.ne']
  let δ := dist x y
  have hδ : 0 < δ := dist_pos.mpr he
  have hExists : ∃ k : ℕ, 1 ≤ C.R ^ k * δ := by
    obtain ⟨k, hk⟩ := ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hR)) δ⁻¹).exists
    exact ⟨k, (inv_mul_cancel₀ hδ.ne').symm.le.trans (mul_le_mul_of_nonneg_right hk hδ.le)⟩
  let k := Nat.find hExists
  have hk₁ : 1 ≤ C.R ^ k * δ := Nat.find_spec hExists
  have hk₂ : C.R ^ k * δ ≤ C.R := by
    rcases eq_or_ne k 0 with hk | hk
    · rw [hk, pow_zero, one_mul]
      exact hd.trans hR.le
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hb : ¬ 1 ≤ C.R ^ j * δ := Nat.find_min hExists (show j < k by omega)
      rw [hj, pow_succ, mul_right_comm]
      exact mul_le_of_le_one_left hR₀.le (lt_of_not_ge hb).le
  have hqk : (C.R ^ k) ^ p = C.q ^ k := by
    rw [← Real.rpow_natCast_mul hR₀.le, mul_comm (k : ℝ), Real.rpow_mul_natCast hR₀.le, hp]
  have hpowers : 1 ≤ C.q ^ k * δ ^ p ∧ C.q ^ k * δ ^ p ≤ C.q := by
    have hpow := And.intro (Real.rpow_le_rpow zero_le_one hk₁ hp₀.le)
      (Real.rpow_le_rpow (show 0 ≤ C.R ^ k * δ by positivity) hk₂ hp₀.le)
    simpa only [Real.one_rpow, Real.mul_rpow (pow_nonneg hR₀.le _) hδ.le, hqk, hp] using hpow
  have hsplit : δ ^ s * δ ^ p = δ := by
    rw [← Real.rpow_add hδ, show s + p = 1 by dsimp [s]; ring, Real.rpow_one]
  have hscale : δ ^ s ≤ C.q ^ k * δ ∧ C.q ^ k * δ ≤ 2 * δ ^ s := by
    have hh := mul_le_mul_of_nonneg_right hpowers.1 (Real.rpow_nonneg hδ.le s)
    have hh' := mul_le_mul_of_nonneg_right (hpowers.2.trans C.q_le) (Real.rpow_nonneg hδ.le s)
    rw [mul_assoc, mul_comm (δ ^ p) (δ ^ s), hsplit, one_mul] at hh
    rw [mul_assoc, mul_comm (δ ^ p) (δ ^ s), hsplit] at hh'
    exact ⟨hh, hh'⟩
  have ht (z : E n) : dist (C.stage k z) (F z) ≤ (1 / 25) * C.q ^ k * δ := by
    have hb : (C.R ^ k)⁻¹ ≤ δ := (inv_le_iff_one_le_mul₀' (pow_pos hR₀ k)).2 hk₁
    refine (htail k z).trans ?_
    rw [div_pow]
    simp only [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hsep := C.stage_separation k x y hk₂
  have H₁ := dist_triangle4 (C.stage k x) (F x) (F y) (C.stage k y)
  have H₂ := dist_triangle4 (F x) (C.stage k x) (C.stage k y) (F y)
  rw [dist_comm (F y) (C.stage k y)] at H₁
  rw [dist_comm (F x) (C.stage k x)] at H₂
  have hL : (1 / 4) * (C.q ^ k * δ) ≤ dist (F x) (F y) := by
    nlinarith [ht x, ht y, H₁, hsep.1, mul_nonneg (pow_nonneg hq₀.le k) hδ.le]
  have hU : dist (F x) (F y) ≤ 3 * (C.q ^ k * δ) := by
    nlinarith [ht x, ht y, H₂, hsep.2, mul_nonneg (pow_nonneg hq₀.le k) hδ.le]
  constructor
  · exact (mul_le_mul_of_nonneg_left hscale.1 (by norm_num)).trans hL
  · exact hU.trans (by linarith [hscale.2])

end Corrugation
end Mo153842
end

section

open Filter Set Metric Topology

namespace Mo153842

/-- A local pair of estimates on a normed vector space gives a pair of global estimates
by taking a cluster point of rescaled maps in a compact product. -/
theorem globalize {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
    {s a b : ℝ} (hb : 0 ≤ b) {f : X → Y}
    (hf : ∀ x y, dist x y ≤ 1 →
      a * dist x y ^ s ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ b * dist x y ^ s) :
    ∃ g : X → Y, ∀ x y,
      a * dist x y ^ s ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ b * dist x y ^ s := by
  let T : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  have hT (k : ℕ) : 0 < T k := by dsimp [T]; positivity
  let g (k : ℕ) (x : X) : Y :=
    if ‖x‖ ≤ T k then (T k ^ s) • (f ((T k)⁻¹ • x) - f 0) else 0
  have hzero (k : ℕ) : g k 0 = 0 := by simp [g, (hT k).le]
  have hg (k : ℕ) (x y : X) (hx : ‖x‖ ≤ T k) (hy : ‖y‖ ≤ T k) (hxy : dist x y ≤ T k) :
      a * dist x y ^ s ≤ dist (g k x) (g k y) ∧
        dist (g k x) (g k y) ≤ b * dist x y ^ s := by
    have hscale : dist ((T k)⁻¹ • x) ((T k)⁻¹ • y) = dist x y / T k := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hT k)), div_eq_inv_mul]
    have hp : 0 < T k ^ s := Real.rpow_pos_of_pos (hT k) _
    have hscale' : dist (g k x) (g k y) =
        T k ^ s * dist (f ((T k)⁻¹ • x)) (f ((T k)⁻¹ • y)) := by
      simp [g, hx, hy, dist_smul₀, Real.norm_eq_abs, abs_of_pos hp]
    have hcancel : T k ^ s * (dist x y / T k) ^ s = dist x y ^ s := by
      rw [Real.div_rpow dist_nonneg (hT k).le, mul_div_cancel₀ _ hp.ne']
    have hcut : dist ((T k)⁻¹ • x) ((T k)⁻¹ • y) ≤ 1 := by
      rw [hscale, div_le_one (hT k)]; exact hxy
    have h := hf ((T k)⁻¹ • x) ((T k)⁻¹ • y) hcut
    rw [hscale] at h
    rw [hscale']
    constructor
    · calc
        _ = T k ^ s * (a * (dist x y / T k) ^ s) := by rw [mul_left_comm, hcancel]
        _ ≤ _ := mul_le_mul_of_nonneg_left h.1 hp.le
    · calc
        _ ≤ T k ^ s * (b * (dist x y / T k) ^ s) := mul_le_mul_of_nonneg_left h.2 hp.le
        _ = _ := by rw [mul_left_comm, hcancel]
  let S : Set (X → Y) := {G | ∀ x, G x ∈ closedBall 0 (b * ‖x‖ ^ s)}
  have hS : IsCompact S := isCompact_pi_infinite (fun x : X ↦ isCompact_closedBall (0 : Y) (b * ‖x‖ ^ s))
  have hmem (k : ℕ) : g k ∈ S := by
    intro x
    apply mem_closedBall.mpr
    by_cases hx : ‖x‖ ≤ T k
    · have h := (hg k x 0 hx (by simpa using (hT k).le) (by simpa using hx)).2
      simpa [hzero] using h
    · have hz : g k x = 0 := if_neg hx
      rw [hz, dist_self]
      positivity
  have hmem' : map g atTop ≤ 𝓟 S :=
    le_principal_iff.mpr (show ∀ᶠ k in atTop, g k ∈ S from Eventually.of_forall hmem)
  obtain ⟨G, -, hG⟩ := hS.exists_clusterPt hmem'
  refine ⟨G, fun x y ↦ ?_⟩
  let D : Set (X → Y) :=
    {G | a * dist x y ^ s ≤ dist (G x) (G y) ∧ dist (G x) (G y) ≤ b * dist x y ^ s}
  have hcont : Continuous (fun G : X → Y ↦ dist (G x) (G y)) :=
    (continuous_apply x).dist (continuous_apply y)
  have hD : IsClosed D := (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hscale : ∀ᶠ k in atTop, max (max ‖x‖ ‖y‖) (dist x y) ≤ T k :=
    (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))) _
  exact hD.mem_of_mapClusterPt (show MapClusterPt G atTop g from hG) (hscale.mono fun k hk ↦
    hg k x y ((le_max_left ..).trans ((le_max_left ..).trans hk))
      ((le_max_right ..).trans ((le_max_left ..).trans hk)) ((le_max_right ..).trans hk))

theorem continuous_of_rpow_upper {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hf : ∀ x y, dist (f x) (f y) ≤ b * dist x y ^ s) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have h := div_pos hε hb
  refine ⟨(ε / b) ^ s⁻¹, Real.rpow_pos_of_pos h _, fun y hy ↦ ?_⟩
  have hp := Real.rpow_lt_rpow dist_nonneg hy hs
  rw [Real.rpow_inv_rpow h.le hs.ne'] at hp
  have he : b * (ε / b) = ε := by field_simp [hb.ne']
  exact (hf y x).trans_lt ((mul_lt_mul_of_pos_left hp hb).trans_eq he)

/-- On a real normed space, a global power upper bound of exponent greater than one
forces a map to be constant. Bisecting a segment improves the constant geometrically. -/
theorem eq_of_superlinear {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MetricSpace X] {g : Y → X} {s b : ℝ} (hs : 1 < s) (_hb : 0 ≤ b)
    (hg : ∀ x y, dist (g x) (g y) ≤ b * dist x y ^ s) (x y : Y) : g x = g y := by
  let r : ℝ := 2 * (1 / 2 : ℝ) ^ s
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hs
    rw [Real.rpow_one] at h
    dsimp [r]
    linarith
  have hdec (k : ℕ) (x y : Y) : dist (g x) (g y) ≤ b * r ^ k * dist x y ^ s := by
    induction k generalizing x y with
    | zero => simpa using hg x y
    | succ k ih =>
      let z := midpoint ℝ x y
      have H₁ : dist x z = (1 / 2 : ℝ) * dist x y := by
        rw [show z = midpoint ℝ x y from rfl, dist_left_midpoint, Real.norm_ofNat, one_div]
      have H₂ : dist z y = (1 / 2 : ℝ) * dist x y := by
        rw [show z = midpoint ℝ x y from rfl, dist_midpoint_right, Real.norm_ofNat, one_div]
      calc
        _ ≤ dist (g x) (g z) + dist (g z) (g y) := dist_triangle ..
        _ ≤ _ := add_le_add (ih x z) (ih z y)
        _ = _ := by
          rw [H₁, H₂, Real.mul_rpow (by norm_num) dist_nonneg, pow_succ]
          dsimp [r]
          ring
  have ht : Tendsto (fun k : ℕ ↦ b * r ^ k * dist x y ^ s) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul b).mul_const (dist x y ^ s)
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun k ↦ hdec k x y))

theorem not_surjective_of_rpow_lower {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] {f : X → Y}
    {s a : ℝ} (hs : 0 < s) (hs' : s < 1) (ha : 0 < a)
    (hf : ∀ x y, a * dist x y ^ s ≤ dist (f x) (f y)) : ¬ Function.Surjective f := by
  intro H
  let g := Function.surjInv H
  have hfg (x : Y) : f (g x) = x := Function.rightInverse_surjInv H x
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
  have hg (u v : Y) : dist (g u) (g v) ≤ (a ^ s⁻¹)⁻¹ * dist u v ^ s⁻¹ := by
    have h : dist (g u) (g v) ^ s ≤ dist u v / a := (le_div_iff₀ ha).2 (by
      simpa only [mul_comm, hfg] using hf (g u) (g v))
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) h (inv_nonneg.mpr hs.le)
    rw [Real.rpow_rpow_inv dist_nonneg hs.ne', Real.div_rpow dist_nonneg ha.le, div_eq_inv_mul] at hh
    exact hh
  have he := eq_of_superlinear ((one_lt_inv₀ hs).2 hs') (by positivity) hg x y
  exact hxy (by rw [← hfg x, ← hfg y, he])

end Mo153842
end

section

open Set Metric Topology EuclideanGeometry
open scoped RealInnerProductSpace

namespace Mo153842

abbrev UnitSphere (n : ℕ) := sphere (0 : E (n + 1)) 1

noncomputable def pole (n : ℕ) : UnitSphere n :=
  ⟨axis (Fin.last n), by simp⟩

noncomputable def front {n : ℕ} (z : E (n + 1)) : E n :=
  WithLp.toLp 2 (fun i ↦ z i.castSucc)

theorem append_front {n : ℕ} (z : E (n + 1)) :
    append (front z) (z (Fin.last n)) = z := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · exact append_last ..
  · exact append_castSucc ..

theorem pole_eq_append (n : ℕ) : (pole n : E (n + 1)) = append 0 1 := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [pole]
  · simp [pole, Fin.castSucc_ne_last]

noncomputable def flatten {n : ℕ} (x : UnitSphere n) : E n :=
  front (inversion (pole n : E (n + 1)) 1 (x : E (n + 1)))

noncomputable def poleFactor {n : ℕ} (x : UnitSphere n) : ℝ := (dist x (pole n))⁻¹

theorem poleFactor_pos {n : ℕ} {x : UnitSphere n} (hx : x ≠ pole n) :
    0 < poleFactor x := inv_pos.mpr (dist_pos.mpr hx)

theorem poleFactor_dist {n : ℕ} (x : UnitSphere n) :
    poleFactor x = dist (inversion (pole n : E (n + 1)) 1 (x : E (n + 1))) (pole n) := by
  rw [dist_inversion_center]
  simp [poleFactor, one_div, Subtype.dist_eq]

/-- Inverting the punctured sphere in the unit sphere about its pole gives the
hyperplane whose last coordinate is one half. -/
theorem inversion_eq_flatten {n : ℕ} {x : UnitSphere n} (hx : x ≠ pole n) :
    inversion (pole n : E (n + 1)) 1 (x : E (n + 1)) = append (flatten x) (1 / 2) := by
  let p : E (n + 1) := pole n
  let z := inversion p 1 (x : E (n + 1))
  have hx' : (x : E (n + 1)) ≠ p := fun h ↦ hx (Subtype.ext h)
  have hp : ‖p‖ = 1 := norm_eq_of_mem_sphere (pole n)
  have hne : (0 : E (n + 1)) ≠ p := by
    intro h
    rw [← h, norm_zero] at hp
    exact zero_ne_one hp
  have hdp : dist (0 : E (n + 1)) p = 1 := by simpa [dist_comm] using hp
  have hx0 : dist (x : E (n + 1)) 0 = 1 := x.property
  have h0 : inversion p 1 (0 : E (n + 1)) = 0 := hdp ▸ inversion_dist_center p 0
  have hz : dist z p = dist z (0 : E (n + 1)) := by
    have h := (inversion_mem_perpBisector_inversion_iff one_ne_zero hx' hne).2 (hx0.trans hdp.symm)
    rw [h0] at h
    exact AffineSubspace.mem_perpBisector_iff_dist_eq.mp h
  have hs := congrArg (fun t : ℝ ↦ t ^ 2) hz
  have hinner : inner ℝ z p = z (Fin.last n) := by
    rw [real_inner_comm]
    simp [p, pole, axis, EuclideanSpace.inner_single_left]
  simp only [dist_eq_norm, sub_zero] at hs
  rw [norm_sub_sq_real, hp, hinner] at hs
  have hlast : z (Fin.last n) = 1 / 2 := by linarith
  change z = append (front z) (1 / 2)
  rw [← hlast, append_front]

theorem flatten_bounds {n : ℕ} {x : UnitSphere n} (hx : x ≠ pole n) :
    ‖flatten x‖ ≤ poleFactor x ∧ poleFactor x ≤ ‖flatten x‖ + 1 / 2 ∧
      1 / 2 ≤ poleFactor x := by
  have h : poleFactor x ^ 2 = ‖flatten x‖ ^ 2 + (1 / 2 : ℝ) ^ 2 := by
    rw [poleFactor_dist, inversion_eq_flatten hx, pole_eq_append n, dist_eq_norm,
      append_sub, sub_zero, norm_append_sq]
    norm_num
  have h₀ := (poleFactor_pos hx).le
  have h₁ := norm_nonneg (flatten x)
  refine ⟨(sq_le_sq₀ h₁ h₀).1 (by linarith), (sq_le_sq₀ h₀ (by positivity)).1 ?_,
    (sq_le_sq₀ (by norm_num) h₀).1 (by nlinarith [sq_nonneg ‖flatten x‖])⟩
  nlinarith only [h, h₁]

theorem dist_flatten {n : ℕ} {x y : UnitSphere n} (hx : x ≠ pole n) (hy : y ≠ pole n) :
    dist (flatten x) (flatten y) = poleFactor x * poleFactor y * dist x y := by
  have hx' : (x : E (n + 1)) ≠ (pole n : E (n + 1)) := fun h ↦ hx (Subtype.ext h)
  have hy' : (y : E (n + 1)) ≠ (pole n : E (n + 1)) := fun h ↦ hy (Subtype.ext h)
  calc
    _ = dist (inversion (pole n : E (n + 1)) 1 (x : E (n + 1)))
        (inversion (pole n : E (n + 1)) 1 (y : E (n + 1))) := by
      rw [inversion_eq_flatten hx, inversion_eq_flatten hy, dist_eq_norm, dist_eq_norm,
        append_sub, sub_self, norm_append_zero]
    _ = _ := by
      rw [dist_inversion_inversion hx' hy']
      simp only [poleFactor, one_pow, one_div, mul_inv_rev, Subtype.dist_eq]
      ring

theorem separated_center {n : ℕ} {F : E n → E (n + 1)} (hF : Continuous F)
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hl : ∀ u v, a * dist u v ^ s ≤ dist (F u) (F v))
    {c : E (n + 1)} (hc : ∀ u, F u ≠ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u, ε ≤ dist (F u) c := by
  let D := dist (F 0) c
  let r := ((D + 1) / a) ^ s⁻¹
  have hD : 0 ≤ D := dist_nonneg
  have hr : 0 < r := by
    dsimp [r]; exact Real.rpow_pos_of_pos (by positivity) _
  have he : r ^ s = (D + 1) / a := Real.rpow_inv_rpow (by positivity) hs.ne'
  obtain ⟨u, hu, hmin⟩ := (isCompact_closedBall (0 : E n) r).exists_isMinOn
    ⟨0, mem_closedBall_self hr.le⟩ (hF.dist continuous_const).continuousOn
  refine ⟨min (dist (F u) c) 1, lt_min (dist_pos.mpr (hc u)) zero_lt_one, fun v ↦ ?_⟩
  by_cases hv : v ∈ closedBall (0 : E n) r
  · exact (min_le_left ..).trans (hmin hv)
  · have hv' : r ≤ dist v 0 := (lt_of_not_ge (fun hle ↦ hv (mem_closedBall.mpr hle))).le
    have hle : D + 1 ≤ dist (F v) (F 0) := by
      calc
        _ = a * r ^ s := by rw [he, mul_div_cancel₀ _ ha.ne']
        _ ≤ a * dist v 0 ^ s := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hv' hs.le) ha.le
        _ ≤ _ := hl v 0
    have ht : dist (F v) (F 0) ≤ dist (F v) c + D := by
      simpa [D, dist_comm c (F 0)] using dist_triangle (F v) c (F 0)
    exact (min_le_right ..).trans (by linarith)

theorem compactify {n : ℕ} {F : E n → E (n + 1)} {s a b : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ u v, a * dist u v ^ s ≤ dist (F u) (F v) ∧
      dist (F u) (F v) ≤ b * dist u v ^ s) :
    ∃ f : UnitSphere n → E (n + 1), IsEmbedding f ∧
      ∀ x y, dist x y ^ s ≤ dist (f x) (f y) := by
  classical
  have hF := continuous_of_rpow_upper hs hb (fun u v ↦ (hf u v).2)
  have hno := not_surjective_of_rpow_lower hs hs' ha (fun u v ↦ (hf u v).1)
  obtain ⟨c, hbad⟩ := not_forall.mp (show ¬ ∀ v, ∃ u, F u = v from hno)
  have hc (u : E n) : F u ≠ c := fun h ↦ hbad ⟨u, h⟩
  obtain ⟨ε, hε, hdε⟩ := separated_center hF hs ha (fun u v ↦ (hf u v).1) hc
  let e (x : UnitSphere n) := dist (F (flatten x)) c
  let D := dist (F 0) c
  let A := (a⁻¹ + (a⁻¹ * D + 1) / ε)⁻¹
  let B := b + 2 * D
  have hD : 0 ≤ D := dist_nonneg
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have he (x : UnitSphere n) : 0 < e x := hε.trans_le (hdε _)
  have hgrowth (x : UnitSphere n) (hx : x ≠ pole n) :
      A * poleFactor x ^ s ≤ e x ∧ e x ≤ B * poleFactor x ^ s := by
    obtain ⟨h₁, h₂, h₃⟩ := flatten_bounds hx
    have hN : 0 ≤ ‖flatten x‖ := norm_nonneg _
    have htri : e x ≤ dist (F (flatten x)) (F 0) + D := dist_triangle ..
    have htri' : dist (F (flatten x)) (F 0) ≤ e x + D := by
      simpa [e, D, dist_comm c (F 0)] using dist_triangle (F (flatten x)) c (F 0)
    have hp := (poleFactor_pos hx).le
    have hsmall : (1 / 2 : ℝ) ^ s ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hs.le
    have hlarge : (1 / 2 : ℝ) ≤ poleFactor x ^ s := by
      have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hs'.le
      rw [Real.rpow_one] at h
      exact h.trans (Real.rpow_le_rpow (by norm_num) h₃ hs.le)
    have hfu : a * ‖flatten x‖ ^ s ≤ dist (F (flatten x)) (F 0) := by
      simpa using (hf (flatten x) 0).1
    have hfu' : dist (F (flatten x)) (F 0) ≤ b * ‖flatten x‖ ^ s := by
      simpa using (hf (flatten x) 0).2
    constructor
    · have h₀ : poleFactor x ^ s ≤ ‖flatten x‖ ^ s + 1 := by
        refine (Real.rpow_le_rpow hp h₂ hs.le).trans
          ((Real.rpow_add_le_add_rpow hN (by norm_num) hs.le hs'.le).trans ?_)
        exact add_le_add (le_refl _) hsmall
      have hN' : ‖flatten x‖ ^ s ≤ a⁻¹ * (e x + D) := by
        rw [← div_eq_inv_mul]
        exact (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hfu.trans htri')
      have hεx : 1 ≤ e x / ε := (le_div_iff₀ hε).2 (by simpa using hdε (flatten x))
      have hM : 0 ≤ a⁻¹ * D + 1 := by positivity
      have hlo : poleFactor x ^ s ≤ (a⁻¹ + (a⁻¹ * D + 1) / ε) * e x := by
        calc
          _ ≤ (a⁻¹ * (e x + D)) + 1 := h₀.trans (add_le_add hN' (le_refl _))
          _ = a⁻¹ * e x + (a⁻¹ * D + 1) * 1 := by ring
          _ ≤ a⁻¹ * e x + (a⁻¹ * D + 1) * (e x / ε) :=
            add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hεx hM)
          _ = _ := by ring
      change (a⁻¹ + (a⁻¹ * D + 1) / ε)⁻¹ * poleFactor x ^ s ≤ e x
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hlo)
    · have hx' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN h₁ hs.le) hb.le
      have hd' := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ 2 * D by positivity)
      dsimp [B]
      linarith [htri, hfu', hx', hd']
  let g (x : UnitSphere n) : E (n + 1) :=
    if x = pole n then c else inversion c 1 (F (flatten x))
  have gp : g (pole n) = c := if_pos rfl
  have hpair (x y : UnitSphere n) (hx : x ≠ pole n) (hy : y ≠ pole n) :
      (a / B ^ 2) * dist x y ^ s ≤ dist (g x) (g y) ∧
        dist (g x) (g y) ≤ (b / A ^ 2) * dist x y ^ s := by
    have hexy := mul_pos (he x) (he y)
    have hdist : dist (g x) (g y) = dist (F (flatten x)) (F (flatten y)) / (e x * e y) := by
      rw [show g x = _ from if_neg hx, show g y = _ from if_neg hy,
        dist_inversion_inversion (hc _) (hc _) 1]
      simp only [e, one_pow, one_mul, div_eq_mul_inv, mul_comm]
    let t := poleFactor x ^ s * poleFactor y ^ s
    have ht₀ : 0 ≤ t := by
      dsimp [t]; exact mul_nonneg (Real.rpow_nonneg (poleFactor_pos hx).le _)
        (Real.rpow_nonneg (poleFactor_pos hy).le _)
    have ht : dist (flatten x) (flatten y) ^ s = t * dist x y ^ s := by
      rw [dist_flatten hx hy, Real.mul_rpow (mul_nonneg (poleFactor_pos hx).le
        (poleFactor_pos hy).le) dist_nonneg, Real.mul_rpow (poleFactor_pos hx).le (poleFactor_pos hy).le]
    have hA' : A ^ 2 * t ≤ e x * e y := by
      calc
        _ = (A * poleFactor x ^ s) * (A * poleFactor y ^ s) := by dsimp [t]; ring
        _ ≤ _ := mul_le_mul (hgrowth x hx).1 (hgrowth y hy).1
          (mul_nonneg hA.le (Real.rpow_nonneg (poleFactor_pos hy).le _)) (he x).le
    have hB' : e x * e y ≤ B ^ 2 * t := by
      calc
        _ ≤ (B * poleFactor x ^ s) * (B * poleFactor y ^ s) :=
          mul_le_mul (hgrowth x hx).2 (hgrowth y hy).2 (he y).le
            (mul_nonneg hB.le (Real.rpow_nonneg (poleFactor_pos hx).le _))
        _ = _ := by dsimp [t]; ring
    rw [hdist]
    constructor
    · apply (le_div_iff₀ hexy).2
      calc
        _ ≤ (a / B ^ 2) * dist x y ^ s * (B ^ 2 * t) :=
          mul_le_mul_of_nonneg_left hB' (by positivity)
        _ = a * dist (flatten x) (flatten y) ^ s := by rw [ht]; field_simp
        _ ≤ _ := (hf ..).1
    · apply (div_le_iff₀ hexy).2
      calc
        _ ≤ b * dist (flatten x) (flatten y) ^ s := (hf ..).2
        _ = (b / A ^ 2) * dist x y ^ s * (A ^ 2 * t) := by rw [ht]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hA' (by positivity)
  have hsingle (x : UnitSphere n) (hx : x ≠ pole n) :
      B⁻¹ * dist x (pole n) ^ s ≤ dist (g x) (g (pole n)) ∧
        dist (g x) (g (pole n)) ≤ A⁻¹ * dist x (pole n) ^ s := by
    have H : dist x (pole n) ^ s = (poleFactor x ^ s)⁻¹ := by
      rw [poleFactor, Real.inv_rpow dist_nonneg, inv_inv]
    have gxp : dist (g x) (g (pole n)) = (e x)⁻¹ := by
      rw [gp, show g x = _ from if_neg hx, dist_inversion_center, one_pow, one_div]
    rw [H, gxp, ← mul_inv, ← mul_inv]
    exact ⟨inv_anti₀ (he x) (hgrowth x hx).2,
      inv_anti₀ (mul_pos hA (Real.rpow_pos_of_pos (poleFactor_pos hx) _)) (hgrowth x hx).1⟩
  let lo := min (a / B ^ 2) B⁻¹
  let hi := max (b / A ^ 2) A⁻¹
  have hlo : 0 < lo := lt_min (by positivity) (by positivity)
  have hhi : 0 < hi := (inv_pos.mpr hA).trans_le (le_max_right ..)
  have H (x y : UnitSphere n) :
      lo * dist x y ^ s ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ hi * dist x y ^ s := by
    have transfer (u v : UnitSphere n) {l h : ℝ} (hl' : lo ≤ l) (hh' : h ≤ hi)
        (h : l * dist u v ^ s ≤ dist (g u) (g v) ∧ dist (g u) (g v) ≤ h * dist u v ^ s) :
        lo * dist u v ^ s ≤ dist (g u) (g v) ∧ dist (g u) (g v) ≤ hi * dist u v ^ s :=
      ⟨(mul_le_mul_of_nonneg_right hl' (Real.rpow_nonneg dist_nonneg _)).trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg dist_nonneg _))⟩
    rcases eq_or_ne x (pole n) with hx | hx
    · rcases eq_or_ne y (pole n) with hy | hy
      · simp [hx, hy, Real.zero_rpow hs.ne']
      · rw [hx, dist_comm (pole n) y, dist_comm (g (pole n)) (g y)]
        exact transfer y (pole n) (min_le_right ..) (le_max_right ..) (hsingle y hy)
    · rcases eq_or_ne y (pole n) with hy | hy
      · rw [hy]
        exact transfer x (pole n) (min_le_right ..) (le_max_right ..) (hsingle x hx)
      · exact transfer x y (min_le_left ..) (le_max_left ..) (hpair x y hx hy)
  let f (x : UnitSphere n) := lo⁻¹ • g x
  have hg : Continuous g := continuous_of_rpow_upper hs hhi (fun x y ↦ (H x y).2)
  have hcont : Continuous f := by
    have hconst : Continuous (fun _ : UnitSphere n ↦ lo⁻¹) := continuous_const
    exact hconst.smul hg
  have hf' (x y : UnitSphere n) : dist x y ^ s ≤ dist (f x) (f y) := by
    change _ ≤ dist (lo⁻¹ • g x) (lo⁻¹ • g y)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlo)]
    have heq : lo⁻¹ * (lo * dist x y ^ s) = dist x y ^ s := by
      rw [← mul_assoc, inv_mul_cancel₀ hlo.ne', one_mul]
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (H x y).1 (inv_nonneg.mpr hlo.le)
  refine ⟨f, (hcont.isClosedEmbedding ?_).isEmbedding, hf'⟩
  intro x y hxy
  by_contra h
  have hh := hf' x y
  rw [hxy, dist_self] at hh
  exact (Real.rpow_pos_of_pos (dist_pos.mpr h) s).not_ge hh

end Mo153842
end


theorem OMA.solution : type_of% @OMA.S_mo_153842.main := by
  intro d hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hn : 0 < n := by omega
  obtain ⟨s, F, hs, hs', hF⟩ := (Mo153842.Corrugation.build n hn).local_bounds
  obtain ⟨G, hG⟩ := Mo153842.globalize (by norm_num : (0 : ℝ) ≤ 6) hF
  obtain ⟨g, hg, hlower⟩ := Mo153842.compactify hs hs'
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 6) hG
  exact ⟨s, 1, g, hs, hs', zero_lt_one, hg, fun x y _ ↦ hlower x y⟩
