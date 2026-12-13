import OMAStatements.S_mo_384904
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `mo-384904`: The Reuleaux triangle cannot be partitioned into 4 pieces of least width ≥ 1/2

We take `K = R`, the Reuleaux triangle of constant width `1` centered at the origin with vertices
`v₀ = (0, 1/√3)`, `v₁ = (-1/2, -1/(2√3))`, `v₂ = (1/2, -1/(2√3))`.
Suppose `P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))` partitions `R` into 4 compact convex pieces
with pairwise disjoint interiors and `leastWidth (P i) ≥ 1/2`.
1. Each `P i` has nonempty interior, so any two distinct pieces are separated by a bisecting line
   `⟪u, x⟫ = c(u) := h_R(u) - 1/2` of `R`.
2. Only the symmetry axis through a vertex `v_k` passes through `v_k` as a bisecting line; hence
   no vertex lies in 3 pieces, and any 2 pieces sharing `v_k` must contain the other two vertices.
3. By finite combinatorics on 4 pieces and 3 vertices, some piece `P_m` contains none of
   `v₀, v₁, v₂`, and is therefore separated from each `v_k` by a bisecting half-space
   `⟪u_k, x⟫ ≤ c(u_k)` with `⟪u_k, v_k⟫ ≥ 0`.
4. Purely algebraic 2D case analysis on `(u₀, u₁, u₂)` yields `leastWidth (P_m) < 1/2`, contradiction.
-/

open OMA.S_mo_384904

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def mk2 (x y : ℝ) : E2 :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    match i with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y)

private lemma mk2_0 (x y : ℝ) : (mk2 x y) 0 = x := rfl
private lemma mk2_1 (x y : ℝ) : (mk2 x y) 1 = y := rfl

private lemma mk2_ext {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  apply PiLp.ext
  rintro ⟨_ | _ | k, hk⟩
  · exact h0
  · exact h1
  · omega

private lemma inner_eq (x y : E2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]

private lemma norm_sq_eq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma mem_sphere_iff (u : E2) : u ∈ Metric.sphere (0 : E2) 1 ↔ u 0 ^ 2 + u 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h; rw [← norm_sq_eq, h, one_pow]
  · intro h; rw [← norm_sq_eq] at h; nlinarith [norm_nonneg u]

private lemma mem_closedBall_iff (x c : E2) :
    x ∈ Metric.closedBall c 1 ↔ (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖x - c‖ ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 := by
    rw [norm_sq_eq, PiLp.sub_apply, PiLp.sub_apply]
  have hnn : 0 ≤ ‖x - c‖ := norm_nonneg _
  constructor <;> intro h <;> nlinarith

private lemma cont_inner (u : E2) : Continuous (fun x : E2 => inner ℝ u x) := by
  have heq : (fun x : E2 => inner ℝ u x) = fun x => u 0 * x 0 + u 1 * x 1 := funext (inner_eq u)
  rw [heq]
  exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).add
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

private noncomputable def s3 : ℝ := Real.sqrt 3
private noncomputable def t3 : ℝ := 1 / s3
private noncomputable def r0 : ℝ := t3 - 1 / 2

private lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
private lemma s3_ne : s3 ≠ 0 := s3_pos.ne'
private lemma s3_mul_t3 : s3 * t3 = 1 := mul_one_div_cancel s3_ne
private lemma t3_pos : 0 < t3 := div_pos one_pos s3_pos

private lemma s3_eq_three_t3 : s3 = 3 * t3 := by
  calc s3 = s3 * (s3 * t3) := by rw [s3_mul_t3, mul_one]
    _ = s3 ^ 2 * t3 := by ring
    _ = 3 * t3 := by rw [s3_sq]

private lemma t3_sq : t3 ^ 2 = 1 / 3 := by
  have h : 3 * t3 ^ 2 = 1 := by
    calc 3 * t3 ^ 2 = s3 ^ 2 * t3 ^ 2 := by rw [s3_sq]
      _ = (s3 * t3) ^ 2 := by ring
      _ = 1 := by rw [s3_mul_t3, one_pow]
  linarith

private lemma s3_gt : (173 / 100 : ℝ) < s3 := by
  by_contra h; push Not at h; nlinarith [s3_sq, s3_pos]

private lemma s3_lt : s3 < (174 / 100 : ℝ) := by
  by_contra h; push Not at h; nlinarith [s3_sq, s3_pos]

private lemma t3_gt : (57 / 100 : ℝ) < t3 := by nlinarith [s3_lt, s3_mul_t3, s3_pos]
private lemma t3_lt : t3 < (58 / 100 : ℝ) := by nlinarith [s3_gt, s3_mul_t3, s3_pos]
private lemma r0_pos : 0 < r0 := by simp only [r0]; linarith [t3_gt]

private noncomputable def v0 : E2 := mk2 0 t3
private noncomputable def v1 : E2 := mk2 (-1 / 2) (-t3 / 2)
private noncomputable def v2 : E2 := mk2 (1 / 2) (-t3 / 2)

private noncomputable def e0 : E2 := mk2 0 1
private noncomputable def e1 : E2 := mk2 (-s3 / 2) (-1 / 2)
private noncomputable def e2 : E2 := mk2 (s3 / 2) (-1 / 2)

private def det2 (a b : E2) : ℝ := a 0 * b 1 - a 1 * b 0

private noncomputable def rot (x : E2) : E2 :=
  mk2 (-x 0 / 2 - s3 / 2 * x 1) (s3 / 2 * x 0 - x 1 / 2)

private noncomputable def reflx (x : E2) : E2 :=
  mk2 (-x 0) (x 1)

private lemma rot_0 (x : E2) : (rot x) 0 = -x 0 / 2 - s3 / 2 * x 1 := rfl
private lemma rot_1 (x : E2) : (rot x) 1 = s3 / 2 * x 0 - x 1 / 2 := rfl
private lemma refl_0 (x : E2) : (reflx x) 0 = -x 0 := rfl
private lemma refl_1 (x : E2) : (reflx x) 1 = x 1 := rfl

private lemma rot_v0 : rot v0 = v1 := by
  apply mk2_ext
  · rw [rot_0]; change -0 / 2 - s3 / 2 * t3 = -1 / 2; linear_combination -(1 / 2) * s3_mul_t3
  · rw [rot_1]; change s3 / 2 * 0 - t3 / 2 = -t3 / 2; ring

private lemma rot_v1 : rot v1 = v2 := by
  apply mk2_ext
  · rw [rot_0]; change -(-1 / 2) / 2 - s3 / 2 * (-t3 / 2) = 1 / 2
    linear_combination (1 / 4) * s3_mul_t3
  · rw [rot_1]; change s3 / 2 * (-1 / 2) - (-t3 / 2) / 2 = -t3 / 2
    linear_combination -(1 / 4) * s3_eq_three_t3

private lemma rot_v2 : rot v2 = v0 := by
  apply mk2_ext
  · rw [rot_0]; change -(1 / 2) / 2 - s3 / 2 * (-t3 / 2) = 0
    linear_combination (1 / 4) * s3_mul_t3
  · rw [rot_1]; change s3 / 2 * (1 / 2) - (-t3 / 2) / 2 = t3
    linear_combination (1 / 4) * s3_eq_three_t3

private lemma rot_rot (x : E2) :
    rot (rot x) = mk2 (-x 0 / 2 + s3 / 2 * x 1) (-s3 / 2 * x 0 - x 1 / 2) := by
  apply mk2_ext
  · rw [rot_0, rot_0, rot_1]; change _ = -x 0 / 2 + s3 / 2 * x 1
    linear_combination -(x 0 / 4) * s3_sq
  · rw [rot_1, rot_0, rot_1]; change _ = -s3 / 2 * x 0 - x 1 / 2
    linear_combination -(x 1 / 4) * s3_sq

private lemma rot_rot_rot (x : E2) : rot (rot (rot x)) = x := by
  apply mk2_ext
  · rw [rot_0, rot_rot]; change -(-x 0 / 2 + s3 / 2 * x 1) / 2 - s3 / 2 * (-s3 / 2 * x 0 - x 1 / 2) = x 0
    linear_combination (x 0 / 4) * s3_sq
  · rw [rot_1, rot_rot]; change s3 / 2 * (-x 0 / 2 + s3 / 2 * x 1) - (-s3 / 2 * x 0 - x 1 / 2) / 2 = x 1
    linear_combination (x 1 / 4) * s3_sq

private lemma inner_rot (x y : E2) : inner ℝ (rot x) (rot y) = inner ℝ x y := by
  rw [inner_eq, inner_eq, rot_0, rot_1, rot_0, rot_1]
  linear_combination ((x 0 * y 0 + x 1 * y 1) / 4) * s3_sq

private lemma det2_rot (x y : E2) : det2 (rot x) (rot y) = det2 x y := by
  simp only [det2, rot_0, rot_1]
  linear_combination ((x 0 * y 1 - x 1 * y 0) / 4) * s3_sq

private lemma rot_sphere {u : E2} (hu : u ∈ Metric.sphere (0 : E2) 1) :
    rot u ∈ Metric.sphere (0 : E2) 1 := by
  rw [mem_sphere_iff] at hu ⊢
  rw [rot_0, rot_1]
  linear_combination ((u 0 ^ 2 + u 1 ^ 2) / 4) * s3_sq + hu

private lemma rot_add (x y : E2) : rot (x + y) = rot x + rot y := by
  apply mk2_ext <;> simp only [PiLp.add_apply, rot_0, rot_1] <;> ring

private lemma rot_smul (c : ℝ) (x : E2) : rot (c • x) = c • rot x := by
  apply mk2_ext <;> simp only [PiLp.smul_apply, smul_eq_mul, rot_0, rot_1] <;> ring

private lemma rot_sub (x y : E2) : rot (x - y) = rot x - rot y := by
  apply mk2_ext <;> simp only [PiLp.sub_apply, rot_0, rot_1] <;> ring

private lemma rot_cont : Continuous rot := by
  have h0 : Continuous (fun x : E2 => -x 0 / 2 - s3 / 2 * x 1) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).neg.div_const 2).sub
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
  have h1 : Continuous (fun x : E2 => s3 / 2 * x 0 - x 1 / 2) :=
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).div_const 2)
  have hpi : Continuous (fun x : E2 => (fun i : Fin 2 =>
      match i with | ⟨0, _⟩ => -x 0 / 2 - s3 / 2 * x 1 | ⟨1, _⟩ => s3 / 2 * x 0 - x 1 / 2)) := by
    refine continuous_pi fun i => ?_
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hpi

private lemma rot_injective : Function.Injective rot := by
  intro x y h
  have := congr_arg (fun z => rot (rot z)) h
  simpa only [rot_rot_rot] using this

private noncomputable def rot_lin : E2 →ₗ[ℝ] E2 :=
  { toFun := rot, map_add' := rot_add, map_smul' := rot_smul }

private lemma refl_refl (x : E2) : reflx (reflx x) = x := by
  apply mk2_ext <;> simp only [refl_0, refl_1, neg_neg]

private lemma inner_refl (x y : E2) : inner ℝ (reflx x) (reflx y) = inner ℝ x y := by
  rw [inner_eq, inner_eq, refl_0, refl_1, refl_0, refl_1]; ring

private lemma refl_sphere {u : E2} (hu : u ∈ Metric.sphere (0 : E2) 1) :
    reflx u ∈ Metric.sphere (0 : E2) 1 := by
  rw [mem_sphere_iff] at hu ⊢
  rw [refl_0, refl_1]
  linarith

private noncomputable def R : Set E2 :=
  Metric.closedBall v0 1 ∩ Metric.closedBall v1 1 ∩ Metric.closedBall v2 1

private lemma R_compact : IsCompact R :=
  ((isCompact_closedBall v0 1).inter (isCompact_closedBall v1 1)).inter (isCompact_closedBall v2 1)

private lemma R_convex : Convex ℝ R :=
  ((convex_closedBall v0 1).inter (convex_closedBall v1 1)).inter (convex_closedBall v2 1)

private lemma v0_mem_R : v0 ∈ R := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [mem_closedBall_iff]
  · change (0 - 0) ^ 2 + (t3 - t3) ^ 2 ≤ 1; norm_num
  · change (0 - (-1 / 2)) ^ 2 + (t3 - (-t3 / 2)) ^ 2 ≤ 1
    have : (0 - (-1 / 2 : ℝ)) ^ 2 + (t3 - (-t3 / 2)) ^ 2 = 1 / 4 + (9 / 4) * t3 ^ 2 := by ring
    rw [this, t3_sq]; norm_num
  · change (0 - 1 / 2) ^ 2 + (t3 - (-t3 / 2)) ^ 2 ≤ 1
    have : (0 - (1 / 2 : ℝ)) ^ 2 + (t3 - (-t3 / 2)) ^ 2 = 1 / 4 + (9 / 4) * t3 ^ 2 := by ring
    rw [this, t3_sq]; norm_num

private lemma rot_closedBall (x c : E2) :
    rot x ∈ Metric.closedBall (rot c) 1 ↔ x ∈ Metric.closedBall c 1 := by
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm, ← rot_sub]
  have hsq : ‖rot (x - c)‖ ^ 2 = ‖x - c‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, rot_0, rot_1]
    linear_combination (((x - c) 0 ^ 2 + (x - c) 1 ^ 2) / 4) * s3_sq
  have hnn1 : 0 ≤ ‖rot (x - c)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖x - c‖ := norm_nonneg _
  have heq : ‖rot (x - c)‖ = ‖x - c‖ := by nlinarith
  rw [heq]

private lemma rot_mem_R (x : E2) : rot x ∈ R ↔ x ∈ R := by
  have h0 : rot x ∈ Metric.closedBall v0 1 ↔ x ∈ Metric.closedBall v2 1 := by
    rw [← rot_v2, rot_closedBall]
  have h1 : rot x ∈ Metric.closedBall v1 1 ↔ x ∈ Metric.closedBall v0 1 := by
    rw [← rot_v0, rot_closedBall]
  have h2 : rot x ∈ Metric.closedBall v2 1 ↔ x ∈ Metric.closedBall v1 1 := by
    rw [← rot_v1, rot_closedBall]
  simp only [R, Set.mem_inter_iff, h0, h1, h2]
  tauto

private lemma v1_mem_R : v1 ∈ R := by rw [← rot_v0, rot_mem_R]; exact v0_mem_R
private lemma v2_mem_R : v2 ∈ R := by rw [← rot_v1, rot_mem_R]; exact v1_mem_R
private lemma R_nonempty : R.Nonempty := ⟨v0, v0_mem_R⟩

private lemma refl_mem_R (x : E2) : reflx x ∈ R ↔ x ∈ R := by
  simp only [R, Set.mem_inter_iff, mem_closedBall_iff, refl_0, refl_1]
  have h0 : (-x 0 - v0 0) ^ 2 + (x 1 - v0 1) ^ 2 = (x 0 - v0 0) ^ 2 + (x 1 - v0 1) ^ 2 := by
    change (-x 0 - 0) ^ 2 + (x 1 - t3) ^ 2 = (x 0 - 0) ^ 2 + (x 1 - t3) ^ 2; ring
  have h1 : (-x 0 - v1 0) ^ 2 + (x 1 - v1 1) ^ 2 = (x 0 - v2 0) ^ 2 + (x 1 - v2 1) ^ 2 := by
    change (-x 0 - (-1 / 2)) ^ 2 + (x 1 - (-t3 / 2)) ^ 2 = (x 0 - 1 / 2) ^ 2 + (x 1 - (-t3 / 2)) ^ 2
    ring
  have h2 : (-x 0 - v2 0) ^ 2 + (x 1 - v2 1) ^ 2 = (x 0 - v1 0) ^ 2 + (x 1 - v1 1) ^ 2 := by
    change (-x 0 - 1 / 2) ^ 2 + (x 1 - (-t3 / 2)) ^ 2 = (x 0 - (-1 / 2)) ^ 2 + (x 1 - (-t3 / 2)) ^ 2
    ring
  rw [h0, h1, h2]
  tauto

private lemma R_norm_sq_le_of_nonneg {x : E2} (hx : x ∈ R) (hy : 0 ≤ x 1) :
    x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 3 := by
  have h1 : (x 0 + 1 / 2) ^ 2 + (x 1 + t3 / 2) ^ 2 ≤ 1 := by
    have := (mem_closedBall_iff x v1).mp hx.1.2
    simpa only [v1, mk2_0, mk2_1, neg_div, sub_neg_eq_add] using this
  have h2 : (x 0 - 1 / 2) ^ 2 + (x 1 + t3 / 2) ^ 2 ≤ 1 := by
    have := (mem_closedBall_iff x v2).mp hx.2
    simpa only [v2, mk2_0, mk2_1, neg_div, sub_neg_eq_add] using this
  have hA1 : x 0 ^ 2 + x 1 ^ 2 + x 0 + t3 * x 1 ≤ 2 / 3 := by
    nlinarith [t3_sq]
  have hA2 : x 0 ^ 2 + x 1 ^ 2 - x 0 + t3 * x 1 ≤ 2 / 3 := by
    nlinarith [t3_sq]
  by_contra hgt
  push Not at hgt
  by_cases hx0 : 0 ≤ x 0
  · have hsq : (x 0 + t3 * x 1) ^ 2 ≥ (1 / 3 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      have hid : (x 0 + t3 * x 1) ^ 2 - (1 / 3 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) =
          (2 / 3 : ℝ) * x 0 ^ 2 + 2 * t3 * x 0 * x 1 + (t3 ^ 2 - 1 / 3) * x 1 ^ 2 := by ring
      rw [t3_sq, sub_self, zero_mul, add_zero] at hid
      nlinarith [mul_nonneg hx0 hy, t3_pos]
    have hge : 1 / 3 < x 0 + t3 * x 1 := by
      have hnn : 0 ≤ x 0 + t3 * x 1 := by nlinarith [t3_pos]
      nlinarith
    linarith
  · push Not at hx0
    have hsq : (-x 0 + t3 * x 1) ^ 2 ≥ (1 / 3 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      have hid : (-x 0 + t3 * x 1) ^ 2 - (1 / 3 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) =
          (2 / 3 : ℝ) * x 0 ^ 2 + 2 * t3 * (-x 0) * x 1 + (t3 ^ 2 - 1 / 3) * x 1 ^ 2 := by ring
      rw [t3_sq, sub_self, zero_mul, add_zero] at hid
      nlinarith [mul_nonneg (by linarith : 0 ≤ -x 0) hy, t3_pos]
    have hge : 1 / 3 < -x 0 + t3 * x 1 := by
      have hnn : 0 ≤ -x 0 + t3 * x 1 := by nlinarith [t3_pos]
      nlinarith
    linarith

private lemma R_norm_sq_le {x : E2} (hx : x ∈ R) : x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 3 := by
  have hsum : x 1 + (rot x) 1 + (rot (rot x)) 1 = 0 := by
    rw [rot_1, rot_rot]; change x 1 + (s3 / 2 * x 0 - x 1 / 2) + (-s3 / 2 * x 0 - x 1 / 2) = 0; ring
  have hnorm_rot : ∀ z : E2, (rot z) 0 ^ 2 + (rot z) 1 ^ 2 = z 0 ^ 2 + z 1 ^ 2 := fun z => by
    rw [rot_0, rot_1]; linear_combination ((z 0 ^ 2 + z 1 ^ 2) / 4) * s3_sq
  by_cases h0 : 0 ≤ x 1
  · exact R_norm_sq_le_of_nonneg hx h0
  · by_cases h1 : 0 ≤ (rot x) 1
    · rw [← hnorm_rot x]
      exact R_norm_sq_le_of_nonneg ((rot_mem_R x).mpr hx) h1
    · have h2 : 0 ≤ (rot (rot x)) 1 := by linarith
      rw [← hnorm_rot x, ← hnorm_rot (rot x)]
      exact R_norm_sq_le_of_nonneg ((rot_mem_R (rot x)).mpr ((rot_mem_R x).mpr hx)) h2

private lemma R_inner_le {u x : E2} (hu : u ∈ Metric.sphere (0 : E2) 1) (hx : x ∈ R) :
    inner ℝ u x ≤ t3 := by
  rw [mem_sphere_iff] at hu
  have hx2 := R_norm_sq_le hx
  rw [inner_eq]
  have hcs : (u 0 * x 0 + u 1 * x 1) ^ 2 ≤ (u 0 ^ 2 + u 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
    nlinarith [sq_nonneg (u 0 * x 1 - u 1 * x 0)]
  nlinarith [t3_sq, t3_pos]

private def cone0 (u : E2) : Prop := s3 * |u 0| ≤ u 1

private lemma R_width_cone0 {u : E2} (hu : u ∈ Metric.sphere (0 : E2) 1) (hc : cone0 u) :
    sSup ((fun x => inner ℝ u x) '' R) = inner ℝ u v0 ∧
    sInf ((fun x => inner ℝ u x) '' R) = inner ℝ u v0 - 1 := by
  rw [mem_sphere_iff] at hu
  have hc1 : s3 * u 0 ≤ u 1 := (mul_le_mul_of_nonneg_left (le_abs_self _) s3_pos.le).trans hc
  have hc2 : -(s3 * u 0) ≤ u 1 := by
    have : s3 * (-u 0) ≤ u 1 := (mul_le_mul_of_nonneg_left (neg_le_abs _) s3_pos.le).trans hc
    linarith
  have hu1_nn : 0 ≤ u 1 := le_trans (mul_nonneg s3_pos.le (abs_nonneg _)) hc
  have hmem_opp : v0 - u ∈ R := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [mem_closedBall_iff]
    · simp only [PiLp.sub_apply, sub_sub_cancel_left, neg_sq]; linarith
    · simp only [PiLp.sub_apply]
      have hsq : (u 0 + s3 * u 1) ^ 2 ≥ 1 := by
        have : (u 0 + s3 * u 1) ^ 2 = (u 0 ^ 2 + u 1 ^ 2) + (s3 ^ 2 - 1) * u 1 ^ 2 +
            2 * s3 * u 0 * u 1 := by ring
        rw [s3_sq, hu] at this
        nlinarith [mul_nonneg hu1_nn (by linarith : 0 ≤ u 1 + s3 * u 0)]
      have hpos : 0 ≤ u 0 + s3 * u 1 := by
        have hmul : 0 ≤ s3 * (u 0 + s3 * u 1) := by
          have : s3 * (u 0 + s3 * u 1) = (u 1 + s3 * u 0) + (s3 ^ 2 - 1) * u 1 := by ring
          rw [this, s3_sq]; linarith
        exact nonneg_of_mul_nonneg_right hmul s3_pos
      have hge1 : 1 ≤ u 0 + s3 * u 1 := by nlinarith
      change (0 - u 0 - (-1 / 2)) ^ 2 + (t3 - u 1 - (-t3 / 2)) ^ 2 ≤ 1
      have hid : (0 - u 0 - (-1 / 2 : ℝ)) ^ 2 + (t3 - u 1 - (-t3 / 2)) ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2) + (1 / 4 + (9 / 4) * t3 ^ 2) - (u 0 + 3 * t3 * u 1) := by ring
      rw [hid, hu, t3_sq, ← s3_eq_three_t3]
      linarith
    · simp only [PiLp.sub_apply]
      have hsq : (-u 0 + s3 * u 1) ^ 2 ≥ 1 := by
        have : (-u 0 + s3 * u 1) ^ 2 = (u 0 ^ 2 + u 1 ^ 2) + (s3 ^ 2 - 1) * u 1 ^ 2 -
            2 * s3 * u 0 * u 1 := by ring
        rw [s3_sq, hu] at this
        nlinarith [mul_nonneg hu1_nn (by linarith : 0 ≤ u 1 - s3 * u 0)]
      have hpos : 0 ≤ -u 0 + s3 * u 1 := by
        have hmul : 0 ≤ s3 * (-u 0 + s3 * u 1) := by
          have : s3 * (-u 0 + s3 * u 1) = (u 1 - s3 * u 0) + (s3 ^ 2 - 1) * u 1 := by ring
          rw [this, s3_sq]; linarith
        exact nonneg_of_mul_nonneg_right hmul s3_pos
      have hge1 : 1 ≤ -u 0 + s3 * u 1 := by nlinarith
      change (0 - u 0 - 1 / 2) ^ 2 + (t3 - u 1 - (-t3 / 2)) ^ 2 ≤ 1
      have hid : (0 - u 0 - (1 / 2 : ℝ)) ^ 2 + (t3 - u 1 - (-t3 / 2)) ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2) + (1 / 4 + (9 / 4) * t3 ^ 2) - (-u 0 + 3 * t3 * u 1) := by ring
      rw [hid, hu, t3_sq, ← s3_eq_three_t3]
      linarith
  have hub : ∀ x ∈ R, inner ℝ u x ≤ inner ℝ u v0 := by
    intro x hx
    have h1 : (x 0 + 1 / 2) ^ 2 + (x 1 + t3 / 2) ^ 2 ≤ 1 := by
      simpa only [v1, mk2_0, mk2_1, neg_div, sub_neg_eq_add] using (mem_closedBall_iff x v1).mp hx.1.2
    have h2 : (x 0 - 1 / 2) ^ 2 + (x 1 + t3 / 2) ^ 2 ≤ 1 := by
      simpa only [v2, mk2_0, mk2_1, neg_div, sub_neg_eq_add] using (mem_closedBall_iff x v2).mp hx.2
    have hle1 : (1 / 2 : ℝ) * x 0 + (3 / 2) * t3 * (x 1 - t3) ≤ 0 := by
      have hid : (x 0 + 1 / 2) ^ 2 + (x 1 + t3 / 2) ^ 2 =
          (x 0 ^ 2 + (x 1 - t3) ^ 2) + 2 * ((1 / 2 : ℝ) * x 0 + (3 / 2) * t3 * (x 1 - t3)) +
            (1 / 4 + (9 / 4) * t3 ^ 2) := by ring
      rw [t3_sq] at hid
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - t3)]
    have hle2 : -(1 / 2 : ℝ) * x 0 + (3 / 2) * t3 * (x 1 - t3) ≤ 0 := by
      have hid : (x 0 - 1 / 2) ^ 2 + (x 1 + t3 / 2) ^ 2 =
          (x 0 ^ 2 + (x 1 - t3) ^ 2) + 2 * (-(1 / 2 : ℝ) * x 0 + (3 / 2) * t3 * (x 1 - t3)) +
            (1 / 4 + (9 / 4) * t3 ^ 2) := by ring
      rw [t3_sq] at hid
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - t3)]
    let α := t3 * u 1 + u 0
    let β := t3 * u 1 - u 0
    have hα : 0 ≤ α := by
      have : s3 * α = u 1 + s3 * u 0 := by simp only [α]; linear_combination u 1 * s3_mul_t3
      nlinarith [s3_pos]
    have hβ : 0 ≤ β := by
      have : s3 * β = u 1 - s3 * u 0 := by simp only [β]; linear_combination u 1 * s3_mul_t3
      nlinarith [s3_pos]
    have hcomb : u 0 * x 0 + u 1 * (x 1 - t3) =
        α * ((1 / 2 : ℝ) * x 0 + (3 / 2) * t3 * (x 1 - t3)) +
        β * (-(1 / 2 : ℝ) * x 0 + (3 / 2) * t3 * (x 1 - t3)) := by
      simp only [α, β]
      have h3t : 3 * t3 ^ 2 = 1 := by rw [t3_sq]; norm_num
      linear_combination -(u 1 * (x 1 - t3)) * h3t
    rw [inner_eq, inner_eq]
    change u 0 * x 0 + u 1 * x 1 ≤ u 0 * 0 + u 1 * t3
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hα hle1, mul_nonpos_of_nonneg_of_nonpos hβ hle2]
  have hlb : ∀ x ∈ R, inner ℝ u v0 - 1 ≤ inner ℝ u x := by
    intro x hx
    have h0 : x 0 ^ 2 + (x 1 - t3) ^ 2 ≤ 1 := by
      simpa only [v0, mk2_0, mk2_1, sub_zero] using (mem_closedBall_iff x v0).mp hx.1.1
    have hcs : (u 0 * x 0 + u 1 * (x 1 - t3)) ^ 2 ≤ (u 0 ^ 2 + u 1 ^ 2) * (x 0 ^ 2 + (x 1 - t3) ^ 2) := by
      nlinarith [sq_nonneg (u 0 * (x 1 - t3) - u 1 * x 0)]
    rw [inner_eq, inner_eq]
    change u 0 * 0 + u 1 * t3 - 1 ≤ u 0 * x 0 + u 1 * x 1
    nlinarith
  have hval_opp : inner ℝ u (v0 - u) = inner ℝ u v0 - 1 := by
    rw [inner_eq, inner_eq, PiLp.sub_apply, PiLp.sub_apply]
    linarith
  have hbddA : BddAbove ((fun x => inner ℝ u x) '' R) :=
    ⟨inner ℝ u v0, by rintro _ ⟨x, hx, rfl⟩; exact hub x hx⟩
  have hbddB : BddBelow ((fun x => inner ℝ u x) '' R) :=
    ⟨inner ℝ u v0 - 1, by rintro _ ⟨x, hx, rfl⟩; exact hlb x hx⟩
  constructor
  · exact le_antisymm (csSup_le (R_nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hub x hx))
      (le_csSup hbddA ⟨v0, v0_mem_R, rfl⟩)
  · exact le_antisymm (csInf_le hbddB ⟨v0 - u, hmem_opp, hval_opp⟩)
      (le_csInf (R_nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hlb x hx))

private lemma directionalWidth_neg (K : Set E2) (hK : IsCompact K) (hne : K.Nonempty) (u : E2) :
    directionalWidth K (-u) = directionalWidth K u := by
  have himg_u : BddAbove ((fun x => inner ℝ u x) '' K) :=
    (hK.image (cont_inner u)).bddAbove
  have himg_uB : BddBelow ((fun x => inner ℝ u x) '' K) :=
    (hK.image (cont_inner u)).bddBelow
  have himg_nu : BddAbove ((fun x => inner ℝ (-u) x) '' K) :=
    (hK.image (cont_inner (-u))).bddAbove
  have himg_nuB : BddBelow ((fun x => inner ℝ (-u) x) '' K) :=
    (hK.image (cont_inner (-u))).bddBelow
  have hsup : sSup ((fun x => inner ℝ (-u) x) '' K) = -sInf ((fun x => inner ℝ u x) '' K) := by
    apply le_antisymm
    · apply csSup_le (hne.image _)
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [inner_neg_left, neg_le_neg_iff]
      exact csInf_le himg_uB ⟨x, hx, rfl⟩
    · rw [neg_le]
      apply le_csInf (hne.image _)
      rintro _ ⟨x, hx, rfl⟩
      rw [neg_le]
      have : -inner ℝ u x = inner ℝ (-u) x := (inner_neg_left u x).symm
      rw [this]
      exact le_csSup himg_nu ⟨x, hx, rfl⟩
  have hinf : sInf ((fun x => inner ℝ (-u) x) '' K) = -sSup ((fun x => inner ℝ u x) '' K) := by
    apply le_antisymm
    · rw [le_neg]
      apply csSup_le (hne.image _)
      rintro _ ⟨x, hx, rfl⟩
      rw [le_neg]
      have : -inner ℝ u x = inner ℝ (-u) x := (inner_neg_left u x).symm
      rw [this]
      exact csInf_le himg_nuB ⟨x, hx, rfl⟩
    · apply le_csInf (hne.image _)
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [inner_neg_left, neg_le_neg_iff]
      exact le_csSup himg_u ⟨x, hx, rfl⟩
  simp only [directionalWidth, hsup, hinf]
  ring

private lemma directionalWidth_rot (K : Set E2) (u : E2) :
    directionalWidth (rot '' K) (rot u) = directionalWidth K u := by
  have heq : (fun x => inner ℝ (rot u) x) '' (rot '' K) = (fun x => inner ℝ u x) '' K := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (inner_rot u x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨rot x, ⟨x, hx, rfl⟩, inner_rot u x⟩
  simp only [directionalWidth, heq]

private lemma leastWidth_rot (K : Set E2) : leastWidth (rot '' K) = leastWidth K := by
  have heq : directionalWidth (rot '' K) '' Metric.sphere (0 : E2) 1 =
      directionalWidth K '' Metric.sphere (0 : E2) 1 := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨rot (rot u), rot_sphere (rot_sphere hu), ?_⟩
      rw [← directionalWidth_rot K (rot (rot u)), rot_rot_rot]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨rot u, rot_sphere hu, directionalWidth_rot K u⟩
  simp only [leastWidth, heq]

private lemma directionalWidth_refl (K : Set E2) (u : E2) :
    directionalWidth (reflx '' K) (reflx u) = directionalWidth K u := by
  have heq : (fun x => inner ℝ (reflx u) x) '' (reflx '' K) = (fun x => inner ℝ u x) '' K := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (inner_refl u x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨reflx x, ⟨x, hx, rfl⟩, inner_refl u x⟩
  simp only [directionalWidth, heq]

private lemma leastWidth_refl (K : Set E2) : leastWidth (reflx '' K) = leastWidth K := by
  have heq : directionalWidth (reflx '' K) '' Metric.sphere (0 : E2) 1 =
      directionalWidth K '' Metric.sphere (0 : E2) 1 := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨reflx u, refl_sphere hu, ?_⟩
      rw [← directionalWidth_refl K (reflx u), refl_refl]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨reflx u, refl_sphere hu, directionalWidth_refl K u⟩
  simp only [leastWidth, heq]

private lemma rot_image_R : rot '' R = R := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (rot_mem_R y).mpr hy
  · intro hx
    refine ⟨rot (rot x), ?_, rot_rot_rot x⟩
    exact (rot_mem_R (rot x)).mpr ((rot_mem_R x).mpr hx)

private lemma refl_image_R : reflx '' R = R := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (refl_mem_R y).mpr hy
  · intro hx; exact ⟨reflx x, (refl_mem_R x).mpr hx, refl_refl x⟩

private lemma sphere_covered_by_cones {u : E2} (hu : u ∈ Metric.sphere (0 : E2) 1) :
    (cone0 u ∨ cone0 (-u)) ∨ (cone0 (rot u) ∨ cone0 (-(rot u))) ∨
      (cone0 (rot (rot u)) ∨ cone0 (-(rot (rot u)))) := by
  have hsq : ∀ w : E2, w ∈ Metric.sphere (0 : E2) 1 → 3 / 4 ≤ w 1 ^ 2 → cone0 w ∨ cone0 (-w) := by
    intro w hw h34
    rw [mem_sphere_iff] at hw
    have hcomp : s3 * |w 0| ≤ |w 1| := by
      have h1 : (s3 * |w 0|) ^ 2 ≤ |w 1| ^ 2 := by
        rw [mul_pow, s3_sq, sq_abs, sq_abs]; nlinarith
      nlinarith [mul_nonneg s3_pos.le (abs_nonneg (w 0)), abs_nonneg (w 1)]
    rcases le_total 0 (w 1) with hpos | hneg
    · left; simp only [cone0]; rwa [abs_of_nonneg hpos] at hcomp
    · right
      simp only [cone0, PiLp.neg_apply, abs_neg]
      rwa [abs_of_nonpos hneg] at hcomp
  rw [mem_sphere_iff] at hu
  by_cases h0 : 3 / 4 ≤ u 1 ^ 2
  · exact Or.inl (hsq u ((mem_sphere_iff u).mpr hu) h0)
  · push Not at h0
    have hgt : u 1 ^ 2 < 3 * u 0 ^ 2 := by linarith
    have habs : u 1 ^ 2 ≤ s3 * |u 0| * |u 1| := by
      have h1 : |u 1| ≤ s3 * |u 0| := by
        have : |u 1| ^ 2 ≤ (s3 * |u 0|) ^ 2 := by rw [mul_pow, s3_sq, sq_abs, sq_abs]; linarith
        nlinarith [abs_nonneg (u 1), mul_nonneg s3_pos.le (abs_nonneg (u 0))]
      have h2 : |u 1| ^ 2 ≤ (s3 * |u 0|) * |u 1| := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      rwa [sq_abs] at h2
    by_cases hsign : 0 ≤ u 0 * u 1
    · right; right
      apply hsq (rot (rot u)) (rot_sphere (rot_sphere ((mem_sphere_iff u).mpr hu)))
      rw [rot_rot]
      change 3 / 4 ≤ (-s3 / 2 * u 0 - u 1 / 2) ^ 2
      have hmul : |u 0| * |u 1| = u 0 * u 1 := by rw [← abs_mul, abs_of_nonneg hsign]
      have hid : (-s3 / 2 * u 0 - u 1 / 2) ^ 2 =
          (3 / 4 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + (s3 ^ 2 - 3) / 4 * u 0 ^ 2 +
            (s3 * (u 0 * u 1) - u 1 ^ 2) / 2 := by ring
      rw [s3_sq, hu] at hid
      rw [mul_assoc, hmul] at habs
      linarith
    · push Not at hsign
      right; left
      apply hsq (rot u) (rot_sphere ((mem_sphere_iff u).mpr hu))
      rw [rot_1]
      have hmul : |u 0| * |u 1| = -(u 0 * u 1) := by rw [← abs_mul, abs_of_neg hsign]
      have hid : (s3 / 2 * u 0 - u 1 / 2) ^ 2 =
          (3 / 4 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + (s3 ^ 2 - 3) / 4 * u 0 ^ 2 +
            (s3 * (-(u 0 * u 1)) - u 1 ^ 2) / 2 := by ring
      rw [s3_sq, hu] at hid
      rw [mul_assoc, hmul] at habs
      linarith

private lemma R_width_eq_one {u : E2} (hu : u ∈ Metric.sphere (0 : E2) 1) :
    directionalWidth R u = 1 := by
  have hcone : ∀ w : E2, w ∈ Metric.sphere (0 : E2) 1 → cone0 w ∨ cone0 (-w) →
      directionalWidth R w = 1 := by
    rintro w hw (hc | hc)
    · obtain ⟨hsup, hinf⟩ := R_width_cone0 hw hc
      simp only [directionalWidth, hsup, hinf]; ring
    · have hnw : -w ∈ Metric.sphere (0 : E2) 1 := by
        rw [mem_sphere_iff] at hw ⊢; simp only [PiLp.neg_apply, neg_sq]; exact hw
      obtain ⟨hsup, hinf⟩ := R_width_cone0 hnw hc
      rw [← directionalWidth_neg R R_compact R_nonempty w]
      simp only [directionalWidth, hsup, hinf]; ring
  rcases sphere_covered_by_cones hu with h0 | h1 | h2
  · exact hcone u hu h0
  · rw [← directionalWidth_rot R u, rot_image_R]
    exact hcone (rot u) (rot_sphere hu) h1
  · rw [← directionalWidth_rot R u, rot_image_R, ← directionalWidth_rot R (rot u), rot_image_R]
    exact hcone (rot (rot u)) (rot_sphere (rot_sphere hu)) h2

private lemma R_leastWidth : leastWidth R = 1 := by
  simp only [leastWidth]
  have heq : directionalWidth R '' Metric.sphere (0 : E2) 1 = {1} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact R_width_eq_one hu
    · rintro rfl
      have he0 : e0 ∈ Metric.sphere (0 : E2) 1 := by rw [mem_sphere_iff]; change (0 : ℝ)^2 + 1^2 = 1; norm_num
      exact ⟨e0, he0, R_width_eq_one he0⟩
  rw [heq, csInf_singleton]

private noncomputable def hR (u : E2) : ℝ := sSup ((fun x => inner ℝ u x) '' R)
private noncomputable def cR (u : E2) : ℝ := hR u - 1 / 2

private lemma sInf_R_eq {u : E2} (hu : u ∈ Metric.sphere (0 : E2) 1) :
    sInf ((fun x => inner ℝ u x) '' R) = hR u - 1 := by
  have hw := R_width_eq_one hu
  simp only [directionalWidth] at hw
  simp only [hR]
  linarith

private lemma cR_rot (u : E2) : cR (rot u) = cR u := by
  have heq : (fun x => inner ℝ (rot u) x) '' R = (fun x => inner ℝ u x) '' R := by
    conv_lhs => rw [← rot_image_R]
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (inner_rot u x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨rot x, ⟨x, hx, rfl⟩, inner_rot u x⟩
  simp only [cR, hR, heq]

private lemma cR_refl (u : E2) : cR (reflx u) = cR u := by
  have heq : (fun x => inner ℝ (reflx u) x) '' R = (fun x => inner ℝ u x) '' R := by
    conv_lhs => rw [← refl_image_R]
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (inner_refl u x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨reflx x, ⟨x, hx, rfl⟩, inner_refl u x⟩
  simp only [cR, hR, heq]

private lemma cR_neg {u : E2} (hu : u ∈ Metric.sphere (0 : E2) 1) : cR (-u) = -cR u := by
  have hbddB : BddBelow ((fun x => inner ℝ u x) '' R) := (R_compact.image (cont_inner u)).bddBelow
  have hbddA : BddAbove ((fun x => inner ℝ (-u) x) '' R) :=
    (R_compact.image (cont_inner (-u))).bddAbove
  have hsup : hR (-u) = -sInf ((fun x => inner ℝ u x) '' R) := by
    apply le_antisymm
    · apply csSup_le (R_nonempty.image _)
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [inner_neg_left, neg_le_neg_iff]
      exact csInf_le hbddB ⟨x, hx, rfl⟩
    · rw [neg_le]
      apply le_csInf (R_nonempty.image _)
      rintro _ ⟨x, hx, rfl⟩
      rw [neg_le, ← inner_neg_left]
      exact le_csSup hbddA ⟨x, hx, rfl⟩
  simp only [cR]
  rw [hsup, sInf_R_eq hu]
  ring

private lemma cR_le_r0 {u : E2} (hu : u ∈ Metric.sphere (0 : E2) 1) : cR u ≤ r0 := by
  have hle : hR u ≤ t3 :=
    csSup_le (R_nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact R_inner_le hu hx)
  simp only [cR, r0]
  linarith

private lemma cR_le_vertex {u v : E2} (hu : u ∈ Metric.sphere (0 : E2) 1) (hv : v ∈ R) :
    cR u ≤ 1 / 2 + inner ℝ u v := by
  have hbddB : BddBelow ((fun x => inner ℝ u x) '' R) := (R_compact.image (cont_inner u)).bddBelow
  have hle : sInf ((fun x => inner ℝ u x) '' R) ≤ inner ℝ u v := csInf_le hbddB ⟨v, hv, rfl⟩
  rw [sInf_R_eq hu] at hle
  simp only [cR]
  linarith

private lemma cR_le_v0_imp {u : E2} (hu : u ∈ Metric.sphere (0 : E2) 1)
    (hle : cR u ≤ inner ℝ u v0) : 0 ≤ u 1 := by
  have hbddA : BddAbove ((fun x => inner ℝ u x) '' R) := (R_compact.image (cont_inner u)).bddAbove
  rw [mem_sphere_iff] at hu
  by_contra hneg
  push Not at hneg
  by_cases hu0 : 0 ≤ u 0
  · have h2 : inner ℝ u v2 ≤ hR u := le_csSup hbddA ⟨v2, v2_mem_R, rfl⟩
    have hdiff : inner ℝ u v2 - inner ℝ u v0 = (u 0 - s3 * u 1) / 2 := by
      rw [inner_eq, inner_eq]
      change u 0 * (1 / 2) + u 1 * (-t3 / 2) - (u 0 * 0 + u 1 * t3) = (u 0 - s3 * u 1) / 2
      linear_combination (u 1 / 2) * s3_eq_three_t3
    have hsq : 1 < (u 0 - s3 * u 1) ^ 2 := by
      have : (u 0 - s3 * u 1) ^ 2 = (u 0 ^ 2 + u 1 ^ 2) + (s3 ^ 2 - 1) * u 1 ^ 2 +
          2 * s3 * u 0 * (-u 1) := by ring
      rw [s3_sq, hu] at this
      nlinarith [mul_nonneg hu0 (by linarith : 0 ≤ -u 1), s3_pos]
    have hgt1 : 1 < u 0 - s3 * u 1 := by
      have hpos : 0 < u 0 - s3 * u 1 := by nlinarith [s3_pos]
      nlinarith
    simp only [cR] at hle
    linarith
  · push Not at hu0
    have h1 : inner ℝ u v1 ≤ hR u := le_csSup hbddA ⟨v1, v1_mem_R, rfl⟩
    have hdiff : inner ℝ u v1 - inner ℝ u v0 = (-u 0 - s3 * u 1) / 2 := by
      rw [inner_eq, inner_eq]
      change u 0 * (-1 / 2) + u 1 * (-t3 / 2) - (u 0 * 0 + u 1 * t3) = (-u 0 - s3 * u 1) / 2
      linear_combination (u 1 / 2) * s3_eq_three_t3
    have hsq : 1 < (-u 0 - s3 * u 1) ^ 2 := by
      have : (-u 0 - s3 * u 1) ^ 2 = (u 0 ^ 2 + u 1 ^ 2) + (s3 ^ 2 - 1) * u 1 ^ 2 +
          2 * s3 * (-u 0) * (-u 1) := by ring
      rw [s3_sq, hu] at this
      nlinarith [mul_nonneg (by linarith : 0 ≤ -u 0) (by linarith : 0 ≤ -u 1), s3_pos]
    have hgt1 : 1 < -u 0 - s3 * u 1 := by
      have hpos : 0 < -u 0 - s3 * u 1 := by nlinarith [s3_pos]
      nlinarith
    simp only [cR] at hle
    linarith

private lemma cR_eq_v0_imp {u : E2} (hu : u ∈ Metric.sphere (0 : E2) 1)
    (heq : cR u = inner ℝ u v0) : u = mk2 1 0 ∨ u = mk2 (-1) 0 := by
  have h1 : 0 ≤ u 1 := cR_le_v0_imp hu (le_of_eq heq)
  have hnu : -u ∈ Metric.sphere (0 : E2) 1 := by
    rw [mem_sphere_iff] at hu ⊢; simp only [PiLp.neg_apply, neg_sq]; exact hu
  have h2 : 0 ≤ (-u) 1 := by
    apply cR_le_v0_imp hnu
    rw [cR_neg hu, heq, inner_neg_left]
  have hu1 : u 1 = 0 := by simp only [PiLp.neg_apply] at h2; linarith
  rw [mem_sphere_iff] at hu
  have hu0 : u 0 = 1 ∨ u 0 = -1 := by
    have : (u 0 - 1) * (u 0 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hu0 with h | h
  · left; exact mk2_ext h hu1
  · right; exact mk2_ext h hu1

private lemma directionalWidth_nonneg {K : Set E2} (hK : IsCompact K) (u : E2) :
    0 ≤ directionalWidth K u := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp only [directionalWidth, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self, le_rfl]
  · obtain ⟨x, hx⟩ := hne
    have hA : BddAbove ((fun x => inner ℝ u x) '' K) := (hK.image (cont_inner u)).bddAbove
    have hB : BddBelow ((fun x => inner ℝ u x) '' K) := (hK.image (cont_inner u)).bddBelow
    have h1 : sInf ((fun x => inner ℝ u x) '' K) ≤ inner ℝ u x := csInf_le hB ⟨x, hx, rfl⟩
    have h2 : inner ℝ u x ≤ sSup ((fun x => inner ℝ u x) '' K) := le_csSup hA ⟨x, hx, rfl⟩
    simp only [directionalWidth]
    linarith

private lemma leastWidth_le_directionalWidth {K : Set E2} (hK : IsCompact K) {u : E2}
    (hu : u ∈ Metric.sphere (0 : E2) 1) : leastWidth K ≤ directionalWidth K u :=
  csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact directionalWidth_nonneg hK w⟩ ⟨u, hu, rfl⟩

private lemma nonempty_interior_of_leastWidth {K : Set E2} (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hw : (1 / 2 : ℝ) ≤ leastWidth K) : (interior K).Nonempty := by
  have he0 : e0 ∈ Metric.sphere (0 : E2) 1 := by
    rw [mem_sphere_iff]; change (0 : ℝ) ^ 2 + 1 ^ 2 = 1; norm_num
  have hne : K.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    have hle := leastWidth_le_directionalWidth isCompact_empty he0
    simp only [directionalWidth, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self] at hle
    linarith
  have hw0 : (1 / 2 : ℝ) ≤ directionalWidth K e0 := hw.trans (leastWidth_le_directionalWidth hKc he0)
  obtain ⟨a, haK, haMin⟩ := hKc.exists_isMinOn hne (cont_inner e0).continuousOn
  obtain ⟨b, hbK, hbMax⟩ := hKc.exists_isMaxOn hne (cont_inner e0).continuousOn
  have hab_ne : a ≠ b := by
    intro hab
    subst hab
    have hsup : sSup ((fun x => inner ℝ e0 x) '' K) ≤ inner ℝ e0 a :=
      csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hbMax hx)
    have hinf : inner ℝ e0 a ≤ sInf ((fun x => inner ℝ e0 x) '' K) :=
      le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact haMin hx)
    simp only [directionalWidth] at hw0
    linarith
  have hd_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne.symm)
  let u : E2 := mk2 (-(b 1 - a 1) / ‖b - a‖) ((b 0 - a 0) / ‖b - a‖)
  have hu_sph : u ∈ Metric.sphere (0 : E2) 1 := by
    rw [mem_sphere_iff]
    change (-(b 1 - a 1) / ‖b - a‖) ^ 2 + ((b 0 - a 0) / ‖b - a‖) ^ 2 = 1
    have hnsq : ‖b - a‖ ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      rw [norm_sq_eq, PiLp.sub_apply, PiLp.sub_apply]
    have hne0 : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
    calc (-(b 1 - a 1) / ‖b - a‖) ^ 2 + ((b 0 - a 0) / ‖b - a‖) ^ 2
        = ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) / ‖b - a‖ ^ 2 := by ring
      _ = ‖b - a‖ ^ 2 / ‖b - a‖ ^ 2 := by rw [hnsq]
      _ = 1 := div_self hne0
  have hwu : (1 / 2 : ℝ) ≤ directionalWidth K u :=
    hw.trans (leastWidth_le_directionalWidth hKc hu_sph)
  have hc_ex : ∃ c ∈ K, inner ℝ u c ≠ inner ℝ u a := by
    by_contra hall
    push Not at hall
    have hsup : sSup ((fun x => inner ℝ u x) '' K) ≤ inner ℝ u a :=
      csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact le_of_eq (hall x hx))
    have hinf : inner ℝ u a ≤ sInf ((fun x => inner ℝ u x) '' K) :=
      le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact le_of_eq (hall x hx).symm)
    simp only [directionalWidth] at hwu
    linarith
  obtain ⟨c, hcK, hcu⟩ := hc_ex
  let D : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
  have hD_ne : D ≠ 0 := by
    intro hD0
    apply hcu
    rw [inner_eq, inner_eq]
    have : u 0 * (c 0 - a 0) + u 1 * (c 1 - a 1) = D / ‖b - a‖ := by
      simp only [u, D, mk2_0, mk2_1]; ring
    rw [hD0, zero_div] at this
    linarith
  let t2 : E2 → ℝ := fun x => ((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) / D
  let t3 : E2 → ℝ := fun x => ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) / D
  let t1 : E2 → ℝ := fun x => 1 - t2 x - t3 x
  have ht2_cont : Continuous t2 :=
    ((((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).sub continuous_const).mul continuous_const).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).sub continuous_const).mul continuous_const)).div_const D
  have ht3_cont : Continuous t3 :=
    ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).sub continuous_const)).sub
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).sub continuous_const))).div_const D
  have ht1_cont : Continuous t1 := (continuous_const.sub ht2_cont).sub ht3_cont
  let U : Set E2 := {x | 0 < t1 x} ∩ {x | 0 < t2 x} ∩ {x | 0 < t3 x}
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const ht1_cont).inter (isOpen_lt continuous_const ht2_cont)).inter
      (isOpen_lt continuous_const ht3_cont)
  have hU_sub : U ⊆ K := by
    rintro x ⟨⟨h1, h2⟩, h3⟩
    change 0 < t1 x at h1
    change 0 < t2 x at h2
    change 0 < t3 x at h3
    have hdecomp : x = t1 x • a + (t2 x + t3 x) •
        ((t2 x / (t2 x + t3 x)) • b + (t3 x / (t2 x + t3 x)) • c) := by
      have hspos : t2 x + t3 x ≠ 0 := by linarith
      have hx_lin : x = t1 x • a + t2 x • b + t3 x • c := by
        apply mk2_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t1, t2, t3]
          have : D * (x 0 - ((1 - ((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) / D -
              ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) / D) * a 0 +
              ((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) / D * b 0 +
              ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) / D * c 0)) = 0 := by
            have h1' : D * (((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) / D) =
                (x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0) := mul_div_cancel₀ _ hD_ne
            have h2' : D * (((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) / D) =
                (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) := mul_div_cancel₀ _ hD_ne
            simp only [D] at h1' h2' ⊢
            linear_combination (a 0 - b 0) * h1' + (a 0 - c 0) * h2'
          have hzero := (mul_eq_zero.mp this).resolve_left hD_ne
          linarith
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t1, t2, t3]
          have : D * (x 1 - ((1 - ((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) / D -
              ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) / D) * a 1 +
              ((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) / D * b 1 +
              ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) / D * c 1)) = 0 := by
            have h1' : D * (((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) / D) =
                (x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0) := mul_div_cancel₀ _ hD_ne
            have h2' : D * (((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) / D) =
                (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) := mul_div_cancel₀ _ hD_ne
            simp only [D] at h1' h2' ⊢
            linear_combination (a 1 - b 1) * h1' + (a 1 - c 1) * h2'
          have hzero := (mul_eq_zero.mp this).resolve_left hD_ne
          linarith
      have h2' : (t2 x + t3 x) * (t2 x / (t2 x + t3 x)) = t2 x := mul_div_cancel₀ (t2 x) hspos
      have h3' : (t2 x + t3 x) * (t3 x / (t2 x + t3 x)) = t3 x := mul_div_cancel₀ (t3 x) hspos
      calc x = t1 x • a + t2 x • b + t3 x • c := hx_lin
        _ = t1 x • a + (t2 x • b + t3 x • c) := add_assoc _ _ _
        _ = t1 x • a + (((t2 x + t3 x) * (t2 x / (t2 x + t3 x))) • b +
              ((t2 x + t3 x) * (t3 x / (t2 x + t3 x))) • c) := by rw [h2', h3']
        _ = t1 x • a + (t2 x + t3 x) •
              ((t2 x / (t2 x + t3 x)) • b + (t3 x / (t2 x + t3 x)) • c) := by
            rw [smul_add, smul_smul, smul_smul]
    rw [hdecomp]
    have hbc : (t2 x / (t2 x + t3 x)) • b + (t3 x / (t2 x + t3 x)) • c ∈ K :=
      hKconv hbK hcK (div_nonneg h2.le (by linarith)) (div_nonneg h3.le (by linarith))
        (by rw [← add_div, div_self (by linarith)])
    exact hKconv haK hbc h1.le (by linarith) (by simp only [t1]; ring)
  let p : E2 := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
  have hp2 : t2 p = 1 / 3 := by
    simp only [t2, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : (((1 / 3 : ℝ) * a 0 + 1 / 3 * b 0 + 1 / 3 * c 0 - a 0) * (c 1 - a 1) -
        (1 / 3 * a 1 + 1 / 3 * b 1 + 1 / 3 * c 1 - a 1) * (c 0 - a 0)) = (1 / 3 : ℝ) * D := by
      simp only [D]; ring
    rw [this, mul_div_assoc, div_self hD_ne, mul_one]
  have hp3 : t3 p = 1 / 3 := by
    simp only [t3, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : ((b 0 - a 0) * ((1 / 3 : ℝ) * a 1 + 1 / 3 * b 1 + 1 / 3 * c 1 - a 1) -
        (b 1 - a 1) * (1 / 3 * a 0 + 1 / 3 * b 0 + 1 / 3 * c 0 - a 0)) = (1 / 3 : ℝ) * D := by
      simp only [D]; ring
    rw [this, mul_div_assoc, div_self hD_ne, mul_one]
  have hpU : p ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change 0 < t1 p; simp only [t1, hp2, hp3]; norm_num
    · change 0 < t2 p; rw [hp2]; norm_num
    · change 0 < t3 p; rw [hp3]; norm_num
  exact ⟨p, mem_interior.mpr ⟨U, hU_sub, hU_open, hpU⟩⟩

private lemma bisect_line {K₁ K₂ : Set E2} (hK₁c : IsCompact K₁) (hK₁conv : Convex ℝ K₁)
    (hK₁sub : K₁ ⊆ R) (hw₁ : (1 / 2 : ℝ) ≤ leastWidth K₁)
    (hK₂c : IsCompact K₂) (hK₂conv : Convex ℝ K₂)
    (hK₂sub : K₂ ⊆ R) (hw₂ : (1 / 2 : ℝ) ≤ leastWidth K₂)
    (hdisj : Disjoint (interior K₁) (interior K₂)) :
    ∃ u ∈ Metric.sphere (0 : E2) 1,
      (∀ x ∈ K₁, inner ℝ u x ≤ cR u) ∧ (∀ y ∈ K₂, cR u ≤ inner ℝ u y) := by
  have hne₁ : (interior K₁).Nonempty := nonempty_interior_of_leastWidth hK₁c hK₁conv hw₁
  have hne₂ : (interior K₂).Nonempty := nonempty_interior_of_leastWidth hK₂c hK₂conv hw₂
  obtain ⟨f, t, hf₁, hf₂⟩ :=
    geometric_hahn_banach_open hK₁conv.interior isOpen_interior hK₂conv.interior hdisj
  let w : E2 := mk2 (f (mk2 1 0)) (f (mk2 0 1))
  have hf_eq : ∀ x : E2, f x = inner ℝ w x := by
    intro x
    have hx : x = x 0 • mk2 1 0 + x 1 • mk2 0 1 := by
      apply mk2_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · change x 0 = x 0 * 1 + x 1 * 0; ring
      · change x 1 = x 0 * 0 + x 1 * 1; ring
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, inner_eq]
    change x 0 * f (mk2 1 0) + x 1 * f (mk2 0 1) = f (mk2 1 0) * x 0 + f (mk2 0 1) * x 1
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨a, ha⟩ := hne₁
    obtain ⟨b, hb⟩ := hne₂
    have h1 := hf₁ a ha
    have h2 := hf₂ b hb
    rw [hf_eq, hw0, inner_zero_left] at h1 h2
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : E2 := ‖w‖⁻¹ • w
  let t' : ℝ := ‖w‖⁻¹ * t
  have hu_sph : u ∈ Metric.sphere (0 : E2) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
      inv_mul_cancel₀ hw_pos.ne']
  have hcl₁ : K₁ = closure (interior K₁) := by
    rw [hK₁conv.closure_interior_eq_closure_of_nonempty_interior hne₁, hK₁c.isClosed.closure_eq]
  have hcl₂ : K₂ = closure (interior K₂) := by
    rw [hK₂conv.closure_interior_eq_closure_of_nonempty_interior hne₂, hK₂c.isClosed.closure_eq]
  have hle₁ : ∀ x ∈ K₁, inner ℝ u x ≤ t' := by
    intro x hx
    rw [hcl₁] at hx
    have hsub : interior K₁ ⊆ {z : E2 | inner ℝ u z ≤ t'} := by
      intro z hz
      have hlt := hf₁ z hz
      rw [hf_eq] at hlt
      simp only [Set.mem_ofPred_eq, u, inner_smul_left, RCLike.conj_to_real, t']
      exact mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hw_pos.le)
    have hclosed : IsClosed {z : E2 | inner ℝ u z ≤ t'} := isClosed_le (cont_inner u) continuous_const
    exact closure_minimal hsub hclosed hx
  have hge₂ : ∀ y ∈ K₂, t' ≤ inner ℝ u y := by
    intro y hy
    rw [hcl₂] at hy
    have hsub : interior K₂ ⊆ {z : E2 | t' ≤ inner ℝ u z} := by
      intro z hz
      have hge := hf₂ z hz
      rw [hf_eq] at hge
      simp only [Set.mem_ofPred_eq, u, inner_smul_left, RCLike.conj_to_real, t']
      exact mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hw_pos.le)
    have hclosed : IsClosed {z : E2 | t' ≤ inner ℝ u z} := isClosed_le continuous_const (cont_inner u)
    exact closure_minimal hsub hclosed hy
  have hK₁ne : K₁.Nonempty := hne₁.mono interior_subset
  have hK₂ne : K₂.Nonempty := hne₂.mono interior_subset
  have hbddA_R : BddAbove ((fun x => inner ℝ u x) '' R) := (R_compact.image (cont_inner u)).bddAbove
  have hbddB_R : BddBelow ((fun x => inner ℝ u x) '' R) := (R_compact.image (cont_inner u)).bddBelow
  have hsup₁ : sSup ((fun x => inner ℝ u x) '' K₁) ≤ t' :=
    csSup_le (hK₁ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hle₁ x hx)
  have hinf₁ : hR u - 1 ≤ sInf ((fun x => inner ℝ u x) '' K₁) := by
    rw [← sInf_R_eq hu_sph]
    exact le_csInf (hK₁ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact csInf_le hbddB_R ⟨x, hK₁sub hx, rfl⟩)
  have hw₁' : (1 / 2 : ℝ) ≤ directionalWidth K₁ u :=
    hw₁.trans (leastWidth_le_directionalWidth hK₁c hu_sph)
  have hsup₂ : sSup ((fun x => inner ℝ u x) '' K₂) ≤ hR u :=
    csSup_le (hK₂ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact le_csSup hbddA_R ⟨x, hK₂sub hx, rfl⟩)
  have hinf₂ : t' ≤ sInf ((fun x => inner ℝ u x) '' K₂) :=
    le_csInf (hK₂ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hge₂ y hy)
  have hw₂' : (1 / 2 : ℝ) ≤ directionalWidth K₂ u :=
    hw₂.trans (leastWidth_le_directionalWidth hK₂c hu_sph)
  simp only [directionalWidth] at hw₁' hw₂'
  have ht'_eq : t' = cR u := by simp only [cR]; linarith
  rw [ht'_eq] at hle₁ hge₂
  exact ⟨u, hu_sph, hle₁, hge₂⟩

private lemma two_at_v0 {K₁ K₂ : Set E2} (hK₁c : IsCompact K₁) (hK₁conv : Convex ℝ K₁)
    (hK₁sub : K₁ ⊆ R) (hw₁ : (1 / 2 : ℝ) ≤ leastWidth K₁)
    (hK₂c : IsCompact K₂) (hK₂conv : Convex ℝ K₂)
    (hK₂sub : K₂ ⊆ R) (hw₂ : (1 / 2 : ℝ) ≤ leastWidth K₂)
    (hdisj : Disjoint (interior K₁) (interior K₂))
    (hv₁ : v0 ∈ K₁) (hv₂ : v0 ∈ K₂) :
    (v1 ∈ K₁ ∧ v2 ∈ K₂) ∨ (v2 ∈ K₁ ∧ v1 ∈ K₂) := by
  obtain ⟨u, hu_sph, hle₁, hge₂⟩ :=
    bisect_line hK₁c hK₁conv hK₁sub hw₁ hK₂c hK₂conv hK₂sub hw₂ hdisj
  have hceq : cR u = inner ℝ u v0 := le_antisymm (hge₂ v0 hv₂) (hle₁ v0 hv₁)
  have hu_cases := cR_eq_v0_imp hu_sph hceq
  have hleft_mem : ∀ {K : Set E2}, IsCompact K → K ⊆ R → (1 / 2 : ℝ) ≤ leastWidth K →
      (∀ x ∈ K, x 0 ≤ 0) → v1 ∈ K := by
    intro K hKc hKsub hKw hKx
    have he_x : mk2 1 0 ∈ Metric.sphere (0 : E2) 1 := by
      rw [mem_sphere_iff]; change (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num
    have hne : K.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      have hle := leastWidth_le_directionalWidth isCompact_empty he_x
      simp only [directionalWidth, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self] at hle
      linarith
    have hwx : (1 / 2 : ℝ) ≤ directionalWidth K (mk2 1 0) :=
      hKw.trans (leastWidth_le_directionalWidth hKc he_x)
    have hinner : ∀ x : E2, inner ℝ (mk2 1 0) x = x 0 := fun x => by
      rw [inner_eq]; change 1 * x 0 + 0 * x 1 = x 0; ring
    have hsup : sSup ((fun x => inner ℝ (mk2 1 0) x) '' K) ≤ 0 :=
      csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hinner]; exact hKx x hx)
    obtain ⟨x, hxK, hxMin⟩ := hKc.exists_isMinOn hne (cont_inner (mk2 1 0)).continuousOn
    have hinf : inner ℝ (mk2 1 0) x ≤ sInf ((fun y => inner ℝ (mk2 1 0) y) '' K) :=
      le_csInf (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxMin hy)
    simp only [directionalWidth] at hwx
    have hx0 : x 0 ≤ -1 / 2 := by rw [hinner] at hinf; linarith
    have hxR : (x 0 - 1 / 2) ^ 2 + (x 1 + t3 / 2) ^ 2 ≤ 1 := by
      simpa only [v2, mk2_0, mk2_1, neg_div, sub_neg_eq_add] using
        (mem_closedBall_iff x v2).mp (hKsub hxK).2
    have hxeq : x = v1 := by
      apply mk2_ext
      · change x 0 = -1 / 2; nlinarith [sq_nonneg (x 1 + t3 / 2)]
      · change x 1 = -t3 / 2; nlinarith
    rwa [← hxeq]
  have hright_mem : ∀ {K : Set E2}, IsCompact K → K ⊆ R → (1 / 2 : ℝ) ≤ leastWidth K →
      (∀ x ∈ K, 0 ≤ x 0) → v2 ∈ K := by
    intro K hKc hKsub hKw hKx
    have he_x : mk2 1 0 ∈ Metric.sphere (0 : E2) 1 := by
      rw [mem_sphere_iff]; change (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num
    have hne : K.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      have hle := leastWidth_le_directionalWidth isCompact_empty he_x
      simp only [directionalWidth, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self] at hle
      linarith
    have hwx : (1 / 2 : ℝ) ≤ directionalWidth K (mk2 1 0) :=
      hKw.trans (leastWidth_le_directionalWidth hKc he_x)
    have hinner : ∀ x : E2, inner ℝ (mk2 1 0) x = x 0 := fun x => by
      rw [inner_eq]; change 1 * x 0 + 0 * x 1 = x 0; ring
    have hinf : 0 ≤ sInf ((fun x => inner ℝ (mk2 1 0) x) '' K) :=
      le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hinner]; exact hKx x hx)
    obtain ⟨x, hxK, hxMax⟩ := hKc.exists_isMaxOn hne (cont_inner (mk2 1 0)).continuousOn
    have hsup : sSup ((fun y => inner ℝ (mk2 1 0) y) '' K) ≤ inner ℝ (mk2 1 0) x :=
      csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxMax hy)
    simp only [directionalWidth] at hwx
    have hx0 : 1 / 2 ≤ x 0 := by rw [hinner] at hsup; linarith
    have hxR : (x 0 + 1 / 2) ^ 2 + (x 1 + t3 / 2) ^ 2 ≤ 1 := by
      simpa only [v1, mk2_0, mk2_1, neg_div, sub_neg_eq_add] using
        (mem_closedBall_iff x v1).mp (hKsub hxK).1.2
    have hxeq : x = v2 := by
      apply mk2_ext
      · change x 0 = 1 / 2; nlinarith [sq_nonneg (x 1 + t3 / 2)]
      · change x 1 = -t3 / 2; nlinarith
    rwa [← hxeq]
  rcases hu_cases with rfl | rfl
  · have hc0 : cR (mk2 1 0) = 0 := by rw [hceq, inner_eq]; change 1 * 0 + 0 * t3 = 0; ring
    rw [hc0] at hle₁ hge₂
    left
    refine ⟨hleft_mem hK₁c hK₁sub hw₁ (fun x hx => ?_),
      hright_mem hK₂c hK₂sub hw₂ (fun y hy => ?_)⟩
    · have := hle₁ x hx; rw [inner_eq] at this; change 1 * x 0 + 0 * x 1 ≤ 0 at this; linarith
    · have := hge₂ y hy; rw [inner_eq] at this; change 0 ≤ 1 * y 0 + 0 * y 1 at this; linarith
  · have hc0 : cR (mk2 (-1) 0) = 0 := by rw [hceq, inner_eq]; change (-1) * 0 + 0 * t3 = 0; ring
    rw [hc0] at hle₁ hge₂
    right
    refine ⟨hright_mem hK₁c hK₁sub hw₁ (fun x hx => ?_),
      hleft_mem hK₂c hK₂sub hw₂ (fun y hy => ?_)⟩
    · have := hle₁ x hx; rw [inner_eq] at this; change (-1) * x 0 + 0 * x 1 ≤ 0 at this; linarith
    · have := hge₂ y hy; rw [inner_eq] at this; change 0 ≤ (-1) * y 0 + 0 * y 1 at this; linarith

private lemma no_three_at_v0 {K₁ K₂ K₃ : Set E2}
    (h1c : IsCompact K₁) (h1v : Convex ℝ K₁) (h1s : K₁ ⊆ R) (h1w : (1 / 2 : ℝ) ≤ leastWidth K₁)
    (h2c : IsCompact K₂) (h2v : Convex ℝ K₂) (h2s : K₂ ⊆ R) (h2w : (1 / 2 : ℝ) ≤ leastWidth K₂)
    (h3c : IsCompact K₃) (h3v : Convex ℝ K₃) (h3s : K₃ ⊆ R) (h3w : (1 / 2 : ℝ) ≤ leastWidth K₃)
    (hd12 : Disjoint (interior K₁) (interior K₂))
    (hd13 : Disjoint (interior K₁) (interior K₃))
    (hd23 : Disjoint (interior K₂) (interior K₃))
    (hv1 : v0 ∈ K₁) (hv2 : v0 ∈ K₂) (hv3 : v0 ∈ K₃) : False := by
  have hsep : ∀ {A B : Set E2}, IsCompact A → Convex ℝ A → A ⊆ R → (1 / 2 : ℝ) ≤ leastWidth A →
      IsCompact B → Convex ℝ B → B ⊆ R → (1 / 2 : ℝ) ≤ leastWidth B →
      Disjoint (interior A) (interior B) → v0 ∈ A → v0 ∈ B →
      ((∀ x ∈ A, x 0 ≤ 0) ∧ (∀ y ∈ B, 0 ≤ y 0)) ∨
        ((∀ x ∈ A, 0 ≤ x 0) ∧ (∀ y ∈ B, y 0 ≤ 0)) := by
    intro A B hAc hAv hAs hAw hBc hBv hBs hBw hAB hvA hvB
    obtain ⟨u, hu_sph, hleA, hgeB⟩ := bisect_line hAc hAv hAs hAw hBc hBv hBs hBw hAB
    have hceq : cR u = inner ℝ u v0 := le_antisymm (hgeB v0 hvB) (hleA v0 hvA)
    rcases cR_eq_v0_imp hu_sph hceq with rfl | rfl
    · have hc0 : cR (mk2 1 0) = 0 := by rw [hceq, inner_eq]; change 1 * 0 + 0 * t3 = 0; ring
      rw [hc0] at hleA hgeB
      left
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have := hleA x hx; rw [inner_eq] at this; change 1 * x 0 + 0 * x 1 ≤ 0 at this; linarith
      · have := hgeB y hy; rw [inner_eq] at this; change 0 ≤ 1 * y 0 + 0 * y 1 at this; linarith
    · have hc0 : cR (mk2 (-1) 0) = 0 := by rw [hceq, inner_eq]; change (-1) * 0 + 0 * t3 = 0; ring
      rw [hc0] at hleA hgeB
      right
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have := hleA x hx; rw [inner_eq] at this; change (-1) * x 0 + 0 * x 1 ≤ 0 at this; linarith
      · have := hgeB y hy; rw [inner_eq] at this; change 0 ≤ (-1) * y 0 + 0 * y 1 at this; linarith
  have hnot_zero : ∀ {A : Set E2}, IsCompact A → (1 / 2 : ℝ) ≤ leastWidth A →
      ¬ (∀ x ∈ A, x 0 = 0) := by
    intro A hAc hAw hall
    have he_x : mk2 1 0 ∈ Metric.sphere (0 : E2) 1 := by
      rw [mem_sphere_iff]; change (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num
    have hwx : (1 / 2 : ℝ) ≤ directionalWidth A (mk2 1 0) :=
      hAw.trans (leastWidth_le_directionalWidth hAc he_x)
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp only [directionalWidth, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self] at hwx
      linarith
    · have hinner : ∀ x ∈ A, inner ℝ (mk2 1 0) x = 0 := fun x hx => by
        rw [inner_eq]; change 1 * x 0 + 0 * x 1 = 0; rw [hall x hx]; ring
      have hsup : sSup ((fun x => inner ℝ (mk2 1 0) x) '' A) ≤ 0 :=
        csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact le_of_eq (hinner x hx))
      have hinf : 0 ≤ sInf ((fun x => inner ℝ (mk2 1 0) x) '' A) :=
        le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact le_of_eq (hinner x hx).symm)
      simp only [directionalWidth] at hwx
      linarith
  have h12 := hsep h1c h1v h1s h1w h2c h2v h2s h2w hd12 hv1 hv2
  have h13 := hsep h1c h1v h1s h1w h3c h3v h3s h3w hd13 hv1 hv3
  have h23 := hsep h2c h2v h2s h2w h3c h3v h3s h3w hd23 hv2 hv3
  rcases h12 with ⟨h1le, h2ge⟩ | ⟨h1ge, h2le⟩
  · rcases h13 with ⟨_, h3ge⟩ | ⟨h1ge, _⟩
    · rcases h23 with ⟨h2le, _⟩ | ⟨_, h3le⟩
      · exact hnot_zero h2c h2w (fun x hx => le_antisymm (h2le x hx) (h2ge x hx))
      · exact hnot_zero h3c h3w (fun x hx => le_antisymm (h3le x hx) (h3ge x hx))
    · exact hnot_zero h1c h1w (fun x hx => le_antisymm (h1le x hx) (h1ge x hx))
  · rcases h13 with ⟨h1le, _⟩ | ⟨_, h3le⟩
    · exact hnot_zero h1c h1w (fun x hx => le_antisymm (h1le x hx) (h1ge x hx))
    · rcases h23 with ⟨_, h3ge⟩ | ⟨h2ge, _⟩
      · exact hnot_zero h3c h3w (fun x hx => le_antisymm (h3le x hx) (h3ge x hx))
      · exact hnot_zero h2c h2w (fun x hx => le_antisymm (h2le x hx) (h2ge x hx))

private lemma rot_disjoint_interior {K₁ K₂ : Set E2}
    (hd : Disjoint (interior K₁) (interior K₂)) :
    Disjoint (interior (rot '' K₁)) (interior (rot '' K₂)) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  have hmem : ∀ {K : Set E2}, y ∈ interior (rot '' K) → rot (rot y) ∈ interior K := by
    intro K hy
    refine mem_interior.mpr ⟨rot ⁻¹' interior (rot '' K), ?_,
      isOpen_interior.preimage rot_cont, ?_⟩
    · intro x hx
      have hrx : rot x ∈ rot '' K := interior_subset hx
      rcases hrx with ⟨z, hz, hzx⟩
      rw [← rot_injective hzx]
      exact hz
    · change rot (rot (rot y)) ∈ interior (rot '' K)
      rwa [rot_rot_rot]
  exact Set.disjoint_left.mp hd (hmem hy1) (hmem hy2)

private lemma width_lt_half_of_bounds {K : Set E2} (hKc : IsCompact K) (hne : K.Nonempty)
    {w : E2} (hw : w ∈ Metric.sphere (0 : E2) 1) {L U : ℝ}
    (hL : ∀ x ∈ K, L ≤ inner ℝ w x) (hU : ∀ x ∈ K, inner ℝ w x ≤ U) (hlt : U - L < 1 / 2) :
    leastWidth K < 1 / 2 := by
  have hsup : sSup ((fun x => inner ℝ w x) '' K) ≤ U :=
    csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hU x hx)
  have hinf : L ≤ sInf ((fun x => inner ℝ w x) '' K) :=
    le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hL x hx)
  have hdw : directionalWidth K w < 1 / 2 := by simp only [directionalWidth]; linarith
  exact (leastWidth_le_directionalWidth hKc hw).trans_lt hdw

private lemma case1_wlog {K : Set E2} (hKc : IsCompact K) (hne : K.Nonempty)
    {u₀ u₁ u₂ : E2} (hu₀ : u₀ ∈ Metric.sphere (0 : E2) 1)
    (hu₁ : u₁ ∈ Metric.sphere (0 : E2) 1) (hu₂ : u₂ ∈ Metric.sphere (0 : E2) 1)
    (h0 : ∀ x ∈ K, inner ℝ u₀ x ≤ cR u₀) (h1 : ∀ x ∈ K, inner ℝ u₁ x ≤ cR u₁)
    (h2 : ∀ x ∈ K, inner ℝ u₂ x ≤ cR u₂)
    {α₀ α₁ α₂ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hle₁ : α₁ ≤ α₀) (hle₂ : α₂ ≤ α₀)
    (hsum : α₀ • u₀ + α₁ • u₁ + α₂ • u₂ = 0) : leastWidth K < 1 / 2 := by
  refine width_lt_half_of_bounds hKc hne hu₀ (L := -2 * r0) (U := r0) ?_ ?_ ?_
  · intro x hx
    have hdot : α₀ * inner ℝ u₀ x + α₁ * inner ℝ u₁ x + α₂ * inner ℝ u₂ x = 0 := by
      have h := congr_arg (fun v => inner ℝ v x) hsum
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left] at h
      exact h
    have hb1 : inner ℝ u₁ x ≤ r0 := (h1 x hx).trans (cR_le_r0 hu₁)
    have hb2 : inner ℝ u₂ x ≤ r0 := (h2 x hx).trans (cR_le_r0 hu₂)
    have h1' : α₁ * inner ℝ u₁ x ≤ α₀ * r0 := by nlinarith [r0_pos]
    have h2' : α₂ * inner ℝ u₂ x ≤ α₀ * r0 := by nlinarith [r0_pos]
    nlinarith
  · intro x hx
    exact (h0 x hx).trans (cR_le_r0 hu₀)
  · simp only [r0]
    linarith [t3_lt]

private lemma cR_le_neg_quad {a : E2} (ha : a ∈ Metric.sphere (0 : E2) 1)
    (ha0 : 1 / 2 ≤ a 0) (ha1 : 0 ≤ a 1) :
    cR a ≤ 1 / 2 - a 0 / 2 - a 1 * t3 / 2 ∧ 1 / 2 - a 0 / 2 - a 1 * t3 / 2 ≤ 0 := by
  have h1 : cR a ≤ 1 / 2 - a 0 / 2 - a 1 * t3 / 2 := by
    have hv := cR_le_vertex ha v1_mem_R
    rw [inner_eq] at hv
    change cR a ≤ 1 / 2 + (a 0 * (-1 / 2) + a 1 * (-t3 / 2)) at hv
    linarith
  refine ⟨h1, ?_⟩
  rw [mem_sphere_iff] at ha
  have hle_sa : a 1 ≤ s3 * a 0 := by
    have hsq : a 1 ^ 2 ≤ (s3 * a 0) ^ 2 := by rw [mul_pow, s3_sq]; nlinarith
    nlinarith [mul_nonneg s3_pos.le (by linarith : (0 : ℝ) ≤ a 0)]
  have hsq : 1 ≤ (a 0 + a 1 * t3) ^ 2 := by
    have hid : (a 0 + a 1 * t3) ^ 2 = (a 0 ^ 2 + a 1 ^ 2) + (t3 ^ 2 - 1) * a 1 ^ 2 +
        2 * t3 * a 0 * a 1 := by ring
    rw [ha, t3_sq] at hid
    have hprod : a 1 ^ 2 ≤ 3 * t3 * a 0 * a 1 := by
      have : a 1 ^ 2 ≤ (s3 * a 0) * a 1 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hle_sa ha1
      rw [s3_eq_three_t3] at this
      linarith
    linarith
  have hpos : 0 ≤ a 0 + a 1 * t3 := by nlinarith [t3_pos]
  nlinarith

private lemma subcase_pos_neg_ge {K : Set E2} (hKc : IsCompact K) (hne : K.Nonempty) (hKsub : K ⊆ R)
    {a b : E2} (ha : a ∈ Metric.sphere (0 : E2) 1) (hb : b ∈ Metric.sphere (0 : E2) 1)
    (hKa : ∀ x ∈ K, inner ℝ a x ≤ cR a) (hKb : ∀ x ∈ K, inner ℝ b x ≤ cR b)
    (hdet : 0 < det2 a b) (ha0 : 1 / 2 ≤ a 0) (ha1 : 0 ≤ a 1)
    (hd : 21 / 25 ≤ -(a 0 * b 0 + a 1 * b 1)) : leastWidth K < 1 / 2 := by
  have ⟨hca_lin, hca_le0⟩ := cR_le_neg_quad ha ha0 ha1
  have hcb_r0 : cR b ≤ r0 := cR_le_r0 hb
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 = 1 := (mem_sphere_iff a).mp ha
  have hb_sq : b 0 ^ 2 + b 1 ^ 2 = 1 := (mem_sphere_iff b).mp hb
  let d : ℝ := -(a 0 * b 0 + a 1 * b 1)
  let dt : ℝ := det2 a b
  have hpyth : d ^ 2 + dt ^ 2 = 1 := by
    have : d ^ 2 + dt ^ 2 = (a 0 ^ 2 + a 1 ^ 2) * (b 0 ^ 2 + b 1 ^ 2) := by
      simp only [d, dt, det2]; ring
    rw [this, ha_sq, hb_sq, mul_one]
  have hdt_lt : dt < 14 / 25 := by
    have : dt ^ 2 < (14 / 25 : ℝ) ^ 2 := by nlinarith only [hpyth, hd]
    nlinarith only [this, hdet]
  refine width_lt_half_of_bounds hKc hne ha
    (L := -(r0 + (14 / 25 : ℝ) * t3) / (21 / 25)) (U := 0) ?_ ?_ ?_
  · intro x hx
    have hxR : x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 3 := R_norm_sq_le (hKsub hx)
    have hdecomp : inner ℝ b x = -d * inner ℝ a x + dt * (-a 1 * x 0 + a 0 * x 1) := by
      rw [inner_eq, inner_eq]; simp only [d, dt, det2]
      linear_combination -(b 0 * x 0 + b 1 * x 1) * ha_sq
    have hperp : |(-a 1 * x 0 + a 0 * x 1)| ≤ t3 := by
      have hcs : (-a 1 * x 0 + a 0 * x 1) ^ 2 ≤ (a 0 ^ 2 + a 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
        nlinarith [sq_nonneg (a 0 * x 0 + a 1 * x 1)]
      rw [ha_sq, one_mul] at hcs
      have hsq : (-a 1 * x 0 + a 0 * x 1) ^ 2 ≤ t3 ^ 2 := by rw [t3_sq]; linarith
      exact abs_le.mpr ⟨by nlinarith [t3_pos], by nlinarith [t3_pos]⟩
    have hbx : inner ℝ b x ≤ r0 := (hKb x hx).trans hcb_r0
    have h1 : d * (-inner ℝ a x) ≤ r0 + (14 / 25 : ℝ) * t3 := by
      have h2 : -t3 ≤ -a 1 * x 0 + a 0 * x 1 := (abs_le.mp hperp).1
      nlinarith [t3_pos]
    have hax_le0 : inner ℝ a x ≤ 0 := (hKa x hx).trans (hca_lin.trans hca_le0)
    nlinarith [r0_pos, t3_pos]
  · intro x hx
    exact (hKa x hx).trans (hca_lin.trans hca_le0)
  · simp only [r0]
    nlinarith [s3_gt, s3_mul_t3, t3_pos]

private lemma subcase_pos_neg_margin {a0 a1 p dt : ℝ}
    (ha0 : 1 / 2 ≤ a0) (ha0_le : a0 ≤ 21 / 25) (ha1 : 0 ≤ a1) (ha_sq : a0 ^ 2 + a1 ^ 2 = 1)
    (hp_ge : 1 / 2 ≤ p) (hp_ge25 : 25 / 42 ≤ p) (hdt_gt : 27 / 50 < dt) :
    0 < r0 * dt - (p * (1 / 2 - a0 / 2 - a1 * t3 / 2) + a0 * r0) := by
  have hsec : s3 / 2 + 1 / 2 - a0 ≤ a1 := by
    have hid : a1 ^ 2 - (s3 / 2 + 1 / 2 - a0) ^ 2 =
        (a0 - 1 / 2) * (s3 - 2 * a0) + (a0 ^ 2 + a1 ^ 2 - 1) - (s3 ^ 2 - 3) / 4 := by ring
    rw [ha_sq, s3_sq] at hid
    have hnn : 0 ≤ a1 ^ 2 - (s3 / 2 + 1 / 2 - a0) ^ 2 := by
      have h1 : 0 ≤ (a0 - 1 / 2) * (s3 - 2 * a0) :=
        mul_nonneg (by linarith only [ha0]) (by linarith only [ha0_le, s3_gt])
      linarith only [hid, h1]
    nlinarith only [hnn, ha1]
  let ca : ℝ := 1 / 2 - a0 / 2 - a1 * t3 / 2
  have hneg_ca : (1 / 2 - t3 / 2) * (a0 - 1 / 2) ≤ -ca := by
    have h1 : (s3 / 2 + 1 / 2 - a0) * t3 ≤ a1 * t3 := mul_le_mul_of_nonneg_right hsec t3_pos.le
    have h2 : (s3 / 2 + 1 / 2 - a0) * t3 = 1 / 2 + t3 / 2 - a0 * t3 := by
      calc (s3 / 2 + 1 / 2 - a0) * t3
          = (s3 * t3) / 2 + t3 / 2 - a0 * t3 := by ring
        _ = 1 / 2 + t3 / 2 - a0 * t3 := by rw [s3_mul_t3]
    have h3 : (1 / 2 - t3 / 2) * (a0 - 1 / 2) = a0 / 2 - 1 / 4 - a0 * t3 / 2 + t3 / 4 := by ring
    have hca_def : -ca = a0 / 2 + a1 * t3 / 2 - 1 / 2 := by simp only [ca]; ring
    linarith only [h1, h2, h3, hca_def]
  have h1 : (25 / 42 : ℝ) * ((1 / 2 - t3 / 2) * (a0 - 1 / 2)) ≤ p * (-ca) := by
    have hpos : 0 ≤ (1 / 2 - t3 / 2) * (a0 - 1 / 2) :=
      mul_nonneg (by linarith only [t3_lt]) (by linarith only [ha0])
    have hstep1 : (25 / 42 : ℝ) * ((1 / 2 - t3 / 2) * (a0 - 1 / 2)) ≤
        p * ((1 / 2 - t3 / 2) * (a0 - 1 / 2)) := mul_le_mul_of_nonneg_right hp_ge25 hpos
    have hstep2 : p * ((1 / 2 - t3 / 2) * (a0 - 1 / 2)) ≤ p * (-ca) :=
      mul_le_mul_of_nonneg_left hneg_ca (by linarith only [hp_ge])
    exact hstep1.trans hstep2
  have hcoeff : 0 < (25 / 42 : ℝ) * (1 / 2 - t3 / 2) - r0 := by
    have hr0_def : r0 = t3 - 1 / 2 := rfl
    linarith only [t3_lt, hr0_def]
  have h2 : r0 * (1 / 25 : ℝ) + ((25 / 42 : ℝ) * (1 / 2 - t3 / 2) - r0) * (a0 - 1 / 2) =
      r0 * (27 / 50) - a0 * r0 + (25 / 42 : ℝ) * ((1 / 2 - t3 / 2) * (a0 - 1 / 2)) := by ring
  have h3 : r0 * (27 / 50) < r0 * dt := mul_lt_mul_of_pos_left hdt_gt r0_pos
  have h4 : 0 ≤ ((25 / 42 : ℝ) * (1 / 2 - t3 / 2) - r0) * (a0 - 1 / 2) :=
    mul_nonneg hcoeff.le (by linarith only [ha0])
  have hneg : p * (-ca) = -(p * ca) := by ring
  change 0 < r0 * dt - (p * ca + a0 * r0)
  linarith only [h1, h2, h3, h4, r0_pos, hneg]

private lemma subcase_pos_neg_lt {K : Set E2} (hKc : IsCompact K) (hne : K.Nonempty) (hKsub : K ⊆ R)
    {a b : E2} (ha : a ∈ Metric.sphere (0 : E2) 1) (hb : b ∈ Metric.sphere (0 : E2) 1)
    (hKa : ∀ x ∈ K, inner ℝ a x ≤ cR a) (hKb : ∀ x ∈ K, inner ℝ b x ≤ cR b)
    (hdet : 0 < det2 a b) (ha0 : 1 / 2 ≤ a 0) (ha1 : 0 ≤ a 1)
    (hb0 : b 0 ≤ -1 / 2) (hb1 : b 1 < 0) (hd : -(a 0 * b 0 + a 1 * b 1) < 21 / 25) :
    leastWidth K < 1 / 2 := by
  have ⟨hca_lin, _⟩ := cR_le_neg_quad ha ha0 ha1
  have hcb_r0 : cR b ≤ r0 := cR_le_r0 hb
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 = 1 := (mem_sphere_iff a).mp ha
  have hb_sq : b 0 ^ 2 + b 1 ^ 2 = 1 := (mem_sphere_iff b).mp hb
  let d : ℝ := -(a 0 * b 0 + a 1 * b 1)
  let dt : ℝ := det2 a b
  have hpyth : d ^ 2 + dt ^ 2 = 1 := by
    have : d ^ 2 + dt ^ 2 = (a 0 ^ 2 + a 1 ^ 2) * (b 0 ^ 2 + b 1 ^ 2) := by
      simp only [d, dt, det2]; ring
    rw [this, ha_sq, hb_sq, mul_one]
  let p : ℝ := -b 0
  let q : ℝ := -b 1
  have hp_ge : 1 / 2 ≤ p := by simp only [p]; linarith
  have hp_le : p ≤ 1 := by
    have : p ^ 2 ≤ 1 := by simp only [p]; nlinarith only [hb_sq, sq_nonneg (b 1)]
    nlinarith only [this, hp_ge]
  have hq_pos : 0 < q := by simp only [q]; linarith
  have ha0_eq : a 0 = p * d - q * dt := by
    simp only [p, q, d, dt, det2]
    linear_combination -a 0 * hb_sq
  have ha0_le_pd : a 0 ≤ p * (21 / 25) := by
    have h1 : p * d ≤ p * (21 / 25) := mul_le_mul_of_nonneg_left hd.le (by linarith only [hp_ge])
    have h2 : 0 ≤ q * dt := mul_nonneg hq_pos.le hdet.le
    linarith only [ha0_eq, h1, h2]
  have ha0_le : a 0 ≤ 21 / 25 := by linarith only [ha0_le_pd, hp_le]
  have hp_ge25 : 25 / 42 ≤ p := by linarith only [ha0_le_pd, ha0]
  have hdt_gt : 27 / 50 < dt := by
    have hd_pos : 0 < d := by
      have h1 : 0 < p * d := by
        have hqdt : 0 ≤ q * dt := mul_nonneg hq_pos.le hdet.le
        linarith only [ha0_eq, ha0, hqdt]
      nlinarith only [h1, hp_ge]
    have hd_sq_lt : d ^ 2 < (21 / 25 : ℝ) ^ 2 := by nlinarith only [hd, hd_pos]
    have hdt_sq : (27 / 50 : ℝ) ^ 2 < dt ^ 2 := by linarith only [hpyth, hd_sq_lt]
    nlinarith only [hdt_sq, hdet]
  let ca : ℝ := 1 / 2 - a 0 / 2 - a 1 * t3 / 2
  have hmargin : 0 < r0 * dt - (p * ca + a 0 * r0) :=
    subcase_pos_neg_margin ha0 ha0_le ha1 ha_sq hp_ge hp_ge25 hdt_gt
  have he0_sph : e0 ∈ Metric.sphere (0 : E2) 1 := by
    rw [mem_sphere_iff]; change (0 : ℝ) ^ 2 + 1 ^ 2 = 1; norm_num
  refine width_lt_half_of_bounds hKc hne he0_sph
    (L := t3 - 1) (U := (p * ca + a 0 * r0) / dt) ?_ ?_ ?_
  · intro x hx
    have h0 : x 0 ^ 2 + (x 1 - t3) ^ 2 ≤ 1 := by
      simpa only [v0, mk2_0, mk2_1, sub_zero] using
        (mem_closedBall_iff x v0).mp (hKsub hx).1.1
    rw [inner_eq]
    change t3 - 1 ≤ 0 * x 0 + 1 * x 1
    nlinarith only [h0, sq_nonneg (x 0)]
  · intro x hx
    rw [inner_eq]
    change 0 * x 0 + 1 * x 1 ≤ (p * ca + a 0 * r0) / dt
    rw [le_div_iff₀ hdet]
    have hid : x 1 * dt = p * inner ℝ a x + a 0 * inner ℝ b x := by
      rw [inner_eq, inner_eq]; simp only [p, dt, det2]; ring
    have hax : inner ℝ a x ≤ ca := (hKa x hx).trans hca_lin
    have hbx : inner ℝ b x ≤ r0 := (hKb x hx).trans hcb_r0
    have hbound : p * inner ℝ a x + a 0 * inner ℝ b x ≤ p * ca + a 0 * r0 := by
      have hpa : p * inner ℝ a x ≤ p * ca := mul_le_mul_of_nonneg_left hax (by linarith only [hp_ge])
      have hab : a 0 * inner ℝ b x ≤ a 0 * r0 := mul_le_mul_of_nonneg_left hbx (by linarith only [ha0])
      linarith only [hpa, hab]
    linarith only [hid, hbound]
  · have hU_lt : (p * ca + a 0 * r0) / dt < r0 := (div_lt_iff₀ hdet).mpr (by linarith only [hmargin])
    have hr0_def : r0 = t3 - 1 / 2 := rfl
    linarith only [hU_lt, hr0_def]

private lemma subcase_pos_neg {K : Set E2} (hKc : IsCompact K) (hne : K.Nonempty) (hKsub : K ⊆ R)
    {a b : E2} (ha : a ∈ Metric.sphere (0 : E2) 1) (hb : b ∈ Metric.sphere (0 : E2) 1)
    (hKa : ∀ x ∈ K, inner ℝ a x ≤ cR a) (hKb : ∀ x ∈ K, inner ℝ b x ≤ cR b)
    (hdet : 0 < det2 a b) (ha0 : 1 / 2 ≤ a 0) (ha1 : 0 ≤ a 1)
    (hb0 : b 0 ≤ -1 / 2) (hb1 : b 1 < 0) : leastWidth K < 1 / 2 := by
  by_cases hd : 21 / 25 ≤ -(a 0 * b 0 + a 1 * b 1)
  · exact subcase_pos_neg_ge hKc hne hKsub ha hb hKa hKb hdet ha0 ha1 hd
  · exact subcase_pos_neg_lt hKc hne hKsub ha hb hKa hKb hdet ha0 ha1 hb0 hb1 (not_le.mp hd)

private lemma canonical_pair_lt_half {K : Set E2} (hKc : IsCompact K) (hne : K.Nonempty)
    (hKsub : K ⊆ R) {a b : E2} (ha : a ∈ Metric.sphere (0 : E2) 1)
    (hb : b ∈ Metric.sphere (0 : E2) 1)
    (hKa : ∀ x ∈ K, inner ℝ a x ≤ cR a) (hKb : ∀ x ∈ K, inner ℝ b x ≤ cR b)
    (hdet : 0 < det2 a b) (ha0 : 1 / 2 ≤ a 0) (hb0 : b 0 ≤ -1 / 2) :
    leastWidth K < 1 / 2 := by
  by_cases ha1 : 0 ≤ a 1
  · by_cases hb1 : 0 ≤ b 1
    · have hca0 : cR a ≤ 0 := (cR_le_neg_quad ha ha0 ha1).1.trans (cR_le_neg_quad ha ha0 ha1).2
      have hrb : reflx b ∈ Metric.sphere (0 : E2) 1 := refl_sphere hb
      have hcb0 : cR b ≤ 0 := by
        rw [← cR_refl b]
        have h := cR_le_neg_quad hrb (by rw [refl_0]; linarith) (by rw [refl_1]; exact hb1)
        exact h.1.trans h.2
      have he0_sph : e0 ∈ Metric.sphere (0 : E2) 1 := by
        rw [mem_sphere_iff]; change (0 : ℝ) ^ 2 + 1 ^ 2 = 1; norm_num
      refine width_lt_half_of_bounds hKc hne he0_sph (L := t3 - 1) (U := 0) ?_ ?_ ?_
      · intro x hx
        have h0 : x 0 ^ 2 + (x 1 - t3) ^ 2 ≤ 1 := by
          simpa only [v0, mk2_0, mk2_1, sub_zero] using
            (mem_closedBall_iff x v0).mp (hKsub hx).1.1
        rw [inner_eq]; change t3 - 1 ≤ 0 * x 0 + 1 * x 1; nlinarith [sq_nonneg (x 0)]
      · intro x hx
        rw [inner_eq]; change 0 * x 0 + 1 * x 1 ≤ 0
        have hid : x 1 * det2 a b = (-b 0) * inner ℝ a x + a 0 * inner ℝ b x := by
          rw [inner_eq, inner_eq]; simp only [det2]; ring
        have hax : inner ℝ a x ≤ 0 := (hKa x hx).trans hca0
        have hbx : inner ℝ b x ≤ 0 := (hKb x hx).trans hcb0
        nlinarith
      · linarith [t3_gt]
    · push Not at hb1
      exact subcase_pos_neg hKc hne hKsub ha hb hKa hKb hdet ha0 ha1 hb0 hb1
  · push Not at ha1
    by_cases hb1 : 0 ≤ b 1
    · rw [← leastWidth_refl K]
      have hrefl_cont : Continuous reflx := by
        have h0 : Continuous (fun x : E2 => -x 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).neg
        have h1 : Continuous (fun x : E2 => x 1) :=
          PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
        match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
      refine subcase_pos_neg (hKc.image hrefl_cont) (hne.image _) ?_ (refl_sphere hb)
        (refl_sphere ha) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩; exact (refl_mem_R x).mpr (hKsub hx)
      · rintro _ ⟨x, hx, rfl⟩; rw [inner_refl, cR_refl]; exact hKb x hx
      · rintro _ ⟨x, hx, rfl⟩; rw [inner_refl, cR_refl]; exact hKa x hx
      · simp only [det2, refl_0, refl_1] at hdet ⊢; linarith
      · rw [refl_0]; linarith
      · rw [refl_1]; exact hb1
      · rw [refl_0]; linarith
      · rw [refl_1]; exact ha1
    · push Not at hb1
      exfalso
      simp only [det2] at hdet
      nlinarith

private lemma pair_rotation_lt_half {K : Set E2} (hKc : IsCompact K) (hne : K.Nonempty)
    (hKsub : K ⊆ R) {a b : E2} (ha : a ∈ Metric.sphere (0 : E2) 1)
    (hb : b ∈ Metric.sphere (0 : E2) 1)
    (hKa : ∀ x ∈ K, inner ℝ a x ≤ cR a) (hKb : ∀ x ∈ K, inner ℝ b x ≤ cR b)
    (hdet : 0 < det2 a b)
    (he0 : 0 ≤ inner ℝ a e0 ∨ 0 ≤ inner ℝ b e0)
    (he1 : 0 ≤ inner ℝ a e1 ∨ 0 ≤ inner ℝ b e1)
    (he2 : 0 ≤ inner ℝ a e2 ∨ 0 ≤ inner ℝ b e2) :
    leastWidth K < 1 / 2 := by
  have hstep : ∀ {K' : Set E2}, IsCompact K' → K'.Nonempty → K' ⊆ R →
      ∀ {a' b' : E2}, a' ∈ Metric.sphere (0 : E2) 1 → b' ∈ Metric.sphere (0 : E2) 1 →
      (∀ x ∈ K', inner ℝ a' x ≤ cR a') → (∀ x ∈ K', inner ℝ b' x ≤ cR b') →
      0 < det2 a' b' →
      inner ℝ a' e1 < 0 → 0 ≤ inner ℝ a' e2 →
      (0 ≤ inner ℝ a' e1 ∨ 0 ≤ inner ℝ b' e1) →
      leastWidth K' < 1 / 2 := by
    intro K' hKc' hne' hKsub' a' b' ha' hb' hKa' hKb' hdet' hx1 hx2 h1or
    have hy1 : 0 ≤ inner ℝ b' e1 := h1or.resolve_left (not_le_of_gt hx1)
    have hdet_id : inner ℝ a' e1 * inner ℝ b' e2 - inner ℝ a' e2 * inner ℝ b' e1 =
        (s3 / 2) * det2 a' b' := by
      simp only [inner_eq, e1, e2, det2, mk2_0, mk2_1]; ring
    have hy2 : inner ℝ b' e2 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      nlinarith [s3_pos]
    have ha'_sq : a' 0 ^ 2 + a' 1 ^ 2 = 1 := (mem_sphere_iff a').mp ha'
    have hb'_sq : b' 0 ^ 2 + b' 1 ^ 2 = 1 := (mem_sphere_iff b').mp hb'
    have ha'0 : 1 / 2 ≤ a' 0 := by
      have hdiff : inner ℝ a' e2 - inner ℝ a' e1 = s3 * a' 0 := by
        simp only [inner_eq, e1, e2, mk2_0, mk2_1]; ring
      have hquad : 2 * (inner ℝ a' e2 - inner ℝ a' e1) ^ 2 =
          (3 / 2 : ℝ) * (a' 0 ^ 2 + a' 1 ^ 2) + (s3 ^ 2 - 3) / 2 * a' 0 ^ 2 -
            6 * (inner ℝ a' e1 * inner ℝ a' e2) := by
        simp only [inner_eq, e1, e2, mk2_0, mk2_1]; ring
      rw [ha'_sq, s3_sq] at hquad
      have hsq : 3 / 4 ≤ (s3 * a' 0) ^ 2 := by
        rw [← hdiff]; nlinarith [mul_nonpos_of_nonpos_of_nonneg hx1.le hx2]
      have hnn : 0 ≤ s3 * a' 0 := by rw [← hdiff]; linarith
      have h2 : (1 / 2 : ℝ) ^ 2 ≤ a' 0 ^ 2 := by rw [mul_pow, s3_sq] at hsq; linarith
      nlinarith [s3_pos]
    have hb'0 : b' 0 ≤ -1 / 2 := by
      have hdiff : inner ℝ b' e1 - inner ℝ b' e2 = -(s3 * b' 0) := by
        simp only [inner_eq, e1, e2, mk2_0, mk2_1]; ring
      have hquad : 2 * (inner ℝ b' e1 - inner ℝ b' e2) ^ 2 =
          (3 / 2 : ℝ) * (b' 0 ^ 2 + b' 1 ^ 2) + (s3 ^ 2 - 3) / 2 * b' 0 ^ 2 -
            6 * (inner ℝ b' e1 * inner ℝ b' e2) := by
        simp only [inner_eq, e1, e2, mk2_0, mk2_1]; ring
      rw [hb'_sq, s3_sq] at hquad
      have hsq : 3 / 4 ≤ (-(s3 * b' 0)) ^ 2 := by
        rw [← hdiff]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hy1 hy2]
      have hnn : 0 ≤ -(s3 * b' 0) := by rw [← hdiff]; linarith
      have h2 : (1 / 2 : ℝ) ^ 2 ≤ (-b' 0) ^ 2 := by
        have : (-(s3 * b' 0)) ^ 2 = s3 ^ 2 * (-b' 0) ^ 2 := by ring
        rw [this, s3_sq] at hsq; linarith
      nlinarith [s3_pos]
    exact canonical_pair_lt_half hKc' hne' hKsub' ha' hb' hKa' hKb' hdet' ha'0 hb'0
  have hsum_a : inner ℝ a e0 + inner ℝ a e1 + inner ℝ a e2 = 0 := by
    simp only [inner_eq, e0, e1, e2, mk2_0, mk2_1]; ring
  have hnot0 : ¬ (inner ℝ a e0 = 0 ∧ inner ℝ a e1 = 0 ∧ inner ℝ a e2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    simp only [inner_eq, e0, e1, e2, mk2_0, mk2_1] at h0 h1 h2
    have ha_sq := (mem_sphere_iff a).mp ha
    have ha1 : a 1 = 0 := by linarith
    have ha0 : a 0 = 0 := by nlinarith [s3_pos]
    nlinarith
  have hrot_e0 : rot e0 = e1 := by
    apply mk2_ext <;> simp only [rot_0, rot_1, e0, e1, mk2_0, mk2_1] <;> ring
  have hrot_e1 : rot e1 = e2 := by
    apply mk2_ext
    · simp only [rot_0, e1, e2, mk2_0, mk2_1]; ring
    · simp only [rot_1, e1, e2, mk2_0, mk2_1]; linear_combination -(1 / 4) * s3_sq
  have hrot_e2 : rot e2 = e0 := by
    apply mk2_ext
    · simp only [rot_0, e2, e0, mk2_0, mk2_1]; ring
    · simp only [rot_1, e2, e0, mk2_0, mk2_1]; linear_combination (1 / 4) * s3_sq
  by_cases h1 : inner ℝ a e1 < 0 ∧ 0 ≤ inner ℝ a e2
  · exact hstep hKc hne hKsub ha hb hKa hKb hdet h1.1 h1.2 he1
  · by_cases h2 : inner ℝ a e2 < 0 ∧ 0 ≤ inner ℝ a e0
    · rw [← leastWidth_rot K, ← leastWidth_rot (rot '' K)]
      have hK' : rot '' (rot '' K) ⊆ R := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact (rot_mem_R _).mpr ((rot_mem_R _).mpr (hKsub hx))
      refine hstep ((hKc.image rot_cont).image rot_cont) ((hne.image _).image _) hK'
        (rot_sphere (rot_sphere ha)) (rot_sphere (rot_sphere hb))
        (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rw [inner_rot, inner_rot, cR_rot, cR_rot]; exact hKa x hx)
        (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rw [inner_rot, inner_rot, cR_rot, cR_rot]; exact hKb x hx)
        (by rw [det2_rot, det2_rot]; exact hdet) ?_ ?_ ?_
      · rw [← hrot_e0, inner_rot, ← hrot_e2, inner_rot]; exact h2.1
      · rw [← hrot_e1, inner_rot, ← hrot_e0, inner_rot]; exact h2.2
      · rw [← hrot_e0, inner_rot, inner_rot, ← hrot_e2, inner_rot, inner_rot]; exact he2
    · have h0 : inner ℝ a e0 < 0 ∧ 0 ≤ inner ℝ a e1 := by
        by_contra hc
        push Not at h1 h2 hc
        rcases lt_or_ge (inner ℝ a e1) 0 with h1lt | h1ge
        · have h2lt : inner ℝ a e2 < 0 := h1 h1lt
          have h0lt : inner ℝ a e0 < 0 := h2 h2lt
          linarith
        · rcases lt_or_ge (inner ℝ a e2) 0 with h2lt | h2ge
          · have h0lt : inner ℝ a e0 < 0 := h2 h2lt
            have := hc h0lt
            linarith
          · rcases lt_or_ge (inner ℝ a e0) 0 with h0lt | h0ge
            · have := hc h0lt
              linarith
            · exact hnot0 ⟨by linarith, by linarith, by linarith⟩
      rw [← leastWidth_rot K]
      have hK' : rot '' K ⊆ R := by rintro _ ⟨x, hx, rfl⟩; exact (rot_mem_R _).mpr (hKsub hx)
      refine hstep (hKc.image rot_cont) (hne.image _) hK'
        (rot_sphere ha) (rot_sphere hb)
        (by rintro _ ⟨x, hx, rfl⟩; rw [inner_rot, cR_rot]; exact hKa x hx)
        (by rintro _ ⟨x, hx, rfl⟩; rw [inner_rot, cR_rot]; exact hKb x hx)
        (by rw [det2_rot]; exact hdet) ?_ ?_ ?_
      · rw [← hrot_e0, inner_rot]; exact h0.1
      · rw [← hrot_e1, inner_rot]; exact h0.2
      · rw [← hrot_e0, inner_rot, inner_rot]; exact he0

private lemma vertexless_width_lt_half {K : Set E2} (hKc : IsCompact K) (hne : K.Nonempty)
    (hKsub : K ⊆ R) {u₀ u₁ u₂ : E2}
    (hu₀ : u₀ ∈ Metric.sphere (0 : E2) 1) (hu₁ : u₁ ∈ Metric.sphere (0 : E2) 1)
    (hu₂ : u₂ ∈ Metric.sphere (0 : E2) 1)
    (hK0 : ∀ x ∈ K, inner ℝ u₀ x ≤ cR u₀) (hK1 : ∀ x ∈ K, inner ℝ u₁ x ≤ cR u₁)
    (hK2 : ∀ x ∈ K, inner ℝ u₂ x ≤ cR u₂)
    (hv0 : 0 ≤ inner ℝ u₀ e0) (hv1 : 0 ≤ inner ℝ u₁ e1) (hv2 : 0 ≤ inner ℝ u₂ e2) :
    leastWidth K < 1 / 2 := by
  let D0 := det2 u₁ u₂
  let D1 := det2 u₂ u₀
  let D2 := det2 u₀ u₁
  have hcramer : D0 • u₀ + D1 • u₁ + D2 • u₂ = 0 := by
    apply mk2_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      D0, D1, D2, det2] <;> ring
  have hcase1 : ∀ {α₀ α₁ α₂ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ →
      (α₀ ≠ 0 ∨ α₁ ≠ 0 ∨ α₂ ≠ 0) → α₀ • u₀ + α₁ • u₁ + α₂ • u₂ = 0 → leastWidth K < 1 / 2 := by
    intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hnz hsum
    by_cases h01 : α₁ ≤ α₀ ∧ α₂ ≤ α₀
    · have hpos : 0 < α₀ := by
        rcases hnz with h | h | h
        · exact lt_of_le_of_ne hα₀ h.symm
        · exact lt_of_lt_of_le (lt_of_le_of_ne hα₁ h.symm) h01.1
        · exact lt_of_lt_of_le (lt_of_le_of_ne hα₂ h.symm) h01.2
      exact case1_wlog hKc hne hu₀ hu₁ hu₂ hK0 hK1 hK2 hpos hα₁ hα₂ h01.1 h01.2 hsum
    · by_cases h12 : α₀ ≤ α₁ ∧ α₂ ≤ α₁
      · have hpos : 0 < α₁ := by
          rcases hnz with h | h | h
          · exact lt_of_lt_of_le (lt_of_le_of_ne hα₀ h.symm) h12.1
          · exact lt_of_le_of_ne hα₁ h.symm
          · exact lt_of_lt_of_le (lt_of_le_of_ne hα₂ h.symm) h12.2
        have hsum' : α₁ • u₁ + α₀ • u₀ + α₂ • u₂ = 0 := by rw [← hsum]; abel
        exact case1_wlog hKc hne hu₁ hu₀ hu₂ hK1 hK0 hK2 hpos hα₀ hα₂ h12.1 h12.2 hsum'
      · have h20 : α₀ ≤ α₂ ∧ α₁ ≤ α₂ := by
          push Not at h01 h12
          by_cases h : α₁ ≤ α₀
          · have := h01 h; exact ⟨this.le, h.trans this.le⟩
          · push Not at h; have := h12 h.le; exact ⟨h.le.trans this.le, this.le⟩
        have hpos : 0 < α₂ := by
          rcases hnz with h | h | h
          · exact lt_of_lt_of_le (lt_of_le_of_ne hα₀ h.symm) h20.1
          · exact lt_of_lt_of_le (lt_of_le_of_ne hα₁ h.symm) h20.2
          · exact lt_of_le_of_ne hα₂ h.symm
        have hsum' : α₂ • u₂ + α₀ • u₀ + α₁ • u₁ = 0 := by rw [← hsum]; abel
        exact case1_wlog hKc hne hu₂ hu₀ hu₁ hK2 hK0 hK1 hpos hα₀ hα₁ h20.1 h20.2 hsum'
  have hfrom_pair : ∀ {a b : E2}, a ∈ Metric.sphere (0 : E2) 1 → b ∈ Metric.sphere (0 : E2) 1 →
      (∀ x ∈ K, inner ℝ a x ≤ cR a) → (∀ x ∈ K, inner ℝ b x ≤ cR b) →
      0 < det2 a b →
      (∀ k : E2, (k = u₀ ∨ k = u₁ ∨ k = u₂) → 0 ≤ det2 a k ∧ 0 ≤ det2 k b) →
      leastWidth K < 1 / 2 := by
    intro a b ha hb hKa hKb hdet hcone
    have hcone_dot : ∀ {u e : E2}, (u = u₀ ∨ u = u₁ ∨ u = u₂) → 0 ≤ inner ℝ u e →
        0 ≤ inner ℝ a e ∨ 0 ≤ inner ℝ b e := by
      intro u e hu he
      obtain ⟨h1, h2⟩ := hcone u hu
      have hid : det2 a b * inner ℝ u e = det2 u b * inner ℝ a e + det2 a u * inner ℝ b e := by
        simp only [inner_eq, det2]; ring
      by_contra hboth
      push Not at hboth
      have hpos : 0 < det2 u b ∨ 0 < det2 a u := by
        by_contra hzero
        push Not at hzero
        have hz1 : det2 u b = 0 := le_antisymm hzero.1 h2
        have hz2 : det2 a u = 0 := le_antisymm hzero.2 h1
        have hu_zero : u = 0 := by
          apply mk2_ext
          · have : det2 a b * u 0 = det2 u b * a 0 + det2 a u * b 0 := by simp only [det2]; ring
            rw [hz1, hz2, zero_mul, zero_mul, add_zero] at this
            exact (mul_eq_zero.mp this).resolve_left hdet.ne'
          · have : det2 a b * u 1 = det2 u b * a 1 + det2 a u * b 1 := by simp only [det2]; ring
            rw [hz1, hz2, zero_mul, zero_mul, add_zero] at this
            exact (mul_eq_zero.mp this).resolve_left hdet.ne'
        have hu_sph : u ∈ Metric.sphere (0 : E2) 1 := by
          rcases hu with rfl | rfl | rfl <;> assumption
        rw [hu_zero, mem_sphere_iff] at hu_sph
        simp only [PiLp.zero_apply] at hu_sph
        norm_num at hu_sph
      rcases hpos with hp | hp
      · nlinarith [mul_neg_of_pos_of_neg hp hboth.1, mul_nonpos_of_nonneg_of_nonpos h1 hboth.2.le]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos h2 hboth.1.le, mul_neg_of_pos_of_neg hp hboth.2]
    exact pair_rotation_lt_half hKc hne hKsub ha hb hKa hKb hdet
      (hcone_dot (Or.inl rfl) hv0) (hcone_dot (Or.inr (Or.inl rfl)) hv1)
      (hcone_dot (Or.inr (Or.inr rfl)) hv2)
  have hdet_self : ∀ x : E2, det2 x x = 0 := fun x => by simp only [det2]; ring
  have hdet_skew : ∀ x y : E2, det2 y x = -det2 x y := fun x y => by simp only [det2]; ring
  by_cases hp : 0 ≤ D0 ∧ 0 ≤ D1 ∧ 0 ≤ D2 ∧ (D0 ≠ 0 ∨ D1 ≠ 0 ∨ D2 ≠ 0)
  · exact hcase1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hcramer
  by_cases hn : D0 ≤ 0 ∧ D1 ≤ 0 ∧ D2 ≤ 0 ∧ (D0 ≠ 0 ∨ D1 ≠ 0 ∨ D2 ≠ 0)
  · have hsum_neg : (-D0) • u₀ + (-D1) • u₁ + (-D2) • u₂ = 0 := by
      rw [neg_smul, neg_smul, neg_smul, ← neg_zero, ← hcramer]; abel
    exact hcase1 (neg_nonneg.mpr hn.1) (neg_nonneg.mpr hn.2.1) (neg_nonneg.mpr hn.2.2.1)
      (by rcases hn.2.2.2 with h | h | h <;> simp [h]) hsum_neg
  by_cases hall0 : D0 = 0 ∧ D1 = 0 ∧ D2 = 0
  · have hcol : ∀ {x y : E2}, x ∈ Metric.sphere (0 : E2) 1 → y ∈ Metric.sphere (0 : E2) 1 →
        det2 x y = 0 → y = x ∨ y = -x := by
      intro x y hx hy hxy
      rw [mem_sphere_iff] at hx hy
      have hdot2 : (x 0 * y 0 + x 1 * y 1) ^ 2 = 1 := by
        have : (x 0 * y 0 + x 1 * y 1) ^ 2 + (det2 x y) ^ 2 =
            (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by simp only [det2]; ring
        rw [hxy, hx, hy] at this; linarith
      have hdot : x 0 * y 0 + x 1 * y 1 = 1 ∨ x 0 * y 0 + x 1 * y 1 = -1 := by
        have : (x 0 * y 0 + x 1 * y 1 - 1) * (x 0 * y 0 + x 1 * y 1 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases hdot with h1 | hm1
      · left
        have hdist : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = 0 := by linarith
        exact mk2_ext (by nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)])
          (by nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)])
      · right
        have hdist : (y 0 + x 0) ^ 2 + (y 1 + x 1) ^ 2 = 0 := by linarith
        exact mk2_ext (by simp only [PiLp.neg_apply]; nlinarith [sq_nonneg (y 0 + x 0), sq_nonneg (y 1 + x 1)])
          (by simp only [PiLp.neg_apply]; nlinarith [sq_nonneg (y 0 + x 0), sq_nonneg (y 1 + x 1)])
    rcases hcol hu₀ hu₁ hall0.2.2 with h1eq | h1neg
    · rcases hcol hu₀ hu₂ (by rw [hdet_skew u₂ u₀]; linarith [hall0.2.1]) with h2eq | h2neg
      · exfalso
        rw [h1eq] at hv1
        rw [h2eq] at hv2
        have hsum : inner ℝ u₀ e0 + inner ℝ u₀ e1 + inner ℝ u₀ e2 = 0 := by
          simp only [inner_eq, e0, e1, e2, mk2_0, mk2_1]; ring
        have h00 : inner ℝ u₀ e0 = 0 := by linarith
        have h01 : inner ℝ u₀ e1 = 0 := by linarith
        have h02 : inner ℝ u₀ e2 = 0 := by linarith
        simp only [inner_eq, e0, e1, e2, mk2_0, mk2_1] at h00 h01 h02
        have hu0_sq := (mem_sphere_iff u₀).mp hu₀
        have : u₀ 1 = 0 := by linarith
        have : u₀ 0 = 0 := by nlinarith [s3_pos]
        nlinarith
      · exact hcase1 zero_le_one (le_refl 0) zero_le_one (Or.inl one_ne_zero)
          (by rw [h2neg]; simp)
    · exact hcase1 zero_le_one zero_le_one (le_refl 0) (Or.inl one_ne_zero)
        (by rw [h1neg]; simp)
  · by_cases c1 : D2 < 0 ∧ 0 ≤ D0 ∧ 0 ≤ D1
    · refine hfrom_pair hu₁ hu₀ hK1 hK0 (by rw [hdet_skew]; linarith) ?_
      rintro k (rfl | rfl | rfl)
      · exact ⟨by rw [hdet_skew]; linarith, by rw [hdet_self]⟩
      · exact ⟨by rw [hdet_self], by rw [hdet_skew]; linarith⟩
      · exact ⟨c1.2.1, c1.2.2⟩
    by_cases c2 : D0 < 0 ∧ 0 ≤ D1 ∧ 0 ≤ D2
    · refine hfrom_pair hu₂ hu₁ hK2 hK1 (by rw [hdet_skew]; linarith) ?_
      rintro k (rfl | rfl | rfl)
      · exact ⟨c2.2.1, c2.2.2⟩
      · exact ⟨by rw [hdet_skew]; linarith, by rw [hdet_self]⟩
      · exact ⟨by rw [hdet_self], by rw [hdet_skew]; linarith⟩
    by_cases c3 : D1 < 0 ∧ 0 ≤ D2 ∧ 0 ≤ D0
    · refine hfrom_pair hu₀ hu₂ hK0 hK2 (by rw [hdet_skew]; linarith) ?_
      rintro k (rfl | rfl | rfl)
      · exact ⟨by rw [hdet_self], by rw [hdet_skew]; linarith⟩
      · exact ⟨c3.2.1, c3.2.2⟩
      · exact ⟨by rw [hdet_skew]; linarith, by rw [hdet_self]⟩
    by_cases c4 : 0 < D2 ∧ D0 ≤ 0 ∧ D1 ≤ 0
    · refine hfrom_pair hu₀ hu₁ hK0 hK1 c4.1 ?_
      rintro k (rfl | rfl | rfl)
      · exact ⟨by rw [hdet_self], c4.1.le⟩
      · exact ⟨c4.1.le, by rw [hdet_self]⟩
      · exact ⟨by rw [hdet_skew]; linarith [c4.2.2], by rw [hdet_skew]; linarith [c4.2.1]⟩
    by_cases c5 : 0 < D0 ∧ D1 ≤ 0 ∧ D2 ≤ 0
    · refine hfrom_pair hu₁ hu₂ hK1 hK2 c5.1 ?_
      rintro k (rfl | rfl | rfl)
      · exact ⟨by rw [hdet_skew]; linarith [c5.2.2], by rw [hdet_skew]; linarith [c5.2.1]⟩
      · exact ⟨by rw [hdet_self], c5.1.le⟩
      · exact ⟨c5.1.le, by rw [hdet_self]⟩
    · have c6 : 0 < D1 ∧ D2 ≤ 0 ∧ D0 ≤ 0 := by
        by_contra h
        rcases lt_trichotomy D0 0 with h0 | h0 | h0 <;>
        rcases lt_trichotomy D1 0 with h1 | h1 | h1 <;>
        rcases lt_trichotomy D2 0 with h2 | h2 | h2 <;>
        first
        | exact hp ⟨by linarith, by linarith, by linarith, by first | left; linarith | right; left; linarith | right; right; linarith⟩
        | exact hn ⟨by linarith, by linarith, by linarith, by first | left; linarith | right; left; linarith | right; right; linarith⟩
        | exact hall0 ⟨h0, h1, h2⟩
        | exact c1 ⟨h2, by linarith, by linarith⟩
        | exact c2 ⟨h0, by linarith, by linarith⟩
        | exact c3 ⟨h1, by linarith, by linarith⟩
        | exact c4 ⟨h2, by linarith, by linarith⟩
        | exact c5 ⟨h0, by linarith, by linarith⟩
        | exact h ⟨h1, by linarith, by linarith⟩
      refine hfrom_pair hu₂ hu₀ hK2 hK0 c6.1 ?_
      rintro k (rfl | rfl | rfl)
      · exact ⟨c6.1.le, by rw [hdet_self]⟩
      · exact ⟨by rw [hdet_skew]; linarith [c6.2.1], by rw [hdet_skew]; linarith [c6.2.2]⟩
      · exact ⟨by rw [hdet_self], c6.1.le⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384904.main) := by
  intro hmain
  obtain ⟨P, hPc, hPunion, hPdisj, hPw⟩ := hmain R R_compact R_convex R_leastWidth
  have hPsub : ∀ i : Fin 4, P i ⊆ R := fun i x hx => by
    rw [← hPunion]; exact Set.mem_iUnion.mpr ⟨i, hx⟩
  have hrot_ok : ∀ i : Fin 4, IsCompact (rot '' P i) ∧ Convex ℝ (rot '' P i) ∧
      rot '' P i ⊆ R ∧ (1 / 2 : ℝ) ≤ leastWidth (rot '' P i) := fun i =>
    ⟨(hPc i).1.image rot_cont, (hPc i).2.linear_image rot_lin,
      by rintro _ ⟨x, hx, rfl⟩; exact (rot_mem_R x).mpr (hPsub i hx),
      by rw [leastWidth_rot]; exact hPw i⟩
  have hrot2_ok : ∀ i : Fin 4, IsCompact (rot '' (rot '' P i)) ∧ Convex ℝ (rot '' (rot '' P i)) ∧
      rot '' (rot '' P i) ⊆ R ∧ (1 / 2 : ℝ) ≤ leastWidth (rot '' (rot '' P i)) := fun i =>
    ⟨(hrot_ok i).1.image rot_cont, (hrot_ok i).2.1.linear_image rot_lin,
      by rintro _ ⟨x, hx, rfl⟩; exact (rot_mem_R x).mpr ((hrot_ok i).2.2.1 hx),
      by rw [leastWidth_rot]; exact (hrot_ok i).2.2.2⟩
  have hno3_v0 : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      v0 ∈ P i → v0 ∈ P j → v0 ∈ P k → False := fun hij hik hjk hi hj hk =>
    no_three_at_v0 (hPc _).1 (hPc _).2 (hPsub _) (hPw _)
      (hPc _).1 (hPc _).2 (hPsub _) (hPw _)
      (hPc _).1 (hPc _).2 (hPsub _) (hPw _)
      (hPdisj hij) (hPdisj hik) (hPdisj hjk) hi hj hk
  have hno3_v1 : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      v1 ∈ P i → v1 ∈ P j → v1 ∈ P k → False := fun hij hik hjk hi hj hk =>
    no_three_at_v0 (hrot2_ok _).1 (hrot2_ok _).2.1 (hrot2_ok _).2.2.1 (hrot2_ok _).2.2.2
      (hrot2_ok _).1 (hrot2_ok _).2.1 (hrot2_ok _).2.2.1 (hrot2_ok _).2.2.2
      (hrot2_ok _).1 (hrot2_ok _).2.1 (hrot2_ok _).2.2.1 (hrot2_ok _).2.2.2
      (rot_disjoint_interior (rot_disjoint_interior (hPdisj hij)))
      (rot_disjoint_interior (rot_disjoint_interior (hPdisj hik)))
      (rot_disjoint_interior (rot_disjoint_interior (hPdisj hjk)))
      ⟨v2, ⟨v1, hi, rot_v1⟩, rot_v2⟩
      ⟨v2, ⟨v1, hj, rot_v1⟩, rot_v2⟩
      ⟨v2, ⟨v1, hk, rot_v1⟩, rot_v2⟩
  have hno3_v2 : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      v2 ∈ P i → v2 ∈ P j → v2 ∈ P k → False := fun hij hik hjk hi hj hk =>
    no_three_at_v0 (hrot_ok _).1 (hrot_ok _).2.1 (hrot_ok _).2.2.1 (hrot_ok _).2.2.2
      (hrot_ok _).1 (hrot_ok _).2.1 (hrot_ok _).2.2.1 (hrot_ok _).2.2.2
      (hrot_ok _).1 (hrot_ok _).2.1 (hrot_ok _).2.2.1 (hrot_ok _).2.2.2
      (rot_disjoint_interior (hPdisj hij))
      (rot_disjoint_interior (hPdisj hik))
      (rot_disjoint_interior (hPdisj hjk))
      ⟨v2, hi, rot_v2⟩ ⟨v2, hj, rot_v2⟩ ⟨v2, hk, rot_v2⟩
  have htwo_v0 : ∀ {i j : Fin 4}, i ≠ j → v0 ∈ P i → v0 ∈ P j →
      (v1 ∈ P i ∧ v2 ∈ P j) ∨ (v2 ∈ P i ∧ v1 ∈ P j) := fun hij hi hj =>
    two_at_v0 (hPc _).1 (hPc _).2 (hPsub _) (hPw _)
      (hPc _).1 (hPc _).2 (hPsub _) (hPw _) (hPdisj hij) hi hj
  have htwo_v1 : ∀ {i j : Fin 4}, i ≠ j → v1 ∈ P i → v1 ∈ P j →
      (v2 ∈ P i ∧ v0 ∈ P j) ∨ (v0 ∈ P i ∧ v2 ∈ P j) := by
    intro i j hij hi hj
    have h := two_at_v0 (hrot2_ok i).1 (hrot2_ok i).2.1 (hrot2_ok i).2.2.1 (hrot2_ok i).2.2.2
      (hrot2_ok j).1 (hrot2_ok j).2.1 (hrot2_ok j).2.2.1 (hrot2_ok j).2.2.2
      (rot_disjoint_interior (rot_disjoint_interior (hPdisj hij)))
      ⟨v2, ⟨v1, hi, rot_v1⟩, rot_v2⟩ ⟨v2, ⟨v1, hj, rot_v1⟩, rot_v2⟩
    have hunrot1 : ∀ {k : Fin 4}, v1 ∈ rot '' (rot '' P k) → v2 ∈ P k := by
      rintro k ⟨_, ⟨x, hx, rfl⟩, hxeq⟩
      have h1 : rot (rot (rot x)) = rot v1 := congr_arg rot hxeq
      rw [rot_rot_rot, rot_v1] at h1
      rwa [← h1]
    have hunrot2 : ∀ {k : Fin 4}, v2 ∈ rot '' (rot '' P k) → v0 ∈ P k := by
      rintro k ⟨_, ⟨x, hx, rfl⟩, hxeq⟩
      have h1 : rot (rot (rot x)) = rot v2 := congr_arg rot hxeq
      rw [rot_rot_rot, rot_v2] at h1
      rwa [← h1]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hunrot1 h1, hunrot2 h2⟩
    · exact Or.inr ⟨hunrot2 h1, hunrot1 h2⟩
  have htwo_v2 : ∀ {i j : Fin 4}, i ≠ j → v2 ∈ P i → v2 ∈ P j →
      (v0 ∈ P i ∧ v1 ∈ P j) ∨ (v1 ∈ P i ∧ v0 ∈ P j) := by
    intro i j hij hi hj
    have h := two_at_v0 (hrot_ok i).1 (hrot_ok i).2.1 (hrot_ok i).2.2.1 (hrot_ok i).2.2.2
      (hrot_ok j).1 (hrot_ok j).2.1 (hrot_ok j).2.2.1 (hrot_ok j).2.2.2
      (rot_disjoint_interior (hPdisj hij))
      ⟨v2, hi, rot_v2⟩ ⟨v2, hj, rot_v2⟩
    have hunrot1 : ∀ {k : Fin 4}, v1 ∈ rot '' P k → v0 ∈ P k := by
      rintro k ⟨x, hx, hxeq⟩
      rw [← rot_v0] at hxeq
      rwa [← rot_injective hxeq]
    have hunrot2 : ∀ {k : Fin 4}, v2 ∈ rot '' P k → v1 ∈ P k := by
      rintro k ⟨x, hx, hxeq⟩
      rw [← rot_v1] at hxeq
      rwa [← rot_injective hxeq]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hunrot1 h1, hunrot2 h2⟩
    · exact Or.inr ⟨hunrot2 h1, hunrot1 h2⟩
  have hex_vertexless : ∃ m : Fin 4, v0 ∉ P m ∧ v1 ∉ P m ∧ v2 ∉ P m := by
    by_contra hall
    push Not at hall
    have hcov : ∀ i : Fin 4, v0 ∈ P i ∨ v1 ∈ P i ∨ v2 ∈ P i := fun i => by
      by_cases h0 : v0 ∈ P i
      · exact Or.inl h0
      · by_cases h1 : v1 ∈ P i
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (hall i h0 h1))
    have hpair_absurd : ∀ {A B C : E2},
        (∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k → A ∈ P i → A ∈ P j → A ∈ P k → False) →
        (∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k → B ∈ P i → B ∈ P j → B ∈ P k → False) →
        (∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k → C ∈ P i → C ∈ P j → C ∈ P k → False) →
        (∀ {i j : Fin 4}, i ≠ j → A ∈ P i → A ∈ P j →
          (B ∈ P i ∧ C ∈ P j) ∨ (C ∈ P i ∧ B ∈ P j)) →
        (∀ {i j : Fin 4}, i ≠ j → B ∈ P i → B ∈ P j →
          (C ∈ P i ∧ A ∈ P j) ∨ (A ∈ P i ∧ C ∈ P j)) →
        (∀ {i j : Fin 4}, i ≠ j → C ∈ P i → C ∈ P j →
          (A ∈ P i ∧ B ∈ P j) ∨ (B ∈ P i ∧ A ∈ P j)) →
        (∀ i : Fin 4, A ∈ P i ∨ B ∈ P i ∨ C ∈ P i) →
        ∀ {i₁ i₂ : Fin 4}, i₁ ≠ i₂ → A ∈ P i₁ → A ∈ P i₂ → False := by
      intro A B C hnoA hnoB hnoC h2A h2B h2C hABC i₁ i₂ h12 hAi1 hAi2
      have hrem : ∃ i₃ i₄ : Fin 4, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ i₄ ≠ i₁ ∧ i₄ ≠ i₂ ∧ i₃ ≠ i₄ := by
        fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl h12 | decide
      obtain ⟨i₃, i₄, h31, h32, h41, h42, h34⟩ := hrem
      have hA3 : A ∉ P i₃ := fun h => hnoA h12 h31.symm h32.symm hAi1 hAi2 h
      have hA4 : A ∉ P i₄ := fun h => hnoA h12 h41.symm h42.symm hAi1 hAi2 h
      have hsymm : ∀ {j₁ j₂ : Fin 4}, j₁ ≠ j₂ → j₁ ≠ i₃ → j₂ ≠ i₃ → j₁ ≠ i₄ → j₂ ≠ i₄ →
          B ∈ P j₁ → C ∈ P j₂ → False := by
        intro j₁ j₂ hj12 hj13 hj23 hj14 hj24 hBj1 hCj2
        have hBC3 : B ∈ P i₃ ∨ C ∈ P i₃ := (hABC i₃).resolve_left hA3
        have hBC4 : B ∈ P i₄ ∨ C ∈ P i₄ := (hABC i₄).resolve_left hA4
        rcases hBC3 with hB3 | hC3
        · have hC3' : C ∈ P i₃ := by
            rcases h2B hj13 hBj1 hB3 with ⟨_, hA3'⟩ | ⟨_, hC3'⟩
            · exact absurd hA3' hA3
            · exact hC3'
          rcases hBC4 with hB4 | hC4
          · exact hnoB hj13 hj14 h34 hBj1 hB3 hB4
          · exact hnoC hj23 hj24 h34 hCj2 hC3' hC4
        · have hB3' : B ∈ P i₃ := by
            rcases h2C hj23 hCj2 hC3 with ⟨_, hB3'⟩ | ⟨_, hA3'⟩
            · exact hB3'
            · exact absurd hA3' hA3
          rcases hBC4 with hB4 | hC4
          · exact hnoB hj13 hj14 h34 hBj1 hB3' hB4
          · exact hnoC hj23 hj24 h34 hCj2 hC3 hC4
      rcases h2A h12 hAi1 hAi2 with ⟨hB1, hC2⟩ | ⟨hC1, hB2⟩
      · exact hsymm h12 h31.symm h32.symm h41.symm h42.symm hB1 hC2
      · exact hsymm h12.symm h32.symm h31.symm h42.symm h41.symm hB2 hC1
    have hpair0 : ∀ {i j : Fin 4}, i ≠ j → v0 ∈ P i → v0 ∈ P j → False :=
      hpair_absurd hno3_v0 hno3_v1 hno3_v2 htwo_v0 htwo_v1 htwo_v2 hcov
    have hpair1 : ∀ {i j : Fin 4}, i ≠ j → v1 ∈ P i → v1 ∈ P j → False :=
      hpair_absurd hno3_v1 hno3_v2 hno3_v0 htwo_v1 htwo_v2 htwo_v0
        (fun i => by rcases hcov i with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
    have hpair2 : ∀ {i j : Fin 4}, i ≠ j → v2 ∈ P i → v2 ∈ P j → False :=
      hpair_absurd hno3_v2 hno3_v0 hno3_v1 htwo_v2 htwo_v0 htwo_v1
        (fun i => by rcases hcov i with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
    have hpig3 : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
        (v1 ∈ P i ∨ v2 ∈ P i) → (v1 ∈ P j ∨ v2 ∈ P j) → (v1 ∈ P k ∨ v2 ∈ P k) → False := by
      intro i j k hij hik hjk hi hj hk
      rcases hi with h1i | h2i
      · rcases hj with h1j | h2j
        · exact hpair1 hij h1i h1j
        · rcases hk with h1k | h2k
          · exact hpair1 hik h1i h1k
          · exact hpair2 hjk h2j h2k
      · rcases hj with h1j | h2j
        · rcases hk with h1k | h2k
          · exact hpair1 hjk h1j h1k
          · exact hpair2 hik h2i h2k
        · exact hpair2 hij h2i h2j
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have h03 : (0 : Fin 4) ≠ 3 := by decide
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    have h13 : (1 : Fin 4) ≠ 3 := by decide
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    rcases hcov 0 with a0 | bc0
    · exact hpig3 h12 h13 h23
        ((hcov 1).resolve_left fun a1 => hpair0 h01 a0 a1)
        ((hcov 2).resolve_left fun a2 => hpair0 h02 a0 a2)
        ((hcov 3).resolve_left fun a3 => hpair0 h03 a0 a3)
    · rcases hcov 1 with a1 | bc1
      · exact hpig3 h02 h03 h23 bc0
          ((hcov 2).resolve_left fun a2 => hpair0 h12 a1 a2)
          ((hcov 3).resolve_left fun a3 => hpair0 h13 a1 a3)
      · rcases hcov 2 with a2 | bc2
        · exact hpig3 h01 h03 h13 bc0 bc1
            ((hcov 3).resolve_left fun a3 => hpair0 h23 a2 a3)
        · exact hpig3 h01 h02 h12 bc0 bc1 bc2
  obtain ⟨m, hm0, hm1, hm2⟩ := hex_vertexless
  have hget_u : ∀ v : E2, v ∈ R → v ∉ P m →
      ∃ u ∈ Metric.sphere (0 : E2) 1, (∀ x ∈ P m, inner ℝ u x ≤ cR u) ∧ cR u ≤ inner ℝ u v := by
    intro v hvR hvnot
    rw [← hPunion] at hvR
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvR
    have hmj : m ≠ j := fun h => hvnot (h ▸ hj)
    obtain ⟨u, hu_sph, hle, hge⟩ := bisect_line (hPc m).1 (hPc m).2 (hPsub m) (hPw m)
      (hPc j).1 (hPc j).2 (hPsub j) (hPw j) (hPdisj hmj)
    exact ⟨u, hu_sph, hle, hge v hj⟩
  obtain ⟨u₀, hu₀, hK0, hv0_le⟩ := hget_u v0 v0_mem_R hm0
  obtain ⟨u₁, hu₁, hK1, hv1_le⟩ := hget_u v1 v1_mem_R hm1
  obtain ⟨u₂, hu₂, hK2, hv2_le⟩ := hget_u v2 v2_mem_R hm2
  have he0_nn : 0 ≤ inner ℝ u₀ e0 := by
    have h := cR_le_v0_imp hu₀ hv0_le
    rw [inner_eq]; change 0 ≤ u₀ 0 * 0 + u₀ 1 * 1; linarith
  have he1_nn : 0 ≤ inner ℝ u₁ e1 := by
    have h := cR_le_v0_imp (rot_sphere (rot_sphere hu₁)) (by
      rw [cR_rot, cR_rot, ← rot_v2, ← rot_v1, inner_rot, inner_rot]; exact hv1_le)
    rw [rot_rot] at h
    change 0 ≤ -s3 / 2 * u₁ 0 - u₁ 1 / 2 at h
    rw [inner_eq]; change 0 ≤ u₁ 0 * (-s3 / 2) + u₁ 1 * (-1 / 2); linarith
  have he2_nn : 0 ≤ inner ℝ u₂ e2 := by
    have h := cR_le_v0_imp (rot_sphere hu₂) (by
      rw [cR_rot, ← rot_v2, inner_rot]; exact hv2_le)
    rw [rot_1] at h
    rw [inner_eq]; change 0 ≤ u₂ 0 * (s3 / 2) + u₂ 1 * (-1 / 2); linarith
  have hPm_ne : (P m).Nonempty :=
    (nonempty_interior_of_leastWidth (hPc m).1 (hPc m).2 (hPw m)).mono interior_subset
  have hlt := vertexless_width_lt_half (hPc m).1 hPm_ne (hPsub m) hu₀ hu₁ hu₂
    hK0 hK1 hK2 he0_nn he1_nn he2_nn
  linarith [hPw m]
