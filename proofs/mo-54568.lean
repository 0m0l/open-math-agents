import OMAStatements.S_mo_54568

/-!
Proof of `mo-54568`: `Disk4` embeds into `Sphere2 × ℝ²` such that the first
projection `Prod.fst ∘ f : Disk4 → Sphere2` is an open map.

We identify `Disk4` radially with `D² × D²`, trivialize the closed spherical
cap bundle `K = {(p, v) ∈ S² × D² : ⟨p, γ(v)⟩ ≤ 1/2}` via a global continuous
orthonormal frame `(e₁(v), e₂(v), γ(v))` on `D²` and a cap homeomorphism `ψ : D² → cap`,
and prove openness of `Prod.fst ∘ f` via an algebraic perturbation lemma on `v`.
-/

namespace Mo54568Proof

open OMA.S_mo_54568

/-! ## Step 1: `EuclideanSpace` Coordinate Helpers -/

private noncomputable def mk2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private noncomputable def mk3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

private noncomputable def mk4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![a, b, c, d]

private lemma mk2_zero (a b : ℝ) : mk2 a b 0 = a := rfl
private lemma mk2_one (a b : ℝ) : mk2 a b 1 = b := rfl

private lemma mk3_zero (x y z : ℝ) : mk3 x y z 0 = x := rfl
private lemma mk3_one (x y z : ℝ) : mk3 x y z 1 = y := rfl
private lemma mk3_two (x y z : ℝ) : mk3 x y z 2 = z := rfl

private lemma mk4_zero (a b c d : ℝ) : mk4 a b c d 0 = a := rfl
private lemma mk4_one (a b c d : ℝ) : mk4 a b c d 1 = b := rfl
private lemma mk4_two (a b c d : ℝ) : mk4 a b c d 2 = c := rfl
private lemma mk4_three (a b c d : ℝ) : mk4 a b c d 3 = d := rfl

private lemma euc2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma euc3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma euc4_ext {u v : EuclideanSpace ℝ (Fin 4)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma norm_sq_euc2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_euc3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_euc4 (u : EuclideanSpace ℝ (Fin 4)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_euc2 (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_euc2]
  rfl

private lemma continuous_coord3 (i : Fin 3) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) => x i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous

private lemma continuous_coord4 (i : Fin 4) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 4) => x i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous

private lemma continuous_mk2 {X : Type*} [TopologicalSpace X] {f0 f1 : X → ℝ}
    (hf0 : Continuous f0) (hf1 : Continuous f1) :
    Continuous (fun x => mk2 (f0 x) (f1 x)) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      fin_cases i
      · exact hf0
      · exact hf1)

private lemma continuous_mk3 {X : Type*} [TopologicalSpace X] {f0 f1 f2 : X → ℝ}
    (hf0 : Continuous f0) (hf1 : Continuous f1) (hf2 : Continuous f2) :
    Continuous (fun x => mk3 (f0 x) (f1 x) (f2 x)) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      fin_cases i
      · exact hf0
      · exact hf1
      · exact hf2)

/-! ## Step 2: Radial Homeomorphism `D^4 → D^2 × D^2` -/

private noncomputable def r1 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

private noncomputable def r2 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt (x 2 ^ 2 + x 3 ^ 2)

private noncomputable def r4 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

private noncomputable def scale4 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  r4 x / max (r1 x) (r2 x)

private lemma r4_eq_norm (x : EuclideanSpace ℝ (Fin 4)) : r4 x = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_euc4]
  rfl

private lemma abs_coord_le_max (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    |x i| ≤ max (r1 x) (r2 x) := by
  rw [← Real.sqrt_sq_eq_abs]
  fin_cases i
  · exact (Real.sqrt_le_sqrt
      (by change x 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2; linarith [sq_nonneg (x 1)])).trans (le_max_left _ _)
  · exact (Real.sqrt_le_sqrt
      (by change x 1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2; linarith [sq_nonneg (x 0)])).trans (le_max_left _ _)
  · exact (Real.sqrt_le_sqrt
      (by change x 2 ^ 2 ≤ x 2 ^ 2 + x 3 ^ 2; linarith [sq_nonneg (x 3)])).trans (le_max_right _ _)
  · exact (Real.sqrt_le_sqrt
      (by change x 3 ^ 2 ≤ x 2 ^ 2 + x 3 ^ 2; linarith [sq_nonneg (x 2)])).trans (le_max_right _ _)

private lemma abs_scale4_mul_le_norm (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    |scale4 x * x i| ≤ ‖x‖ := by
  by_cases hm : max (r1 x) (r2 x) = 0
  · simp [scale4, hm, norm_nonneg]
  · have hm_nonneg : 0 ≤ max (r1 x) (r2 x) := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
    have hm_pos : 0 < max (r1 x) (r2 x) := lt_of_le_of_ne hm_nonneg (Ne.symm hm)
    have hr4_nonneg : 0 ≤ r4 x := Real.sqrt_nonneg _
    have hsc_nonneg : 0 ≤ scale4 x := div_nonneg hr4_nonneg hm_nonneg
    rw [abs_mul, abs_of_nonneg hsc_nonneg]
    calc
      scale4 x * |x i| ≤ scale4 x * max (r1 x) (r2 x) :=
        mul_le_mul_of_nonneg_left (abs_coord_le_max x i) hsc_nonneg
      _ = r4 x := by
        unfold scale4
        exact div_mul_cancel₀ (r4 x) hm_pos.ne'
      _ = ‖x‖ := r4_eq_norm x

private lemma continuous_r1 : Continuous r1 :=
  Real.continuous_sqrt.comp (((continuous_coord4 0).pow 2).add ((continuous_coord4 1).pow 2))

private lemma continuous_r2 : Continuous r2 :=
  Real.continuous_sqrt.comp (((continuous_coord4 2).pow 2).add ((continuous_coord4 3).pow 2))

private lemma continuous_r4 : Continuous r4 :=
  Real.continuous_sqrt.comp
    (((((continuous_coord4 0).pow 2).add ((continuous_coord4 1).pow 2)).add
      ((continuous_coord4 2).pow 2)).add ((continuous_coord4 3).pow 2))

private lemma continuous_scale4_mul (i : Fin 4) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 4) => scale4 x * x i) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hm : max (r1 x) (r2 x) = 0
  · have hx_zero : x = 0 := by
      apply euc4_ext
      · have h0 := abs_coord_le_max x 0; rw [hm] at h0; exact abs_nonpos_iff.mp h0
      · have h1 := abs_coord_le_max x 1; rw [hm] at h1; exact abs_nonpos_iff.mp h1
      · have h2 := abs_coord_le_max x 2; rw [hm] at h2; exact abs_nonpos_iff.mp h2
      · have h3 := abs_coord_le_max x 3; rw [hm] at h3; exact abs_nonpos_iff.mp h3
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy => ?_⟩
    have hy_norm : ‖y‖ < ε := by
      simpa [hx_zero, dist_eq_norm] using hy
    have hval : scale4 x * x i = 0 := by simp [scale4, hm]
    rw [hval, Real.dist_eq, sub_zero]
    exact (abs_scale4_mul_le_norm y i).trans_lt hy_norm
  · exact (continuous_r4.continuousAt.div
      (continuous_r1.max continuous_r2).continuousAt hm).mul (continuous_coord4 i).continuousAt

private lemma sq_sum_scale_le {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    (scale4 x * x 0) ^ 2 + (scale4 x * x 1) ^ 2 ≤ 1 ∧
      (scale4 x * x 2) ^ 2 + (scale4 x * x 3) ^ 2 ≤ 1 := by
  by_cases hm : max (r1 x) (r2 x) = 0
  · simp [scale4, hm]
  · have hm_nonneg : 0 ≤ max (r1 x) (r2 x) := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
    have hm_pos : 0 < max (r1 x) (r2 x) := lt_of_le_of_ne hm_nonneg (Ne.symm hm)
    have hr1_sq : x 0 ^ 2 + x 1 ^ 2 = r1 x ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    have hr2_sq : x 2 ^ 2 + x 3 ^ 2 = r2 x ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    have hr1_le : r1 x ≤ max (r1 x) (r2 x) := le_max_left _ _
    have hr2_le : r2 x ≤ max (r1 x) (r2 x) := le_max_right _ _
    have hr4_le : r4 x ≤ 1 := by rw [r4_eq_norm]; exact hx
    have hfrac1 : r1 x / max (r1 x) (r2 x) ≤ 1 :=
      (div_le_one hm_pos).mpr hr1_le
    have hfrac2 : r2 x / max (r1 x) (r2 x) ≤ 1 :=
      (div_le_one hm_pos).mpr hr2_le
    have hfrac1_nn : 0 ≤ r1 x / max (r1 x) (r2 x) :=
      div_nonneg (Real.sqrt_nonneg _) hm_nonneg
    have hfrac2_nn : 0 ≤ r2 x / max (r1 x) (r2 x) :=
      div_nonneg (Real.sqrt_nonneg _) hm_nonneg
    have hr4_nn : 0 ≤ r4 x := Real.sqrt_nonneg _
    have hp1 : (scale4 x * r1 x) ^ 2 ≤ 1 := by
      have hprod : r4 x * (r1 x / max (r1 x) (r2 x)) ≤ 1 := by
        nlinarith
      have heq : scale4 x * r1 x = r4 x * (r1 x / max (r1 x) (r2 x)) := by
        unfold scale4
        ring
      rw [heq]
      have hnn : 0 ≤ r4 x * (r1 x / max (r1 x) (r2 x)) := mul_nonneg hr4_nn hfrac1_nn
      nlinarith
    have hp2 : (scale4 x * r2 x) ^ 2 ≤ 1 := by
      have hprod : r4 x * (r2 x / max (r1 x) (r2 x)) ≤ 1 := by
        nlinarith
      have heq : scale4 x * r2 x = r4 x * (r2 x / max (r1 x) (r2 x)) := by
        unfold scale4
        ring
      rw [heq]
      have hnn : 0 ≤ r4 x * (r2 x / max (r1 x) (r2 x)) := mul_nonneg hr4_nn hfrac2_nn
      nlinarith
    constructor
    · calc
        (scale4 x * x 0) ^ 2 + (scale4 x * x 1) ^ 2
            = scale4 x ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = (scale4 x * r1 x) ^ 2 := by rw [hr1_sq]; ring
        _ ≤ 1 := hp1
    · calc
        (scale4 x * x 2) ^ 2 + (scale4 x * x 3) ^ 2
            = scale4 x ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by ring
        _ = (scale4 x * r2 x) ^ 2 := by rw [hr2_sq]; ring
        _ ≤ 1 := hp2

private lemma mul_max_nonneg {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    max (s * a) (s * b) = s * max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hs)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hs)]

private noncomputable def radialScaleInv (w0 w1 a b : ℝ) : ℝ :=
  max (Real.sqrt (w0 ^ 2 + w1 ^ 2)) (Real.sqrt (a ^ 2 + b ^ 2)) /
    Real.sqrt (w0 ^ 2 + w1 ^ 2 + a ^ 2 + b ^ 2)

private noncomputable def radialInv (w0 w1 a b : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let t := radialScaleInv w0 w1 a b
  mk4 (t * w0) (t * w1) (t * a) (t * b)

private lemma radial_left_inv (x : EuclideanSpace ℝ (Fin 4)) :
    radialInv (scale4 x * x 0) (scale4 x * x 1) (scale4 x * x 2) (scale4 x * x 3) = x := by
  by_cases hm : max (r1 x) (r2 x) = 0
  · have hx0 : x 0 = 0 := abs_nonpos_iff.mp (hm ▸ abs_coord_le_max x 0)
    have hx1 : x 1 = 0 := abs_nonpos_iff.mp (hm ▸ abs_coord_le_max x 1)
    have hx2 : x 2 = 0 := abs_nonpos_iff.mp (hm ▸ abs_coord_le_max x 2)
    have hx3 : x 3 = 0 := abs_nonpos_iff.mp (hm ▸ abs_coord_le_max x 3)
    apply euc4_ext
    · rw [radialInv, mk4_zero, scale4, hm, div_zero, hx0]; simp
    · rw [radialInv, mk4_one, scale4, hm, div_zero, hx1]; simp
    · rw [radialInv, mk4_two, scale4, hm, div_zero, hx2]; simp
    · rw [radialInv, mk4_three, scale4, hm, div_zero, hx3]; simp
  · have hm_nn : 0 ≤ max (r1 x) (r2 x) := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
    have hm_pos : 0 < max (r1 x) (r2 x) := lt_of_le_of_ne hm_nn (Ne.symm hm)
    have hr1_sq : x 0 ^ 2 + x 1 ^ 2 = r1 x ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hr2_sq : x 2 ^ 2 + x 3 ^ 2 = r2 x ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hr4_sq : r4 x ^ 2 = r1 x ^ 2 + r2 x ^ 2 := by
      unfold r4
      rw [Real.sq_sqrt (by positivity), add_assoc, hr1_sq, hr2_sq]
    have hm_sq_pos : 0 < max (r1 x) (r2 x) ^ 2 := sq_pos_of_pos hm_pos
    have hr4_sq_pos : 0 < r4 x ^ 2 := by
      rcases le_total (r1 x) (r2 x) with h | h
      · rw [max_eq_right h] at hm_sq_pos
        linarith [sq_nonneg (r1 x)]
      · rw [max_eq_left h] at hm_sq_pos
        linarith [sq_nonneg (r2 x)]
    have hr4_nn : 0 ≤ r4 x := Real.sqrt_nonneg _
    have hr4_pos : 0 < r4 x :=
      lt_of_le_of_ne hr4_nn (fun h => by rw [← h] at hr4_sq_pos; norm_num at hr4_sq_pos)
    have hs_pos : 0 < scale4 x := div_pos hr4_pos hm_pos
    have hsqrt1 :
        Real.sqrt ((scale4 x * x 0) ^ 2 + (scale4 x * x 1) ^ 2) = scale4 x * r1 x := by
      have heq :
          (scale4 x * x 0) ^ 2 + (scale4 x * x 1) ^ 2 =
            scale4 x ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
        ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs_pos.le]
      rfl
    have hsqrt2 :
        Real.sqrt ((scale4 x * x 2) ^ 2 + (scale4 x * x 3) ^ 2) = scale4 x * r2 x := by
      have heq :
          (scale4 x * x 2) ^ 2 + (scale4 x * x 3) ^ 2 =
            scale4 x ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by
        ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs_pos.le]
      rfl
    have hsqrt4 :
        Real.sqrt
            ((scale4 x * x 0) ^ 2 + (scale4 x * x 1) ^ 2 + (scale4 x * x 2) ^ 2 +
              (scale4 x * x 3) ^ 2) =
          scale4 x * r4 x := by
      have heq :
          (scale4 x * x 0) ^ 2 + (scale4 x * x 1) ^ 2 + (scale4 x * x 2) ^ 2 +
              (scale4 x * x 3) ^ 2 =
            scale4 x ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
        ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs_pos.le]
      rfl
    have hprod :
        radialScaleInv (scale4 x * x 0) (scale4 x * x 1) (scale4 x * x 2) (scale4 x * x 3) *
            scale4 x =
          1 := by
      unfold radialScaleInv
      rw [hsqrt1, hsqrt2, hsqrt4, mul_max_nonneg hs_pos.le]
      unfold scale4
      field_simp [hs_pos.ne', hr4_pos.ne', hm_pos.ne']
    apply euc4_ext
    · rw [radialInv, mk4_zero, ← mul_assoc, hprod, one_mul]
    · rw [radialInv, mk4_one, ← mul_assoc, hprod, one_mul]
    · rw [radialInv, mk4_two, ← mul_assoc, hprod, one_mul]
    · rw [radialInv, mk4_three, ← mul_assoc, hprod, one_mul]

private lemma radial_right_inv {w0 w1 a b : ℝ} (hw : w0 ^ 2 + w1 ^ 2 ≤ 1)
    (hab : a ^ 2 + b ^ 2 ≤ 1) :
    ∃ x0 : Disk4,
      scale4 x0.1 * x0.1 0 = w0 ∧ scale4 x0.1 * x0.1 1 = w1 ∧
        scale4 x0.1 * x0.1 2 = a ∧ scale4 x0.1 * x0.1 3 = b := by
  by_cases hS : w0 ^ 2 + w1 ^ 2 + a ^ 2 + b ^ 2 = 0
  · have hw0 : w0 = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg a, sq_nonneg b])
    have hw1 : w1 = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg a, sq_nonneg b])
    have ha0 : a = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg a, sq_nonneg b])
    have hb0 : b = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg a, sq_nonneg b])
    refine ⟨⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩, ?_⟩
    simp [hw0, hw1, ha0, hb0]
  · have hS_pos : 0 < w0 ^ 2 + w1 ^ 2 + a ^ 2 + b ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hS)
    set S : ℝ := Real.sqrt (w0 ^ 2 + w1 ^ 2 + a ^ 2 + b ^ 2)
    have hS_sqrt_pos : 0 < S := Real.sqrt_pos.mpr hS_pos
    set R1 : ℝ := Real.sqrt (w0 ^ 2 + w1 ^ 2)
    set R2 : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    set M : ℝ := max R1 R2
    have hR1_le : R1 ≤ 1 := Real.sqrt_le_one.mpr hw
    have hR2_le : R2 ≤ 1 := Real.sqrt_le_one.mpr hab
    have hM_le : M ≤ 1 := max_le hR1_le hR2_le
    have hM_pos : 0 < M := by
      by_contra hM_nonpos
      have hR1_z : R1 = 0 := le_antisymm (le_trans (le_max_left _ _) (not_lt.mp hM_nonpos))
        (Real.sqrt_nonneg _)
      have hR2_z : R2 = 0 := le_antisymm (le_trans (le_max_right _ _) (not_lt.mp hM_nonpos))
        (Real.sqrt_nonneg _)
      have hw_z : w0 ^ 2 + w1 ^ 2 = 0 := by
        calc
          w0 ^ 2 + w1 ^ 2 = R1 ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ = 0 := by rw [hR1_z]; ring
      have hab_z : a ^ 2 + b ^ 2 = 0 := by
        calc
          a ^ 2 + b ^ 2 = R2 ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ = 0 := by rw [hR2_z]; ring
      linarith
    set t : ℝ := radialScaleInv w0 w1 a b
    have ht_eq : t = M / S := rfl
    have ht_pos : 0 < t := div_pos hM_pos hS_sqrt_pos
    set x : EuclideanSpace ℝ (Fin 4) := radialInv w0 w1 a b
    have hx0 : x 0 = t * w0 := mk4_zero _ _ _ _
    have hx1 : x 1 = t * w1 := mk4_one _ _ _ _
    have hx2 : x 2 = t * a := mk4_two _ _ _ _
    have hx3 : x 3 = t * b := mk4_three _ _ _ _
    have hr1_x : r1 x = t * R1 := by
      unfold r1
      rw [hx0, hx1]
      have heq : (t * w0) ^ 2 + (t * w1) ^ 2 = t ^ 2 * (w0 ^ 2 + w1 ^ 2) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht_pos.le]
    have hr2_x : r2 x = t * R2 := by
      unfold r2
      rw [hx2, hx3]
      have heq : (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht_pos.le]
    have hmax_x : max (r1 x) (r2 x) = t * M := by
      rw [hr1_x, hr2_x, mul_max_nonneg ht_pos.le]
    have hr4_x : r4 x = M := by
      unfold r4
      rw [hx0, hx1, hx2, hx3]
      have heq :
          (t * w0) ^ 2 + (t * w1) ^ 2 + (t * a) ^ 2 + (t * b) ^ 2 =
            t ^ 2 * (w0 ^ 2 + w1 ^ 2 + a ^ 2 + b ^ 2) := by
        ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht_pos.le, ht_eq]
      exact div_mul_cancel₀ M hS_sqrt_pos.ne'
    have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_closedBall_zero_iff, ← r4_eq_norm, hr4_x]
      exact hM_le
    have hscale_t : scale4 x * t = 1 := by
      unfold scale4
      rw [hr4_x, hmax_x]
      field_simp [hM_pos.ne', ht_pos.ne']
    refine ⟨⟨x, hx_mem⟩, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hx0, ← mul_assoc, hscale_t, one_mul]
    · dsimp only
      rw [hx1, ← mul_assoc, hscale_t, one_mul]
    · dsimp only
      rw [hx2, ← mul_assoc, hscale_t, one_mul]
    · dsimp only
      rw [hx3, ← mul_assoc, hscale_t, one_mul]

/-! ## Step 3: Global Continuous Orthonormal Frame on `D²` -/

private noncomputable def gammaC (a b : ℝ) : ℝ :=
  Real.sqrt (1 - a ^ 2 - b ^ 2)

private lemma one_add_gammaC_pos (a b : ℝ) : 0 < 1 + gammaC a b := by
  unfold gammaC
  linarith [Real.sqrt_nonneg (1 - a ^ 2 - b ^ 2)]

private lemma one_add_gammaC_ne_zero (a b : ℝ) : 1 + gammaC a b ≠ 0 :=
  (one_add_gammaC_pos a b).ne'

private noncomputable def e10 (a b : ℝ) : ℝ := 1 - a ^ 2 / (1 + gammaC a b)
private noncomputable def e11 (a b : ℝ) : ℝ := -(a * b) / (1 + gammaC a b)
private noncomputable def e12 (a _b : ℝ) : ℝ := -a

private noncomputable def e20 (a b : ℝ) : ℝ := -(a * b) / (1 + gammaC a b)
private noncomputable def e21 (a b : ℝ) : ℝ := 1 - b ^ 2 / (1 + gammaC a b)
private noncomputable def e22 (_a b : ℝ) : ℝ := -b

private noncomputable def e30 (a _b : ℝ) : ℝ := a
private noncomputable def e31 (_a b : ℝ) : ℝ := b
private noncomputable def e32 (a b : ℝ) : ℝ := gammaC a b

private lemma frame_orthonormal {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) :
    (e10 a b ^ 2 + e11 a b ^ 2 + e12 a b ^ 2 = 1) ∧
      (e20 a b ^ 2 + e21 a b ^ 2 + e22 a b ^ 2 = 1) ∧
      (e30 a b ^ 2 + e31 a b ^ 2 + e32 a b ^ 2 = 1) ∧
      (e10 a b * e20 a b + e11 a b * e21 a b + e12 a b * e22 a b = 0) ∧
      (e10 a b * e30 a b + e11 a b * e31 a b + e12 a b * e32 a b = 0) ∧
      (e20 a b * e30 a b + e21 a b * e31 a b + e22 a b * e32 a b = 0) := by
  have hc2 : gammaC a b ^ 2 = 1 - a ^ 2 - b ^ 2 := Real.sq_sqrt (by linarith)
  have hd : 1 + gammaC a b ≠ 0 := one_add_gammaC_ne_zero a b
  unfold e10 e11 e12 e20 e21 e22 e30 e31 e32
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hd]
    linear_combination a ^ 2 * hc2
  · field_simp [hd]
    linear_combination b ^ 2 * hc2
  · linear_combination hc2
  · field_simp [hd]
    linear_combination a * b * hc2
  · field_simp [hd]
    linear_combination (-a) * hc2
  · field_simp [hd]
    linear_combination (-b) * hc2

private lemma frame_completeness {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) (x y z : ℝ) :
    let q0 := x * e10 a b + y * e11 a b + z * e12 a b
    let q1 := x * e20 a b + y * e21 a b + z * e22 a b
    let q2 := x * e30 a b + y * e31 a b + z * e32 a b
    (q0 * e10 a b + q1 * e20 a b + q2 * e30 a b = x) ∧
      (q0 * e11 a b + q1 * e21 a b + q2 * e31 a b = y) ∧
      (q0 * e12 a b + q1 * e22 a b + q2 * e32 a b = z) ∧
      (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) := by
  have hc2 : gammaC a b ^ 2 = 1 - a ^ 2 - b ^ 2 := Real.sq_sqrt (by linarith)
  have hd : 1 + gammaC a b ≠ 0 := one_add_gammaC_ne_zero a b
  have r11 : e10 a b ^ 2 + e20 a b ^ 2 + e30 a b ^ 2 = 1 := by
    unfold e10 e20 e30
    field_simp [hd]
    linear_combination a ^ 2 * hc2
  have r22 : e11 a b ^ 2 + e21 a b ^ 2 + e31 a b ^ 2 = 1 := by
    unfold e11 e21 e31
    field_simp [hd]
    linear_combination b ^ 2 * hc2
  have r33 : e12 a b ^ 2 + e22 a b ^ 2 + e32 a b ^ 2 = 1 := by
    unfold e12 e22 e32
    linear_combination hc2
  have r12 : e10 a b * e11 a b + e20 a b * e21 a b + e30 a b * e31 a b = 0 := by
    unfold e10 e11 e20 e21 e30 e31
    field_simp [hd]
    linear_combination a * b * hc2
  have r13 : e10 a b * e12 a b + e20 a b * e22 a b + e30 a b * e32 a b = 0 := by
    unfold e10 e12 e20 e22 e30 e32
    field_simp [hd]
    linear_combination a * hc2
  have r23 : e11 a b * e12 a b + e21 a b * e22 a b + e31 a b * e32 a b = 0 := by
    unfold e11 e12 e21 e22 e31 e32
    field_simp [hd]
    linear_combination b * hc2
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination x * r11 + y * r12 + z * r13
  · linear_combination x * r12 + y * r22 + z * r23
  · linear_combination x * r13 + y * r23 + z * r33
  · linear_combination
      x ^ 2 * r11 + y ^ 2 * r22 + z ^ 2 * r33 +
        2 * x * y * r12 + 2 * x * z * r13 + 2 * y * z * r23

/-! ## Step 4: Cap Homeomorphism `ψ`, Embedding, and Exact Range `K` -/

private noncomputable def psiFac (w0 w1 : ℝ) : ℝ :=
  Real.sqrt (3 - (9 / 4 : ℝ) * (w0 ^ 2 + w1 ^ 2))

private noncomputable def psi0 (w0 w1 : ℝ) : ℝ :=
  w0 * psiFac w0 w1

private noncomputable def psi1 (w0 w1 : ℝ) : ℝ :=
  w1 * psiFac w0 w1

private noncomputable def psi2 (w0 w1 : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (w0 ^ 2 + w1 ^ 2) - 1

private lemma psi_norm_sq {w0 w1 : ℝ} (hw : w0 ^ 2 + w1 ^ 2 ≤ 1) :
    psi0 w0 w1 ^ 2 + psi1 w0 w1 ^ 2 + psi2 w0 w1 ^ 2 = 1 := by
  have hsq : psiFac w0 w1 ^ 2 = 3 - (9 / 4 : ℝ) * (w0 ^ 2 + w1 ^ 2) :=
    Real.sq_sqrt (by linarith)
  unfold psi0 psi1 psi2
  linear_combination (w0 ^ 2 + w1 ^ 2) * hsq

private noncomputable def fP0 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let w0 := scale4 x * x 0
  let w1 := scale4 x * x 1
  let a := scale4 x * x 2
  let b := scale4 x * x 3
  psi0 w0 w1 * e10 a b + psi1 w0 w1 * e20 a b + psi2 w0 w1 * e30 a b

private noncomputable def fP1 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let w0 := scale4 x * x 0
  let w1 := scale4 x * x 1
  let a := scale4 x * x 2
  let b := scale4 x * x 3
  psi0 w0 w1 * e11 a b + psi1 w0 w1 * e21 a b + psi2 w0 w1 * e31 a b

private noncomputable def fP2 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let w0 := scale4 x * x 0
  let w1 := scale4 x * x 1
  let a := scale4 x * x 2
  let b := scale4 x * x 3
  psi0 w0 w1 * e12 a b + psi1 w0 w1 * e22 a b + psi2 w0 w1 * e32 a b

private noncomputable def fP (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  mk3 (fP0 x) (fP1 x) (fP2 x)

private noncomputable def fV (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  mk2 (scale4 x * x 2) (scale4 x * x 3)

private lemma fP_mem_sphere (x : Disk4) :
    fP x.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  obtain ⟨hw, hab⟩ := sq_sum_scale_le (mem_closedBall_zero_iff.mp x.2)
  obtain ⟨h11, h22, h33, h12, h13, h23⟩ := frame_orthonormal hab
  have hpsi : psi0 (scale4 x.1 * x.1 0) (scale4 x.1 * x.1 1) ^ 2 +
      psi1 (scale4 x.1 * x.1 0) (scale4 x.1 * x.1 1) ^ 2 +
      psi2 (scale4 x.1 * x.1 0) (scale4 x.1 * x.1 1) ^ 2 = 1 := psi_norm_sq hw
  have hnorm_sq : ‖fP x.1‖ ^ 2 = 1 := by
    rw [norm_sq_euc3]
    unfold fP fP0 fP1 fP2
    rw [mk3_zero, mk3_one, mk3_two]
    dsimp only
    set u0 := psi0 (scale4 x.1 * x.1 0) (scale4 x.1 * x.1 1)
    set u1 := psi1 (scale4 x.1 * x.1 0) (scale4 x.1 * x.1 1)
    set u2 := psi2 (scale4 x.1 * x.1 0) (scale4 x.1 * x.1 1)
    linear_combination
      u0 ^ 2 * h11 + u1 ^ 2 * h22 + u2 ^ 2 * h33 +
        2 * u0 * u1 * h12 + 2 * u0 * u2 * h13 + 2 * u1 * u2 * h23 + hpsi
  have hnorm : ‖fP x.1‖ = 1 := by nlinarith [norm_nonneg (fP x.1)]
  exact mem_sphere_zero_iff_norm.mpr hnorm

private noncomputable def embedMap (x : Disk4) : Sphere2 × EuclideanSpace ℝ (Fin 2) :=
  (⟨fP x.1, fP_mem_sphere x⟩, fV x.1)

private lemma continuous_gammaC_comp {X : Type*} [TopologicalSpace X] {fa fb : X → ℝ}
    (hfa : Continuous fa) (hfb : Continuous fb) :
    Continuous (fun x => gammaC (fa x) (fb x)) :=
  Real.continuous_sqrt.comp ((continuous_const.sub (hfa.pow 2)).sub (hfb.pow 2))

private lemma continuous_fP : Continuous fP := by
  have hs0 := continuous_scale4_mul 0
  have hs1 := continuous_scale4_mul 1
  have hs2 := continuous_scale4_mul 2
  have hs3 := continuous_scale4_mul 3
  have hgam : Continuous (fun x => gammaC (scale4 x * x 2) (scale4 x * x 3)) :=
    continuous_gammaC_comp hs2 hs3
  have hden : Continuous (fun x => 1 + gammaC (scale4 x * x 2) (scale4 x * x 3)) :=
    continuous_const.add hgam
  have hden_ne : ∀ x, 1 + gammaC (scale4 x * x 2) (scale4 x * x 3) ≠ 0 :=
    fun x => one_add_gammaC_ne_zero _ _
  have hpfac : Continuous (fun x => psiFac (scale4 x * x 0) (scale4 x * x 1)) :=
    Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_const.mul ((hs0.pow 2).add (hs1.pow 2))))
  have hp0 : Continuous (fun x => psi0 (scale4 x * x 0) (scale4 x * x 1)) := hs0.mul hpfac
  have hp1 : Continuous (fun x => psi1 (scale4 x * x 0) (scale4 x * x 1)) := hs1.mul hpfac
  have hp2 : Continuous (fun x => psi2 (scale4 x * x 0) (scale4 x * x 1)) :=
    (continuous_const.mul ((hs0.pow 2).add (hs1.pow 2))).sub continuous_const
  have he10 : Continuous (fun x => e10 (scale4 x * x 2) (scale4 x * x 3)) :=
    continuous_const.sub ((hs2.pow 2).div hden hden_ne)
  have he11 : Continuous (fun x => e11 (scale4 x * x 2) (scale4 x * x 3)) :=
    ((hs2.mul hs3).neg).div hden hden_ne
  have he12 : Continuous (fun x => e12 (scale4 x * x 2) (scale4 x * x 3)) := hs2.neg
  have he20 : Continuous (fun x => e20 (scale4 x * x 2) (scale4 x * x 3)) := he11
  have he21 : Continuous (fun x => e21 (scale4 x * x 2) (scale4 x * x 3)) :=
    continuous_const.sub ((hs3.pow 2).div hden hden_ne)
  have he22 : Continuous (fun x => e22 (scale4 x * x 2) (scale4 x * x 3)) := hs3.neg
  have he30 : Continuous (fun x => e30 (scale4 x * x 2) (scale4 x * x 3)) := hs2
  have he31 : Continuous (fun x => e31 (scale4 x * x 2) (scale4 x * x 3)) := hs3
  have he32 : Continuous (fun x => e32 (scale4 x * x 2) (scale4 x * x 3)) := hgam
  refine continuous_mk3 ?_ ?_ ?_
  · exact ((hp0.mul he10).add (hp1.mul he20)).add (hp2.mul he30)
  · exact ((hp0.mul he11).add (hp1.mul he21)).add (hp2.mul he31)
  · exact ((hp0.mul he12).add (hp1.mul he22)).add (hp2.mul he32)

private lemma continuous_fV : Continuous fV :=
  continuous_mk2 (continuous_scale4_mul 2) (continuous_scale4_mul 3)

private lemma continuous_embedMap : Continuous embedMap :=
  ((continuous_fP.comp continuous_subtype_val).subtype_mk fP_mem_sphere).prodMk
    (continuous_fV.comp continuous_subtype_val)

private noncomputable def dotGamma (p : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * v 0 + p 1 * v 1 + p 2 * gammaC (v 0) (v 1)

private def targetSet : Set (Sphere2 × EuclideanSpace ℝ (Fin 2)) :=
  { pv | ‖pv.2‖ ^ 2 ≤ 1 ∧ dotGamma pv.1.1 pv.2 ≤ 1 / 2 }

private noncomputable def invMap (pv : Sphere2 × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  let p := pv.1.1
  let a := pv.2 0
  let b := pv.2 1
  let q0 := p 0 * e10 a b + p 1 * e11 a b + p 2 * e12 a b
  let q1 := p 0 * e20 a b + p 1 * e21 a b + p 2 * e22 a b
  let q2 := p 0 * e30 a b + p 1 * e31 a b + p 2 * e32 a b
  let fac := Real.sqrt ((3 / 2 : ℝ) * (1 - q2))
  radialInv (q0 / fac) (q1 / fac) a b

private lemma invMap_embedMap (x : Disk4) : invMap (embedMap x) = x.1 := by
  obtain ⟨hw, hab⟩ := sq_sum_scale_le (mem_closedBall_zero_iff.mp x.2)
  obtain ⟨h11, h22, h33, h12, h13, h23⟩ := frame_orthonormal hab
  set w0 := scale4 x.1 * x.1 0
  set w1 := scale4 x.1 * x.1 1
  set a := scale4 x.1 * x.1 2
  set b := scale4 x.1 * x.1 3
  set u0 := psi0 w0 w1
  set u1 := psi1 w0 w1
  set u2 := psi2 w0 w1
  have hfv0 : (fV x.1) 0 = a := mk2_zero a b
  have hfv1 : (fV x.1) 1 = b := mk2_one a b
  have hfp0 : (fP x.1) 0 = u0 * e10 a b + u1 * e20 a b + u2 * e30 a b := mk3_zero _ _ _
  have hfp1 : (fP x.1) 1 = u0 * e11 a b + u1 * e21 a b + u2 * e31 a b := mk3_one _ _ _
  have hfp2 : (fP x.1) 2 = u0 * e12 a b + u1 * e22 a b + u2 * e32 a b := mk3_two _ _ _
  have hq0 : (fP x.1) 0 * e10 a b + (fP x.1) 1 * e11 a b + (fP x.1) 2 * e12 a b = u0 := by
    rw [hfp0, hfp1, hfp2]
    linear_combination u0 * h11 + u1 * h12 + u2 * h13
  have hq1 : (fP x.1) 0 * e20 a b + (fP x.1) 1 * e21 a b + (fP x.1) 2 * e22 a b = u1 := by
    rw [hfp0, hfp1, hfp2]
    linear_combination u0 * h12 + u1 * h22 + u2 * h23
  have hq2 : (fP x.1) 0 * e30 a b + (fP x.1) 1 * e31 a b + (fP x.1) 2 * e32 a b = u2 := by
    rw [hfp0, hfp1, hfp2]
    linear_combination u0 * h13 + u1 * h23 + u2 * h33
  have hfac_arg : (3 / 2 : ℝ) * (1 - u2) = 3 - (9 / 4 : ℝ) * (w0 ^ 2 + w1 ^ 2) := by
    unfold u2 psi2
    ring
  have hfac_eq : Real.sqrt ((3 / 2 : ℝ) * (1 - u2)) = psiFac w0 w1 := by
    rw [hfac_arg]
    rfl
  have hfac_pos : 0 < psiFac w0 w1 := by
    unfold psiFac
    exact Real.sqrt_pos.mpr (by linarith)
  have hdiv0 : u0 / psiFac w0 w1 = w0 := by
    unfold u0 psi0
    exact mul_div_cancel_right₀ w0 hfac_pos.ne'
  have hdiv1 : u1 / psiFac w0 w1 = w1 := by
    unfold u1 psi1
    exact mul_div_cancel_right₀ w1 hfac_pos.ne'
  unfold invMap embedMap
  dsimp only
  rw [hfv0, hfv1, hq0, hq1, hq2, hfac_eq, hdiv0, hdiv1]
  exact radial_left_inv x.1

private lemma injective_embedMap : Function.Injective embedMap := by
  intro x y hxy
  apply Subtype.ext
  have h := congrArg invMap hxy
  rwa [invMap_embedMap x, invMap_embedMap y] at h

private lemma isEmbedding_embedMap : Topology.IsEmbedding embedMap := by
  have : CompactSpace Disk4 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
  exact (continuous_embedMap.isClosedEmbedding injective_embedMap).isEmbedding

private lemma surjective_onto_targetSet {pv : Sphere2 × EuclideanSpace ℝ (Fin 2)}
    (hpv : pv ∈ targetSet) : ∃ x0 : Disk4, embedMap x0 = pv := by
  rcases hpv with ⟨hv_norm, hdot⟩
  set p := pv.1.1
  set v := pv.2
  set a := v 0
  set b := v 1
  have hab : a ^ 2 + b ^ 2 ≤ 1 := by
    rw [← norm_sq_euc2 v]
    exact hv_norm
  have hp_norm : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    rw [← norm_sq_euc3 p, mem_sphere_zero_iff_norm.mp pv.1.2]
    ring
  obtain ⟨hrec0, hrec1, hrec2, hnorm_q⟩ := frame_completeness hab (p 0) (p 1) (p 2)
  set q0 := p 0 * e10 a b + p 1 * e11 a b + p 2 * e12 a b
  set q1 := p 0 * e20 a b + p 1 * e21 a b + p 2 * e22 a b
  set q2 := p 0 * e30 a b + p 1 * e31 a b + p 2 * e32 a b
  have hq_sq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 = 1 := hnorm_q.trans hp_norm
  have hq2_eq : q2 = dotGamma p v := rfl
  have hq2_le : q2 ≤ 1 / 2 := by rw [hq2_eq]; exact hdot
  have h1mq2_pos : 0 < 1 - q2 := by linarith
  have hfac_sq_pos : 0 < (3 / 2 : ℝ) * (1 - q2) := by positivity
  set fac := Real.sqrt ((3 / 2 : ℝ) * (1 - q2))
  have hfac_pos : 0 < fac := Real.sqrt_pos.mpr hfac_sq_pos
  have hfac_sq : fac ^ 2 = (3 / 2 : ℝ) * (1 - q2) := Real.sq_sqrt hfac_sq_pos.le
  set w0 := q0 / fac
  set w1 := q1 / fac
  have hw_eq : w0 ^ 2 + w1 ^ 2 = (2 / 3 : ℝ) * (1 + q2) := by
    have hnum : q0 ^ 2 + q1 ^ 2 = (1 - q2) * (1 + q2) := by
      calc
        q0 ^ 2 + q1 ^ 2 = 1 - q2 ^ 2 := by linarith
        _ = (1 - q2) * (1 + q2) := by ring
    have heq : (q0 / fac) ^ 2 + (q1 / fac) ^ 2 = (q0 ^ 2 + q1 ^ 2) / fac ^ 2 := by ring
    change (q0 / fac) ^ 2 + (q1 / fac) ^ 2 = (2 / 3 : ℝ) * (1 + q2)
    rw [heq, hnum, hfac_sq]
    field_simp [h1mq2_pos.ne']
  have hw_le : w0 ^ 2 + w1 ^ 2 ≤ 1 := by
    rw [hw_eq]
    linarith
  have hpsi2 : psi2 w0 w1 = q2 := by
    unfold psi2
    rw [hw_eq]
    ring
  have hpsiFac : psiFac w0 w1 = fac := by
    unfold psiFac
    rw [hw_eq]
    have harg : 3 - (9 / 4 : ℝ) * ((2 / 3 : ℝ) * (1 + q2)) = fac ^ 2 := by
      rw [hfac_sq]
      ring
    rw [harg, Real.sqrt_sq hfac_pos.le]
  have hpsi0 : psi0 w0 w1 = q0 := by
    unfold psi0
    rw [hpsiFac]
    exact div_mul_cancel₀ q0 hfac_pos.ne'
  have hpsi1 : psi1 w0 w1 = q1 := by
    unfold psi1
    rw [hpsiFac]
    exact div_mul_cancel₀ q1 hfac_pos.ne'
  obtain ⟨x0, hx0, hx1, hx2, hx3⟩ := radial_right_inv hw_le hab
  refine ⟨x0, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    apply euc3_ext
    · change fP x0.1 0 = p 0
      unfold fP fP0
      rw [mk3_zero]
      dsimp only
      rw [hx0, hx1, hx2, hx3, hpsi0, hpsi1, hpsi2]
      exact hrec0
    · change fP x0.1 1 = p 1
      unfold fP fP1
      rw [mk3_one]
      dsimp only
      rw [hx0, hx1, hx2, hx3, hpsi0, hpsi1, hpsi2]
      exact hrec1
    · change fP x0.1 2 = p 2
      unfold fP fP2
      rw [mk3_two]
      dsimp only
      rw [hx0, hx1, hx2, hx3, hpsi0, hpsi1, hpsi2]
      exact hrec2
  · apply euc2_ext
    · change fV x0.1 0 = v 0
      unfold fV
      rw [mk2_zero, hx2]
    · change fV x0.1 1 = v 1
      unfold fV
      rw [mk2_one, hx3]

/-! ## Step 5: Algebraic Perturbation Lemma -/

private lemma exists_strict_lt (p : Sphere2) (v0 : EuclideanSpace ℝ (Fin 2))
    (hv0 : ‖v0‖ ^ 2 ≤ 1) (hdot : dotGamma p.1 v0 ≤ 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v1 : EuclideanSpace ℝ (Fin 2),
      ‖v1‖ ^ 2 ≤ 1 ∧ dist v1 v0 < δ ∧ dotGamma p.1 v1 < 1 / 2 := by
  rcases hdot.lt_or_eq with hlt | heq
  · exact ⟨v0, hv0, by simpa using hδ, hlt⟩
  · set a0 := v0 0
    set b0 := v0 1
    set x0 := p.1 0
    set y0 := p.1 1
    set z0 := p.1 2
    have hab_le : a0 ^ 2 + b0 ^ 2 ≤ 1 := by
      rw [← norm_sq_euc2 v0]
      exact hv0
    have hp_sq : x0 ^ 2 + y0 ^ 2 + z0 ^ 2 = 1 := by
      rw [← norm_sq_euc3 p.1, mem_sphere_zero_iff_norm.mp p.2]
      ring
    rcases hab_le.eq_or_lt with hab_eq | hab_lt
    · have hgam0 : gammaC a0 b0 = 0 := by
        unfold gammaC
        rw [show 1 - a0 ^ 2 - b0 ^ 2 = 0 by linarith, Real.sqrt_zero]
      have hdot0 : x0 * a0 + y0 * b0 = 1 / 2 := by
        have hd0 : dotGamma p.1 v0 = 1 / 2 := heq
        unfold dotGamma at hd0
        change x0 * a0 + y0 * b0 + z0 * gammaC a0 b0 = 1 / 2 at hd0
        rw [hgam0, mul_zero, add_zero] at hd0
        exact hd0
      set μ := -b0 * x0 + a0 * y0
      set t : ℝ := if μ ≤ 0 then δ / 4 else -(δ / 4)
      have ht_sq : t ^ 2 = δ ^ 2 / 16 := by
        by_cases hμ : μ ≤ 0 <;> simp [t, hμ] <;> ring
      have hden_pos : 0 < 1 + t ^ 2 := by positivity
      set C := (1 - t ^ 2) / (1 + t ^ 2)
      set S := (2 * t) / (1 + t ^ 2)
      set v1 := mk2 (C * a0 - S * b0) (C * b0 + S * a0)
      have hv1_0 : v1 0 = C * a0 - S * b0 := mk2_zero _ _
      have hv1_1 : v1 1 = C * b0 + S * a0 := mk2_one _ _
      have hCS : C ^ 2 + S ^ 2 = 1 := by
        unfold C S
        field_simp [hden_pos.ne']
        ring
      have hv1_sq : v1 0 ^ 2 + v1 1 ^ 2 = 1 := by
        rw [hv1_0, hv1_1]
        have heq1 : (C * a0 - S * b0) ^ 2 + (C * b0 + S * a0) ^ 2 =
            (C ^ 2 + S ^ 2) * (a0 ^ 2 + b0 ^ 2) := by
          ring
        rw [heq1, hCS, hab_eq, mul_one]
      have hv1_norm : ‖v1‖ ^ 2 ≤ 1 := by
        rw [norm_sq_euc2, hv1_sq]
      have hdist_sq : dist v1 v0 ^ 2 = (4 * t ^ 2) / (1 + t ^ 2) := by
        rw [dist_sq_euc2, hv1_0, hv1_1]
        change (C * a0 - S * b0 - a0) ^ 2 + (C * b0 + S * a0 - b0) ^ 2 = (4 * t ^ 2) / (1 + t ^ 2)
        have heq2 : (C * a0 - S * b0 - a0) ^ 2 + (C * b0 + S * a0 - b0) ^ 2 =
            ((C - 1) ^ 2 + S ^ 2) * (a0 ^ 2 + b0 ^ 2) := by
          ring
        rw [heq2, hab_eq, mul_one]
        unfold C S
        field_simp [hden_pos.ne']
        ring
      have hdist_lt : dist v1 v0 < δ := by
        have h1 : (4 * t ^ 2) / (1 + t ^ 2) ≤ 4 * t ^ 2 :=
          div_le_self (by positivity) (by linarith only [sq_nonneg t])
        have h2 : dist v1 v0 ^ 2 < δ ^ 2 := by
          rw [hdist_sq]
          calc
            (4 * t ^ 2) / (1 + t ^ 2) ≤ 4 * t ^ 2 := h1
            _ = δ ^ 2 / 4 := by rw [ht_sq]; ring
            _ < δ ^ 2 := div_lt_self (sq_pos_of_pos hδ) (by norm_num)
        by_contra hle
        have hpow : δ ^ 2 ≤ dist v1 v0 ^ 2 := pow_le_pow_left₀ hδ.le (not_lt.mp hle) 2
        exact absurd h2 (not_lt_of_ge hpow)
      have hgam1 : gammaC (v1 0) (v1 1) = 0 := by
        unfold gammaC
        rw [show 1 - v1 0 ^ 2 - v1 1 ^ 2 = 0 by linarith only [hv1_sq], Real.sqrt_zero]
      have hdot1_eq : dotGamma p.1 v1 - 1 / 2 = (t * (2 * μ - t)) / (1 + t ^ 2) := by
        unfold dotGamma
        rw [hgam1, mul_zero, add_zero, hv1_0, hv1_1]
        change x0 * (C * a0 - S * b0) + y0 * (C * b0 + S * a0) - 1 / 2 =
          (t * (2 * μ - t)) / (1 + t ^ 2)
        have hlin : x0 * (C * a0 - S * b0) + y0 * (C * b0 + S * a0) =
            C * (x0 * a0 + y0 * b0) + S * μ := by
          unfold μ
          ring
        rw [hlin, hdot0]
        unfold C S
        field_simp [hden_pos.ne']
        ring
      have hnum_neg : t * (2 * μ - t) < 0 := by
        by_cases hμ : μ ≤ 0
        · have ht_val : t = δ / 4 := if_pos hμ
          have ht_pos : 0 < t := by rw [ht_val]; positivity
          have hsub_neg : 2 * μ - t < 0 := by linarith only [hμ, ht_pos]
          exact mul_neg_of_pos_of_neg ht_pos hsub_neg
        · have hμ_pos : 0 < μ := lt_of_not_ge hμ
          have ht_val : t = -(δ / 4) := if_neg hμ
          have ht_neg : t < 0 := by rw [ht_val]; linarith only [hδ]
          have hsub_pos : 0 < 2 * μ - t := by linarith only [hμ_pos, ht_neg]
          exact mul_neg_of_neg_of_pos ht_neg hsub_pos
      have hdot1_lt : dotGamma p.1 v1 < 1 / 2 := by
        have hsub_neg : dotGamma p.1 v1 - 1 / 2 < 0 := by
          rw [hdot1_eq]
          exact div_neg_of_neg_of_pos hnum_neg hden_pos
        exact sub_neg.mp hsub_neg
      exact ⟨v1, hv1_norm, hdist_lt, hdot1_lt⟩
    · set c0 := gammaC a0 b0
      have hc0_sq_pos : 0 < 1 - a0 ^ 2 - b0 ^ 2 := by linarith only [hab_lt]
      have hc0_pos : 0 < c0 := Real.sqrt_pos.mpr hc0_sq_pos
      have hc0_sq : c0 ^ 2 = 1 - a0 ^ 2 - b0 ^ 2 := Real.sq_sqrt hc0_sq_pos.le
      have hdot0 : a0 * x0 + b0 * y0 + c0 * z0 = 1 / 2 := by
        have hd0 : dotGamma p.1 v0 = 1 / 2 := heq
        unfold dotGamma at hd0
        change x0 * a0 + y0 * b0 + z0 * c0 = 1 / 2 at hd0
        linarith only [hd0]
      set g1 := c0 * x0 - z0 * a0
      set g2 := c0 * y0 - z0 * b0
      have hlag : g1 ^ 2 + g2 ^ 2 + (a0 * y0 - b0 * x0) ^ 2 = 3 / 4 := by
        unfold g1 g2
        linear_combination (x0 ^ 2 + y0 ^ 2 + z0 ^ 2) * hc0_sq + hp_sq -
          (a0 * x0 + b0 * y0 + c0 * z0 + 1 / 2) * hdot0
      have hg_pos : 0 < g1 ^ 2 + g2 ^ 2 := by
        by_contra hg_nonpos
        have hg1 : g1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg g1, sq_nonneg g2])
        have hg2 : g2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg g1, sq_nonneg g2])
        have hcross0 : c0 * (a0 * y0 - b0 * x0) = 0 := by
          calc
            c0 * (a0 * y0 - b0 * x0) = a0 * g2 - b0 * g1 := by unfold g1 g2; ring
            _ = 0 := by rw [hg1, hg2]; ring
        have hcross : a0 * y0 - b0 * x0 = 0 :=
          (mul_eq_zero.mp hcross0).resolve_left hc0_pos.ne'
        rw [hg1, hg2, hcross] at hlag
        norm_num at hlag
      let vCurve : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => mk2 (a0 - t * g1) (b0 - t * g2)
      let cCurve : ℝ → ℝ := fun t => gammaC (a0 - t * g1) (b0 - t * g2)
      let coeff : ℝ → ℝ := fun t =>
        -(cCurve t + c0) * (x0 * g1 + y0 * g2) + 2 * z0 * (a0 * g1 + b0 * g2) -
          t * z0 * (g1 ^ 2 + g2 ^ 2)
      have hvCurve_cont : Continuous vCurve :=
        continuous_mk2 (continuous_const.sub (continuous_id.mul continuous_const))
          (continuous_const.sub (continuous_id.mul continuous_const))
      have hcCurve_cont : Continuous cCurve :=
        continuous_gammaC_comp (continuous_const.sub (continuous_id.mul continuous_const))
          (continuous_const.sub (continuous_id.mul continuous_const))
      have hcoeff_cont : Continuous coeff :=
        (((hcCurve_cont.add continuous_const).neg.mul continuous_const).add
          continuous_const).sub ((continuous_id.mul continuous_const).mul continuous_const)
      have hvCurve0 : vCurve 0 = v0 := by
        apply euc2_ext
        · change (mk2 (a0 - 0 * g1) (b0 - 0 * g2)) 0 = v0 0
          rw [mk2_zero]
          ring
        · change (mk2 (a0 - 0 * g1) (b0 - 0 * g2)) 1 = v0 1
          rw [mk2_one]
          ring
      have hcoeff0 : coeff 0 = -2 * (g1 ^ 2 + g2 ^ 2) := by
        dsimp only [coeff, cCurve]
        have hc0_at0 : gammaC (a0 - 0 * g1) (b0 - 0 * g2) = c0 := by
          simp [c0]
        rw [hc0_at0]
        unfold g1 g2
        ring
      have hO1 : IsOpen { t : ℝ | (a0 - t * g1) ^ 2 + (b0 - t * g2) ^ 2 < 1 } :=
        isOpen_lt
          (((continuous_const.sub (continuous_id.mul continuous_const)).pow 2).add
            ((continuous_const.sub (continuous_id.mul continuous_const)).pow 2))
          continuous_const
      have hO2 : IsOpen { t : ℝ | dist (vCurve t) v0 < δ } :=
        Metric.isOpen_ball.preimage hvCurve_cont
      have hO3 : IsOpen { t : ℝ | coeff t < 0 } :=
        isOpen_lt hcoeff_cont continuous_const
      have hO : IsOpen { t : ℝ | (a0 - t * g1) ^ 2 + (b0 - t * g2) ^ 2 < 1 ∧
          dist (vCurve t) v0 < δ ∧ coeff t < 0 } :=
        hO1.inter (hO2.inter hO3)
      have h0_mem : (0 : ℝ) ∈ { t : ℝ | (a0 - t * g1) ^ 2 + (b0 - t * g2) ^ 2 < 1 ∧
          dist (vCurve t) v0 < δ ∧ coeff t < 0 } := by
        refine ⟨?_, ?_, ?_⟩
        · simpa using hab_lt
        · rw [hvCurve0, dist_self]
          exact hδ
        · rw [hcoeff0]
          linarith
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hO 0 h0_mem
      set t := η / 2
      have ht_pos : 0 < t := half_pos hη_pos
      have ht_mem : t ∈ Metric.ball (0 : ℝ) η := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact half_lt_self hη_pos
      obtain ⟨ht_disk, ht_dist, ht_coeff⟩ := hη_ball ht_mem
      have hc1_sq_pos : 0 < 1 - (a0 - t * g1) ^ 2 - (b0 - t * g2) ^ 2 := by linarith only [ht_disk]
      have hc1_pos : 0 < cCurve t := Real.sqrt_pos.mpr hc1_sq_pos
      have hc1_sq : cCurve t ^ 2 = 1 - (a0 - t * g1) ^ 2 - (b0 - t * g2) ^ 2 :=
        Real.sq_sqrt hc1_sq_pos.le
      have hsum_pos : 0 < cCurve t + c0 := add_pos hc1_pos hc0_pos
      have hdot_mul : (dotGamma p.1 (vCurve t) - 1 / 2) * (cCurve t + c0) = t * coeff t := by
        unfold dotGamma
        change (x0 * (mk2 (a0 - t * g1) (b0 - t * g2) 0) +
            y0 * (mk2 (a0 - t * g1) (b0 - t * g2) 1) +
            z0 * gammaC (mk2 (a0 - t * g1) (b0 - t * g2) 0) (mk2 (a0 - t * g1) (b0 - t * g2) 1) -
            1 / 2) * (cCurve t + c0) = t * coeff t
        rw [mk2_zero, mk2_one]
        change (x0 * (a0 - t * g1) + y0 * (b0 - t * g2) + z0 * cCurve t - 1 / 2) *
            (cCurve t + c0) = t * coeff t
        dsimp only [coeff]
        linear_combination (cCurve t + c0) * hdot0 + z0 * hc1_sq - z0 * hc0_sq
      have hdot_lt : dotGamma p.1 (vCurve t) < 1 / 2 := by
        have hmul_neg : (dotGamma p.1 (vCurve t) - 1 / 2) * (cCurve t + c0) < 0 := by
          rw [hdot_mul]
          exact mul_neg_of_pos_of_neg ht_pos ht_coeff
        have hsub_neg : dotGamma p.1 (vCurve t) - 1 / 2 < 0 :=
          neg_of_mul_neg_left hmul_neg hsum_pos.le
        linarith
      have hv_norm : ‖vCurve t‖ ^ 2 ≤ 1 := by
        rw [norm_sq_euc2]
        change (mk2 (a0 - t * g1) (b0 - t * g2) 0) ^ 2 +
            (mk2 (a0 - t * g1) (b0 - t * g2) 1) ^ 2 ≤ 1
        rw [mk2_zero, mk2_one]
        exact ht_disk.le
      exact ⟨vCurve t, hv_norm, ht_dist, hdot_lt⟩

/-! ## Step 6: Openness of First Projection and Final Theorem -/

private lemma isOpenMap_fst_embedMap : IsOpenMap (Prod.fst ∘ embedMap) := by
  intro U hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨x0, hx0, rfl⟩
  obtain ⟨W, hW_open, hW_eq⟩ := isEmbedding_embedMap.isInducing.isOpen_iff.mp hU
  have hx0_W : embedMap x0 ∈ W := by
    change x0 ∈ embedMap ⁻¹' W
    rw [hW_eq]
    exact hx0
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hW_open (embedMap x0) hx0_W
  have hmem : embedMap x0 ∈ targetSet := by
    refine ⟨?_, ?_⟩
    · rw [norm_sq_euc2]
      exact (sq_sum_scale_le (mem_closedBall_zero_iff.mp x0.2)).2
    · obtain ⟨hw, hab⟩ := sq_sum_scale_le (mem_closedBall_zero_iff.mp x0.2)
      obtain ⟨_, _, h33, _, h13, h23⟩ := frame_orthonormal hab
      change dotGamma (fP x0.1) (fV x0.1) ≤ 1 / 2
      unfold dotGamma fP fV fP0 fP1 fP2
      rw [mk3_zero, mk3_one, mk3_two, mk2_zero, mk2_one]
      dsimp only
      set w0 := scale4 x0.1 * x0.1 0
      set w1 := scale4 x0.1 * x0.1 1
      set a := scale4 x0.1 * x0.1 2
      set b := scale4 x0.1 * x0.1 3
      have hdot_eq :
          (psi0 w0 w1 * e10 a b + psi1 w0 w1 * e20 a b + psi2 w0 w1 * e30 a b) * a +
            (psi0 w0 w1 * e11 a b + psi1 w0 w1 * e21 a b + psi2 w0 w1 * e31 a b) * b +
            (psi0 w0 w1 * e12 a b + psi1 w0 w1 * e22 a b + psi2 w0 w1 * e32 a b) *
              gammaC a b =
            psi2 w0 w1 := by
        change
          (psi0 w0 w1 * e10 a b + psi1 w0 w1 * e20 a b + psi2 w0 w1 * e30 a b) * e30 a b +
            (psi0 w0 w1 * e11 a b + psi1 w0 w1 * e21 a b + psi2 w0 w1 * e31 a b) * e31 a b +
            (psi0 w0 w1 * e12 a b + psi1 w0 w1 * e22 a b + psi2 w0 w1 * e32 a b) *
              e32 a b =
            psi2 w0 w1
        linear_combination psi0 w0 w1 * h13 + psi1 w0 w1 * h23 + psi2 w0 w1 * h33
      rw [hdot_eq]
      unfold psi2
      linarith
  obtain ⟨v1, hv1_norm, hv1_dist, hv1_dot⟩ :=
    exists_strict_lt (embedMap x0).1 (embedMap x0).2 hmem.1 hmem.2 hδ_pos
  have hcont_p : Continuous (fun p : Sphere2 => dotGamma p.1 v1) := by
    unfold dotGamma
    exact (((continuous_coord3 0).comp continuous_subtype_val).mul continuous_const).add
      (((continuous_coord3 1).comp continuous_subtype_val).mul continuous_const) |>.add
      (((continuous_coord3 2).comp continuous_subtype_val).mul continuous_const)
  have hopen_p : IsOpen { p : Sphere2 | dotGamma p.1 v1 < 1 / 2 } :=
    isOpen_lt hcont_p continuous_const
  obtain ⟨ε, hε_pos, hε_ball⟩ :=
    Metric.isOpen_iff.mp hopen_p (embedMap x0).1 hv1_dot
  refine ⟨min δ ε, lt_min hδ_pos hε_pos, fun p hp => ?_⟩
  have hp_δ : dist p (embedMap x0).1 < δ :=
    (Metric.mem_ball.mp hp).trans_le (min_le_left _ _)
  have hp_ε : p ∈ Metric.ball (embedMap x0).1 ε :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hp).trans_le (min_le_right _ _))
  have hpv1 : (p, v1) ∈ targetSet := ⟨hv1_norm, (hε_ball hp_ε).le⟩
  obtain ⟨x, hx⟩ := surjective_onto_targetSet hpv1
  have hx_ball : embedMap x ∈ Metric.ball (embedMap x0) δ := by
    rw [hx, Metric.mem_ball, Prod.dist_eq]
    exact max_lt hp_δ hv1_dist
  have hx_U : x ∈ U := by
    have : x ∈ embedMap ⁻¹' W := hδ_ball hx_ball
    rwa [hW_eq] at this
  refine ⟨x, hx_U, ?_⟩
  exact congrArg Prod.fst hx

end Mo54568Proof

theorem OMA.solution : type_of% @OMA.S_mo_54568.main :=
  ⟨Mo54568Proof.embedMap, Mo54568Proof.isEmbedding_embedMap, Mo54568Proof.isOpenMap_fst_embedMap⟩
