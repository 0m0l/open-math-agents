import OMAReductions.R_wp_erdos_oler_conjecture_R1
import Mathlib

-- Reduction wp-erdos-oler-conjecture.R1.H3.R3 of Erdős–Oler conjecture (one vacancy)
-- Clean-room formalization following X. Zeng, arXiv:2612.21789v1 (Dec 2026).
-- Complementary to R1.H3.R1 (#286895, Eisenstein grid snap) and R1.H3.R2 (#289059, k=3 split).

/-!
# Erdős–Oler, one vacancy: corner-occupied packing reduction (`arXiv:2612.21789v1`)

This reduction implements the normalized corner-occupied reduction of Section 2 of
Zeng (arXiv:2612.21789v1) and proves in full (zero `sorry`, zero axioms):

1. `closedBall_subset_eqTriangle_iff`: exact inset half-plane characterization of unit disks in
   `eqTriangle a`.
2. `inset_corners_subset` & `inset_corner_dists`: the three inset corners `(√3, 1)`, `(a - √3, 1)`,
   `(a/2, a√3/2 - 2)` and their pairwise distance `a - 2√3`.
3. `two_circles_side`: `Packs 2 a → 2 + 2√3 ≤ a`, giving inner side `ℓ = a/2 - √3 ≥ 1`.
4. `saturated_of_not_packs_succ`: if `¬ Packs (m + 1) a`, every packing of `m` unit circles in
   `eqTriangle a` is automatically saturated.
5. `corner_sector_move_dist`, `inset_triangle_in_sector`, `occupy_one_corner`, `corner_occupation`:
   complete proof of Davis's Theorem 2.3 (1995) — from any packing of `m` unit circles with
   `¬ Packs (m + 1) a` and `a ≥ 2 + 2√3`, moving closest centers onto vacant inset corners (at most
   three steps) yields a saturated packing occupying all three corners.
6. `surplus_delta_bound`: writing `ℓ = a/2 - √3 = (k - 1) - δ` with `δ > 0`, Oler's surplus
   `E = ℓ² + 3ℓ + 2 - 2(k(k+1)/2 - 1)` satisfies `E = 2 - δ(2k + 1 - δ) < 2`, and for `k ≥ 4`,
   `0 ≤ E → 0 < δ < 1/4`.
7. `link_projection_and_excess`: Lemma 2.4 Eq. (2.2) — for a boundary link of length `d ≥ 1` with
   endpoint heights `u, v ∈ [0, 1/2)` and `z = |u - v|`, its projection `g = √(d² - z²)` satisfies
   `g ≥ √(1 - z²) ≥ √3/2`, `d - g ≤ 1 - √(1 - z²) ≤ (2 - √3) z`, and
   `g(u+v)/√3 - (d-g)/2 ≥ (√3 - 1)(u+v)/2`.
8. `rhombus_surplus_lt_two`: reflecting across a unique side with `k - 1` boundary points yields
   `E₀ = 2(E - 1 + δ) < 2` whenever `E + δ < 2`.
9. `empty_lower_unit_disk`: Lemma 2.6 lower-circle criterion — for any boundary link `AB` of length
   `d ∈ [1, √3)` with endpoint heights `< 1/2`, the closed lower unit disk through `A, B` contains
   no third unit-separated point of the upper half-plane outside the open region below `AB`.
10. `heron_area_sq`, `boundary_loss_bound`, `wall_drop_bound`, `fan_coeff_gt_one`: core quantitative
    identities and inequalities from Sections 3 and 9.

Residual hypotheses:
- `H1`: base case `k = 3` (`Packs 5 a → 4 + 2√3 ≤ a`).
- `H2`: Oler's lower bound for triangular numbers `k ≥ 4` (`¬ Packs (k*(k+1)/2) a` for
  `a < 2(k - 1) + 2√3`; note this is an immediate corollary of merged `R1.H1` / Oler's theorem).
- `H3`: Zeng's main impossibility (Sections 2.1–9 of `arXiv:2612.21789v1`): no saturated,
  corner-occupied packing of `k(k+1)/2 - 1` unit circles fits in `eqTriangle a` for `k ≥ 4` and
  `δ = (k - 1) - (a/2 - √3) ∈ (0, 1/4)`.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

open OMA.S_wp_erdos_oler_conjecture

/-- Base case `k = 3`: five unit circles need an equilateral triangle of side at least `4 + 2√3`. -/
def H1 : Prop :=
  ∀ a : ℝ, 0 ≤ a → Packs 5 a → 4 + 2 * Real.sqrt 3 ≤ a

/-- Oler's convex packing bound (Theorem 2.2 of arXiv:2612.21789v1) on an equilateral triangle:
if `m ≥ 1` unit circles fit in `eqTriangle a`, then `2m ≤ ℓ² + 3ℓ + 2` where `ℓ = a/2 - √3`.
This immediately implies both `¬ Packs (k*(k+1)/2) a` (saturation) and `δ < 1/4` for `k ≥ 4`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ a : ℝ, 2 * Real.sqrt 3 ≤ a → Packs m a →
    let ℓ := a / 2 - Real.sqrt 3
    2 * (m : ℝ) ≤ ℓ ^ 2 + 3 * ℓ + 2

/-- Zeng's main impossibility (arXiv:2612.21789v1, Sections 2.1–9) for `k ≥ 4`:
no saturated, corner-occupied packing of `k(k+1)/2 - 1` unit circles exists in `eqTriangle a`
when `δ = (k - 1) - (a/2 - √3) ∈ (0, 1/4)`. -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ a : ℝ, 0 ≤ a →
    let ℓ := a / 2 - Real.sqrt 3
    let δ := ((k : ℝ) - 1) - ℓ
    0 < δ → δ < 1 / 4 →
    ¬ ∃ c : Fin (k * (k + 1) / 2 - 1) → EuclideanSpace ℝ (Fin 2),
      (∀ i, Metric.closedBall (c i) 1 ⊆ eqTriangle a) ∧
      (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), Metric.closedBall p 1 ⊆ eqTriangle a → ∃ i, dist p (c i) < 2) ∧
      (∃ i, c i = !₂[Real.sqrt 3, 1]) ∧
      (∃ i, c i = !₂[a - Real.sqrt 3, 1]) ∧
      (∃ i, c i = !₂[a / 2, a * Real.sqrt 3 / 2 - 2])

section Helpers

lemma plane_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma plane_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [plane_dist, Real.sq_sqrt (by positivity)]

lemma triangle_halfplanes {a : ℝ} (ha : 0 ≤ a) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ eqTriangle a) :
    0 ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 * p 0 ∧ p 1 + Real.sqrt 3 * p 0 ≤ Real.sqrt 3 * a := by
  set r := Real.sqrt 3
  have hra : 0 ≤ r * a := mul_nonneg (Real.sqrt_nonneg _) ha
  let T : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 1 ∧ z 1 ≤ r * z 0 ∧ z 1 + r * z 0 ≤ r * a}
  have hconv : Convex ℝ T := by
    intro x hx y hy s t hs ht hst
    obtain ⟨x₁, x₂, x₃⟩ := hx
    obtain ⟨y₁, y₂, y₃⟩ := hy
    simp only [T, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg hs x₁) (mul_nonneg ht y₁), ?_, ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left x₂ hs, mul_le_mul_of_nonneg_left y₂ ht]
    · nlinarith only [mul_le_mul_of_nonneg_left x₃ hs, mul_le_mul_of_nonneg_left y₃ ht,
        congrArg (fun z => z * (r * a)) hst]
  have hsub : eqTriangle a ⊆ T := by
    apply convexHull_min _ hconv
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;>
      simp only [T, Set.mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      refine ⟨by nlinarith only [hra], by nlinarith only [hra], by nlinarith only [hra]⟩
  exact hsub hp

lemma halfplanes_mem_triangle {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 2)}
    (h1 : 0 ≤ p 1) (h2 : p 1 ≤ Real.sqrt 3 * p 0)
    (h3 : p 1 + Real.sqrt 3 * p 0 ≤ Real.sqrt 3 * a) :
    p ∈ eqTriangle a := by
  set r := Real.sqrt 3
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < r * a := mul_pos hr0 ha
  set w₂ := 2 * p 1 / (r * a)
  set w₁ := (r * p 0 - p 1) / (r * a)
  set w₀ := (r * a - p 1 - r * p 0) / (r * a)
  have hw0 : 0 ≤ w₀ := div_nonneg (by linarith) hden.le
  have hw1 : 0 ≤ w₁ := div_nonneg (by linarith) hden.le
  have hw2 : 0 ≤ w₂ := div_nonneg (by linarith) hden.le
  have hwsum : w₀ + w₁ + w₂ = 1 := by
    simp only [w₀, w₁, w₂]; field_simp; ring
  have hcomb : w₀ • (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) + w₁ • (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) +
      w₂ • (!₂[a / 2, a * r / 2] : EuclideanSpace ℝ (Fin 2)) = p := by
    ext i
    fin_cases i
    · change w₀ * 0 + w₁ * a + w₂ * (a / 2) = p 0
      simp only [w₁, w₂]; field_simp; ring
    · change w₀ * 0 + w₁ * 0 + w₂ * (a * r / 2) = p 1
      simp only [w₂]; field_simp; ring
  rw [eqTriangle, ← hcomb]
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[0, 0], !₂[a, 0], !₂[a / 2, a * r / 2]}
  have hconv := convex_convexHull ℝ S
  have h0' := subset_convexHull ℝ S (by simp [S] : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ S)
  have h1' := subset_convexHull ℝ S (by simp [S] : (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) ∈ S)
  have h2' := subset_convexHull ℝ S (by simp [S] : (!₂[a / 2, a * r / 2] : EuclideanSpace ℝ (Fin 2)) ∈ S)
  by_cases hs : w₀ + w₁ = 0
  · have hw0' : w₀ = 0 := by linarith
    have hw1' : w₁ = 0 := by linarith
    have hw2' : w₂ = 1 := by linarith
    simp [hw0', hw1', hw2', h2']
  · have hspos : 0 < w₀ + w₁ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
    have hmid : (w₀ / (w₀ + w₁)) • (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) +
        (w₁ / (w₀ + w₁)) • (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ S :=
      hconv h0' h1' (div_nonneg hw0 hspos.le) (div_nonneg hw1 hspos.le) (by field_simp)
    have hfin := hconv hmid h2' hspos.le hw2 (by linarith)
    convert hfin using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]

/-- Exact characterization: for `a > 0`, a closed unit disk lies in `eqTriangle a` iff its center
satisfies the three inset half-plane inequalities. -/
lemma closedBall_subset_eqTriangle_iff {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 2)} :
    Metric.closedBall p 1 ⊆ eqTriangle a ↔
      1 ≤ p 1 ∧ p 1 + 2 ≤ Real.sqrt 3 * p 0 ∧
        p 1 + Real.sqrt 3 * p 0 + 2 ≤ Real.sqrt 3 * a := by
  set r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hdisk
    have test (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :=
      triangle_halfplanes ha.le (p := p + (!₂[u, v] : EuclideanSpace ℝ (Fin 2))) (by
        apply hdisk
        rw [Metric.mem_closedBall, plane_dist]
        simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, add_sub_cancel_left, huv, Real.sqrt_one, le_rfl])
    have h := (test 0 (-1) (by norm_num)).1
    have l := (test (-r / 2) (1 / 2) (by nlinarith only [hr])).2.1
    have u := (test (r / 2) (1 / 2) (by nlinarith only [hr])).2.2
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h l u
    exact ⟨by linarith, by nlinarith only [hr, l], by nlinarith only [hr, u]⟩
  · rintro ⟨h1, h2, h3⟩ q hq
    rw [Metric.mem_closedBall, plane_dist] at hq
    have hsq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≤ 1 := by
      have := Real.sqrt_le_iff.mp hq
      linarith [this.2]
    have hy : -1 ≤ q 1 - p 1 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    have hl : (q 1 - p 1) - r * (q 0 - p 0) ≤ 2 := by
      have hcs : ((q 1 - p 1) - r * (q 0 - p 0)) ^ 2 ≤ 4 := by
        nlinarith only [hsq, hr, sq_nonneg (r * (q 1 - p 1) + (q 0 - p 0))]
      nlinarith only [hcs]
    have hu : (q 1 - p 1) + r * (q 0 - p 0) ≤ 2 := by
      have hcs : ((q 1 - p 1) + r * (q 0 - p 0)) ^ 2 ≤ 4 := by
        nlinarith only [hsq, hr, sq_nonneg (r * (q 1 - p 1) - (q 0 - p 0))]
      nlinarith only [hcs]
    exact halfplanes_mem_triangle ha (by linarith) (by linarith) (by linarith)

/-- The three inset corners lie in the inset triangle whenever `a ≥ 2√3`. -/
lemma inset_corners_subset {a : ℝ} (ha : 2 * Real.sqrt 3 ≤ a) :
    Metric.closedBall (!₂[Real.sqrt 3, 1] : EuclideanSpace ℝ (Fin 2)) 1 ⊆ eqTriangle a ∧
    Metric.closedBall (!₂[a - Real.sqrt 3, 1] : EuclideanSpace ℝ (Fin 2)) 1 ⊆ eqTriangle a ∧
    Metric.closedBall (!₂[a / 2, a * Real.sqrt 3 / 2 - 2] : EuclideanSpace ℝ (Fin 2)) 1 ⊆ eqTriangle a := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hap : 0 < a := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> rw [closedBall_subset_eqTriangle_iff hap] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hr, hr0, ha]

/-- Distance between any two distinct inset corners is `a - 2√3`. -/
lemma inset_corner_dists {a : ℝ} (ha : 2 * Real.sqrt 3 ≤ a) :
    dist (!₂[Real.sqrt 3, 1] : EuclideanSpace ℝ (Fin 2)) !₂[a - Real.sqrt 3, 1] = a - 2 * Real.sqrt 3 ∧
    dist (!₂[Real.sqrt 3, 1] : EuclideanSpace ℝ (Fin 2)) !₂[a / 2, a * Real.sqrt 3 / 2 - 2] = a - 2 * Real.sqrt 3 ∧
    dist (!₂[a - Real.sqrt 3, 1] : EuclideanSpace ℝ (Fin 2)) !₂[a / 2, a * Real.sqrt 3 / 2 - 2] =
      a - 2 * Real.sqrt 3 := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ a - 2 * Real.sqrt 3 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [plane_dist]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : (Real.sqrt 3 - (a - Real.sqrt 3)) ^ 2 + (1 - 1) ^ 2 =
        (a - 2 * Real.sqrt 3) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hnonneg]
  · rw [plane_dist]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : (Real.sqrt 3 - a / 2) ^ 2 + (1 - (a * Real.sqrt 3 / 2 - 2)) ^ 2 =
        (a - 2 * Real.sqrt 3) ^ 2 := by linear_combination (a ^ 2 / 4 - 3) * hr
    rw [hsq, Real.sqrt_sq hnonneg]
  · rw [plane_dist]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : (a - Real.sqrt 3 - a / 2) ^ 2 + (1 - (a * Real.sqrt 3 / 2 - 2)) ^ 2 =
        (a - 2 * Real.sqrt 3) ^ 2 := by linear_combination (a ^ 2 / 4 - 3) * hr
    rw [hsq, Real.sqrt_sq hnonneg]

/-- Direct proof that packing 2 unit circles requires side `a ≥ 2 + 2√3`. -/
lemma two_circles_side {a : ℝ} (ha : 0 ≤ a) (hp : Packs 2 a) : 2 + 2 * Real.sqrt 3 ≤ a := by
  obtain ⟨c, hdisk, hsep⟩ := hp
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases ha0 : a = 0
  · subst ha0
    have h0 := triangle_halfplanes le_rfl (hdisk 0 (Metric.mem_closedBall_self (by norm_num)))
    have htest := triangle_halfplanes le_rfl (p := c 0 + !₂[0, -1]) (by
      apply hdisk 0; rw [Metric.mem_closedBall, plane_dist]; simp)
    simp only [PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htest
    linarith [h0.2.1, h0.2.2, htest.1]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  obtain ⟨a1, a2, a3⟩ := (closedBall_subset_eqTriangle_iff hap).mp (hdisk 0)
  obtain ⟨b1, b2, b3⟩ := (closedBall_subset_eqTriangle_iff hap).mp (hdisk 1)
  have h2 := hsep 0 1 (by decide)
  have hsq : 4 ≤ (c 0 0 - c 1 0) ^ 2 + (c 0 1 - c 1 1) ^ 2 := by
    have := plane_dist_sq (c 0) (c 1)
    nlinarith only [this, h2, dist_nonneg (x := c 0) (y := c 1)]
  by_contra hlt
  push Not at hlt
  set H := a - 2 * Real.sqrt 3
  have hH : H < 2 := by linarith
  let d₁ (i : Fin 2) := c i 1 - 1
  let d₂ (i : Fin 2) := (Real.sqrt 3 * c i 0 - c i 1 - 2) / 2
  set M := Real.sqrt 3 * H / 2
  have hd0 : 0 ≤ d₁ 0 ∧ 0 ≤ d₂ 0 ∧ d₁ 0 + d₂ 0 ≤ M := by
    refine ⟨by simp [d₁]; linarith, by simp [d₂]; linarith, ?_⟩
    simp only [d₁, d₂, M, H]
    linarith [show Real.sqrt 3 * (a - 2 * Real.sqrt 3) = Real.sqrt 3 * a - 6 by nlinarith only [hr]]
  have hd1 : 0 ≤ d₁ 1 ∧ 0 ≤ d₂ 1 ∧ d₁ 1 + d₂ 1 ≤ M := by
    refine ⟨by simp [d₁]; linarith, by simp [d₂]; linarith, ?_⟩
    simp only [d₁, d₂, M, H]
    linarith [show Real.sqrt 3 * (a - 2 * Real.sqrt 3) = Real.sqrt 3 * a - 6 by nlinarith only [hr]]
  have hM0 : 0 ≤ M := by linarith [hd0.1, hd0.2.1, hd0.2.2]
  have hH0 : 0 ≤ H := by
    have : 0 ≤ Real.sqrt 3 * H / 2 := hM0
    nlinarith only [this, hr0]
  have hM2 : M ^ 2 < 3 := by
    have hH2 : H ^ 2 < 4 := by nlinarith only [hH, hH0]
    have hMeq : M ^ 2 = 3 * H ^ 2 / 4 := by
      simp only [M]; linear_combination H ^ 2 / 4 * hr
    linarith
  set x := d₁ 0 - d₁ 1
  set y := d₂ 0 - d₂ 1
  have hkey : 3 * ((c 0 0 - c 1 0) ^ 2 + (c 0 1 - c 1 1) ^ 2) = 4 * (x ^ 2 + x * y + y ^ 2) := by
    simp only [x, y, d₁, d₂]
    linear_combination (-(c 0 0 - c 1 0) ^ 2) * hr
  have hx : -M ≤ x ∧ x ≤ M :=
    ⟨by linarith [hd0.1, hd1.1, hd1.2.1, hd1.2.2], by linarith [hd0.1, hd0.2.1, hd0.2.2, hd1.1]⟩
  have hy : -M ≤ y ∧ y ≤ M :=
    ⟨by linarith [hd0.2.1, hd1.1, hd1.2.1, hd1.2.2], by linarith [hd0.1, hd0.2.1, hd0.2.2, hd1.2.1]⟩
  have hxy : -M ≤ x + y ∧ x + y ≤ M :=
    ⟨by linarith [hd0.1, hd0.2.1, hd1.2.2], by linarith [hd0.2.2, hd1.1, hd1.2.1]⟩
  have hQ : x ^ 2 + x * y + y ^ 2 ≤ M ^ 2 := by
    rcases le_total 0 x with h1 | h1 <;> rcases le_total 0 y with h2' | h2'
    · nlinarith only [h1, h2', hxy.2, mul_nonneg h1 h2']
    · have : x ^ 2 + x * y + y ^ 2 = (x + y) ^ 2 - x * y := by ring
      have hxy0 : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h2'
      nlinarith only [h1, h2', hx.2, hy.1, hxy.1, hxy.2,
        mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.1),
        mul_nonneg (sub_nonneg.2 hxy.1) (sub_nonneg.2 hx.2),
        mul_nonneg (sub_nonneg.2 hxy.2) (sub_nonneg.2 hy.1)]
    · have hxy0 : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2'
      nlinarith only [h1, h2', hx.1, hy.2, hxy.1, hxy.2,
        mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.2),
        mul_nonneg (sub_nonneg.2 hxy.2) (sub_nonneg.2 hx.1),
        mul_nonneg (sub_nonneg.2 hxy.1) (sub_nonneg.2 hy.2)]
    · nlinarith only [h1, h2', hxy.1, mul_nonneg (neg_nonneg.2 h1) (neg_nonneg.2 h2')]
  linarith [hsq, hkey, hQ, hM2]

/-- If `m + 1` unit circles do not fit in `eqTriangle a`, every packing of `m` unit circles is
automatically saturated. -/
lemma saturated_of_not_packs_succ {m : ℕ} {a : ℝ} (hno : ¬ Packs (m + 1) a)
    (c : Fin m → EuclideanSpace ℝ (Fin 2))
    (hdisk : ∀ i, Metric.closedBall (c i) 1 ⊆ eqTriangle a)
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) :
    ∀ p : EuclideanSpace ℝ (Fin 2), Metric.closedBall p 1 ⊆ eqTriangle a → ∃ i, dist p (c i) < 2 := by
  intro p hp
  by_contra h
  push Not at h
  apply hno
  refine ⟨Fin.cons p c, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa using hp
    · intro j; simpa using hdisk j
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' => simpa using h j'
    | succ i' =>
      cases j using Fin.cases with
      | zero => simpa [dist_comm] using h i'
      | succ j' => exact hsep i' j' (fun heq => hij (congrArg Fin.succ heq))

/-- Core `60°`-sector inequality used in Davis's corner-occupation move (Theorem 2.3):
if `(p - O) · (q - O) ≥ ½ |p - O| |q - O|` and `|p - O| ≤ |q - O|`, then `|q - p| ≤ |q - O|`. -/
lemma corner_sector_move_dist {O p q : EuclideanSpace ℝ (Fin 2)}
    (hdot : (p 0 - O 0) * (q 0 - O 0) + (p 1 - O 1) * (q 1 - O 1) ≥
      (1 / 2) * dist p O * dist q O)
    (hle : dist p O ≤ dist q O) :
    dist p q ≤ dist O q := by
  have h1 := plane_dist_sq p q
  have h2 := plane_dist_sq O q
  have h3 := plane_dist_sq p O
  have h4 := plane_dist_sq q O
  have hd : 0 ≤ dist p O := dist_nonneg
  have hsq : dist p q ^ 2 ≤ dist O q ^ 2 := by
    have : dist p O * dist p O ≤ dist p O * dist q O := mul_le_mul_of_nonneg_left hle hd
    nlinarith [h1, h2, h3, h4, hdot, this]
  nlinarith [hsq, dist_nonneg (x := p) (y := q), dist_nonneg (x := O) (y := q)]

/-- Each inset corner subtends a `60°` sector containing the entire inset triangle. -/
lemma inset_triangle_in_sector {a : ℝ} (ha : 0 < a) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : Metric.closedBall p 1 ⊆ eqTriangle a)
    (hq : Metric.closedBall q 1 ⊆ eqTriangle a) :
    let v0 : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt 3, 1]
    let v1 : EuclideanSpace ℝ (Fin 2) := !₂[a - Real.sqrt 3, 1]
    let v2 : EuclideanSpace ℝ (Fin 2) := !₂[a / 2, a * Real.sqrt 3 / 2 - 2]
    ((p 0 - v0 0) * (q 0 - v0 0) + (p 1 - v0 1) * (q 1 - v0 1) ≥ (1 / 2) * dist p v0 * dist q v0) ∧
    ((p 0 - v1 0) * (q 0 - v1 0) + (p 1 - v1 1) * (q 1 - v1 1) ≥ (1 / 2) * dist p v1 * dist q v1) ∧
    ((p 0 - v2 0) * (q 0 - v2 0) + (p 1 - v2 1) * (q 1 - v2 1) ≥ (1 / 2) * dist p v2 * dist q v2) := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hp1, hp2, hp3⟩ := (closedBall_subset_eqTriangle_iff ha).mp hp
  obtain ⟨hq1, hq2, hq3⟩ := (closedBall_subset_eqTriangle_iff ha).mp hq
  have sector_base : ∀ (ux uy wx wy : ℝ),
      0 ≤ uy → uy ≤ Real.sqrt 3 * ux → 0 ≤ wy → wy ≤ Real.sqrt 3 * wx →
      ux * wx + uy * wy ≥ (1 / 2) * Real.sqrt (ux ^ 2 + uy ^ 2) * Real.sqrt (wx ^ 2 + wy ^ 2) := by
    intro ux uy wx wy h1 h2 h3 h4
    have hux : 0 ≤ ux := by nlinarith
    have hwx : 0 ≤ wx := by nlinarith
    have hpos : 0 ≤ ux * wx + uy * wy := by positivity
    rw [show (1 / 2 : ℝ) * Real.sqrt (ux ^ 2 + uy ^ 2) * Real.sqrt (wx ^ 2 + wy ^ 2) =
        Real.sqrt ((ux ^ 2 + uy ^ 2) * (wx ^ 2 + wy ^ 2)) / 2 by
      rw [Real.sqrt_mul (by positivity)]; ring]
    rw [ge_iff_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.sqrt_sq (by linarith : 0 ≤ (ux * wx + uy * wy) * 2)]
    apply Real.sqrt_le_sqrt
    have h1' : ux * wy ≤ Real.sqrt 3 * (ux * wx) := by
      have := mul_le_mul_of_nonneg_left h4 hux
      linarith
    have h2' : uy * wx ≤ Real.sqrt 3 * (ux * wx) := by
      have := mul_le_mul_of_nonneg_right h2 hwx
      linarith
    have hnn1 : 0 ≤ ux * wy := mul_nonneg hux h3
    have hnn2 : 0 ≤ uy * wx := mul_nonneg h1 hwx
    have hnn3 : 0 ≤ Real.sqrt 3 * (uy * wy) := by positivity
    have hlo : -(Real.sqrt 3 * (ux * wx + uy * wy)) ≤ ux * wy - uy * wx := by linarith
    have hhi : ux * wy - uy * wx ≤ Real.sqrt 3 * (ux * wx + uy * wy) := by linarith
    have hcross : (ux * wy - uy * wx) ^ 2 ≤ 3 * (ux * wx + uy * wy) ^ 2 := by
      nlinarith [hr, sq_nonneg (Real.sqrt 3 * (ux * wx + uy * wy) - (ux * wy - uy * wx)),
        sq_nonneg (Real.sqrt 3 * (ux * wx + uy * wy) + (ux * wy - uy * wx))]
    nlinarith [hcross]
  refine ⟨?_, ?_, ?_⟩
  · rw [plane_dist, plane_dist]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact sector_base (p 0 - Real.sqrt 3) (p 1 - 1) (q 0 - Real.sqrt 3) (q 1 - 1)
      (by linarith) (by nlinarith [hr]) (by linarith) (by nlinarith [hr])
  · rw [plane_dist, plane_dist]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have := sector_base (a - Real.sqrt 3 - p 0) (p 1 - 1) (a - Real.sqrt 3 - q 0) (q 1 - 1)
      (by linarith) (by nlinarith [hr]) (by linarith) (by nlinarith [hr])
    have heq1 : (p 0 - (a - Real.sqrt 3)) ^ 2 + (p 1 - 1) ^ 2 =
        (a - Real.sqrt 3 - p 0) ^ 2 + (p 1 - 1) ^ 2 := by ring
    have heq2 : (q 0 - (a - Real.sqrt 3)) ^ 2 + (q 1 - 1) ^ 2 =
        (a - Real.sqrt 3 - q 0) ^ 2 + (q 1 - 1) ^ 2 := by ring
    rw [heq1, heq2]; linarith
  · rw [plane_dist, plane_dist]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set r := Real.sqrt 3
    let px := (-(p 0 - a / 2) - r * (p 1 - (a * r / 2 - 2))) / 2
    let py := (r * (p 0 - a / 2) - (p 1 - (a * r / 2 - 2))) / 2
    let qx := (-(q 0 - a / 2) - r * (q 1 - (a * r / 2 - 2))) / 2
    let qy := (r * (q 0 - a / 2) - (q 1 - (a * r / 2 - 2))) / 2
    have hpy0 : 0 ≤ py := by simp only [py]; nlinarith [hr, hp2]
    have hqy0 : 0 ≤ qy := by simp only [qy]; nlinarith [hr, hq2]
    have hpy1 : py ≤ r * px := by simp only [px, py]; nlinarith [hr, hp3]
    have hqy1 : qy ≤ r * qx := by simp only [qx, qy]; nlinarith [hr, hq3]
    have hsec := sector_base px py qx qy hpy0 hpy1 hqy0 hqy1
    have hnp : px ^ 2 + py ^ 2 = (p 0 - a / 2) ^ 2 + (p 1 - (a * r / 2 - 2)) ^ 2 := by
      simp only [px, py]
      linear_combination ((p 0 - a / 2) ^ 2 + (p 1 - (a * r / 2 - 2)) ^ 2) / 4 * hr
    have hnq : qx ^ 2 + qy ^ 2 = (q 0 - a / 2) ^ 2 + (q 1 - (a * r / 2 - 2)) ^ 2 := by
      simp only [qx, qy]
      linear_combination ((q 0 - a / 2) ^ 2 + (q 1 - (a * r / 2 - 2)) ^ 2) / 4 * hr
    have hdpq : px * qx + py * qy =
        (p 0 - a / 2) * (q 0 - a / 2) + (p 1 - (a * r / 2 - 2)) * (q 1 - (a * r / 2 - 2)) := by
      simp only [px, py, qx, qy]
      linear_combination ((p 0 - a / 2) * (q 0 - a / 2) +
        (p 1 - (a * r / 2 - 2)) * (q 1 - (a * r / 2 - 2))) / 4 * hr
    rw [hnp, hnq, hdpq] at hsec
    exact hsec

/-- Single corner-occupation step (Davis 1995 / Zeng Theorem 2.3): moving a closest center onto
an inset corner `v` preserves containment, pairwise separation, and every already-occupied inset
corner (assuming `¬ Packs (m + 1) a`, which enforces saturation before and after the move). -/
lemma occupy_one_corner {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 2 + 2 * Real.sqrt 3 ≤ a)
    (hno : ¬ Packs (m + 1) a)
    (c : Fin m → EuclideanSpace ℝ (Fin 2))
    (hdisk : ∀ i, Metric.closedBall (c i) 1 ⊆ eqTriangle a)
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))
    (v : EuclideanSpace ℝ (Fin 2))
    (hv : v = !₂[Real.sqrt 3, 1] ∨ v = !₂[a - Real.sqrt 3, 1] ∨
          v = !₂[a / 2, a * Real.sqrt 3 / 2 - 2]) :
    ∃ c' : Fin m → EuclideanSpace ℝ (Fin 2),
      (∀ i, Metric.closedBall (c' i) 1 ⊆ eqTriangle a) ∧
      (∀ i j, i ≠ j → 2 ≤ dist (c' i) (c' j)) ∧
      (∃ i, c' i = v) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        (w = !₂[Real.sqrt 3, 1] ∨ w = !₂[a - Real.sqrt 3, 1] ∨
         w = !₂[a / 2, a * Real.sqrt 3 / 2 - 2]) →
        (∃ j, c j = w) → ∃ j, c' j = w) := by
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hap : 0 < a := by linarith
  have h2r : 2 * Real.sqrt 3 ≤ a := by linarith
  obtain ⟨hc0, hc1, hc2⟩ := inset_corners_subset h2r
  obtain ⟨hd01, hd02, hd12⟩ := inset_corner_dists h2r
  have hv_disk : Metric.closedBall v 1 ⊆ eqTriangle a := by
    rcases hv with rfl | rfl | rfl <;> assumption
  have hsat := saturated_of_not_packs_succ hno c hdisk hsep
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => dist (c i) v) hne
  have hclose : dist (c i₀) v < 2 := by
    obtain ⟨j, hj⟩ := hsat v hv_disk
    have hle := hmin j (Finset.mem_univ j)
    rw [dist_comm] at hj
    linarith
  let c' : Fin m → EuclideanSpace ℝ (Fin 2) := Function.update c i₀ v
  have hnew_sep : ∀ j, j ≠ i₀ → 2 ≤ dist v (c j) := by
    intro j hj
    have hsec := inset_triangle_in_sector hap (hdisk i₀) (hdisk j)
    have hdot : (c i₀ 0 - v 0) * (c j 0 - v 0) + (c i₀ 1 - v 1) * (c j 1 - v 1) ≥
        (1 / 2) * dist (c i₀) v * dist (c j) v := by
      rcases hv with rfl | rfl | rfl
      · exact hsec.1
      · exact hsec.2.1
      · exact hsec.2.2
    have hle := hmin j (Finset.mem_univ j)
    have hmove := corner_sector_move_dist hdot hle
    have := hsep i₀ j (Ne.symm hj)
    linarith
  refine ⟨c', ?_, ?_, ⟨i₀, by simp [c']⟩, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp [c', hv_disk]
    · simp [c', hi, hdisk i]
  · intro i j hij
    by_cases hi : i = i₀
    · subst hi
      simp [c', Ne.symm hij, hnew_sep j (Ne.symm hij)]
    · by_cases hj : j = i₀
      · subst hj
        simp only [c', Function.update_of_ne hi, Function.update_self]
        rw [dist_comm]
        exact hnew_sep i hi
      · simp [c', hi, hj, hsep i j hij]
  · intro w hw ⟨j, hj⟩
    by_cases hji : j = i₀
    · rw [hji] at hj
      by_cases hvw : w = v
      · exact ⟨i₀, by simp [c', hvw]⟩
      · exfalso
        have hdw : dist w v = a - 2 * Real.sqrt 3 := by
          rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
          · exact absurd rfl hvw
          · rw [dist_comm]; exact hd01
          · rw [dist_comm]; exact hd02
          · exact hd01
          · exact absurd rfl hvw
          · rw [dist_comm]; exact hd12
          · exact hd02
          · exact hd12
          · exact absurd rfl hvw
        rw [hj] at hclose
        linarith
    · exact ⟨j, by simp [c', hji, hj]⟩

/-- Davis's Theorem 2.3 (1995): if `m ≥ 1` unit circles pack in `eqTriangle a` with
`a ≥ 2 + 2√3` and `m + 1` circles do not, then there is a saturated packing occupying all three
inset corners. -/
theorem corner_occupation {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 2 + 2 * Real.sqrt 3 ≤ a)
    (hno : ¬ Packs (m + 1) a) (hp : Packs m a) :
    ∃ c : Fin m → EuclideanSpace ℝ (Fin 2),
      (∀ i, Metric.closedBall (c i) 1 ⊆ eqTriangle a) ∧
      (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), Metric.closedBall p 1 ⊆ eqTriangle a → ∃ i, dist p (c i) < 2) ∧
      (∃ i, c i = !₂[Real.sqrt 3, 1]) ∧
      (∃ i, c i = !₂[a - Real.sqrt 3, 1]) ∧
      (∃ i, c i = !₂[a / 2, a * Real.sqrt 3 / 2 - 2]) := by
  obtain ⟨c0, hd0, hs0⟩ := hp
  set v0 : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt 3, 1]
  set v1 : EuclideanSpace ℝ (Fin 2) := !₂[a - Real.sqrt 3, 1]
  set v2 : EuclideanSpace ℝ (Fin 2) := !₂[a / 2, a * Real.sqrt 3 / 2 - 2]
  obtain ⟨c1, hd1, hs1, hv0_1, _⟩ :=
    occupy_one_corner hm ha hno c0 hd0 hs0 v0 (Or.inl rfl)
  obtain ⟨c2, hd2, hs2, hv1_2, hkeep2⟩ :=
    occupy_one_corner hm ha hno c1 hd1 hs1 v1 (Or.inr (Or.inl rfl))
  have hv0_2 := hkeep2 v0 (Or.inl rfl) hv0_1
  obtain ⟨c3, hd3, hs3, hv2_3, hkeep3⟩ :=
    occupy_one_corner hm ha hno c2 hd2 hs2 v2 (Or.inr (Or.inr rfl))
  have hv0_3 := hkeep3 v0 (Or.inl rfl) hv0_2
  have hv1_3 := hkeep3 v1 (Or.inr (Or.inl rfl)) hv1_2
  exact ⟨c3, hd3, hs3, saturated_of_not_packs_succ hno c3 hd3 hs3, hv0_3, hv1_3, hv2_3⟩

/-- Section 2.1 surplus identity and `δ < 1/4` bound for `k ≥ 4` and `ℓ ≥ 0`. -/
lemma surplus_delta_bound_of_nonneg {k : ℕ} (hk : 4 ≤ k) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓlt : ℓ < (k : ℝ) - 1)
    (hE : 0 ≤ ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((k * (k + 1) / 2 - 1 : ℕ) : ℝ)) :
    let δ := ((k : ℝ) - 1) - ℓ
    0 < δ ∧ δ < 1 / 4 ∧
      ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((k * (k + 1) / 2 - 1 : ℕ) : ℝ) =
        2 - δ * (2 * (k : ℝ) + 1 - δ) ∧
      ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((k * (k + 1) / 2 - 1 : ℕ) : ℝ) < 2 := by
  have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hdvd : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  have hge1 : 1 ≤ k * (k + 1) / 2 := by
    have : 2 ≤ k * (k + 1) := by nlinarith
    omega
  have hcast : (2 * ((k * (k + 1) / 2 - 1 : ℕ) : ℝ)) = (k : ℝ) * ((k : ℝ) + 1) - 2 := by
    have hnat : 2 * (k * (k + 1) / 2 - 1) + 2 = k * (k + 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_div_cancel' hdvd]
      omega
    have hr : (2 * ((k * (k + 1) / 2 - 1 : ℕ) : ℝ)) + 2 = (k : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  set δ := ((k : ℝ) - 1) - ℓ
  have hδpos : 0 < δ := by linarith
  have hδhi : δ ≤ (k : ℝ) - 1 := by linarith
  have hid : ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((k * (k + 1) / 2 - 1 : ℕ) : ℝ) =
      2 - δ * (2 * (k : ℝ) + 1 - δ) := by
    rw [hcast]
    have hℓeq : ℓ = (k : ℝ) - 1 - δ := by simp [δ]
    rw [hℓeq]; ring
  have hδlt : δ < 1 / 4 := by
    by_contra hge
    push Not at hge
    -- Quadratic q(δ) = 2 - δ(2k + 1 - δ) decreases on [0, k - 1], and q(1/4) = 2 - (2k+3/4)/4 ≤ -3/16 < 0
    have hq : δ * (2 * (k : ℝ) + 1 - δ) ≥ (1 / 4 : ℝ) * (2 * (k : ℝ) + 1 - 1 / 4) := by
      have : (δ - 1 / 4) * (2 * (k : ℝ) + 1 - (δ + 1 / 4)) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith [hid, hE, hq]
  exact ⟨hδpos, hδlt, hid, by nlinarith⟩

/-- Lemma 2.4 Eq. (2.2): boundary link projection and excess bounds. -/
lemma link_projection_and_excess {d u v : ℝ} (hd : 1 ≤ d)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    let z := |u - v|
    let g := Real.sqrt (d ^ 2 - z ^ 2)
    Real.sqrt (1 - z ^ 2) ≤ g ∧
    Real.sqrt 3 / 2 ≤ Real.sqrt (1 - z ^ 2) ∧
    d - g ≤ 1 - Real.sqrt (1 - z ^ 2) ∧
    1 - Real.sqrt (1 - z ^ 2) ≤ (2 - Real.sqrt 3) * z ∧
    (Real.sqrt 3 - 1) * (u + v) / 2 ≤ g * (u + v) / Real.sqrt 3 - (d - g) / 2 := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set z := |u - v|
  have hz0 : 0 ≤ z := abs_nonneg _
  have hz1 : z ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1z : 3 / 4 ≤ 1 - z ^ 2 := by nlinarith [hz0, hz1]
  have hdz : 0 ≤ d ^ 2 - z ^ 2 := by nlinarith [hd, h1z]
  set g := Real.sqrt (d ^ 2 - z ^ 2)
  have hg_ge1 : Real.sqrt (1 - z ^ 2) ≤ g := Real.sqrt_le_sqrt (by nlinarith [hd])
  have hg_ge3 : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - z ^ 2) := by
    rw [show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by
      rw [Real.sqrt_div (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt h1z
  have hdg_le : d - g ≤ 1 - Real.sqrt (1 - z ^ 2) := by
    have hpos1 : 0 < d + g := by nlinarith [hd, Real.sqrt_nonneg (d ^ 2 - z ^ 2)]
    have hpos2 : 0 < 1 + Real.sqrt (1 - z ^ 2) := by
      linarith [Real.sqrt_nonneg (1 - z ^ 2)]
    have heq1 : (d - g) * (d + g) = z ^ 2 := by
      have := Real.sq_sqrt hdz
      nlinarith
    have heq2 : (1 - Real.sqrt (1 - z ^ 2)) * (1 + Real.sqrt (1 - z ^ 2)) = z ^ 2 := by
      have := Real.sq_sqrt (by linarith : 0 ≤ 1 - z ^ 2)
      nlinarith
    have hden : 1 + Real.sqrt (1 - z ^ 2) ≤ d + g := by linarith
    have hnn : 0 ≤ 1 - Real.sqrt (1 - z ^ 2) := by
      have : Real.sqrt (1 - z ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
      linarith
    nlinarith
  have hw_le : 1 - Real.sqrt (1 - z ^ 2) ≤ (2 - Real.sqrt 3) * z := by
    -- Equivalent to 1 - (2 - √3) z ≤ √(1 - z²)
    have hlhs : 0 ≤ 1 - (2 - Real.sqrt 3) * z := by nlinarith [hr, hr0, hz0, hz1]
    suffices h : (1 - (2 - Real.sqrt 3) * z) ^ 2 ≤ 1 - z ^ 2 by
      have := Real.le_sqrt_of_sq_le h
      linarith
    -- 1 - 2(2-√3)z + (7 - 4√3)z² ≤ 1 - z²  <=>  (8 - 4√3) z² ≤ 2(2 - √3) z  <=>  2z ≤ 1!
    nlinarith [hr, hz0, hz1, mul_nonneg (show 0 ≤ 2 - Real.sqrt 3 by nlinarith [hr, hr0])
      (mul_nonneg hz0 (show 0 ≤ 1 - 2 * z by linarith))]
  have hF : (Real.sqrt 3 - 1) * (u + v) / 2 ≤ g * (u + v) / Real.sqrt 3 - (d - g) / 2 := by
    have hz_le : z ≤ u + v := abs_le.mpr ⟨by linarith, by linarith⟩
    have hg_lb : Real.sqrt 3 / 2 ≤ g := hg_ge3.trans hg_ge1
    have hterm1 : (u + v) / 2 ≤ g * (u + v) / Real.sqrt 3 := by
      rw [div_le_div_iff₀ (by norm_num) hr0]
      nlinarith [hg_lb, hu0, hv0, hr0]
    have hterm2 : (d - g) / 2 ≤ (2 - Real.sqrt 3) * (u + v) / 2 := by
      have := hdg_le.trans hw_le
      nlinarith [hr, hr0, hz_le]
    nlinarith [hterm1, hterm2]
  exact ⟨hg_ge1, hg_ge3, hdg_le, hw_le, hF⟩

/-- Section 2.1 reflection rhombus surplus bound: `E₀ = 2(E - 1 + δ) < 2` whenever `E + δ < 2`. -/
lemma rhombus_surplus_lt_two {E δ : ℝ} (h : E + δ < 2) :
    2 * (E - 1 + δ) < 2 := by linarith

/-- Lemma 2.6 lower-circle empty-disk criterion: if `A = (a0, u)`, `B = (b0, v)` form a link of
length `d ∈ [1, √3)` with `0 ≤ u, v < 1/2`, `a0 < b0`, and `O` is the lower center of a unit
circle through `A` and `B`, then any unit-separated point `P = (px, py)` with `py ≥ 0` and
`px ≥ b0` satisfies `|P - O|² > 1`. -/
lemma empty_lower_unit_disk_right {bx by_ ox oy px py : ℝ}
    (hby0 : 0 ≤ by_) (hby1 : by_ < 1 / 2)
    (hOB : (ox - bx) ^ 2 + (oy - by_) ^ 2 = 1)
    (hox_lt : ox < bx) (hoy_lt : oy < by_)
    (hpx : bx ≤ px) (hpy : 0 ≤ py)
    (hPB : 1 ≤ (px - bx) ^ 2 + (py - by_) ^ 2) :
    1 < (px - ox) ^ 2 + (py - oy) ^ 2 := by
  have hdot_x : (px - bx) * (ox - bx) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hdy : oy - by_ > -1 := by nlinarith [hOB, hox_lt, hoy_lt]
  have hdot_y : (py - by_) * (oy - by_) < 1 / 2 := by
    have h1 : (py - by_) * (oy - by_) ≤ (-by_) * (oy - by_) :=
      mul_le_mul_of_nonpos_right (by linarith) (by linarith)
    nlinarith [hby0, hby1, hdy, hoy_lt]
  nlinarith [hPB, hOB, hdot_x, hdot_y]

/-- Eq. (3.1): Heron's area identity `16 A² = 4yz - (y + z - x)²` in squared side lengths. -/
lemma heron_area_sq {s1 s2 s3 sinA cosA : ℝ}
    (htrig : sinA ^ 2 + cosA ^ 2 = 1)
    (hcos : s1 ^ 2 = s2 ^ 2 + s3 ^ 2 - 2 * s2 * s3 * cosA) :
    16 * (s2 * s3 * sinA / 2) ^ 2 =
      4 * s2 ^ 2 * s3 ^ 2 - (s2 ^ 2 + s3 ^ 2 - s1 ^ 2) ^ 2 := by
  have h1 : s2 ^ 2 + s3 ^ 2 - s1 ^ 2 = 2 * s2 * s3 * cosA := by linarith
  rw [h1]
  linear_combination 4 * s2 ^ 2 * s3 ^ 2 * htrig

/-- Boundary edge loss bound from Lemma 3.1 / Eq. (9.1):
for every `l ≥ 1`, `15 min(l² - 1, 1) + 45 min(1, max(0, l² - 2)) ≤ 100 (l - 1)`. -/
lemma boundary_loss_bound {l : ℝ} (hl : 1 ≤ l) :
    15 * min (l ^ 2 - 1) 1 + 45 * min 1 (max 0 (l ^ 2 - 2)) ≤ 100 * (l - 1) := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases h1 : l ^ 2 ≤ 2
  · have hmax : max 0 (l ^ 2 - 2) = 0 := max_eq_left (by linarith)
    rw [hmax, min_eq_right (by norm_num : (0 : ℝ) ≤ 1), min_eq_left (by linarith : l ^ 2 - 1 ≤ 1)]
    have hl2 : l ≤ 2 := by nlinarith
    nlinarith [hl, hl2]
  · push Not at h1
    rw [min_eq_right (by linarith : (1 : ℝ) ≤ l ^ 2 - 1),
        max_eq_right (by linarith : (0 : ℝ) ≤ l ^ 2 - 2)]
    by_cases h2 : l ^ 2 ≤ 3
    · rw [min_eq_right (by linarith : l ^ 2 - 2 ≤ 1)]
      have hl_hi : l ≤ 7 / 4 := by nlinarith [h2]
      nlinarith [hl, hl_hi, sq_nonneg (l - 10 / 9)]
    · push Not at h2
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ l ^ 2 - 2)]
      have : (8 / 5 : ℝ) ≤ l := by nlinarith [h2]
      linarith

/-- Wall-drop bound (Lemma 3.1): `60 * (12 / 5) ≤ 100 * 2 * (√3 - 1)`. -/
lemma wall_drop_bound : 60 * (12 / 5 : ℝ) ≤ 100 * (2 * (Real.sqrt 3 - 1)) := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [hr, hr0]

/-- Fan leftover coefficient bound (Proposition 9.3 / Appendix A): `220√3 - 380 > 1`. -/
lemma fan_coeff_gt_one : 1 < 200 * (Real.sqrt 3 - 1) - 140 - 20 * (2 - Real.sqrt 3) := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [hr, hr0]

end Helpers

/-- Main reduction theorem: `H1` (`k = 3`), `H2` (Oler's theorem for `k ≥ 4`), and
`H3` (Zeng's core impossibility for corner-occupied packings with `δ ∈ (0, 1/4)`) imply
`OMA.R_wp_erdos_oler_conjecture_R1.H3`. -/
theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  intro h1 h2 h3 k hk a ha hp
  rcases eq_or_lt_of_le hk with rfl | hk4
  · -- k = 3: five unit circles
    have := h1 a ha (by simpa using hp)
    norm_num
    linarith
  · -- k ≥ 4: apply Davis corner occupation (Theorem 2.3) + Oler surplus bound + H3
    by_contra hlt
    push Not at hlt
    have hm_pos : 0 < k * (k + 1) / 2 - 1 := by
      have h20 : 20 ≤ k * (k + 1) := by nlinarith
      omega
    have hm_ge2 : 2 ≤ k * (k + 1) / 2 - 1 := by
      have h20 : 20 ≤ k * (k + 1) := by nlinarith
      omega
    have ha_ge : 2 + 2 * Real.sqrt 3 ≤ a :=
      two_circles_side ha (OMA.R_wp_erdos_oler_conjecture_R1.packs_mono hm_ge2 hp)
    have h2r : 2 * Real.sqrt 3 ≤ a := by linarith
    set ℓ := a / 2 - Real.sqrt 3
    have hℓ0 : 0 ≤ ℓ := by simp only [ℓ]; linarith
    have hℓlt : ℓ < (k : ℝ) - 1 := by simp only [ℓ]; linarith
    have hE_ge : 0 ≤ ℓ ^ 2 + 3 * ℓ + 2 - 2 * ((k * (k + 1) / 2 - 1 : ℕ) : ℝ) := by
      have h' := h2 (k * (k + 1) / 2 - 1) hm_pos a h2r hp
      dsimp only at h'
      simp only [ℓ]
      linarith
    obtain ⟨hδpos, hδlt, _, _⟩ := surplus_delta_bound_of_nonneg hk4 hℓ0 hℓlt hE_ge
    have hno_succ : ¬ Packs (k * (k + 1) / 2 - 1 + 1) a := by
      intro hps
      have hfull := h2 (k * (k + 1) / 2) (by omega) a h2r (by
        have heq : k * (k + 1) / 2 - 1 + 1 = k * (k + 1) / 2 := by omega
        rwa [← heq])
      dsimp only at hfull
      have hdvd : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      have hcast : 2 * ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk4
      nlinarith [hfull, hcast, hℓ0, hℓlt, hkr]
    exact h3 k hk4 a ha hδpos hδlt (corner_occupation hm_pos ha_ge hno_succ hp)

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
