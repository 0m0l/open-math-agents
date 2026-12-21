import OMAReductions.R_wp_erdos_oler_conjecture_R1
import Mathlib

/-!
# Erdős–Oler, one vacancy

The five-circle base case follows from the four-region pigeonhole argument.
The nine-circle case follows by pairing ordered barycentric sectors.
For larger triangles enlarge a putative counterexample to a prescribed
reciprocal deficit, use the full triangular number bound to obtain saturation,
then occupy all three corners by the Davis argument. The last hypothesis
requires only a saturated array maximizing outward spread in the following
first-order sense. Pin the three corners and impose linear inequalities
on velocities at active walls and unit contacts. Every nonzero feasible
velocity must strictly decrease the sum of squared centroid distances
to first order. Indeed each velocity allows a short straight step and
the quadratic remainder is strictly positive. This also rules out
any nonzero velocity preserving all active constraints to first order,
by testing both signs.
See Wang, Yue and Zeng, arXiv:2612.21789v1, Section 2.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

open OMA.S_wp_erdos_oler_conjecture

/-- The lower bound for full triangular numbers, restricted to k ≥ 5. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ a : ℝ, 0 ≤ a → Packs (k*(k+1)/2) a →
    2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3 ≤ a

/-- It suffices to exclude the normalized configuration for an unbounded
set of integer denominators at each k. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    let L := (k : ℝ) - 1 - 1 / n
    ¬ ∃ x y : Fin (k*(k+1)/2-1) → ℝ,
      (∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3 * x i ∧ y i ≤ Real.sqrt 3 * (L - x i)) ∧
      (∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2) ∧
      (∀ u v : ℝ, 0 ≤ v → v ≤ Real.sqrt 3 * u → v ≤ Real.sqrt 3 * (L-u) →
        ∃ i, (u - x i)^2 + (v - y i)^2 < 1) ∧
      (∃ p q r, x p = 0 ∧ y p = 0 ∧ x q = L ∧ y q = 0 ∧
        x r = L/2 ∧ y r = Real.sqrt 3 * L/2 ∧
        ∀ a b : Fin (k*(k+1)/2-1) → ℝ,
          (∀ i, i = p ∨ i = q ∨ i = r → a i = 0 ∧ b i = 0) →
          (∀ i, y i = 0 → 0 ≤ b i) →
          (∀ i, y i = Real.sqrt 3 * x i → b i ≤ Real.sqrt 3 * a i) →
          (∀ i, y i = Real.sqrt 3 * (L-x i) → b i ≤ -(Real.sqrt 3) * a i) →
          (∀ i j, i ≠ j → (x i-x j)^2+(y i-y j)^2 = 1 →
            0 ≤ (x i-x j)*(a i-a j) + (y i-y j)*(b i-b j)) →
          (∃ i, 0 < (a i)^2+(b i)^2) →
          (∑ i, ((x i-L/2)*a i+(y i-Real.sqrt 3*L/6)*b i)) < 0)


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
lemma corner_occupation {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 2 + 2 * Real.sqrt 3 ≤ a)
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

lemma five_wall_pigeonhole (x y z : Fin 5 → ℝ) (r : ℝ)
    (h : ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + y i + z i < 2*r) :
    ∃ i j, i ≠ j ∧ |x i - x j| < r ∧ |y i - y j| < r ∧ |z i - z j| < r := by
  let region (i : Fin 5) : Fin 4 :=
    if r ≤ x i then 0 else if r ≤ y i then 1 else if r ≤ z i then 2 else 3
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt region (by simp)
  refine ⟨i,j,hij,?_⟩
  obtain ⟨a,b,c,d⟩ := h i
  obtain ⟨e,f,g,k⟩ := h j
  simp only [region] at he
  simp only [abs_lt]
  split_ifs at he <;> try contradiction
  all_goals repeat' constructor
  all_goals linarith


/-- For three differences summing to zero, some pair has the same sign,
so the remaining square bounds the sum of those two squares. -/
lemma five_wall_squares {x y z r : ℝ} (hs : x+y+z = 0)
    (hx : |x| < r) (hy : |y| < r) (hz : |z| < r) :
    x^2 + y^2 + z^2 < 2*r^2 := by
  have hpair : 0 ≤ x*y ∨ 0 ≤ y*z ∨ 0 ≤ z*x := by
    rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b <;>
      rcases le_total 0 z with c|c <;>
      first | exact .inl (mul_nonneg a b)
            | exact .inl (mul_nonneg_of_nonpos_of_nonpos a b)
            | exact .inr (.inl (mul_nonneg b c))
            | exact .inr (.inl (mul_nonneg_of_nonpos_of_nonpos b c))
            | exact .inr (.inr (mul_nonneg c a))
            | exact .inr (.inr (mul_nonneg_of_nonpos_of_nonpos c a))
  rcases hpair with h|h|h
  · rw [show z = -(x+y) by linarith] at hz ⊢
    nlinarith only [h, sq_lt_sq.mpr (hz.trans_le (le_abs_self _))]
  · rw [show x = -(y+z) by linarith] at hx ⊢
    nlinarith only [h, sq_lt_sq.mpr (hx.trans_le (le_abs_self _))]
  · rw [show y = -(z+x) by linarith] at hy ⊢
    nlinarith only [h, sq_lt_sq.mpr (hy.trans_le (le_abs_self _))]


/-- The five-circle base case of the corner-occupied reduction. -/
lemma five_circles : ∀ a : ℝ, 0 ≤ a → Packs 5 a → 4 + 2 * Real.sqrt 3 ≤ a := by
  intro a ha hp
  obtain ⟨c,hdisk,hsep⟩ := hp
  have htwo : Packs 2 a := by
    let f : Fin 2 → Fin 5 := Fin.castLE (by decide)
    exact ⟨c ∘ f, fun i => hdisk (f i), fun i j hij =>
      hsep (f i) (f j) (fun he => hij (Fin.ext (congrArg (fun t : Fin 5 => t.val) he)))⟩
  have hap : 0 < a := by linarith [two_circles_side ha htwo, Real.sqrt_nonneg 3]
  by_contra! hlt
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hrp : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  let x (i : Fin 5) := c i 1 - 1
  let y (i : Fin 5) := (r*c i 0 - c i 1 - 2)/2
  let z (i : Fin 5) := (r*a - r*c i 0 - c i 1 - 2)/2
  have hw (i : Fin 5) : 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + y i + z i < 2*r := by
    obtain ⟨u,v,w⟩ := (closedBall_subset_eqTriangle_iff hap).mp (hdisk i)
    change a < 4 + 2*r at hlt
    change c i 1 + 2 ≤ r*c i 0 at v
    change c i 1 + r*c i 0 + 2 ≤ r*a at w
    dsimp only [x,y,z]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    nlinarith only [mul_lt_mul_of_pos_left hlt hrp, hr]
  obtain ⟨i,j,hij,hx,hy,hz⟩ := five_wall_pigeonhole x y z r hw
  have hsmall := five_wall_squares (by dsimp only [x,y,z]; ring) hx hy hz
  have he : (x i-x j)^2 + (y i-y j)^2 + (z i-z j)^2 = 3/2 * dist (c i) (c j)^2 := by
    rw [plane_dist_sq]
    dsimp only [x,y,z]
    linear_combination (c i 0 - c j 0)^2 / 2 * hr
  nlinarith only [he, hsmall, hr, hsep i j hij]



lemma hex_norm_lt {a b c : ℝ} (hs : a+b+c=0) (ha : |a|<1) (hb : |b|<1)
    (hc : |c|<1) : a^2+b^2+c^2 < 2 := by
  have sq (x : ℝ) (hx : |x| < 1) : x^2 < 1 := by
    obtain ⟨_,_⟩ := abs_lt.mp hx
    nlinarith
  have hab := sq a ha
  have hbb := sq b hb
  have hcb := sq c hc
  have hc' : c = -(a+b) := by linarith
  rw [hc'] at hcb ⊢
  by_cases h : 0 ≤ a*b
  · nlinarith
  by_cases h' : 0 ≤ a*(-(a+b))
  · nlinarith
  nlinarith

/-- Three corner caps and six ordered sectors each contain at most one
site. In a full partition, pairing the six sectors at common corners
bounds the sum of the middle coordinates below by six, while pairing
them across common sides bounds it strictly above by six. -/
lemma nine_bary (A B C : Fin 9 → ℝ) {L : ℝ} (hL : L < 3)
    (valid : ∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ 0 ≤ C i ∧ A i + B i + C i = L)
    (sep : ∀ i j, i ≠ j → 1 ≤ |A i-A j| ∨ 1 ≤ |B i-B j| ∨ 1 ≤ |C i-C j|) :
    False := by
  let R (a b c : ℝ) := a ≤ L-1 ∧ b ≤ a ∧ c ≤ b
  let F (i : Fin 9) : Fin 9 → Prop :=
    ![L-1 < A i,L-1 < B i,L-1 < C i,
      R (A i) (B i) (C i), R (A i) (C i) (B i),
      R (B i) (C i) (A i), R (B i) (A i) (C i),
      R (C i) (A i) (B i), R (C i) (B i) (A i)]
  have cover (i) : ∃ j, F i j := by
    by_cases ha : L-1 < A i
    · exact ⟨0,ha⟩
    by_cases hb : L-1 < B i
    · exact ⟨1,hb⟩
    by_cases hc : L-1 < C i
    · exact ⟨2,hc⟩
    push Not at ha hb hc
    rcases le_total (A i) (B i) with h|h
    · rcases le_total (B i) (C i) with g|g
      · exact ⟨8,hc,g,h⟩
      rcases le_total (A i) (C i) with f|f
      · exact ⟨5,hb,g,f⟩
      · exact ⟨6,hb,h,f⟩
    · rcases le_total (A i) (C i) with g|g
      · exact ⟨7,hc,g,h⟩
      rcases le_total (B i) (C i) with f|f
      · exact ⟨4,ha,g,f⟩
      · exact ⟨3,ha,h,f⟩
  choose p hp using cover
  have hi : Function.Injective p := by
    intro i j e
    by_contra hj
    have h := hp i
    rw [e] at h
    have g := hp j
    obtain ⟨a,b,c,d⟩ := valid i
    obtain ⟨a',b',c',d'⟩ := valid j
    have hs := sep i j hj
    simp only [le_abs] at hs
    generalize p j = l at h g
    fin_cases l <;> simp [F,R] at h g <;> grind
  have hs := Finite.surjective_of_injective hi
  choose q hq using hs
  have key (l) : F (q l) l := by
    have h := hp (q l)
    rw [hq] at h
    exact h
  have dist (i j : Fin 9) (ne : i ≠ j) :
      1 ≤ |A (q i)-A (q j)| ∨ 1 ≤ |B (q i)-B (q j)| ∨ 1 ≤ |C (q i)-C (q j)| :=
    sep _ _ (fun e => ne ((hq i).symm.trans ((congrArg p e).trans (hq j))))
  have h34 : 2 ≤ B (q 3) + C (q 4) := by
    have hi' := key 3
    have hj' := key 4
    have vi := valid (q 3)
    have vj := valid (q 4)
    have h := dist 3 4 (by decide)
    simp [F,R,le_abs] at hi' hj' h
    grind
  have h56 : 2 ≤ C (q 5) + A (q 6) := by
    have hi' := key 5
    have hj' := key 6
    have vi := valid (q 5)
    have vj := valid (q 6)
    have h := dist 5 6 (by decide)
    simp [F,R,le_abs] at hi' hj' h
    grind
  have h78 : 2 ≤ A (q 7) + B (q 8) := by
    have hi' := key 7
    have hj' := key 8
    have vi := valid (q 7)
    have vj := valid (q 8)
    have h := dist 7 8 (by decide)
    simp [F,R,le_abs] at hi' hj' h
    grind
  have h36 : B (q 3) + A (q 6) < 2 := by
    have hi' := key 3
    have hj' := key 6
    have vi := valid (q 3)
    have vj := valid (q 6)
    have h := dist 3 6 (by decide)
    simp [F,R,le_abs] at hi' hj' h
    grind
  have h58 : C (q 5) + B (q 8) < 2 := by
    have hi' := key 5
    have hj' := key 8
    have vi := valid (q 5)
    have vj := valid (q 8)
    have h := dist 5 8 (by decide)
    simp [F,R,le_abs] at hi' hj' h
    grind
  have h74 : A (q 7) + C (q 4) < 2 := by
    have hi' := key 7
    have hj' := key 4
    have vi := valid (q 7)
    have vj := valid (q 4)
    have h := dist 7 4 (by decide)
    simp [F,R,le_abs] at hi' hj' h
    grind
  linarith only [h34,h56,h78,h36,h58,h74]

lemma nine_bound {L : ℝ} (x y : Fin 9 → ℝ)
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3 * x i ∧ y i ≤ Real.sqrt 3 * (L - x i))
    (sep : ∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2) : 3 ≤ L := by
  by_contra! hL
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  apply nine_bary (fun i => L-x i-r*y i/3) (fun i => x i-r*y i/3)
    (fun i => 2*r*y i/3) hL
  · intro i
    obtain ⟨h,hx,hl⟩ := inside i
    change y i ≤ r*x i at hx
    change y i ≤ r*(L-x i) at hl
    refine ⟨?_,?_,by positivity,by ring⟩
    · linarith only [mul_le_mul_of_nonneg_left hl hr0,
        congrArg (fun z : ℝ => z*(L-x i)) hr]
    · linarith only [mul_le_mul_of_nonneg_left hx hr0,
        congrArg (fun z : ℝ => z*x i) hr]
  · intro i j hij
    by_contra! h
    obtain ⟨ha,hb,hc⟩ := h
    have H := hex_norm_lt (by ring) ha hb hc
    linarith only [H,sep i j hij,congrArg (fun z : ℝ => z*(y i-y j)^2) hr]
lemma nine_circles (a : ℝ) (ha : 0 ≤ a) (hp : Packs 9 a) : 6 + 2 * Real.sqrt 3 ≤ a := by
  obtain ⟨c,hdisk,hsep⟩ := hp
  have htwo : Packs 2 a := by
    let f : Fin 2 → Fin 9 := Fin.castLE (by decide)
    exact ⟨c ∘ f, fun i => hdisk (f i), fun i j hij =>
      hsep (f i) (f j) (fun he => hij (Fin.ext (congrArg (fun t : Fin 9 => t.val) he)))⟩
  have hap : 0 < a := by linarith [two_circles_side ha htwo, Real.sqrt_nonneg 3]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have bound : 3 ≤ a/2-Real.sqrt 3 := by
    apply nine_bound (fun i => (c i 0 - Real.sqrt 3)/2) (fun i => (c i 1 - 1)/2)
    · intro i
      obtain ⟨u,v,w⟩ := (closedBall_subset_eqTriangle_iff hap).mp (hdisk i)
      exact ⟨by linarith, by nlinarith only [v,hs], by nlinarith only [w,hs]⟩
    · intro i j hij
      nlinarith only [hsep i j hij, plane_dist_sq (c i) (c j)]
  linarith

open Filter Topology


set_option maxHeartbeats 900000 in
lemma peak {m : ℕ} {L : ℝ} {x y : Fin m → ℝ}
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3 * x i ∧ y i ≤ Real.sqrt 3 * (L - x i))
    (sep : ∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2)
    (p q r : Fin m) :
    ∃ X Y : Fin m → ℝ,
      (∀ i, 0 ≤ Y i ∧ Y i ≤ Real.sqrt 3 * X i ∧ Y i ≤ Real.sqrt 3 * (L - X i)) ∧
      (∀ i j, i ≠ j → 1 ≤ (X i - X j)^2 + (Y i - Y j)^2) ∧
      (∀ i, i = p ∨ i = q ∨ i = r → X i = x i ∧ Y i = y i) ∧
      (∀ U V : Fin m → ℝ, ((∀ i, 0 ≤ V i ∧ V i ≤ Real.sqrt 3 * U i ∧ V i ≤ Real.sqrt 3 * (L - U i)) ∧
      (∀ i j, i ≠ j → 1 ≤ (U i - U j)^2 + (V i - V j)^2) ∧
      (∀ i, i = p ∨ i = q ∨ i = r → U i = x i ∧ V i = y i)) →
        (∑ i, ((U i-L/2)^2+(V i-Real.sqrt 3*L/6)^2)) ≤ (∑ i, ((X i-L/2)^2+(Y i-Real.sqrt 3*L/6)^2))) := by
  let S := {z : (Fin m → ℝ) × (Fin m → ℝ) |
      (∀ i, 0 ≤ z.2 i ∧ z.2 i ≤ Real.sqrt 3 * z.1 i ∧ z.2 i ≤ Real.sqrt 3 * (L - z.1 i)) ∧
      (∀ i j, i ≠ j → 1 ≤ (z.1 i - z.1 j)^2 + (z.2 i - z.2 j)^2) ∧
      (∀ i, i = p ∨ i = q ∨ i = r → z.1 i = x i ∧ z.2 i = y i)}
  let F := fun z : (Fin m → ℝ) × (Fin m → ℝ) => (∑ i, ((z.1 i-L/2)^2+(z.2 i-Real.sqrt 3*L/6)^2))
  have hc : IsClosed S := by
    unfold S
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) (IsClosed.inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
      (isClosed_iInter fun i => isClosed_iInter fun _ => ?_))
    · exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have hs : IsCompact S := by
    refine (isCompact_Icc (a := (0, 0)) (b := ((fun _ => L), (fun _ => Real.sqrt 3*L)))).of_isClosed_subset hc ?_
    intro z hz
    have hp : 0 < Real.sqrt 3 := by positivity
    have bx (i) : 0 ≤ z.1 i ∧ z.1 i ≤ L := by
      obtain ⟨h,hl,hr⟩ := hz.1 i
      exact ⟨nonneg_of_mul_nonneg_right (h.trans hl) hp, sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.trans hr) hp)⟩
    exact ⟨⟨fun i => (bx i).1, fun i => (hz.1 i).1⟩, fun i => (bx i).2,
      fun i => (hz.1 i).2.1.trans (mul_le_mul_of_nonneg_left (bx i).2 hp.le)⟩
  obtain ⟨z,hz,hm⟩ := hs.exists_isMaxOn (f := F)
    ⟨(x,y),inside,sep,fun _ _ => ⟨rfl,rfl⟩⟩ (by unfold F; apply Continuous.continuousOn; apply continuous_finsetSum; intro i _; fun_prop)
  exact ⟨z.1,z.2,hz.1,hz.2.1,hz.2.2,fun U V hw => hm (a := (U,V)) hw⟩


lemma move_all {m : ℕ} {L : ℝ} {x y : Fin m → ℝ}
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3 * x i ∧ y i ≤ Real.sqrt 3 * (L - x i))
    (sep : ∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2)
    (a b : Fin m → ℝ)
    (hbase : ∀ i, y i = 0 → 0 ≤ b i)
    (hleft : ∀ i, y i = Real.sqrt 3 * x i → b i ≤ Real.sqrt 3 * a i)
    (hright : ∀ i, y i = Real.sqrt 3 * (L - x i) → b i ≤ -(Real.sqrt 3) * a i)
    (hcontact : ∀ i j, i ≠ j → (x i - x j)^2 + (y i - y j)^2 = 1 →
      0 ≤ (x i - x j)*(a i-a j) + (y i - y j)*(b i-b j)) :
    ∃ t : ℝ, 0 < t ∧
      let X := fun i => x i + t*a i
      let Y := fun i => y i + t*b i
      (∀ j, 0 ≤ Y j ∧ Y j ≤ Real.sqrt 3 * X j ∧ Y j ≤ Real.sqrt 3 * (L - X j)) ∧
      (∀ j k, j ≠ k → 1 ≤ (X j - X k)^2 + (Y j - Y k)^2) := by
  have slack (c d : ℝ) (hc : 0 ≤ c) (hd : c = 0 → 0 ≤ d) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ c + t*d := by
    rcases hc.eq_or_lt with he|he
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_nonneg hc (mul_nonneg (le_of_lt ht) (hd he.symm))
    · have h : ContinuousAt (fun t : ℝ => c + t*d) 0 := by fun_prop
      have hp : 0 < c + 0*d := by simpa using he
      exact (h.continuousWithinAt.eventually (lt_mem_nhds hp)).mono fun _ ht => le_of_lt ht
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ y i + t*b i ∧
      y i + t*b i ≤ Real.sqrt 3 * (x i + t*a i) ∧
      y i + t*b i ≤ Real.sqrt 3 * (L - (x i + t*a i)) := by
    apply eventually_all.mpr
    intro i
    have hb := slack (y i) (b i) (inside i).1 (hbase i)
    have hl := slack (Real.sqrt 3 * x i - y i) (Real.sqrt 3*a i - b i)
      (sub_nonneg.mpr (inside i).2.1) fun h => sub_nonneg.mpr (hleft i (sub_eq_zero.mp h).symm)
    have hr := slack (Real.sqrt 3 * (L-x i) - y i) (-Real.sqrt 3*a i - b i)
      (sub_nonneg.mpr (inside i).2.2) fun h => sub_nonneg.mpr (hright i (sub_eq_zero.mp h).symm)
    filter_upwards [hb,hl,hr] with t h1 h2 h3
    exact ⟨h1,by linarith only [h2],by linarith only [h3]⟩
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j →
      1 ≤ (x i + t*a i - (x j + t*a j))^2 + (y i + t*b i - (y j + t*b j))^2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hs := slack ((x i-x j)^2 + (y i-y j)^2 - 1)
      (2*((x i-x j)*(a i-a j) + (y i-y j)*(b i-b j))) (sub_nonneg.mpr (sep i j hij))
      fun h => mul_nonneg (by norm_num) (hcontact i j hij (sub_eq_zero.mp h))
    filter_upwards [hs] with t ht
    intro _
    linarith only [ht,sq_nonneg (t*(a i-a j)),sq_nonneg (t*(b i-b j))]
  exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and (hw.and he)).exists



lemma energy_increase {m : ℕ} {L : ℝ} {x y a b : Fin m → ℝ} {t : ℝ}
    (ht : 0 < t) (hn : ∃ i, 0 < (a i)^2 + (b i)^2)
    (hd : 0 ≤ ∑ i, ((x i-L/2)*a i + (y i-Real.sqrt 3*L/6)*b i)) :
    ∑ i, ((x i-L/2)^2 + (y i-Real.sqrt 3*L/6)^2) <
      ∑ i, ((x i+t*a i-L/2)^2 + (y i+t*b i-Real.sqrt 3*L/6)^2) := by
  obtain ⟨k,hk⟩ := hn
  have hq : 0 < ∑ i, ((a i)^2 + (b i)^2) :=
    Finset.sum_pos' (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨k, Finset.mem_univ _, hk⟩
  have e (i : Fin m) :
      (x i+t*a i-L/2)^2 + (y i+t*b i-Real.sqrt 3*L/6)^2 =
      ((x i-L/2)^2 + (y i-Real.sqrt 3*L/6)^2) +
      (2*t*((x i-L/2)*a i + (y i-Real.sqrt 3*L/6)*b i) + t^2*((a i)^2+(b i)^2)) := by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib (g := fun i =>
    2*t*((x i-L/2)*a i + (y i-Real.sqrt 3*L/6)*b i) + t^2*((a i)^2+(b i)^2)),
    Finset.sum_add_distrib (f := fun i => 2*t*((x i-L/2)*a i + (y i-Real.sqrt 3*L/6)*b i)),
    ← Finset.mul_sum,← Finset.mul_sum]
  exact lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos
    (mul_nonneg (by positivity) hd) (mul_pos (by positivity) hq))


lemma normalized_sat (full : H1) {k : ℕ} (hk : 5 ≤ k) {L : ℝ} (hL : 0 < L)
    (hlt : L < (k:ℝ)-1) (x y : Fin (k*(k+1)/2-1) → ℝ)
    (inside : ∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3 * x i ∧ y i ≤ Real.sqrt 3 * (L - x i))
    (sep : ∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2) :
    ∀ u v : ℝ, 0 ≤ v → v ≤ Real.sqrt 3 * u → v ≤ Real.sqrt 3 * (L-u) →
      ∃ i, (u - x i)^2 + (v - y i)^2 < 1 := by
  let b := 2 * L + 2 * Real.sqrt 3
  have hb : 0 < b := by unfold b; positivity
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let p (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[2*u + Real.sqrt 3, 2*v + 1]
  have disk (u v : ℝ) (hu : 0 ≤ v) (hv : v ≤ Real.sqrt 3 * u)
      (hw : v ≤ Real.sqrt 3 * (L-u)) : Metric.closedBall (p u v) 1 ⊆ eqTriangle b := by
    apply (closedBall_subset_eqTriangle_iff hb).mpr
    change 1 ≤ 2*v+1 ∧ 2*v+1+2 ≤ Real.sqrt 3 * (2*u+Real.sqrt 3) ∧
      2*v+1 + Real.sqrt 3 * (2*u+Real.sqrt 3) + 2 ≤ Real.sqrt 3 * (2*L + 2*Real.sqrt 3)
    exact ⟨by linarith, by nlinarith only [hv,hs], by nlinarith only [hw,hs]⟩
  have metric (u v w z : ℝ) :
      dist (p u v) (p w z)^2 = 4*((u-w)^2+(v-z)^2) := by
    rw [plane_dist_sq]
    change (2*u+Real.sqrt 3-(2*w+Real.sqrt 3))^2 + (2*v+1-(2*z+1))^2 = _
    ring
  have no : ¬ Packs (k*(k+1)/2-1+1) b := by
    have : 20 ≤ k*(k+1) := by nlinarith
    rw [show k*(k+1)/2-1+1=k*(k+1)/2 by omega]
    intro hp
    have := full k hk b hb.le hp
    unfold b at this
    linarith
  intro u v hu hv hw
  have sat := saturated_of_not_packs_succ no (fun i => p (x i) (y i))
    (fun i => disk _ _ (inside i).1 (inside i).2.1 (inside i).2.2)
    (fun i j h => by
      nlinarith only [metric (x i) (y i) (x j) (y j),sep i j h,
        dist_nonneg (x := p (x i) (y i)) (y := p (x j) (y j))])
  obtain ⟨i,hi⟩ := sat _ (disk u v hu hv hw)
  exact ⟨i,by nlinarith only [hi,metric u v (x i) (y i),
    dist_nonneg (x := p u v) (y := p (x i) (y i))]⟩


set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  intro full exclude k hk a ha hp
  rcases eq_or_lt_of_le hk with rfl | hk4
  · have := five_circles a ha (by simpa using hp)
    norm_num
    linarith
  by_cases hk' : k = 4
  · subst k
    have := nine_circles a ha (by simpa using hp)
    norm_num
    linarith
  replace hk4 : 5 ≤ k := by omega
  by_contra! hlt
  let t := 2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3
  have hgap : 0 < t - a := sub_pos.mpr hlt
  obtain ⟨B,hB⟩ := exists_nat_gt (2 / (t-a))
  obtain ⟨n,hn,hno⟩ := exclude k hk4 (max B 4)
  have hn4 : (4 : ℝ) < n := by exact_mod_cast (show 4 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnr : (B : ℝ) < n := by exact_mod_cast (show B < n by omega)
  have hn' := (div_lt_iff₀ hgap).mp (hB.trans hnr)
  have hδ : 2 / (n : ℝ) < t-a := (div_lt_iff₀ hn0).mpr (by linarith)
  let b := t - 2 / n
  have hab : a < b := by unfold b; linarith
  have hb : 0 < b := ha.trans_lt hab
  have hkr : (5 : ℝ) ≤ k := by exact_mod_cast hk4
  have hside : 2 + 2 * Real.sqrt 3 ≤ b := by
    have h : 2 / (n : ℝ) < 1 := (div_lt_iff₀ hn0).mpr (by linarith)
    unfold b t
    linarith
  have hm : 0 < k*(k+1)/2 - 1 := by
    have : 20 ≤ k*(k+1) := by nlinarith
    omega
  have hpack : Packs (k*(k+1)/2-1) b := by
    obtain ⟨c,hc,hs⟩ := hp
    refine ⟨c,fun i p h => ?_,hs⟩
    obtain ⟨h1,h2,h3⟩ := triangle_halfplanes ha (hc i h)
    exact halfplanes_mem_triangle hb h1 h2
      (h3.trans (mul_le_mul_of_nonneg_left hab.le (Real.sqrt_nonneg _)))
  have hno' : ¬ Packs (k*(k+1)/2-1+1) b := by
    rw [show k*(k+1)/2-1+1=k*(k+1)/2 by omega]
    intro f
    exact (sub_lt_self t (by positivity : (0:ℝ) < 2/n)).not_ge (full k hk4 b hb.le f)
  obtain ⟨c,hdisk,hsep,hsat,hl,hr,ht⟩ := corner_occupation hm hside hno' hpack
  dsimp only at hno
  rw [show (k:ℝ)-1-1/n = b/2-Real.sqrt 3 by unfold b t; ring] at hno
  let L := b/2-Real.sqrt 3
  have hL : 0 < L := by unfold L; linarith
  have huL : L < (k:ℝ)-1 := by
    unfold L b t
    linarith [show (0:ℝ) < 2/n by positivity]
  have he : ∃ x y : Fin (k*(k+1)/2-1) → ℝ,
      (∀ i, 0 ≤ y i ∧ y i ≤ Real.sqrt 3 * x i ∧ y i ≤ Real.sqrt 3 * (L - x i)) ∧
      (∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2) ∧
      (∃ i, x i = 0 ∧ y i = 0) ∧
      (∃ i, x i = L ∧ y i = 0) ∧
      (∃ i, x i = L/2 ∧ y i = Real.sqrt 3 * L/2) := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    unfold L
    refine ⟨fun i => (c i 0 - Real.sqrt 3)/2, fun i => (c i 1 - 1)/2,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨u,v,w⟩ := (closedBall_subset_eqTriangle_iff hb).mp (hdisk i)
      refine ⟨by linarith, by nlinarith only [v,hs], by nlinarith only [w,hs]⟩
    · intro i j hij
      nlinarith only [hsep i j hij, plane_dist_sq (c i) (c j)]
    · obtain ⟨i,hi⟩ := hl
      exact ⟨i, by dsimp only; rw [hi]; simp, by dsimp only; rw [hi]; simp⟩
    · obtain ⟨i,hi⟩ := hr
      refine ⟨i,?_, by dsimp only; rw [hi]; simp⟩
      dsimp only; rw [hi]
      change (b - Real.sqrt 3 - Real.sqrt 3)/2 = _
      ring
    · obtain ⟨i,hi⟩ := ht
      refine ⟨i,?_,?_⟩ <;> dsimp only <;> rw [hi]
      · change (b/2 - Real.sqrt 3)/2 = _
        rfl
      · change (b*Real.sqrt 3/2 - 2 - 1)/2 = _
        nlinarith only [hs]
  obtain ⟨x,y,hi,hsep',⟨p,hp₁,hp₂⟩,⟨q,hq₁,hq₂⟩,⟨r,hr₁,hr₂⟩⟩ := he
  obtain ⟨X,Y,hI,hS,hfix,hmax⟩ := peak hi hsep' p q r
  obtain ⟨ep,fp⟩ := hfix p (Or.inl rfl)
  obtain ⟨eq,fq⟩ := hfix q (Or.inr (Or.inl rfl))
  obtain ⟨er,fr⟩ := hfix r (Or.inr (Or.inr rfl))
  apply hno
  refine ⟨X,Y,hI,hS,normalized_sat full hk4 hL huL X Y hI hS,
    p,q,r,ep.trans hp₁,fp.trans hp₂,eq.trans hq₁,fq.trans hq₂,er.trans hr₁,fr.trans hr₂,?_⟩
  intro u v hpin hbase hleft hright hpair hnonzero
  by_contra! hder
  obtain ⟨s,hs,hU,hV⟩ := move_all hI hS u v hbase hleft hright hpair
  apply (energy_increase hs hnonzero hder).not_ge
  apply hmax (fun i => X i+s*u i) (fun i => Y i+s*v i)
  refine ⟨hU,hV,?_⟩
  intro i h
  obtain ⟨hu,hv⟩ := hpin i h
  simp only [hu,hv,mul_zero,add_zero]
  exact hfix i h

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

