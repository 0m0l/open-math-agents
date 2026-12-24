import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1 of step Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1` of the rim case: relaxed pop or closed equilateral rim

The rim case is split by the existence of a relaxed k-pop with k at most 8: some
diametral points are deleted and the interior is replaced by a larger strictly free set.
With a pop the open chain of the remaining diametral points carries no stress and can be
contracted (`H1`).

Without a pop (`H2`) the proof of `main` first establishes the structure of the rim and
hands it over as extra hypotheses (`rim_structure`, from Lemma E and leaf peeling of the
stress): the diameter is at least 2, the diametral points are exactly the extreme points of
the convex hull, every unit pair carries stress, every diametral point has a stressed
diametral partner, and the diametral points form one closed
counterclockwise convex polygon with unit sides whose sides are exactly the unit pairs.
The hypothesis on unit triangles is not needed any more.

On top of that `main` hands over the metric structure of the rim (`virial`, `rim_metric`):
the unit weights of the stress sum to `D ^ 2`, the diameter `D` of a rim with `m` vertices
satisfies `1 / (2 sin (π / 2m)) ≤ D ≤ 1 / sin (π / m)` (the lower bound is Reinhardt's
inequality; both come from the caliper walk over a half turn, `walk`), consecutive sides
turn by at least `arccos (1 - 1 / (2 D^2))`, and the diametral partners of a vertex are
consecutive vertices of the rim.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

-- ## Coordinates in the plane

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma inner_coord (x y : ℝ²) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

-- ## Lemma E: the algebraic core

/-- Normalised picture: `p = (0,0)`, `q = (1,0)`, partners `(P1,P2)`, `(Q1,Q2)` below the
line, a point `(x,y)` on or above it. Impossible. -/
lemma coreE_aux (D P1 P2 Q1 Q2 x y : ℝ) (hD : 2 ≤ D)
    (h1 : P1 ^ 2 + P2 ^ 2 = D ^ 2) (h2 : (Q1 - 1) ^ 2 + Q2 ^ 2 = D ^ 2)
    (hP1 : 1 / 2 ≤ P1) (hP1D : P1 ≤ D) (hQ1 : Q1 ≤ 1 / 2) (hQ1D : 1 - Q1 ≤ D)
    (hprod : D ^ 2 - 1 + 2 * Q1 - 2 * P1 * Q1 ≤ 2 * (P2 * Q2))
    (hP2 : P2 < 0) (hQ2 : Q2 < 0) (hy : 0 ≤ y)
    (r1 : 1 ≤ x ^ 2 + y ^ 2) (r2 : 1 ≤ (x - 1) ^ 2 + y ^ 2)
    (r3 : (x - P1) ^ 2 + (y - P2) ^ 2 ≤ D ^ 2) (r4 : (x - Q1) ^ 2 + (y - Q2) ^ 2 ≤ D ^ 2) :
    False := by
  have e1 : 2 * (y * (-P2)) + 1 ≤ 2 * (x * P1) := by nlinarith
  have e2 : 2 * (y * (-Q2)) + 1 ≤ 2 * ((1 - x) * (1 - Q1)) := by nlinarith
  have a0 : 0 ≤ y * (-P2) := mul_nonneg hy (by linarith)
  have g0 : 0 ≤ y * (-Q2) := mul_nonneg hy (by linarith)
  have hx0 : 0 < x := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (by linarith : (0 : ℝ) ≤ P1)]
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ 1 - Q1)]
  have hy2 : 3 / 4 ≤ y ^ 2 := by
    rcases le_total x (1 / 2) with h | h
    · nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) (sub_nonneg.mpr h)]
  have hxx : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hpq : 0 < P2 * Q2 := mul_pos_of_neg_of_neg hP2 hQ2
  have hprod2 : (y * (-P2)) * (y * (-Q2)) ≤ (x * P1) * ((1 - x) * (1 - Q1)) :=
    mul_le_mul (by linarith) (by linarith) g0 (by linarith)
  have hu : 0 < P1 * (1 - Q1) := mul_pos (by linarith) (by linarith)
  have k1 : 3 / 4 * (P2 * Q2) ≤ y ^ 2 * (P2 * Q2) := mul_le_mul_of_nonneg_right hy2 hpq.le
  have k2 : x * (1 - x) * (P1 * (1 - Q1)) ≤ 1 / 4 * (P1 * (1 - Q1)) :=
    mul_le_mul_of_nonneg_right hxx hu.le
  have k3 : 3 * (P2 * Q2) ≤ P1 * (1 - Q1) := by nlinarith
  have hDD : 0 ≤ (D - 2) * D := mul_nonneg (by linarith) (by linarith)
  rcases le_total 6 (4 * P1) with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Q1 - 1 / 2)
      (by linarith : (0 : ℝ) ≤ 4 * P1 - 6)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D - (1 - Q1))
      (by linarith : (0 : ℝ) ≤ 6 - 4 * P1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ P1 - 1 / 2) (by linarith : (0 : ℝ) ≤ 4 * D - 6)]

/-- Lemma E in the normalised picture: every admissible point lies strictly on the side of
the line `pq` where the partner of `p` lies. -/
lemma coreE (D P1 P2 Q1 Q2 x y : ℝ) (hD : 2 ≤ D)
    (h1 : P1 ^ 2 + P2 ^ 2 = D ^ 2) (h2 : (Q1 - 1) ^ 2 + Q2 ^ 2 = D ^ 2)
    (h3 : (P1 - 1) ^ 2 + P2 ^ 2 ≤ D ^ 2) (h4 : Q1 ^ 2 + Q2 ^ 2 ≤ D ^ 2)
    (h5 : (P1 - Q1) ^ 2 + (P2 - Q2) ^ 2 ≤ D ^ 2)
    (r1 : 1 ≤ x ^ 2 + y ^ 2) (r2 : 1 ≤ (x - 1) ^ 2 + y ^ 2)
    (r3 : (x - P1) ^ 2 + (y - P2) ^ 2 ≤ D ^ 2) (r4 : (x - Q1) ^ 2 + (y - Q2) ^ 2 ≤ D ^ 2) :
    0 < y * P2 := by
  have hP1 : 1 / 2 ≤ P1 := by nlinarith
  have hQ1 : Q1 ≤ 1 / 2 := by nlinarith
  have hP1D : P1 ≤ D := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg P2, mul_pos (by linarith : (0 : ℝ) < P1 - D)
      (by linarith : (0 : ℝ) < P1 + D)]
  have hQ1D : 1 - Q1 ≤ D := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg Q2, mul_pos (by linarith : (0 : ℝ) < 1 - Q1 - D)
      (by linarith : (0 : ℝ) < 1 - Q1 + D)]
  have hprod : D ^ 2 - 1 + 2 * Q1 - 2 * P1 * Q1 ≤ 2 * (P2 * Q2) := by nlinarith
  have hpq : 0 < P2 * Q2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - Q1) (by linarith : (0 : ℝ) ≤ P1 - 1 / 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ D - 2) (by linarith : (0 : ℝ) ≤ D)]
  by_contra hn
  push Not at hn
  rcases lt_trichotomy P2 0 with hP2 | hP2 | hP2
  · have hQ2 : Q2 < 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -P2) h]
    have hy : 0 ≤ y := by
      by_contra h
      push Not at h
      nlinarith [mul_pos_of_neg_of_neg h hP2]
    exact coreE_aux D P1 P2 Q1 Q2 x y hD h1 h2 hP1 hP1D hQ1 hQ1D hprod hP2 hQ2 hy r1 r2 r3 r4
  · rw [hP2] at hpq
    simp at hpq
  · have hQ2 : 0 < Q2 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg hP2.le (by linarith : (0 : ℝ) ≤ -Q2)]
    have hy : y ≤ 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_pos h hP2]
    exact coreE_aux D P1 (-P2) Q1 (-Q2) x (-y) hD (by linarith) (by linarith) hP1 hP1D hQ1 hQ1D
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)

-- ## Lemma E for point sets

/-- Same-side form of Lemma E: any two further points of `A` lie strictly on the same side
of the line through a unit pair of diametral points. -/
lemma side (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (p q : ℝ²) (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = 1)
    (hp' : ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²))
    (hq' : ∃ q' ∈ A, dist q q' = diam (A : Set ℝ²))
    (r r' : ℝ²) (hr : r ∈ A) (hr' : r' ∈ A)
    (hrp : r ≠ p) (hrq : r ≠ q) (hr'p : r' ≠ p) (hr'q : r' ≠ q) :
    0 < ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) *
        ((q 0 - p 0) * (r' 1 - p 1) - (q 1 - p 1) * (r' 0 - p 0)) := by
  obtain ⟨p', hp'A, hpp'⟩ := hp'
  obtain ⟨q', hq'A, hqq'⟩ := hq'
  have hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := fun x hx y hy =>
    pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem A.finite_toSet.isBounded hx hy) 2
  have hge : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y ^ 2 := fun x hx y hy hne =>
    one_le_pow₀ (hsep x hx y hy hne)
  have he : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 := by
    have h := dist_sq q p
    rw [dist_comm, hpq] at h
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ² → ℝ, ∀ z, X z =
      (z 0 - p 0) * (q 0 - p 0) + (z 1 - p 1) * (q 1 - p 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ² → ℝ, ∀ z, Y z =
      (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) := ⟨_, fun _ => rfl⟩
  have hXY : ∀ z w : ℝ², (X z - X w) ^ 2 + (Y z - Y w) ^ 2 = dist z w ^ 2 := by
    intro z w
    rw [dist_sq, hX, hX, hY, hY]
    linear_combination ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) * he
  have hXp : X p = 0 := by
    rw [hX]
    ring
  have hYp : Y p = 0 := by
    rw [hY]
    ring
  have hXq : X q = 1 := by
    rw [hX]
    linear_combination he
  have hYq : Y q = 0 := by
    rw [hY]
    ring
  have h1 : X p' ^ 2 + Y p' ^ 2 = diam (A : Set ℝ²) ^ 2 := by
    have h := hXY p' p
    rw [hXp, hYp, sub_zero, sub_zero, dist_comm, hpp'] at h
    exact h
  have h2 : (X q' - 1) ^ 2 + Y q' ^ 2 = diam (A : Set ℝ²) ^ 2 := by
    have h := hXY q' q
    rw [hXq, hYq, sub_zero, dist_comm, hqq'] at h
    exact h
  have h3 : (X p' - 1) ^ 2 + Y p' ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    have h := hXY p' q
    rw [hXq, hYq, sub_zero] at h
    rw [h]
    exact hle p' hp'A q hq
  have h4 : X q' ^ 2 + Y q' ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    have h := hXY q' p
    rw [hXp, hYp, sub_zero, sub_zero] at h
    rw [h]
    exact hle q' hq'A p hp
  have h5 : (X p' - X q') ^ 2 + (Y p' - Y q') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    rw [hXY]
    exact hle p' hp'A q' hq'A
  have key : ∀ z ∈ A, z ≠ p → z ≠ q → 0 < Y z * Y p' := by
    intro z hz hzp hzq
    have r1 : 1 ≤ X z ^ 2 + Y z ^ 2 := by
      have h := hXY z p
      rw [hXp, hYp, sub_zero, sub_zero] at h
      rw [h]
      exact hge z hz p hp hzp
    have r2 : 1 ≤ (X z - 1) ^ 2 + Y z ^ 2 := by
      have h := hXY z q
      rw [hXq, hYq, sub_zero] at h
      rw [h]
      exact hge z hz q hq hzq
    have r3 : (X z - X p') ^ 2 + (Y z - Y p') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
      rw [hXY]
      exact hle z hz p' hp'A
    have r4 : (X z - X q') ^ 2 + (Y z - Y q') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
      rw [hXY]
      exact hle z hz q' hq'A
    exact coreE _ _ _ _ _ _ _ hD h1 h2 h3 h4 h5 r1 r2 r3 r4
  have k1 := key r hr hrp hrq
  have k2 := key r' hr' hr'p hr'q
  rw [← hY r, ← hY r']
  by_contra hn
  push Not at hn
  nlinarith [mul_pos k1 k2, mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (Y p'))]

-- ## A crude lower bound for the diameter

lemma diam_ge_two (A : Finset ℝ²) (hcard : 65 ≤ A.card)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) : 2 ≤ diam (A : Set ℝ²) := by
  classical
  by_contra hlt
  push Not at hlt
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  let g : ℝ² → ℤ × ℤ := fun p => (⌊2 * (p 0 - a 0)⌋, ⌊2 * (p 1 - a 1)⌋)
  have hcoord : ∀ p ∈ A, (p 0 - a 0) ^ 2 < 4 ∧ (p 1 - a 1) ^ 2 < 4 := by
    intro p hp
    have hd : dist p a < 2 :=
      (dist_le_diam_of_mem A.finite_toSet.isBounded hp ha).trans_lt hlt
    have h := dist_sq p a
    have h4 : dist p a ^ 2 < 4 := by nlinarith [dist_nonneg (x := p) (y := a)]
    constructor <;> nlinarith [sq_nonneg (p 0 - a 0), sq_nonneg (p 1 - a 1)]
  have hrange : ∀ x : ℝ, x ^ 2 < 4 → (-4 : ℤ) ≤ ⌊2 * x⌋ ∧ ⌊2 * x⌋ ≤ 3 := by
    intro x hx
    have h1 : -2 < x := by nlinarith
    have h2 : x < 2 := by nlinarith
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))
  have hmaps : ∀ p ∈ A, g p ∈ Finset.Icc (-4 : ℤ) 3 ×ˢ Finset.Icc (-4 : ℤ) 3 := by
    intro p hp
    obtain ⟨c0, c1⟩ := hcoord p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hrange _ c0), Finset.mem_Icc.mpr (hrange _ c1)⟩
  have hinj : Set.InjOn g (A : Set ℝ²) := by
    intro p hp q hq hg
    by_contra hpq
    have hd := hsep p hp q hq hpq
    have e0 : ⌊2 * (p 0 - a 0)⌋ = ⌊2 * (q 0 - a 0)⌋ := congrArg Prod.fst hg
    have e1 : ⌊2 * (p 1 - a 1)⌋ = ⌊2 * (q 1 - a 1)⌋ := congrArg Prod.snd hg
    have a0 := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor e0)
    have a1 := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor e1)
    have h := dist_sq p q
    have hd2 : 1 ≤ dist p q ^ 2 := one_le_pow₀ hd
    nlinarith [a0.1, a0.2, a1.1, a1.2]
  have hc := Finset.card_le_card_of_injOn g hmaps hinj
  simp at hc
  omega

-- ## Small geometric facts

/-- A diametral point is strictly exposed in the direction of its partner. -/
lemma expose (s s' x : ℝ²) (D : ℝ) (h1 : dist s s' = D) (h2 : dist x s' ≤ D) (hx : x ≠ s) :
    (s 0 - s' 0) * (x 0 - s 0) + (s 1 - s' 1) * (x 1 - s 1) < 0 := by
  have a := dist_sq s s'
  have b := dist_sq x s'
  have c := dist_sq x s
  have hpos : 0 < dist x s := dist_pos.mpr hx
  have h3 : dist x s' ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  rw [h1] at a
  nlinarith [mul_pos hpos hpos]

/-- Directions to two diametral partners make an angle of at most 60 degrees. -/
lemma partner_inner (v q q0 : ℝ²) (D : ℝ) (h1 : dist v q = D) (h2 : dist v q0 = D)
    (h3 : dist q q0 ≤ D) : 0 ≤ ⟪v - q, v - q0⟫_ℝ := by
  have h := norm_sub_sq_real (v - q) (v - q0)
  have e : (v - q) - (v - q0) = q0 - q := by abel
  rw [e, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, h1, h2] at h
  have h4 : dist q0 q ^ 2 ≤ D ^ 2 := by
    rw [dist_comm]
    exact pow_le_pow_left₀ dist_nonneg h3 2
  nlinarith [sq_nonneg D]

/-- Two supporting lines through `v` put every further point into the cone at `v`. -/
lemma cone_core (a0 a1 b0 b1 z0 z1 c0 c1 : ℝ)
    (h1 : 0 < (a0 * b1 - a1 * b0) * (a0 * z1 - a1 * z0))
    (h2 : 0 < (b0 * a1 - b1 * a0) * (b0 * z1 - b1 * z0))
    (ha : c0 * a0 + c1 * a1 ≤ 0) (hb : c0 * b0 + c1 * b1 ≤ 0) :
    c0 * z0 + c1 * z1 ≤ 0 := by
  by_contra h
  push Not at h
  have hne : a0 * b1 - a1 * b0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact lt_irrefl _ h1
  have hΔ : 0 < (a0 * b1 - a1 * b0) ^ 2 := by positivity
  have key : (a0 * b1 - a1 * b0) ^ 2 * (c0 * z0 + c1 * z1) =
      ((b0 * a1 - b1 * a0) * (b0 * z1 - b1 * z0)) * (c0 * a0 + c1 * a1) +
      ((a0 * b1 - a1 * b0) * (a0 * z1 - a1 * z0)) * (c0 * b0 + c1 * b1) := by ring
  have hpos := mul_pos hΔ h
  nlinarith [mul_nonneg h2.le (neg_nonneg.mpr ha), mul_nonneg h1.le (neg_nonneg.mpr hb)]

/-- A diametral point is strictly exposed in `A` in the direction of its partner. -/
lemma expose_all (A : Finset ℝ²) (s s' : ℝ²) (hs' : s' ∈ A)
    (h : dist s s' = diam (A : Set ℝ²)) :
    ∀ x ∈ A, x ≠ s → (s 0 - s' 0) * x 0 + (s 1 - s' 1) * x 1 <
      (s 0 - s' 0) * s 0 + (s 1 - s' 1) * s 1 := by
  intro x hx hne
  have h2 := expose s s' x _ h (dist_le_diam_of_mem A.finite_toSet.isBounded hx hs') hne
  linarith

-- ## Stress on the rim: leaves carry none

/-- A vertex with at most one active unit neighbour carries no stress. -/
lemma leaf_zero (A W : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hWA : W ⊆ A) (hWV : ∀ v ∈ W, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²))
    (β : ℝ² → ℝ² → ℝ) (hβ : ∀ p q, 0 ≤ β p q ∧ β p q = β q p)
    (hβs : ∀ p q, β p q ≠ 0 →
      p ∈ W ∧ q ∈ W ∧ (dist p q = 1 ∨ dist p q = diam (A : Set ℝ²)))
    (heq : ∀ v ∈ W, ∀ X : ℝ², ∑ q ∈ W,
      β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, X⟫_ℝ) = 0)
    (v : ℝ²) (hvW : v ∈ W)
    (huniq : ∀ u1 u2, β v u1 ≠ 0 → dist v u1 = 1 → β v u2 ≠ 0 → dist v u2 = 1 → u1 = u2)
    (q0 : ℝ²) : β v q0 = 0 := by
  by_contra hq0
  have hD1 : diam (A : Set ℝ²) ≠ 1 := by
    intro h
    rw [h] at hD
    norm_num at hD
  have hleD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ diam (A : Set ℝ²) := fun x hx y hy =>
    dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  have hvA := hWA hvW
  have hmem : ∀ q, β v q ≠ 0 → q ∈ W := fun q hq => (hβs v q hq).2.1
  have hq0W := hmem q0 hq0
  have hnev : ∀ q, β v q ≠ 0 → q ≠ v := by
    intro q hq h
    rcases (hβs v q hq).2.2 with d | d
    · rw [h, dist_self] at d
      norm_num at d
    · rw [h, dist_self] at d
      rw [← d] at hD
      norm_num at hD
  by_cases hU : ∃ u, β v u ≠ 0 ∧ dist v u = 1
  · obtain ⟨u, hu, du⟩ := hU
    have huW := hmem u hu
    have hpart : ∀ q, β v q ≠ 0 → q ≠ u → dist v q = diam (A : Set ℝ²) := by
      intro q hq hqu
      rcases (hβs v q hq).2.2 with h | h
      · exact absurd (huniq q u hq h hu du) hqu
      · exact h
    have hzero : ∀ q, q ≠ u → β v q = 0 := by
      intro q1 hq1u
      by_contra hq1
      have hq1W := hmem q1 hq1
      have dq1 := hpart q1 hq1 hq1u
      obtain ⟨κ, hκ⟩ : ∃ κ : ℝ² → ℝ, ∀ q, κ q =
          (u 0 - v 0) * (q 1 - v 1) - (u 1 - v 1) * (q 0 - v 0) := ⟨_, fun _ => rfl⟩
      have hκpos : ∀ q ∈ W, β v q ≠ 0 → q ≠ u → 0 < κ q * κ q1 := by
        intro q hqW hq hqu
        have h := side A hsep hD v u hvA (hWA huW) du (hWV v hvW) (hWV u huW) q q1
          (hWA hqW) (hWA hq1W) (hnev q hq) hqu (hnev q1 hq1) hq1u
        rw [← hκ q, ← hκ q1] at h
        exact h
      have hX := heq v hvW (WithLp.toLp 2 ![-(u 1 - v 1), u 0 - v 0])
      have hin : ∀ q : ℝ²,
          ⟪v - q, (WithLp.toLp 2 ![-(u 1 - v 1), u 0 - v 0] : ℝ²)⟫_ℝ = -κ q := by
        intro q
        rw [inner_coord, hκ]
        simp
        ring
      simp only [hin] at hX
      have hnn : ∀ q ∈ W,
          0 ≤ β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * (-κ q)) * κ q1 := by
        intro q hqW
        by_cases hq : β v q = 0
        · simp [hq]
        by_cases hqu : q = u
        · have hκu : κ u = 0 := by
            rw [hκ]
            ring
          rw [hqu, hκu]
          simp
        · have hne1 : dist v q ≠ 1 := by
            rw [hpart q hq hqu]
            exact hD1
          rw [if_neg hne1]
          have h2 : β v q * (-1 * -κ q) * κ q1 = β v q * (κ q * κ q1) := by ring
          rw [h2]
          exact mul_nonneg (hβ v q).1 (hκpos q hqW hq hqu).le
      have hs : ∑ q ∈ W,
          β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * (-κ q)) * κ q1 = 0 := by
        rw [← Finset.sum_mul, hX, zero_mul]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs q1 hq1W
      have hne1 : dist v q1 ≠ 1 := by
        rw [dq1]
        exact hD1
      rw [if_neg hne1] at h0
      have hpos := hκpos q1 hq1W hq1 hq1u
      have h2 : β v q1 * (κ q1 * κ q1) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact hq1 h
      · linarith
    have hXu := heq v hvW (v - u)
    rw [Finset.sum_eq_single u (fun q _ hqu => by rw [hzero q hqu, zero_mul])
      (fun h => absurd huW h)] at hXu
    rw [if_pos du, one_mul, real_inner_self_eq_norm_sq, ← dist_eq_norm, du] at hXu
    exact hu (by simpa using hXu)
  · push Not at hU
    have dq0 : dist v q0 = diam (A : Set ℝ²) := by
      rcases (hβs v q0 hq0).2.2 with h | h
      · exact absurd h (hU q0 hq0)
      · exact h
    have hXq := heq v hvW (v - q0)
    have hnp : ∀ q ∈ W,
        β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, v - q0⟫_ℝ) ≤ 0 := by
      intro q hqW
      by_cases hq : β v q = 0
      · simp [hq]
      have dq : dist v q = diam (A : Set ℝ²) := by
        rcases (hβs v q hq).2.2 with h | h
        · exact absurd h (hU q hq)
        · exact h
      rw [if_neg (hU q hq)]
      have hin := partner_inner v q q0 _ dq dq0 (hleD q (hWA hqW) q0 (hWA hq0W))
      nlinarith [mul_nonneg (hβ v q).1 hin]
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hXq q0 hq0W
    rw [if_neg (hU q0 hq0), real_inner_self_eq_norm_sq, ← dist_eq_norm, dq0] at h0
    have hD2 : 0 < diam (A : Set ℝ²) ^ 2 := by positivity
    rcases mul_eq_zero.mp h0 with h | h
    · exact hq0 h
    · linarith

/-- Under a nonzero equilibrium stress every strictly exposed point of `A` is active. -/
lemma exposed_active (A W : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hWA : W ⊆ A) (hWV : ∀ v ∈ W, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²))
    (β : ℝ² → ℝ² → ℝ) (hβ : ∀ p q, 0 ≤ β p q ∧ β p q = β q p)
    (hβs : ∀ p q, β p q ≠ 0 →
      p ∈ W ∧ q ∈ W ∧ (dist p q = 1 ∨ dist p q = diam (A : Set ℝ²)))
    (heq : ∀ v ∈ W, ∀ X : ℝ², ∑ q ∈ W,
      β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, X⟫_ℝ) = 0)
    (hβne : ∃ p q, β p q ≠ 0)
    (s0 : ℝ²) (hs0 : s0 ∈ A) (c0 c1 : ℝ)
    (hexp : ∀ x ∈ A, x ≠ s0 → c0 * x 0 + c1 * x 1 < c0 * s0 0 + c1 * s0 1) :
    ∃ q, β s0 q ≠ 0 := by
  classical
  by_contra hina
  push Not at hina
  have hne : (W.filter (fun v => ∃ q ∈ W, β v q ≠ 0)).Nonempty := by
    obtain ⟨p, q, hpq⟩ := hβne
    obtain ⟨hp, hq, _⟩ := hβs p q hpq
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, q, hq, hpq⟩⟩
  obtain ⟨v, hvact, hmax⟩ :=
    Finset.exists_max_image _ (fun x : ℝ² => c0 * x 0 + c1 * x 1) hne
  obtain ⟨hvW, q0, hq0W, hq0⟩ := Finset.mem_filter.mp hvact
  have hvA := hWA hvW
  have hvs0 : v ≠ s0 := by
    intro h
    rw [h] at hq0
    exact hq0 (hina q0)
  have hact : ∀ q, β v q ≠ 0 →
      q ∈ W ∧ c0 * q 0 + c1 * q 1 ≤ c0 * v 0 + c1 * v 1 := by
    intro q hq
    obtain ⟨_, hqW, _⟩ := hβs v q hq
    refine ⟨hqW, hmax q (Finset.mem_filter.mpr ⟨hqW, v, hvW, ?_⟩)⟩
    rwa [(hβ q v).2]
  have hnes : ∀ q, β v q ≠ 0 → s0 ≠ q := by
    intro q hq h
    rw [← h, (hβ v s0).2] at hq
    exact hq (hina v)
  have hnev : ∀ q, β v q ≠ 0 → q ≠ v := by
    intro q hq h
    rcases (hβs v q hq).2.2 with d | d
    · rw [h, dist_self] at d
      norm_num at d
    · rw [h, dist_self] at d
      rw [← d] at hD
      norm_num at hD
  refine hq0 (leaf_zero A W hsep hD hWA hWV β hβ hβs heq v hvW ?_ q0)
  intro u1 u2 h1 d1 h2 d2
  by_contra hne12
  obtain ⟨hu1W, l1⟩ := hact u1 h1
  obtain ⟨hu2W, l2⟩ := hact u2 h2
  have k1 := side A hsep hD v u1 hvA (hWA hu1W) d1 (hWV v hvW) (hWV u1 hu1W) u2 s0
    (hWA hu2W) hs0 (hnev u2 h2) (Ne.symm hne12) hvs0.symm (hnes u1 h1)
  have k2 := side A hsep hD v u2 hvA (hWA hu2W) d2 (hWV v hvW) (hWV u2 hu2W) u1 s0
    (hWA hu1W) hs0 (hnev u1 h1) hne12 hvs0.symm (hnes u2 h2)
  have l0 := hexp v hvA hvs0
  have hc := cone_core _ _ _ _ _ _ c0 c1 k1 k2 (by linarith) (by linarith)
  linarith

/-- An active vertex has two different active unit neighbours. -/
lemma two_active (A W : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hWA : W ⊆ A) (hWV : ∀ v ∈ W, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²))
    (β : ℝ² → ℝ² → ℝ) (hβ : ∀ p q, 0 ≤ β p q ∧ β p q = β q p)
    (hβs : ∀ p q, β p q ≠ 0 →
      p ∈ W ∧ q ∈ W ∧ (dist p q = 1 ∨ dist p q = diam (A : Set ℝ²)))
    (heq : ∀ v ∈ W, ∀ X : ℝ², ∑ q ∈ W,
      β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, X⟫_ℝ) = 0)
    (v : ℝ²) (hv : ∃ q, β v q ≠ 0) :
    ∃ u1 u2, u1 ≠ u2 ∧ β v u1 ≠ 0 ∧ dist v u1 = 1 ∧ β v u2 ≠ 0 ∧ dist v u2 = 1 := by
  obtain ⟨q0, hq0⟩ := hv
  by_contra hno
  push Not at hno
  refine hq0 (leaf_zero A W hsep hD hWA hWV β hβ hβs heq v (hβs v q0 hq0).1 ?_ q0)
  intro u1 u2 h1 d1 h2 d2
  by_contra hne
  exact hno u1 u2 hne h1 d1 h2 d2

-- ## Orientation of the rim

/-- If one further point lies to the left of a unit rim pair, all further points do. -/
lemma left_all (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (p q : ℝ²) (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = 1)
    (hp' : ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²))
    (hq' : ∃ q' ∈ A, dist q q' = diam (A : Set ℝ²))
    (r0 : ℝ²) (hr0 : r0 ∈ A) (h0p : r0 ≠ p) (h0q : r0 ≠ q)
    (h0 : 0 < (q 0 - p 0) * (r0 1 - p 1) - (q 1 - p 1) * (r0 0 - p 0)) :
    ∀ r ∈ A, r ≠ p → r ≠ q →
      0 < (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
  intro r hr hrp hrq
  have s := side A hsep hD p q hp hq hpq hp' hq' r r0 hr hr0 hrp hrq h0p h0q
  exact (pos_iff_pos_of_mul_pos s).mpr h0

/-- A rim vertex with two unit neighbours has a successor: one of the two neighbours such
that every further point of `A` lies strictly to the left of the directed edge. -/
lemma succ_exists (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hpart : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²))
    (v u1 u2 : ℝ²) (hv : v ∈ A) (hu1 : u1 ∈ A) (hu2 : u2 ∈ A)
    (d1 : dist v u1 = 1) (d2 : dist v u2 = 1) (hne : u1 ≠ u2) :
    ∃ a, (a = u1 ∨ a = u2) ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
  have d1' : dist u1 v = 1 := by
    rw [dist_comm]
    exact d1
  have d2' : dist u2 v = 1 := by
    rw [dist_comm]
    exact d2
  have hu1v : u1 ≠ v := by
    intro h
    rw [h, dist_self] at d1
    norm_num at d1
  have hu2v : u2 ≠ v := by
    intro h
    rw [h, dist_self] at d2
    norm_num at d2
  have pv := hpart v hv u1 hu1 d1
  have p1 := hpart u1 hu1 v hv d1'
  have p2 := hpart u2 hu2 v hv d2'
  have s := side A hsep hD v u1 hv hu1 d1 pv p1 u2 u2 hu2 hu2 hu2v (Ne.symm hne) hu2v
    (Ne.symm hne)
  rcases lt_trichotomy ((u1 0 - v 0) * (u2 1 - v 1) - (u1 1 - v 1) * (u2 0 - v 0)) 0 with
    h | h | h
  · exact ⟨u2, Or.inr rfl,
      left_all A hsep hD v u2 hv hu2 d2 pv p2 u1 hu1 hu1v hne (by linarith)⟩
  · rw [h] at s
    simp at s
  · exact ⟨u1, Or.inl rfl,
      left_all A hsep hD v u1 hv hu1 d1 pv p1 u2 hu2 hu2v (Ne.symm hne) h⟩

/-- The successor of a vertex is unique. -/
lemma succ_unique (A : Finset ℝ²) (v a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A)
    (hav : a ≠ v) (hbv : b ≠ v)
    (Pa : ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0))
    (Pb : ∀ r ∈ A, r ≠ v → r ≠ b →
      0 < (b 0 - v 0) * (r 1 - v 1) - (b 1 - v 1) * (r 0 - v 0)) : a = b := by
  by_contra hne
  have h1 := Pa b hb hbv (Ne.symm hne)
  have h2 := Pb a ha hav hne
  linarith

/-- The predecessor of a vertex is unique. -/
lemma pred_unique (A : Finset ℝ²) (v a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A)
    (hav : a ≠ v) (hbv : b ≠ v)
    (Pa : ∀ r ∈ A, r ≠ a → r ≠ v →
      0 < (v 0 - a 0) * (r 1 - a 1) - (v 1 - a 1) * (r 0 - a 0))
    (Pb : ∀ r ∈ A, r ≠ b → r ≠ v →
      0 < (v 0 - b 0) * (r 1 - b 1) - (v 1 - b 1) * (r 0 - b 0)) : a = b := by
  by_contra hne
  have h1 := Pa b hb (Ne.symm hne) hbv
  have h2 := Pb a ha hne hav
  linarith

/-- A nonempty set of points in which everybody has a successor and a predecessor contains
every strictly exposed point of `A`. -/
lemma closed_all (A O : Finset ℝ²) (hOA : O ⊆ A) (hOne : O.Nonempty)
    (hO : ∀ w ∈ O, ∃ a ∈ O, ∃ b ∈ O, a ≠ w ∧ b ≠ w ∧
      (∀ r ∈ A, r ≠ w → r ≠ a →
        0 < (a 0 - w 0) * (r 1 - w 1) - (a 1 - w 1) * (r 0 - w 0)) ∧
      (∀ r ∈ A, r ≠ b → r ≠ w →
        0 < (w 0 - b 0) * (r 1 - b 1) - (w 1 - b 1) * (r 0 - b 0)))
    (x : ℝ²) (hx : x ∈ A) (c0 c1 : ℝ)
    (hexp : ∀ y ∈ A, y ≠ x → c0 * y 0 + c1 * y 1 < c0 * x 0 + c1 * x 1) : x ∈ O := by
  by_contra hxO
  obtain ⟨w, hwO, hmax⟩ :=
    Finset.exists_max_image O (fun y : ℝ² => c0 * y 0 + c1 * y 1) hOne
  obtain ⟨a, haO, b, hbO, haw, hbw, Pa, Pb⟩ := hO w hwO
  have hxw : x ≠ w := fun h => hxO (h ▸ hwO)
  have hxa : x ≠ a := fun h => hxO (h ▸ haO)
  have hxb : x ≠ b := fun h => hxO (h ▸ hbO)
  have h1 := Pa x hx hxw hxa
  have h2 := Pb x hx hxb hxw
  have la : c0 * a 0 + c1 * a 1 ≤ c0 * w 0 + c1 * w 1 := hmax a haO
  have lb : c0 * b 0 + c1 * b 1 ≤ c0 * w 0 + c1 * w 1 := hmax b hbO
  have lw := hexp w (hOA hwO) (Ne.symm hxw)
  by_cases hab : a = b
  · rw [hab] at h1
    linarith
  · have h3 := Pa b (hOA hbO) hbw (Ne.symm hab)
    have hc := cone_core _ _ _ _ _ _ c0 c1 (mul_pos h3 h1)
      (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith) (by linarith)
    linarith

/-- Every orbit of an injective self-map of a finite set is a cycle. -/
lemma cycle_enum {α : Type*} (V : Finset α) (f : α → α)
    (hfV : ∀ v ∈ V, f v ∈ V) (hinj : ∀ v ∈ V, ∀ w ∈ V, f v = f w → v = w)
    (v0 : α) (hv0 : v0 ∈ V) :
    ∃ p, 0 < p ∧ (∀ n, f^[n + p] v0 = f^[n] v0) ∧
      ∀ i < p, ∀ j < p, f^[i] v0 = f^[j] v0 → i = j := by
  classical
  have hcV : ∀ n, f^[n] v0 ∈ V := by
    intro n
    induction n with
    | zero => exact hv0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hfV _ ih
  have hcancel : ∀ i k, f^[i + k] v0 = f^[i] v0 → f^[k] v0 = v0 := by
    intro i
    induction i with
    | zero =>
      intro k h
      simpa using h
    | succ i ih =>
      intro k h
      apply ih
      rw [show i + 1 + k = (i + k) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply'] at h
      exact hinj _ (hcV _) _ (hcV _) h
  have hex : ∃ k, 0 < k ∧ f^[k] v0 = v0 := by
    obtain ⟨i, _, j, _, hne, hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (V.card + 1)) (t := V) (f := fun n => f^[n] v0) (by simp)
      (fun n _ => hcV n)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨j - i, by omega, hcancel i (j - i) ?_⟩
      rw [show i + (j - i) = j by omega]
      exact hij.symm
    · refine ⟨i - j, by omega, hcancel j (i - j) ?_⟩
      rw [show j + (i - j) = i by omega]
      exact hij
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, ?_⟩
  · intro n
    rw [Function.iterate_add_apply, (Nat.find_spec hex).2]
  · intro i hi j hj h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · refine Nat.find_min hex (m := j - i) (by omega) ⟨by omega, hcancel i (j - i) ?_⟩
      rw [show i + (j - i) = j by omega]
      exact h.symm
    · refine Nat.find_min hex (m := i - j) (by omega) ⟨by omega, hcancel j (i - j) ?_⟩
      rw [show j + (i - j) = i by omega]
      exact h

/-- A rim vertex has at most two unit neighbours. -/
lemma deg_two (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hpart : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²))
    (v u1 u2 u3 : ℝ²) (hv : v ∈ A) (h1 : u1 ∈ A) (h2 : u2 ∈ A) (h3 : u3 ∈ A)
    (d1 : dist v u1 = 1) (d2 : dist v u2 = 1) (d3 : dist v u3 = 1)
    (n12 : u1 ≠ u2) (n13 : u1 ≠ u3) (n23 : u2 ≠ u3) : False := by
  have e : ∀ u, dist v u = 1 → u ≠ v ∧ dist u v = 1 := by
    intro u d
    refine ⟨?_, by rw [dist_comm]; exact d⟩
    intro h
    rw [h, dist_self] at d
    norm_num at d
  have pv := hpart v hv u1 h1 d1
  have s1 := side A hsep hD v u1 hv h1 d1 pv (hpart u1 h1 v hv (e u1 d1).2) u2 u3 h2 h3
    (e u2 d2).1 n12.symm (e u3 d3).1 n13.symm
  have s2 := side A hsep hD v u2 hv h2 d2 pv (hpart u2 h2 v hv (e u2 d2).2) u1 u3 h1 h3
    (e u1 d1).1 n12 (e u3 d3).1 n23.symm
  have s3 := side A hsep hD v u3 hv h3 d3 pv (hpart u3 h3 v hv (e u3 d3).2) u1 u2 h1 h2
    (e u1 d1).1 n13 (e u2 d2).1 n23
  rcases mul_pos_iff.mp s1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases mul_pos_iff.mp s2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases mul_pos_iff.mp s3 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith

-- ## The stress of the hypothesis

/-- The stress of the hypothesis as one symmetric weight supported on the rim. -/
lemma stress_pack (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hD : 2 ≤ diam (A : Set ℝ²))
    (hrim : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V)
    (ω lam : ℝ² → ℝ² → ℝ) (hω : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p)
    (hωs : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1)
    (hl : ∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p)
    (hls : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = diam (A : Set ℝ²))
    (hsum : ∑ p ∈ A, ∑ q ∈ A, lam p q = 1)
    (hbal : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q)) :
    ∃ β : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ β p q ∧ β p q = β q p) ∧
      (∀ p q, β p q ≠ 0 →
        p ∈ V ∧ q ∈ V ∧ (dist p q = 1 ∨ dist p q = diam (A : Set ℝ²))) ∧
      (∃ p q, β p q ≠ 0) ∧
      (∀ v ∈ V, ∀ X : ℝ², ∑ q ∈ V,
        β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, X⟫_ℝ) = 0) ∧
      (∀ p q, dist p q = 1 → β p q ≠ 0 → ω p q ≠ 0) ∧
      ∀ p q, dist p q ≠ 1 → β p q ≠ 0 → lam p q ≠ 0 := by
  classical
  have hD1 : diam (A : Set ℝ²) ≠ 1 := by
    intro h
    rw [h] at hD
    norm_num at hD
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  obtain ⟨β, hβd⟩ : ∃ β : ℝ² → ℝ² → ℝ, ∀ p q, β p q =
      if p ∈ A ∧ q ∈ A then ω p q + lam p q else 0 := ⟨_, fun _ _ => rfl⟩
  have hβA : ∀ p ∈ A, ∀ q ∈ A, β p q = ω p q + lam p q := fun p hp q hq => by
    rw [hβd, if_pos ⟨hp, hq⟩]
  have hβ0 : ∀ p q, β p q ≠ 0 → p ∈ A ∧ q ∈ A := by
    intro p q hne
    by_contra h
    rw [hβd, if_neg h] at hne
    exact hne rfl
  have hsupp : ∀ p q, β p q ≠ 0 →
      p ∈ V ∧ q ∈ V ∧ (dist p q = 1 ∨ dist p q = diam (A : Set ℝ²)) := by
    intro p q hne
    obtain ⟨hp, hq⟩ := hβ0 p q hne
    rw [hβA p hp q hq] at hne
    have hd : dist p q = 1 ∨ dist p q = diam (A : Set ℝ²) := by
      by_cases h1 : ω p q = 0
      · right
        refine hls p hp q hq ?_
        intro h2
        rw [h1, h2, add_zero] at hne
        exact hne rfl
      · exact Or.inl (hωs p hp q hq h1)
    have hd' : dist q p = 1 ∨ dist q p = diam (A : Set ℝ²) := by
      rw [dist_comm]
      exact hd
    refine ⟨?_, ?_, hd⟩
    · rcases hd with d | d
      · exact hrim p hp q hq d
      · exact (hV p).mpr ⟨hp, q, hq, d⟩
    · rcases hd' with d | d
      · exact hrim q hq p hp d
      · exact (hV q).mpr ⟨hq, p, hp, d⟩
  refine ⟨β, ?_, hsupp, ?_, ?_, ?_, ?_⟩
  · intro p q
    rw [hβd, hβd]
    by_cases h : p ∈ A ∧ q ∈ A
    · rw [if_pos h, if_pos h.symm, (hω p q).2, (hl p q).2]
      exact ⟨add_nonneg (hω q p).1 (hl q p).1, rfl⟩
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      exact ⟨le_rfl, rfl⟩
  · by_contra hall
    push Not at hall
    have h0 : ∑ p ∈ A, ∑ q ∈ A, lam p q = 0 := by
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
      have h := hall p q
      rw [hβA p hp q hq] at h
      linarith [(hω p q).1, (hl p q).1]
    rw [h0] at hsum
    norm_num at hsum
  · intro v hv X
    have hvA := hVA hv
    have hz : ∀ q ∈ A, q ∉ V →
        β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, X⟫_ℝ) = 0 := by
      intro q _ hqV
      have h : β v q = 0 := by
        by_contra hne
        exact hqV (hsupp v q hne).2.1
      rw [h, zero_mul]
    rw [Finset.sum_subset hVA hz]
    have hterm : ∀ q ∈ A,
        β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, X⟫_ℝ) =
          ω v q * ⟪v - q, X⟫_ℝ - lam v q * ⟪v - q, X⟫_ℝ := by
      intro q hq
      rw [hβA v hvA q hq]
      by_cases d : dist v q = 1
      · have h : lam v q = 0 := by
          by_contra hne
          exact hD1 ((hls v hvA q hq hne).symm.trans d)
        rw [if_pos d, h]
        ring
      · have h : ω v q = 0 := by
          by_contra hne
          exact d (hωs v hvA q hq hne)
        rw [if_neg d, h]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have h := congrArg (fun z => ⟪z, X⟫_ℝ) (hbal v hvA)
    simp only [sum_inner, real_inner_smul_left] at h
    linarith
  · intro p q d hne
    obtain ⟨hp, hq⟩ := hβ0 p q hne
    rw [hβA p hp q hq] at hne
    intro h0
    have h : lam p q ≠ 0 := by
      intro h1
      rw [h0, h1, add_zero] at hne
      exact hne rfl
    exact hD1 ((hls p hp q hq h).symm.trans d)
  · intro p q d hne
    obtain ⟨hp, hq⟩ := hβ0 p q hne
    rw [hβA p hp q hq] at hne
    intro h0
    have h : ω p q ≠ 0 := by
      intro h1
      rw [h0, h1, add_zero] at hne
      exact hne rfl
    exact d (hωs p hp q hq h)

-- ## Extreme points of the hull

/-- Extreme points of the hull of a finite planar set are its strictly exposed points. -/
lemma ext_iff_exposed (A : Finset ℝ²) (x : ℝ²) :
    x ∈ (convexHull ℝ (A : Set ℝ²)).extremePoints ℝ ↔
      x ∈ A ∧ ∃ c0 c1 : ℝ, ∀ y ∈ A, y ≠ x →
        c0 * y 0 + c1 * y 1 < c0 * x 0 + c1 * x 1 := by
  constructor
  · intro hx
    have hxA : x ∈ A := Finset.mem_coe.mp (extremePoints_convexHull_subset hx)
    refine ⟨hxA, ?_⟩
    have hconv :=
      ((convex_convexHull ℝ (A : Set ℝ²)).mem_extremePoints_iff_convex_sdiff.mp hx).2
    have hsub : convexHull ℝ ((A : Set ℝ²) \ {x}) ⊆ convexHull ℝ (A : Set ℝ²) \ {x} :=
      convexHull_min (Set.sdiff_subset_sdiff_left (subset_convexHull ℝ _)) hconv
    have hnot : x ∉ convexHull ℝ ((A : Set ℝ²) \ {x}) := fun h => (hsub h).2 rfl
    have hfin : ((A : Set ℝ²) \ {x}).Finite := A.finite_toSet.subset Set.sdiff_subset
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hfin).isClosed hnot
    obtain ⟨c, hc⟩ : ∃ c : ℝ², ∀ z, ⟪c, z⟫_ℝ = f z :=
      ⟨(InnerProductSpace.toDual ℝ ℝ²).symm f, fun z =>
        InnerProductSpace.toDual_symm_apply⟩
    refine ⟨c 0, c 1, ?_⟩
    intro y hy hne
    rw [← inner_coord, ← inner_coord, hc, hc]
    exact (hf y (subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hy, hne⟩)).trans hu
  · rintro ⟨hxA, c0, c1, hexp⟩
    obtain ⟨l, hl⟩ : ∃ l : ℝ² → ℝ, ∀ z, l z = c0 * z 0 + c1 * z 1 := ⟨_, fun _ => rfl⟩
    have hlin : ∀ (a b : ℝ) (z1 z2 : ℝ²), l (a • z1 + b • z2) = a * l z1 + b * l z2 := by
      intro a b z1 z2
      rw [hl, hl, hl]
      simp
      ring
    have hS : Convex ℝ {z : ℝ² | l z < l x ∨ z = x} := by
      intro z1 hz1 z2 hz2 a b ha hb hab
      change l (a • z1 + b • z2) < l x ∨ a • z1 + b • z2 = x
      have hz1' : l z1 < l x ∨ z1 = x := hz1
      have hz2' : l z2 < l x ∨ z2 = x := hz2
      rw [hlin]
      have hx1 : a * l x + b * l x = l x := by rw [← add_mul, hab, one_mul]
      rcases ha.eq_or_lt with h | h
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1, zero_mul, zero_add, one_mul, zero_smul, zero_add, one_smul]
        exact hz2'
      rcases hb.eq_or_lt with h' | h'
      · have ha1 : a = 1 := by linarith
        rw [← h', ha1, zero_mul, add_zero, one_mul, zero_smul, add_zero, one_smul]
        exact hz1'
      rcases hz1' with h1 | h1 <;> rcases hz2' with h2 | h2
      · left
        nlinarith [mul_pos h (sub_pos.mpr h1), mul_pos h' (sub_pos.mpr h2)]
      · left
        rw [h2]
        nlinarith [mul_pos h (sub_pos.mpr h1)]
      · left
        rw [h1]
        nlinarith [mul_pos h' (sub_pos.mpr h2)]
      · right
        rw [h1, h2, ← add_smul, hab, one_smul]
    have hsub : convexHull ℝ (A : Set ℝ²) ⊆ {z : ℝ² | l z < l x ∨ z = x} := by
      refine convexHull_min ?_ hS
      intro y hy
      by_cases h : y = x
      · exact Or.inr h
      · left
        rw [hl, hl]
        exact hexp y (Finset.mem_coe.mp hy) h
    rw [mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hxA), ?_⟩
    intro x1 hx1 x2 hx2 hseg
    obtain ⟨a, b, ha, hb, hab, hx⟩ := hseg
    by_contra hne
    have h1 : l x1 < l x := (hsub hx1).resolve_right hne
    have h2 : l x2 ≤ l x := by
      rcases hsub hx2 with h | h
      · exact h.le
      · rw [h]
    have h3 : l x = a * l x1 + b * l x2 := by rw [← hlin, hx]
    have h4 : a * l x + b * l x = l x := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_pos ha (sub_pos.mpr h1), mul_nonneg hb.le (sub_nonneg.mpr h2)]

-- ## The rim is a closed convex equilateral polygon

/-- Cyclic enumeration of the rim: if every rim vertex has two unit neighbours, the rim is
one closed counterclockwise convex polygon with unit sides. -/
lemma rim_cycle (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (h3 : 3 ≤ A.card)
    (hrim : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V)
    (hVne : V.Nonempty)
    (htwo : ∀ v ∈ V, ∃ u1 ∈ A, ∃ u2 ∈ A, u1 ≠ u2 ∧ dist v u1 = 1 ∧ dist v u2 = 1) :
    ∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧ (Finset.range V.card).image c = V ∧
      (∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0)) ∧
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
        ∃ i, (p = c i ∧ q = c (i + 1)) ∨ (q = c i ∧ p = c (i + 1)) := by
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv =>
    ((hV v).mp hv).2
  have hpart : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²) := fun p hp q hq h =>
    hWV p (hrim p hp q hq h)
  have hne1 : ∀ x y : ℝ², dist x y = 1 → x ≠ y := by
    intro x y h e
    rw [e, dist_self] at h
    norm_num at h
  have hsp : ∀ v ∈ V, ∃ a ∈ V, dist v a = 1 ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
    intro v hv
    obtain ⟨u1, hu1, u2, hu2, hne, d1, d2⟩ := htwo v hv
    obtain ⟨a, ha, Pa⟩ := succ_exists A hsep hD hpart v u1 u2 (hVA hv) hu1 hu2 d1 d2 hne
    have hda : dist v a = 1 ∧ a ∈ A := by
      rcases ha with h | h
      · rw [h]
        exact ⟨d1, hu1⟩
      · rw [h]
        exact ⟨d2, hu2⟩
    refine ⟨a, hrim a hda.2 v (hVA hv) ?_, hda.1, Pa⟩
    rw [dist_comm]
    exact hda.1
  choose! f hfV hf1 hfP using hsp
  have hfinj : ∀ v ∈ V, ∀ w ∈ V, f v = f w → v = w := by
    intro v hv w hw e
    have Pw := hfP w hw
    have dw := hf1 w hw
    rw [← e] at Pw dw
    exact pred_unique A (f v) v w (hVA hv) (hVA hw) (hne1 _ _ (hf1 v hv)) (hne1 _ _ dw)
      (hfP v hv) Pw
  obtain ⟨v0, hv0⟩ := hVne
  obtain ⟨p, hp0, hper, hinj⟩ := cycle_enum V f hfV hfinj v0 hv0
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ², ∀ n, c n = f^[n] v0 := ⟨_, fun _ => rfl⟩
  have hcs : ∀ n, c (n + 1) = f (c n) := by
    intro n
    rw [hc, hc, Function.iterate_succ_apply']
  have hcV : ∀ n, c n ∈ V := by
    intro n
    induction n with
    | zero =>
      rw [hc]
      exact hv0
    | succ n ih =>
      rw [hcs]
      exact hfV _ ih
  have hcper : ∀ n, c (n + p) = c n := by
    intro n
    rw [hc, hc]
    exact hper n
  have hcmod : ∀ n, c n = c (n % p) := by
    have key : ∀ t m, c (m + t * p) = c m := by
      intro t
      induction t with
      | zero =>
        intro m
        simp
      | succ t ih =>
        intro m
        rw [show m + (t + 1) * p = (m + t * p) + p by ring, hcper, ih]
    intro n
    have h := key (n / p) (n % p)
    rw [Nat.mod_add_div'] at h
    exact h
  have hcO : ∀ n, c n ∈ (Finset.range p).image c := by
    intro n
    rw [hcmod n]
    exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt _ hp0))
  have hOV : (Finset.range p).image c ⊆ V := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hcV i
  have hprev : ∀ i, f (c (i + (p - 1))) = c i := by
    intro i
    rw [← hcs, show i + (p - 1) + 1 = i + p by omega, hcper]
  have hVO : V ⊆ (Finset.range p).image c := by
    intro v hv
    obtain ⟨v', hv'A, hvv'⟩ := hWV v hv
    refine closed_all A _ (hOV.trans hVA) ⟨c 0, hcO 0⟩ ?_ v (hVA hv) _ _
      (expose_all A v v' hv'A hvv')
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨c (i + 1), hcO _, c (i + (p - 1)), hcO _, ?_, ?_, ?_, ?_⟩
    · rw [hcs]
      exact Ne.symm (hne1 _ _ (hf1 _ (hcV i)))
    · have h := hf1 _ (hcV (i + (p - 1)))
      rw [hprev] at h
      exact hne1 _ _ h
    · rw [hcs]
      exact hfP _ (hcV i)
    · have h := hfP _ (hcV (i + (p - 1)))
      rw [hprev] at h
      exact h
  have hOeq : (Finset.range p).image c = V := Finset.Subset.antisymm hOV hVO
  have hcard : V.card = p := by
    rw [← hOeq, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    rw [hc, hc] at h
    exact hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hcard]
    exact hcper i
  · rw [hcard]
    exact hOeq
  · intro i
    rw [hcs]
    exact ⟨hf1 _ (hcV i), hfP _ (hcV i)⟩
  · intro x hx y hy hxy
    have hyx : dist y x = 1 := by
      rw [dist_comm]
      exact hxy
    have hxV := hrim x hx y hy hxy
    have hyV := hrim y hy x hx hyx
    have hxney := hne1 x y hxy
    obtain ⟨r0, hr0, hr0x, hr0y⟩ : ∃ r ∈ A, r ≠ x ∧ r ≠ y := by
      by_contra hno
      push Not at hno
      have hsub : A ⊆ {x, y} := by
        intro r hr
        by_cases h : r = x
        · simp [h]
        · simp [hno r hr h]
      have h1 := Finset.card_le_card hsub
      have h2 : ({x, y} : Finset ℝ²).card ≤ 2 := Finset.card_le_two
      omega
    have s := side A hsep hD x y hx hy hxy (hWV x hxV) (hWV y hyV) r0 r0 hr0 hr0
      hr0x hr0y hr0x hr0y
    rcases lt_trichotomy ((y 0 - x 0) * (r0 1 - x 1) - (y 1 - x 1) * (r0 0 - x 0)) 0 with
      h | h | h
    · have P := left_all A hsep hD y x hy hx hyx (hWV y hyV) (hWV x hxV) r0 hr0 hr0y hr0x
        (by linarith)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hVO hyV)
      refine ⟨i, Or.inr ⟨hi.symm, ?_⟩⟩
      rw [hcs, hi]
      exact succ_unique A y x (f y) hx (hVA (hfV y hyV)) hxney
        (Ne.symm (hne1 _ _ (hf1 y hyV))) P (hfP y hyV)
    · rw [h] at s
      simp at s
    · have P := left_all A hsep hD x y hx hy hxy (hWV x hxV) (hWV y hyV) r0 hr0 hr0x hr0y h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hVO hxV)
      refine ⟨i, Or.inl ⟨hi.symm, ?_⟩⟩
      rw [hcs, hi]
      exact succ_unique A x y (f x) hy (hVA (hfV x hxV)) (Ne.symm hxney)
        (Ne.symm (hne1 _ _ (hf1 x hxV))) P (hfP x hxV)

/-- Structure of a stressed rim (Lemma E plus leaf peeling): the diametral points are the
extreme points of the hull, every unit pair carries stress, every rim vertex has a stressed
diametral partner, and the rim is a closed convex equilateral polygon whose sides are
exactly the unit pairs. -/
theorem rim_structure (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (h3 : 3 ≤ A.card)
    (hrim : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V)
    (ω lam : ℝ² → ℝ² → ℝ) (hω : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p)
    (hωs : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1)
    (hl : ∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p)
    (hls : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = diam (A : Set ℝ²))
    (hsum : ∑ p ∈ A, ∑ q ∈ A, lam p q = 1)
    (hbal : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q)) :
    (V : Set ℝ²) = (convexHull ℝ (A : Set ℝ²)).extremePoints ℝ ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ω p q ≠ 0) ∧
    (∀ v ∈ V, ∃ q ∈ A, lam v q ≠ 0) ∧
    ∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧ (Finset.range V.card).image c = V ∧
      (∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0)) ∧
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
        ∃ i, (p = c i ∧ q = c (i + 1)) ∨ (q = c i ∧ p = c (i + 1)) := by
  obtain ⟨β, hβ, hβs, hβne, heq, hβω, hβl⟩ :=
    stress_pack A V hV hD hrim ω lam hω hωs hl hls hsum hbal
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv =>
    ((hV v).mp hv).2
  have hpart : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²) := fun p hp q hq h =>
    hWV p (hrim p hp q hq h)
  have hexpV : ∀ x ∈ A, ∀ c0 c1 : ℝ,
      (∀ y ∈ A, y ≠ x → c0 * y 0 + c1 * y 1 < c0 * x 0 + c1 * x 1) → ∃ q, β x q ≠ 0 :=
    fun x hx c0 c1 h => exposed_active A V hsep hD hVA hWV β hβ hβs heq hβne x hx c0 c1 h
  have htwo : ∀ v ∈ V, ∃ u1 u2, u1 ≠ u2 ∧ β v u1 ≠ 0 ∧ dist v u1 = 1 ∧
      β v u2 ≠ 0 ∧ dist v u2 = 1 := by
    intro v hv
    obtain ⟨v', hv'A, hvv'⟩ := hWV v hv
    exact two_active A V hsep hD hVA hWV β hβ hβs heq v
      (hexpV v (hVA hv) _ _ (expose_all A v v' hv'A hvv'))
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    rw [Finset.mem_coe, ext_iff_exposed]
    constructor
    · intro hx
      obtain ⟨x', hx'A, hxx'⟩ := hWV x hx
      exact ⟨hVA hx, _, _, expose_all A x x' hx'A hxx'⟩
    · rintro ⟨hxA, c0, c1, h⟩
      obtain ⟨q, hq⟩ := hexpV x hxA c0 c1 h
      exact (hβs x q hq).1
  · intro p hp q hq hpq
    obtain ⟨u1, u2, hne, h1, d1, h2, d2⟩ := htwo p (hrim p hp q hq hpq)
    by_cases e1 : q = u1
    · rw [e1]
      exact hβω p u1 d1 h1
    by_cases e2 : q = u2
    · rw [e2]
      exact hβω p u2 d2 h2
    exact (deg_two A hsep hD hpart p u1 u2 q hp (hVA (hβs p u1 h1).2.1)
      (hVA (hβs p u2 h2).2.1) hq d1 d2 hpq hne (Ne.symm e1) (Ne.symm e2)).elim
  · -- the two unit edges at `v` are not parallel, so some diametral stress must balance them
    intro v hv
    by_contra hno
    push Not at hno
    have hD1 : diam (A : Set ℝ²) ≠ 1 := by
      intro h
      rw [h] at hD
      norm_num at hD
    obtain ⟨u1, u2, hne, h1, d1, h2, d2⟩ := htwo v hv
    have hvA := hVA hv
    have hu1 := hVA (hβs v u1 h1).2.1
    have hu2V := (hβs v u2 h2).2.1
    have hu2 := hVA hu2V
    have d1' : dist u1 v = 1 := by
      rw [dist_comm]
      exact d1
    have hu2v : u2 ≠ v := by
      intro h
      rw [h, dist_self] at d2
      norm_num at d2
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ² → ℝ, ∀ q, κ q =
        (u1 0 - v 0) * (q 1 - v 1) - (u1 1 - v 1) * (q 0 - v 0) := ⟨_, fun _ => rfl⟩
    have s := side A hsep hD v u1 hvA hu1 d1 (hWV v hv) (hpart u1 hu1 v hvA d1') u2 u2
      hu2 hu2 hu2v (Ne.symm hne) hu2v (Ne.symm hne)
    rw [← hκ u2] at s
    have hX := heq v hv (WithLp.toLp 2 ![-(u1 1 - v 1), u1 0 - v 0])
    have hin : ∀ q : ℝ²,
        ⟪v - q, (WithLp.toLp 2 ![-(u1 1 - v 1), u1 0 - v 0] : ℝ²)⟫_ℝ = -κ q := by
      intro q
      rw [inner_coord, hκ]
      simp
      ring
    simp only [hin] at hX
    rw [Finset.sum_eq_single u2 ?_ (fun h => absurd hu2V h), if_pos d2, one_mul] at hX
    · rcases mul_eq_zero.mp hX with h | h
      · exact h2 h
      · have h' : κ u2 = 0 := by linarith
        rw [h'] at s
        simp at s
    · intro q _ hq2
      by_cases hq1 : q = u1
      · have hκu : κ u1 = 0 := by
          rw [hκ]
          ring
        rw [hq1, hκu]
        simp
      · have hβq : β v q = 0 := by
          by_contra hβq
          have hqA := hVA (hβs v q hβq).2.1
          by_cases dq : dist v q = 1
          · exact deg_two A hsep hD hpart v u1 u2 q hvA hu1 hu2 hqA d1 d2 dq hne
              (Ne.symm hq1) (Ne.symm hq2)
          · exact hβl v q dq hβq (hno q hqA)
        rw [hβq, zero_mul]
  · obtain ⟨p0, q0, hpq0⟩ := hβne
    refine rim_cycle A V hV hsep hD h3 hrim ⟨p0, (hβs p0 q0 hpq0).1⟩ ?_
    intro v hv
    obtain ⟨u1, u2, hne, h1, d1, h2, d2⟩ := htwo v hv
    exact ⟨u1, hVA (hβs v u1 h1).2.1, u2, hVA (hβs v u2 h2).2.1, hne, d1, d2⟩

-- ## The rim polygon: orientation, lens of a diameter, partners

lemma plucker_pos (a0 a1 b0 b1 c0 c1 e0 e1 : ℝ)
    (hab : 0 < a0 * b1 - a1 * b0) (hbc : 0 < b0 * c1 - b1 * c0)
    (hea : 0 ≤ e0 * a1 - e1 * a0) (heb : 0 < e0 * b1 - e1 * b0) (hec : 0 < e0 * c1 - e1 * c0) :
    0 < a0 * c1 - a1 * c0 := by
  have key : (a0 * c1 - a1 * c0) * (e0 * b1 - e1 * b0)
      = (a0 * b1 - a1 * b0) * (e0 * c1 - e1 * c0) + (e0 * a1 - e1 * a0) * (b0 * c1 - b1 * c0) := by
    ring
  have hpos : 0 < (a0 * c1 - a1 * c0) * (e0 * b1 - e1 * b0) := by
    rw [key]
    exact add_pos_of_pos_of_nonneg (mul_pos hab hec) (mul_nonneg hea hbc.le)
  by_contra h
  push Not at h
  linarith [mul_nonneg (neg_nonneg.mpr h) heb.le]

/-- Vertices of the rim in cyclic order are in strictly counterclockwise position. -/
lemma ccw (c : ℕ → ℝ²) (m : ℕ)
    (hne : ∀ i j, i < j → j < i + m → c i ≠ c j)
    (hside : ∀ i j, c j ≠ c i → c j ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < i + m) :
    0 < (c j 0 - c i 0) * (c k 1 - c i 1) - (c j 1 - c i 1) * (c k 0 - c i 0) := by
  have hE : ∀ x, i + 1 < x → x < i + m →
      0 < (c (i + 1) 0 - c i 0) * (c x 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c x 0 - c i 0) :=
    fun x h1 h2 => hside i x (hne i x (by omega) h2).symm (hne (i + 1) x h1 (by omega)).symm
  have hC : ∀ x, i < x → x + 1 < i + m →
      0 < (c x 0 - c i 0) * (c (x + 1) 1 - c i 1) - (c x 1 - c i 1) * (c (x + 1) 0 - c i 0) := by
    intro x h1 h2
    have h := hside x i (hne i x h1 (by omega)) (hne i (x + 1) (by omega) h2)
    linarith
  obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - j - 1, by omega⟩
  clear hjk
  induction d with
  | zero => exact hC j hij hk
  | succ d ih =>
    have hea : 0 ≤ (c (i + 1) 0 - c i 0) * (c j 1 - c i 1)
        - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0) := by
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact (hE j h (by omega)).le
      · have e : j = i + 1 := by omega
        rw [e]
        exact le_of_eq (by ring)
    exact plucker_pos _ _ _ _ _ _ _ _ (ih (by omega)) (hC (j + 1 + d) (by omega) (by omega)) hea
      (hE (j + 1 + d) (by omega) (by omega)) (hE (j + 1 + d + 1) (by omega) (by omega))

/-- Coordinates scaled by the diameter (`E = D ^ 2`): two points of the lens of a diameter
strictly on the same side of it are closer than the diameter. -/
lemma lens (E X1 Y1 X2 Y2 : ℝ) (hE : 0 < E)
    (h1 : X1 ^ 2 + Y1 ^ 2 ≤ E ^ 2) (h1' : (E - X1) ^ 2 + Y1 ^ 2 ≤ E ^ 2)
    (h2 : X2 ^ 2 + Y2 ^ 2 ≤ E ^ 2) (h2' : (E - X2) ^ 2 + Y2 ^ 2 ≤ E ^ 2)
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) : (X1 - X2) ^ 2 + (Y1 - Y2) ^ 2 < E ^ 2 := by
  have aux : ∀ X1 Y1 X2 Y2 : ℝ, X1 ^ 2 + Y1 ^ 2 ≤ E ^ 2 → (E - X1) ^ 2 + Y1 ^ 2 ≤ E ^ 2 →
      X2 ^ 2 + Y2 ^ 2 ≤ E ^ 2 → (E - X2) ^ 2 + Y2 ^ 2 ≤ E ^ 2 → 0 < Y2 → Y2 ≤ Y1 →
      (X1 - X2) ^ 2 + (Y1 - Y2) ^ 2 < E ^ 2 := by
    intro X1 Y1 X2 Y2 h1 h1' h2 h2' hY2 hle
    have hX2 : 0 < X2 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg hE.le (neg_nonneg.mpr h), mul_pos hY2 hY2, sq_nonneg X2]
    have hX2' : X2 < E := by
      by_contra h
      push Not at h
      nlinarith [mul_pos hY2 hY2, mul_nonneg (sub_nonneg.mpr h) (add_pos hE hX2).le]
    have hy : (Y1 - Y2) ^ 2 < Y1 ^ 2 := by
      nlinarith [mul_pos hY2 hY2, mul_nonneg hY2.le (sub_nonneg.mpr hle)]
    have hx : E * (X1 - X2) ^ 2 ≤ E * (E ^ 2 - Y1 ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hX2'.le) (sub_nonneg.mpr h1),
        mul_nonneg hX2.le (sub_nonneg.mpr h1'),
        mul_nonneg (mul_nonneg hX2.le (sub_nonneg.mpr hX2'.le)) hE.le]
    have hx' := le_of_mul_le_mul_left hx hE
    linarith
  rcases le_total Y2 Y1 with h | h
  · exact aux X1 Y1 X2 Y2 h1 h1' h2 h2' hY2 h
  · have := aux X2 Y2 X1 Y1 h2 h2' h1 h1' hY1 h
    linarith

lemma no_same_side_aux (E p0 p1 q0 q1 r0 r1 s0 s1 : ℝ) (hE : 0 < E)
    (e : (p0 - q0) ^ 2 + (p1 - q1) ^ 2 = E)
    (b1 : (r0 - p0) ^ 2 + (r1 - p1) ^ 2 ≤ E) (b2 : (r0 - q0) ^ 2 + (r1 - q1) ^ 2 ≤ E)
    (b3 : (s0 - p0) ^ 2 + (s1 - p1) ^ 2 ≤ E) (b4 : (s0 - q0) ^ 2 + (s1 - q1) ^ 2 ≤ E)
    (hr : 0 < (q0 - p0) * (r1 - p1) - (q1 - p1) * (r0 - p0))
    (hs : 0 < (q0 - p0) * (s1 - p1) - (q1 - p1) * (s0 - p0)) :
    (r0 - s0) ^ 2 + (r1 - s1) ^ 2 < E := by
  subst e
  have key := lens ((p0 - q0) ^ 2 + (p1 - q1) ^ 2)
    ((r0 - p0) * (q0 - p0) + (r1 - p1) * (q1 - p1))
    ((q0 - p0) * (r1 - p1) - (q1 - p1) * (r0 - p0))
    ((s0 - p0) * (q0 - p0) + (s1 - p1) * (q1 - p1))
    ((q0 - p0) * (s1 - p1) - (q1 - p1) * (s0 - p0)) hE
    (by linarith [mul_nonneg hE.le (sub_nonneg.mpr b1)])
    (by linarith [mul_nonneg hE.le (sub_nonneg.mpr b2)])
    (by linarith [mul_nonneg hE.le (sub_nonneg.mpr b3)])
    (by linarith [mul_nonneg hE.le (sub_nonneg.mpr b4)]) hr hs
  by_contra h
  push Not at h
  linarith [mul_nonneg hE.le (sub_nonneg.mpr h)]

/-- No two points on the same strict side of a diameter are at diametral distance. -/
lemma no_same_side (p q r s : ℝ²) (D : ℝ) (hD : 0 < D) (hpq : dist p q = D)
    (hrp : dist r p ≤ D) (hrq : dist r q ≤ D) (hsp : dist s p ≤ D) (hsq : dist s q ≤ D)
    (hr : 0 < (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0))
    (hs : 0 < (q 0 - p 0) * (s 1 - p 1) - (q 1 - p 1) * (s 0 - p 0)) : dist r s < D := by
  have e := dist_sq p q
  rw [hpq] at e
  have b1 := pow_le_pow_left₀ dist_nonneg hrp 2
  have b2 := pow_le_pow_left₀ dist_nonneg hrq 2
  have b3 := pow_le_pow_left₀ dist_nonneg hsp 2
  have b4 := pow_le_pow_left₀ dist_nonneg hsq 2
  rw [dist_sq] at b1 b2 b3 b4
  have key := no_same_side_aux (D ^ 2) (p 0) (p 1) (q 0) (q 1) (r 0) (r 1) (s 0) (s 1)
    (by positivity) e.symm b1 b2 b3 b4 hr hs
  rw [← dist_sq] at key
  exact lt_of_pow_lt_pow_left₀ 2 hD.le key

/-- Two vertices strictly inside the same arc of a diameter are closer than the diameter. -/
lemma same_arc (c : ℕ → ℝ²) (m : ℕ) (D : ℝ) (hD : 0 < D)
    (hne : ∀ i j, i < j → j < i + m → c i ≠ c j)
    (hside : ∀ i j, c j ≠ c i → c j ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (hle : ∀ i j, dist (c i) (c j) ≤ D)
    (a b y z : ℕ) (hab : b < a + m) (hd : dist (c a) (c b) = D)
    (hy : a < y) (hy' : y < b) (hz : a < z) (hz' : z < b) : dist (c y) (c z) < D := by
  have h1 := ccw c m hne hside a y b hy hy' hab
  have h2 := ccw c m hne hside a z b hz hz' hab
  exact no_same_side (c b) (c a) (c y) (c z) D hD (by rw [dist_comm]; exact hd) (hle _ _)
    (hle _ _) (hle _ _) (hle _ _) (by linarith) (by linarith)

/-- The diametral partners of a rim vertex are consecutive vertices of the rim. -/
lemma partner_interval (c : ℕ → ℝ²) (m : ℕ) (D : ℝ) (hD : 0 < D)
    (hper : ∀ i, c (i + m) = c i)
    (hne : ∀ i j, i < j → j < i + m → c i ≠ c j)
    (hside : ∀ i j, c j ≠ c i → c j ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (hle : ∀ i j, dist (c i) (c j) ≤ D)
    (hpart : ∀ i, ∃ j, i < j ∧ j < i + m ∧ dist (c i) (c j) = D)
    (i j k l : ℕ) (hij : i < j) (hjk : j ≤ k) (hkl : k ≤ l) (hl : l < i + m)
    (h1 : dist (c i) (c j) = D) (h2 : dist (c i) (c l) = D) : dist (c i) (c k) = D := by
  rcases Nat.eq_or_lt_of_le hjk with e | hjk'
  · rw [← e]
    exact h1
  rcases Nat.eq_or_lt_of_le hkl with e | hkl'
  · rw [e]
    exact h2
  obtain ⟨y, hy1, hy2, hy3⟩ := hpart k
  rcases Nat.lt_trichotomy y (i + m) with h | h | h
  · have := same_arc c m D hD hne hside hle j (i + m) k y (by omega)
      (by rw [hper, dist_comm]; exact h1) hjk' (by omega) (by omega) h
    linarith
  · rw [h, hper, dist_comm] at hy3
    exact hy3
  · have e : c (y - m) = c y := by
      have := hper (y - m)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.symm
    have := same_arc c m D hD hne hside hle i l (y - m) k hl h2 (by omega) (by omega)
      (by omega) hkl'
    rw [e, dist_comm] at this
    linarith

-- ## Virial identity and the turn of the rim

/-- The turn at a rim vertex `v` with unit neighbours `a`, `b` and a diametral partner `q`. -/
lemma rim_angle (a v b q : ℝ²) (D : ℝ) (hD : 0 < D) (hva : dist v a = 1) (hvb : dist v b = 1)
    (hvq : dist v q = D) (haq : dist a q ≤ D) (hbq : dist b q ≤ D) :
    ⟪v - a, b - v⟫_ℝ ≤ 1 - 1 / (2 * D ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = a - v := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = b - v := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = q - v := ⟨_, rfl⟩
  have nx : ‖x‖ = 1 := by rw [hx, ← dist_eq_norm, dist_comm]; exact hva
  have ny : ‖y‖ = 1 := by rw [hy, ← dist_eq_norm, dist_comm]; exact hvb
  have nz : ‖z‖ = D := by rw [hz, ← dist_eq_norm, dist_comm]; exact hvq
  have hxz : ‖x - z‖ ≤ D := by
    have h : x - z = a - q := by rw [hx, hz]; abel
    rw [h, ← dist_eq_norm]; exact haq
  have hyz : ‖y - z‖ ≤ D := by
    have h : y - z = b - q := by rw [hy, hz]; abel
    rw [h, ← dist_eq_norm]; exact hbq
  have ixz : 1 / 2 ≤ ⟪x, z⟫_ℝ := by
    have h := norm_sub_sq_real x z
    have h' : ‖x - z‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxz 2
    rw [nx, nz] at h; linarith
  have iyz : 1 / 2 ≤ ⟪y, z⟫_ℝ := by
    have h := norm_sub_sq_real y z
    have h' : ‖y - z‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyz 2
    rw [ny, nz] at h; linarith
  have cs : ⟪x + y, z⟫_ℝ ≤ ‖x + y‖ * ‖z‖ := real_inner_le_norm _ _
  have hs : 1 ≤ ‖x + y‖ * D := by rw [inner_add_left, nz] at cs; linarith
  have n2 : ‖x + y‖ ^ 2 = 2 + 2 * ⟪x, y⟫_ℝ := by rw [norm_add_sq_real, nx, ny]; ring
  have key : 1 ≤ (2 + 2 * ⟪x, y⟫_ℝ) * D ^ 2 := by
    have h : (1 : ℝ) ≤ (‖x + y‖ * D) ^ 2 := by nlinarith
    rw [← n2]; nlinarith
  have hg : ⟪v - a, b - v⟫_ℝ = -⟪x, y⟫_ℝ := by
    rw [hx, hy, ← inner_neg_left, neg_sub]
  have hD2 : 0 < 2 * D ^ 2 := by positivity
  have h3 : 1 / (2 * D ^ 2) ≤ 1 + ⟪x, y⟫_ℝ := by
    rw [div_le_iff₀ hD2]; nlinarith
  rw [hg]; linarith

lemma virial_aux (A : Finset ℝ²) (r : ℝ) (w : ℝ² → ℝ² → ℝ) (hw : ∀ p q, w p q = w q p)
    (hs : ∀ p ∈ A, ∀ q ∈ A, w p q ≠ 0 → dist p q = r) :
    2 * ∑ p ∈ A, ⟪∑ q ∈ A, w p q • (p - q), p⟫_ℝ = r ^ 2 * ∑ p ∈ A, ∑ q ∈ A, w p q := by
  have h1 : ∑ p ∈ A, ⟪∑ q ∈ A, w p q • (p - q), p⟫_ℝ
      = ∑ p ∈ A, ∑ q ∈ A, w p q * ⟪p - q, p⟫_ℝ := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_inner]
    exact Finset.sum_congr rfl fun q _ => real_inner_smul_left _ _ _
  have h2 : ∑ p ∈ A, ∑ q ∈ A, w p q * ⟪p - q, p⟫_ℝ
      = ∑ p ∈ A, ∑ q ∈ A, w p q * ⟪q - p, q⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hw q p]
  have h3 : 2 * ∑ p ∈ A, ∑ q ∈ A, w p q * ⟪p - q, p⟫_ℝ
      = ∑ p ∈ A, ∑ q ∈ A, (w p q * ⟪p - q, p⟫_ℝ + w p q * ⟪q - p, q⟫_ℝ) := by
    simp only [Finset.sum_add_distrib]
    rw [← h2]; ring
  rw [h1, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases h : w p q = 0
  · simp [h]
  · have hd := hs p hp q hq h
    have e : ⟪p - q, p⟫_ℝ + ⟪q - p, q⟫_ℝ = dist p q ^ 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← neg_sub p q, inner_neg_left,
        ← sub_eq_add_neg, ← inner_sub_right]
    rw [← mul_add, e, hd]; ring

/-- Virial identity: the unit-pair weights of an equilibrium stress sum to `D ^ 2` times the
diametral weights. -/
theorem virial (A : Finset ℝ²) (D : ℝ) (ω lam : ℝ² → ℝ² → ℝ)
    (hω : ∀ p q, ω p q = ω q p) (hωs : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1)
    (hl : ∀ p q, lam p q = lam q p) (hls : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D)
    (hbal : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q)) :
    ∑ p ∈ A, ∑ q ∈ A, ω p q = D ^ 2 * ∑ p ∈ A, ∑ q ∈ A, lam p q := by
  have h1 := virial_aux A 1 ω hω hωs
  have h2 := virial_aux A D lam hl hls
  have h3 : ∑ p ∈ A, ⟪∑ q ∈ A, ω p q • (p - q), p⟫_ℝ
      = ∑ p ∈ A, ⟪∑ q ∈ A, lam p q • (p - q), p⟫_ℝ :=
    Finset.sum_congr rfl fun p hp => by rw [hbal p hp]
  rw [h3, h2] at h1
  linarith

-- ## From the cycle of `rim_structure` to an abstract polygon

/-- The cycle of `rim_structure` as a polygon indexed by `ℕ`: distinct vertices within a
period, counterclockwise sides, all distances at most the diameter, a partner for every
vertex. -/
lemma rim_polygon (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hD : 2 ≤ diam (A : Set ℝ²)) (hm : 0 < V.card)
    (c : ℕ → ℝ²) (hper : ∀ i, c (i + V.card) = c i)
    (himg : (Finset.range V.card).image c = V)
    (hside : ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0)) :
    (∀ i j, i < j → j < i + V.card → c i ≠ c j) ∧
    (∀ i j, c j ≠ c i → c j ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0)) ∧
    (∀ i j, dist (c i) (c j) ≤ diam (A : Set ℝ²)) ∧
    (∀ i, ∃ j, i < j ∧ j < i + V.card ∧ dist (c i) (c j) = diam (A : Set ℝ²)) := by
  have hmul : ∀ i k, c (i + k * V.card) = c i := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hmod : ∀ t, c (t % V.card) = c t := by
    intro t
    have h := hmul (t % V.card) (t / V.card)
    rw [Nat.mod_add_div'] at h
    exact h.symm
  have hmem : ∀ i, c i ∈ V := by
    intro i
    rw [← himg, ← hmod i]
    exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt _ hm))
  have hA : ∀ i, c i ∈ A := fun i => ((hV _).mp (hmem i)).1
  have hinj : Set.InjOn c (Finset.range V.card : Set ℕ) :=
    Finset.card_image_iff.mp (by rw [himg, Finset.card_range])
  have hne : ∀ i j, i < j → j < i + V.card → c i ≠ c j := by
    intro i j hij hj h
    have h' : i % V.card = j % V.card :=
      hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hm)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hm))) (by rw [hmod, hmod, h])
    have h0 := Nat.sub_mod_eq_zero_of_mod_eq h'.symm
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega
  have hrep : ∀ t i, ∃ j, i ≤ j ∧ j < i + V.card ∧ c j = c t := by
    intro t i
    induction i with
    | zero => exact ⟨t % V.card, Nat.zero_le _, by simpa using Nat.mod_lt t hm, hmod t⟩
    | succ i ih =>
      obtain ⟨j, h1, h2, h3⟩ := ih
      rcases Nat.eq_or_lt_of_le h1 with e | h
      · exact ⟨i + V.card, by omega, by omega, by rw [hper, e]; exact h3⟩
      · exact ⟨j, h, by omega, h3⟩
  refine ⟨hne, fun i j => (hside i).2 (c j) (hA j), fun i j =>
    dist_le_diam_of_mem A.finite_toSet.isBounded (hA i) (hA j), ?_⟩
  intro i
  obtain ⟨q, hqA, hq⟩ := ((hV _).mp (hmem i)).2
  have hqV : q ∈ V := (hV q).mpr ⟨hqA, c i, hA i, by rw [dist_comm]; exact hq⟩
  rw [← himg] at hqV
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hqV
  obtain ⟨j, h1, h2, h3⟩ := hrep t i
  refine ⟨j, ?_, h2, by rw [h3]; exact hq⟩
  rcases Nat.eq_or_lt_of_le h1 with e | h
  · rw [← h3, ← e, dist_self] at hq
    linarith
  · exact h

-- ## The caliper walk: squeeze of the diameter

/-- A diameter of the rim skips at least one vertex on both sides. -/
lemma diam_gap (c : ℕ → ℝ²) (m : ℕ) (D : ℝ) (hD : 2 ≤ D) (hper : ∀ i, c (i + m) = c i)
    (hunit : ∀ i, dist (c i) (c (i + 1)) = 1) (a b : ℕ) (hab : a < b) (hba : b < a + m)
    (hd : dist (c a) (c b) = D) : a + 1 < b ∧ b + 1 < a + m := by
  constructor
  · by_contra h
    have e : b = a + 1 := by omega
    rw [e, hunit] at hd
    linarith
  · by_contra h
    have e : b + 1 = a + m := by omega
    have h1 := hunit b
    rw [e, hper, dist_comm, hd] at h1
    linarith

/-- Static caliper step: next to a diameter `(a, b)` one of `(a + 1, b)`, `(a, b + 1)`,
`(a + 1, b + 1)` is a diameter. -/
lemma static_K (c : ℕ → ℝ²) (m : ℕ) (D : ℝ) (hD : 2 ≤ D)
    (hper : ∀ i, c (i + m) = c i)
    (hne : ∀ i j, i < j → j < i + m → c i ≠ c j)
    (hside : ∀ i j, c j ≠ c i → c j ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (hle : ∀ i j, dist (c i) (c j) ≤ D)
    (hunit : ∀ i, dist (c i) (c (i + 1)) = 1)
    (hpart : ∀ i, ∃ j, i < j ∧ j < i + m ∧ dist (c i) (c j) = D)
    (a b : ℕ) (hab : a < b) (hba : b < a + m) (hd : dist (c a) (c b) = D) :
    dist (c (a + 1)) (c b) = D ∨ dist (c a) (c (b + 1)) = D ∨
      dist (c (a + 1)) (c (b + 1)) = D := by
  have hD0 : 0 < D := by linarith
  obtain ⟨hb1, hb2⟩ := diam_gap c m D hD hper hunit a b hab hba hd
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2, n3⟩ := hno
  obtain ⟨y, hy1, hy2, hy3⟩ := hpart (a + 1)
  have hyb : b + 1 < y := by
    by_contra h
    rcases Nat.lt_or_ge y b with h' | h'
    · have := same_arc c m D hD0 hne hside hle a b (a + 1) y hba hd (by omega) hb1 (by omega) h'
      linarith
    · rcases Nat.eq_or_lt_of_le h' with e | h''
      · rw [← e] at hy3
        exact n1 hy3
      · have e : y = b + 1 := by omega
        rw [e] at hy3
        exact n3 hy3
  obtain ⟨z, hz1, hz2, hz3⟩ := hpart (b + 1)
  rcases Nat.lt_trichotomy z (a + m) with h | h | h
  · have := same_arc c m D hD0 hne hside hle b (a + m) (b + 1) z (by omega)
      (by rw [hper, dist_comm]; exact hd) (by omega) hb2 (by omega) h
    linarith
  · rw [h, hper, dist_comm] at hz3
    exact n2 hz3
  · have e : c (z - m) = c z := by
      have := hper (z - m)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.symm
    rw [← e] at hz3
    rcases Nat.lt_trichotomy (z - m) (a + 1) with h1 | h1 | h1
    · omega
    · rw [h1, dist_comm] at hz3
      exact n3 hz3
    · rcases Nat.lt_or_ge (z - m) b with h2 | h2
      · have := same_arc c m D hD0 hne hside hle (a + 1) y (z - m) (b + 1) hy2 hy3 h1
          (by omega) (by omega) hyb
        rw [dist_comm] at this
        linarith
      · have e2 : z - m = b := by omega
        rw [e2, dist_comm, hunit] at hz3
        linarith

/-- The next diameter of the caliper walk from the diameter `(i, j)` to `(j, i + m)`. -/
lemma caliper_next (c : ℕ → ℝ²) (m : ℕ) (D : ℝ) (hD : 2 ≤ D)
    (hper : ∀ i, c (i + m) = c i)
    (hne : ∀ i j, i < j → j < i + m → c i ≠ c j)
    (hside : ∀ i j, c j ≠ c i → c j ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (hle : ∀ i j, dist (c i) (c j) ≤ D)
    (hunit : ∀ i, dist (c i) (c (i + 1)) = 1)
    (hpart : ∀ i, ∃ j, i < j ∧ j < i + m ∧ dist (c i) (c j) = D)
    (i j : ℕ) (hij : i < j) (hji : j < i + m) (h0 : dist (c i) (c j) = D)
    (a b : ℕ) (haj : a ≤ j) (hbi : b ≤ i + m) (hab : a < b) (hba : b < a + m)
    (hd : dist (c a) (c b) = D) (hend : a + b < j + (i + m)) :
    ∃ a' b', ((a' = a + 1 ∧ b' = b) ∨ (a' = a ∧ b' = b + 1) ∨ (a' = a + 1 ∧ b' = b + 1)) ∧
      a' ≤ j ∧ b' ≤ i + m ∧ dist (c a') (c b') = D := by
  have hD0 : 0 < D := by linarith
  rcases Nat.eq_or_lt_of_le haj with e | haj'
  · have h := partner_interval c m D hD0 hper hne hside hle hpart j b (b + 1) (i + m)
      (by omega) (by omega) (by omega) (by omega) (by rw [← e]; exact hd)
      (by rw [hper, dist_comm]; exact h0)
    exact ⟨a, b + 1, Or.inr (Or.inl ⟨rfl, rfl⟩), haj, by omega, by rw [e]; exact h⟩
  rcases Nat.eq_or_lt_of_le hbi with e | hbi'
  · have hia : dist (c i) (c a) = D := by
      rw [e, hper, dist_comm] at hd
      exact hd
    have hi' : i < a := by
      by_contra h
      have e' : a = i := by omega
      rw [e', dist_self] at hia
      linarith
    have h := partner_interval c m D hD0 hper hne hside hle hpart i a (a + 1) j hi'
      (by omega) (by omega) hji hia h0
    exact ⟨a + 1, b, Or.inl ⟨rfl, rfl⟩, by omega, hbi, by rw [e, hper, dist_comm]; exact h⟩
  rcases static_K c m D hD hper hne hside hle hunit hpart a b hab hba hd with h | h | h
  · exact ⟨a + 1, b, Or.inl ⟨rfl, rfl⟩, by omega, hbi, h⟩
  · exact ⟨a, b + 1, Or.inr (Or.inl ⟨rfl, rfl⟩), haj, by omega, h⟩
  · exact ⟨a + 1, b + 1, Or.inr (Or.inr ⟨rfl, rfl⟩), by omega, by omega, h⟩

/-- Polar form of the rotation between two vectors of length `D` with nonnegative cross
product and a prescribed range of the inner product. -/
lemma rot_between (D w0 w1 v0 v1 lo hi : ℝ) (hD : 0 < D)
    (hw : w0 ^ 2 + w1 ^ 2 = D ^ 2) (hv : v0 ^ 2 + v1 ^ 2 = D ^ 2)
    (hY : 0 ≤ w0 * v1 - w1 * v0) (hlo : lo ≤ π) (hhi : 0 ≤ hi)
    (h1 : D ^ 2 * Real.cos hi ≤ w0 * v0 + w1 * v1)
    (h2 : w0 * v0 + w1 * v1 ≤ D ^ 2 * Real.cos lo) :
    ∃ ρ, lo ≤ ρ ∧ ρ ≤ hi ∧ w0 * v0 + w1 * v1 = D ^ 2 * Real.cos ρ ∧
      w0 * v1 - w1 * v0 = D ^ 2 * Real.sin ρ := by
  have hD2 : 0 < D ^ 2 := by positivity
  obtain ⟨X, hX⟩ : ∃ X, X = w0 * v0 + w1 * v1 := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = w0 * v1 - w1 * v0 := ⟨_, rfl⟩
  have hL : X ^ 2 + Y ^ 2 = (D ^ 2) ^ 2 := by
    have : X ^ 2 + Y ^ 2 = (w0 ^ 2 + w1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by
      rw [hX, hYd]
      ring
    rw [this, hw, hv]
    ring
  rw [← hX] at h1 h2 ⊢
  rw [← hYd] at hY ⊢
  have hXb := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg Y] : X ^ 2 ≤ (D ^ 2) ^ 2) hD2.le
  have c1 : -1 ≤ X / D ^ 2 := by
    rw [le_div_iff₀ hD2]
    linarith [hXb.1]
  have c2 : X / D ^ 2 ≤ 1 := by
    rw [div_le_iff₀ hD2]
    linarith [hXb.2]
  have hc : Real.cos (Real.arccos (X / D ^ 2)) = X / D ^ 2 := Real.cos_arccos c1 c2
  have hs : Real.sin (Real.arccos (X / D ^ 2)) = Y / D ^ 2 := by
    rw [Real.sin_arccos]
    have : 1 - (X / D ^ 2) ^ 2 = (Y / D ^ 2) ^ 2 := by
      field_simp
      linarith
    rw [this, Real.sqrt_sq (div_nonneg hY hD2.le)]
  have eX : X = D ^ 2 * Real.cos (Real.arccos (X / D ^ 2)) := by
    rw [hc]
    field_simp
  have eY : Y = D ^ 2 * Real.sin (Real.arccos (X / D ^ 2)) := by
    rw [hs]
    field_simp
  refine ⟨Real.arccos (X / D ^ 2), ?_, ?_, eX, eY⟩
  · by_contra hh
    push Not at hh
    have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hlo hh
    have h4 := mul_lt_mul_of_pos_left h3 hD2
    linarith
  · by_contra hh
    push Not at hh
    have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi hhi (Real.arccos_le_pi _) hh
    have h4 := mul_lt_mul_of_pos_left h3 hD2
    linarith

/-- Composition of two rotations given in polar form. -/
lemma rot_compose (D w0 w1 v0 v1 t0 t1 ρ θ : ℝ) (hD : 0 < D) (hv : v0 ^ 2 + v1 ^ 2 = D ^ 2)
    (h1 : w0 * v0 + w1 * v1 = D ^ 2 * Real.cos ρ) (h2 : w0 * v1 - w1 * v0 = D ^ 2 * Real.sin ρ)
    (h3 : v0 * t0 + v1 * t1 = D ^ 2 * Real.cos θ) (h4 : v0 * t1 - v1 * t0 = D ^ 2 * Real.sin θ) :
    w0 * t0 + w1 * t1 = D ^ 2 * Real.cos (ρ + θ) ∧
      w0 * t1 - w1 * t0 = D ^ 2 * Real.sin (ρ + θ) := by
  have hD2 : D ^ 2 ≠ 0 := by positivity
  rw [Real.cos_add, Real.sin_add]
  constructor
  · have e : (w0 * t0 + w1 * t1) * D ^ 2 = (w0 * v0 + w1 * v1) * (v0 * t0 + v1 * t1)
        - (w0 * v1 - w1 * v0) * (v0 * t1 - v1 * t0) := by
      rw [← hv]
      ring
    rw [h1, h2, h3, h4] at e
    have e' : (w0 * t0 + w1 * t1) * D ^ 2
        = D ^ 2 * (Real.cos ρ * Real.cos θ - Real.sin ρ * Real.sin θ) * D ^ 2 := by
      rw [e]
      ring
    exact mul_right_cancel₀ hD2 e'
  · have e : (w0 * t1 - w1 * t0) * D ^ 2 = (w0 * v0 + w1 * v1) * (v0 * t1 - v1 * t0)
        + (w0 * v1 - w1 * v0) * (v0 * t0 + v1 * t1) := by
      rw [← hv]
      ring
    rw [h1, h2, h3, h4] at e
    have e' : (w0 * t1 - w1 * t0) * D ^ 2
        = D ^ 2 * (Real.sin ρ * Real.cos θ + Real.cos ρ * Real.sin θ) * D ^ 2 := by
      rw [e]
      ring
    exact mul_right_cancel₀ hD2 e'

/-- A caliper step over one index turns by exactly `arccos (1 - 1 / (2 D^2))`, which is at
most `arcsin (1 / D)`; a step over two indices turns by between twice the former and twice
the latter. Here `s` is the number of indices. -/
lemma step_rot (D w0 w1 v0 v1 s : ℝ) (hD : 2 ≤ D)
    (hw : w0 ^ 2 + w1 ^ 2 = D ^ 2) (hv : v0 ^ 2 + v1 ^ 2 = D ^ 2)
    (hY : 0 ≤ w0 * v1 - w1 * v0)
    (hs : (s = 1 ∧ (v0 - w0) ^ 2 + (v1 - w1) ^ 2 = 1) ∨
      (s = 2 ∧ 4 - 1 / D ^ 2 ≤ (v0 - w0) ^ 2 + (v1 - w1) ^ 2 ∧
        (v0 - w0) ^ 2 + (v1 - w1) ^ 2 ≤ 4)) :
    ∃ ρ, Real.arccos (1 - 1 / (2 * D ^ 2)) * s ≤ ρ ∧ ρ ≤ Real.arcsin (1 / D) * s ∧ ρ < π ∧
      w0 * v0 + w1 * v1 = D ^ 2 * Real.cos ρ ∧ w0 * v1 - w1 * v0 = D ^ 2 * Real.sin ρ := by
  have hD0 : 0 < D := by linarith
  have hD2 : 0 < D ^ 2 := by positivity
  have hDD : 4 ≤ D ^ 2 := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / D ^ 2 := ⟨_, rfl⟩
  have huD : D ^ 2 * u = 1 := by
    rw [hu]
    field_simp
  have hu0 : 0 < u := by
    rw [hu]
    positivity
  have hu1 : u ≤ 1 / 4 := by
    rw [hu, div_le_div_iff₀ hD2 (by norm_num)]
    linarith
  have e1 : 1 / (2 * D ^ 2) = u / 2 := by
    rw [hu]
    field_simp
  have e2 : (1 / D) ^ 2 = u := by
    rw [hu]
    field_simp
  have hA : Real.cos (Real.arccos (1 - 1 / (2 * D ^ 2))) = 1 - u / 2 := by
    rw [Real.cos_arccos (by rw [e1]; linarith) (by rw [e1]; linarith), e1]
  have hAle : Real.arccos (1 - 1 / (2 * D ^ 2)) ≤ π / 2 :=
    Real.arccos_le_pi_div_two.mpr (by rw [e1]; linarith)
  have hB0 : 0 ≤ Real.arcsin (1 / D) := Real.arcsin_nonneg.mpr (by positivity)
  have hB1 : Real.arcsin (1 / D) < π / 2 :=
    Real.arcsin_lt_pi_div_two.mpr (by rw [div_lt_one hD0]; linarith)
  have hsin : Real.sin (Real.arcsin (1 / D)) = 1 / D :=
    Real.sin_arcsin (by have : (0 : ℝ) ≤ 1 / D := by positivity
                        linarith) (by rw [div_le_one hD0]; linarith)
  have hB : Real.cos (Real.arcsin (1 / D)) = √(1 - u) := by rw [Real.cos_arcsin, e2]
  have hB' : √(1 - u) ≤ 1 - u / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg u]
  have hX : w0 * v0 + w1 * v1 = D ^ 2 - ((v0 - w0) ^ 2 + (v1 - w1) ^ 2) / 2 := by linarith
  have hπ := Real.pi_pos
  rcases hs with ⟨rfl, hch⟩ | ⟨rfl, hch1, hch2⟩
  · obtain ⟨ρ, r1, r2, r3, r4⟩ := rot_between D w0 w1 v0 v1 (Real.arccos (1 - 1 / (2 * D ^ 2)))
      (Real.arcsin (1 / D)) hD0 hw hv hY (Real.arccos_le_pi _) hB0
      (by rw [hB, hX, hch]
          linarith [mul_le_mul_of_nonneg_left hB' hD2.le])
      (by rw [hA, hX, hch]
          linarith)
    exact ⟨ρ, by linarith, by linarith, by linarith, r3, r4⟩
  · have hc1 : Real.cos (Real.arccos (1 - 1 / (2 * D ^ 2)) * 2) = 2 * (1 - u / 2) ^ 2 - 1 := by
      rw [mul_comm, Real.cos_two_mul, hA]
    have hc2 : Real.cos (Real.arcsin (1 / D) * 2) = 1 - 2 * u := by
      rw [mul_comm, Real.cos_two_mul, Real.cos_sq', hsin, e2]
      ring
    have hu2 : D ^ 2 * u ^ 2 = u := by rw [pow_two u, ← mul_assoc, huD, one_mul]
    rw [← hu] at hch1
    obtain ⟨ρ, r1, r2, r3, r4⟩ := rot_between D w0 w1 v0 v1
      (Real.arccos (1 - 1 / (2 * D ^ 2)) * 2) (Real.arcsin (1 / D) * 2) hD0 hw hv hY
      (by linarith) (by linarith)
      (by rw [hc2, hX]
          linarith)
      (by rw [hc1, hX]
          linarith)
    exact ⟨ρ, r1, r2, by linarith, r3, r4⟩

/-- For a caliper step over two indices the midpoints of the two diameters are close:
`|e_a + e_b| ≤ 1 / D` for the two unit sides `e_a`, `e_b` crossed by the step. -/
lemma double_chord (D w0 w1 p0 p1 q0 q1 : ℝ)
    (hw : w0 ^ 2 + w1 ^ 2 = D ^ 2) (hp : p0 ^ 2 + p1 ^ 2 = 1) (hq : q0 ^ 2 + q1 ^ 2 = 1)
    (hw' : (w0 + p0 - q0) ^ 2 + (w1 + p1 - q1) ^ 2 = D ^ 2)
    (h1 : (w0 + p0) ^ 2 + (w1 + p1) ^ 2 ≤ D ^ 2) (h2 : (w0 - q0) ^ 2 + (w1 - q1) ^ 2 ≤ D ^ 2) :
    ((p0 + q0) ^ 2 + (p1 + q1) ^ 2) * D ^ 2 ≤ 1 := by
  obtain ⟨x, hx⟩ : ∃ x, x = (p0 + q0) ^ 2 + (p1 + q1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (w0 + (p0 - q0) / 2) * p0 + (w1 + (p1 - q1) / 2) * p1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (w0 + (p0 - q0) / 2) * (p0 + q0)
      + (w1 + (p1 - q1) / 2) * (p1 + q1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (w0 + (p0 - q0) / 2) ^ 2 + (w1 + (p1 - q1) / 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = (w0 + (p0 - q0) / 2) * (p1 + q1)
      - (w1 + (p1 - q1) / 2) * (p0 + q0) := ⟨_, rfl⟩
  have ht1 : t ≤ 1 / 2 - x / 4 := by linarith
  have ht2 : -(1 / 2 - x / 4) ≤ t := by linarith
  have hcr0 : cr * (4 - x) = 0 := by
    rw [hcr, hx]
    linear_combination (((p0 - q0) * (p1 + q1) - (p1 - q1) * (p0 + q0)) / 2) * (hw' - hw)
      + ((w0 + (p0 - q0) / 2) * (p1 - q1) - (w1 + (p1 - q1) / 2) * (p0 - q0)) * (hp - hq)
      - 2 * ((w0 + (p0 - q0) / 2) * (p1 + q1) - (w1 + (p1 - q1) / 2) * (p0 + q0)) * hp
      - 2 * ((w0 + (p0 - q0) / 2) * (p1 + q1) - (w1 + (p1 - q1) / 2) * (p0 + q0)) * hq
  have hcr1 : cr = 0 := by
    rcases mul_eq_zero.mp hcr0 with h | h
    · exact h
    · linarith
  have hs2 : s = 2 * t := by linarith
  have hN2 : N = D ^ 2 - 1 + x / 4 := by linarith
  have hlag : s ^ 2 + cr ^ 2 = N * x := by
    rw [hs, hcr, hN, hx]
    ring
  rw [hcr1, hs2, hN2] at hlag
  have hb : 0 ≤ (1 / 2 - x / 4 - t) * (t + (1 / 2 - x / 4)) :=
    mul_nonneg (by linarith) (by linarith)
  rw [← hx]
  linarith

/-- The rotation of one step of the caliper walk; `s` is the number of indices it uses. -/
lemma step_geom (c : ℕ → ℝ²) (m : ℕ) (D : ℝ) (hD : 2 ≤ D)
    (hper : ∀ i, c (i + m) = c i)
    (hne : ∀ i j, i < j → j < i + m → c i ≠ c j)
    (hside : ∀ i j, c j ≠ c i → c j ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (hle : ∀ i j, dist (c i) (c j) ≤ D)
    (hunit : ∀ i, dist (c i) (c (i + 1)) = 1)
    (a b a' b' : ℕ) (hab : a + 1 < b) (hba : b + 1 < a + m)
    (hd : dist (c a) (c b) = D) (hd' : dist (c a') (c b') = D)
    (h : (a' = a + 1 ∧ b' = b) ∨ (a' = a ∧ b' = b + 1) ∨ (a' = a + 1 ∧ b' = b + 1)) :
    ∃ ρ s : ℝ, s + (a + b : ℕ) = (a' + b' : ℕ) ∧
      Real.arccos (1 - 1 / (2 * D ^ 2)) * s ≤ ρ ∧ ρ ≤ Real.arcsin (1 / D) * s ∧ ρ < π ∧
      (c a 0 - c b 0) * (c a' 0 - c b' 0) + (c a 1 - c b 1) * (c a' 1 - c b' 1)
        = D ^ 2 * Real.cos ρ ∧
      (c a 0 - c b 0) * (c a' 1 - c b' 1) - (c a 1 - c b 1) * (c a' 0 - c b' 0)
        = D ^ 2 * Real.sin ρ := by
  have hD0 : 0 < D := by linarith
  have ew := dist_sq (c a) (c b)
  rw [hd] at ew
  have ev := dist_sq (c a') (c b')
  rw [hd'] at ev
  have ua := dist_sq (c a) (c (a + 1))
  rw [hunit a] at ua
  have ub := dist_sq (c b) (c (b + 1))
  rw [hunit b] at ub
  have hYa := ccw c m hne hside a (a + 1) b (by omega) hab (by omega)
  have hYb := ccw c m hne hside b (b + 1) (a + m) (by omega) hba (by omega)
  rw [hper] at hYb
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2] at ev ⊢
    obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := step_rot D (c a 0 - c b 0) (c a 1 - c b 1)
      (c (a + 1) 0 - c b 0) (c (a + 1) 1 - c b 1) 1 hD (by linarith) (by linarith)
      (by linarith) (Or.inl ⟨rfl, by linarith⟩)
    exact ⟨ρ, 1, by push_cast; ring, r1, r2, r3, r4, r5⟩
  · rw [e1, e2] at ev ⊢
    obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := step_rot D (c a 0 - c b 0) (c a 1 - c b 1)
      (c a 0 - c (b + 1) 0) (c a 1 - c (b + 1) 1) 1 hD (by linarith) (by linarith)
      (by linarith) (Or.inl ⟨rfl, by linarith⟩)
    exact ⟨ρ, 1, by push_cast; ring, r1, r2, r3, r4, r5⟩
  · rw [e1, e2] at ev ⊢
    have b1 := pow_le_pow_left₀ dist_nonneg (hle (a + 1) b) 2
    have b2 := pow_le_pow_left₀ dist_nonneg (hle a (b + 1)) 2
    rw [dist_sq] at b1 b2
    have hdc := double_chord D (c a 0 - c b 0) (c a 1 - c b 1) (c (a + 1) 0 - c a 0)
      (c (a + 1) 1 - c a 1) (c (b + 1) 0 - c b 0) (c (b + 1) 1 - c b 1) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hdc' : (c (a + 1) 0 - c a 0 + (c (b + 1) 0 - c b 0)) ^ 2
        + (c (a + 1) 1 - c a 1 + (c (b + 1) 1 - c b 1)) ^ 2 ≤ 1 / D ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact hdc
    have hn0 := sq_nonneg (c (a + 1) 0 - c a 0 + (c (b + 1) 0 - c b 0))
    have hn1 := sq_nonneg (c (a + 1) 1 - c a 1 + (c (b + 1) 1 - c b 1))
    obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := step_rot D (c a 0 - c b 0) (c a 1 - c b 1)
      (c (a + 1) 0 - c (b + 1) 0) (c (a + 1) 1 - c (b + 1) 1) 2 hD (by linarith) (by linarith)
      (by linarith) (Or.inr ⟨rfl, by linarith, by linarith⟩)
    exact ⟨ρ, 2, by push_cast; ring, r1, r2, r3, r4, r5⟩

/-- The walk never turns by more than a half turn in total. -/
lemma no_wrap (c : ℕ → ℝ²) (m : ℕ)
    (hper : ∀ i, c (i + m) = c i)
    (hne : ∀ i j, i < j → j < i + m → c i ≠ c j)
    (hside : ∀ i j, c j ≠ c i → c j ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (i j a b : ℕ) (hij : i < j) (hji : j < i + m)
    (ha : i ≤ a) (haj : a ≤ j) (hb : j ≤ b) (hbi : b ≤ i + m) :
    0 ≤ (c a 0 - c b 0) * (c j 1 - c i 1) - (c a 1 - c b 1) * (c j 0 - c i 0) := by
  have h1 : 0 ≤ (c a 0 - c i 0) * (c j 1 - c i 1) - (c a 1 - c i 1) * (c j 0 - c i 0) := by
    rcases Nat.eq_or_lt_of_le ha with e | h
    · rw [← e]
      exact le_of_eq (by ring)
    rcases Nat.eq_or_lt_of_le haj with e | h'
    · rw [e]
      exact le_of_eq (by ring)
    exact (ccw c m hne hside i a j h h' hji).le
  have h2 : 0 ≤ (c j 0 - c i 0) * (c b 1 - c i 1) - (c j 1 - c i 1) * (c b 0 - c i 0) := by
    rcases Nat.eq_or_lt_of_le hb with e | h
    · rw [← e]
      exact le_of_eq (by ring)
    rcases Nat.eq_or_lt_of_le hbi with e | h'
    · rw [e, hper]
      exact le_of_eq (by ring)
    exact (ccw c m hne hside i j b hij h h').le
  linarith

/-- The caliper walk from the diameter `(i, j)` to `(j, i + m)`: from a diameter `(a, b)` with
`k` indices left the direction still turns by an angle between `k * arccos (1 - 1 / (2 D^2))`
and `k * arcsin (1 / D)`. -/
lemma walk (c : ℕ → ℝ²) (m : ℕ) (D : ℝ) (hD : 2 ≤ D)
    (hper : ∀ i, c (i + m) = c i)
    (hne : ∀ i j, i < j → j < i + m → c i ≠ c j)
    (hside : ∀ i j, c j ≠ c i → c j ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (hle : ∀ i j, dist (c i) (c j) ≤ D)
    (hunit : ∀ i, dist (c i) (c (i + 1)) = 1)
    (hpart : ∀ i, ∃ j, i < j ∧ j < i + m ∧ dist (c i) (c j) = D)
    (i j : ℕ) (hij : i < j) (hji : j < i + m) (h0 : dist (c i) (c j) = D) (k : ℕ) :
    ∀ a b, i ≤ a → a ≤ j → j ≤ b → b ≤ i + m → dist (c a) (c b) = D →
      a + b + k = j + (i + m) →
      ∃ θ, Real.arccos (1 - 1 / (2 * D ^ 2)) * k ≤ θ ∧ θ ≤ Real.arcsin (1 / D) * k ∧ θ ≤ π ∧
        (c a 0 - c b 0) * (c j 0 - c i 0) + (c a 1 - c b 1) * (c j 1 - c i 1)
          = D ^ 2 * Real.cos θ ∧
        (c a 0 - c b 0) * (c j 1 - c i 1) - (c a 1 - c b 1) * (c j 0 - c i 0)
          = D ^ 2 * Real.sin θ := by
  have hD0 : 0 < D := by linarith
  have hD2 : 0 < D ^ 2 := by positivity
  have e0 := dist_sq (c i) (c j)
  rw [h0] at e0
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b ha haj hb hbi hd hk
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have ea : a = j := by omega
      have eb : b = i + m := by omega
      refine ⟨0, by rw [hk0]; simp, by rw [hk0]; simp, Real.pi_pos.le, ?_, ?_⟩
      · rw [ea, eb, hper, Real.cos_zero, mul_one]
        linarith
      · rw [ea, eb, hper, Real.sin_zero, mul_zero]
        ring
    · have hab : a < b := by
        by_contra h
        have e : a = b := by omega
        rw [e, dist_self] at hd
        linarith
      have hba : b < a + m := by
        by_contra h
        have e1 : a = i := by omega
        have e2 : b = i + m := by omega
        rw [e1, e2, hper, dist_self] at hd
        linarith
      obtain ⟨g1, g2⟩ := diam_gap c m D hD hper hunit a b hab hba hd
      obtain ⟨a', b', hty, h6, h7, hd'⟩ := caliper_next c m D hD hper hne hside hle hunit hpart
        i j hij hji h0 a b haj hbi hab hba hd (by omega)
      obtain ⟨ρ, s, s0, r1, r2, r3, r4, r5⟩ := step_geom c m D hD hper hne hside hle hunit
        a b a' b' g1 g2 hd hd' hty
      obtain ⟨k', hk'⟩ : ∃ k', a' + b' + k' = j + (i + m) :=
        ⟨j + (i + m) - (a' + b'), by omega⟩
      obtain ⟨θ', t1, t2, t3, t4, t5⟩ := ih k' (by omega) a' b' (by omega) h6 (by omega) h7
        hd' hk'
      have ev := dist_sq (c a') (c b')
      rw [hd'] at ev
      obtain ⟨c1, c2⟩ := rot_compose D (c a 0 - c b 0) (c a 1 - c b 1) (c a' 0 - c b' 0)
        (c a' 1 - c b' 1) (c j 0 - c i 0) (c j 1 - c i 1) ρ θ' hD0 (by linarith) r4 r5 t4 t5
      have hc : ((a + b + k : ℕ) : ℝ) = ((a' + b' + k' : ℕ) : ℝ) := by rw [hk, hk']
      push_cast at hc s0
      have hkk : (k : ℝ) = k' + s := by linarith only [hc, s0]
      refine ⟨ρ + θ', ?_, ?_, ?_, c1, c2⟩
      · rw [hkk, mul_add]
        linarith only [r1, t1]
      · rw [hkk, mul_add]
        linarith only [r2, t2]
      · have hnw := no_wrap c m hper hne hside i j a b hij hji ha haj hb hbi
        rw [c2] at hnw
        have hsin : 0 ≤ Real.sin (ρ + θ') := (mul_nonneg_iff_of_pos_left hD2).mp hnw
        by_contra h
        push Not at h
        have h2 := Real.sin_neg_of_neg_of_neg_pi_lt (x := ρ + θ' - 2 * π)
          (by linarith only [r3, t3]) (by linarith only [h])
        rw [Real.sin_sub_two_pi] at h2
        linarith only [h2, hsin]

/-- Squeeze of the diameter of a rim with `m` vertices:
`1 / (2 sin (π / 2m)) ≤ D ≤ 1 / sin (π / m)`. The lower bound is Reinhardt's inequality. -/
lemma rim_squeeze (c : ℕ → ℝ²) (m : ℕ) (D : ℝ) (hD : 2 ≤ D)
    (hper : ∀ i, c (i + m) = c i)
    (hne : ∀ i j, i < j → j < i + m → c i ≠ c j)
    (hside : ∀ i j, c j ≠ c i → c j ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (c j 1 - c i 1) - (c (i + 1) 1 - c i 1) * (c j 0 - c i 0))
    (hle : ∀ i j, dist (c i) (c j) ≤ D)
    (hunit : ∀ i, dist (c i) (c (i + 1)) = 1)
    (hpart : ∀ i, ∃ j, i < j ∧ j < i + m ∧ dist (c i) (c j) = D) :
    1 / (2 * Real.sin (π / (2 * m))) ≤ D ∧ D ≤ 1 / Real.sin (π / m) := by
  have hD0 : 0 < D := by linarith
  have hD2 : 0 < D ^ 2 := by positivity
  obtain ⟨j, hj1, hj2, hj3⟩ := hpart 0
  obtain ⟨θ, t1, t2, t3, t4, t5⟩ := walk c m D hD hper hne hside hle hunit hpart 0 j hj1 hj2
    hj3 m 0 j (le_refl _) hj1.le (le_refl _) (by omega) hj3 (by omega)
  have e0 := dist_sq (c 0) (c j)
  rw [hj3] at e0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm : (0 : ℝ) < m := by linarith
  have hπ := Real.pi_pos
  have hcos : Real.cos θ = -1 := by
    have h : D ^ 2 * Real.cos θ = D ^ 2 * (-1) := by linarith
    exact mul_left_cancel₀ hD2.ne' h
  have hsin : Real.sin θ = 0 := by
    have h : D ^ 2 * Real.sin θ = D ^ 2 * 0 := by linarith
    exact mul_left_cancel₀ hD2.ne' h
  have hθ0 : 0 ≤ θ := le_trans (mul_nonneg (Real.arccos_nonneg _) hm.le) t1
  have hθ : θ = π := by
    apply le_antisymm t3
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le hθ0 with e | h'
    · rw [← e, Real.cos_zero] at hcos
      norm_num at hcos
    · have := Real.sin_pos_of_pos_of_lt_pi h' h
      linarith
  rw [hθ] at t1 t2
  have hu : 1 / (2 * D ^ 2) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hu0 : 0 < 1 / (2 * D ^ 2) := by positivity
  have hxm : π / m ≤ π := div_le_self hπ.le hm1
  have hx0 : 0 < π / m := by positivity
  constructor
  · have hy : Real.arccos (1 - 1 / (2 * D ^ 2)) ≤ π / m := by
      rw [le_div_iff₀ hm]
      exact t1
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hxm hy
    rw [Real.cos_arccos (by linarith) (by linarith)] at hc
    have e : π / m = 2 * (π / (2 * m)) := by
      field_simp
    rw [e, Real.cos_two_mul, Real.cos_sq'] at hc
    have hS : 0 < Real.sin (π / (2 * m)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have h3 : 1 / (2 * D ^ 2) ≤ 2 * Real.sin (π / (2 * m)) ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h3
    have h5 : 1 ≤ 2 * Real.sin (π / (2 * m)) * D := by
      by_contra h
      push Not at h
      have h6 : 0 < 1 + 2 * Real.sin (π / (2 * m)) * D := by positivity
      nlinarith [mul_pos (sub_pos.mpr h) h6]
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hx : π / m ≤ Real.arcsin (1 / D) := by
      rw [div_le_iff₀ hm]
      exact t2
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (Real.arcsin_le_pi_div_two _) hx
    rw [Real.sin_arcsin (by have : (0 : ℝ) ≤ 1 / D := by positivity
                            linarith) (by rw [div_le_one hD0]; linarith)] at hs
    have hsp : 0 < Real.sin (π / m) :=
      Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.arcsin_le_pi_div_two (1 / D)])
    rw [le_div_iff₀ hsp]
    have h := mul_le_mul_of_nonneg_left hs hD0.le
    rw [mul_one_div_cancel hD0.ne'] at h
    exact h

/-- Metric structure of the rim of `rim_structure`: squeeze of the diameter, the turn at
every vertex, and consecutive diametral partners. -/
theorem rim_metric (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hD : 2 ≤ diam (A : Set ℝ²)) (hm : 0 < V.card)
    (c : ℕ → ℝ²) (hper : ∀ i, c (i + V.card) = c i)
    (himg : (Finset.range V.card).image c = V)
    (hside : ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0)) :
    1 / (2 * Real.sin (π / (2 * V.card))) ≤ diam (A : Set ℝ²) ∧
    diam (A : Set ℝ²) ≤ 1 / Real.sin (π / V.card) ∧
    (∀ i, ⟪c (i + 1) - c i, c (i + 2) - c (i + 1)⟫_ℝ ≤ 1 - 1 / (2 * diam (A : Set ℝ²) ^ 2)) ∧
    ∀ i j k l, i < j → j ≤ k → k ≤ l → l < i + V.card → dist (c i) (c j) = diam (A : Set ℝ²) →
      dist (c i) (c l) = diam (A : Set ℝ²) → dist (c i) (c k) = diam (A : Set ℝ²) := by
  obtain ⟨hne, hs, hle, hpart⟩ := rim_polygon A V hV hD hm c hper himg hside
  have hD0 : 0 < diam (A : Set ℝ²) := by linarith
  have hunit : ∀ i, dist (c i) (c (i + 1)) = 1 := fun i => (hside i).1
  obtain ⟨q1, q2⟩ := rim_squeeze c V.card _ hD hper hne hs hle hunit hpart
  refine ⟨q1, q2, ?_, ?_⟩
  · intro i
    obtain ⟨j, _, _, hj⟩ := hpart (i + 1)
    exact rim_angle (c i) (c (i + 1)) (c (i + 2)) (c j) _ hD0 (by rw [dist_comm]; exact hunit i)
      (hunit (i + 1)) hj (hle _ _) (hle _ _)
  · exact partner_interval c V.card _ hD0 hper hne hs hle hpart

/-- L2pop: a relaxed k-pop with k ≤ 8 yields a better set. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
  D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * n) →
  (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D) ∧
    (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
    (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
  (∃ S ⊆ V, S.Nonempty ∧ S.card ≤ 8 ∧ ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
    (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
    (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

/-- L2core: rims on which no relaxed k-pop (k ≤ 8) exists. Everything after the pop
hypothesis, the `↔` in the stress hypothesis and its conjuncts on diametral partners and on
the total unit weight are structure proved in `rim_structure`, `virial` and `rim_metric`:
squeeze of the diameter, extreme points, the closed counterclockwise rim, the turn of
consecutive sides and consecutive diametral partners. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
  D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * n) →
  (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 ↔ dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D) ∧
    (∀ v ∈ V, ∃ q ∈ A, lam v q ≠ 0) ∧
    (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
    (∑ p ∈ A, ∑ q ∈ A, ω p q = D ^ 2) ∧
    (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
  (¬ ∃ S ⊆ V, S.Nonempty ∧ S.card ≤ 8 ∧ ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
    (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
    (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)) →
  2 ≤ D →
  1 / (2 * Real.sin (Real.pi / (2 * V.card))) ≤ D →
  D ≤ 1 / Real.sin (Real.pi / V.card) →
  (V : Set ℝ²) = (convexHull ℝ (A : Set ℝ²)).extremePoints ℝ →
  (∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧ (Finset.range V.card).image c = V ∧
    (∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
      0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0)) ∧
    (∀ i, inner ℝ (c (i + 1) - c i) (c (i + 2) - c (i + 1)) ≤ 1 - 1 / (2 * D ^ 2)) ∧
    (∀ i j k l, i < j → j ≤ k → k ≤ l → l < i + V.card → dist (c i) (c j) = D →
      dist (c i) (c l) = D → dist (c i) (c k) = D) ∧
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      ∃ i, (p = c i ∧ q = c (i + 1)) ∨ (q = c i ∧ p = c (i + 1))) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

theorem main : H1 → H2 →
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 65] with n h1n h2n hn
  intro A hcard D V hsep hwin hrim hstress _
  by_cases hpop : ∃ S ⊆ V, S.Nonempty ∧ S.card ≤ 8 ∧ ∃ T : Finset ℝ²,
    T.card = (A \ V).card + S.card ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
    (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
    (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)
  · exact h1n A hcard hsep hwin hrim hstress hpop
  · have hD2 : 2 ≤ D := diam_ge_two A (by omega) hsep
    obtain ⟨ω, lam, hω, hωs, hl, hls, hsum, hbal⟩ := hstress
    obtain ⟨hext, hpos, hlam, c, hper, himg, hside, hup⟩ := rim_structure A V
      (fun x => Finset.mem_filter) hsep hD2 (by omega) hrim ω lam hω hωs hl hls hsum hbal
    have hm : 0 < V.card := by
      obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rw [hsum]; exact one_ne_zero : ∑ p ∈ A, ∑ q ∈ A, lam p q ≠ 0)
      obtain ⟨q, hq, hq'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, q, hq, hls p hp q hq hq'⟩⟩
    obtain ⟨q1, q2, q3, q4⟩ := rim_metric A V (fun x => Finset.mem_filter) hD2 hm c hper himg
      hside
    have hvir : ∑ p ∈ A, ∑ q ∈ A, ω p q = D ^ 2 := by
      rw [virial A D ω lam (fun p q => (hω p q).2) hωs (fun p q => (hl p q).2) hls hbal, hsum,
        mul_one]
    exact h2n A hcard hsep hwin hrim
      ⟨ω, lam, hω, fun p hp q hq => ⟨hωs p hp q hq, hpos p hp q hq⟩, hl, hls, hlam, hsum,
        hvir, hbal⟩
      hpop hD2 q1 q2 hext ⟨c, hper, himg, hside, q3, q4, hup⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
