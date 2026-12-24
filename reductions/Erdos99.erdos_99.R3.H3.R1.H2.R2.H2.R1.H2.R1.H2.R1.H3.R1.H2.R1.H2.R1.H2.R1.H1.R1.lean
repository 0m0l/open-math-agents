import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @Stratkoss

/-!
# Reduction of the non-rim case into `BigTurn` (`H1`) and `OpenRim` with pin motion (`H2`)

Under Lemma E, every unit edge between diametral vertices is an edge of `conv A`.
If every diametral vertex has at least two unit neighbours in `V` and every turn is at most `1/100`,
then the diametral vertices form a closed convex equilateral rim satisfying `HasRim`, contradicting
the hypothesis of `B9.H1`. Otherwise either `V` is a closed rim with a turn exceeding `1/100`
(`H1`, closed separately), or `V` is an open rim (`H2`), in which case Gordan gives a velocity field
on `V` strictly opening all rim unit edges and strictly shortening all diameters.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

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


/-- Either a velocity field strictly opens all unit pairs and strictly shortens all pairs at
distance `D` inside `W`, or `W` carries a nonzero nonnegative stress in equilibrium. -/
lemma alt (W : Finset ℝ²) (D : ℝ) (hD : D ≠ 1) :
    (∃ w : ℝ² → ℝ², (∀ p ∈ W, ∀ q ∈ W, dist p q = 1 → 0 < ⟪p - q, w p - w q⟫_ℝ) ∧
      (∀ p ∈ W, ∀ q ∈ W, dist p q = D → ⟪p - q, w p - w q⟫_ℝ < 0)) ∨
    (∃ β : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ β p q ∧ β p q = β q p) ∧
      (∀ p q, β p q ≠ 0 → p ∈ W ∧ q ∈ W ∧ (dist p q = 1 ∨ dist p q = D)) ∧
      (∃ p q, β p q ≠ 0) ∧
      ∀ v ∈ W, ∀ X : ℝ²,
        ∑ q ∈ W, β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, X⟫_ℝ) = 0) := by
  classical
  let E := (W ×ˢ W).filter (fun z => dist z.1 z.2 = 1 ∨ dist z.1 z.2 = D)
  let σ (z : ℝ² × ℝ²) : ℝ := if dist z.1 z.2 = 1 then 1 else -1
  let R : (ℝ² → ℝ²) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun w e => σ e.1 * ⟪e.1.1 - e.1.2, w e.1.1 - w e.1.2⟫_ℝ
      map_add' := by
        intro a b
        funext e
        simp only [Pi.add_apply]
        rw [show a e.1.1 + b e.1.1 - (a e.1.2 + b e.1.2) =
          (a e.1.1 - a e.1.2) + (b e.1.1 - b e.1.2) by abel, inner_add_right, mul_add]
      map_smul' := by
        intro a b
        funext e
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← smul_sub, inner_smul_right]
        ring }
  rcases OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.gordan R with
    ⟨w, hw⟩ | ⟨s0, hs0, ⟨e0, he0⟩, hwork⟩
  · left
    refine ⟨w, ?_, ?_⟩
    · intro p hp q hq h
      have h' := hw ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, Or.inl h⟩⟩
      simpa [R, σ, h] using h'
    · intro p hp q hq h
      have h' := hw ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, Or.inr h⟩⟩
      have hne : dist p q ≠ 1 := by
        rw [h]
        exact hD
      simpa [R, σ, hne] using h'
  right
  let b (z : ℝ² × ℝ²) : ℝ := if h : z ∈ E then s0 ⟨z, h⟩ else 0
  let β (p q : ℝ²) := b (p, q) + b (q, p)
  have hbn (z : ℝ² × ℝ²) : 0 ≤ b z := by
    by_cases hz : z ∈ E <;> simp [b, hz, hs0]
  have hbs (z : ℝ² × ℝ²) (h : b z ≠ 0) : z ∈ E := by
    by_contra hn
    simp [b, hn] at h
  have hσ (p q : ℝ²) : σ (p, q) = σ (q, p) := by simp [σ, dist_comm]
  have hEmem (z : ℝ² × ℝ²) (hz : z ∈ E) :
      z.1 ∈ W ∧ z.2 ∈ W ∧ (dist z.1 z.2 = 1 ∨ dist z.1 z.2 = D) := by
    obtain ⟨hpq, hd⟩ := Finset.mem_filter.mp hz
    exact ⟨(Finset.mem_product.mp hpq).1, (Finset.mem_product.mp hpq).2, hd⟩
  refine ⟨β, fun p q => ⟨add_nonneg (hbn _) (hbn _), add_comm _ _⟩, ?_, ?_, ?_⟩
  · intro p q hn
    by_cases h : b (p, q) = 0
    · have h2 : b (q, p) ≠ 0 := by simpa [β, h] using hn
      obtain ⟨h1, h2', h3⟩ := hEmem _ (hbs _ h2)
      exact ⟨h2', h1, by simpa [dist_comm] using h3⟩
    · exact hEmem _ (hbs _ h)
  · exact ⟨e0.1.1, e0.1.2, (add_pos_of_pos_of_nonneg
      (by simpa [b, e0.property] using he0) (hbn _)).ne'⟩
  · intro v hv X
    let w : ℝ² → ℝ² := fun x => if x = v then X else 0
    have hsum : ∑ a ∈ W, ∑ q ∈ W, b (a, q) * (σ (a, q) * ⟪a - q, w a - w q⟫_ℝ) = 0 := by
      let g (z : ℝ² × ℝ²) := b z * (σ z * ⟪z.1 - z.2, w z.1 - w z.2⟫_ℝ)
      have hh : ∑ e : E, g e.val = 0 := by
        simpa [g, b, R] using hwork w
      rw [← Finset.sum_product']
      change ∑ z ∈ W ×ˢ W, g z = 0
      rw [← Finset.sum_filter_of_ne (p := fun z : ℝ² × ℝ² =>
        dist z.1 z.2 = 1 ∨ dist z.1 z.2 = D)]
      · change ∑ z ∈ E, g z = 0
        rw [← Finset.sum_attach]
        simpa only [Finset.univ_eq_attach] using hh
      · intro z hz hne
        have hmem : z ∈ E := hbs z (fun he => hne (by simp [g, he]))
        exact (Finset.mem_filter.mp hmem).2
    have hterm (a q : ℝ²) : b (a, q) * (σ (a, q) * ⟪a - q, w a - w q⟫_ℝ) =
        (if a = v then b (a, q) * (σ (v, q) * ⟪v - q, X⟫_ℝ) else 0) +
        (if q = v then b (a, q) * (σ (v, a) * ⟪v - a, X⟫_ℝ) else 0) := by
      by_cases ha : a = v <;> by_cases hq : q = v
      · subst a
        subst q
        simp [w]
      · subst a
        simp [w, hq]
      · subst q
        have hwa : w a = 0 := by simp [w, ha]
        have hwv : w v = X := by simp [w]
        rw [hwa, hwv, if_neg ha, if_pos rfl, zero_add, zero_sub, inner_neg_right,
          ← inner_neg_left, neg_sub, hσ a v]
      · simp [w, ha, hq]
    have ht : ∑ a ∈ W, ∑ q ∈ W, b (a, q) * (σ (a, q) * ⟪a - q, w a - w q⟫_ℝ) =
        ∑ q ∈ W, β v q * (σ (v, q) * ⟪v - q, X⟫_ℝ) := by
      simp only [hterm, Finset.sum_add_distrib]
      have hrow : ∑ a ∈ W, ∑ q ∈ W,
          (if a = v then b (a, q) * (σ (v, q) * ⟪v - q, X⟫_ℝ) else 0) =
          ∑ q ∈ W, b (v, q) * (σ (v, q) * ⟪v - q, X⟫_ℝ) := by
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq', hv]
      have hcol : ∑ a ∈ W, ∑ q ∈ W,
          (if q = v then b (a, q) * (σ (v, a) * ⟪v - a, X⟫_ℝ) else 0) =
          ∑ q ∈ W, b (q, v) * (σ (v, q) * ⟪v - q, X⟫_ℝ) := by
        simp [Finset.sum_ite_eq', hv]
      rw [hrow, hcol, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by
        dsimp [β]
        ring
    change ∑ q ∈ W, β v q * (σ (v, q) * ⟪v - q, X⟫_ℝ) = 0
    rw [← ht, hsum]

-- ## Closed rim cycle from `¬OpenRim` (no internal-edge hypothesis needed)

lemma succ_exists_V (A V : Finset ℝ²)
    (hVA : V ⊆ A)
    (hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (v u1 u2 : ℝ²) (hv : v ∈ V) (hu1 : u1 ∈ V) (hu2 : u2 ∈ V)
    (d1 : dist v u1 = 1) (d2 : dist v u2 = 1) (hne : u1 ≠ u2) :
    ∃ a, (a = u1 ∨ a = u2) ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
  have hu1v : u1 ≠ v := by intro h; rw [h, dist_self] at d1; norm_num at d1
  have hu2v : u2 ≠ v := by intro h; rw [h, dist_self] at d2; norm_num at d2
  have s := side A hsep hD v u1 (hVA hv) (hVA hu1) d1 (hWV v hv) (hWV u1 hu1) u2 u2
    (hVA hu2) (hVA hu2) hu2v (Ne.symm hne) hu2v (Ne.symm hne)
  rcases lt_trichotomy ((u1 0 - v 0) * (u2 1 - v 1) - (u1 1 - v 1) * (u2 0 - v 0)) 0 with
    h | h | h
  · exact ⟨u2, Or.inr rfl,
      left_all A hsep hD v u2 (hVA hv) (hVA hu2) d2 (hWV v hv) (hWV u2 hu2) u1 (hVA hu1) hu1v hne
        (by linarith)⟩
  · rw [h] at s; simp at s
  · exact ⟨u1, Or.inl rfl,
      left_all A hsep hD v u1 (hVA hv) (hVA hu1) d1 (hWV v hv) (hWV u1 hu1) u2 (hVA hu2) hu2v
        (Ne.symm hne) h⟩

lemma rim_cycle_V (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hVne : V.Nonempty)
    (htwo : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card) :
    3 ≤ V.card ∧ ∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧
      (∀ i < V.card, ∀ j < V.card, c i = c j → i = j) ∧
      (Finset.range V.card).image c = V ∧
      ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0) := by
  classical
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv => ((hV v).mp hv).2
  have hne1 : ∀ x y : ℝ², dist x y = 1 → x ≠ y := by
    intro x y h e; rw [e, dist_self] at h; norm_num at h
  have hsp : ∀ v ∈ V, ∃ a ∈ V, dist v a = 1 ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
    intro v hv
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo v hv))
    obtain ⟨hu1V, d1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2V, d2⟩ := Finset.mem_filter.mp hu2
    obtain ⟨a, ha, Pa⟩ := succ_exists_V A V hVA hWV hsep hD v u1 u2 hv hu1V hu2V d1 d2 hne
    rcases ha with rfl | rfl
    · exact ⟨a, hu1V, d1, Pa⟩
    · exact ⟨a, hu2V, d2, Pa⟩
  choose! f hfV hf1 hfP using hsp
  have hfinj : ∀ v ∈ V, ∀ w ∈ V, f v = f w → v = w := by
    intro v hv w hw e
    have Pw := hfP w hw; have dw := hf1 w hw
    rw [← e] at Pw dw
    exact pred_unique A (f v) v w (hVA hv) (hVA hw) (hne1 _ _ (hf1 v hv)) (hne1 _ _ dw)
      (hfP v hv) Pw
  obtain ⟨v0, hv0⟩ := hVne
  have hV3 : 3 ≤ V.card := by
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo v0 hv0))
    obtain ⟨hu1V, d1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2V, d2⟩ := Finset.mem_filter.mp hu2
    have hsub : ({v0, u1, u2} : Finset ℝ²) ⊆ V := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({v0, u1, u2} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hne1 _ _ d1, hne1 _ _ d2]
    exact hc ▸ Finset.card_le_card hsub
  obtain ⟨p, hp0, hper, hinj⟩ := cycle_enum V f hfV hfinj v0 hv0
  let c : ℕ → ℝ² := fun n => f^[n] v0
  have hcper : ∀ n, c (n + p) = c n := fun n => hper n
  have hcs : ∀ n, c (n + 1) = f (c n) := fun n => Function.iterate_succ_apply' f n v0
  have hcV : ∀ n, c n ∈ V := by
    intro n; induction n with
    | zero => exact hv0
    | succ n ih => rw [hcs]; exact hfV _ ih
  have hcmod : ∀ n, c n = c (n % p) := by
    have key : ∀ t m, c (m + t * p) = c m := by
      intro t; induction t with
      | zero => intro m; simp
      | succ t ih => intro m; rw [show m + (t + 1) * p = (m + t * p) + p by ring, hcper, ih]
    intro n; have h := key (n / p) (n % p); rw [Nat.mod_add_div'] at h; exact h
  have hcO : ∀ n, c n ∈ (Finset.range p).image c := fun n => by
    rw [hcmod n]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt _ hp0))
  have hOV : (Finset.range p).image c ⊆ V := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hcV i
  have hprev : ∀ i, f (c (i + (p - 1))) = c i := fun i => by
    rw [← hcs, show i + (p - 1) + 1 = i + p by omega, hcper]
  have hVO : V ⊆ (Finset.range p).image c := by
    intro v hv
    obtain ⟨v', hv'A, hvv'⟩ := hWV v hv
    refine closed_all A _ (hOV.trans hVA) ⟨c 0, hcO 0⟩ ?_ v (hVA hv) _ _
      (expose_all A v v' hv'A hvv')
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨c (i + 1), hcO _, c (i + (p - 1)), hcO _, ?_, ?_, ?_, ?_⟩
    · rw [hcs]; exact Ne.symm (hne1 _ _ (hf1 _ (hcV i)))
    · have h := hf1 _ (hcV (i + (p - 1))); rw [hprev] at h; exact hne1 _ _ h
    · rw [hcs]; exact hfP _ (hcV i)
    · have h := hfP _ (hcV (i + (p - 1))); rw [hprev] at h; exact h
  have hOeq : (Finset.range p).image c = V := Finset.Subset.antisymm hOV hVO
  have hcard : V.card = p := by
    rw [← hOeq, Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj h => hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  refine ⟨hV3, c, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hcard]; exact hper i
  · intro i hi j hj h; rw [hcard] at hi hj; exact hinj i hi j hj h
  · rw [hcard]; exact hOeq
  · intro i; rw [hcs]; exact ⟨hf1 _ (hcV i), hfP _ (hcV i)⟩

-- ## Angle helpers and RimBridge (`¬OpenRim ∧ ¬BigTurn → HasRim`)

lemma unit_cos_sin_arg (v : ℝ²) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    Real.cos (Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) = v 0 ∧
    Real.sin (Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) = v 1 := by
  let z : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  have hre : z.re = v 0 := by simp [z]
  have him : z.im = v 1 := by simp [z]
  have hnsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply, hre, him]; linarith
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hc := Complex.cos_arg hz0
  have hs := Complex.sin_arg z
  rw [hre, hnorm, div_one] at hc
  rw [him, hnorm, div_one] at hs
  exact ⟨hc, hs⟩

lemma angle_eq_of_cos_sin {x y : ℝ} (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) :
    (x : Real.Angle) = (y : Real.Angle) := by
  have h1 : Real.cos (x - y) = 1 := by
    rw [Real.cos_sub, hc, hs]; nlinarith [Real.sin_sq_add_cos_sq y]
  have h2 : Real.Angle.cos ((x - y : ℝ) : Real.Angle) = Real.Angle.cos (0 : Real.Angle) := by
    rw [Real.Angle.cos_coe, Real.Angle.cos_zero, h1]
  have h3 : ((x - y : ℝ) : Real.Angle) = 0 := by
    rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp h2 with h | h <;> simpa using h
  rw [Real.Angle.coe_sub, sub_eq_zero] at h3
  exact h3

lemma rot_step_of_pos_cross (e1 e2 : ℝ²)
    (h1 : e1 0 ^ 2 + e1 1 ^ 2 = 1) (h2 : e2 0 ^ 2 + e2 1 ^ 2 = 1)
    (hcr : 0 < e1 0 * e2 1 - e1 1 * e2 0) :
    let θ := Real.arccos (e1 0 * e2 0 + e1 1 * e2 1)
    0 < θ ∧ θ < Real.pi ∧
    Real.cos θ = e1 0 * e2 0 + e1 1 * e2 1 ∧
    Real.sin θ = e1 0 * e2 1 - e1 1 * e2 0 ∧
    e2 0 = e1 0 * Real.cos θ - e1 1 * Real.sin θ ∧
    e2 1 = e1 0 * Real.sin θ + e1 1 * Real.cos θ := by
  intro θ
  have hid : (e1 0 * e2 0 + e1 1 * e2 1) ^ 2 + (e1 0 * e2 1 - e1 1 * e2 0) ^ 2 = 1 := by
    linear_combination (e2 0 ^ 2 + e2 1 ^ 2) * h1 + h2
  have hlt1 : e1 0 * e2 0 + e1 1 * e2 1 < 1 := by nlinarith [sq_pos_of_pos hcr]
  have hgt1 : -1 < e1 0 * e2 0 + e1 1 * e2 1 := by nlinarith [sq_pos_of_pos hcr]
  have hcos : Real.cos θ = e1 0 * e2 0 + e1 1 * e2 1 :=
    Real.cos_arccos hgt1.le hlt1.le
  have hsin_sq : Real.sin θ ^ 2 = (e1 0 * e2 1 - e1 1 * e2 0) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, hcos, hid]
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hsin : Real.sin θ = e1 0 * e2 1 - e1 1 * e2 0 := by nlinarith
  have hθ_pos : 0 < θ := by
    rw [show (0 : ℝ) = Real.arccos 1 from Real.arccos_one.symm]
    exact Real.arccos_lt_arccos hgt1.le hlt1 le_rfl
  have hθ_lt : θ < Real.pi := by
    rw [show Real.pi = Real.arccos (-1) from Real.arccos_neg_one.symm]
    exact Real.arccos_lt_arccos le_rfl hgt1 hlt1.le
  refine ⟨hθ_pos, hθ_lt, hcos, hsin, ?_, ?_⟩
  · rw [hcos, hsin]; linear_combination -e2 0 * h1
  · rw [hcos, hsin]; linear_combination -e2 1 * h1

lemma sin_pos_iff_of_Ioo {δ : ℝ} (hlo : -Real.pi < δ) (hhi : δ < 2 * Real.pi)
    (hs : 0 < Real.sin δ) : 0 < δ ∧ δ < Real.pi := by
  constructor
  · by_contra hle; push Not at hle
    have hneg : Real.sin δ ≤ 0 := by
      have : Real.sin (-δ) ≥ 0 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    linarith
  · by_contra hge; push Not at hge
    have hneg : Real.sin δ ≤ 0 := by
      have : Real.sin (δ - Real.pi) ≥ 0 :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    linarith

lemma exists_hasRim_of_closed_small_turn (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hVne : V.Nonempty)
    (htwo : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card)
    (hsmall : ∀ v ∈ V, ∀ a ∈ V, ∀ b ∈ V, a ≠ b → dist v a = 1 → dist v b = 1 →
      Real.cos (1 / 100) ≤ ⟪v - a, b - v⟫_ℝ) :
    ∃ (m : ℕ) (q : Fin (m + 1) → ℝ²) (a : Fin (m + 1) → Real.Angle) (t : Fin (m + 1) → ℝ),
      let r := finRotate (m + 1)
      let u := fun x : ℝ => WithLp.toLp 2 ![Real.cos x, Real.sin x]
      let h := fun i (p : ℝ²) => ⟪p - q i, u ((a i).toReal + Real.pi / 2)⟫_ℝ
      Finset.univ.image q = V ∧ Function.Injective q ∧ (∀ i, 0 < t i ∧ t i ≤ 1 / 100) ∧
      (∑ i, t i) = 2 * Real.pi ∧
      (∀ i, q (r i) - q i = u (a i).toReal ∧ a (r i) = a i + (t (r i) : Real.Angle)) ∧
      (∀ i j, 0 ≤ h i (q j)) ∧ (∀ p ∈ A, ∀ i, 0 ≤ h i p) := by
  classical
  obtain ⟨hV3, c, hcper, hcinj, hcimg, hcedge⟩ := rim_cycle_V A V hV hsep hD hVne htwo
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hm_pos : 0 < V.card := by omega
  let m : ℕ := V.card - 1
  have hm1 : m + 1 = V.card := by omega
  let r := finRotate (m + 1)
  let u : ℝ → ℝ² := fun x => WithLp.toLp 2 ![Real.cos x, Real.sin x]
  let q : Fin (m + 1) → ℝ² := fun i => c i.val
  have hqV : ∀ i : Fin (m + 1), q i ∈ V := by
    intro i; rw [← hcimg]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (by omega))
  have hq_rot : ∀ i : Fin (m + 1), q (r i) = c (i.val + 1) := by
    intro i
    dsimp only [q, r]
    by_cases hi : i.val + 1 < m + 1
    · have hval : (finRotate (m + 1) i).val = i.val + 1 := by
        rw [finRotate_apply, Fin.val_add_one]
        exact if_neg (show i ≠ Fin.last m by intro h; rw [h] at hi; simp at hi)
      rw [hval]
    · have him : i.val + 1 = m + 1 := by omega
      have hlast : i = Fin.last m := Fin.ext (by simp; omega)
      have hval : (finRotate (m + 1) i).val = 0 := by
        rw [hlast, finRotate_last]; rfl
      rw [hval, him, hm1, ← zero_add V.card, hcper 0]
  have hq_img : Finset.univ.image q = V := by
    ext x; rw [← hcimg]; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.val, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
  have hq_inj : Function.Injective q := by
    intro i j hij; exact Fin.ext (hcinj i.val (by omega) j.val (by omega) hij)
  let e : ℕ → ℝ² := fun k => c (k + 1) - c k
  have he_per : ∀ k, e (k + V.card) = e k := fun k => by
    simp only [e, show k + V.card + 1 = (k + 1) + V.card by omega, hcper]
  have he_unit : ∀ k, e k 0 ^ 2 + e k 1 ^ 2 = 1 := fun k => by
    have hd := (hcedge k).1
    have hsq := dist_sq (c (k + 1)) (c k)
    rw [dist_comm, hd] at hsq
    simpa [e] using hsq.symm
  have he_cross : ∀ k, 0 < e k 0 * e (k + 1) 1 - e k 1 * e (k + 1) 0 := by
    intro k
    have hcmod : ∀ n, c n = c (n % V.card) := by
      have key : ∀ t s, c (s + t * V.card) = c s := by
        intro t; induction t with
        | zero => intro s; simp
        | succ t ih => intro s; rw [show s + (t + 1) * V.card = (s + t * V.card) + V.card by ring, hcper, ih]
      intro n; have h := key (n / V.card) (n % V.card); rw [Nat.mod_add_div'] at h; exact h
    have hmem : c (k + 2) ∈ A := hVA (by rw [← hcimg, hcmod (k + 2)]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt _ hm_pos)))
    have hne0 : c (k + 2) ≠ c k := by
      intro h; rw [hcmod (k + 2), hcmod k] at h
      have heq := hcinj ((k + 2) % V.card) (Nat.mod_lt _ hm_pos) (k % V.card) (Nat.mod_lt _ hm_pos) h
      have h2 : (k + 2) % V.card = (k % V.card + 2) % V.card := by simp [Nat.add_mod]
      have hlt := Nat.mod_lt k hm_pos
      rw [h2] at heq
      by_cases h3 : k % V.card + 2 < V.card
      · rw [Nat.mod_eq_of_lt h3] at heq; omega
      · have hsm : k % V.card + 2 - V.card < V.card := by omega
        rw [show k % V.card + 2 = (k % V.card + 2 - V.card) + V.card by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hsm] at heq; omega
    have hne1 : c (k + 2) ≠ c (k + 1) := by
      intro h; have hd := (hcedge (k + 1)).1; rw [h, dist_self] at hd; norm_num at hd
    have hpos := (hcedge k).2 (c (k + 2)) hmem hne0 hne1
    have hEq : (c (k + 1) 0 - c k 0) * (c (k + 2) 1 - c k 1) -
        (c (k + 1) 1 - c k 1) * (c (k + 2) 0 - c k 0) =
        e k 0 * e (k + 1) 1 - e k 1 * e (k + 1) 0 := by simp [e]; ring
    linarith
  let turn : ℕ → ℝ := fun k => Real.arccos (e k 0 * e (k + 1) 0 + e k 1 * e (k + 1) 1)
  have hturn_per : ∀ k, turn (k + V.card) = turn k := fun k => by
    simp only [turn, show k + V.card + 1 = (k + 1) + V.card by omega, he_per]
  have hturn_props : ∀ k, 0 < turn k ∧ turn k < Real.pi ∧
      Real.cos (turn k) = e k 0 * e (k + 1) 0 + e k 1 * e (k + 1) 1 ∧
      Real.sin (turn k) = e k 0 * e (k + 1) 1 - e k 1 * e (k + 1) 0 ∧
      e (k + 1) 0 = e k 0 * Real.cos (turn k) - e k 1 * Real.sin (turn k) ∧
      e (k + 1) 1 = e k 0 * Real.sin (turn k) + e k 1 * Real.cos (turn k) := fun k =>
    rot_step_of_pos_cross (e k) (e (k + 1)) (he_unit k) (he_unit (k + 1)) (he_cross k)
  have hturn_le : ∀ k, turn k ≤ 1 / 100 := by
    intro k
    have hcmod : ∀ n, c n = c (n % V.card) := by
      have key : ∀ t s, c (s + t * V.card) = c s := by
        intro t; induction t with
        | zero => intro s; simp
        | succ t ih => intro s; rw [show s + (t + 1) * V.card = (s + t * V.card) + V.card by ring, hcper, ih]
      intro n; have h := key (n / V.card) (n % V.card); rw [Nat.mod_add_div'] at h; exact h
    have hcV : ∀ n, c n ∈ V := fun n => by
      rw [← hcimg, hcmod n]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt _ hm_pos))
    have hne : c k ≠ c (k + 2) := by
      intro h; rw [hcmod k, hcmod (k + 2)] at h
      have heq := hcinj (k % V.card) (Nat.mod_lt _ hm_pos) ((k + 2) % V.card) (Nat.mod_lt _ hm_pos) h
      have h2 : (k + 2) % V.card = (k % V.card + 2) % V.card := by simp [Nat.add_mod]
      have hlt := Nat.mod_lt k hm_pos
      rw [h2] at heq
      by_cases h3 : k % V.card + 2 < V.card
      · rw [Nat.mod_eq_of_lt h3] at heq; omega
      · have hsm : k % V.card + 2 - V.card < V.card := by omega
        rw [show k % V.card + 2 = (k % V.card + 2 - V.card) + V.card by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hsm] at heq; omega
    have hcos_le := hsmall (c (k + 1)) (hcV (k + 1)) (c k) (hcV k) (c (k + 2)) (hcV (k + 2)) hne
      (by rw [dist_comm]; exact (hcedge k).1) (hcedge (k + 1)).1
    rw [inner_coord] at hcos_le
    have hEq : (c (k + 1) - c k) 0 * (c (k + 2) - c (k + 1)) 0 +
        (c (k + 1) - c k) 1 * (c (k + 2) - c (k + 1)) 1 =
        e k 0 * e (k + 1) 0 + e k 1 * e (k + 1) 1 := by simp [e]
    rw [hEq] at hcos_le
    have hpi : (1 : ℝ) / 100 ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [← Real.arccos_cos (by norm_num : (0 : ℝ) ≤ 1 / 100) hpi]
    exact Real.arccos_le_arccos hcos_le
  let a : Fin (m + 1) → Real.Angle := fun i =>
    (Complex.arg ((e i.val 0 : ℂ) + (e i.val 1 : ℂ) * Complex.I) : Real.Angle)
  let t : Fin (m + 1) → ℝ := fun i => turn ((r.symm i).val)
  -- Cumulative real angle starting at 0 in frame of e 0
  let α : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, turn j
  have hα0 : α 0 = 0 := by simp [α]
  have hα_succ : ∀ k, α (k + 1) = α k + turn k := fun k => Finset.sum_range_succ turn k
  -- Coordinates in rotated frame where e 0 = (1, 0)
  let rx : ℝ² → ℝ := fun v => e 0 0 * v 0 + e 0 1 * v 1
  let ry : ℝ² → ℝ := fun v => e 0 0 * v 1 - e 0 1 * v 0
  have hre : ∀ k, rx (e k) = Real.cos (α k) ∧ ry (e k) = Real.sin (α k) := by
    intro k; induction k with
    | zero =>
      simp only [rx, ry, hα0, Real.cos_zero, Real.sin_zero]
      exact ⟨by linarith [he_unit 0], by ring⟩
    | succ k ih =>
      obtain ⟨_, _, _, _, hx, hy⟩ := hturn_props k
      rw [hα_succ, Real.cos_add, Real.sin_add, ← ih.1, ← ih.2]
      constructor
      · simp only [rx, ry, hx, hy]; ring
      · simp only [rx, ry, hx, hy]; ring
  -- Bound ∑ turn < 4 * π via polar angles φ j of c j - c 0 in the rotated frame
  have hsum_turn_eq : α V.card = 2 * Real.pi := by
    -- First show 0 < α V.card
    have hα_pos : 0 < α V.card := by
      have h0 : 0 < turn 0 := (hturn_props 0).1
      have hmem : (0 : ℕ) ∈ Finset.range V.card := Finset.mem_range.mpr hm_pos
      calc (0 : ℝ) < turn 0 := h0
        _ ≤ ∑ j ∈ Finset.range V.card, turn j :=
          Finset.single_le_sum (fun j _ => (hturn_props j).1.le) hmem
    -- Show α V.card is an integer multiple of 2π
    have hcos_full : Real.cos (α V.card) = 1 := by
      have h := (hre V.card).1; rw [show V.card = 0 + V.card by omega, he_per 0, zero_add] at h
      simp only [rx] at h; nlinarith [he_unit 0]
    have hα_ang : ((α V.card : ℝ) : Real.Angle) = 0 := by
      have h2 : Real.Angle.cos ((α V.card : ℝ) : Real.Angle) = Real.Angle.cos (0 : Real.Angle) := by
        rw [Real.Angle.cos_coe, Real.Angle.cos_zero, hcos_full]
      rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp h2 with h | h <;> simpa using h
    obtain ⟨kint, hkint⟩ := Real.Angle.coe_eq_zero_iff.mp hα_ang
    rw [zsmul_eq_mul] at hkint
    -- Show α V.card < 4 * π by bounding α (V.card - 2) < 2 * π
    let φ : ℕ → ℝ := fun j => Real.arccos (rx (c j - c 0) / dist (c j) (c 0))
    have hcdist : ∀ j, 1 ≤ j → j < V.card → 0 < dist (c j) (c 0) := by
      intro j hj1 hjlt
      refine dist_pos.mpr fun h => ?_
      have := hcinj j hjlt 0 hm_pos h; omega
    have hry_pos : ∀ j, 2 ≤ j → j < V.card → 0 < ry (c j - c 0) := by
      intro j hj2 hjlt
      have hmem : c j ∈ A := hVA (by rw [← hcimg]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr hjlt))
      have hne0 : c j ≠ c 0 := fun h => by have := hcinj j hjlt 0 hm_pos h; omega
      have hne1 : c j ≠ c 1 := fun h => by have := hcinj j hjlt 1 (by omega) h; omega
      have hpos := (hcedge 0).2 (c j) hmem hne0 hne1
      simpa [ry, e] using hpos
    have hnorm_r : ∀ v : ℝ², rx v ^ 2 + ry v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v => by
      simp only [rx, ry]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * he_unit 0
    have hφ_cs : ∀ j, 1 ≤ j → j < V.card →
        Real.cos (φ j) = rx (c j - c 0) / dist (c j) (c 0) ∧
        Real.sin (φ j) = ry (c j - c 0) / dist (c j) (c 0) ∧
        0 ≤ φ j ∧ φ j < Real.pi := by
      intro j hj1 hjlt
      have hdpos := hcdist j hj1 hjlt
      have hsq : (rx (c j - c 0) / dist (c j) (c 0)) ^ 2 + (ry (c j - c 0) / dist (c j) (c 0)) ^ 2 = 1 := by
        have h1 := hnorm_r (c j - c 0)
        have h2 := dist_sq (c j) (c 0)
        have h3 : (c j - c 0) 0 ^ 2 + (c j - c 0) 1 ^ 2 = dist (c j) (c 0) ^ 2 := by simpa using h2.symm
        field_simp [hdpos.ne']; linarith
      have hrx_le : |rx (c j - c 0) / dist (c j) (c 0)| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ry (c j - c 0) / dist (c j) (c 0))]
      have hcos : Real.cos (φ j) = rx (c j - c 0) / dist (c j) (c 0) :=
        Real.cos_arccos (abs_le.mp hrx_le).1 (abs_le.mp hrx_le).2
      have hry_nn : 0 ≤ ry (c j - c 0) := by
        by_cases hj2 : 2 ≤ j
        · exact (hry_pos j hj2 hjlt).le
        · have hj1' : j = 1 := by omega
          subst hj1'; simp only [ry, e]; ring_nf; exact le_rfl
      have hsin_nn : 0 ≤ Real.sin (φ j) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
      have hsin : Real.sin (φ j) = ry (c j - c 0) / dist (c j) (c 0) := by
        have hdiv_nn : 0 ≤ ry (c j - c 0) / dist (c j) (c 0) := div_nonneg hry_nn hdpos.le
        have hsq2 : Real.sin (φ j) ^ 2 = (ry (c j - c 0) / dist (c j) (c 0)) ^ 2 := by
          rw [← hcos] at hsq; linarith [Real.sin_sq_add_cos_sq (φ j)]
        nlinarith [hsq2, hsin_nn, hdiv_nn]
      have hφ_lt : φ j < Real.pi := by
        by_cases hj2 : 2 ≤ j
        · have hspos : 0 < ry (c j - c 0) / dist (c j) (c 0) := div_pos (hry_pos j hj2 hjlt) hdpos
          have hgt : -1 < rx (c j - c 0) / dist (c j) (c 0) := by nlinarith [sq_pos_of_pos hspos]
          rw [show Real.pi = Real.arccos (-1) from Real.arccos_neg_one.symm]
          exact Real.arccos_lt_arccos le_rfl hgt (abs_le.mp hrx_le).2
        · have hj1' : j = 1 := by omega
          subst hj1'
          have h1eq : rx (c 1 - c 0) / dist (c 1) (c 0) = 1 := by
            have hd1 : dist (c 1) (c 0) = 1 := by rw [dist_comm]; exact (hcedge 0).1
            rw [hd1, div_one]; change rx (e 0) = 1; simp only [rx]; nlinarith [he_unit 0]
          dsimp only [φ]; rw [h1eq, Real.arccos_one]; exact Real.pi_pos
      exact ⟨hcos, hsin, Real.arccos_nonneg _, hφ_lt⟩
    have hφ1 : φ 1 = 0 := by
      have hd1 : dist (c 1) (c 0) = 1 := by rw [dist_comm]; exact (hcedge 0).1
      dsimp only [φ]; rw [hd1, div_one]
      have h1eq : rx (c 1 - c 0) = 1 := by change rx (e 0) = 1; simp only [rx]; nlinarith [he_unit 0]
      rw [h1eq, Real.arccos_one]
    have hsin_re : ∀ j, 1 ≤ j → j < V.card - 1 → 0 < Real.sin (α j - φ j) := by
      intro j hj1 hjlt
      obtain ⟨hcφ, hsφ, _, _⟩ := hφ_cs j hj1 (by omega)
      have hdpos := hcdist j hj1 (by omega)
      have h0A : c 0 ∈ A := hVA (by rw [← hcimg]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr hm_pos))
      have h0nej : c 0 ≠ c j := fun h => by have := hcinj 0 hm_pos j (by omega) h; omega
      have h0nej1 : c 0 ≠ c (j + 1) := fun h => by have := hcinj 0 hm_pos (j + 1) (by omega) h; omega
      have hleft := (hcedge j).2 (c 0) h0A h0nej h0nej1
      have hcross_eq : rx (c j - c 0) * ry (e j) - ry (c j - c 0) * rx (e j) =
          (c (j + 1) 0 - c j 0) * (c 0 1 - c j 1) - (c (j + 1) 1 - c j 1) * (c 0 0 - c j 0) := by
        have hej0 : e j 0 = c (j + 1) 0 - c j 0 := rfl
        have hej1 : e j 1 = c (j + 1) 1 - c j 1 := rfl
        simp only [rx, ry, PiLp.sub_apply, hej0, hej1]
        linear_combination ((c (j + 1) 0 - c j 0) * (c 0 1 - c j 1) -
          (c (j + 1) 1 - c j 1) * (c 0 0 - c j 0)) * (he_unit 0)
      have hsin_eq : Real.sin (α j - φ j) =
          (rx (c j - c 0) * ry (e j) - ry (c j - c 0) * rx (e j)) / dist (c j) (c 0) := by
        rw [Real.sin_sub, (hre j).1, (hre j).2, hcφ, hsφ]; ring
      rw [hsin_eq, hcross_eq]
      exact div_pos hleft hdpos
    have hφ_mono : ∀ j, 1 ≤ j → j < V.card - 1 → φ j < φ (j + 1) := by
      intro j hj1 hjlt
      obtain ⟨hc1, hs1, hlo1, hhi1⟩ := hφ_cs j hj1 (by omega)
      obtain ⟨hc2, hs2, hlo2, hhi2⟩ := hφ_cs (j + 1) (by omega) (by omega)
      have hd1 := hcdist j hj1 (by omega)
      have hd2 := hcdist (j + 1) (by omega) (by omega)
      have h0A : c 0 ∈ A := hVA (by rw [← hcimg]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr hm_pos))
      have h0nej : c 0 ≠ c j := fun h => by have := hcinj 0 hm_pos j (by omega) h; omega
      have h0nej1 : c 0 ≠ c (j + 1) := fun h => by have := hcinj 0 hm_pos (j + 1) (by omega) h; omega
      have hleft := (hcedge j).2 (c 0) h0A h0nej h0nej1
      have hcross_eq : rx (c j - c 0) * ry (c (j + 1) - c 0) - ry (c j - c 0) * rx (c (j + 1) - c 0) =
          (c (j + 1) 0 - c j 0) * (c 0 1 - c j 1) - (c (j + 1) 1 - c j 1) * (c 0 0 - c j 0) := by
        simp only [rx, ry, PiLp.sub_apply]
        linear_combination ((c (j + 1) 0 - c j 0) * (c 0 1 - c j 1) -
          (c (j + 1) 1 - c j 1) * (c 0 0 - c j 0)) * (he_unit 0)
      have hsin_diff : Real.sin (φ (j + 1) - φ j) =
          (rx (c j - c 0) * ry (c (j + 1) - c 0) - ry (c j - c 0) * rx (c (j + 1) - c 0)) /
            (dist (c j) (c 0) * dist (c (j + 1)) (c 0)) := by
        rw [Real.sin_sub, hs2, hc1, hc2, hs1]; ring
      have hsp : 0 < Real.sin (φ (j + 1) - φ j) := by
        rw [hsin_diff, hcross_eq]; exact div_pos hleft (mul_pos hd1 hd2)
      have hband := sin_pos_iff_of_Ioo (by linarith) (by linarith) hsp
      linarith
    have hind : ∀ j, 1 ≤ j → j < V.card - 1 → φ j < α j ∧ α j < φ j + Real.pi := by
      intro j hj1
      induction j with
      | zero => omega
      | succ k ih =>
        intro hklt
        by_cases hk0 : k = 0
        · subst hk0
          rw [hφ1, hα_succ, hα0, zero_add, zero_add]
          exact ⟨(hturn_props 0).1, (hturn_props 0).2.1⟩
        · obtain ⟨hlo, hhi⟩ := ih (by omega) (by omega)
          have hfm := hφ_mono k (by omega) (by omega)
          obtain ⟨htpos, htlt, _⟩ := hturn_props k
          have hsp := hsin_re (k + 1) (by omega) hklt
          have hlo_d : -Real.pi < α (k + 1) - φ (k + 1) := by
            have := (hφ_cs (k + 1) (by omega) (by omega)).2.2.2
            have := (hφ_cs k (by omega) (by omega)).2.2.1
            rw [hα_succ]; linarith
          have hhi_d : α (k + 1) - φ (k + 1) < 2 * Real.pi := by
            rw [hα_succ]; linarith
          have hband := sin_pos_iff_of_Ioo hlo_d hhi_d hsp
          exact ⟨by linarith, by linarith⟩
    have hlast := hind (V.card - 2) (by omega) (by omega)
    have hφlast := (hφ_cs (V.card - 2) (by omega) (by omega)).2.2.2
    have hα_lt_4pi : α V.card < 4 * Real.pi := by
      have h1 : V.card = (V.card - 2) + 1 + 1 := by omega
      rw [h1, hα_succ, hα_succ]
      linarith [hlast.2, hφlast, (hturn_props (V.card - 2)).2.1, (hturn_props (V.card - 2 + 1)).2.1]
    have hk_ge1 : (1 : ℤ) ≤ kint := by
      by_contra hle; push Not at hle
      have hk0 : (kint : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
      nlinarith [Real.pi_pos]
    have hk_le1 : kint ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hk2 : (2 : ℝ) ≤ (kint : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ kint)
      nlinarith [Real.pi_pos]
    have hk1 : kint = 1 := by omega
    rw [← hkint, hk1]; push_cast; ring
  -- Now assemble the witness `(m, q, a, t)`
  refine ⟨m, q, a, t, hq_img, hq_inj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hturn_props (r.symm i).val).1, hturn_le (r.symm i).val⟩
  · -- ∑ i : Fin (m+1), t i = α V.card = 2 * π
    have hbij : ∑ i : Fin (m + 1), t i = ∑ j : Fin (m + 1), turn j.val := by
      exact Equiv.sum_comp r.symm (fun j : Fin (m + 1) => turn j.val)
    rw [hbij, Fin.sum_univ_eq_sum_range turn (m + 1), hm1]
    exact hsum_turn_eq
  · intro i
    have he_eq : q (r i) - q i = e i.val := by rw [hq_rot]
    obtain ⟨hc, hs⟩ := unit_cos_sin_arg (e i.val) (he_unit i.val)
    have hcos_a : Real.cos (a i).toReal = e i.val 0 := by
      simpa [a] using hc
    have hsin_a : Real.sin (a i).toReal = e i.val 1 := by
      simpa [a] using hs
    constructor
    · rw [he_eq]
      ext idx; fin_cases idx
      · simp [hcos_a]
      · simp [hsin_a]
    · have hri_t : t (r i) = turn i.val := by simp [t]
      rw [hri_t]
      obtain ⟨_, _, _, _, hx, hy⟩ := hturn_props i.val
      have hnext_e : e (r i).val = e (i.val + 1) := by
        by_cases hi : i.val + 1 < m + 1
        · have hval : (r i).val = i.val + 1 := by
            dsimp only [r]; rw [finRotate_apply, Fin.val_add_one]
            exact if_neg (show i ≠ Fin.last m by intro h; rw [h] at hi; simp at hi)
          rw [hval]
        · have him : i.val + 1 = m + 1 := by omega
          have hlast : i = Fin.last m := Fin.ext (by simp; omega)
          have hval : (r i).val = 0 := by
            dsimp only [r]; rw [hlast, finRotate_last]; rfl
          rw [hval, him, hm1, ← zero_add V.card, he_per 0]
      obtain ⟨hc2, hs2⟩ := unit_cos_sin_arg (e (r i).val) (he_unit (r i).val)
      have hcos_sum : Real.cos (Complex.arg ((e i.val 0 : ℂ) + (e i.val 1 : ℂ) * Complex.I) + turn i.val) =
          e (i.val + 1) 0 := by
        rw [Real.cos_add, hc, hs]; linarith
      have hsin_sum : Real.sin (Complex.arg ((e i.val 0 : ℂ) + (e i.val 1 : ℂ) * Complex.I) + turn i.val) =
          e (i.val + 1) 1 := by
        rw [Real.sin_add, hc, hs]; linarith
      dsimp only [a]
      rw [← Real.Angle.coe_add]
      exact angle_eq_of_cos_sin (by rw [hc2, hnext_e, hcos_sum]) (by rw [hs2, hnext_e, hsin_sum])
  · intro i j
    have hqA : q j ∈ A := hVA (hqV j)
    obtain ⟨hc, hs⟩ := unit_cos_sin_arg (e i.val) (he_unit i.val)
    have hcos_a : Real.cos (a i).toReal = e i.val 0 := by simpa [a] using hc
    have hsin_a : Real.sin (a i).toReal = e i.val 1 := by simpa [a] using hs
    dsimp only
    have hval : ⟪q j - q i, u ((a i).toReal + Real.pi / 2)⟫_ℝ =
        (c (i.val + 1) 0 - c i.val 0) * (q j 1 - c i.val 1) -
        (c (i.val + 1) 1 - c i.val 1) * (q j 0 - c i.val 0) := by
      rw [inner_coord]; simp [u, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hcos_a, hsin_a, e, q]; ring
    change 0 ≤ ⟪q j - q i, u ((a i).toReal + Real.pi / 2)⟫_ℝ
    rw [hval]
    by_cases h1 : q j = c i.val
    · rw [h1]; ring_nf; exact le_rfl
    · by_cases h2 : q j = c (i.val + 1)
      · rw [h2]; ring_nf; exact le_rfl
      · exact ((hcedge i.val).2 (q j) hqA h1 h2).le
  · intro p hp i
    obtain ⟨hc, hs⟩ := unit_cos_sin_arg (e i.val) (he_unit i.val)
    have hcos_a : Real.cos (a i).toReal = e i.val 0 := by simpa [a] using hc
    have hsin_a : Real.sin (a i).toReal = e i.val 1 := by simpa [a] using hs
    dsimp only
    have hval : ⟪p - q i, u ((a i).toReal + Real.pi / 2)⟫_ℝ =
        (c (i.val + 1) 0 - c i.val 0) * (p 1 - c i.val 1) -
        (c (i.val + 1) 1 - c i.val 1) * (p 0 - c i.val 0) := by
      rw [inner_coord]; simp [u, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hcos_a, hsin_a, e, q]; ring
    change 0 ≤ ⟪p - q i, u ((a i).toReal + Real.pi / 2)⟫_ℝ
    rw [hval]
    by_cases h1 : p = c i.val
    · rw [h1]; ring_nf; exact le_rfl
    · by_cases h2 : p = c (i.val + 1)
      · rw [h2]; ring_nf; exact le_rfl
      · exact ((hcedge i.val).2 p hp h1 h2).le

-- ## Hypotheses H1 (`BigTurn`) and H2 (`OpenRim` + pin motion)

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  let t := Real.sqrt 3; let D0 := Real.sqrt (2 * t / Real.pi * n)
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → D < D0 →
  (∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card) →
  (∃ v ∈ V, ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ dist v a = 1 ∧ dist v b = 1 ∧
    ⟪v - a, b - v⟫_ℝ < Real.cos (1 / 100)) →
  False

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  let t := Real.sqrt 3; let D0 := Real.sqrt (2 * t / Real.pi * n)
  let K := (Real.pi / t * D0 + Real.pi / 3) / (Real.pi / 18 - t / 12)
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q = 1)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → D0 - 2 / t ≤ D → D < D0 →
  (n - K ≤ ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / t)).card)).card : ℝ)) →
  ((V.card : ℝ) ≤ K) →
  (∀ w : ℝ² → ℝ², (∀ p ∈ V, w p = 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D) ∧
    (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
    (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
  (4 * I.card + 2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)).card) →
  (∃ p ∈ A, p ∉ V ∧ ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist p r = 1 ∧
    (p - q) 0 * (p - r) 1 - (p - q) 1 * (p - r) 0 ≠ 0) →
  (∃ s : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ s p q ∧ s p q = s q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 → dist p q = 1 ∧ (p ∉ V ∨ q ∉ V)) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ V ∨ q ∉ V → 0 < s p q) ∧
    ∀ p ∈ A, p ∉ V → ∑ q ∈ A, s p q • (p - q) = 0) →
  (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
  (∃ v ∈ V, (V.filter (fun u => dist v u = 1)).card ≤ 1) →
  (∃ w : ℝ² → ℝ², (∀ p ∈ V, ∀ q ∈ V, dist p q = 1 → 0 < ⟪p - q, w p - w q⟫_ℝ) ∧
    (∀ p ∈ V, ∀ q ∈ V, dist p q = D → ⟪p - q, w p - w q⟫_ℝ < 0)) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

theorem main : H1 → H2 →
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 65] with n hn1 hn2 hn65
  dsimp only at hn1 hn2 ⊢
  intro A hcard hsep hDlo hDhi hdeg hVcard hrig hstress hbars hnc hpos htf hnoRim
  set D := diam (A : Set ℝ²)
  set V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  have hD2 : 2 ≤ D := diam_ge_two A (by omega) hsep
  have hD1 : D ≠ 1 := by linarith
  have hV_iff : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = D := fun x => Finset.mem_filter
  have hVA : V ⊆ A := fun x hx => (Finset.mem_filter.mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = D := fun v hv => (Finset.mem_filter.mp hv).2
  by_cases hopen : ∃ v ∈ V, (V.filter (fun u => dist v u = 1)).card ≤ 1
  · -- OpenRim case: construct Gordan velocity field on V and invoke H2
    obtain ⟨v0, hv0V, hv0deg⟩ := hopen
    have hw_ex : ∃ w : ℝ² → ℝ²,
        (∀ p ∈ V, ∀ q ∈ V, dist p q = 1 → 0 < ⟪p - q, w p - w q⟫_ℝ) ∧
        (∀ p ∈ V, ∀ q ∈ V, dist p q = D → ⟪p - q, w p - w q⟫_ℝ < 0) := by
      rcases alt V D hD1 with hw | ⟨β, hβ, hβs, hβne, heq⟩
      · exact hw
      · exfalso
        obtain ⟨v0', hv0'A, hv0'd⟩ := hWV v0 hv0V
        have hact := exposed_active A V hsep hD2 hVA hWV β hβ hβs heq hβne v0 (hVA hv0V) _ _
          (expose_all A v0 v0' hv0'A hv0'd)
        obtain ⟨u1, u2, hne, hu1β, hd1, hu2β, hd2⟩ := two_active A V hsep hD2 hVA hWV β hβ hβs heq v0 hact
        have hu1V : u1 ∈ V.filter (fun u => dist v0 u = 1) :=
          Finset.mem_filter.mpr ⟨(hβs v0 u1 hu1β).2.1, hd1⟩
        have hu2V : u2 ∈ V.filter (fun u => dist v0 u = 1) :=
          Finset.mem_filter.mpr ⟨(hβs v0 u2 hu2β).2.1, hd2⟩
        have h2 := Finset.one_lt_card.mpr ⟨u1, hu1V, u2, hu2V, hne⟩
        omega
    exact hn2 A hcard hsep hDlo hDhi hdeg hVcard hrig hstress hbars hnc hpos htf ⟨v0, hv0V, hv0deg⟩ hw_ex
  · -- Closed rim (`¬OpenRim`): either `BigTurn` (contradicts H1) or `HasRim` (contradicts hnoRim)
    push Not at hopen
    have htwo : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card := fun v hv => by
      have := hopen v hv; omega
    by_cases hbig : ∃ v ∈ V, ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ dist v a = 1 ∧ dist v b = 1 ∧
        ⟪v - a, b - v⟫_ℝ < Real.cos (1 / 100)
    · exact False.elim (hn1 A hcard hsep hDhi htwo hbig)
    · push Not at hbig
      have hVne : V.Nonempty := by
        obtain ⟨ω, lam, _, _, _, hlamD, hlam1, _⟩ := hstress
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hzero : ∀ p ∈ A, ∀ q ∈ A, lam p q = 0 := by
          intro p hp q hq; by_contra hnz
          have hpV : p ∈ V := Finset.mem_filter.mpr ⟨hp, q, hq, hlamD p hp q hq hnz⟩
          rw [hne] at hpV; exact Finset.notMem_empty p hpV
        have hs0 : ∑ p ∈ A, ∑ q ∈ A, lam p q = 0 :=
          Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => hzero p hp q hq
        linarith
      exact False.elim (hnoRim (exists_hasRim_of_closed_small_turn A V hV_iff hsep hD2 hVne htwo hbig))

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
