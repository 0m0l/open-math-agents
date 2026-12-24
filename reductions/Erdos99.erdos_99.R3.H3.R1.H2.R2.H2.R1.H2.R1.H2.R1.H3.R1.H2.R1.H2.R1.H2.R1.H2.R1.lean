import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1` of `DeepRim`

Splits `DeepRim` (closed equilateral rim with turns `≤ 1/100` and an active interior point at depth `> 2`) into:
- `H1` (`DeepRimPop`): a relaxed `k`-pop (`1 ≤ k ≤ 8`) yields a smaller-diameter `n`-point set (proved immediately in `H1.lean` via Gordan on the open chain `V \ S`);
- `H2` (`DeepRimStressed`): `¬k-pop`, full K0 single-pin (`deg_V(p) ≤ 1` for `p ∈ I`) and single-bar (`deg_I(v) ≤ 1` for `v ∈ V`) bounds, Reinhardt diameter squeeze `1/(2 sin(π/2m)) ≤ D ≤ 1/sin(π/m)`, `DeepElem`, and an intrinsic rim stress `(ω, lam)` supported purely on `V`;
- `H3` (`DeepRimOpenStress`): same K0 + Reinhardt + `DeepElem` + `¬k-pop` structure, together with a Gordan velocity field `w` strictly opening all rim edges and shortening all diameters on `V` (so only the interior truss locks the pins).
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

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


-- ## Gordan alternative on a pin subset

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


-- ## DeepRim structural extraction: K0 pin/bar bounds, DeepElem, Reinhardt squeeze, and Gordan split

lemma cos_ge_one_sub_half_sq {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have h2 : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by linarith)
  have h3 : 0 ≤ Real.sin (x / 2) ∨ Real.sin (x / 2) ≤ 0 := le_total _ _
  have h4 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rcases h3 with hs | hs
    · nlinarith
    · have h5 : -Real.sin (x / 2) ≤ x / 2 := by
        have := Real.sin_le (by linarith : (0 : ℝ) ≤ x / 2)
        have h6 : |Real.sin (x / 2)| ≤ x / 2 := by
          have := Real.abs_sin_le_abs (x := x / 2)
          rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x / 2)] at this
        linarith [(abs_le.mp h6).1]
      nlinarith
  nlinarith

lemma cos_ge_one_sub_half_sq_abs (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs]
  have h := cos_ge_one_sub_half_sq (abs_nonneg x)
  rwa [sq_abs] at h

/-- Along an arc of at least 3 unit steps whose total turn is `< π` and individual steps `≤ 1/100`,
the chord length strictly exceeds `2`. -/
lemma chord_gt_two_of_arc (c : ℕ → ℝ²) (α : ℕ → ℝ)
    (hstep : ∀ k, 0 < α (k + 1) - α k ∧ α (k + 1) - α k ≤ 1 / 100)
    (hedge : ∀ k, c (k + 1) - c k = WithLp.toLp 2 ![Real.cos (α k), Real.sin (α k)])
    {a b : ℕ} (hab : a + 3 ≤ b) (htot : α (b - 1) - α a < Real.pi) :
    2 < dist (c a) (c b) := by
  have hmono : ∀ u v, u ≤ v → α u ≤ α v := by
    intro u v huv
    have hgen : ∀ d, α u ≤ α (u + d) := fun d => by
      induction d with
      | zero => simp
      | succ s ih => rw [← Nat.add_assoc]; linarith [(hstep (u + s)).1]
    have := hgen (v - u); rwa [Nat.add_sub_cancel' huv] at this
  let θ : ℝ := (α a + α (b - 1)) / 2
  let uθ : ℝ² := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have huθ_norm : ‖uθ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [uθ, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have htel : c b - c a = ∑ k ∈ Finset.Ico a b, (c (k + 1) - c k) := by
    have hgen : ∀ d, c (a + d) - c a = ∑ k ∈ Finset.Ico a (a + d), (c (k + 1) - c k) := by
      intro d; induction d with
      | zero => simp
      | succ s ih =>
        rw [show a + (s + 1) = (a + s) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : a ≤ a + s), ← ih]
        abel
    have := hgen (b - a); rwa [Nat.add_sub_cancel' (by omega : a ≤ b)] at this
  have hdot_eq : ⟪c b - c a, uθ⟫_ℝ = ∑ k ∈ Finset.Ico a b, Real.cos (α k - θ) := by
    rw [htel, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hedge k, inner_coord]
    simp only [uθ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_sub]
  have hterm_nn : ∀ k ∈ Finset.Ico a b, 0 ≤ Real.cos (α k - θ) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have hlo : α a ≤ α k := hmono a k hk1
    have hhi : α k ≤ α (b - 1) := hmono k (b - 1) (by omega)
    have h1 : -(Real.pi / 2) ≤ α k - θ := by dsimp only [θ]; linarith
    have h2 : α k - θ ≤ Real.pi / 2 := by dsimp only [θ]; linarith
    exact Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩
  have hcos_99 : ∀ x : ℝ, |x| ≤ 1 / 20 → (99 / 100 : ℝ) ≤ Real.cos x := fun x hx => by
    have h1 := cos_ge_one_sub_half_sq_abs x
    have h2 : x ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
    linarith
  have hdot_gt : 2 < ∑ k ∈ Finset.Ico a b, Real.cos (α k - θ) := by
    by_cases hsmall : α (b - 1) - α a ≤ 1 / 10
    · have hsub : Finset.Ico a (a + 3) ⊆ Finset.Ico a b := Finset.Ico_subset_Ico_right hab
      have h3 : (297 / 100 : ℝ) ≤ ∑ k ∈ Finset.Ico a (a + 3), Real.cos (α k - θ) := by
        calc (297 / 100 : ℝ)
            = ∑ _k ∈ Finset.Ico a (a + 3), (99 / 100 : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul]; norm_num
          _ ≤ ∑ k ∈ Finset.Ico a (a + 3), Real.cos (α k - θ) := by
                refine Finset.sum_le_sum fun k hk => hcos_99 _ ?_
                obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
                have hlo := hmono a k hk1
                have hhi := hmono k (b - 1) (by omega)
                exact abs_le.mpr ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hterm_nn k hk)
      linarith
    · push Not at hsmall
      -- Find first r₀ ∈ Ico a b with θ - 1/20 ≤ α r₀; then r₀, r₀+1, r₀+2 all lie in [θ - 1/20, θ + 1/20]
      let S := (Finset.Ico a b).filter (fun k => θ - 1 / 20 ≤ α k)
      have hSne : S.Nonempty := ⟨b - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only [θ]; linarith⟩⟩
      let r₀ := S.min' hSne
      have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hSne
      have hr₀_ico : r₀ ∈ Finset.Ico a b := (Finset.mem_filter.mp hr₀_mem).1
      have hr₀_lo : θ - 1 / 20 ≤ α r₀ := (Finset.mem_filter.mp hr₀_mem).2
      have hr₀_gt_a : a < r₀ := by
        rcases eq_or_lt_of_le (Finset.mem_Ico.mp hr₀_ico).1 with heq | hgt
        · rw [← heq] at hr₀_lo; dsimp only [θ] at hr₀_lo; linarith
        · exact hgt
      have hprev_lt : α (r₀ - 1) < θ - 1 / 20 := by
        have hr₀_lt_b : r₀ < b := (Finset.mem_Ico.mp hr₀_ico).2
        by_contra hge; push Not at hge
        have hmem : r₀ - 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hge⟩
        have := Finset.min'_le S (r₀ - 1) hmem
        omega
      have hr₀_hi : α r₀ ≤ θ - 4 / 100 := by
        have hs := (hstep (r₀ - 1)).2
        rw [show r₀ - 1 + 1 = r₀ by omega] at hs
        linarith
      have hr1_hi : α (r₀ + 1) ≤ θ - 3 / 100 := by linarith [(hstep r₀).2]
      have hr2_hi : α (r₀ + 2) ≤ θ - 2 / 100 := by linarith [(hstep (r₀ + 1)).2]
      have hr2_lt_b : r₀ + 2 < b - 1 := by
        by_contra hge; push Not at hge
        have := hmono (b - 1) (r₀ + 2) hge
        dsimp only [θ] at hr2_hi; linarith
      have hsub : Finset.Ico r₀ (r₀ + 3) ⊆ Finset.Ico a b := by
        intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have h3 : (297 / 100 : ℝ) ≤ ∑ k ∈ Finset.Ico r₀ (r₀ + 3), Real.cos (α k - θ) := by
        calc (297 / 100 : ℝ)
            = ∑ _k ∈ Finset.Ico r₀ (r₀ + 3), (99 / 100 : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul]; norm_num
          _ ≤ ∑ k ∈ Finset.Ico r₀ (r₀ + 3), Real.cos (α k - θ) := by
                refine Finset.sum_le_sum fun k hk => hcos_99 _ ?_
                obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
                have hlo := hmono r₀ k hk1
                have hhi := hmono k (r₀ + 2) (by omega)
                exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hterm_nn k hk)
      linarith
  have hcs := real_inner_le_norm (c b - c a) uθ
  rw [hdot_eq, huθ_norm, mul_one, ← dist_eq_norm, dist_comm] at hcs
  linarith

/-- If a vertex `p ∉ V` has distance 1 to `a = c i` and `b = c (i+2)` on a rim with turn
`t ≤ 1/100` at `v = c (i+1)`, then `dist p v < 1`, contradicting 1-separation. -/
lemma no_two_step_pin_neighbor (a v b p : ℝ²)
    (hav : dist a v = 1) (hvb : dist v b = 1)
    (hpa : dist p a = 1) (hpb : dist p b = 1)
    (hab : a ≠ b) (hpv : p ≠ v) (hsep : 1 ≤ dist p v)
    (hturn : (3 / 4 : ℝ) < ⟪v - a, b - v⟫_ℝ) : False := by
  let x : ℝ² := a - v
  let y : ℝ² := b - v
  let z : ℝ² := p - v
  have hnx : ‖x‖ = 1 := by rw [← dist_eq_norm]; exact hav
  have hny : ‖y‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hvb
  have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpv)
  have hzx : ‖z - x‖ = 1 := by
    have : z - x = p - a := by dsimp only [z, x]; abel
    rw [this, ← dist_eq_norm]; exact hpa
  have hzy : ‖z - y‖ = 1 := by
    have : z - y = p - b := by dsimp only [z, y]; abel
    rw [this, ← dist_eq_norm]; exact hpb
  have hix : ‖z‖ ^ 2 = 2 * ⟪z, x⟫_ℝ := by
    have h := norm_sub_sq_real z x; rw [hzx, hnx] at h; linarith
  have hiy : ‖z‖ ^ 2 = 2 * ⟪z, y⟫_ℝ := by
    have h := norm_sub_sq_real z y; rw [hzy, hny] at h; linarith
  have hperp1 : ⟪z, x - y⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  have hperp2 : ⟪x + y, x - y⟫_ℝ = 0 := by
    rw [inner_add_left, inner_sub_right x x y, inner_sub_right y x y, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm y x, hnx, hny]; ring
  have hxy_ne : x - y ≠ 0 := by
    have : x - y = a - b := by dsimp only [x, y]; abel
    rw [this]; exact sub_ne_zero.mpr hab
  have hxy_sq : (x - y) 0 ^ 2 + (x - y) 1 ^ 2 ≠ 0 := by
    intro h
    apply hxy_ne; ext i; fin_cases i
    · have : (x - y) 0 ^ 2 = 0 := by linarith [sq_nonneg ((x - y) 0), sq_nonneg ((x - y) 1)]
      exact sq_eq_zero_iff.mp this
    · have : (x - y) 1 ^ 2 = 0 := by linarith [sq_nonneg ((x - y) 0), sq_nonneg ((x - y) 1)]
      exact sq_eq_zero_iff.mp this
  have hcr0 : z 0 * (x + y) 1 - z 1 * (x + y) 0 = 0 := by
    rw [inner_coord] at hperp1 hperp2
    have h1 : (x - y) 0 * (z 0 * (x + y) 1 - z 1 * (x + y) 0) = 0 := by
      linear_combination (x + y) 1 * hperp1 - z 1 * hperp2
    have h2 : (x - y) 1 * (z 0 * (x + y) 1 - z 1 * (x + y) 0) = 0 := by
      linear_combination -(x + y) 0 * hperp1 + z 0 * hperp2
    have h3 : ((x - y) 0 ^ 2 + (x - y) 1 ^ 2) * (z 0 * (x + y) 1 - z 1 * (x + y) 0) = 0 := by
      linear_combination (x - y) 0 * h1 + (x - y) 1 * h2
    exact (mul_eq_zero.mp h3).resolve_left hxy_sq
  have hlag : ‖z‖ ^ 2 * ‖x + y‖ ^ 2 = ⟪z, x + y⟫_ℝ ^ 2 := by
    have hnz2 : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_coord]; ring
    have hnxy2 : ‖x + y‖ ^ 2 = (x + y) 0 ^ 2 + (x + y) 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_coord]; ring
    rw [hnz2, hnxy2, inner_coord]
    linear_combination (z 0 * (x + y) 1 - z 1 * (x + y) 0) * hcr0
  have hdot_sum : ⟪z, x + y⟫_ℝ = ‖z‖ ^ 2 := by rw [inner_add_right]; linarith
  rw [hdot_sum] at hlag
  have hnorm_eq : ‖z‖ ^ 2 = ‖x + y‖ ^ 2 := by nlinarith only [hlag, sq_pos_of_pos hnz_pos]
  have hxy_small : ‖x + y‖ ^ 2 < 1 := by
    rw [norm_add_sq_real, hnx, hny]
    have hneg : ⟪x, y⟫_ℝ = -⟪v - a, b - v⟫_ℝ := by
      have hx : x = -(v - a) := by dsimp only [x]; abel
      rw [hx, inner_neg_left]
    linarith
  have hsep_sq : 1 ≤ ‖z‖ ^ 2 := by
    have h1 : 1 ≤ ‖z‖ := by rwa [← dist_eq_norm]
    nlinarith only [h1]
  linarith

/-- In a triangle-free convex rim with turn `t ∈ (0, π)`, each rim vertex `v` has at most one
unit neighbor strictly inside the rim wedge. -/
lemma single_truss_bar_at_vertex (v a b p₁ p₂ : ℝ²)
    (hva : dist v a = 1) (hvb : dist v b = 1)
    (hp1 : dist v p₁ = 1) (hp2 : dist v p₂ = 1)
    (h1_gt : 1 < dist p₁ a) (h1_gt' : 1 < dist p₁ b)
    (h2_gt : 1 < dist p₂ a) (h2_gt' : 1 < dist p₂ b)
    (h12_gt : 1 < dist p₁ p₂)
    (hturn_pos : 0 < (b 0 - v 0) * (a 1 - v 1) - (b 1 - v 1) * (a 0 - v 0))
    (hp1_in1 : 0 < (b 0 - v 0) * (p₁ 1 - v 1) - (b 1 - v 1) * (p₁ 0 - v 0))
    (hp1_in2 : 0 < (v 0 - a 0) * (p₁ 1 - a 1) - (v 1 - a 1) * (p₁ 0 - a 0))
    (hp2_in1 : 0 < (b 0 - v 0) * (p₂ 1 - v 1) - (b 1 - v 1) * (p₂ 0 - v 0))
    (hp2_in2 : 0 < (v 0 - a 0) * (p₂ 1 - a 1) - (v 1 - a 1) * (p₂ 0 - a 0)) : False := by
  let e3 : ℝ² := b - v
  let e0 : ℝ² := a - v
  let w1 : ℝ² := p₁ - v
  let w2 : ℝ² := p₂ - v
  have hunit : ∀ w : ℝ², ‖w‖ = 1 → w 0 ^ 2 + w 1 ^ 2 = 1 := fun w hw => by
    have h : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_coord]; ring
    rw [hw, one_pow] at h; exact h.symm
  have he3_u : e3 0 ^ 2 + e3 1 ^ 2 = 1 := hunit e3 (by rw [← dist_eq_norm, dist_comm]; exact hvb)
  have he0_u : e0 0 ^ 2 + e0 1 ^ 2 = 1 := hunit e0 (by rw [← dist_eq_norm, dist_comm]; exact hva)
  have hw1_u : w1 0 ^ 2 + w1 1 ^ 2 = 1 := hunit w1 (by rw [← dist_eq_norm, dist_comm]; exact hp1)
  have hw2_u : w2 0 ^ 2 + w2 1 ^ 2 = 1 := hunit w2 (by rw [← dist_eq_norm, dist_comm]; exact hp2)
  -- Rotate into frame where e3 = (1, 0) and inward normal is (0, 1)
  let rx : ℝ² → ℝ := fun w => e3 0 * w 0 + e3 1 * w 1
  let ry : ℝ² → ℝ := fun w => e3 0 * w 1 - e3 1 * w 0
  have hnorm_r : ∀ w : ℝ², rx w ^ 2 + ry w ^ 2 = w 0 ^ 2 + w 1 ^ 2 := fun w => by
    simp only [rx, ry]; linear_combination (w 0 ^ 2 + w 1 ^ 2) * he3_u
  have hdot_r : ∀ u w : ℝ², rx u * rx w + ry u * ry w = ⟪u, w⟫_ℝ := fun u w => by
    rw [inner_coord]; simp only [rx, ry]; linear_combination (u 0 * w 0 + u 1 * w 1) * he3_u
  have hcr_r : ∀ u w : ℝ², rx u * ry w - ry u * rx w = u 0 * w 1 - u 1 * w 0 := fun u w => by
    simp only [rx, ry]; linear_combination (u 0 * w 1 - u 1 * w 0) * he3_u
  have hinner_lt : ∀ x y : ℝ², ‖x‖ = 1 → ‖y‖ = 1 → 1 < dist (v + x) (v + y) → ⟪x, y⟫_ℝ < 1 / 2 := by
    intro x y hx hy hgt
    have h1 : 1 < ‖x - y‖ := by
      have : (v + x) - (v + y) = x - y := by abel
      rwa [dist_eq_norm, this] at hgt
    have hsq := norm_sub_sq_real x y
    rw [hx, hy] at hsq
    have h1sq : (1 : ℝ) < ‖x - y‖ ^ 2 := by nlinarith only [h1]
    linarith
  have hφ_prop : ∀ w : ℝ², w 0 ^ 2 + w 1 ^ 2 = 1 → 0 < ry w →
      Real.cos (Real.arccos (rx w)) = rx w ∧ Real.sin (Real.arccos (rx w)) = ry w ∧
      0 < Real.arccos (rx w) ∧ Real.arccos (rx w) < Real.pi := by
    intro w hwu hry
    have hsq : rx w ^ 2 + ry w ^ 2 = 1 := by rw [hnorm_r, hwu]
    have hsq_lt : rx w ^ 2 < 1 := by linarith [sq_pos_of_pos hry]
    have hlo : -1 < rx w := by
      by_contra h; push Not at h; nlinarith only [h, hsq_lt]
    have hhi : rx w < 1 := by
      by_contra h; push Not at h; nlinarith only [h, hsq_lt]
    have hsin : Real.sin (Real.arccos (rx w)) = ry w := by
      rw [Real.sin_arccos, show 1 - rx w ^ 2 = ry w ^ 2 by linarith, Real.sqrt_sq hry.le]
    refine ⟨Real.cos_arccos hlo.le hhi.le, hsin, ?_, ?_⟩
    · rw [← Real.arccos_one]; exact Real.arccos_lt_arccos hlo.le hhi le_rfl
    · rw [show Real.pi = Real.arccos (-1) from Real.arccos_neg_one.symm]
      exact Real.arccos_lt_arccos le_rfl hlo hhi.le
  have hry_e0 : 0 < ry e0 := by simpa [ry, e3, e0] using hturn_pos
  have hry_w1 : 0 < ry w1 := by simpa [ry, e3, w1] using hp1_in1
  have hry_w2 : 0 < ry w2 := by simpa [ry, e3, w2] using hp2_in1
  obtain ⟨hc0, hs0, h0_pos, h0_lt⟩ := hφ_prop e0 he0_u hry_e0
  obtain ⟨hc1, hs1, h1_pos, h1_lt⟩ := hφ_prop w1 hw1_u hry_w1
  obtain ⟨hc2, hs2, h2_pos, h2_lt⟩ := hφ_prop w2 hw2_u hry_w2
  let φ0 := Real.arccos (rx e0)
  let φ1 := Real.arccos (rx w1)
  let φ2 := Real.arccos (rx w2)
  have hlt_φ0 : ∀ w : ℝ², w 0 ^ 2 + w 1 ^ 2 = 1 → 0 < ry w →
      0 < w 0 * e0 1 - w 1 * e0 0 → Real.arccos (rx w) < φ0 := by
    intro w hwu hry hcr
    obtain ⟨hc, hs, hpos, hlt⟩ := hφ_prop w hwu hry
    have hsin_pos : 0 < Real.sin (φ0 - Real.arccos (rx w)) := by
      rw [Real.sin_sub, hs0, hc0, hs, hc]
      have := hcr_r w e0; linarith
    by_contra hge; push Not at hge
    have hneg : Real.sin (Real.arccos (rx w) - φ0) ≥ 0 :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [show φ0 - Real.arccos (rx w) = -(Real.arccos (rx w) - φ0) by ring, Real.sin_neg] at hsin_pos
    linarith
  have hcr1 : 0 < w1 0 * e0 1 - w1 1 * e0 0 := by
    have : w1 0 * e0 1 - w1 1 * e0 0 = (v 0 - a 0) * (p₁ 1 - a 1) - (v 1 - a 1) * (p₁ 0 - a 0) := by
      simp only [w1, e0, PiLp.sub_apply]; ring
    linarith
  have hcr2 : 0 < w2 0 * e0 1 - w2 1 * e0 0 := by
    have : w2 0 * e0 1 - w2 1 * e0 0 = (v 0 - a 0) * (p₂ 1 - a 1) - (v 1 - a 1) * (p₂ 0 - a 0) := by
      simp only [w2, e0, PiLp.sub_apply]; ring
    linarith
  have hφ1_lt_0 : φ1 < φ0 := hlt_φ0 w1 hw1_u hry_w1 hcr1
  have hφ2_lt_0 : φ2 < φ0 := hlt_φ0 w2 hw2_u hry_w2 hcr2
  have hgap : ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ Real.pi → Real.cos (β - α) < 1 / 2 → Real.pi / 3 < β - α := by
    intro α β hα hαβ hβ hcos
    by_contra hle; push Not at hle
    have hge : Real.cos (Real.pi / 3) ≤ Real.cos (β - α) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
    rw [Real.cos_pi_div_three] at hge; linarith
  have hcos_1_e3 : Real.cos (φ1 - 0) < 1 / 2 := by
    rw [sub_zero, hc1]
    have h1 := hinner_lt w1 e3 (by rw [← dist_eq_norm, dist_comm]; exact hp1)
      (by rw [← dist_eq_norm, dist_comm]; exact hvb) (by simpa [w1, e3] using h1_gt')
    rw [inner_coord] at h1; dsimp only [rx]; linarith
  have hcos_2_e3 : Real.cos (φ2 - 0) < 1 / 2 := by
    rw [sub_zero, hc2]
    have h1 := hinner_lt w2 e3 (by rw [← dist_eq_norm, dist_comm]; exact hp2)
      (by rw [← dist_eq_norm, dist_comm]; exact hvb) (by simpa [w2, e3] using h2_gt')
    rw [inner_coord] at h1; dsimp only [rx]; linarith
  have hcos_0_1 : Real.cos (φ0 - φ1) < 1 / 2 := by
    rw [Real.cos_sub, hc0, hc1, hs0, hs1, hdot_r]
    exact hinner_lt e0 w1 (by rw [← dist_eq_norm, dist_comm]; exact hva)
      (by rw [← dist_eq_norm, dist_comm]; exact hp1) (by simpa [e0, w1, dist_comm] using h1_gt)
  have hcos_0_2 : Real.cos (φ0 - φ2) < 1 / 2 := by
    rw [Real.cos_sub, hc0, hc2, hs0, hs2, hdot_r]
    exact hinner_lt e0 w2 (by rw [← dist_eq_norm, dist_comm]; exact hva)
      (by rw [← dist_eq_norm, dist_comm]; exact hp2) (by simpa [e0, w2, dist_comm] using h2_gt)
  have hcos_12 : Real.cos (φ2 - φ1) < 1 / 2 := by
    rw [Real.cos_sub, hc2, hc1, hs2, hs1, hdot_r]
    exact hinner_lt w2 w1 (by rw [← dist_eq_norm, dist_comm]; exact hp2)
      (by rw [← dist_eq_norm, dist_comm]; exact hp1) (by simpa [w1, w2, dist_comm] using h12_gt)
  rcases le_total φ1 φ2 with hle | hle
  · have g1 := hgap 0 φ1 le_rfl h1_pos.le h1_lt.le hcos_1_e3
    have g2 := hgap φ1 φ2 h1_pos.le hle h2_lt.le hcos_12
    have g3 := hgap φ2 φ0 h2_pos.le hφ2_lt_0.le h0_lt.le hcos_0_2
    linarith
  · have g1 := hgap 0 φ2 le_rfl h2_pos.le h2_lt.le hcos_2_e3
    have g2 := hgap φ2 φ1 h2_pos.le hle h1_lt.le (by rw [← Real.cos_neg, neg_sub]; exact hcos_12)
    have g3 := hgap φ1 φ0 h1_pos.le hφ1_lt_0.le h0_lt.le hcos_0_1
    linarith

/-- Unpack an equilibrium stress `β` on `V` (from `alt V D`) into normalized `(ω, lam)` on `V`
with `∑ lam = 1`, `∑ ω = D^2`, `ω ≠ 0 ↔ dist = 1` on `V`, and every `v ∈ V` carrying `lam`. -/
lemma stress_unpack_V (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (β : ℝ² → ℝ² → ℝ)
    (hβ : ∀ p q, 0 ≤ β p q ∧ β p q = β q p)
    (hβs : ∀ p q, β p q ≠ 0 → p ∈ V ∧ q ∈ V ∧ (dist p q = 1 ∨ dist p q = diam (A : Set ℝ²)))
    (hβne : ∃ p q, β p q ≠ 0)
    (heq : ∀ v ∈ V, ∀ X : ℝ²,
      ∑ q ∈ V, β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, X⟫_ℝ) = 0) :
    ∃ ω lam : ℝ² → ℝ² → ℝ,
      (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
      (∀ p ∈ V, ∀ q ∈ V, ω p q ≠ 0 ↔ dist p q = 1) ∧
      (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
      (∀ p ∈ V, ∀ q ∈ V, lam p q ≠ 0 → dist p q = diam (A : Set ℝ²)) ∧
      (∀ v ∈ V, ∃ q ∈ V, lam v q ≠ 0) ∧
      (∑ p ∈ V, ∑ q ∈ V, lam p q = 1) ∧
      (∑ p ∈ V, ∑ q ∈ V, ω p q = diam (A : Set ℝ²) ^ 2) ∧
      (∀ p ∈ V, ∑ q ∈ V, ω p q • (p - q) = ∑ q ∈ V, lam p q • (p - q)) := by
  classical
  let D := diam (A : Set ℝ²)
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = D := fun v hv => ((hV v).mp hv).2
  have hD1 : D ≠ 1 := by linarith
  let ω0 : ℝ² → ℝ² → ℝ := fun p q => if p ∈ V ∧ q ∈ V ∧ dist p q = 1 then β p q else 0
  let lam0 : ℝ² → ℝ² → ℝ := fun p q => if p ∈ V ∧ q ∈ V ∧ dist p q = D then β p q else 0
  have hω0_sym : ∀ p q, 0 ≤ ω0 p q ∧ ω0 p q = ω0 q p := fun p q => by
    dsimp only [ω0]; constructor
    · split_ifs; exact (hβ p q).1; exact le_rfl
    · by_cases h : p ∈ V ∧ q ∈ V ∧ dist p q = 1
      · rw [if_pos h, if_pos ⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩, (hβ p q).2]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.1, h'.1, by rw [dist_comm]; exact h'.2.2⟩)]
  have hlam0_sym : ∀ p q, 0 ≤ lam0 p q ∧ lam0 p q = lam0 q p := fun p q => by
    dsimp only [lam0]; constructor
    · split_ifs; exact (hβ p q).1; exact le_rfl
    · by_cases h : p ∈ V ∧ q ∈ V ∧ dist p q = D
      · rw [if_pos h, if_pos ⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩, (hβ p q).2]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.1, h'.1, by rw [dist_comm]; exact h'.2.2⟩)]
  have hbal0 : ∀ v ∈ V, ∑ q ∈ V, ω0 v q • (v - q) = ∑ q ∈ V, lam0 v q • (v - q) := by
    intro v hv
    let X : ℝ² := ∑ q ∈ V, ω0 v q • (v - q) - ∑ q ∈ V, lam0 v q • (v - q)
    have hX0 : ⟪X, X⟫_ℝ = 0 := by
      have hdot : ⟪X, X⟫_ℝ = ∑ q ∈ V, β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, X⟫_ℝ) := by
        dsimp only [X]
        rw [inner_sub_left, sum_inner, sum_inner, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [real_inner_smul_left, real_inner_smul_left]
        by_cases h1 : dist v q = 1
        · have hneD : ¬ (1 : ℝ) = D := hD1.symm
          simp only [ω0, lam0, hv, hq, h1, hneD, and_self, and_false, if_true, if_false]; ring
        · by_cases h2 : dist v q = D
          · simp only [ω0, lam0, hv, hq, h2, hD1, and_self, and_false, if_true, if_false]; ring
          · have hβ0 : β v q = 0 := by
              by_contra hne; rcases (hβs v q hne).2.2 with h | h
              · exact h1 h
              · exact h2 h
            simp only [ω0, lam0, hv, hq, h1, h2, hβ0, and_false, if_false]; ring
      rw [hdot]; exact heq v hv X
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hX0)
  have hvir0 := virial V D ω0 lam0 (fun p q => (hω0_sym p q).2)
    (fun p hp q hq hne => by dsimp only [ω0] at hne; split_ifs at hne with h; exact h.2.2; exact absurd rfl hne)
    (fun p q => (hlam0_sym p q).2)
    (fun p hp q hq hne => by dsimp only [lam0] at hne; split_ifs at hne with h; exact h.2.2; exact absurd rfl hne)
    hbal0
  let L : ℝ := ∑ p ∈ V, ∑ q ∈ V, lam0 p q
  have hL_pos : 0 < L := by
    obtain ⟨p0, q0, hpq0⟩ := hβne
    obtain ⟨hp0V, hq0V, hd0⟩ := hβs p0 q0 hpq0
    have hpos : 0 < β p0 q0 := lt_of_le_of_ne (hβ p0 q0).1 hpq0.symm
    have hsum_pos : 0 < (∑ p ∈ V, ∑ q ∈ V, ω0 p q) + (∑ p ∈ V, ∑ q ∈ V, lam0 p q) := by
      rcases hd0 with h1 | h2
      · have hle1 : ω0 p0 q0 ≤ ∑ q ∈ V, ω0 p0 q :=
          Finset.single_le_sum (fun q _ => (hω0_sym p0 q).1) hq0V
        have hle2 : ∑ q ∈ V, ω0 p0 q ≤ ∑ p ∈ V, ∑ q ∈ V, ω0 p q :=
          Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun q _ => (hω0_sym p q).1) hp0V
        have hnn : 0 ≤ ∑ p ∈ V, ∑ q ∈ V, lam0 p q :=
          Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => (hlam0_sym p q).1
        have hω0eq : ω0 p0 q0 = β p0 q0 := by simp [ω0, hp0V, hq0V, h1]
        linarith
      · have hle1 : lam0 p0 q0 ≤ ∑ q ∈ V, lam0 p0 q :=
          Finset.single_le_sum (fun q _ => (hlam0_sym p0 q).1) hq0V
        have hle2 : ∑ q ∈ V, lam0 p0 q ≤ ∑ p ∈ V, ∑ q ∈ V, lam0 p q :=
          Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun q _ => (hlam0_sym p q).1) hp0V
        have hnn : 0 ≤ ∑ p ∈ V, ∑ q ∈ V, ω0 p q :=
          Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => (hω0_sym p q).1
        have hlam0eq : lam0 p0 q0 = β p0 q0 := by simp [lam0, D, hp0V, hq0V, h2]
        linarith
    dsimp only [L]; nlinarith only [hsum_pos, hvir0, hD]
  let ω : ℝ² → ℝ² → ℝ := fun p q => ω0 p q / L
  let lam : ℝ² → ℝ² → ℝ := fun p q => lam0 p q / L
  refine ⟨ω, lam, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q; exact ⟨div_nonneg (hω0_sym p q).1 hL_pos.le, by dsimp only [ω]; rw [(hω0_sym p q).2]⟩
  · intro p hp q hq
    constructor
    · intro hne
      have hne0 : ω0 p q ≠ 0 := fun h => hne (by simp [ω, h])
      dsimp only [ω0] at hne0; split_ifs at hne0 with h; exact h.2.2; exact absurd rfl hne0
    · intro hd1
      -- Every unit pair in V must be active: p has exposed_active + two_active, and only 2 unit neighbors in V
      obtain ⟨p', hp'A, hpp'⟩ := hWV p hp
      have hact := exposed_active A V hsep hD hVA hWV β hβ hβs heq hβne p (hVA hp) _ _
        (expose_all A p p' hp'A hpp')
      obtain ⟨u1, u2, hu12, hβ1, hd1', hβ2, hd2'⟩ := two_active A V hsep hD hVA hWV β hβ hβs heq p hact
      have hq_eq : q = u1 ∨ q = u2 := by
        by_contra hne; push Not at hne
        have hu1V := (hβs p u1 hβ1).2.1
        have hu2V := (hβs p u2 hβ2).2.1
        have hp_ne_q : q ≠ p := fun h => by rw [h, dist_self] at hd1; norm_num at hd1
        have hp_ne_u1 : u1 ≠ p := fun h => by rw [h, dist_self] at hd1'; norm_num at hd1'
        have hp_ne_u2 : u2 ≠ p := fun h => by rw [h, dist_self] at hd2'; norm_num at hd2'
        -- By `side` on (p, u1), (p, u2), (p, q): one of the three rays lies strictly between the other two, impossible
        have hsu1 := side A hsep hD p u1 (hVA hp) (hVA hu1V) hd1' (hWV p hp) (hWV u1 hu1V)
          u2 q (hVA hu2V) (hVA hq) hp_ne_u2 (Ne.symm hu12) hp_ne_q hne.1
        have hsu2 := side A hsep hD p u2 (hVA hp) (hVA hu2V) hd2' (hWV p hp) (hWV u2 hu2V)
          u1 q (hVA hu1V) (hVA hq) hp_ne_u1 hu12 hp_ne_q hne.2
        have hsq := side A hsep hD p q (hVA hp) (hVA hq) hd1 (hWV p hp) (hWV q hq)
          u1 u2 (hVA hu1V) (hVA hu2V) hp_ne_u1 (Ne.symm hne.1) hp_ne_u2 (Ne.symm hne.2)
        have hthree : ∀ a b c : ℝ, 0 < a * b → 0 < (-a) * c → 0 < (-b) * (-c) → False := by
          intro a b c h1 h2 h3
          have hprod : 0 < (a * b) * ((-a) * c) * ((-b) * (-c)) := mul_pos (mul_pos h1 h2) h3
          have hneg : (a * b) * ((-a) * c) * ((-b) * (-c)) = -(a * b * c) ^ 2 := by ring
          nlinarith only [hprod, hneg, sq_nonneg (a * b * c)]
        exact hthree
          ((u1 0 - p 0) * (u2 1 - p 1) - (u1 1 - p 1) * (u2 0 - p 0))
          ((u1 0 - p 0) * (q 1 - p 1) - (u1 1 - p 1) * (q 0 - p 0))
          ((u2 0 - p 0) * (q 1 - p 1) - (u2 1 - p 1) * (q 0 - p 0))
          hsu1
          (by convert hsu2 using 1; ring)
          (by convert hsq using 1; ring)
      have hβpq : β p q ≠ 0 := by rcases hq_eq with rfl | rfl; exact hβ1; exact hβ2
      dsimp only [ω, ω0]; rw [if_pos ⟨hp, hq, hd1⟩]; exact div_ne_zero hβpq hL_pos.ne'
  · intro p q; exact ⟨div_nonneg (hlam0_sym p q).1 hL_pos.le, by dsimp only [lam]; rw [(hlam0_sym p q).2]⟩
  · intro p hp q hq hne
    have hne0 : lam0 p q ≠ 0 := fun h => hne (by simp [lam, h])
    dsimp only [lam0] at hne0; split_ifs at hne0 with h; exact h.2.2; exact absurd rfl hne0
  · intro v hv
    -- By expose_all, ∑ ω v q • (v - q) ≠ 0, so some lam v q ≠ 0
    obtain ⟨v', hv'A, hvv'⟩ := hWV v hv
    have hact := exposed_active A V hsep hD hVA hWV β hβ hβs heq hβne v (hVA hv) _ _
      (expose_all A v v' hv'A hvv')
    obtain ⟨u1, _, _, hβ1, hd1', _, _⟩ := two_active A V hsep hD hVA hWV β hβ hβs heq v hact
    have hu1V := (hβs v u1 hβ1).2.1
    by_contra hall; push Not at hall
    have hsum0 : ∑ q ∈ V, lam0 v q • (v - q) = 0 := Finset.sum_eq_zero fun q hq => by
      have h0 : lam0 v q = 0 := by
        have := hall q hq; dsimp only [lam] at this
        exact (div_eq_zero_iff.mp this).resolve_right hL_pos.ne'
      simp [h0]
    have hω_sum0 : ∑ q ∈ V, ω0 v q • (v - q) = 0 := by rw [hbal0 v hv, hsum0]
    let e : ℝ² := v - v'
    have he := expose_all A v v' hv'A hvv'
    have hdot0 : ∑ q ∈ V, ω0 v q * ⟪v - q, e⟫_ℝ = 0 := by
      have := congrArg (fun z : ℝ² => ⟪z, e⟫_ℝ) hω_sum0
      rw [sum_inner, inner_zero_left] at this
      simpa [real_inner_smul_left] using this
    have hterm_nn : ∀ q ∈ V, 0 ≤ ω0 v q * ⟪v - q, e⟫_ℝ := fun q hq => by
      by_cases hqv : q = v
      · rw [hqv, sub_self, inner_zero_left, mul_zero]
      · have hpos : 0 < ⟪v - q, e⟫_ℝ := by
          have := he q (hVA hq) hqv
          rw [inner_coord]; dsimp only [e]; simp only [PiLp.sub_apply]; linarith
        exact mul_nonneg (hω0_sym v q).1 hpos.le
    have hu1_ne : u1 ≠ v := fun h => by rw [h, dist_self] at hd1'; norm_num at hd1'
    have hpos_u1 : 0 < ω0 v u1 * ⟪v - u1, e⟫_ℝ := by
      have hωpos : 0 < ω0 v u1 := by
        dsimp only [ω0]; rw [if_pos ⟨hv, hu1V, hd1'⟩]
        exact lt_of_le_of_ne (hβ v u1).1 hβ1.symm
      have hdot_pos : 0 < ⟪v - u1, e⟫_ℝ := by
        have := he u1 (hVA hu1V) hu1_ne
        rw [inner_coord]; dsimp only [e]; simp only [PiLp.sub_apply]; linarith
      exact mul_pos hωpos hdot_pos
    have hle := Finset.single_le_sum hterm_nn hu1V
    linarith
  · simp only [lam, ← Finset.sum_div]; exact div_self hL_pos.ne'
  · simp only [ω, ← Finset.sum_div, hvir0]; exact mul_div_cancel_right₀ (D ^ 2) hL_pos.ne'
  · intro p hp
    have h := congrArg (fun z : ℝ² => L⁻¹ • z) (hbal0 p hp)
    simp only [Finset.smul_sum, smul_smul] at h
    simpa only [ω, lam, div_eq_inv_mul] using h

/-- Extract the periodic cycle `c`, cumulative angles `α`, strict left-side property,
unique rim-edge characterization, `DeepElem`, and K0 single-pin / single-bar bounds from `DeepRim`. -/
lemma deep_rim_structure (A V I : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hI : ∀ x, x ∈ I ↔ x ∈ A ∧ x ∉ V ∧ ∃ q ∈ A, dist x q = 1)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (htf : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (m : ℕ) (q : Fin (m + 1) → ℝ²) (a : Fin (m + 1) → Real.Angle) (t : Fin (m + 1) → ℝ)
    (himg : Finset.univ.image q = V) (hinj : Function.Injective q)
    (ht : ∀ i, 0 < t i ∧ t i ≤ 1 / 100) (hsum : (∑ i, t i) = 2 * Real.pi)
    (hedge : ∀ i, q (finRotate (m + 1) i) - q i =
      WithLp.toLp 2 ![Real.cos (a i).toReal, Real.sin (a i).toReal] ∧
      a (finRotate (m + 1) i) = a i + (t (finRotate (m + 1) i) : Real.Angle))
    (hsuppA : ∀ p ∈ A, ∀ i,
      0 ≤ ⟪p - q i, WithLp.toLp 2 ![Real.cos ((a i).toReal + Real.pi / 2),
        Real.sin ((a i).toReal + Real.pi / 2)]⟫_ℝ)
    (hdeep : ∃ p ∈ I, ∀ i,
      2 < ⟪p - q i, WithLp.toLp 2 ![Real.cos ((a i).toReal + Real.pi / 2),
        Real.sin ((a i).toReal + Real.pi / 2)]⟫_ℝ) :
    1 / (2 * Real.sin (Real.pi / (2 * V.card))) ≤ diam (A : Set ℝ²) ∧
    diam (A : Set ℝ²) ≤ 1 / Real.sin (Real.pi / V.card) ∧
    (∀ p ∈ I, (V.filter (fun v => dist p v = 1)).card ≤ 1) ∧
    (∀ v ∈ V, (I.filter (fun p => dist v p = 1)).card ≤ 1) ∧
    (∃ p ∈ I, ∀ v ∈ V, ∀ u ∈ V, dist v u = 1 →
      2 < |(u - v) 0 * (p - v) 1 - (u - v) 1 * (p - v) 0|) ∧
    (∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card) ∧
    (∀ v ∈ V, ∀ x ∈ V, ∀ y ∈ V, x ≠ y → dist v x = 1 → dist v y = 1 →
      1 - ⟪v - x, y - v⟫_ℝ ≤ 1 / 20000) := by
  classical
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv => ((hV v).mp hv).2
  have hIA : I ⊆ A := fun x hx => ((hI x).mp hx).1
  have hIV : ∀ p ∈ I, p ∉ V := fun p hp => ((hI p).mp hp).2.1
  let M : ℕ := m + 1
  have hM_pos : 0 < M := Nat.succ_pos m
  have hM_eq : V.card = M := by
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hM_big : 600 ≤ M := by
    have hle : (2 * Real.pi : ℝ) ≤ (M : ℝ) * (1 / 100) := by
      rw [← hsum]
      calc ∑ i : Fin (m + 1), t i ≤ ∑ _i : Fin (m + 1), (1 / 100 : ℝ) :=
            Finset.sum_le_sum fun i _ => (ht i).2
        _ = (M : ℝ) * (1 / 100) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hMr : (600 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast hMr
  let finOf : ℕ → Fin M := fun k => ⟨k % M, Nat.mod_lt k hM_pos⟩
  have hfin_succ : ∀ k, finRotate M (finOf k) = finOf (k + 1) := by
    intro k
    apply Fin.ext
    by_cases hlt : k % M + 1 < M
    · have hne : finOf k ≠ Fin.last m := by
        intro h; have hv := congrArg Fin.val h
        dsimp only [finOf, M] at hv hlt
        rw [Fin.val_last] at hv; omega
      rw [finRotate_apply, Fin.val_add_one, if_neg hne]
      simp only [finOf]
      have hmod : (k + 1) % M = k % M + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < M by omega), Nat.mod_eq_of_lt hlt]
      exact hmod.symm
    · have hlast_val : k % M = m := by have := Nat.mod_lt k hM_pos; omega
      have hlast : finOf k = Fin.last m := Fin.ext (by simp [finOf, hlast_val])
      rw [hlast, finRotate_last]
      simp only [finOf, Fin.val_zero]
      have hmod : (k + 1) % M = 0 := by
        rw [Nat.add_mod, hlast_val, Nat.mod_eq_of_lt (show 1 < M by omega),
          show m + 1 = M by rfl, Nat.mod_self]
      exact hmod.symm
  let c : ℕ → ℝ² := fun k => q (finOf k)
  have hcper : ∀ k, c (k + M) = c k := fun k => by
    dsimp only [c, finOf]; congr 1; apply Fin.ext; exact Nat.add_mod_right k M
  have hcimg : (Finset.range M).image c = V := by
    rw [← himg]; ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨finOf k, rfl⟩
    · rintro ⟨i, rfl⟩; refine ⟨i.val, i.isLt, ?_⟩
      dsimp only [c, finOf]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  have hcinj : ∀ i < M, ∀ j < M, c i = c j → i = j := by
    intro i hi j hj heq
    have h := hinj heq
    have hv := congrArg Fin.val h
    simp only [finOf, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact hv
  have hcV : ∀ k, c k ∈ V := fun k => by
    rw [← himg]; exact Finset.mem_image_of_mem q (Finset.mem_univ _)
  have hcA : ∀ k, c k ∈ A := fun k => hVA (hcV k)
  let α : ℕ → ℝ := fun k => (a ⟨0, hM_pos⟩).toReal + ∑ j ∈ Finset.range k, t (finOf (j + 1))
  have hα_succ : ∀ k, α (k + 1) = α k + t (finOf (k + 1)) := fun k => by
    dsimp only [α]; rw [Finset.sum_range_succ]; ring
  have hα_step : ∀ k, 0 < α (k + 1) - α k ∧ α (k + 1) - α k ≤ 1 / 100 := fun k => by
    rw [hα_succ, add_sub_cancel_left]; exact ht (finOf (k + 1))
  have hα_ang : ∀ k, (α k : Real.Angle) = a (finOf k) := by
    intro k; induction k with
    | zero =>
      have h0 : finOf 0 = ⟨0, hM_pos⟩ := Fin.ext (by simp [finOf])
      dsimp only [α]; rw [Finset.sum_range_zero, add_zero, h0, Real.Angle.coe_toReal]
    | succ s ih =>
      rw [hα_succ, Real.Angle.coe_add, ih, ← hfin_succ s, (hedge (finOf s)).2]
  have hα_edge : ∀ k, c (k + 1) - c k = WithLp.toLp 2 ![Real.cos (α k), Real.sin (α k)] := by
    intro k
    have h1 := (hedge (finOf k)).1
    rw [hfin_succ k] at h1
    change c (k + 1) - c k = WithLp.toLp 2 ![Real.cos (a (finOf k)).toReal, Real.sin (a (finOf k)).toReal] at h1
    rw [h1]; congr 1
    have hc : Real.cos (a (finOf k)).toReal = Real.cos (α k) := by
      rw [← Real.Angle.cos_coe, Real.Angle.coe_toReal, ← hα_ang k, Real.Angle.cos_coe]
    have hs : Real.sin (a (finOf k)).toReal = Real.sin (α k) := by
      rw [← Real.Angle.sin_coe, Real.Angle.coe_toReal, ← hα_ang k, Real.Angle.sin_coe]
    rw [hc, hs]
  have hα_per : ∀ k, α (k + M) = α k + 2 * Real.pi := by
    have hsum_M : ∀ k, ∑ j ∈ Finset.Ico k (k + M), t (finOf (j + 1)) = 2 * Real.pi := by
      intro k
      rw [← hsum]
      refine Finset.sum_bij (fun j _ => finOf (j + 1)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j1 hj1 j2 hj2 heq
        obtain ⟨h1a, h1b⟩ := Finset.mem_Ico.mp hj1
        obtain ⟨h2a, h2b⟩ := Finset.mem_Ico.mp hj2
        have hv := congrArg Fin.val heq
        dsimp only [finOf] at hv
        have hmod : ∀ u v, k ≤ u → u < k + M → k ≤ v → v < k + M → (u + 1) % M = (v + 1) % M → u = v := by
          intro u v hu1 hu2 hv1 hv2 hm
          have hcalc : ∀ x, k ≤ x → x < k + M →
              (x + 1) % M = if (k + 1) % M + (x - k) < M then (k + 1) % M + (x - k) else (k + 1) % M + (x - k) - M := by
            intro x hx1 hx2
            have hlt_k := Nat.mod_lt (k + 1) hM_pos
            have h1 : (x + 1) % M = ((k + 1) % M + (x - k)) % M := by
              rw [show x + 1 = (k + 1) + (x - k) by omega]
              simp only [Nat.add_mod, Nat.mod_mod]
            rw [h1]
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · have heq : (k + 1) % M + (x - k) = ((k + 1) % M + (x - k) - M) + M := by omega
              conv_lhs => rw [heq]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hcalc u hu1 hu2, hcalc v hv1 hv2] at hm
          split_ifs at hm <;> omega
        exact hmod j1 j2 h1a h1b h2a h2b hv
      · intro i _
        let off := (i.val + M - (k + 1) % M) % M
        refine ⟨k + off, Finset.mem_Ico.mpr ⟨by omega, by have := Nat.mod_lt (i.val + M - (k + 1) % M) hM_pos; omega⟩, ?_⟩
        apply Fin.ext; dsimp only [finOf, off]
        have hlt := Nat.mod_lt (k + 1) hM_pos
        have hEq : (k + (i.val + M - (k + 1) % M) % M + 1) % M =
            ((k + 1) % M + (i.val + M - (k + 1) % M)) % M := by
          rw [show k + (i.val + M - (k + 1) % M) % M + 1 = (k + 1) + (i.val + M - (k + 1) % M) % M by omega]
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [hEq, show (k + 1) % M + (i.val + M - (k + 1) % M) = i.val + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · intro _ _; rfl
    intro k
    dsimp only [α]
    have hsplit := Finset.sum_range_add_sum_Ico (fun j => t (finOf (j + 1))) (by omega : k ≤ k + M)
    linarith [hsum_M k]
  -- Cross product identity relating hsuppA to c
  have hcross_eq : ∀ i : Fin M, ∀ p : ℝ²,
      ⟪p - q i, WithLp.toLp 2 ![Real.cos ((a i).toReal + Real.pi / 2),
        Real.sin ((a i).toReal + Real.pi / 2)]⟫_ℝ =
      (q (finRotate M i) 0 - q i 0) * (p 1 - q i 1) -
      (q (finRotate M i) 1 - q i 1) * (p 0 - q i 0) := by
    intro i p
    have h1 := (hedge i).1
    have hx : q (finRotate M i) 0 - q i 0 = Real.cos (a i).toReal := by
      have := congrArg (fun v : ℝ² => v 0) h1; simpa using this
    have hy : q (finRotate M i) 1 - q i 1 = Real.sin (a i).toReal := by
      have := congrArg (fun v : ℝ² => v 1) h1; simpa using this
    rw [inner_coord]; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hx, hy]; ring
  have hdist1 : ∀ k, dist (c k) (c (k + 1)) = 1 := fun k => by
    rw [dist_comm, dist_eq_norm, hα_edge k, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hside : ∀ k, dist (c k) (c (k + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c k → r ≠ c (k + 1) →
      0 < (c (k + 1) 0 - c k 0) * (r 1 - c k 1) - (c (k + 1) 1 - c k 1) * (r 0 - c k 0) := by
    intro k
    refine ⟨hdist1 k, fun r hr hr0 hr1 => ?_⟩
    have hnn : 0 ≤ (c (k + 1) 0 - c k 0) * (r 1 - c k 1) - (c (k + 1) 1 - c k 1) * (r 0 - c k 0) := by
      have h := hsuppA r hr (finOf k)
      rw [hcross_eq (finOf k) r, hfin_succ k] at h
      exact h
    have hcr2 : 0 < (c (k + 1) 0 - c k 0) * (c (k + 2) 1 - c k 1) -
        (c (k + 1) 1 - c k 1) * (c (k + 2) 0 - c k 0) := by
      have he1 := hα_edge k
      have he2 := hα_edge (k + 1)
      have hx1 : c (k + 1) 0 - c k 0 = Real.cos (α k) := by
        have := congrArg (fun v : ℝ² => v 0) he1; simpa using this
      have hy1 : c (k + 1) 1 - c k 1 = Real.sin (α k) := by
        have := congrArg (fun v : ℝ² => v 1) he1; simpa using this
      have hx2 : c (k + 2) 0 - c (k + 1) 0 = Real.cos (α (k + 1)) := by
        have := congrArg (fun v : ℝ² => v 0) he2; simpa using this
      have hy2 : c (k + 2) 1 - c (k + 1) 1 = Real.sin (α (k + 1)) := by
        have := congrArg (fun v : ℝ² => v 1) he2; simpa using this
      have hid : (c (k + 1) 0 - c k 0) * (c (k + 2) 1 - c k 1) -
          (c (k + 1) 1 - c k 1) * (c (k + 2) 0 - c k 0) =
          Real.sin (α (k + 1) - α k) := by
        rw [Real.sin_sub, ← hx1, ← hy1, ← hx2, ← hy2]; ring
      rw [hid]
      exact Real.sin_pos_of_pos_of_lt_pi (hα_step k).1 (by linarith [(hα_step k).2, Real.pi_gt_three])
    have hc2_ne0 : c (k + 2) ≠ c k := fun h => by rw [h] at hcr2; ring_nf at hcr2; linarith
    have hc2_ne1 : c (k + 2) ≠ c (k + 1) := fun h => by rw [h] at hcr2; ring_nf at hcr2; linarith
    have hs := side A hsep hD (c k) (c (k + 1)) (hcA k) (hcA (k + 1)) (hdist1 k)
      (hWV (c k) (hcV k)) (hWV (c (k + 1)) (hcV (k + 1))) r (c (k + 2)) hr (hcA (k + 2))
      hr0 hr1 hc2_ne0 hc2_ne1
    nlinarith only [hnn, hcr2, hs]
  -- 1 & 2: Reinhardt diameter squeeze from rim_metric
  have hmet := rim_metric A V hV hD (by omega : 0 < V.card) c
    (by simpa [hM_eq] using hcper) (by simpa [hM_eq] using hcimg) hside
  -- Unique unit pairs inside V are the rim edges
  have hunit_V : ∀ v ∈ V, ∀ u ∈ V, dist v u = 1 →
      ∃ i : Fin M, (v = q i ∧ u = q (finRotate M i)) ∨ (u = q i ∧ v = q (finRotate M i)) := by
    intro v hv u hu hdu
    have hv' : v ∈ (Finset.range M).image c := by rwa [hcimg]
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv'
    have hprev_or_next : u = c (k + M - 1) ∨ u = c (k + 1) := by
      by_contra hne; push Not at hne
      have hk_eq : c (k + M - 1 + 1) = c k := by rw [show k + M - 1 + 1 = k + M by omega, hcper]
      have hu_ne_v : u ≠ c k := fun h => by rw [h, dist_self] at hdu; norm_num at hdu
      have hp1_ne : c (k + M - 1) ≠ c k := fun h => by
        have := hdist1 (k + M - 1); rw [hk_eq, h, dist_self] at this; norm_num at this
      have hp2_ne : c (k + 1) ≠ c k := fun h => by
        have := hdist1 k; rw [h, dist_self] at this; norm_num at this
      have hs := side A hsep hD (c k) u (hcA k) (hVA hu) hdu (hWV (c k) (hcV k)) (hWV u hu)
        (c (k + M - 1)) (c (k + 1)) (hcA (k + M - 1)) (hcA (k + 1))
        hp1_ne (Ne.symm hne.1) hp2_ne (Ne.symm hne.2)
      have hpos1 := (hside (k + M - 1)).2 u (hVA hu) hne.1 (by rwa [hk_eq])
      rw [hk_eq] at hpos1
      have hpos2 := (hside k).2 u (hVA hu) hu_ne_v hne.2
      have hid1 : (u 0 - c k 0) * (c (k + M - 1) 1 - c k 1) - (u 1 - c k 1) * (c (k + M - 1) 0 - c k 0) =
          (c k 0 - c (k + M - 1) 0) * (u 1 - c (k + M - 1) 1) -
          (c k 1 - c (k + M - 1) 1) * (u 0 - c (k + M - 1) 0) := by ring
      have hid2 : (u 0 - c k 0) * (c (k + 1) 1 - c k 1) - (u 1 - c k 1) * (c (k + 1) 0 - c k 0) =
          -((c (k + 1) 0 - c k 0) * (u 1 - c k 1) - (c (k + 1) 1 - c k 1) * (u 0 - c k 0)) := by ring
      rw [hid1, hid2] at hs
      nlinarith only [hpos1, hpos2, hs]
    rcases hprev_or_next with rfl | rfl
    · refine ⟨finOf (k + M - 1), Or.inr ⟨rfl, ?_⟩⟩
      rw [hfin_succ, show k + M - 1 + 1 = k + M by omega]; exact (hcper k).symm
    · refine ⟨finOf k, Or.inl ⟨rfl, ?_⟩⟩
      rw [hfin_succ]
  -- 3. Single pin per interior vertex
  have hsingle_pin : ∀ p ∈ I, (V.filter (fun v => dist p v = 1)).card ≤ 1 := by
    intro p hp
    by_contra hgt; push Not at hgt
    obtain ⟨v1, hv1, v2, hv2, hne12⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hv1V, hd1⟩ := Finset.mem_filter.mp hv1
    obtain ⟨hv2V, hd2⟩ := Finset.mem_filter.mp hv2
    have hv1' : v1 ∈ (Finset.range M).image c := by rwa [hcimg]
    have hv2' : v2 ∈ (Finset.range M).image c := by rwa [hcimg]
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hv1'
    obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hv2'
    have hi1_lt : i1 < M := Finset.mem_range.mp hi1
    have hi2_lt : i2 < M := Finset.mem_range.mp hi2
    have hne_idx : i1 ≠ i2 := fun h => hne12 (by rw [h])
    have hdist_le2 : dist (c i1) (c i2) ≤ 2 := by
      have := dist_triangle (c i1) p (c i2); rw [dist_comm (c i1) p] at this; linarith
    -- Reduce to ordered pair a < b < M
    have hpair : ∀ a b : ℕ, a < b → b < M → dist p (c a) = 1 → dist p (c b) = 1 →
        dist (c a) (c b) ≤ 2 → False := by
      intro a0 b0 hab hbM hpa hpb hle2
      have haM : a0 < M := lt_trans hab hbM
      by_cases hd1_eq : b0 = a0 + 1
      · subst hd1_eq
        exact htf ⟨p, hIA hp, c a0, hcA a0, c (a0 + 1), hcA (a0 + 1), hpa, hdist1 a0, hpb⟩
      · by_cases hd2_eq : a0 + M = b0 + 1
        · have hca : c (b0 + 1) = c a0 := by rw [← hd2_eq, hcper]
          exact htf ⟨p, hIA hp, c b0, hcA b0, c a0, hcA a0, hpb, by rw [← hca]; exact hdist1 b0, hpa⟩
        · by_cases htwo1 : b0 = a0 + 2
          · subst htwo1
            have hab_ne : c a0 ≠ c (a0 + 2) := fun h => by
              have := hcinj a0 haM (a0 + 2) hbM h; omega
            have hpv_ne : p ≠ c (a0 + 1) := fun h => hIV p hp (by rw [h]; exact hcV (a0 + 1))
            have hcos_gt : (3 / 4 : ℝ) < ⟪c (a0 + 1) - c a0, c (a0 + 2) - c (a0 + 1)⟫_ℝ := by
              rw [hα_edge a0, hα_edge (a0 + 1), inner_coord]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
              rw [show Real.cos (α a0) * Real.cos (α (a0 + 1)) + Real.sin (α a0) * Real.sin (α (a0 + 1)) =
                Real.cos (α (a0 + 1) - α a0) by rw [Real.cos_sub]; ring]
              have h1 := cos_ge_one_sub_half_sq (hα_step a0).1.le
              have h2 : (α (a0 + 1) - α a0) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
                nlinarith only [(hα_step a0).1, (hα_step a0).2]
              linarith
            exact no_two_step_pin_neighbor (c a0) (c (a0 + 1)) (c (a0 + 2)) p (hdist1 a0) (hdist1 (a0 + 1))
              hpa hpb hab_ne hpv_ne (hsep p (hIA hp) (c (a0 + 1)) (hcA (a0 + 1)) hpv_ne) hcos_gt
          · by_cases htwo2 : a0 + M = b0 + 2
            · have hca : c (b0 + 2) = c a0 := by rw [← htwo2, hcper]
              have hab_ne : c b0 ≠ c (b0 + 2) := fun h => by
                rw [hca] at h
                have := hcinj b0 hbM a0 haM h; omega
              have hpv_ne : p ≠ c (b0 + 1) := fun h => hIV p hp (by rw [h]; exact hcV (b0 + 1))
              have hcos_gt : (3 / 4 : ℝ) < ⟪c (b0 + 1) - c b0, c (b0 + 2) - c (b0 + 1)⟫_ℝ := by
                rw [hα_edge b0, hα_edge (b0 + 1), inner_coord]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
                rw [show Real.cos (α b0) * Real.cos (α (b0 + 1)) + Real.sin (α b0) * Real.sin (α (b0 + 1)) =
                  Real.cos (α (b0 + 1) - α b0) by rw [Real.cos_sub]; ring]
                have h1 := cos_ge_one_sub_half_sq (hα_step b0).1.le
                have h2 : (α (b0 + 1) - α b0) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
                  nlinarith only [(hα_step b0).1, (hα_step b0).2]
                linarith
              exact no_two_step_pin_neighbor (c b0) (c (b0 + 1)) (c (b0 + 2)) p (hdist1 b0) (hdist1 (b0 + 1))
                hpb (by rwa [hca]) hab_ne hpv_ne (hsep p (hIA hp) (c (b0 + 1)) (hcA (b0 + 1)) hpv_ne) hcos_gt
            · -- Both arcs have length ≥ 3, and their total turns sum to < 2π, so one has turn < π
              have hd1_3 : a0 + 3 ≤ b0 := by omega
              have hd2_3 : b0 + 3 ≤ a0 + M := by omega
              have hsum_arcs : (α (b0 - 1) - α a0) + (α (a0 + M - 1) - α b0) < 2 * Real.pi := by
                have hp1 : 0 < α b0 - α (b0 - 1) := by
                  have := (hα_step (b0 - 1)).1; rwa [show b0 - 1 + 1 = b0 by omega] at this
                have hp2 : 0 < α (a0 + M) - α (a0 + M - 1) := by
                  have := (hα_step (a0 + M - 1)).1; rwa [show a0 + M - 1 + 1 = a0 + M by omega] at this
                linarith [hα_per a0]
              rcases lt_or_ge (α (b0 - 1) - α a0) Real.pi with h1 | h1
              · have := chord_gt_two_of_arc c α hα_step hα_edge hd1_3 h1; linarith
              · have h2 : α (a0 + M - 1) - α b0 < Real.pi := by linarith
                have := chord_gt_two_of_arc c α hα_step hα_edge hd2_3 h2
                rw [hcper a0, dist_comm] at this; linarith
    rcases lt_or_gt_of_ne hne_idx with hlt | hgt
    · exact hpair i1 i2 hlt hi2_lt hd1 hd2 hdist_le2
    · exact hpair i2 i1 hgt hi1_lt hd2 hd1 (by rwa [dist_comm])
  -- 4. Single truss bar per pin
  have hsingle_bar : ∀ v ∈ V, (I.filter (fun p => dist v p = 1)).card ≤ 1 := by
    intro v hv
    by_contra hgt; push Not at hgt
    obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hp1I, hd1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp2I, hd2⟩ := Finset.mem_filter.mp hp2
    have hv' : v ∈ (Finset.range M).image c := by rwa [hcimg]
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv'
    let prev := c (k + M - 1)
    let next := c (k + 1)
    have hk_eq : c (k + M - 1 + 1) = c k := by rw [show k + M - 1 + 1 = k + M by omega, hcper]
    have hvp : dist (c k) prev = 1 := by rw [dist_comm]; simpa [hk_eq] using hdist1 (k + M - 1)
    have hvn : dist (c k) next = 1 := hdist1 k
    have hno_tri : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist (c k) x = 1 → dist (c k) y = 1 → 1 < dist x y := by
      intro x hx y hy hxy hdx hdy
      have hge := hsep x hx y hy hxy
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact False.elim (htf ⟨c k, hcA k, x, hx, y, hy, hdx, heq.symm, hdy⟩)
      · exact hlt
    have hne_p1_prev : p1 ≠ prev := fun h => hIV p1 hp1I (by rw [h]; exact hcV _)
    have hne_p1_next : p1 ≠ next := fun h => hIV p1 hp1I (by rw [h]; exact hcV _)
    have hne_p2_prev : p2 ≠ prev := fun h => hIV p2 hp2I (by rw [h]; exact hcV _)
    have hne_p2_next : p2 ≠ next := fun h => hIV p2 hp2I (by rw [h]; exact hcV _)
    have hne_p1_v : p1 ≠ c k := fun h => hIV p1 hp1I (by rw [h]; exact hcV _)
    have hne_p2_v : p2 ≠ c k := fun h => hIV p2 hp2I (by rw [h]; exact hcV _)
    have hne_prev_v : prev ≠ c k := fun h => by rw [h, dist_self] at hvp; norm_num at hvp
    have hne_prev_next : prev ≠ next := fun h => by
      have hk_lt := Finset.mem_range.mp hk
      have hprev_eq : (k + M - 1) % M = if k = 0 then M - 1 else k - 1 := by
        split_ifs with hk0
        · subst hk0; simp [Nat.mod_eq_of_lt (show M - 1 < M by omega)]
        · rw [show k + M - 1 = (k - 1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hnext_eq : (k + 1) % M = if k + 1 < M then k + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show k + 1 = M by omega, Nat.mod_self]
      have h1 := hcinj ((k + M - 1) % M) (Nat.mod_lt _ hM_pos) ((k + 1) % M) (Nat.mod_lt _ hM_pos)
        (by simpa [c, finOf, prev, next] using h)
      rw [hprev_eq, hnext_eq] at h1
      split_ifs at h1 <;> omega
    have hturn_pos : 0 < (next 0 - c k 0) * (prev 1 - c k 1) - (next 1 - c k 1) * (prev 0 - c k 0) :=
      (hside k).2 prev (hcA _) hne_prev_v hne_prev_next
    have hp1_in1 := (hside k).2 p1 (hIA hp1I) hne_p1_v hne_p1_next
    have hp1_in2 : 0 < (c k 0 - prev 0) * (p1 1 - prev 1) - (c k 1 - prev 1) * (p1 0 - prev 0) := by
      have := (hside (k + M - 1)).2 p1 (hIA hp1I) hne_p1_prev (by rwa [hk_eq])
      rwa [hk_eq] at this
    have hp2_in1 := (hside k).2 p2 (hIA hp2I) hne_p2_v hne_p2_next
    have hp2_in2 : 0 < (c k 0 - prev 0) * (p2 1 - prev 1) - (c k 1 - prev 1) * (p2 0 - prev 0) := by
      have := (hside (k + M - 1)).2 p2 (hIA hp2I) hne_p2_prev (by rwa [hk_eq])
      rwa [hk_eq] at this
    exact single_truss_bar_at_vertex (c k) prev next p1 p2 hvp hvn hd1 hd2
      (hno_tri p1 (hIA hp1I) prev (hcA _) hne_p1_prev hd1 hvp)
      (hno_tri p1 (hIA hp1I) next (hcA _) hne_p1_next hd1 hvn)
      (hno_tri p2 (hIA hp2I) prev (hcA _) hne_p2_prev hd2 hvp)
      (hno_tri p2 (hIA hp2I) next (hcA _) hne_p2_next hd2 hvn)
      (hno_tri p1 (hIA hp1I) p2 (hIA hp2I) hne12 hd1 hd2)
      hturn_pos hp1_in1 hp1_in2 hp2_in1 hp2_in2
  -- 5. DeepElem
  have hdeep_elem : ∃ p ∈ I, ∀ v ∈ V, ∀ u ∈ V, dist v u = 1 →
      2 < |(u - v) 0 * (p - v) 1 - (u - v) 1 * (p - v) 0| := by
    obtain ⟨p, hpI, hp2⟩ := hdeep
    refine ⟨p, hpI, fun v hv u hu hdu => ?_⟩
    obtain ⟨i, hi⟩ := hunit_V v hv u hu hdu
    have hgt := hp2 i
    rw [hcross_eq i p] at hgt
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hid : (q (finRotate M i) - q i) 0 * (p - q i) 1 - (q (finRotate M i) - q i) 1 * (p - q i) 0 =
          (q (finRotate M i) 0 - q i 0) * (p 1 - q i 1) - (q (finRotate M i) 1 - q i 1) * (p 0 - q i 0) := by
        simp only [PiLp.sub_apply]
      rw [hid, abs_of_pos (by linarith)]; exact hgt
    · have hid : (q i - q (finRotate M i)) 0 * (p - q (finRotate M i)) 1 -
          (q i - q (finRotate M i)) 1 * (p - q (finRotate M i)) 0 =
          -((q (finRotate M i) 0 - q i 0) * (p 1 - q i 1) - (q (finRotate M i) 1 - q i 1) * (p 0 - q i 0)) := by
        simp only [PiLp.sub_apply]; ring
      rw [hid, abs_neg, abs_of_pos (by linarith)]; exact hgt
  -- 6. Closed rim degree >= 2 and small turn angle <= 1/100
  have hdeg_V_ge2 : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card := by
    intro v hv
    have hv_img : v ∈ (Finset.range M).image c := by rwa [hcimg]
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv_img
    let prev := c (k + M - 1)
    let next := c (k + 1)
    have hk_eq : c (k + M - 1 + 1) = c k := by rw [show k + M - 1 + 1 = k + M by omega, hcper]
    have hvp : dist (c k) prev = 1 := by rw [dist_comm]; simpa [hk_eq] using hdist1 (k + M - 1)
    have hvn : dist (c k) next = 1 := hdist1 k
    have hne_prev_next : prev ≠ next := fun h => by
      have hk_lt := Finset.mem_range.mp hk
      have hprev_eq : (k + M - 1) % M = if k = 0 then M - 1 else k - 1 := by
        split_ifs with hk0
        · subst hk0; simp [Nat.mod_eq_of_lt (show M - 1 < M by omega)]
        · rw [show k + M - 1 = (k - 1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hnext_eq : (k + 1) % M = if k + 1 < M then k + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show k + 1 = M by omega, Nat.mod_self]
      have h1 := hcinj ((k + M - 1) % M) (Nat.mod_lt _ hM_pos) ((k + 1) % M) (Nat.mod_lt _ hM_pos)
        (by simpa [c, finOf, prev, next] using h)
      rw [hprev_eq, hnext_eq] at h1
      split_ifs at h1 <;> omega
    have hsub : ({prev, next} : Finset ℝ²) ⊆ V.filter (fun u => dist (c k) u = 1) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_filter.mpr ⟨hcV _, hvp⟩
      · rw [Finset.mem_singleton.mp hu]; exact Finset.mem_filter.mpr ⟨hcV _, hvn⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hne_prev_next] at hle
  have hsmall_turn : ∀ v ∈ V, ∀ x ∈ V, ∀ y ∈ V, x ≠ y → dist v x = 1 → dist v y = 1 →
      1 - ⟪v - x, y - v⟫_ℝ ≤ 1 / 20000 := by
    intro v hv x hx y hy hxy hdx hdy
    obtain ⟨i1, hi1⟩ := hunit_V v hv x hx hdx
    obtain ⟨i2, hi2⟩ := hunit_V v hv y hy hdy
    have hcos_edge : ∀ i : Fin M,
        ⟪q (finRotate M i) - q i, q (finRotate M (finRotate M i)) - q (finRotate M i)⟫_ℝ =
          Real.cos (t (finRotate M i)) := by
      intro i
      rw [(hedge i).1, (hedge (finRotate M i)).1, inner_coord]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcos_sub : Real.cos (a i).toReal * Real.cos (a (finRotate M i)).toReal +
          Real.sin (a i).toReal * Real.sin (a (finRotate M i)).toReal =
          Real.cos ((a (finRotate M i)).toReal - (a i).toReal) := by
        rw [Real.cos_sub]; ring
      rw [hcos_sub]
      have hang : (((a (finRotate M i)).toReal - (a i).toReal : ℝ) : Real.Angle) =
          (t (finRotate M i) : Real.Angle) := by
        rw [Real.Angle.coe_sub, Real.Angle.coe_toReal, Real.Angle.coe_toReal, (hedge i).2]
        abel
      have h1 := congrArg Real.Angle.cos hang
      simpa only [Real.Angle.cos_coe] using h1
    have hbound : ∀ i : Fin M, 1 - Real.cos (t i) ≤ 1 / 20000 := by
      intro i
      have h1 := cos_ge_one_sub_half_sq (ht i).1.le
      have h2 : t i ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [(ht i).1, (ht i).2]
      linarith only [h1, h2]
    rcases hi1 with ⟨hv1, hx1⟩ | ⟨hx1, hv1⟩ <;> rcases hi2 with ⟨hv2, hy2⟩ | ⟨hy2, hv2⟩
    · have : i1 = i2 := hinj (hv1.symm.trans hv2)
      subst this; exact absurd (hx1.trans hy2.symm) hxy
    · have heq : i1 = finRotate M i2 := hinj (hv1.symm.trans hv2)
      rw [hv2, hx1, hy2, heq]
      have hneg : ⟪q (finRotate M i2) - q (finRotate M (finRotate M i2)), q i2 - q (finRotate M i2)⟫_ℝ =
          ⟪q (finRotate M i2) - q i2, q (finRotate M (finRotate M i2)) - q (finRotate M i2)⟫_ℝ := by
        rw [← neg_sub (q (finRotate M (finRotate M i2))) (q (finRotate M i2)),
          ← neg_sub (q (finRotate M i2)) (q i2), inner_neg_left, inner_neg_right, neg_neg,
          real_inner_comm]
      rw [hneg, hcos_edge i2]; exact hbound (finRotate M i2)
    · have heq : i2 = finRotate M i1 := hinj (hv2.symm.trans hv1)
      rw [hv1, hx1, hy2, heq, hcos_edge i1]; exact hbound (finRotate M i1)
    · have : finRotate M i1 = finRotate M i2 := hinj (hv1.symm.trans hv2)
      have : i1 = i2 := (finRotate M).injective this
      subst this; exact absurd (hx1.trans hy2.symm) hxy
  exact ⟨hmet.1, hmet.2.1, hsingle_pin, hsingle_bar, hdeep_elem, hdeg_V_ge2, hsmall_turn⟩

-- ## Hypotheses H1 (`DeepRimPop`), H2 (`DeepRimStressed`), H3 (`DeepRimOpenStress`)

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
  (∃ S ⊆ V, S.Nonempty ∧ S.card ≤ 8 ∧ ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
    (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
    (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

def H2 : Prop :=
∀ᶠ n : ℕ in Filter.atTop,
let s3 := √3; let D0 := √(2*s3/π*n)
let K := (π/s3*D0+π/3)/(π/18-s3/12)
∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (∃ q ∈ A, dist · q=D)
let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q=1)
(∀ p ∈ A, ∀ q ∈ A, p ≠ q→1 ≤ dist p q)→D0-2/s3 ≤ D→D < D0→
(n-K ≤ ((A.filter fun p => 6 ≤ ((A.erase p).filter (dist p · < 2/s3)).card).card : ℝ))→
1/(2*sin (π/(2*V.card))) ≤ D→D ≤ 1/sin (π/V.card)→
(∀ v ∈ V, ∀ x ∈ V, ∀ y ∈ V, x ≠ y→dist v x=1→dist v y=1→1-⟪v-x, y-v⟫_ℝ ≤ 1/20000)→
(∀ p ∈ I, (V.filter (dist p ·=1)).card ≤ 1)→
(∀ v ∈ V, (I.filter (dist v ·=1)).card ≤ 1)→
(∀ w : ℝ²→ℝ², (∀ p ∈ V, w p=0)→
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→⟪p-q, w p-w q⟫_ℝ=0)→
 ∀ p ∈ A, ∀ q ∈ A, dist p q=1→w p=w q)→
4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)).card→
(∃ s : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ s p q ∧ s p q=s q p) ∧
 (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0→dist p q=1 ∧ (p ∉ V ∨ q ∉ V)) ∧
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→p ∉ V ∨ q ∉ V→0 < s p q) ∧
 ∀ p ∈ A, p ∉ V→∑ q ∈ A, s p q • (p-q)=0)→
¬(∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1)→
¬(∃ S ⊆ V, S.Nonempty ∧ S.card ≤ 8 ∧ ∃ T : Finset ℝ², T.card=(A \ V).card+S.card ∧
 (∀ s ∈ T, ∀ t ∈ T, s ≠ t→1 ≤ dist s t) ∧
 (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
 ∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)→
(∃ p ∈ I, ∀ v ∈ V, ∀ u ∈ V, dist v u=1→2 < |(u-v) 0*(p-v) 1-(u-v) 1*(p-v) 0|)→
(∃ ω l : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q=ω q p) ∧
 (∀ p ∈ V, ∀ q ∈ V, ω p q ≠ 0 ↔ dist p q=1) ∧ (∀ p q, 0 ≤ l p q ∧ l p q=l q p) ∧
 (∀ p ∈ V, ∀ q ∈ V, l p q ≠ 0→dist p q=D) ∧ (∀ v ∈ V, ∃ q ∈ V, l v q ≠ 0) ∧
 ∑ p ∈ V, ∑ q ∈ V, l p q=1 ∧ ∑ p ∈ V, ∑ q ∈ V, ω p q=D^2 ∧
 ∀ p ∈ V, ∑ q ∈ V, ω p q • (p-q)=∑ q ∈ V, l p q • (p-q))→
∃ B : Finset ℝ², B.card=n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q→1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

def H3 : Prop :=
∀ᶠ n : ℕ in Filter.atTop,
let s3 := √3; let D0 := √(2*s3/π*n)
let K := (π/s3*D0+π/3)/(π/18-s3/12)
∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (∃ q ∈ A, dist · q=D)
let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q=1)
(∀ p ∈ A, ∀ q ∈ A, p ≠ q→1 ≤ dist p q)→D0-2/s3 ≤ D→D < D0→
(n-K ≤ ((A.filter fun p => 6 ≤ ((A.erase p).filter (dist p · < 2/s3)).card).card : ℝ))→
1/(2*sin (π/(2*V.card))) ≤ D→D ≤ 1/sin (π/V.card)→
(∀ v ∈ V, 2 ≤ (V.filter (dist v ·=1)).card)→
(∀ v ∈ V, ∀ x ∈ V, ∀ y ∈ V, x ≠ y→dist v x=1→dist v y=1→1-⟪v-x, y-v⟫_ℝ ≤ 1/20000)→
(∀ p ∈ I, (V.filter (dist p ·=1)).card ≤ 1)→
(∀ v ∈ V, (I.filter (dist v ·=1)).card ≤ 1)→
(∀ w : ℝ²→ℝ², (∀ p ∈ V, w p=0)→
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→⟪p-q, w p-w q⟫_ℝ=0)→
 ∀ p ∈ A, ∀ q ∈ A, dist p q=1→w p=w q)→
4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)).card→
(∃ s : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ s p q ∧ s p q=s q p) ∧
 (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0→dist p q=1 ∧ (p ∉ V ∨ q ∉ V)) ∧
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→p ∉ V ∨ q ∉ V→0 < s p q) ∧
 ∀ p ∈ A, p ∉ V→∑ q ∈ A, s p q • (p-q)=0)→
¬(∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1)→
¬(∃ S ⊆ V, S.Nonempty ∧ S.card ≤ 8 ∧ ∃ T : Finset ℝ², T.card=(A \ V).card+S.card ∧
 (∀ s ∈ T, ∀ t ∈ T, s ≠ t→1 ≤ dist s t) ∧
 (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
 ∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)→
(∃ p ∈ I, ∀ v ∈ V, ∀ u ∈ V, dist v u=1→2 < |(u-v) 0*(p-v) 1-(u-v) 1*(p-v) 0|)→
(∃ w : ℝ²→ℝ², (∀ p ∈ V, ∀ q ∈ V, dist p q=1→0 < ⟪p-q, w p-w q⟫_ℝ) ∧
 ∀ p ∈ V, ∀ q ∈ V, dist p q=D→⟪p-q, w p-w q⟫_ℝ < 0)→
∃ B : Finset ℝ², B.card=n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q→1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop 65] with n hn1 hn2 hn3 hn65
  dsimp only at hn1 hn2 hn3 ⊢
  intro A hcard hsep hDlo hDhi hdeg _ hrig _ hbars _ hpos htf hdeep
  set D := diam (A : Set ℝ²)
  set V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  set I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q = 1)
  have hD2 : 2 ≤ D := diam_ge_two A (by omega) hsep
  have hD1 : D ≠ 1 := by linarith
  by_cases hpop : ∃ S ⊆ V, S.Nonempty ∧ S.card ≤ 8 ∧ ∃ T : Finset ℝ²,
      T.card = (A \ V).card + S.card ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
      (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
      (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)
  · exact hn1 A hcard hsep hpop
  · obtain ⟨m, q, a, t, himg, hinj, ht, hsum, hedge, _, hsuppA, hdeep_ex⟩ := hdeep
    have hV_iff : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = D := fun x => Finset.mem_filter
    have hI_iff : ∀ x, x ∈ I ↔ x ∈ A ∧ x ∉ V ∧ ∃ q ∈ A, dist x q = 1 := fun x => Finset.mem_filter
    obtain ⟨hsq1, hsq2, hspin, hsbar, hdelem, hdegV2, hturn⟩ :=
      deep_rim_structure A V I hV_iff hI_iff hsep hD2 htf m q a t himg hinj ht hsum hedge hsuppA hdeep_ex
    rcases alt V D hD1 with hw | ⟨β, hβ, hβs, hβne, heq⟩
    · exact hn3 A hcard hsep hDlo hDhi hdeg hsq1 hsq2 hdegV2 hturn hspin hsbar hrig hbars hpos htf hpop hdelem hw
    · have hst := stress_unpack_V A V hV_iff hsep hD2 β hβ hβs hβne heq
      exact hn2 A hcard hsep hDlo hDhi hdeg hsq1 hsq2 hturn hspin hsbar hrig hbars hpos htf hpop hdelem hst

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
