import OMAStatements.S_mo_110141
import Mathlib

namespace OMA.Pf_mo_110141

open OMA.S_mo_110141

/-- Squared Euclidean distance in the plane in coordinates. -/
lemma dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma sq_of_dist_eq {p q : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (h : dist p q = d) :
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = d ^ 2 := by
  rw [← dist_sq, h]

lemma sq_of_le_dist {p q : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 ≤ d) (h : d ≤ dist p q) :
    d ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [← dist_sq]
  exact pow_le_pow_left₀ hd h 2

lemma dist_eq_of_sq {p q : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 ≤ d)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = d ^ 2) : dist p q = d := by
  rw [← dist_sq] at h
  exact (sq_eq_sq₀ dist_nonneg hd).1 h

lemma le_dist_of_sq {p q : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (h : d ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) : d ≤ dist p q := by
  rw [← dist_sq] at h
  exact le_of_sq_le_sq h dist_nonneg

/-- Two plane vectors orthogonal to a common nonzero vector are parallel. -/
lemma cross_zero_of_orth {wx wy ax ay bx b_y : ℝ} (hw : 0 < wx ^ 2 + wy ^ 2)
    (ha : wx * ax + wy * ay = 0) (hb : wx * bx + wy * b_y = 0) : ax * b_y - ay * bx = 0 := by
  have h1 : (ax * b_y - ay * bx) * wx = 0 := by linear_combination b_y * ha - ay * hb
  have h2 : (ax * b_y - ay * bx) * wy = 0 := by linear_combination ax * hb - bx * ha
  by_contra hD
  have hx : wx = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hD
    · exact h
  have hy : wy = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hD
    · exact h
  rw [hx, hy] at hw
  norm_num at hw

/-- The algebraic heart: coordinates of the four corner centres relative to the hub centre. `R` is the
hub radius plus one. -/
lemma core {x1 y1 x2 y2 x3 y3 x4 y4 R : ℝ} (hR : 1 < R)
    (h1 : x1 ^ 2 + y1 ^ 2 = R ^ 2) (h2 : x2 ^ 2 + y2 ^ 2 = R ^ 2) (h3 : x3 ^ 2 + y3 ^ 2 = R ^ 2)
    (h4 : x4 ^ 2 + y4 ^ 2 = (R - 99 / 100) ^ 2)
    (h12 : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = 4) (h23 : (x2 - x3) ^ 2 + (y2 - y3) ^ 2 = 4)
    (h34 : (x3 - x4) ^ 2 + (y3 - y4) ^ 2 = (101 / 100) ^ 2)
    (h41 : (x4 - x1) ^ 2 + (y4 - y1) ^ 2 = (101 / 100) ^ 2)
    (h13 : 4 ≤ (x1 - x3) ^ 2 + (y1 - y3) ^ 2)
    (h24 : (101 / 100) ^ 2 ≤ (x2 - x4) ^ 2 + (y2 - y4) ^ 2) : False := by
  -- inner products forced by the tangencies
  have d12 : x1 * x2 + y1 * y2 = R ^ 2 - 2 := by linarith
  have d23 : x2 * x3 + y2 * y3 = R ^ 2 - 2 := by linarith
  have d14 : x1 * x4 + y1 * y4 = R * (R - 99 / 100) - 1 / 50 := by linarith
  have d34 : x3 * x4 + y3 * y4 = R * (R - 99 / 100) - 1 / 50 := by linarith
  -- w = u1 - u3 is nonzero and orthogonal to u2, u4 and u1 + u3
  have hw : 0 < (x1 - x3) ^ 2 + (y1 - y3) ^ 2 := by linarith
  have w2 : (x1 - x3) * x2 + (y1 - y3) * y2 = 0 := by linarith
  have w4 : (x1 - x3) * x4 + (y1 - y3) * y4 = 0 := by linarith
  have wv : (x1 - x3) * (x1 + x3) + (y1 - y3) * (y1 + y3) = 0 := by linarith
  have D24 : x2 * y4 - y2 * x4 = 0 := cross_zero_of_orth hw w2 w4
  have Dv2 : (x1 + x3) * y2 - (y1 + y3) * x2 = 0 := cross_zero_of_orth hw wv w2
  -- |u1 + u3|^2 R^2 = 4 (R^2 - 2)^2, hence 3 R^2 ≥ 4
  have hv : ((x1 + x3) ^ 2 + (y1 + y3) ^ 2) * R ^ 2 = 4 * (R ^ 2 - 2) ^ 2 := by
    have e : ((x1 + x3) ^ 2 + (y1 + y3) ^ 2) * (x2 ^ 2 + y2 ^ 2)
        = ((x1 + x3) * x2 + (y1 + y3) * y2) ^ 2 + ((x1 + x3) * y2 - (y1 + y3) * x2) ^ 2 := by ring
    rw [h2, Dv2] at e
    have e2 : (x1 + x3) * x2 + (y1 + y3) * y2 = 2 * (R ^ 2 - 2) := by linarith
    rw [e2] at e
    linarith
  have hvw : (x1 + x3) ^ 2 + (y1 + y3) ^ 2 + ((x1 - x3) ^ 2 + (y1 - y3) ^ 2) = 4 * R ^ 2 := by
    linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have hR43 : 4 ≤ 3 * R ^ 2 := by
    have hle : (x1 + x3) ^ 2 + (y1 + y3) ^ 2 ≤ 4 * R ^ 2 - 4 := by linarith
    have : 4 * (R ^ 2 - 2) ^ 2 ≤ (4 * R ^ 2 - 4) * R ^ 2 := by
      rw [← hv]
      exact mul_le_mul_of_nonneg_right hle hR2.le
    nlinarith
  -- u2 and u4 are parallel, so their inner product is plus or minus the product of the lengths
  have hL : (x2 * x4 + y2 * y4) ^ 2 = (R * (R - 99 / 100)) ^ 2 := by
    have e : (x2 * x4 + y2 * y4) ^ 2 + (x2 * y4 - y2 * x4) ^ 2
        = (x2 ^ 2 + y2 ^ 2) * (x4 ^ 2 + y4 ^ 2) := by ring
    rw [h2, h4, D24] at e
    linarith
  have hcase : x2 * x4 + y2 * y4 = R * (R - 99 / 100) ∨ x2 * x4 + y2 * y4 = -(R * (R - 99 / 100)) :=
    sq_eq_sq_iff_eq_or_eq_neg.1 hL
  rcases hcase with hc | hc
  · -- same direction: the discs 2 and 4 overlap
    have : (x2 - x4) ^ 2 + (y2 - y4) ^ 2 = (99 / 100) ^ 2 := by
      have e : (x2 - x4) ^ 2 + (y2 - y4) ^ 2
          = (x2 ^ 2 + y2 ^ 2) + (x4 ^ 2 + y4 ^ 2) - 2 * (x2 * x4 + y2 * y4) := by ring
      rw [e, h2, h4, hc]
      ring
    rw [this] at h24
    norm_num at h24
  · -- opposite directions: the tangency of 4 with 1 and 3 forces R to be too small
    have e : ((x1 + x3) * x4 + (y1 + y3) * y4) * (x2 ^ 2 + y2 ^ 2)
        - ((x1 + x3) * x2 + (y1 + y3) * y2) * (x2 * x4 + y2 * y4)
        = ((x1 + x3) * y2 - (y1 + y3) * x2) * (x4 * y2 - y4 * x2) := by ring
    rw [h2, Dv2, hc] at e
    have e1 : (x1 + x3) * x4 + (y1 + y3) * y4 = 2 * (R * (R - 99 / 100) - 1 / 50) := by linarith
    have e2 : (x1 + x3) * x2 + (y1 + y3) * y2 = 2 * (R ^ 2 - 2) := by linarith
    rw [e1, e2] at e
    -- e : 2 (R s - 1/50) R^2 + 2 (R^2 - 2) R s = 0, divide by 2 R
    have hRpos : 0 < R := by linarith
    have key : (R * (R - 99 / 100) - 1 / 50) * R + (R ^ 2 - 2) * (R - 99 / 100) = 0 := by
      have : 2 * R * ((R * (R - 99 / 100) - 1 / 50) * R + (R ^ 2 - 2) * (R - 99 / 100)) = 0 := by
        linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have hs : 0 < R - 99 / 100 := by linarith
    have h13' : (R - 99 / 100) * (1 / 3) ≤ (R - 99 / 100) * (R ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hs.le
    -- key says s (R^2 - 1) = R / 100, while s (R^2 - 1) ≥ s / 3
    have k2 : (R - 99 / 100) * (R ^ 2 - 1) = R / 100 := by linarith
    have hle : R ≤ 99 / 97 := by linarith
    have hsq : R ^ 2 ≤ (99 / 97) ^ 2 := pow_le_pow_left₀ hRpos.le hle 2
    norm_num at hsq
    linarith

/-- No packing of the wheel with corner radii 1, 1, 1, 1/100. -/
lemma no_packing : ¬ ∃ (c : Fin 5 → EuclideanSpace ℝ (Fin 2)) (ρ : Fin 5 → ℝ),
    IsCirclePacking wheel c ρ ∧ ρ 1 = 1 ∧ ρ 2 = 1 ∧ ρ 3 = 1 ∧ ρ 4 = 1 / 100 := by
  rintro ⟨c, ρ, ⟨hpos, hdisj, hadj⟩, r1, r2, r3, r4⟩
  have h0 := hpos 0
  have a01 : wheel.Adj 0 1 := by simp [wheel]
  have a02 : wheel.Adj 0 2 := by simp [wheel]
  have a03 : wheel.Adj 0 3 := by simp [wheel]
  have a04 : wheel.Adj 0 4 := by simp [wheel]
  have a12 : wheel.Adj 1 2 := by simp [wheel]
  have a23 : wheel.Adj 2 3 := by simp [wheel]
  have a34 : wheel.Adj 3 4 := by simp [wheel]
  have a41 : wheel.Adj 4 1 := by simp [wheel]
  have t01 := sq_of_dist_eq ((hadj 0 1).1 a01).2
  have t02 := sq_of_dist_eq ((hadj 0 2).1 a02).2
  have t03 := sq_of_dist_eq ((hadj 0 3).1 a03).2
  have t04 := sq_of_dist_eq ((hadj 0 4).1 a04).2
  have t12 := sq_of_dist_eq ((hadj 1 2).1 a12).2
  have t23 := sq_of_dist_eq ((hadj 2 3).1 a23).2
  have t34 := sq_of_dist_eq ((hadj 3 4).1 a34).2
  have t41 := sq_of_dist_eq ((hadj 4 1).1 a41).2
  have n13 : ρ 1 + ρ 3 ≤ dist (c 1) (c 3) := hdisj 1 3 (by decide)
  have n24 : ρ 2 + ρ 4 ≤ dist (c 2) (c 4) := hdisj 2 4 (by decide)
  have s13 := sq_of_le_dist (by rw [r1, r3]; norm_num) n13
  have s24 := sq_of_le_dist (by rw [r2, r4]; norm_num) n24
  rw [r1] at t01
  rw [r2] at t02
  rw [r3] at t03
  rw [r4] at t04
  rw [r1, r2] at t12
  rw [r2, r3] at t23
  rw [r3, r4] at t34
  rw [r4, r1] at t41
  rw [r1, r3] at s13
  rw [r2, r4] at s24
  refine core (x1 := c 1 0 - c 0 0) (y1 := c 1 1 - c 0 1) (x2 := c 2 0 - c 0 0)
    (y2 := c 2 1 - c 0 1) (x3 := c 3 0 - c 0 0) (y3 := c 3 1 - c 0 1) (x4 := c 4 0 - c 0 0)
    (y4 := c 4 1 - c 0 1) (R := ρ 0 + 1) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals linarith

/-- Centres of the symmetric packing: hub at the origin, corners at the vertices of a square. -/
noncomputable def cen : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]]

/-- Radii of the symmetric packing. -/
noncomputable def rad : Fin 5 → ℝ := ![Real.sqrt 2 - 1, 1, 1, 1, 1]

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma sqrt2_gt : 1 < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma rad_pos : ∀ v, 0 < rad v := by
  have := sqrt2_gt
  intro v
  fin_cases v <;> simp [rad]
  linarith

lemma good_packing : IsCirclePacking wheel cen rad := by
  have hs := sqrt2_sq
  have hg := sqrt2_gt
  refine ⟨rad_pos, ?_, ?_⟩
  · intro u v huv
    apply le_dist_of_sq
    fin_cases u <;> fin_cases v <;> simp [cen, rad] at huv ⊢ <;> nlinarith
  · intro u v
    constructor
    · intro h
      have hne : u ≠ v := h.ne
      refine ⟨hne, ?_⟩
      apply dist_eq_of_sq (add_pos (rad_pos u) (rad_pos v)).le
      fin_cases u <;> fin_cases v <;> simp [wheel, cen, rad] at h hne ⊢ <;> nlinarith
    · rintro ⟨hne, hd⟩
      have hq := sq_of_dist_eq hd
      fin_cases u <;> fin_cases v <;> simp [wheel, cen, rad] at hne hq ⊢ <;> nlinarith

end OMA.Pf_mo_110141

theorem OMA.solution : type_of% @OMA.S_mo_110141.main :=
  ⟨⟨OMA.Pf_mo_110141.cen, OMA.Pf_mo_110141.rad, OMA.Pf_mo_110141.good_packing,
    rfl, rfl, rfl, rfl⟩, OMA.Pf_mo_110141.no_packing⟩
