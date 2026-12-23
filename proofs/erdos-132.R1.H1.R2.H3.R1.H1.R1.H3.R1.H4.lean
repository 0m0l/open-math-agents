import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1

/-!
# The rhombus has no completion with eight pairs at distance b

The four points form a rhombus of two equilateral triangles: p0 p1 is the short diagonal (length a)
and p2 p3 the long one (length b, b^2 = 3 a^2). The diagonals bisect each other, so for any point y the
squared distances satisfy d0 + d1 = d2 + d3 - a^2. With the four Cayley–Menger relations of y and
three of the four points this leaves (case by case, exact certificates) six possible positions for a
further point, all on the triangular lattice spanned by the rhombus. Each of these six positions has
exactly two lattice points at distance b. So each further point lies at distance b from at most two
of the seven points, and the only other pair at distance b is p2 p3: at most 6 + 1 = 7 pairs, fewer than 8.
-/

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1.H4: hypothesis H4 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1
-- Credit: `dist_sq_eq` and `cm_of` are used from the parent reduction file (@MisterElmo; `dist_sq_eq` from @yhay81).

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1 (dist_sq_eq cm_of)

namespace Erdos132Rhombus

set_option maxHeartbeats 4000000 in
/-- The squared distances from a further point to the four points of the rhombus follow one of six patterns. -/
lemma leaf (A C d0 d1 d2 d3 : ℝ) (hA : 0 < A) (hC : 3 * A < C)
    (h0 : d0 = A ∨ d0 = 3 * A ∨ d0 = C) (h1 : d1 = A ∨ d1 = 3 * A ∨ d1 = C)
    (h2 : d2 = A ∨ d2 = 3 * A ∨ d2 = C) (h3 : d3 = A ∨ d3 = 3 * A ∨ d3 = C)
    (lin : d0 + d1 = d2 + d3 - A)
    (e012 : (-2)*(A)^2*(d2) + (-2)*(A)*(A)*(A) + 2*(A)*(A)*(d1) + 2*(A)*(A)*(d2) + 2*(A)*(d0)*(A) + (-2)*(A)*(d0)*(d1) + 2*(A)*(d0)*(d2) + 2*(A)*(A)*(d2) + 2*(A)*(d1)*(d2) + (-2)*(A)*(d2)^2 + (-2)*(A)^2*(d1) + 2*(A)*(d0)*(A) + 2*(A)*(d0)*(d1) + (-2)*(A)*(d0)*(d2) + 2*(A)*(A)*(d1) + (-2)*(A)*(d1)^2 + 2*(A)*(d1)*(d2) + (-2)*(d0)^2*(A) + (-2)*(d0)*(A)^2 + 2*(d0)*(A)*(d1) + 2*(d0)*(A)*(d2) + (-2)*(A)*(d1)*(d2) = 0)
    (e013 : (-2)*(A)^2*(d3) + (-2)*(A)*(A)*(A) + 2*(A)*(A)*(d1) + 2*(A)*(A)*(d3) + 2*(A)*(d0)*(A) + (-2)*(A)*(d0)*(d1) + 2*(A)*(d0)*(d3) + 2*(A)*(A)*(d3) + 2*(A)*(d1)*(d3) + (-2)*(A)*(d3)^2 + (-2)*(A)^2*(d1) + 2*(A)*(d0)*(A) + 2*(A)*(d0)*(d1) + (-2)*(A)*(d0)*(d3) + 2*(A)*(A)*(d1) + (-2)*(A)*(d1)^2 + 2*(A)*(d1)*(d3) + (-2)*(d0)^2*(A) + (-2)*(d0)*(A)^2 + 2*(d0)*(A)*(d1) + 2*(d0)*(A)*(d3) + (-2)*(A)*(d1)*(d3) = 0)
    (e023 : (-2)*(A)^2*(d3) + (-2)*(A)*(A)*(3*A) + 2*(A)*(A)*(d2) + 2*(A)*(A)*(d3) + 2*(A)*(d0)*(3*A) + (-2)*(A)*(d0)*(d2) + 2*(A)*(d0)*(d3) + 2*(A)*(3*A)*(d3) + 2*(A)*(d2)*(d3) + (-2)*(A)*(d3)^2 + (-2)*(A)^2*(d2) + 2*(A)*(d0)*(3*A) + 2*(A)*(d0)*(d2) + (-2)*(A)*(d0)*(d3) + 2*(A)*(3*A)*(d2) + (-2)*(A)*(d2)^2 + 2*(A)*(d2)*(d3) + (-2)*(d0)^2*(3*A) + (-2)*(d0)*(3*A)^2 + 2*(d0)*(3*A)*(d2) + 2*(d0)*(3*A)*(d3) + (-2)*(3*A)*(d2)*(d3) = 0)
    (e123 : (-2)*(A)^2*(d3) + (-2)*(A)*(A)*(3*A) + 2*(A)*(A)*(d2) + 2*(A)*(A)*(d3) + 2*(A)*(d1)*(3*A) + (-2)*(A)*(d1)*(d2) + 2*(A)*(d1)*(d3) + 2*(A)*(3*A)*(d3) + 2*(A)*(d2)*(d3) + (-2)*(A)*(d3)^2 + (-2)*(A)^2*(d2) + 2*(A)*(d1)*(3*A) + 2*(A)*(d1)*(d2) + (-2)*(A)*(d1)*(d3) + 2*(A)*(3*A)*(d2) + (-2)*(A)*(d2)^2 + 2*(A)*(d2)*(d3) + (-2)*(d1)^2*(3*A) + (-2)*(d1)*(3*A)^2 + 2*(d1)*(3*A)*(d2) + 2*(d1)*(3*A)*(d3) + (-2)*(3*A)*(d2)*(d3) = 0) :
    C = 4 * A ∧ ((d0 = A ∧ d1 = 3 * A ∧ d2 = A ∧ d3 = C) ∨
      (d0 = A ∧ d1 = 3 * A ∧ d2 = C ∧ d3 = A) ∨
      (d0 = 3 * A ∧ d1 = A ∧ d2 = A ∧ d3 = C) ∨
      (d0 = 3 * A ∧ d1 = A ∧ d2 = C ∧ d3 = A) ∨
      (d0 = A ∧ d1 = C ∧ d2 = 3 * A ∧ d3 = 3 * A) ∨
      (d0 = C ∧ d1 = A ∧ d2 = 3 * A ∧ d3 = 3 * A)) := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    have hk : C = 4 * A := by linarith
    exact ⟨hk, (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    have hk : C = 4 * A := by linarith
    exact ⟨hk, (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    have hk : C = 4 * A := by linarith
    exact ⟨hk, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))⟩
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    have hk : C = 4 * A := by linarith
    exact ⟨hk, (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    have hk : C = 4 * A := by linarith
    exact ⟨hk, (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (6) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (4)) * (e012 - (0) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (4) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (16)) * (e012 - (0) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (6) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (4)) * (e012 - (2*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (4) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (16)) * (e012 - (6*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (7/2) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (33/2)) * (e012 - (7*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (4) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (18)) * (e012 - (8*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    have hk : C = 4 * A := by linarith
    exact ⟨hk, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))⟩
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (4) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (18)) * (e012 - (8*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith

set_option maxHeartbeats 1000000 in
lemma pin (A C x0 x1 y0 y1 w0 w1 z0 z1 d0 d1 d2 d3 : ℝ)
    (hu : (x0 - y0) ^ 2 + (x1 - y1) ^ 2 = A) (hv : (x0 - w0) ^ 2 + (x1 - w1) ^ 2 = A)
    (huv : (y0 - w0) ^ 2 + (y1 - w1) ^ 2 = A)
    (g0 : (x0 - z0) ^ 2 + (x1 - z1) ^ 2 = d0) (g1 : (y0 - z0) ^ 2 + (y1 - z1) ^ 2 = d1)
    (g2 : (w0 - z0) ^ 2 + (w1 - z1) ^ 2 = d2) (hk : C = 4 * A)
    (hp : (d0 = A ∧ d1 = 3 * A ∧ d2 = A ∧ d3 = C) ∨
      (d0 = A ∧ d1 = 3 * A ∧ d2 = C ∧ d3 = A) ∨
      (d0 = 3 * A ∧ d1 = A ∧ d2 = A ∧ d3 = C) ∨
      (d0 = 3 * A ∧ d1 = A ∧ d2 = C ∧ d3 = A) ∨
      (d0 = A ∧ d1 = C ∧ d2 = 3 * A ∧ d3 = 3 * A) ∨
      (d0 = C ∧ d1 = A ∧ d2 = 3 * A ∧ d3 = 3 * A)) :
    (z0 = x0 + (-1) * (y0 - x0) + (1) * (w0 - x0) ∧ z1 = x1 + (-1) * (y1 - x1) + (1) * (w1 - x1)) ∨
      (z0 = x0 + (0) * (y0 - x0) + (-1) * (w0 - x0) ∧ z1 = x1 + (0) * (y1 - x1) + (-1) * (w1 - x1)) ∨
      (z0 = x0 + (1) * (y0 - x0) + (1) * (w0 - x0) ∧ z1 = x1 + (1) * (y1 - x1) + (1) * (w1 - x1)) ∨
      (z0 = x0 + (2) * (y0 - x0) + (-1) * (w0 - x0) ∧ z1 = x1 + (2) * (y1 - x1) + (-1) * (w1 - x1)) ∨
      (z0 = x0 + (-1) * (y0 - x0) + (0) * (w0 - x0) ∧ z1 = x1 + (-1) * (y1 - x1) + (0) * (w1 - x1)) ∨
      (z0 = x0 + (2) * (y0 - x0) + (0) * (w0 - x0) ∧ z1 = x1 + (2) * (y1 - x1) + (0) * (w1 - x1)) := by
  rcases hp with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · have hs : (z0 - (x0 + (-1) * (y0 - x0) + (1) * (w0 - x0))) ^ 2 + (z1 - (x1 + (-1) * (y1 - x1) + (1) * (w1 - x1))) ^ 2 = 0 := by
      linear_combination (1) * (g0.trans h0) + (-1) * (g1.trans h1) + (1) * (g2.trans h2) + (1) * hu + (-1) * hv + (1) * huv + (0) * hk
    obtain ⟨s0, s1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hs
    have e0 : z0 = x0 + (-1) * (y0 - x0) + (1) * (w0 - x0) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s0)
    have e1 : z1 = x1 + (-1) * (y1 - x1) + (1) * (w1 - x1) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s1)
    exact (Or.inl ⟨e0, e1⟩)
  · have hs : (z0 - (x0 + (0) * (y0 - x0) + (-1) * (w0 - x0))) ^ 2 + (z1 - (x1 + (0) * (y1 - x1) + (-1) * (w1 - x1))) ^ 2 = 0 := by
      linear_combination (2) * (g0.trans h0) + (0) * (g1.trans h1) + (-1) * (g2.trans h2) + (0) * hu + (2) * hv + (0) * huv + (-1) * hk
    obtain ⟨s0, s1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hs
    have e0 : z0 = x0 + (0) * (y0 - x0) + (-1) * (w0 - x0) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s0)
    have e1 : z1 = x1 + (0) * (y1 - x1) + (-1) * (w1 - x1) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s1)
    exact (Or.inr (Or.inl ⟨e0, e1⟩))
  · have hs : (z0 - (x0 + (1) * (y0 - x0) + (1) * (w0 - x0))) ^ 2 + (z1 - (x1 + (1) * (y1 - x1) + (1) * (w1 - x1))) ^ 2 = 0 := by
      linear_combination (-1) * (g0.trans h0) + (1) * (g1.trans h1) + (1) * (g2.trans h2) + (1) * hu + (1) * hv + (-1) * huv + (0) * hk
    obtain ⟨s0, s1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hs
    have e0 : z0 = x0 + (1) * (y0 - x0) + (1) * (w0 - x0) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s0)
    have e1 : z1 = x1 + (1) * (y1 - x1) + (1) * (w1 - x1) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s1)
    exact (Or.inr (Or.inr (Or.inl ⟨e0, e1⟩)))
  · have hs : (z0 - (x0 + (2) * (y0 - x0) + (-1) * (w0 - x0))) ^ 2 + (z1 - (x1 + (2) * (y1 - x1) + (-1) * (w1 - x1))) ^ 2 = 0 := by
      linear_combination (0) * (g0.trans h0) + (2) * (g1.trans h1) + (-1) * (g2.trans h2) + (0) * hu + (0) * hv + (2) * huv + (-1) * hk
    obtain ⟨s0, s1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hs
    have e0 : z0 = x0 + (2) * (y0 - x0) + (-1) * (w0 - x0) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s0)
    have e1 : z1 = x1 + (2) * (y1 - x1) + (-1) * (w1 - x1) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s1)
    exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, e1⟩))))
  · have hs : (z0 - (x0 + (-1) * (y0 - x0) + (0) * (w0 - x0))) ^ 2 + (z1 - (x1 + (-1) * (y1 - x1) + (0) * (w1 - x1))) ^ 2 = 0 := by
      linear_combination (2) * (g0.trans h0) + (-1) * (g1.trans h1) + (0) * (g2.trans h2) + (2) * hu + (0) * hv + (0) * huv + (-1) * hk
    obtain ⟨s0, s1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hs
    have e0 : z0 = x0 + (-1) * (y0 - x0) + (0) * (w0 - x0) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s0)
    have e1 : z1 = x1 + (-1) * (y1 - x1) + (0) * (w1 - x1) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s1)
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, e1⟩)))))
  · have hs : (z0 - (x0 + (2) * (y0 - x0) + (0) * (w0 - x0))) ^ 2 + (z1 - (x1 + (2) * (y1 - x1) + (0) * (w1 - x1))) ^ 2 = 0 := by
      linear_combination (-1) * (g0.trans h0) + (2) * (g1.trans h1) + (0) * (g2.trans h2) + (2) * hu + (0) * hv + (0) * huv + (-1) * hk
    obtain ⟨s0, s1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hs
    have e0 : z0 = x0 + (2) * (y0 - x0) + (0) * (w0 - x0) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s0)
    have e1 : z1 = x1 + (2) * (y1 - x1) + (0) * (w1 - x1) := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s1)
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e0, e1⟩)))))

set_option maxHeartbeats 2000000 in
lemma degR (A x0 x1 y0 y1 w0 w1 z0 z1 : ℝ) (hA : 0 < A)
    (hu : (x0 - y0) ^ 2 + (x1 - y1) ^ 2 = A) (hv : (x0 - w0) ^ 2 + (x1 - w1) ^ 2 = A)
    (huv : (y0 - w0) ^ 2 + (y1 - w1) ^ 2 = A)
    (hz : (z0 = x0 + (-1) * (y0 - x0) + (1) * (w0 - x0) ∧ z1 = x1 + (-1) * (y1 - x1) + (1) * (w1 - x1)) ∨
      (z0 = x0 + (0) * (y0 - x0) + (-1) * (w0 - x0) ∧ z1 = x1 + (0) * (y1 - x1) + (-1) * (w1 - x1)) ∨
      (z0 = x0 + (1) * (y0 - x0) + (1) * (w0 - x0) ∧ z1 = x1 + (1) * (y1 - x1) + (1) * (w1 - x1)) ∨
      (z0 = x0 + (2) * (y0 - x0) + (-1) * (w0 - x0) ∧ z1 = x1 + (2) * (y1 - x1) + (-1) * (w1 - x1)) ∨
      (z0 = x0 + (-1) * (y0 - x0) + (0) * (w0 - x0) ∧ z1 = x1 + (-1) * (y1 - x1) + (0) * (w1 - x1)) ∨
      (z0 = x0 + (2) * (y0 - x0) + (0) * (w0 - x0) ∧ z1 = x1 + (2) * (y1 - x1) + (0) * (w1 - x1))) :
    ∃ m0 m1 n0 n1 : ℝ, ∀ q0 q1 : ℝ,
      ((q0 = x0 + (0) * (y0 - x0) + (0) * (w0 - x0) ∧ q1 = x1 + (0) * (y1 - x1) + (0) * (w1 - x1)) ∨
      (q0 = x0 + (1) * (y0 - x0) + (0) * (w0 - x0) ∧ q1 = x1 + (1) * (y1 - x1) + (0) * (w1 - x1)) ∨
      (q0 = x0 + (0) * (y0 - x0) + (1) * (w0 - x0) ∧ q1 = x1 + (0) * (y1 - x1) + (1) * (w1 - x1)) ∨
      (q0 = x0 + (1) * (y0 - x0) + (-1) * (w0 - x0) ∧ q1 = x1 + (1) * (y1 - x1) + (-1) * (w1 - x1)) ∨
      (q0 = x0 + (-1) * (y0 - x0) + (1) * (w0 - x0) ∧ q1 = x1 + (-1) * (y1 - x1) + (1) * (w1 - x1)) ∨
      (q0 = x0 + (0) * (y0 - x0) + (-1) * (w0 - x0) ∧ q1 = x1 + (0) * (y1 - x1) + (-1) * (w1 - x1)) ∨
      (q0 = x0 + (1) * (y0 - x0) + (1) * (w0 - x0) ∧ q1 = x1 + (1) * (y1 - x1) + (1) * (w1 - x1)) ∨
      (q0 = x0 + (2) * (y0 - x0) + (-1) * (w0 - x0) ∧ q1 = x1 + (2) * (y1 - x1) + (-1) * (w1 - x1)) ∨
      (q0 = x0 + (-1) * (y0 - x0) + (0) * (w0 - x0) ∧ q1 = x1 + (-1) * (y1 - x1) + (0) * (w1 - x1)) ∨
      (q0 = x0 + (2) * (y0 - x0) + (0) * (w0 - x0) ∧ q1 = x1 + (2) * (y1 - x1) + (0) * (w1 - x1))) →
      (z0 - q0) ^ 2 + (z1 - q1) ^ 2 = 3 * A → (q0 = m0 ∧ q1 = m1) ∨ (q0 = n0 ∧ q1 = n1) := by
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨x0 + (1) * (y0 - x0) + (0) * (w0 - x0), x1 + (1) * (y1 - x1) + (0) * (w1 - x1), x0 + (0) * (y0 - x0) + (-1) * (w0 - x0), x1 + (0) * (y1 - x1) + (-1) * (w1 - x1), ?_⟩
    intro q0 q1 hq hd
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (1) * huv
      linarith
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (1) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (4 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (4) * huv
      linarith
    · exfalso
      have h : (0 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (0) * huv
      linarith
    · exact Or.inr ⟨rfl, rfl⟩
    · exfalso
      have h : (4 : ℝ) * A = 3 * A := by
        linear_combination hd - (4) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (3) * hu - (-2) * hv - (6) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (1) * hv - (0) * huv
      linarith
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (6) * hu - (-2) * hv - (3) * huv
      linarith
  · refine ⟨x0 + (1) * (y0 - x0) + (0) * (w0 - x0), x1 + (1) * (y1 - x1) + (0) * (w1 - x1), x0 + (-1) * (y0 - x0) + (1) * (w0 - x0), x1 + (-1) * (y1 - x1) + (1) * (w1 - x1), ?_⟩
    intro q0 q1 hq hd
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (1) * hv - (0) * huv
      linarith
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso
      have h : (4 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (4) * hv - (0) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (1) * hu - (0) * hv - (0) * huv
      linarith
    · exact Or.inr ⟨rfl, rfl⟩
    · exfalso
      have h : (0 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (3) * hu - (6) * hv - (-2) * huv
      linarith
    · exfalso
      have h : (4 : ℝ) * A = 3 * A := by
        linear_combination hd - (4) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (1) * huv
      linarith
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (6) * hu - (3) * hv - (-2) * huv
      linarith
  · refine ⟨x0 + (0) * (y0 - x0) + (0) * (w0 - x0), x1 + (0) * (y1 - x1) + (0) * (w1 - x1), x0 + (2) * (y0 - x0) + (-1) * (w0 - x0), x1 + (2) * (y1 - x1) + (-1) * (w1 - x1), ?_⟩
    intro q0 q1 hq hd
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (1) * hv - (0) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (1) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (4 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (4) * hv - (0) * huv
      linarith
    · exfalso
      have h : (4 : ℝ) * A = 3 * A := by
        linear_combination hd - (4) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (3) * hu - (6) * hv - (-2) * huv
      linarith
    · exfalso
      have h : (0 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (0) * huv
      linarith
    · exact Or.inr ⟨rfl, rfl⟩
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (6) * hu - (3) * hv - (-2) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (1) * huv
      linarith
  · refine ⟨x0 + (0) * (y0 - x0) + (0) * (w0 - x0), x1 + (0) * (y1 - x1) + (0) * (w1 - x1), x0 + (1) * (y0 - x0) + (1) * (w0 - x0), x1 + (1) * (y1 - x1) + (1) * (w1 - x1), ?_⟩
    intro q0 q1 hq hd
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (1) * huv
      linarith
    · exfalso
      have h : (4 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (4) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (1) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (3) * hu - (-2) * hv - (6) * huv
      linarith
    · exfalso
      have h : (4 : ℝ) * A = 3 * A := by
        linear_combination hd - (4) * hu - (0) * hv - (0) * huv
      linarith
    · exact Or.inr ⟨rfl, rfl⟩
    · exfalso
      have h : (0 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (6) * hu - (-2) * hv - (3) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (1) * hv - (0) * huv
      linarith
  · refine ⟨x0 + (0) * (y0 - x0) + (1) * (w0 - x0), x1 + (0) * (y1 - x1) + (1) * (w1 - x1), x0 + (1) * (y0 - x0) + (-1) * (w0 - x0), x1 + (1) * (y1 - x1) + (-1) * (w1 - x1), ?_⟩
    intro q0 q1 hq hd
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (1) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (4 : ℝ) * A = 3 * A := by
        linear_combination hd - (4) * hu - (0) * hv - (0) * huv
      linarith
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (1) * hv - (0) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (1) * huv
      linarith
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (6) * hu - (3) * hv - (-2) * huv
      linarith
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (6) * hu - (-2) * hv - (3) * huv
      linarith
    · exfalso
      have h : (0 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (9 : ℝ) * A = 3 * A := by
        linear_combination hd - (9) * hu - (0) * hv - (0) * huv
      linarith
  · refine ⟨x0 + (0) * (y0 - x0) + (1) * (w0 - x0), x1 + (0) * (y1 - x1) + (1) * (w1 - x1), x0 + (1) * (y0 - x0) + (-1) * (w0 - x0), x1 + (1) * (y1 - x1) + (-1) * (w1 - x1), ?_⟩
    intro q0 q1 hq hd
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have h : (4 : ℝ) * A = 3 * A := by
        linear_combination hd - (4) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (1) * hu - (0) * hv - (0) * huv
      linarith
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (6) * hu - (-2) * hv - (3) * huv
      linarith
    · exfalso
      have h : (7 : ℝ) * A = 3 * A := by
        linear_combination hd - (6) * hu - (3) * hv - (-2) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (1) * huv
      linarith
    · exfalso
      have h : (1 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (1) * hv - (0) * huv
      linarith
    · exfalso
      have h : (9 : ℝ) * A = 3 * A := by
        linear_combination hd - (9) * hu - (0) * hv - (0) * huv
      linarith
    · exfalso
      have h : (0 : ℝ) * A = 3 * A := by
        linear_combination hd - (0) * hu - (0) * hv - (0) * huv
      linarith

lemma mid (p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2)) (A : ℝ)
    (h01 : dist p0 p1 ^ 2 = A) (h02 : dist p0 p2 ^ 2 = A) (h03 : dist p0 p3 ^ 2 = A)
    (h12 : dist p1 p2 ^ 2 = A) (h13 : dist p1 p3 ^ 2 = A) (h23 : dist p2 p3 ^ 2 = 3 * A) :
    p3 0 = p0 0 + p1 0 - p2 0 ∧ p3 1 = p0 1 + p1 1 - p2 1 := by
  rw [dist_sq_eq] at h01 h02 h03 h12 h13 h23
  have hs : (p2 0 + p3 0 - p0 0 - p1 0) ^ 2 + (p2 1 + p3 1 - p0 1 - p1 1) ^ 2 = 0 := by
    linear_combination (-1) * h01 + h02 + h03 + h12 + h13 - h23
  constructor
  · nlinarith [sq_nonneg (p2 0 + p3 0 - p0 0 - p1 0), sq_nonneg (p2 1 + p3 1 - p0 1 - p1 1)]
  · nlinarith [sq_nonneg (p2 0 + p3 0 - p0 0 - p1 0), sq_nonneg (p2 1 + p3 1 - p0 1 - p1 1)]

lemma par (p0 p1 p2 p3 y : EuclideanSpace ℝ (Fin 2)) (A : ℝ)
    (m0 : p3 0 = p0 0 + p1 0 - p2 0) (m1 : p3 1 = p0 1 + p1 1 - p2 1)
    (h01 : dist p0 p1 ^ 2 = A) (h02 : dist p0 p2 ^ 2 = A) (h12 : dist p1 p2 ^ 2 = A) :
    dist p0 y ^ 2 + dist p1 y ^ 2 = dist p2 y ^ 2 + dist p3 y ^ 2 - A := by
  rw [dist_sq_eq] at h01 h02 h12
  simp only [dist_sq_eq]
  rw [m0, m1]
  linear_combination h01 - h02 - h12

lemma sq3 {x a b c : ℝ} (h : x = a ∨ x = b ∨ x = c) (hb : b ^ 2 = 3 * a ^ 2) :
    x ^ 2 = a ^ 2 ∨ x ^ 2 = 3 * a ^ 2 ∨ x ^ 2 = c ^ 2 := by
  rcases h with h | h | h <;> subst h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr rfl)

lemma two_le {X : Type*} (N : Finset X) (Q1 Q2 : X → Prop) (h : ∀ q ∈ N, Q1 q ∨ Q2 q)
    (h1 : ∀ q q', Q1 q → Q1 q' → q = q') (h2 : ∀ q q', Q2 q → Q2 q' → q = q') : N.card ≤ 2 := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hc
  rcases h x hx with a1 | a1 <;> rcases h y hy with a2 | a2 <;> rcases h z hz with a3 | a3
  all_goals first
    | exact hxy (h1 _ _ a1 a2) | exact hxz (h1 _ _ a1 a3) | exact hyz (h1 _ _ a2 a3)
    | exact hxy (h2 _ _ a1 a2) | exact hxz (h2 _ _ a1 a3) | exact hyz (h2 _ _ a2 a3)

lemma eqc (q q' : EuclideanSpace ℝ (Fin 2)) (e0 : q 0 = q' 0) (e1 : q 1 = q' 1) : q = q' := by
  have h : dist q q' ^ 2 = 0 := by rw [dist_sq_eq, e0, e1]; ring
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

lemma u3 {X : Type*} [DecidableEq X] (s t u : Finset X) : (s ∪ t ∪ u).card ≤ s.card + t.card + u.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

end Erdos132Rhombus

open Erdos132Rhombus in
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1.H4 := by
  intro A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hb h01 h02 h03 h12 h13 h23 hPR t12 t13 t23 hA hcnt
  have hA2 : 0 < a ^ 2 := pow_pos ha 2
  have hC2 : 3 * a ^ 2 < c ^ 2 := by nlinarith
  have s01 : dist p0 p1 ^ 2 = a ^ 2 := by rw [h01]
  have s02 : dist p0 p2 ^ 2 = a ^ 2 := by rw [h02]
  have s03 : dist p0 p3 ^ 2 = a ^ 2 := by rw [h03]
  have s12 : dist p1 p2 ^ 2 = a ^ 2 := by rw [h12]
  have s13 : dist p1 p3 ^ 2 = a ^ 2 := by rw [h13]
  have s23 : dist p2 p3 ^ 2 = 3 * a ^ 2 := by rw [h23, hb]
  obtain ⟨m0, m1⟩ := mid p0 p1 p2 p3 (a ^ 2) s01 s02 s03 s12 s13 s23
  have c01 := s01
  have c02 := s02
  have c12 := s12
  rw [dist_sq_eq] at c01 c02 c12
  have pos : ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
      (y 0 = p0 0 + (-1) * (p1 0 - p0 0) + (1) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (-1) * (p1 1 - p0 1) + (1) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (0) * (p1 0 - p0 0) + (-1) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (0) * (p1 1 - p0 1) + (-1) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (1) * (p1 0 - p0 0) + (1) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (1) * (p1 1 - p0 1) + (1) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (2) * (p1 0 - p0 0) + (-1) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (2) * (p1 1 - p0 1) + (-1) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (-1) * (p1 0 - p0 0) + (0) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (-1) * (p1 1 - p0 1) + (0) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (2) * (p1 0 - p0 0) + (0) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (2) * (p1 1 - p0 1) + (0) * (p2 1 - p0 1)) := by
    intro y hy
    have g0 := sq3 (hPR p0 (by simp) y hy) hb
    have g1 := sq3 (hPR p1 (by simp) y hy) hb
    have g2 := sq3 (hPR p2 (by simp) y hy) hb
    have g3 := sq3 (hPR p3 (by simp) y hy) hb
    have L := leaf (a ^ 2) (c ^ 2) (dist p0 y ^ 2) (dist p1 y ^ 2) (dist p2 y ^ 2) (dist p3 y ^ 2)
      hA2 hC2 g0 g1 g2 g3 (par p0 p1 p2 p3 y (a ^ 2) m0 m1 s01 s02 s12)
      (cm_of s01 s02 rfl s12 rfl rfl) (cm_of s01 s03 rfl s13 rfl rfl) (cm_of s02 s03 rfl s23 rfl rfl)
      (cm_of s12 s13 rfl s23 rfl rfl)
    exact pin (a ^ 2) (c ^ 2) (p0 0) (p0 1) (p1 0) (p1 1) (p2 0) (p2 1) (y 0) (y 1) _ _ _ _ c01 c02 c12
      (dist_sq_eq p0 y).symm (dist_sq_eq p1 y).symm (dist_sq_eq p2 y).symm L.1 L.2
  have lab : ∀ y, (y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3 ∨ y = r1 ∨ y = r2 ∨ y = r3) →
      (y 0 = p0 0 + (0) * (p1 0 - p0 0) + (0) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (0) * (p1 1 - p0 1) + (0) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (1) * (p1 0 - p0 0) + (0) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (1) * (p1 1 - p0 1) + (0) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (0) * (p1 0 - p0 0) + (1) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (0) * (p1 1 - p0 1) + (1) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (1) * (p1 0 - p0 0) + (-1) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (1) * (p1 1 - p0 1) + (-1) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (-1) * (p1 0 - p0 0) + (1) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (-1) * (p1 1 - p0 1) + (1) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (0) * (p1 0 - p0 0) + (-1) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (0) * (p1 1 - p0 1) + (-1) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (1) * (p1 0 - p0 0) + (1) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (1) * (p1 1 - p0 1) + (1) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (2) * (p1 0 - p0 0) + (-1) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (2) * (p1 1 - p0 1) + (-1) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (-1) * (p1 0 - p0 0) + (0) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (-1) * (p1 1 - p0 1) + (0) * (p2 1 - p0 1)) ∨
        (y 0 = p0 0 + (2) * (p1 0 - p0 0) + (0) * (p2 0 - p0 0) ∧ y 1 = p0 1 + (2) * (p1 1 - p0 1) + (0) * (p2 1 - p0 1)) := by
    intro y hy
    rcases hy with h | h | h | h | h | h | h <;> subst y
    · exact Or.inl ⟨by ring, by ring⟩
    · exact Or.inr (Or.inl ⟨by ring, by ring⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [m0]; ring, by rw [m1]; ring⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (pos _ (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (pos _ (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (pos _ (Or.inr (Or.inr rfl))))))
  obtain ⟨S, hS⟩ : ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S = {p0, p1, p2, p3, r1, r2, r3} := ⟨_, rfl⟩
  have memS : ∀ y, y ∈ S ↔ (y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3 ∨ y = r1 ∨ y = r2 ∨ y = r3) := by
    intro y
    rw [hS]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have deg : ∀ z, (z = r1 ∨ z = r2 ∨ z = r3) → (S.filter (fun q => dist z q = b)).card ≤ 2 := by
    intro z hz
    obtain ⟨n0, n1, o0, o1, hn⟩ := degR (a ^ 2) (p0 0) (p0 1) (p1 0) (p1 1) (p2 0) (p2 1) (z 0) (z 1)
      hA2 c01 c02 c12 (pos z hz)
    refine two_le _ (fun q => q 0 = n0 ∧ q 1 = n1) (fun q => q 0 = o0 ∧ q 1 = o1) ?_
      (fun q q' e e' => eqc q q' (e.1.trans e'.1.symm) (e.2.trans e'.2.symm))
      (fun q q' e e' => eqc q q' (e.1.trans e'.1.symm) (e.2.trans e'.2.symm))
    intro q hq
    rw [Finset.mem_filter, memS] at hq
    have hd : (z 0 - q 0) ^ 2 + (z 1 - q 1) ^ 2 = 3 * a ^ 2 := by rw [← dist_sq_eq, hq.2, hb]
    exact hn _ _ (lab q hq.1) hd
  obtain ⟨N1, hN1⟩ : ∃ N : Finset (EuclideanSpace ℝ (Fin 2)), N = S.filter (fun q => dist r1 q = b) := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N : Finset (EuclideanSpace ℝ (Fin 2)), N = S.filter (fun q => dist r2 q = b) := ⟨_, rfl⟩
  obtain ⟨N3, hN3⟩ : ∃ N : Finset (EuclideanSpace ℝ (Fin 2)), N = S.filter (fun q => dist r3 q = b) := ⟨_, rfl⟩
  have k1 : N1.card ≤ 2 := by rw [hN1]; exact deg r1 (Or.inl rfl)
  have k2 : N2.card ≤ 2 := by rw [hN2]; exact deg r2 (Or.inr (Or.inl rfl))
  have k3 : N3.card ≤ 2 := by rw [hN3]; exact deg r3 (Or.inr (Or.inr rfl))
  have i1 : ∀ y, (y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3 ∨ y = r1 ∨ y = r2 ∨ y = r3) → dist r1 y = b → y ∈ N1 := fun y hy hd => by
    rw [hN1, Finset.mem_filter, memS]; exact ⟨hy, hd⟩
  have i2 : ∀ y, (y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3 ∨ y = r1 ∨ y = r2 ∨ y = r3) → dist r2 y = b → y ∈ N2 := fun y hy hd => by
    rw [hN2, Finset.mem_filter, memS]; exact ⟨hy, hd⟩
  have i3 : ∀ y, (y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3 ∨ y = r1 ∨ y = r2 ∨ y = r3) → dist r3 y = b → y ∈ N3 := fun y hy hd => by
    rw [hN3, Finset.mem_filter, memS]; exact ⟨hy, hd⟩
  have nb : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y ≠ b → dist y x ≠ b := fun x y h e => h (by rw [dist_comm]; exact e)
  have n01 : dist p0 p1 ≠ b := by rw [h01]; exact hab.ne
  have n02 : dist p0 p2 ≠ b := by rw [h02]; exact hab.ne
  have n03 : dist p0 p3 ≠ b := by rw [h03]; exact hab.ne
  have n12 : dist p1 p2 ≠ b := by rw [h12]; exact hab.ne
  have n13 : dist p1 p3 ≠ b := by rw [h13]; exact hab.ne
  have m01 := nb _ _ n01
  have m02 := nb _ _ n02
  have m03 := nb _ _ n03
  have m12 := nb _ _ n12
  have m13 := nb _ _ n13
  have hcov : A.offDiag.filter (fun p => dist p.1 p.2 = b) ⊆
      ((({r1} ×ˢ N1 ∪ {r2} ×ˢ N2) ∪ {r3} ×ˢ N3) ∪ ((N1 ×ˢ {r1} ∪ N2 ×ˢ {r2}) ∪ N3 ×ˢ {r3})) ∪
        ({(p2, p3), (p3, p2)} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) := by
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_offDiag] at hxy
    obtain ⟨⟨hx, hy, hne⟩, hd⟩ := hxy
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_insert,
      Prod.mk.injEq]
    have hx' := hA x hx
    have hy' := hA y hy
    clear hA hPR nb hcnt hx hy pos lab deg memS hS k1 k2 k3 hN1 hN2 hN3
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | exact absurd hd (by assumption)
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | exact Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, i1 _ (by simp) hd⟩)))
      | exact Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, i2 _ (by simp) hd⟩)))
      | exact Or.inl (Or.inl (Or.inr ⟨rfl, i3 _ (by simp) hd⟩))
      | exact Or.inl (Or.inr (Or.inl (Or.inl ⟨i1 _ (by simp) (by rw [dist_comm]; exact hd), rfl⟩)))
      | exact Or.inl (Or.inr (Or.inl (Or.inr ⟨i2 _ (by simp) (by rw [dist_comm]; exact hd), rfl⟩)))
      | exact Or.inl (Or.inr (Or.inr ⟨i3 _ (by simp) (by rw [dist_comm]; exact hd), rfl⟩))
  have x1 : ({r1} ×ˢ N1).card ≤ 2 := by rw [Finset.card_product, Finset.card_singleton, one_mul]; exact k1
  have x2 : ({r2} ×ˢ N2).card ≤ 2 := by rw [Finset.card_product, Finset.card_singleton, one_mul]; exact k2
  have x3 : ({r3} ×ˢ N3).card ≤ 2 := by rw [Finset.card_product, Finset.card_singleton, one_mul]; exact k3
  have y1 : (N1 ×ˢ {r1}).card ≤ 2 := by rw [Finset.card_product, Finset.card_singleton, mul_one]; exact k1
  have y2 : (N2 ×ˢ {r2}).card ≤ 2 := by rw [Finset.card_product, Finset.card_singleton, mul_one]; exact k2
  have y3 : (N3 ×ˢ {r3}).card ≤ 2 := by rw [Finset.card_product, Finset.card_singleton, mul_one]; exact k3
  have hT : ({(p2, p3), (p3, p2)} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).card ≤ 2 := Finset.card_le_two
  have hc := Finset.card_le_card hcov
  have e1 := Finset.card_union_le ((({r1} ×ˢ N1 ∪ {r2} ×ˢ N2) ∪ {r3} ×ˢ N3) ∪ ((N1 ×ˢ {r1} ∪ N2 ×ˢ {r2}) ∪ N3 ×ˢ {r3}))
    ({(p2, p3), (p3, p2)} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
  have e2 := Finset.card_union_le (({r1} ×ˢ N1 ∪ {r2} ×ˢ N2) ∪ {r3} ×ˢ N3) ((N1 ×ˢ {r1} ∪ N2 ×ˢ {r2}) ∪ N3 ×ˢ {r3})
  have e3 := u3 ({r1} ×ˢ N1) ({r2} ×ˢ N2) ({r3} ×ˢ N3)
  have e4 := u3 (N1 ×ˢ {r1}) (N2 ×ˢ {r2}) (N3 ×ˢ {r3})
  unfold pairMultiplicity at hcnt
  omega
