import OMAReductions.R_Erdos89_erdos_89_R1_H2_R3_H2_R1
import Mathlib

/-!
# Step `Erdos89.erdos_89.R1.H2.R3.H2.R1.H1`: the three-pin chart

For a finite `S` of lattice points in the plane we produce `o u v : Fin 2 → ℝ` and a finite set
`A ⊆ ℝ` of **scalars of controlled size** (at most `distinctDistances S + 1` of them) such that
every `x ∈ S` is written as `o + (a-b) • u + (a-c) • v` with `a b c ∈ A`.

The point is that `A` is *shared* by all points of `S`; it is not a per-point alphabet.

* Non-degenerate case (three non-collinear points `p q r ∈ S`): take
  `A = {0} ∪ {d ^ 2 : d a distance occuring in S}`, so `|A| ≤ distinctDistances S + 1`.  The two
  squared differences `|x-p|² - |x-q|²` and `|x-p|² - |x-r|²` are affine coordinates in the
  plane, and the affine map taking them to `x` has an explicitly inverted matrix (see
  `chart_nondegenerate`).  Both differences are differences of members of `A`.
* Degenerate case (all points collinear): take `A = {0} ∪ (distances occuring in S)`, again of
  size at most `distinctDistances S + 1`, and use the signed distance to a fixed `p ∈ S` as the
  one-dimensional coordinate: the chart is `o = p`, `u = (q-p)/|q-p|`, `v = 0`.

Credit: @MBimrose for the statement layer and reduction archive.
-/

open Finset
open scoped EuclideanGeometry

namespace Erdos89Chart

/-- The squared Euclidean distance of two points of `ℝ² = EuclideanSpace ℝ (Fin 2)`, in
coordinates. -/
theorem dist_sq_coord (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- **Non-degenerate chart.**  If `q - p` and `r - p` are linearly independent, the squared
distances to `p`, `q` and `r` are affine coordinates of the plane: there are `o u v` with
`x = o + (|x-p|² - |x-q|²) • u + (|x-p|² - |x-r|²) • v` for every `x`. -/
theorem chart_nondegenerate (p q r : ℝ²)
    (hdet : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ≠ 0) :
    ∃ o u v : Fin 2 → ℝ, ∀ x : ℝ², ∀ i : Fin 2,
      x i = o i + (dist x p ^ 2 - dist x q ^ 2) * u i
        + (dist x p ^ 2 - dist x r ^ 2) * v i := by
  set u0 : ℝ := q 0 - p 0 with hu0
  set u1 : ℝ := q 1 - p 1 with hu1
  set w0 : ℝ := r 0 - p 0 with hw0
  set w1 : ℝ := r 1 - p 1 with hw1
  set D : ℝ := u0 * w1 - u1 * w0 with hD
  have hD0 : D ≠ 0 := hdet
  -- the two columns of the inverse of the matrix with rows `(u0,u1)` and `(w0,w1)`
  set P : Fin 2 → ℝ := fun i => if i.val = 0 then w1 / D else -w0 / D with hP
  set Q : Fin 2 → ℝ := fun i => if i.val = 0 then -u1 / D else u0 / D with hQ
  refine ⟨fun i => p i + (u0 ^ 2 + u1 ^ 2) / 2 * P i + (w0 ^ 2 + w1 ^ 2) / 2 * Q i,
    fun i => P i / 2, fun i => Q i / 2, ?_⟩
  intro x i
  have hab : dist x p ^ 2 - dist x q ^ 2
      = 2 * ((x 0 - p 0) * u0 + (x 1 - p 1) * u1) - (u0 ^ 2 + u1 ^ 2) := by
    rw [dist_sq_coord x p, dist_sq_coord x q]
    simp only [hu0, hu1]
    ring
  have hac : dist x p ^ 2 - dist x r ^ 2
      = 2 * ((x 0 - p 0) * w0 + (x 1 - p 1) * w1) - (w0 ^ 2 + w1 ^ 2) := by
    rw [dist_sq_coord x p, dist_sq_coord x r]
    simp only [hw0, hw1]
    ring
  rw [hab, hac]
  fin_cases i <;> simp only [hP, hQ] <;> simp <;> field_simp <;> ring

end Erdos89Chart

open Erdos89Chart in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1.H1 := by
  intro S
  classical
  by_cases hnc : ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
      (q.val 0 - p.val 0) * (r.val 1 - p.val 1)
        - (q.val 1 - p.val 1) * (r.val 0 - p.val 0) ≠ 0
  · -- non-degenerate case: squared distances give affine coordinates
    obtain ⟨p, hpS, q, hqS, r, hrS, hdet⟩ := hnc
    obtain ⟨o, u, v, hchart⟩ := Erdos89Chart.chart_nondegenerate p.val q.val r.val hdet
    have hcard : (insert (0 : ℝ) ((distanceSet S).image fun t => t ^ 2)).card
        ≤ distinctDistances S + 1 := by
      calc (insert (0 : ℝ) ((distanceSet S).image fun t => t ^ 2)).card
          ≤ ((distanceSet S).image fun t => t ^ 2).card + 1 := Finset.card_insert_le _ _
        _ ≤ (distanceSet S).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = distinctDistances S + 1 := rfl
    refine ⟨o, u, v, insert (0 : ℝ) ((distanceSet S).image fun t => t ^ 2), hcard, ?_⟩
    intro x hxS
    have hmem : ∀ z ∈ S, dist x.val z.val ^ 2
        ∈ insert (0 : ℝ) ((distanceSet S).image fun t => t ^ 2) := by
      intro z hz
      by_cases hxz : x = z
      · subst hxz
        simp
      · refine Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨dist x z, Finset.mem_image.mpr ⟨(x, z), ?_, rfl⟩, ?_⟩)
        · exact Finset.mem_offDiag.mpr ⟨hxS, hz, hxz⟩
        · simp [Subtype.dist_eq]
    exact ⟨dist x.val p.val ^ 2, hmem p hpS, dist x.val q.val ^ 2, hmem q hqS,
      dist x.val r.val ^ 2, hmem r hrS, hchart x.val⟩
  · push_neg at hnc
    by_cases h2 : ∃ p ∈ S, ∃ q ∈ S, p ≠ q
    · -- degenerate case: all points are collinear; use the signed distance to `p`
      obtain ⟨p, hpS, q, hqS, hpq⟩ := h2
      have hdne : q.val ≠ p.val := fun h => hpq (Subtype.ext h).symm
      have hpos : 0 < dist q.val p.val := dist_pos.mpr hdne
      have hposne : dist q.val p.val ≠ 0 := ne_of_gt hpos
      have hcol : ∀ x ∈ S, (q.val 0 - p.val 0) * (x.val 1 - p.val 1)
          - (q.val 1 - p.val 1) * (x.val 0 - p.val 0) = 0 := fun x hx => hnc p hpS q hqS x hx
      refine ⟨p.val, fun i => (dist q.val p.val)⁻¹ * (q.val i - p.val i), 0,
        insert (0 : ℝ) (distanceSet S), ?_, ?_⟩
      · calc (insert (0 : ℝ) (distanceSet S)).card ≤ (distanceSet S).card + 1 :=
            Finset.card_insert_le _ _
          _ = distinctDistances S + 1 := rfl
      · intro x hxS
        have hmemd : dist x.val p.val ∈ insert (0 : ℝ) (distanceSet S) := by
          by_cases hxp : x = p
          · subst hxp
            simp
          · refine Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨(x, p), Finset.mem_offDiag.mpr ⟨hxS, hpS, hxp⟩, ?_⟩)
            simp [Subtype.dist_eq]
        -- write `x` as `p + t • (q - p)` on the line
        obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ i : Fin 2, x.val i = p.val i + t * (q.val i - p.val i) := by
          by_cases h0 : q.val 0 - p.val 0 ≠ 0
          · refine ⟨(x.val 0 - p.val 0) / (q.val 0 - p.val 0), ?_⟩
            intro i
            have hh := hcol x hxS
            fin_cases i
            · simp only [Fin.zero_eta]
              rw [div_mul_cancel₀ _ h0]
              ring
            · simp only [Fin.mk_one]
              field_simp
              linarith [hh]
          · push_neg at h0
            have h1 : q.val 1 - p.val 1 ≠ 0 := by
              intro h1z
              have hd0 : dist q.val p.val ^ 2 = 0 := by
                rw [Erdos89Chart.dist_sq_coord q.val p.val, h0, h1z]
                ring
              have hdz : dist q.val p.val = 0 := by
                nlinarith [hd0, dist_nonneg (x := q.val) (y := p.val)]
              exact hposne hdz
            refine ⟨(x.val 1 - p.val 1) / (q.val 1 - p.val 1), ?_⟩
            intro i
            have hh := hcol x hxS
            fin_cases i
            · simp only [Fin.zero_eta]
              field_simp
              linarith [hh]
            · simp only [Fin.mk_one]
              rw [div_mul_cancel₀ _ h1]
              ring
        -- the parameter is a signed distance
        have hsq : dist x.val p.val ^ 2 = (|t| * dist q.val p.val) ^ 2 := by
          rw [Erdos89Chart.dist_sq_coord x.val p.val, mul_pow, sq_abs,
            Erdos89Chart.dist_sq_coord q.val p.val]
          have h0v := ht 0
          have h1v := ht 1
          rw [h0v, h1v]
          ring
        have hdist : dist x.val p.val = |t| * dist q.val p.val := by
          have hb : 0 ≤ |t| * dist q.val p.val := by positivity
          nlinarith [hsq, hb, dist_nonneg (x := x.val) (y := p.val)]
        have hkey : ∀ e : ℝ,
            (t * dist q.val p.val) * ((dist q.val p.val)⁻¹ * e) = t * e := by
          intro e
          have hD : dist q.val p.val * (dist q.val p.val)⁻¹ = 1 := mul_inv_cancel₀ hposne
          calc (t * dist q.val p.val) * ((dist q.val p.val)⁻¹ * e)
              = (t * (dist q.val p.val * (dist q.val p.val)⁻¹)) * e := by ring
            _ = t * e := by rw [hD]; ring
        rcases le_or_gt 0 t with hsign | hsign
        · have hcoef : dist x.val p.val = t * dist q.val p.val := by
            rw [hdist, abs_of_nonneg hsign]
          refine ⟨dist x.val p.val, hmemd, 0, by simp, dist x.val p.val, hmemd, ?_⟩
          intro i
          have hi := ht i
          simp only [Pi.zero_apply, sub_zero, sub_self, mul_zero, add_zero]
          rw [hcoef, hkey]
          linarith [hi]
        · have hcoef : -dist x.val p.val = t * dist q.val p.val := by
            rw [hdist, abs_of_neg hsign]
            ring
          refine ⟨0, by simp, dist x.val p.val, hmemd, 0, by simp, ?_⟩
          intro i
          have hi := ht i
          simp only [Pi.zero_apply, sub_zero, sub_self, mul_zero, add_zero, zero_sub]
          rw [hcoef, hkey]
          linarith [hi]
    · -- at most one point
      push_neg at h2
      rcases S.eq_empty_or_nonempty with rfl | ⟨p, hpS⟩
      · refine ⟨(0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ), {(0 : ℝ)}, by simp, ?_⟩
        intro x hxS
        simp at hxS
      · refine ⟨p.val, (0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ), {(0 : ℝ)}, by simp, ?_⟩
        intro x hxS
        have hxp : x = p := h2 x hxS p hpS
        refine ⟨0, by simp, 0, by simp, 0, by simp, ?_⟩
        intro i
        rw [hxp]
        simp
