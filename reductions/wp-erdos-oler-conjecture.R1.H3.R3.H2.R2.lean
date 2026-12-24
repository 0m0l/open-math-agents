import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2

open Finset OMA.S_wp_erdos_oler_conjecture

/-!
# Erdős–Oler, one circle fewer: reduction to boundary configurations

The target asks to exclude a contact configuration in a triangle slightly smaller than the bound; it follows from the
bound itself, `R1.H3`, which is reduced to four steps here.

A counterexample gives a configuration (`H1`), and a configuration of total excess less than `3`, equal to `3` or more
than `3` does not exist (`H2`, `H3`, `H4`).

Scaling: the points are the centres of the circles divided by 2, so their mutual distances are at least 1.

Data of a configuration.
* `q`: the `n` points, one fewer than the lattice points of a triangle (`s = 3`) or of a rhombus (`s = 4`) with `k`
  unit links on each side. This `k` belongs to the configuration and need not be the `k` of the target.
* `c`: the boundary points in counterclockwise order, `k` links for each of the `s` sides; indices are mod `s * k`.
* `o i`, `e i`: a point and the unit direction of the line that carries the side of link `i`. The directions differ
  by multiples of 60 degrees (`j`), and `r` turns the whole figure. All points lie on the inner side of these lines.
  For `s = 4` the lines bound a parallelogram; its sides need not be equal.
* `u i`: the distance of `q (c i)` from its line, less than 1/2, and 0 where the side changes.
* `l i`: the length of link `i` measured along its side. No point lies between a link and its side.
* `D x y z`: twice the signed area of the triangle `x y z`, positive if it is counterclockwise.
* The sum over the links of `2 / √3 * (...) + l i` is `4 / √3` times the area plus the perimeter of the region bounded
  by the lines. By Oler's inequality it is at least `2 * n - 2`; here it is less than `2 * n`.
* `F`: a triangulation of the region enclosed by `c` with vertices `q`; its triangles are counterclockwise, have
  disjoint interiors, circumradius less than 1 and no point inside the circumcircle (Delaunay). `N` and `M`
  count oriented edges of triangles and of the boundary.
* `w v`: the degree of `v` after the outer part of the triangular lattice is glued to `c`: the triangles of `F` at `v`,
  and 3 more on a side, 4 at a corner of 120 degrees, 5 at a corner of 60 degrees.
* The excess is the sum of `w v - 6` over the points with `w v > 6` (the subtraction is in the natural numbers).

Source of the mathematics: G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1
(14 December 2026). Version 2 withdraws it: We found a Japanese computer-assisted proof posted on GitHub on
December 1, 2026. We are therefore withdrawing this version. No new result is claimed here; this is a formalization,
prepared with AI assistance.
-/

/-- A counterexample gives a configuration. -/
def H1 : Prop :=
 ∀ (k : ℕ) (a : ℝ), 3 ≤ k → 0 ≤ a → Packs (k * (k + 1) / 2 - 1) a → a < 2 * (k - 1) + 2 * √3 →
∃ (k n s : ℕ) (_ : NeZero (s * k)) (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
 (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ) (F : Finset (Fin n × Fin n × Fin n)),
 let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
 let T := fun t : Fin n × Fin n × Fin n => {p | 0 < D (q t.1) (q t.2.1) p ∧ 0 < D (q t.2.1) (q t.2.2) p ∧
  0 < D (q t.2.2) (q t.1) p}
 let j := fun i : ZMod (s * k) => if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
 let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
 let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
 let M := fun x y => #{i | x = c i ∧ y = c (i + 1)}
 let h := fun i x => (star (e i) * (x - q (c i))).re
 let l := fun i => h i (q (c (i + 1)))
 3 ≤ k ∧ (s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) ∧ ‖r‖ = 1 ∧ c.Injective ∧
 (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) ∧
 (∀ i, let d := fun x => D (o i) (o i + e i) (q x)
  0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧ d (c (i + 1)) = u (i + 1) ∧
  0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧ ∀ x, 0 ≤ d x ∧ (x ≠ c i → x ≠ c (i + 1) →
   h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x))) ∧
 ∑ i, l i ≤ s * k ∧
 ∑ i, (2 / √3 * (D 0 (q (c i)) (q (c (i + 1))) + l i * (u i + u (i + 1))) + l i) < 2 * n ∧
 (∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ 0 < D (q t.1) (q t.2.1) (q t.2.2) ∧ ∃ z R, R < 1 ∧
  dist (q t.1) z = R ∧ dist (q t.2.1) z = R ∧ dist (q t.2.2) z = R ∧ ∀ x, R ≤ dist (q x) z) ∧
 (F : Set _).PairwiseDisjoint T ∧
 (∀ x y, N x y ≤ 1 ∧ N x y + M y x = N y x + M x y) ∧
 (∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ #F + s * k + 2 = 2 * n

/-- No configuration has excess less than `3`. -/
def H2 : Prop :=
 ¬ ∃ (k n s : ℕ) (_ : NeZero (s * k)) (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
 (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ) (F : Finset (Fin n × Fin n × Fin n)),
 let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
 let T := fun t : Fin n × Fin n × Fin n => {p | 0 < D (q t.1) (q t.2.1) p ∧ 0 < D (q t.2.1) (q t.2.2) p ∧
  0 < D (q t.2.2) (q t.1) p}
 let j := fun i : ZMod (s * k) => if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
 let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
 let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
 let M := fun x y => #{i | x = c i ∧ y = c (i + 1)}
 let h := fun i x => (star (e i) * (x - q (c i))).re
 let l := fun i => h i (q (c (i + 1)))
 let w := fun v => #{t ∈ F | v = t.1 ∨ v = t.2.1 ∨ v = t.2.2} +
  ∑ i with c (i + 1) = v, (3 + (j (i + 1) + 6 - j i) % 6)
 ∑ v, (w v - 6) < 3 ∧
 3 ≤ k ∧ (s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) ∧ ‖r‖ = 1 ∧ c.Injective ∧
 (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) ∧
 (∀ i, let d := fun x => D (o i) (o i + e i) (q x)
  0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧ d (c (i + 1)) = u (i + 1) ∧
  0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧ ∀ x, 0 ≤ d x ∧ (x ≠ c i → x ≠ c (i + 1) →
   h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x))) ∧
 ∑ i, l i ≤ s * k ∧
 ∑ i, (2 / √3 * (D 0 (q (c i)) (q (c (i + 1))) + l i * (u i + u (i + 1))) + l i) < 2 * n ∧
 (∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ 0 < D (q t.1) (q t.2.1) (q t.2.2) ∧ ∃ z R, R < 1 ∧
  dist (q t.1) z = R ∧ dist (q t.2.1) z = R ∧ dist (q t.2.2) z = R ∧ ∀ x, R ≤ dist (q x) z) ∧
 (F : Set _).PairwiseDisjoint T ∧
 (∀ x y, N x y ≤ 1 ∧ N x y + M y x = N y x + M x y) ∧
 (∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ #F + s * k + 2 = 2 * n

/-- No configuration has excess `3`. -/
def H3 : Prop :=
 ¬ ∃ (k n s : ℕ) (_ : NeZero (s * k)) (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
 (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ) (F : Finset (Fin n × Fin n × Fin n)),
 let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
 let T := fun t : Fin n × Fin n × Fin n => {p | 0 < D (q t.1) (q t.2.1) p ∧ 0 < D (q t.2.1) (q t.2.2) p ∧
  0 < D (q t.2.2) (q t.1) p}
 let j := fun i : ZMod (s * k) => if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
 let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
 let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
 let M := fun x y => #{i | x = c i ∧ y = c (i + 1)}
 let h := fun i x => (star (e i) * (x - q (c i))).re
 let l := fun i => h i (q (c (i + 1)))
 let w := fun v => #{t ∈ F | v = t.1 ∨ v = t.2.1 ∨ v = t.2.2} +
  ∑ i with c (i + 1) = v, (3 + (j (i + 1) + 6 - j i) % 6)
 ∑ v, (w v - 6) = 3 ∧
 3 ≤ k ∧ (s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) ∧ ‖r‖ = 1 ∧ c.Injective ∧
 (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) ∧
 (∀ i, let d := fun x => D (o i) (o i + e i) (q x)
  0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧ d (c (i + 1)) = u (i + 1) ∧
  0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧ ∀ x, 0 ≤ d x ∧ (x ≠ c i → x ≠ c (i + 1) →
   h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x))) ∧
 ∑ i, l i ≤ s * k ∧
 ∑ i, (2 / √3 * (D 0 (q (c i)) (q (c (i + 1))) + l i * (u i + u (i + 1))) + l i) < 2 * n ∧
 (∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ 0 < D (q t.1) (q t.2.1) (q t.2.2) ∧ ∃ z R, R < 1 ∧
  dist (q t.1) z = R ∧ dist (q t.2.1) z = R ∧ dist (q t.2.2) z = R ∧ ∀ x, R ≤ dist (q x) z) ∧
 (F : Set _).PairwiseDisjoint T ∧
 (∀ x y, N x y ≤ 1 ∧ N x y + M y x = N y x + M x y) ∧
 (∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ #F + s * k + 2 = 2 * n

/-- No configuration has excess more than `3`. -/
def H4 : Prop :=
 ¬ ∃ (k n s : ℕ) (_ : NeZero (s * k)) (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
 (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ) (F : Finset (Fin n × Fin n × Fin n)),
 let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
 let T := fun t : Fin n × Fin n × Fin n => {p | 0 < D (q t.1) (q t.2.1) p ∧ 0 < D (q t.2.1) (q t.2.2) p ∧
  0 < D (q t.2.2) (q t.1) p}
 let j := fun i : ZMod (s * k) => if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
 let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
 let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
 let M := fun x y => #{i | x = c i ∧ y = c (i + 1)}
 let h := fun i x => (star (e i) * (x - q (c i))).re
 let l := fun i => h i (q (c (i + 1)))
 let w := fun v => #{t ∈ F | v = t.1 ∨ v = t.2.1 ∨ v = t.2.2} +
  ∑ i with c (i + 1) = v, (3 + (j (i + 1) + 6 - j i) % 6)
 3 < ∑ v, (w v - 6) ∧
 3 ≤ k ∧ (s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) ∧ ‖r‖ = 1 ∧ c.Injective ∧
 (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) ∧
 (∀ i, let d := fun x => D (o i) (o i + e i) (q x)
  0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧ d (c (i + 1)) = u (i + 1) ∧
  0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧ ∀ x, 0 ≤ d x ∧ (x ≠ c i → x ≠ c (i + 1) →
   h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x))) ∧
 ∑ i, l i ≤ s * k ∧
 ∑ i, (2 / √3 * (D 0 (q (c i)) (q (c (i + 1))) + l i * (u i + u (i + 1))) + l i) < 2 * n ∧
 (∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ 0 < D (q t.1) (q t.2.1) (q t.2.2) ∧ ∃ z R, R < 1 ∧
  dist (q t.1) z = R ∧ dist (q t.2.1) z = R ∧ dist (q t.2.2) z = R ∧ ∀ x, R ≤ dist (q x) z) ∧
 (F : Set _).PairwiseDisjoint T ∧
 (∀ x y, N x y ≤ 1 ∧ N x y + M y x = N y x + M x y) ∧
 (∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ #F + s * k + 2 = 2 * n

lemma bound : H1 → H2 → H3 → H4 → OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  intro h1 h2 h3 h4 k hk a ha hp
  by_contra hlt
  obtain ⟨k, n, s, i0, q, c, r, o, u, F, hP⟩ := h1 k a hk ha hp (not_le.mp hlt)
  exact (Nat.lt_trichotomy _ 3).elim (fun hr => h2 ⟨k, n, s, i0, q, c, r, o, u, F, hr, hP⟩) fun hr =>
    hr.elim (fun hr => h3 ⟨k, n, s, i0, q, c, r, o, u, F, hr, hP⟩)
      fun hr => h4 ⟨k, n, s, i0, q, c, r, o, u, F, hr, hP⟩

/-- The reduction: the bound for one circle fewer excludes the contact configurations of `R3`. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.H2 := by
  intro h1 h2 h3 h4
  have h := bound h1 h2 h3 h4
  intro k hk B
  refine ⟨B + 1, by omega, ?_⟩
  intro L
  rintro ⟨x, y, hin, hsep, -⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 3 := by positivity
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (0 : ℝ) < 1 / ((B + 1 : ℕ) : ℝ) := by positivity
  have hn1 : 1 / ((B + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) B]
  have hL : L = (k : ℝ) - 1 - 1 / ((B + 1 : ℕ) : ℝ) := rfl
  have ha : 0 < 2 * L + 2 * Real.sqrt 3 := by linarith
  have := h k (by omega) (2 * L + 2 * Real.sqrt 3) ha.le
    ⟨fun i => !₂[2 * x i + Real.sqrt 3, 2 * y i + 1], ?_, ?_⟩
  · linarith
  · intro i
    rw [OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.closedBall_subset_eqTriangle_iff ha]
    obtain ⟨p, q, r⟩ := hin i
    simp
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · intro i j hij
    rw [OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.plane_dist]
    refine Real.le_sqrt_of_sq_le ?_
    have := hsep i j hij
    simp
    nlinarith

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2
