import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H1_R1

open Finset OMA.S_wp_erdos_oler_conjecture

/-!
# The configuration of a counterexample in two steps

A counterexample gives points and a boundary cycle inside a convex set without room for a further point (`H1`), and the
region enclosed by such a cycle has a Delaunay triangulation (`H2`).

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
* `K`: a convex set containing all points such that every point of `K` has distance less than 1 from one of them.

Source of the mathematics: G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1
(14 December 2026). Version 2 withdraws it; its authors write that they found a Japanese computer-assisted
proof posted on GitHub on December 1, 2026, and are therefore withdrawing that version. No new result is claimed here;
this is a formalization, prepared with AI assistance.
-/

/-- A counterexample gives points with a boundary cycle inside a convex set without room for a further point. -/
def H1 : Prop :=
 ∀ (k : ℕ) (a : ℝ), 3 ≤ k → 0 ≤ a → Packs (k * (k + 1) / 2 - 1) a → a < 2 * (k - 1) + 2 * √3 →
 ∃ (k n s : ℕ) (_ : NeZero (s * k)) (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
 (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ),
 let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
 let j := fun i : ZMod (s * k) => if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
 let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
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
 ∃ K, Convex ℝ K ∧ (∀ x, q x ∈ K) ∧ ∀ z ∈ K, ∃ x, dist z (q x) < 1

/-- Such data have a Delaunay triangulation with all circumradii less than `1`. -/
def H2 : Prop :=
 ∀ (k n s : ℕ) (_ : NeZero (s * k)) (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (r : ℂ)
 (o : ZMod (s * k) → ℂ) (u : ZMod (s * k) → ℝ),
 let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
 let j := fun i : ZMod (s * k) => if s = 3 then 2 * (i.val / k) else [0, 1, 3, 4].getD (i.val / k) 0
 let e := fun i => r * Complex.exp (Real.pi / 3 * Complex.I) ^ j i
 let h := fun i x => (star (e i) * (x - q (c i))).re
 let l := fun i => h i (q (c (i + 1)))
 (3 ≤ k ∧ (s = 3 ∧ 2 * n = k * (k + 3) ∨ s = 4 ∧ n = k * (k + 2)) ∧ ‖r‖ = 1 ∧ c.Injective ∧
 (∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) ∧
 (∀ i, let d := fun x => D (o i) (o i + e i) (q x)
  0 ≤ u i ∧ u i < 1 / 2 ∧ (j (i + 1) ≠ j i → u (i + 1) = 0) ∧ d (c i) = u i ∧ d (c (i + 1)) = u (i + 1) ∧
  0 < l i ∧ dist (q (c i)) (q (c (i + 1))) < √3 ∧ ∀ x, 0 ≤ d x ∧ (x ≠ c i → x ≠ c (i + 1) →
   h i (q x) ≤ 0 ∨ l i ≤ h i (q x) ∨ 0 < D (q (c i)) (q (c (i + 1))) (q x))) ∧
 ∑ i, l i ≤ s * k ∧
 ∑ i, (2 / √3 * (D 0 (q (c i)) (q (c (i + 1))) + l i * (u i + u (i + 1))) + l i) < 2 * n ∧
  ∃ K, Convex ℝ K ∧ (∀ x, q x ∈ K) ∧ ∀ z ∈ K, ∃ x, dist z (q x) < 1) →
 ∃ F : Finset (Fin n × Fin n × Fin n),
  let T := fun t : Fin n × Fin n × Fin n => {p | 0 < D (q t.1) (q t.2.1) p ∧ 0 < D (q t.2.1) (q t.2.2) p ∧
   0 < D (q t.2.2) (q t.1) p}
  let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
  let M := fun x y => #{i | x = c i ∧ y = c (i + 1)}
 (∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ 0 < D (q t.1) (q t.2.1) (q t.2.2) ∧ ∃ z R, R < 1 ∧
  dist (q t.1) z = R ∧ dist (q t.2.1) z = R ∧ dist (q t.2.2) z = R ∧ ∀ x, R ≤ dist (q x) z) ∧
 (F : Set _).PairwiseDisjoint T ∧
 (∀ x y, N x y ≤ 1 ∧ N x y + M y x = N y x + M x y) ∧
 (∀ v, ∃ t ∈ F, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ #F + s * k + 2 = 2 * n

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2.H1 := by
  intro h1 h2 k a hk ha hp hlt
  obtain ⟨k, n, s, i0, q, c, r, o, u, hW⟩ := h1 k a hk ha hp hlt
  obtain ⟨F, hF⟩ := h2 k n s i0 q c r o u hW
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := hW
  exact ⟨k, n, s, i0, q, c, r, o, u, F, a1, a2, a3, a4, a5, a6, a7, a8, hF⟩

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H1_R1
