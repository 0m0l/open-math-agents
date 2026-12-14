-- Credit: @dynamicwebpaige
import OMAStatements.S_opg_textbf_convex_fair_partitions_of_convex_polygons

/-!
# Reduction R1 for `opg-textbf-convex-fair-partitions-of-convex-polygons`

Exact, zero-strengthening `by_cases` split of
`OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.main`
(Nandakumar–Ramana Rao convex fair partition conjecture):

* `H1`: All convex polygons `P = convexHull ℝ (S : Set Plane)` with nonempty interior and `n ≥ 1`
  lying in any of four classical families:
  1. `n ≤ 2` (all convex polygons for `n = 1` and `n = 2`, the Nandakumar–Ramana Rao 2012 theorem);
  2. All nondegenerate parallelograms (including rectangles, squares, and rhombi) for every `n ≥ 1`;
  3. All `m`-fold rotationally symmetric convex polygons (`m ≥ 2`) for `n = m` and `n = 2 * m`
     (including all centrally symmetric convex polygons for `n = 4` and all regular `k`-gons for
     `n = d` and `n = 2 * d` for every divisor `d ∣ k` with `d ≥ 2`);
  4. All dihedrally `D_m`-symmetric convex polygons (`m ≥ 1`, having both a reflection symmetry and
     `m`-fold rotational symmetry about a point on the axis) for `n = 4 * m` (covering all axially
     symmetric convex polygons — isosceles triangles, kites, isosceles trapezoids — for `n = 4`,
     and all regular `k`-gons for `n = 4 * d` for every divisor `d ∣ k`).
* `H2`: The exact complementary regime outside these four families.
-/

namespace OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1

open MeasureTheory OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons

/-- Solved regime: `n ≤ 2` (all convex polygons), all parallelograms for all `n ≥ 1`, all
`m`-fold rotationally symmetric polygons (`m ≥ 2`) for `n ∈ {m, 2m}`, and all `D_m`-symmetric
polygons (`m ≥ 1`) for `n = 4m`. -/
def H1 : Prop :=
  ∀ (S : Finset Plane), (interior (convexHull ℝ (S : Set Plane))).Nonempty →
    ∀ n : ℕ, 1 ≤ n →
      (n ≤ 2 ∨
        (∃ c u v : Plane, LinearIndependent ℝ ![u, v] ∧
          convexHull ℝ (S : Set Plane) =
            {p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v}) ∨
        (∃ m : ℕ, 2 ≤ m ∧ (n = m ∨ n = 2 * m) ∧ ∃ c : Plane,
          (fun x : Plane => c + WithLp.toLp 2
            ![Real.cos (2 * Real.pi / m) * (x - c) 0 - Real.sin (2 * Real.pi / m) * (x - c) 1,
              Real.sin (2 * Real.pi / m) * (x - c) 0 + Real.cos (2 * Real.pi / m) * (x - c) 1]) ''
            convexHull ℝ (S : Set Plane) = convexHull ℝ (S : Set Plane)) ∨
        (∃ m : ℕ, 1 ≤ m ∧ n = 4 * m ∧ ∃ c u : Plane, ‖u‖ = 1 ∧
          (fun x : Plane => x - (2 * inner ℝ (x - c) u) • u) ''
            convexHull ℝ (S : Set Plane) = convexHull ℝ (S : Set Plane) ∧
          (fun x : Plane => c + WithLp.toLp 2
            ![Real.cos (2 * Real.pi / m) * (x - c) 0 - Real.sin (2 * Real.pi / m) * (x - c) 1,
              Real.sin (2 * Real.pi / m) * (x - c) 0 + Real.cos (2 * Real.pi / m) * (x - c) 1]) ''
            convexHull ℝ (S : Set Plane) = convexHull ℝ (S : Set Plane))) →
      ∃ Q : Fin n → Set Plane,
        (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
        (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
        (⋃ i, Q i) = convexHull ℝ (S : Set Plane) ∧
        (∀ i j, volume (Q i) = volume (Q j)) ∧
        (∀ i j, perimeter (Q i) = perimeter (Q j))

/-- Remaining open regime: exact negation of the `H1` case condition. -/
def H2 : Prop :=
  ∀ (S : Finset Plane), (interior (convexHull ℝ (S : Set Plane))).Nonempty →
    ∀ n : ℕ, 1 ≤ n →
      ¬ (n ≤ 2 ∨
        (∃ c u v : Plane, LinearIndependent ℝ ![u, v] ∧
          convexHull ℝ (S : Set Plane) =
            {p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v}) ∨
        (∃ m : ℕ, 2 ≤ m ∧ (n = m ∨ n = 2 * m) ∧ ∃ c : Plane,
          (fun x : Plane => c + WithLp.toLp 2
            ![Real.cos (2 * Real.pi / m) * (x - c) 0 - Real.sin (2 * Real.pi / m) * (x - c) 1,
              Real.sin (2 * Real.pi / m) * (x - c) 0 + Real.cos (2 * Real.pi / m) * (x - c) 1]) ''
            convexHull ℝ (S : Set Plane) = convexHull ℝ (S : Set Plane)) ∨
        (∃ m : ℕ, 1 ≤ m ∧ n = 4 * m ∧ ∃ c u : Plane, ‖u‖ = 1 ∧
          (fun x : Plane => x - (2 * inner ℝ (x - c) u) • u) ''
            convexHull ℝ (S : Set Plane) = convexHull ℝ (S : Set Plane) ∧
          (fun x : Plane => c + WithLp.toLp 2
            ![Real.cos (2 * Real.pi / m) * (x - c) 0 - Real.sin (2 * Real.pi / m) * (x - c) 1,
              Real.sin (2 * Real.pi / m) * (x - c) 0 + Real.cos (2 * Real.pi / m) * (x - c) 1]) ''
            convexHull ℝ (S : Set Plane) = convexHull ℝ (S : Set Plane))) →
      ∃ Q : Fin n → Set Plane,
        (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
        (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
        (⋃ i, Q i) = convexHull ℝ (S : Set Plane) ∧
        (∀ i j, volume (Q i) = volume (Q j)) ∧
        (∀ i j, perimeter (Q i) = perimeter (Q j))

theorem main :
    H1 → H2 → type_of% @OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.main := by
  intro h1 h2 S hS n hn
  by_cases hq :
      n ≤ 2 ∨
      (∃ c u v : Plane, LinearIndependent ℝ ![u, v] ∧
        convexHull ℝ (S : Set Plane) =
          {p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v}) ∨
      (∃ m : ℕ, 2 ≤ m ∧ (n = m ∨ n = 2 * m) ∧ ∃ c : Plane,
        (fun x : Plane => c + WithLp.toLp 2
          ![Real.cos (2 * Real.pi / m) * (x - c) 0 - Real.sin (2 * Real.pi / m) * (x - c) 1,
            Real.sin (2 * Real.pi / m) * (x - c) 0 + Real.cos (2 * Real.pi / m) * (x - c) 1]) ''
          convexHull ℝ (S : Set Plane) = convexHull ℝ (S : Set Plane)) ∨
      (∃ m : ℕ, 1 ≤ m ∧ n = 4 * m ∧ ∃ c u : Plane, ‖u‖ = 1 ∧
        (fun x : Plane => x - (2 * inner ℝ (x - c) u) • u) ''
          convexHull ℝ (S : Set Plane) = convexHull ℝ (S : Set Plane) ∧
        (fun x : Plane => c + WithLp.toLp 2
          ![Real.cos (2 * Real.pi / m) * (x - c) 0 - Real.sin (2 * Real.pi / m) * (x - c) 1,
            Real.sin (2 * Real.pi / m) * (x - c) 0 + Real.cos (2 * Real.pi / m) * (x - c) 1]) ''
          convexHull ℝ (S : Set Plane) = convexHull ℝ (S : Set Plane))
  · exact h1 S hS n hn hq
  · exact h2 S hS n hn hq

end OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1
