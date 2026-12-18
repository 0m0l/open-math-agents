import Mathlib

/-!
# Number of simplices contained in a convex body

Source: https://mathoverflow.net/questions/223126
Credit: @bufoproover

Given a convex body K in ℝᵈ and a sufficiently small ε > 0, what is the least
number m of d-simplices contained in K whose union leaves uncovered a volume
of at most ε times the volume of K?

Here d is a natural number, K is compact and convex with nonempty interior,
and volume is d-dimensional Lebesgue measure. A simplex is the closed convex
hull of d + 1 affinely independent vertices. The family is indexed by `Fin m`
and the vertices by `Fin (d + 1)`, both starting at zero. The empty family has
empty union. The simplices may overlap; repetitions do not affect the minimum.
Sufficiently small means below some positive threshold which may depend on K.

The source does not propose a formula. The statement gives the exact minimum
by a dyadic-grid characterization: for each candidate count m and each grid
spacing 2⁻ⁿ, take the minimum uncovered volume among inscribed families with
vertices on that grid, using infinity if there is no such family. The answer
is the number of candidate counts for which the infimum over all grid levels
still exceeds the allowed uncovered volume. The grid restriction is only in
the value formula, not in the definition of a feasible family.
-/

namespace OMA.S_mo_223126

open MeasureTheory

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Inscribed {d m : ℕ} (K : Set (Ambient d))
    (D : Fin m → Affine.Simplex ℝ (Ambient d) d) : Prop :=
  ∀ i, convexHull ℝ (Set.range (D i).points) ⊆ K

noncomputable def uncoveredVolume {d m : ℕ} (K : Set (Ambient d))
    (D : Fin m → Affine.Simplex ℝ (Ambient d) d) : ENNReal :=
  volume (K \ (⋃ i, convexHull ℝ (Set.range (D i).points)))

noncomputable def gridDeficit {d : ℕ} (K : Set (Ambient d)) (m n : ℕ) : ENNReal :=
  sInf {v : ENNReal |
    ∃ D : Fin m → Affine.Simplex ℝ (Ambient d) d,
      Inscribed K D ∧
        (∀ (i : Fin m) (j : Fin (d + 1)) (k : Fin d), ∃ a : ℤ,
          (D i).points j k = (a : ℝ) / (2 : ℝ) ^ n) ∧
        v = uncoveredVolume K D}

theorem main :
    ∀ (d : ℕ) (K : ConvexBody (Ambient d)), (interior K.carrier).Nonempty →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        IsLeast
          {m : ℕ | ∃ D : Fin m → Affine.Simplex ℝ (Ambient d) d,
            Inscribed K.carrier D ∧
              uncoveredVolume K.carrier D ≤ ENNReal.ofReal ε * volume K.carrier}
          (Set.ncard {m : ℕ |
            ENNReal.ofReal ε * volume K.carrier < (⨅ n : ℕ, gridDeficit K.carrier m n)}) := by
  sorry

end OMA.S_mo_223126
