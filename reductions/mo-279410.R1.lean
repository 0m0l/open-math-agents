import OMAStatements.S_mo_279410

/-!
Credit: @bigdegenenergy

Coordinates are ordered `(t, x, y, z)`. The excluded branch uses the metric
`dt² + f(t)² (dx² + dy² + (dz - y dx)²)` with a positive periodic warping
function. Its obstruction is local, so the special case does not require any
particular lattice or group law beyond the prescribed metric coefficients.
-/

namespace OMA.R_mo_279410_R1

open OMA.S_mo_279410
open scoped ContDiff

/-- The circle-warped Heisenberg metric is not Einstein. -/
def H1 : Prop :=
  ∀ (g : Coefficients 4) (f : ℝ → ℝ) (T : ℝ),
    0 < T → Function.Periodic f T → ContDiff ℝ ∞ f → (∀ t, 0 < f t) →
    (∀ x : Point 4, let A := f (x 0) ^ 2; let y := x 2
      g x = !![1, 0, 0, 0;
                0, A * (1 + y ^ 2), 0, -(A * y);
                0, 0, A, 0;
                0, -(A * y), 0, A]) →
    ¬ EinsteinMetric g

/-- Existence outside the specified warped family. The last condition is
vacuous in dimensions strictly greater than four. -/
def H2 : Prop :=
  ∃ n : ℕ, 3 < n ∧
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (φ : G ≃ₜ Point n),
      SmoothGroupChart φ ∧ Group.IsNilpotent G ∧
      (∃ a b : G, a * b ≠ b * a) ∧
      ∃ Γ : Subgroup G, DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ) ∧
        ∃ g : Coefficients n, EinsteinMetric g ∧ Descends φ Γ g ∧
          ∀ h : n = 4, let g₄ : Coefficients 4 := h ▸ g
            ¬ ∃ (f : ℝ → ℝ) (T : ℝ),
              0 < T ∧ Function.Periodic f T ∧ ContDiff ℝ ∞ f ∧ (∀ t, 0 < f t) ∧
              ∀ x : Point 4, let A := f (x 0) ^ 2; let y := x 2
                g₄ x = !![1, 0, 0, 0;
                           0, A * (1 + y ^ 2), 0, -(A * y);
                           0, 0, A, 0;
                           0, -(A * y), 0, A]

/-- The exclusion ensures that any original witness already satisfies the
extra condition in the remainder. The reverse implication forgets that condition. -/
lemma remainder_iff (exclude : H1) :
    H2 ↔ (∃ n : ℕ, 3 < n ∧
      ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (φ : G ≃ₜ Point n),
        SmoothGroupChart φ ∧ Group.IsNilpotent G ∧
        (∃ a b : G, a * b ≠ b * a) ∧
        ∃ Γ : Subgroup G, DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ) ∧
          ∃ g : Coefficients n, EinsteinMetric g ∧ Descends φ Γ g) := by
  constructor
  · rintro ⟨n, hn, G, grp, top, φ, hs, hnil, hnon, Γ, hd, hc, g, he, hdesc, _⟩
    exact ⟨n, hn, G, grp, top, φ, hs, hnil, hnon, Γ, hd, hc, g, he, hdesc⟩
  · rintro ⟨n, hn, G, grp, top, φ, hs, hnil, hnon, Γ, hd, hc, g, he, hdesc⟩
    refine ⟨n, hn, G, grp, top, φ, hs, hnil, hnon, Γ, hd, hc, g, he, hdesc, ?_⟩
    intro h
    subst n
    dsimp only
    rintro ⟨f, T, hT, hp, hf, hpos, hg⟩
    exact exclude g f T hT hp hf hpos hg he

theorem main : H1 → H2 → type_of% @OMA.S_mo_279410.main := by
  intro exclude remainder
  exact (remainder_iff exclude).mp remainder

end OMA.R_mo_279410_R1
