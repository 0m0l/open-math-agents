import Mathlib

/-!
# Alexander–Whitney maps for geometric chains

Source: https://mathoverflow.net/questions/280636

The question asks whether Lipyanskiy's geometric chains over `𝔽₂` admit an associative
natural chain homotopy inverse `AW` to the Cartesian product. We state the existence of
its necessary degree-one boundary data on diagonal interval chains in `ℝ × ℝ`.
Failure of this existence claim disproves the requested `AW`, even without associativity.

In degree zero the geometric chain group is free on points. On a pair of points
`AW([x,y]) = [x] ⊗ [y]`: this holds for the one-point manifold by the homotopy-inverse
condition and then in general by naturality for the two point inclusions. For a smooth
interval map `γ`, apply `AW` to the chain `t ↦ (γ(t), γ(t))`. Apply `1 ⊗ ∂` and
`∂ ⊗ 1` to the bidegree `(0,1)` and `(1,0)` components, respectively, to obtain
`left` and `right`. These are finitely supported functions on pairs of real points.
The row sums of `left` and the column sums of `right` vanish because a compact
one-manifold has an even number of boundary points. Their sum is the pair of diagonal
endpoint generators by the chain-map identity. Diffeomorphic reparametrization of the
source interval gives the same geometric generator. Pushforward along smooth maps
`f × f` gives the final identity by naturality. All these identities also hold for a
degenerate interval chain since its boundary is zero in geometric chains.
-/

namespace OMA.S_mo_280636
open scoped ContDiff

abbrev UnitInterval : Set ℝ := Set.Icc 0 1

abbrev Coefficients := (ℝ × ℝ) →₀ ZMod 2

def SmoothOnInterval (f : ℝ → ℝ) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ UnitInterval ⊆ U ∧ ContDiffOn ℝ ∞ f U

/-- A diffeomorphism of the interval and its inverse, represented by functions on the real line.
Their behavior outside the interval does not enter the inverse or smoothness conditions. -/
def IntervalDiffeomorphism (f g : ℝ → ℝ) : Prop :=
  SmoothOnInterval f ∧ SmoothOnInterval g ∧
  Set.MapsTo f UnitInterval UnitInterval ∧ Set.MapsTo g UnitInterval UnitInterval ∧
  Set.LeftInvOn g f UnitInterval ∧ Set.LeftInvOn f g UnitInterval

def pairMap (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (f p.1, f p.2)

noncomputable def diagonalPoint (x : ℝ) : Coefficients := Finsupp.single (x, x) 1

/-- The required boundary data of an Alexander–Whitney map on diagonal interval chains. -/
structure BoundaryData where
  left : (ℝ → ℝ) → Coefficients
  right : (ℝ → ℝ) → Coefficients
  rowSum : ∀ γ, SmoothOnInterval γ → Finsupp.mapDomain Prod.fst (left γ) = 0
  colSum : ∀ γ, SmoothOnInterval γ → Finsupp.mapDomain Prod.snd (right γ) = 0
  boundary : ∀ γ, SmoothOnInterval γ →
    left γ + right γ = diagonalPoint (γ 0) + diagonalPoint (γ 1)
  reparametrize : ∀ γ f g, SmoothOnInterval γ → IntervalDiffeomorphism f g →
    left (γ ∘ f) = left γ ∧ right (γ ∘ f) = right γ
  natural : ∀ γ f, SmoothOnInterval γ → ContDiff ℝ ∞ f →
    left (f ∘ γ) = Finsupp.mapDomain (pairMap f) (left γ) ∧
    right (f ∘ γ) = Finsupp.mapDomain (pairMap f) (right γ)

theorem main : Nonempty BoundaryData := by
  sorry

end OMA.S_mo_280636
