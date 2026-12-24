import Mathlib

/-!
# Geometric versus marked Dirichlet convergence

Source: https://mathoverflow.net/questions/455953
Credit: @samuelkahessay

The question asks for generalizations. Here the family is **all**
subgroups of a fixed metrically proper discrete isometry group G, with a
free basepoint. There is no bound on the index, no cocompactness or
finite generation assumption, and no dimension restriction. The result
includes subgroups of any fixed discrete hyperbolic group of isometries
with regular basepoint. It does not assume a statement about arbitrary
sequences of lattices lying in no common discrete ambient group.

Compare the marked version of polyhedral convergence (Dirichlet
regions and face pairings, as in C. Series, Rend. Istit. Mat. Univ.
Trieste 37, Def. 3.44). Use closed ball truncations and exact agreement
there, a natural local topology in this discrete setting. Only finitely
many configurations can occur on a bounded ball. A strict side means a
tie with precisely one other orbit site. In branching spaces one can
instead retain every contact pairing, even one at a multiple tie.

The sharper assertion is quantitative. At radius R the list of pairing
elements alone recovers all group membership up to displacement 2R,
which in turn determines both that list and the whole truncated cell.
With strict sides we use the indicated nonbranching property, satisfied
for example by Euclidean and real hyperbolic space. With all contacts
only existence of midpoints is needed. Both the topology and Borel
questions are answered for these families.
-/

namespace OMA.S_mo_455953

open Set TopologicalSpace
noncomputable section
universe u v

variable {G : Type u} [Group G] {X : Type v} [MetricSpace X]
  [MulAction G X] [IsIsometricSMul G X]

/-- At a midpoint, the only point in the closed half-radius ball at
maximal distance from one endpoint is the other endpoint. -/
def Sharp (X : Type v) [MetricSpace X] : Prop :=
  ∀ x y m z : X, dist m x = dist x y / 2 → dist m y = dist x y / 2 →
    dist m z ≤ dist x y / 2 → dist x z = dist x y → z = y

def moves (o : X) (R : ℝ) : Set G := {g | dist o (g • o) ≤ 2 * R}

def region (o : X) (R : ℝ) (H : Subgroup G) : Set X :=
  {x | dist x o ≤ R ∧ ∀ g ∈ H, dist x o ≤ dist x (g • o)}

/-- With strict set to true, a pairing must have a witness on the
bisector nearer to these two sites than to any third site. -/
def pairings (strict : Bool) (o : X) (R : ℝ) (H : Subgroup G) : Set G :=
  {g | g ∈ H ∧ g ≠ 1 ∧ ∃ x ∈ region o R H, dist x (g • o) = dist x o ∧
    (strict = true → ∀ h ∈ H, h ≠ 1 → h ≠ g → dist x o < dist x (h • o))}

def agree (s : Set G) (H K : Subgroup G) : Prop :=
  ∀ g ∈ s, (g ∈ H ↔ g ∈ K)

/-- Chabauty topology for a discrete ambient group. Compact tests are
finite and individual membership and nonmembership are open. -/
abbrev geometric (G : Type u) [Group G] : TopologicalSpace (Subgroup G) :=
  generateFrom {U | ∃ (H : Subgroup G) (s : Set G), s.Finite ∧ U = {K | agree s H K}}

/-- Agreement of the marked polyhedra on bounded balls. -/
abbrev polyhedral (strict : Bool) (o : X) : TopologicalSpace (Subgroup G) :=
  generateFrom {U | ∃ (H : Subgroup G) (R : ℝ), U = {K |
    region o R H = region o R K ∧ pairings strict o R H = pairings strict o R K}}

theorem main :
    ∀ (G : Type u) [Group G] (X : Type v) [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (o : X)
    (proper : ∀ R : ℝ, (moves (G := G) o R).Finite)
    (free : Function.Injective (fun g : G => g • o))
    (mid : ∀ x y : X, ∃ m, dist m x = dist x y / 2 ∧ dist m y = dist x y / 2)
    (strict : Bool) (sharp : strict = true → Sharp X),
    (∀ (R : ℝ) (H K : Subgroup G),
      (agree (moves o R) H K ↔ pairings strict o R H = pairings strict o R K) ∧
      (agree (moves o R) H K → region o R H = region o R K)) ∧
    geometric G = polyhedral strict o ∧
    @borel (Subgroup G) (geometric G) = @borel (Subgroup G) (polyhedral strict o) := by
  sorry

end
end OMA.S_mo_455953

