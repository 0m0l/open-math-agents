import Mathlib

/-!
# Panel structure on epi F**

Source: https://math.stackexchange.com/questions/89895/panel-structure-on-epi-f
Credit: @Cameron-Lyons

Nick Alger asks for conditions giving a generic simplicial panel structure in
infinite dimensions. The question and its edit leave the class, the meaning
of rarity and the separation condition for the vertices open. This is a
positive formulation with the following explicit choices.

* Work on any separable infinite-dimensional real Hilbert space. Use squared
  norm plus a bounded continuous perturbation weakly continuous on each
  bounded ball. The finite-coordinate criterion below is equivalent on balls
  by weak compactness in one direction and uniform approximation by
  composition with finite-dimensional orthogonal projections in the other.
* Generic means on a dense Gδ in the uniform metric on perturbations.
* Take epi F** in the source's closed convex hull formulation. The panels are
  its lower supporting sections, projected to the domain. Require coverage of
  the entire epigraph by the vertical rays over them and a nonsingleton panel.
* Require a compact set of original contacts generating each panel, with
  affine functions uniformly dense on that set. This is the simplex
  criterion by uniqueness of representing probabilities. Two probabilities
  on the contacts with the same barycenter agree on affine functions, hence
  on every continuous function. Conversely, a failure of density separates
  off a nonzero signed measure with equal positive and negative masses and
  equal first moments. For a finite set this is ordinary affine independence.
-/

noncomputable section
namespace OMA.S_mse_89895

open scoped RealInnerProductSpace BoundedContinuousFunction

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def OnBalls (u : H →ᵇ ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ s : Finset H,
    ∀ x y : H, ‖x‖ ≤ R → ‖y‖ ≤ R →
      (∀ v ∈ s, ⟪v, x⟫ = ⟪v, y⟫) → |u x - u y| < ε

abbrev Perturbation (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  {u : H →ᵇ ℝ // OnBalls u}

def potential (u : Perturbation H) (x : H) : ℝ := ‖x‖ ^ 2 + u.val x

def epiHull (F : H → ℝ) : Set (H × ℝ) :=
  closedConvexHull ℝ {z | F z.1 ≤ z.2}

def minorant (F : H → ℝ) (p : H) (b : ℝ) : Prop :=
  ∀ x, ⟪p, x⟫ + b ≤ F x

def contacts (F : H → ℝ) (p : H) (b : ℝ) : Set H :=
  {x | F x = ⟪p, x⟫ + b}

def panel (F : H → ℝ) (p : H) (b : ℝ) : Set H :=
  {x | (x, ⟪p, x⟫ + b) ∈ epiHull F}

def simplexVertices (K : Set H) : Prop :=
  IsCompact K ∧ ∀ g : C(↥K, ℝ), ∀ ε : ℝ, 0 < ε →
    ∃ v : H, ∃ c : ℝ, ∀ x : K, |g x - (⟪v, (x : H)⟫ + c)| < ε

def hasPanels (F : H → ℝ) : Prop :=
  (∀ z ∈ epiHull F, ∃ (p : H) (b : ℝ), minorant F p b ∧
    z.1 ∈ panel F p b ∧ ⟪p, z.1⟫ + b ≤ z.2) ∧
  (∀ (p : H) (b : ℝ), minorant F p b →
    IsCompact (panel F p b) ∧ panel F p b = closedConvexHull ℝ (contacts F p b) ∧
      simplexVertices (contacts F p b)) ∧
  ∃ (p : H) (b : ℝ), minorant F p b ∧ (contacts F p b).Nontrivial

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℝ H →
      ∃ G : Set (Perturbation H), IsGδ G ∧ Dense G ∧ ∀ u ∈ G, hasPanels (potential u) := by
  sorry

end OMA.S_mse_89895
