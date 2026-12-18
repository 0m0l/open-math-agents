import Mathlib

/-!
# Power series expansions and limits of knot invariants
Source https://mathoverflow.net/questions/471676

For the application, `K` is the countable set of knot types, and `R n`
is the span of complete resolutions of knots with `n+1` double points.
Resolving a double point first gives the descending filtration. The
constant invariant has type zero. The finite-difference product rule
gives type at most `m+n` for the product of types at most `m` and `n`:
each term of the iterated product rule assigns every difference to one
of the two factors, so with `m+n+1` differences one factor vanishes.

The map to the filtration completion is written in its quotient
coordinates. Its values satisfy the inverse-limit compatibility
conditions. For condition (1), a linear functional on the completion
extends algebraically to the product of quotient spaces. Equivalently,
using the completed chord-diagram coordinates in the source, it is a
linear functional on a product of homogeneous pieces, viewed as formal
sums. The series in condition (2) uses ordinary ordered partial sums.
Røgen's "On Density of the Vassiliev Invariants"
(https://doi.org/10.1142/S0218216599000158) gives the equivalence
between point separation and the pointwise approximation in (4).
-/

namespace OMA.S_mo_471676

open Filter
open scoped BigOperators Topology

abbrev KnotSpace (K : Type) := K →₀ ℝ

noncomputable def linearize {K : Type} :
    (K → ℝ) →ₗ[ℝ] (KnotSpace K →ₗ[ℝ] ℝ) :=
  Finsupp.bilinearCombination ℝ ℝ

abbrev Filtration (K : Type) := ℕ → Submodule ℝ (KnotSpace K)

/-- Invariants of type at most `n` annihilate the full resolutions at level `n+1`. -/
noncomputable def ofType {K : Type} (R : Filtration K) (n : ℕ) :
    Submodule ℝ (K → ℝ) :=
  (R n).dualAnnihilator.comap linearize

abbrev QuotientCoordinates {K : Type} (R : Filtration K) :=
  ∀ n, KnotSpace K ⧸ R n

noncomputable def completionMap {K : Type} (R : Filtration K) :
    KnotSpace K →ₗ[ℝ] QuotientCoordinates R :=
  LinearMap.pi fun n => (R n).mkQ

def SeparatesKnots {K : Type} (R : Filtration K) : Prop :=
  ∀ x y : K, x ≠ y → ∃ (n : ℕ) (f : K → ℝ), f ∈ ofType R n ∧ f x ≠ f y

def Factorization {K : Type} (R : Filtration K) : Prop :=
  ∀ f : K → ℝ, ∃ g : QuotientCoordinates R →ₗ[ℝ] ℝ,
    g.comp (completionMap R) = linearize f

def SeriesExpansion {K : Type} (R : Filtration K) : Prop :=
  ∀ f : K → ℝ, ∃ u : ℕ → K → ℝ,
    (∀ n, u n ∈ ofType R n) ∧
    ∀ x, Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), u i x) atTop (𝓝 (f x))

def GradedLimit {K : Type} (R : Filtration K) : Prop :=
  ∀ f : K → ℝ, ∃ u : ℕ → K → ℝ,
    (∀ n, u n ∈ ofType R n) ∧
    ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))

def FiniteTypeLimit {K : Type} (R : Filtration K) : Prop :=
  ∀ f : K → ℝ, ∃ u : ℕ → K → ℝ,
    (∀ j, ∃ n, u j ∈ ofType R n) ∧
    ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))

/-- The linear form of the Vassiliev conjecture, point separation, and
all four conditions in the question are equivalent. -/
theorem main :
  ∀ (K : Type) (e : ℕ → K), Function.Surjective e →
    ∀ R : Filtration K, Antitone R →
    (1 : K → ℝ) ∈ ofType R 0 →
    (∀ {m n : ℕ} {f g : K → ℝ},
      f ∈ ofType R m → g ∈ ofType R n → f * g ∈ ofType R (m + n)) →
    (Function.Injective (completionMap R) ↔ SeparatesKnots R) ∧
    (Function.Injective (completionMap R) ↔ Factorization R) ∧
    (Function.Injective (completionMap R) ↔ SeriesExpansion R) ∧
    (Function.Injective (completionMap R) ↔ GradedLimit R) ∧
    (Function.Injective (completionMap R) ↔ FiniteTypeLimit R) := by sorry

end OMA.S_mo_471676
