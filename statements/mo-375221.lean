import Mathlib
open Filter Topology Set
open scoped ContDiff
/-!
We use the smooth embedded convention of Mather, Notes on Topological
Stability, §§2–7. The ambient spaces are arbitrary finite dimensional
real vector spaces. The underlying subsets are unions of strata.
All maps on open tubes are represented by functions with unrestricted
values off their domains. For a stratified map, compatibility means
intertwining the two projections. The source must itself carry control
data, so the radius identity applies also across different target strata.
-/
namespace OMA.S_mo_375221
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {I J : Type}

/-- Ambient coordinates flatten the stratum to L and identify its tangent. -/
def Regular (s : Set E) (T : E → Set E) : Prop :=
  ∀ p ∈ s, ∃ (L : Submodule ℝ E) (g h : E → E),
    ContDiffAt ℝ ∞ g p ∧ ContDiffAt ℝ ∞ h 0 ∧ g p = 0 ∧
    (∀ᶠ q in 𝓝 p, h (g q) = q ∧ (q ∈ s ↔ g q ∈ L)) ∧
    (∀ᶠ v in 𝓝 0, g (h v) = v) ∧ T p = fderiv ℝ h 0 '' (L : Set E)

/-- Whitney (b) by relative distance of secants to tangents. -/
def WhitneyB (s t : Set E) (T : E → Set E) : Prop :=
  ∀ p ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ z : E × E in 𝓝 (p,p),
    z.1 ∈ s → z.2 ∈ t → ∃ v ∈ T z.2, ‖z.2 - z.1 - v‖ ≤ ε * ‖z.2 - z.1‖

structure Strat (E I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  s : I → Set E
  T : I → E → Set E
  inhabited : ∀ i, (s i).Nonempty
  separate : ∀ i j p, p ∈ s i → p ∈ s j → i = j
  finiteNear : ∀ p ∈ ⋃ i, s i, ∃ u ∈ 𝓝 p, {i | (u ∩ s i).Nonempty}.Finite
  regular : ∀ i, Regular (s i) (T i)
  dimension : ∀ i, ∀ p ∈ s i, ∀ q ∈ s i,
    Module.finrank ℝ (Submodule.span ℝ (T i p)) = Module.finrank ℝ (Submodule.span ℝ (T i q))
  frontier : ∀ i j, (s i ∩ closure (s j)).Nonempty → s i ⊆ closure (s j)
  whitney : ∀ i j, i ≠ j → s i ⊆ closure (s j) → WhitneyB (s i) (s j) (T j)

/-- Smooth tubular germs in Morse-Bott form. A smooth retraction with a
nonnegative squared radius nondegenerate normal to the section gives
the local tube coordinates by the Morse lemma with parameters. -/
structure Tube (s : Set E) (T : E → Set E) where
  u : Set E
  proj : E → E
  r : E → ℝ
  op : IsOpen u
  contains : s ⊆ u
  into : MapsTo proj u s
  fixes : EqOn proj id s
  smooth : ∀ p ∈ u, ContDiffAt ℝ ∞ proj p ∧ ContDiffAt ℝ ∞ r p
  radius : ∀ p ∈ u, 0 ≤ r p ∧ (r p = 0 ↔ p ∈ s)
  critical : ∀ p ∈ s, fderiv ℝ r p = 0
  normal : ∀ p ∈ s, ∀ v ∉ T p, 0 < fderiv ℝ (fun q => fderiv ℝ r q v) p v

structure Control (X : Strat E I) where
  tube : ∀ i, Tube (X.s i) (X.T i)
  commute : ∀ i j, i ≠ j → X.s i ⊆ closure (X.s j) →
    ∀ p ∈ (tube i).u ∩ (tube j).u, (tube j).proj p ∈ (tube i).u →
      (tube i).proj ((tube j).proj p) = (tube i).proj p ∧
      (tube i).r ((tube j).proj p) = (tube i).r p

/-- The ambient smooth representative restricts to submersions of strata.
Compactness of inverse images is required separately over each target stratum. -/
structure Morph (X : Strat E I) (Y : Strat F J) (f : E → F) (a : I → J) : Prop where
  smooth : ∀ i, ∀ p ∈ X.s i, ContDiffAt ℝ ∞ f p
  maps : ∀ i, MapsTo f (X.s i) (Y.s (a i))
  sub : ∀ i, ∀ p ∈ X.s i, ∀ w ∈ Y.T (a i) (f p),
    ∃ v ∈ X.T i p, fderiv ℝ f p v = w
  proper : ∀ j, ∀ K ⊆ Y.s j, IsCompact K → IsCompact {p | (∃ i, p ∈ X.s i) ∧ f p ∈ K}

def Compatible {X : Strat E I} {Y : Strat F J} (f : E → F) (a : I → J)
    (A : Control X) (B : Control Y) : Prop :=
  ∀ i, ∀ p ∈ (A.tube i).u, (∃ k, p ∈ X.s k) → f p ∈ (B.tube (a i)).u →
    f ((A.tube i).proj p) = (B.tube (a i)).proj (f p)

theorem main : ∀ (E F I J : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (X : Strat E I) (Y : Strat F J) (f : E → F) (a : I → J),
    Morph X Y f a → ∀ B : Control Y, ∃ A : Control X, Compatible f a A B := by sorry
end OMA.S_mo_375221
