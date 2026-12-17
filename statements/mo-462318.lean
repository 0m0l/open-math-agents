import Mathlib

/-!
# Stable homeomorphism theorem for bi-Lipschitz mappings of spheres

Source: MathOverflow question 462318, https://mathoverflow.net/questions/462318

The stable homeomorphism theorem says that every orientation preserving homeomorphism of `ℝⁿ`
(equivalently of `Sⁿ`) is a finite composition `f = f₁ ∘ ⋯ ∘ f_k` of homeomorphisms `f_i` each of
which is the identity on some nonempty open set. Sullivan announced a bi-Lipschitz version, and
Tukia and Väisälä proved a locally bi-Lipschitz version for `ℝⁿ` assuming one step of Sullivan's
theory. The question asks: is it true that every orientation preserving bi-Lipschitz homeomorphism
`f : Sⁿ → Sⁿ` can be written as `f = f₁ ∘ ⋯ ∘ f_k` where each `f_i : Sⁿ → Sⁿ` is a bi-Lipschitz
homeomorphism that is the identity on some nonempty open set? `main` states that the answer is
yes.

Formalization. `Sⁿ` is the unit sphere `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin (n + 1))`
with the restricted (chordal) metric; it is bi-Lipschitz equivalent to the geodesic metric, so the
class of bi-Lipschitz maps is the same. Maps are permutations `Equiv.Perm (Sph n)`, composition is
the group product, and a finite composition is the product of a list. A permutation is
bi-Lipschitz if it and its inverse are Lipschitz with a common constant (hence it is a
homeomorphism). Orientation preservation is expressed without a degree theory: by the stable
homeomorphism theorem (Kirby for `n ≥ 5`, Quinn for `n = 4`, Moise and classical results for
`n ≤ 3`), a homeomorphism of `Sⁿ` is orientation preserving if and only if it is a finite
composition of homeomorphisms each fixing a nonempty open set pointwise. Hence the hypothesis
`TopStable f` below is exactly orientation preservation for homeomorphisms of `Sⁿ`, and `main`
asks that every bi-Lipschitz `f` with this property is a finite composition of bi-Lipschitz maps
each fixing a nonempty open set pointwise. For `n = 0` the statement is trivially true and
harmless.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_462318

abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

def FixesOpen {X : Type} [TopologicalSpace X] (g : Equiv.Perm X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, g x = x

def IsHomeo {X : Type} [TopologicalSpace X] (g : Equiv.Perm X) : Prop :=
  Continuous g ∧ Continuous g.symm

def IsBiLipschitz {X : Type} [PseudoMetricSpace X] (g : Equiv.Perm X) : Prop :=
  ∃ K : NNReal, LipschitzWith K g ∧ LipschitzWith K g.symm

def TopStable {X : Type} [TopologicalSpace X] (f : Equiv.Perm X) : Prop :=
  ∃ l : List (Equiv.Perm X), (∀ g ∈ l, IsHomeo g ∧ FixesOpen g) ∧ l.prod = f

def LipStable {X : Type} [PseudoMetricSpace X] (f : Equiv.Perm X) : Prop :=
  ∃ l : List (Equiv.Perm X), (∀ g ∈ l, IsBiLipschitz g ∧ FixesOpen g) ∧ l.prod = f

theorem main :
    ∀ (n : ℕ) (f : Equiv.Perm (Sph n)), IsBiLipschitz f → TopStable f → LipStable f := by
  sorry

end OMA.S_mo_462318
