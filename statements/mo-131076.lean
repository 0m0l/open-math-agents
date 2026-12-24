import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity

/-!
# The exact variation of regular-fiber genus
Source: https://mathoverflow.net/questions/131076/complex-morse-function-on-a-four-manifold
Credit: @Cameron-Lyons

Use a complex surface (real dimension four, as in the question's
Stein motivation). For noncompact orientable surfaces take the
supremum over compact subsurfaces, allowing infinity, and add over
components. Write the genus by its integer lower bounds.

An intrinsic test for genus at least k uses k disjoint drawings of
K₅, with independent edges disjoint in each drawing. The open sets
below are corridors for the edges. See the proof header for the
surface-topology dictionary and an explicit complex curve supplying
the levels in the construction.

The thresholds are open at every regular value, even if critical
values accumulate there. On a connected set of regular values the
genus is constant exactly when all thresholds are also relatively
closed. Conversely *every* lower semicontinuous profile occurs with
connected fibers and no critical points. The realizing map is the
first projection restricted to a specified connected open domain
in a product of complex curves. We also extend profiles from any
relative set of regular values and find points over any prescribed
sequence escaping a compact exhaustion. See the proof header for
the blow-up application, where the critical values can be dense.
-/

namespace OMA.S_mo_131076

open Filter Function Set Metric Topology Manifold
open scoped Classical Topology Manifold ContDiff unitInterval

noncomputable section

variable {X : Type} [TopologicalSpace X]

abbrev Vertex := Fin 5

/-- The same edge in either direction may use the same corridor.
The diagonal pairs simply record the vertices. -/
def genusGE (S : Set X) (k : ℕ) : Prop :=
  ∃ (v : Fin k → Vertex → X) (W : Fin k → Vertex → Vertex → Set X),
    (∀ i a b, IsOpen (W i a b)) ∧
    (∀ i a b j c d, i ≠ j ∨ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) →
      Disjoint (W i a b) (W j c d)) ∧
    ∀ i a b, JoinedIn (W i a b ∩ S) (v i a) (v i b)

def fiber (p : X → ℂ) (t : ℂ) := {x | p x = t}

def regular (p : X → ℂ) [ChartedSpace (ℂ × ℂ) X] (t : ℂ) : Prop :=
  ∀ x ∈ fiber p t, IsSubmersionAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ω p x

/-- Nested connected open subsurfaces of genus 0, 1, 2, ... . -/
def levels (V : ℕ → Set X) : Prop :=
  Monotone V ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, IsPathConnected (V n)) ∧
    ∀ n k, genusGE (V n) k ↔ k ≤ n

/-- U n is the desired locus of genus at least n. -/
def domain (U : ℕ → Set ℂ) (V : ℕ → Set X) : Set (ℂ × X) :=
  ⋃ n, U n ×ˢ V n

theorem main :
    (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M] (p : M → ℂ),
      (∀ t, regular p t → ∀ k, genusGE (fiber p t) k →
        ∀ᶠ z in 𝓝 t, genusGE (fiber p z) k) ∧
      ∀ A : Set ℂ, IsPreconnected A → (∀ t ∈ A, regular p t) →
        ((∀ s ∈ A, ∀ t ∈ A, ∀ k, genusGE (fiber p s) k ↔ genusGE (fiber p t) k) ↔
          ∀ k, IsClosed {t : A | genusGE (fiber p t.1) k})) ∧
    (∀ (A : Set ℂ) (D : ℕ → Set A), Antitone D → D 0 = univ → (∀ n, IsOpen (D n)) →
      ∃ U : ℕ → Set ℂ, Antitone U ∧ U 0 = univ ∧ (∀ n, IsOpen (U n)) ∧
        ∀ k, Subtype.val ⁻¹' U k = D k) ∧
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
      (V : ℕ → Set Y), levels V →
      ∀ U : ℕ → Set ℂ, Antitone U → U 0 = univ → (∀ n, IsOpen (U n)) →
        IsOpen (domain U V) ∧ IsPathConnected (domain U V) ∧
        (∀ x ∈ domain U V, IsSubmersionAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
          (Prod.fst : ℂ × Y → ℂ) x) ∧
        (∀ (b : ℕ → ℂ) (K : ℕ → Set (ℂ × Y)), (∀ n, IsCompact (K n)) →
          (∀ n, K n ⊆ domain U V) →
          ∃ x : ℕ → ℂ × Y, ∀ n, x n ∈ domain U V ∧ (x n).1 = b n ∧ x n ∉ K n) ∧
        ∀ t : ℂ, IsPathConnected (domain U V ∩ fiber Prod.fst t) ∧
          ∀ k, genusGE (domain U V ∩ fiber Prod.fst t) k ↔ t ∈ U k := by
  sorry

end

end OMA.S_mo_131076
