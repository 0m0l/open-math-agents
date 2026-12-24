import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Centralizers in virtually special groups

Source: Ashot Minasyan, https://mathoverflow.net/questions/191485
Credit: @alan008

We use the equivalent description of fundamental groups of compact special
cube complexes in E. Fioravanti, On automorphisms and splittings of special
groups, Definition 3.1. Such a group embeds as a convex-cocompact subgroup
of a right-angled Artin group acting on the universal cover of its Salvetti
complex. Its 1-skeleton is the standard Cayley graph. Convex subcomplexes
correspond to vertex sets containing every shortest path between their
vertices. Since the defining graph is finite, cocompactness on such a
subcomplex amounts to having finitely many vertex orbits.
-/

namespace OMA.S_mo_191485

variable {n : ℕ}

/-- Adjacent vertices of the defining graph give commuting generators. -/
def relators (Γ : SimpleGraph (Fin n)) : Set (FreeGroup (Fin n)) :=
  {w | ∃ i j, Γ.Adj i j ∧
    w = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹}

abbrev Artin (Γ : SimpleGraph (Fin n)) := PresentedGroup (relators Γ)

def standardGraph (Γ : SimpleGraph (Fin n)) : SimpleGraph (Artin Γ) :=
  SimpleGraph.mulCayley (Set.range (PresentedGroup.of (rels := relators Γ)))

/-- The image acts by left multiplication on a nonempty convex vertex set.
The finite set F meets every orbit in that set. -/
def ConvexCocompact {H : Type*} [Group H] (Γ : SimpleGraph (Fin n))
    (φ : H →* Artin Γ) : Prop :=
  ∃ C : Set (Artin Γ), C.Nonempty ∧
    (∀ x ∈ C, ∀ y ∈ C, ∀ z,
      (standardGraph Γ).dist x z + (standardGraph Γ).dist z y =
        (standardGraph Γ).dist x y → z ∈ C) ∧
    (∀ h : H, ∀ x ∈ C, φ h * x ∈ C) ∧
    ∃ F : Set (Artin Γ), F.Finite ∧ F ⊆ C ∧
      ∀ x ∈ C, ∃ y ∈ F, ∃ h : H, φ h * y = x

def VirtuallyCompactSpecial (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧
    ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)) (φ : H →* Artin Γ),
      Function.Injective φ ∧ ConvexCocompact Γ φ

theorem main :
    ∀ (G : Type*) [Group G], VirtuallyCompactSpecial G →
      ∀ g : G, VirtuallyCompactSpecial ↥(Subgroup.centralizer ({g} : Set G)) := by
  sorry

end OMA.S_mo_191485
