import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PresentedGroup

/-!
# Partial conjugations of a graph product of cyclic groups

Source https://mathoverflow.net/questions/514849
Credit @deepqntm

The graph product uses one generator per vertex, a commutator relation for each
edge, and a power relation at each finite-order vertex. Order zero encodes an
infinite cyclic vertex group, so the all-zero order function gives the right-angled
Artin group. The components outside a vertex's closed star are computed in the
induced graph. The corresponding automorphism conjugates the generators in the
component by that vertex and fixes all other generators. Its action on these
generators specifies it uniquely.

Both pure symmetric automorphism groups are represented by the images of the free
group on the partial-conjugation indices. The conjecture says that the kernel of the
map to the cyclic graph product's automorphisms is the normal closure of the
relations from the Artin group together with the specified powers. This gives
the proposed presentation using the same generators on both sides.
-/

namespace OMA.S_mo_514849

universe u

def graphRelations {V : Type u} (G : SimpleGraph V) (order : V → ℕ) :
    Set (FreeGroup V) :=
  {w | (∃ v a, G.Adj v a ∧
      w = FreeGroup.of v * FreeGroup.of a * (FreeGroup.of v)⁻¹ * (FreeGroup.of a)⁻¹) ∨
    ∃ v, 0 < order v ∧ w = (FreeGroup.of v) ^ order v}

abbrev GraphProduct {V : Type u} (G : SimpleGraph V) (order : V → ℕ) :=
  PresentedGroup (graphRelations G order)

def outsideStar {V : Type u} (G : SimpleGraph V) (v : V) : Set V :=
  {a | a ≠ v ∧ ¬ G.Adj v a}

abbrev PartialIndex {V : Type u} (G : SimpleGraph V) :=
  (v : V) × (G.induce (outsideStar G v)).ConnectedComponent

def graphGenerator {V : Type u} (G : SimpleGraph V) (order : V → ℕ) (v : V) :
    GraphProduct G order :=
  PresentedGroup.of v

open scoped Classical in
def IsPartialConjugation {V : Type u} (G : SimpleGraph V) (order : V → ℕ)
    (p : PartialIndex G) (f : MulAut (GraphProduct G order)) : Prop :=
  ∀ a : V,
    let g := graphGenerator G order
    f (g a) = if a ∈ Subtype.val '' p.2.supp then g p.1 * g a * (g p.1)⁻¹ else g a

theorem main :
    ∀ (V : Type u) (G : SimpleGraph V) (order : V → ℕ),
      ∃ (artin : PartialIndex G → MulAut (GraphProduct G (fun _ ↦ 0)))
        (cyclic : PartialIndex G → MulAut (GraphProduct G order)),
        (∀ p, IsPartialConjugation G (fun _ ↦ 0) p (artin p)) ∧
        (∀ p, IsPartialConjugation G order p (cyclic p)) ∧
        (FreeGroup.lift cyclic).ker = Subgroup.normalClosure
          ((↑(FreeGroup.lift artin).ker : Set (FreeGroup (PartialIndex G))) ∪
            {w | ∃ p : PartialIndex G, 0 < order p.1 ∧ w = (FreeGroup.of p) ^ order p.1}) := by
  sorry

end OMA.S_mo_514849
