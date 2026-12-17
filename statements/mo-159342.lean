import Mathlib

/-!
# Cubic lattice two-colorings and geometric symmetry
Source: https://mathoverflow.net/questions/159342
Credit: @jaredwilder

READING CHOICES:
- The A by B by C lattice is the Cartesian box product of three finite path graphs.
- Two colors correspond to a subset of vertices of cardinality k1 and its complement of cardinality k2.
- The coloring symmetry group is the automorphism group of this finite rectangular lattice graph, including reflections and dimension-permuting symmetries.
- The exact orbit count in the second question is given by Burnside's formula, one fixed-coloring count per symmetry.
- The stated k1 and k2 satisfy k1 + k2 = A*B*C, including all colorings with exactly those color counts.
- This theorem addresses the second enumerative question in the source; it does not assert a formula for distinct edge-count pairs.
-/

open SimpleGraph
open scoped Pointwise
namespace OMA.S_mo_159342

def grid (A B C : ℕ) : SimpleGraph ((Fin A × Fin B) × Fin C) :=
  (SimpleGraph.pathGraph A □ SimpleGraph.pathGraph B) □ SimpleGraph.pathGraph C

noncomputable instance finiteGridAut (A B C : ℕ) :
    Finite (grid A B C ≃g grid A B C) :=
  Finite.of_injective (fun g : (grid A B C ≃g grid A B C) => g.toEquiv)
    RelIso.toEquiv_injective

noncomputable instance fintypeGridAut (A B C : ℕ) :
    Fintype (grid A B C ≃g grid A B C) := Fintype.ofFinite _

noncomputable instance fintypeColorings (A B C k : ℕ) :
    Fintype (Set.powersetCard ((Fin A × Fin B) × Fin C) k) := Fintype.ofFinite _

noncomputable instance fintypeFixedColoring (A B C k : ℕ)
    (g : grid A B C ≃g grid A B C) :
    Fintype (MulAction.fixedBy (Set.powersetCard ((Fin A × Fin B) × Fin C) k) g) :=
  Fintype.ofFinite _

noncomputable instance fintypeOrbitColoring (A B C k : ℕ) :
    Fintype (Quotient (MulAction.orbitRel (grid A B C ≃g grid A B C)
      (Set.powersetCard ((Fin A × Fin B) × Fin C) k))) := Fintype.ofFinite _

theorem main : ∀ (A B C k1 k2 : ℕ), 0 < A → 0 < B → 0 < C →
    k1 + k2 = A * B * C →
    (∑ g : (grid A B C ≃g grid A B C),
      Fintype.card (MulAction.fixedBy (Set.powersetCard ((Fin A × Fin B) × Fin C) k1) g)) =
    Fintype.card (Quotient (MulAction.orbitRel (grid A B C ≃g grid A B C)
      (Set.powersetCard ((Fin A × Fin B) × Fin C) k1))) *
    Fintype.card (grid A B C ≃g grid A B C) := by
  sorry

end OMA.S_mo_159342
