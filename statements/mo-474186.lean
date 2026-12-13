import Mathlib

/-!
# Semisimplicity of induced representation of an irreducible representation

Source: https://mathoverflow.net/questions/474186
Credit: @Andyi955

Let `k` be a field of characteristic `0`, `G` a profinite group (a compact,
totally disconnected topological group), and `H` an open subgroup of `G` (not
necessarily normal). Given a finite-dimensional irreducible `k`-representation
`ρ` of `H` on `V`, this statement asserts that the induced `G`-representation
`Representation.ind H.toSubgroup.subtype ρ` is semisimple.

The representation is formalized algebraically via Mathlib's `Representation`,
`Representation.ind`, `Representation.IsIrreducible`, and
`Representation.IsSemisimpleRepresentation`. Since `G` is compact and `H` is
open, `H` has finite index in `G`, so induction and coinduction coincide.
-/

namespace OMA.S_mo_474186

universe u v w

theorem main :
    ∀ (k : Type u) (G : Type v) (V : Type w)
      [Field k] [CharZero k]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [TotallyDisconnectedSpace G]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (H : OpenSubgroup G) (ρ : Representation k H V)
      [ρ.IsIrreducible],
      (ρ.ind H.toSubgroup.subtype).IsSemisimpleRepresentation := by
  sorry

end OMA.S_mo_474186
