import Mathlib

/-!
# Existence of a binary q-analog of the Fano plane

Source: http://subspacecodes.uni-bayreuth.de/table/2/7/4/3/
Reference: https://arxiv.org/abs/1708.06224, section 2
Credit: @TheBeems
-/

namespace OMA.S_binary_q_fano_plane

abbrev Ambient := Fin 7 → ZMod 2

/-- A binary Steiner system S₂(2, 3, 7) covers each two-dimensional subspace
by exactly one of its three-dimensional subspaces. -/
theorem main :
    ∃ blocks : Set (Submodule (ZMod 2) Ambient),
      (∀ P ∈ blocks, Module.finrank (ZMod 2) P = 3) ∧
      ∀ L : Submodule (ZMod 2) Ambient, Module.finrank (ZMod 2) L = 2 →
        ∃! P : Submodule (ZMod 2) Ambient, P ∈ blocks ∧ L ≤ P := by
  sorry

end OMA.S_binary_q_fano_plane
