import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Index

/-!
# Largest central quotient of a primitive linear group of restricted order

[MathOverflow question 469940](https://mathoverflow.net/questions/469940) by Irwin.
Credit @deepqntm.

This is the maximum question for finite primitive subgroups of GL(8, ℂ) of order
2^a 3^b 5^c. The proposed value, 2^6 · 51840, comes from the extraspecial
case of the [Huffman–Wales classification](https://doi.org/10.1215/ijm/1256049793).
It is the order of the projective normalizer of the extraspecial group of minus type
in its faithful irreducible representation of degree eight.
-/

namespace OMA.S_mo_469940

abbrev V := Fin 8 → ℂ

/-- The subgroup acts irreducibly and preserves no nontrivial direct sum decomposition
into nonzero subspaces whose summands it permutes. -/
def IsPrimitive (G : Subgroup (V ≃ₗ[ℂ] V)) : Prop :=
  (∀ W : Submodule ℂ V,
    (∀ g : G, W.map g.val.toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤) ∧
  ∀ r : ℕ, 1 < r → ¬ ∃ W : Fin r → Submodule ℂ V,
    (∀ i, W i ≠ ⊥) ∧ DirectSum.IsInternal W ∧
      ∀ (g : G) (i : Fin r), ∃ j : Fin r, (W i).map g.val.toLinearMap = W j

theorem main :
    IsGreatest
      {m : ℕ | ∃ G : Subgroup (V ≃ₗ[ℂ] V), Finite G ∧ IsPrimitive G ∧
        (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) ∧
          (Subgroup.center G).index = m}
      3317760 := by
  sorry

end OMA.S_mo_469940
