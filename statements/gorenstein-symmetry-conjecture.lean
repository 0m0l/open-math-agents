import Mathlib

/-!
# Gorenstein Symmetry Conjecture

Source: https://doi.org/10.1016/0001-8708%2891%2990037-8
Credit: @SkylerIreland

Let `R` be a commutative Artinian ring and let `A` be an associative unital `R`-algebra that is
finitely generated as an `R`-module. Then `id_A(_A A) < ∞ ⟺ id_{A^op}(A_A) < ∞`. Here `A^op` is
the opposite algebra, `_A A` and `A_A` are the left and right regular modules, and `id` denotes
injective dimension. The right regular module is regarded as a left `A^op`-module.

The injective dimension is `CategoryTheory.injectiveDimension` in the category of left modules,
with values in `WithBot ℕ∞`; it is finite when it is below `⊤`. `A` is a left `Aᵐᵒᵖ`-module by
`op a • b = b * a`.
-/

namespace OMA.S_gorenstein_symmetry_conjecture

open CategoryTheory

theorem main : ∀ (R : Type) [CommRing R] [IsArtinianRing R] (A : Type) [Ring A] [Algebra R A],
    Module.Finite R A →
      (injectiveDimension (ModuleCat.of A A) < ⊤ ↔
        injectiveDimension (ModuleCat.of Aᵐᵒᵖ A) < ⊤) := by
  sorry

end OMA.S_gorenstein_symmetry_conjecture
