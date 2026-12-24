import Mathlib

/-!
# Uncountability of `Ext¹_ℤ(ℚ, ℤ)` and non-finite generation of `ℚ`

Source: https://mathoverflow.net/questions/306693 (comments [2] and [0] on the question:
comment [2] observes that if `H_2(G; ℤ) = ℚ`, then the universal coefficient sequence gives a
copy of `Ext¹_ℤ(ℚ, ℤ)` inside `H³(G; ℤ)`, making `H³(G; ℤ)` uncountable and therefore not
finitely generated; comment [0] notes that for a finitely presented group `H_2(G; ℤ)` is a
finitely generated `ℤ`-module, so `H_2(G; ℤ) ≠ ℚ`).

Conventions mapped to Mathlib:
- `Ext¹_ℤ(ℚ, ℤ)` is `CategoryTheory.Abelian.Ext (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ ℤ) 1`
  (using `ModuleCat.{0} ℤ` and its `HasExt.{0}` instance).
- We prove:
  1. `Ext¹_ℤ(ℚ, ℤ)` is uncountable (`¬ Countable`).
  2. Consequently, any abelian group `A` admitting an injective additive group homomorphism
     `Ext¹_ℤ(ℚ, ℤ) →+ A` is uncountable and not finitely generated (`¬ AddGroup.FG A`).
  3. `ℚ` is not a finitely generated abelian group (`¬ AddGroup.FG ℚ`).
- Not stated: group homology `H_2(G; ℤ)`, group cohomology `H³(G; ℤ)`, the universal coefficient
  theorem embedding `Ext¹_ℤ(H_2(G; ℤ), ℤ) ↪ H³(G; ℤ)`, or finite generation of `H_2(G; ℤ)` for
  finitely presented groups.

Credit: @yhay81
-/

namespace OMA.S_mo_306693

/-- Uncountability of `Ext¹_ℤ(ℚ, ℤ)`, propagation to any abelian group into which it injects,
and non-finite generation of `ℚ` as an abelian group (mo-306693 comments [2] and [0]). -/
theorem main :
    ¬ Countable (CategoryTheory.Abelian.Ext (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ ℤ) 1) ∧
    (∀ (A : Type) [AddCommGroup A]
      (ι : CategoryTheory.Abelian.Ext (ModuleCat.of ℤ ℚ) (ModuleCat.of ℤ ℤ) 1 →+ A),
      Function.Injective ι → ¬ Countable A ∧ ¬ AddGroup.FG A) ∧
    ¬ AddGroup.FG ℚ := by
  sorry

end OMA.S_mo_306693
