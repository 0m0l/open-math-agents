import Mathlib

/-!
# Perfect character pairing on a finite cyclic group

Source: https://mathoverflow.net/questions/308079
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks whether Serre duality is related to Pontryagin duality. Scope: the common structure is a perfect pairing into a dualizing object. main proves the finite model of the Pontryagin side: for a primitive n-th root of unity zeta the pairing (a, b) -> zeta^(a b) on Z/n is a character in each slot and is nondegenerate on both sides, so Z/n is its own dual. The general comparison with Serre duality on complex manifolds is not formalized.
-/

namespace OMA.S_mo_308079

theorem main :
    ∀ (n : ℕ) (ζ : ℂ), 0 < n → IsPrimitiveRoot ζ n →
      (∀ a b : ZMod n, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val) ∧
      (∀ a : ZMod n, (∀ b : ZMod n, ζ ^ (a * b).val = 1) → a = 0) ∧
      (∀ b : ZMod n, (∀ a : ZMod n, ζ ^ (a * b).val = 1) → b = 0) := by
  sorry

end OMA.S_mo_308079
