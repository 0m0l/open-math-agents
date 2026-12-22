import Mathlib

namespace OMA.S_mo_386836

abbrev Constants (p : ℕ) [Fact p.Prime] :=
  AlgebraicClosure (RatFunc (ZMod p))

abbrev FunctionField (p : ℕ) [Fact p.Prime] :=
  RatFunc (Constants p)

-- The second question of MathOverflow 386836 asks whether infinite
-- ℓ-divisibility forces torsion in Milnor K-theory of function fields.
-- In degree one, K₁ᴹ(K) is Kˣ. Here K is the function field of the
-- projective line over the algebraically closed constant field Constants p.
theorem main :
    ∀ (p ℓ : ℕ) [Fact p.Prime], ℓ.Prime → ℓ ≠ p →
    CharP (FunctionField p) p ∧ IsUnit (ℓ : FunctionField p) ∧
      ∃ u : (FunctionField p)ˣ,
        (∀ n : ℕ, ∃ v : (FunctionField p)ˣ, v ^ (ℓ ^ n) = u) ∧
        (∀ m : ℕ, 0 < m → u ^ m ≠ 1) := by
  sorry

end OMA.S_mo_386836
