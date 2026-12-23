import Mathlib
/-! # L-series and Riemann zeta function
https://mathoverflow.net/questions/438565

We test the asserted identity on affine schemes of finite type over F_p,
with the constant rank-one coefficient (Frobenius scalar 1). This is a
necessary special case. The maximal ideals are the closed points and the
residue-field degree and cardinality give the degree and norm respectively.
The counterexample has one closed point so neither product has any
convergence issue. -/
namespace OMA.S_mo_438565

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] (s : ℝ),
  (∏' m : {I : Ideal A // I.IsMaximal}, (1 - (p : ℝ) ^ (-s * Module.finrank (ZMod p) (A ⧸ m.val)))) =
  ∏' m : {I : Ideal A // I.IsMaximal}, (1 - (Nat.card (A ⧸ m.val) : ℝ) ^ (-s))⁻¹ := by sorry
end OMA.S_mo_438565
