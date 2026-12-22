import Mathlib

namespace OMA.S_mo_87014

/-- The logarithmic differential `dlog : Aˣ → Ω¹_{A/R}` sending a unit `u` to `u⁻¹ • d(u)`
in the module of Kähler differentials `KaehlerDifferential R A`. -/
noncomputable def dlog (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (u : Aˣ) :
    KaehlerDifferential R A :=
  (u⁻¹ : Aˣ).val • KaehlerDifferential.D R A u.val

/-- The logarithmic differential `dlog : Aˣ → Ω¹_{A/R}` is a group homomorphism from the
multiplicative group of units `Aˣ` to the additive group of Kähler differentials `Ω¹_{A/R}`:
it maps products to sums, `1` to `0`, inverses to negatives, and integer powers to integer
multiples. -/
theorem main :
    ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A],
      (∀ u v : Aˣ, dlog R A (u * v) = dlog R A u + dlog R A v) ∧
      dlog R A 1 = 0 ∧
      (∀ u : Aˣ, dlog R A u⁻¹ = -dlog R A u) ∧
      (∀ (u : Aˣ) (n : ℤ), dlog R A (u ^ n) = n • dlog R A u) := by
  sorry

end OMA.S_mo_87014
