import Mathlib

/-!
# Universal property of Fontaine's de Rham period ring

The question asks whether the de Rham period ring is the universal ordinary
pro-infinitesimal thickening of the completed algebraic closure of a finite
extension of the p-adic numbers, over its ring of integers. It also asks whether
the proposed proof via initial finite-order thickenings is valid.

No ordinary universal thickening exists, even at order one. The theorem shows
that every algebra surjection to the completed algebraic closure admits two
distinct maps over that field to its dual-number square-zero thickening. Square-zero
thickenings are separated and complete for the topology of the kernel. Thus the
displayed obstruction applies both to the ordinary pro-infinitesimal category
and to its order-one subcategory, in the sense of Fontaine's Exposé II §1.1.
Here the completed algebraic closure is Mathlib's p-adic complex field, which
is also a completed algebraic closure of any of its finite subextensions K.
The integers of K are the preimage of the valuation subring. This concerns
ordinary algebra maps, as requested. The source page gives no answer.
-/

namespace OMA.S_mo_239929

noncomputable def integers (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) : Subring K :=
  (PadicComplexInt p).toSubring.comap K.subtype

noncomputable instance integerAlgebra (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) : Algebra (integers p K) ℂ_[p] :=
  ((algebraMap K ℂ_[p]).comp (integers p K).subtype).toAlgebra

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : IntermediateField ℚ_[p] ℂ_[p]) [Module.Finite ℚ_[p] K]
      (D : Type) [CommRing D] [Algebra (integers p K) D]
      (θ : D →ₐ[integers p K] ℂ_[p]), Function.Surjective θ →
      let π := TrivSqZeroExt.fstHom (integers p K) ℂ_[p] ℂ_[p]
      Function.Surjective π ∧ (RingHom.ker π.toRingHom) ^ 2 = ⊥ ∧
      ∃ f g : D →ₐ[integers p K] DualNumber ℂ_[p], f ≠ g ∧ π.comp f = θ ∧ π.comp g = θ := by
  sorry

end OMA.S_mo_239929
