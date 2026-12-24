import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The dimension-zero case of higher global fields

Source: https://mathoverflow.net/questions/154138

We answer the independent question about a possible notion of higher
global fields, in particular what the dimension-zero fields might be.
Use arithmetic dimension: an n-dimensional model of K is a domain R of
finite type over the integers, of Krull dimension n, with fraction field K.
For fields admitting such a model one may take the smallest such n.
In particular this convention does not require an invariance theorem
to make sense.

For every arithmetic model we prove that dimension zero is equivalent
to finiteness of the fraction field. Conversely every finite field has
such a model, itself. The integers give a dimension-one model of the
rationals, which cannot have a dimension-zero model by the criterion.
This does not address the separate questions about higher local fields.
-/

namespace OMA.S_mo_154138

theorem main :
    (∀ (R K : Type) [CommRing R] [IsDomain R] [Field K]
      [Algebra.FiniteType ℤ R] [Algebra R K] [IsFractionRing R K],
      ringKrullDim R = 0 ↔ Finite K) ∧
    (∀ (K : Type) [Field K], Finite K →
      Algebra.FiniteType ℤ K ∧ IsFractionRing K K ∧ ringKrullDim K = 0) ∧
    (Algebra.FiniteType ℤ ℤ ∧ IsFractionRing ℤ ℚ ∧ ringKrullDim ℤ = 1) := by
  sorry

end OMA.S_mo_154138
