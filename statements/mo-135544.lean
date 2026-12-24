import Mathlib

/-!
# Discrete valuations for which Abhyankar inequality is strict

Source: https://mathoverflow.net/questions/135544

Let `k` be a field, `X` an integral, separated, finite-type `k`-scheme with function field
`K = k(X)`, and `v` a discrete rank-1 valuation on `K` centered at `x ∈ X` (so `v.valuationSubring`
dominates `A = 𝒪_{X,x}` via a local homomorphism). Let `k(x)` and `k(v)` denote the residue
fields of `A` and `v.valuationSubring`. The question asks whether finite generation of the field
extension `k(v)/k(x)` implies equality in Abhyankar's inequality:
`1 + trdeg_{k(x)} k(v) = dim A`.

This is false: taking `k = ℚ`, `X = Spec ℚ[x, y]`, `x` the origin `(x, y)`, and `v` the pullback
of the `T`-adic valuation from `ℚ((T))` along `x ↦ T`, `y ↦ ∑_{n≥1} T^{n!}` (which is injective
because the gap series is transcendental over `ℚ(T)`), we get `k(v) = k(x) = ℚ` (hence finitely
generated with transcendence degree `0`), while `1 + 0 = 1 < 2 = dim 𝒪_{X,x}`.
-/

namespace OMA.S_mo_135544

open AlgebraicGeometry

theorem main :
    ∀ (k : Type) [Field k] (X : Scheme.{0}) [IsIntegral X] [X.IsSeparated]
      (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
      (x : X) (v : Valuation X.functionField (WithZero (Multiplicative ℤ))),
      IsDiscreteValuationRing v.valuationSubring →
      ∀ (i : X.presheaf.stalk x →+* v.valuationSubring) [IsLocalHom i],
      (∀ a, (i a : X.functionField) = algebraMap (X.presheaf.stalk x) X.functionField a) →
      letI := (IsLocalRing.ResidueField.map i).toAlgebra
      (∃ s : Finset (IsLocalRing.ResidueField v.valuationSubring),
        IntermediateField.adjoin (IsLocalRing.ResidueField (X.presheaf.stalk x))
          (s : Set (IsLocalRing.ResidueField v.valuationSubring)) = ⊤) →
      ∃ n : ℕ,
        (n : Cardinal) = 1 + Algebra.trdeg (IsLocalRing.ResidueField (X.presheaf.stalk x))
          (IsLocalRing.ResidueField v.valuationSubring) ∧
        (n : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) := by
  sorry

end OMA.S_mo_135544
