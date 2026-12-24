import Mathlib

/-!
# Non-cyclic Galois groups over the field of formal Laurent series
Source: https://mathoverflow.net/questions/337777

Over any algebraically closed field of positive characteristic `p`, put
`q = p²` and choose `f(X) = X^q(X - 1)`. The polynomial `F = f(X) - T` is
separable. The inertia subgroup at a prime of the integral closure above `T`
has order divisible by both `q` and `q - 1`. Its order differs from `q`, the
order of a permutation of cycle type `(q, 1)`. This gives the requested failure
of generation for every positive characteristic, including characteristic two.

The power series ring supplies the prime `(T)`, the Laurent series field is
the base field of the splitting field, and `Ideal.inertia` is the inertia
subgroup in the Galois group. The source page has no posted answer.
-/

namespace OMA.S_mo_337777

abbrev A (Base : Type*) := PowerSeries Base
abbrev K (Base : Type*) [Field Base] := LaurentSeries Base

noncomputable def F (Base : Type*) [Field Base] (p : ℕ) : Polynomial (K Base) :=
  Polynomial.X ^ (p ^ 2) * (Polynomial.X - 1) -
    Polynomial.C (algebraMap (A Base) (K Base) PowerSeries.X)

abbrev L (Base : Type*) [Field Base] (p : ℕ) := (F Base p).SplittingField
noncomputable abbrev B (Base : Type*) [Field Base] (p : ℕ) := integralClosure (A Base) (L Base p)
abbrev G (Base : Type*) [Field Base] (p : ℕ) := L Base p ≃ₐ[K Base] L Base p

noncomputable def parameterIdeal (Base : Type*) [Field Base] : Ideal (A Base) :=
  Ideal.span {PowerSeries.X}

theorem main :
    ∀ (Base : Type) [Field Base] [IsAlgClosed Base] (p : ℕ) [Fact p.Prime] [CharP Base p],
      (F Base p).Separable ∧
        ∃ P : Ideal (B Base p), P.IsPrime ∧
          P.comap (algebraMap (A Base) (B Base p)) = parameterIdeal Base ∧
          p ^ 2 ∣ Nat.card (P.inertia (G Base p)) ∧
          p ^ 2 - 1 ∣ Nat.card (P.inertia (G Base p)) ∧
          Nat.card (P.inertia (G Base p)) ≠ p ^ 2 := by
  sorry

end OMA.S_mo_337777
