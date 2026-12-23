import Mathlib

/-!
# Clearing the parameter denominators in Bernstein's equation

https://mathoverflow.net/questions/260467

The Weyl generators act on the coefficient of the formal power f to s.
If an operator over K₀(s) sends f to 1 under this action, clearing only the
parameter denominators gives a polynomial-coefficient operator sending f
to a nonzero polynomial in s. This is the witness for the Bernstein ideal.
We compute the localized action in the fraction field of K₀(s)[x].
-/

open scoped BigOperators

namespace OMA.S_mo_260467

abbrev ParameterField (k : Type*) [Field k] := FractionRing (Polynomial k)

abbrev CoordinateRing (k : Type*) [Field k] (n : ℕ) :=
  MvPolynomial (Fin n) (ParameterField k)

abbrev CoordinateField (k : Type*) [Field k] (n : ℕ) :=
  FractionRing (CoordinateRing k n)

noncomputable def coeffMap (k : Type*) [Field k] (n : ℕ) :
    ParameterField k →+* CoordinateField k n :=
  (algebraMap (CoordinateRing k n) (CoordinateField k n)).comp MvPolynomial.C

noncomputable def partialDerivative {k : Type*} [Field k] {n : ℕ}
    (i : Fin n) (u : CoordinateField k n) : CoordinateField k n :=
  let q := IsLocalization.sec (nonZeroDivisors (CoordinateRing k n)) u
  let j := algebraMap (CoordinateRing k n) (CoordinateField k n)
  (j (MvPolynomial.pderiv i q.1) * j q.2 - j q.1 * j (MvPolynomial.pderiv i q.2)) /
    (j q.2) ^ 2

noncomputable def wordValue {k : Type*} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) (w : List (Fin n ⊕ Fin n)) : CoordinateField k n :=
  let j := algebraMap (CoordinateRing k n) (CoordinateField k n)
  let p := j (MvPolynomial.map (algebraMap k (ParameterField k)) f)
  let s := coeffMap k n (algebraMap (Polynomial k) (ParameterField k) Polynomial.X)
  w.foldr (fun g u ↦ match g with
    | Sum.inl i => j (MvPolynomial.X i) * u
    | Sum.inr i => partialDerivative i u + s * u * partialDerivative i p / p) p

theorem main :
    ∀ (k : Type) [Field k] (n : ℕ) (f : MvPolynomial (Fin n) k), f ≠ 0 →
    ∀ (m : ℕ) (w : Fin m → List (Fin n ⊕ Fin n)) (c : Fin m → ParameterField k),
      (∑ i, coeffMap k n (c i) * wordValue f (w i)) = 1 →
      ∃ b : Polynomial k, b ≠ 0 ∧ ∃ a : Fin m → Polynomial k,
        (∑ i, coeffMap k n (algebraMap (Polynomial k) (ParameterField k) (a i)) *
          wordValue f (w i)) =
            coeffMap k n (algebraMap (Polynomial k) (ParameterField k) b) := by
  sorry

end OMA.S_mo_260467
