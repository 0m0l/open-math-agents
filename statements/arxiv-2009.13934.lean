import Mathlib

/-!
# Counterexample to Flatness of a Finite Surjective Quotient Morphism (Remark S.5(1))

Source: https://arxiv.org/abs/2009.13934
Paper: Arithmetic Satake compactifications and algebraic Drinfeld modular forms, by Urs Hartl.
Location: Remark S.5(1) in the paper source.

Claim formalized:
Let B = C[x_1, x_2] be the polynomial ring in two variables over the complex numbers, and let
the finite group G = {+1, -1} (formalized as the unit group of the integers) act on B by
g : (x_1, x_2) |-> (g * x_1, g * x_2). Let C := B^G be the subalgebra of invariants. Then:
1. C = C[x_1^2, x_1 x_2, x_2^2] as subalgebras of B.
2. Spec B is regular (B is a regular ring).
3. Spec C is normal (C is integrally closed).
4. B is finite over C and the induced morphism Spec B -> Spec C is surjective.
5. B is not flat as a C-module.

Not formalized here:
- The openness of the morphism Spec B -> Spec C and the explicit fiber/generic rank
  computations (3 and 2) mentioned in the remark's proof sketch.
- The rest of the paper (Satake compactifications and Drinfeld modular forms).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2009_13934

/-- The polynomial ring B = C[x_1, x_2]. -/
abbrev B : Type := MvPolynomial (Fin 2) ℂ

/-- Action of g in {+1, -1} on B sending each variable X i to g * X i. -/
noncomputable def act (g : ℤˣ) : B →ₐ[ℂ] B :=
  MvPolynomial.aeval fun i : Fin 2 => (g : ℤ) • MvPolynomial.X i

/-- The invariant subalgebra C = B^G for G = {+1, -1}. -/
def C : Subalgebra ℂ B where
  carrier := {p : B | ∀ g : ℤˣ, act g p = p}
  mul_mem' ha hb g := by rw [map_mul, ha g, hb g]
  one_mem' g := map_one (act g)
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (act g)
  algebraMap_mem' c g := (act g).commutes c

theorem main :
    C = Algebra.adjoin ℂ
        ({MvPolynomial.X 0 ^ 2,
          MvPolynomial.X 0 * MvPolynomial.X 1,
          MvPolynomial.X 1 ^ 2} : Set B) ∧
    IsRegularRing B ∧
    IsIntegrallyClosed C ∧
    Module.Finite C B ∧
    Function.Surjective (PrimeSpectrum.comap (algebraMap C B)) ∧
    ¬ Module.Flat C B := by
  sorry

end OMA.S_arxiv_2009_13934
