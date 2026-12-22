import Mathlib

/-!
# Proof of non-solvability of general equations of one unknown in elementary terms?

Source: https://mathoverflow.net/questions/342742
Question by Jürgen Will. Lean formalization by @sturdy4days.

The proposed implication fails under its own Schanuel hypothesis. We state
explicit counterexamples. Their equations hold unconditionally. Schanuel's
conjecture supplies the algebraic independence required by the question.
SC is the transcendence-degree statement used by Formal Conjectures.

We use the explicit subfield generated from the rationals by exp and principal
log (Chow, What Is a Closed-Form Number?, 1999). Elementary z asserts membership
in every such closed field. This suffices simultaneously for the two proposed
exclusions, since the source includes all elementary numbers among its
Liouvillian numbers. Only these explicit operations are needed in the functions.

In two variables, use the elementary functions A and B below. The polynomial
P involves every coordinate, has integer coefficients, and is irreducible even
over the complex numbers. The same counterexample works in the mixed question
with the first function A and the second function exp ∘ B. The polynomial
constraint is not an identity in the parameter, as evaluation at zero shows.

For the last question we state the usual algebraic elimination conclusion
in the exponential-only conjecture. Algebraic functions of z have values
algebraic over ℚ(z) (at points where the defining relation specializes
nontrivially). Thus independence forces at most one function. For one
transcendental value x, a polynomial dependence of x and y = exp x gives
algebraicity of y over ℚ(z). This is the existence of an eliminant involving
only z and y. Even with the identity function the exclusion still fails,
as shown by Q and z = log 2.
-/

namespace OMA.S_mo_342742

def SC : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℂ), LinearIndependent ℚ x →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range x ∪ Set.range (Complex.exp ∘ x)))

def Elementary (z : ℂ) : Prop :=
  ∀ K : IntermediateField ℚ ℂ, (∀ x ∈ K, Complex.exp x ∈ K) →
    (∀ x ∈ K, x ≠ 0 → Complex.log x ∈ K) → z ∈ K

noncomputable def root : ℂ :=
  (1 + Complex.exp (Complex.log (1 + 4 * Complex.log 2) / 2)) / 2

noncomputable def P (K : Type) [Field K] : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 - MvPolynomial.X 1 - 2 * MvPolynomial.X 2 * MvPolynomial.X 3

noncomputable def Q (K : Type) [Field K] : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 1 - 2

noncomputable def A (w : ℂ) : ℂ := (w + Complex.exp (w^2)) / 2

noncomputable def B (w : ℂ) : ℂ := (w - Complex.exp (w^2)) / 2

noncomputable def ordinary (w : ℂ) : Fin 4 → ℂ :=
  ![A w, B w, Complex.exp (A w), Complex.exp (B w)]

noncomputable def mixed (w : ℂ) : Fin 4 → ℂ :=
  ![A w, Complex.log (Complex.exp (B w)), Complex.exp (A w), Complex.exp (B w)]

theorem main :
    (Irreducible (P ℂ) ∧ Irreducible (Q ℂ)) ∧
    (Elementary root ∧
      MvPolynomial.eval (ordinary root) (P ℂ) = 0 ∧
      MvPolynomial.eval (ordinary 0) (P ℂ) ≠ 0 ∧
      mixed root = ordinary root ∧
      MvPolynomial.eval (mixed root) (P ℂ) = 0) ∧
    (Elementary (Complex.log 2) ∧ Complex.log 2 ≠ 0 ∧
      MvPolynomial.eval ![Complex.log 2, Complex.exp (Complex.log 2)] (Q ℂ) = 0) ∧
    (SC → (A root ≠ 0 ∧ B root ≠ 0 ∧ AlgebraicIndependent ℚ ![A root, B root]) ∧
      Transcendental ℚ (Complex.log 2)) ∧
    (∀ (z : ℂ) (n : ℕ) (x : Fin n → ℂ), AlgebraicIndependent ℚ x →
      (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ ({z} : Set ℂ)) (x i)) → n ≤ 1) ∧
    (∀ z x y : ℂ, Transcendental ℚ x →
      IsAlgebraic (IntermediateField.adjoin ℚ ({z} : Set ℂ)) x →
      ¬ AlgebraicIndependent ℚ ![x, y] →
      IsAlgebraic (IntermediateField.adjoin ℚ ({z} : Set ℂ)) y) := by
  sorry

end OMA.S_mo_342742
