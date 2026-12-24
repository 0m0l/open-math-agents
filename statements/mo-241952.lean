import Mathlib

namespace OMA.S_mo_241952

abbrev V (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

-- Complexified geometric representation in the basis of simple roots.
noncomputable def reflect (M : CoxeterMatrix (Fin n)) (i : Fin n) (z : V n) : V n :=
  fun k => if k = i then z i + 2 * ∑ j, z j * (Real.cos (Real.pi / M i j) : ℂ)
           else z k

def sameOrbit (M : CoxeterMatrix (Fin n)) : V n → V n → Prop :=
  Relation.EqvGen (fun x y => ∃ i, reflect M i x = y)

def irregular (M : CoxeterMatrix (Fin n)) (x : V n) : Prop :=
  ∃ y, sameOrbit M x y ∧ ∃ i, reflect M i y = y

-- The inverse on the quotient is holomorphic in all invariant polynomial coordinates.
def quotientChart (M : CoxeterMatrix (Fin n)) (q : V n → V n) : Prop :=
  Differentiable ℂ q ∧ Function.Surjective q ∧
  (∀ x y, q x = q y ↔ sameOrbit M x y) ∧
  ∀ p : MvPolynomial (Fin n) ℂ,
    (∀ i x, MvPolynomial.eval (reflect M i x) p = MvPolynomial.eval x p) →
    ∃ g : V n → ℂ, Differentiable ℂ g ∧ ∀ x, g (q x) = MvPolynomial.eval x p

def coeff (t : V n) (i : ℕ) : ℂ := if h : i < n then t ⟨i, h⟩ else 0

-- Standard miniversal families of the simple hypersurface singularities,
-- up to adding nondegenerate quadratic terms.
def simpleFamily (F : V n → ℂ → ℂ → ℂ) : Prop :=
  (1 ≤ n ∧ ∀ t x y, F t x y = x^(n+1) + y^2 +
    ∑ i ∈ Finset.range n, coeff t i * x^i) ∨
  (4 ≤ n ∧ ∀ t x y, F t x y = x^(n-1) + x*y^2 + coeff t (n-1)*y +
    ∑ i ∈ Finset.range (n-1), coeff t i * x^i) ∨
  ((n = 6 ∨ n = 8) ∧ ∀ t x y, F t x y = x^(n/2+1) + y^3 +
    ∑ i ∈ Finset.range (n/2), (coeff t (2*i) + coeff t (2*i+1)*y) * x^i) ∨
  (n = 7 ∧ ∀ t x y, F t x y = x^3*y + y^3 + (coeff t 5 + coeff t 6*x)*y +
    ∑ i ∈ Finset.range 5, coeff t i * x^i)

def discriminant (F : V n → ℂ → ℂ → ℂ) (t : V n) : Prop :=
  ∃ x y, F t x y = 0 ∧ deriv (fun u => F t u y) x = 0 ∧ deriv (F t x) y = 0

-- The dihedral group I₂(5) gives a counterexample to the universal assertion.
theorem main : ∀ M : CoxeterMatrix (Fin 2), M 0 1 = 5 →
    Finite M.Group ∧
    (∀ i j, Relation.ReflTransGen (fun a b => M a b ≠ 2) i j) ∧
    (∃ i j, M i j ∉ ({1, 2, 3, 4, 6} : Set ℕ)) ∧
    ¬ (∃ (F : V 2 → ℂ → ℂ → ℂ) (q : V 2 → V 2),
      simpleFamily F ∧ quotientChart M q ∧
      ∀ x, irregular M x ↔ discriminant F (q x)) := by sorry

end OMA.S_mo_241952
