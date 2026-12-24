import Mathlib

namespace OMA.S_mo_268524

-- On ℙ¹ × ℙ¹, identify O(a,b) with its bidegree (a,b).
abbrev Bidegree := ℤ × ℤ
abbrev Form := MvPolynomial (Fin 2 ⊕ Fin 2) ℂ

def weight : Fin 2 ⊕ Fin 2 → Bidegree
  | .inl _ => (1, 0)
  | .inr _ => (0, 1)

def hasSection (d : Bidegree) : Prop :=
  ∃ p : Form, p ≠ 0 ∧ MvPolynomial.IsWeightedHomogeneous weight p d

-- E = O(A) ⊕ O(B). A rank-one subsheaf extends upon taking its
-- double dual to an injection O(D) → E. Conversely any nonzero
-- component map O(D) → O(A) or O(B) gives such a subsheaf.
def subDet (A B D : Bidegree) : Prop :=
  hasSection (A - D) ∨ hasSection (B - D)

-- In rank two a nonempty weighted flag has just one term.
-- Every flat line bundle on this simply connected surface is trivial.
def tStable (A B : Bidegree) : Prop :=
  ∀ D : Bidegree, subDet A B D →
    ∀ n : ℕ, 0 < n → ¬ hasSection (n • (2 • D - (A + B)))

-- Intersection with the ample class of O(1,1).
def degree (D : Bidegree) : ℤ := D.1 + D.2

def mumfordStable (A B : Bidegree) : Prop :=
  ∀ D : Bidegree, subDet A B D → 2 * degree D < degree (A + B)

-- Question 2, specialized to a concrete family of counterexamples.
theorem main : ∃ A B : Bidegree, tStable A B ∧ ¬ mumfordStable A B := by sorry

end OMA.S_mo_268524
