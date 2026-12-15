import Mathlib

/-!
# A first-order formula for connected components

Source: https://mathoverflow.net/questions/434336 (MathOverflow question 434336)
Credit: @deepqntm
-/

namespace OMA.S_mo_434336

open FirstOrder

/-- A single predicate symbol for membership in a subset of real `n`-space. -/
inductive SetRelation (n : ℕ) : ℕ → Type
  | member : SetRelation n n

def language (n : ℕ) : Language where
  Functions := Language.ring.Functions
  Relations := SetRelation n

/-- The fixed standard real field, expanded by the predicate interpreted as `A`. -/
abbrev realStructure {n : ℕ} (A : Set (Fin n → ℝ)) : (language n).Structure ℝ where
  funMap f := (Ring.compatibleRingOfRing ℝ).funMap f
  RelMap r := match r with
    | .member => fun x => x ∈ A

/-- For each arity, can a single formula with two `n`-tuples of free variables
test whether both points belong to the same connected component, uniformly
over every interpretation of the predicate? -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ φ : (language n).Formula (Fin n ⊕ Fin n),
        ∀ (A : Set (Fin n → ℝ)) (x y : Fin n → ℝ),
          letI := realStructure A
          φ.Realize (Sum.elim x y) ↔ y ∈ connectedComponentIn A x := by
  sorry

end OMA.S_mo_434336
