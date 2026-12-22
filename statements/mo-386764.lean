import Mathlib

/-!
# Commutators and brackets in nilpotent Lie algebras

Source: https://mathoverflow.net/questions/386764

Transport the BCH group law through a bijection with a multiplicative group.
For a nilpotent Lie algebra the BCH expansion is finite. Its terms beyond
degree two are scalar multiples of right-nested Lie words, as in Dynkin's
formula. The statement allows all coefficients in those degrees and proves
the equivalence using only the group law and the displayed expansion.
-/

open scoped BigOperators commutatorElement

namespace OMA.S_mo_386764

/-- A right-nested Lie word in two variables. -/
inductive LieWord
  | atom (right : Bool)
  | bracket (right : Bool) (tail : LieWord)

/-- The number of variable occurrences in a Lie word. -/
def LieWord.degree : LieWord → ℕ
  | .atom _ => 1
  | .bracket _ tail => tail.degree + 1

/-- Evaluate a Lie word at the two indicated Lie algebra elements. -/
def LieWord.eval {L : Type*} [LieRing L] (x y : L) : LieWord → L
  | .atom right => if right then y else x
  | .bracket right tail => ⁅(if right then y else x), tail.eval x y⁆

/-- The group product on the Lie algebra in BCH coordinates. -/
def bchMul {L G : Type*} [Group G] (e : L ≃ G) (x y : L) : L :=
  e.symm (e x * e y)

/-- The group commutator in BCH coordinates, with the order used in the question. -/
def bchComm {L G : Type*} [Group G] (e : L ≃ G) (x y : L) : L :=
  e.symm ⁅e x, e y⁆

/-- The three conditions from the question, stated as a cycle of implications. -/
theorem main : ∀ {k L G : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [Group G] (e : L ≃ G) (hzero : e 0 = 1) (hinv : ∀ x : L, e (-x) = (e x)⁻¹)
    (n : ℕ) (word : Fin n → LieWord) (coeff : Fin n → k)
    (hdegree : ∀ i, 3 ≤ (word i).degree)
    (hexpand : ∀ x y : L, bchMul e x y = x + y + (2 : k)⁻¹ • ⁅x, y⁆ +
      ∑ i, coeff i • (word i).eval x y),
    let A := ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0
    let B := ∀ x y : L, ⁅x, y⁆ = bchComm e x y
    let C := ∀ x y z : L, bchComm e x (bchComm e y z) = 0
    (A → B) ∧ (B → C) ∧ (C → A) := by sorry

end OMA.S_mo_386764
