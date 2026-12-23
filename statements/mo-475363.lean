import Mathlib

/-!
# Quiver and relations for the 0-Hecke algebra
Source: https://mathoverflow.net/questions/475363

The question asks for the quiver and admissible relations of H₄(0).
The vertices 0 through 7 encode subsets of the three simple reflections.
The undirected edges 1–2, 2–4, 3–5, 5–6, 2–5 each give two arrows,
with 0 and 7 isolated. The arrow product table gives the quadratic
relations, including the zero products. All paths of length three vanish.
The vertices, arrows and six designated length-two paths form a basis,
so these are a presentation and the relations are admissible.

The 0-Hecke algebra is the monoid algebra of the Demazure monoid of S₄.
We realize this monoid faithfully by its right action on the permutations
in lexicographic order: at each adjacent pair a generator swaps the
entries exactly when they are increasing. The table records those steps.
The source comment points to a reference for the quiver and radical layers.
The relations here are obtained by calculation in the monoid algebra.
-/

namespace OMA.S_mo_475363

open scoped MonoidAlgebra

def stepTable : Fin 24 → Fin 3 → Fin 24 :=
  ![
    ![6, 2, 1],
    ![7, 4, 1],
    ![12, 2, 3],
    ![13, 5, 3],
    ![18, 4, 5],
    ![19, 5, 5],
    ![6, 8, 7],
    ![7, 10, 7],
    ![14, 8, 9],
    ![15, 11, 9],
    ![20, 10, 11],
    ![21, 11, 11],
    ![12, 14, 13],
    ![13, 16, 13],
    ![14, 14, 15],
    ![15, 17, 15],
    ![22, 16, 17],
    ![23, 17, 17],
    ![18, 20, 19],
    ![19, 22, 19],
    ![20, 20, 21],
    ![21, 23, 21],
    ![22, 22, 23],
    ![23, 23, 23]

  ]

def step (i : Fin 3) : (Function.End (Fin 24))ᵐᵒᵖ :=
  MulOpposite.op (fun w => stepTable w i)

def Demazure : Submonoid ((Function.End (Fin 24))ᵐᵒᵖ) :=
  Submonoid.closure (Set.range step)

abbrev Hecke (K : Type) [Field K] := MonoidAlgebra K Demazure

def src : Fin 10 → Fin 8 := ![1, 2, 2, 4, 3, 5, 5, 6, 2, 5]
def dst : Fin 10 → Fin 8 := ![2, 1, 4, 2, 5, 3, 6, 5, 5, 2]

def firstArrow : Fin 6 → Fin 10 := ![0, 3, 4, 7, 1, 5]
def secondArrow : Fin 6 → Fin 10 := ![2, 1, 6, 5, 0, 4]

/-- An entry is a sign and an index into the six distinguished two-step paths. -/
def arrowProduct (i j : Fin 10) : Option (Bool × Fin 6) :=
  if (i, j) = (0, 2) then some (true, 0)
  else if (i, j) = (3, 1) then some (true, 1)
  else if (i, j) = (4, 6) then some (true, 2)
  else if (i, j) = (7, 5) then some (true, 3)
  else if (i, j) = (1, 0) ∨ (i, j) = (2, 3) then some (true, 4)
  else if (i, j) = (5, 4) ∨ (i, j) = (6, 7) then some (true, 5)
  else if (i, j) = (8, 9) then some (false, 4)
  else if (i, j) = (9, 8) then some (false, 5)
  else none

def twoStep {A : Type*} [Mul A] (a : Fin 10 → A) (i : Fin 6) : A :=
  a (firstArrow i) * a (secondArrow i)

def arrowValue {A : Type*} [Ring A] (a : Fin 10 → A) (i j : Fin 10) : A :=
  match arrowProduct i j with
  | none => 0
  | some (positive, k) => if positive then twoStep a k else -twoStep a k

theorem main : ∀ (K : Type) [Field K],
    ∃ (e : Fin 8 → Hecke K) (a : Fin 10 → Hecke K)
      (b : Module.Basis (Fin 8 ⊕ (Fin 10 ⊕ Fin 6)) K (Hecke K)),
      (∀ i, b (Sum.inl i) = e i) ∧
      (∀ i, b (Sum.inr (Sum.inl i)) = a i) ∧
      (∀ i, b (Sum.inr (Sum.inr i)) = twoStep a i) ∧
      (∑ i, e i) = 1 ∧
      (∀ i j, e i * e j = if i = j then e i else 0) ∧
      (∀ i, e (src i) * a i * e (dst i) = a i) ∧
      (∀ i j, a i * a j = arrowValue a i j) ∧
      (∀ i j k, a i * a j * a k = 0) := by
  sorry

end OMA.S_mo_475363
