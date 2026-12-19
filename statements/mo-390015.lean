import Mathlib

/-!
# Finiteness of isomorphism classes of bound quiver algebras
Source: https://mathoverflow.net/questions/390015
Credit: @kent234535

The original post explicitly asks whether there are finitely many isomorphism
classes in a fixed dimension or for a fixed quiver. This states a negative
answer to both finiteness questions via one family over the rationals.
Only the specified length-two paths are left sides of defining relations.
-/

namespace OMA.S_mo_390015

structure FiniteQuiver where
  vertexCount : ℕ
  arrowCount : ℕ
  source : Fin arrowCount → Fin vertexCount
  target : Fin arrowCount → Fin vertexCount

abbrev FiniteQuiver.Vertex (Q : FiniteQuiver) := Fin Q.vertexCount
abbrev FiniteQuiver.Arrow (Q : FiniteQuiver) := Fin Q.arrowCount
abbrev FiniteQuiver.Presentation (Q : FiniteQuiver) :=
  FreeAlgebra ℚ (Q.Vertex ⊕ Q.Arrow)

def vertex (Q : FiniteQuiver) (v : Q.Vertex) : Q.Presentation :=
  FreeAlgebra.ι ℚ (Sum.inl v)

def arrow (Q : FiniteQuiver) (a : Q.Arrow) : Q.Presentation :=
  FreeAlgebra.ι ℚ (Sum.inr a)

def follows (Q : FiniteQuiver) : Q.Vertex → List Q.Arrow → Q.Vertex → Prop
  | u, [], v => u = v
  | u, a :: rest, v => u = Q.source a ∧ follows Q (Q.target a) rest v

def pathWord (Q : FiniteQuiver) : List Q.Arrow → Q.Presentation
  | [] => 1
  | a :: rest => arrow Q a * pathWord Q rest

structure Relations (Q : FiniteQuiver) where
  pairs : Finset (Q.Arrow × Q.Arrow)
  composable : ∀ p ∈ pairs, Q.target p.1 = Q.source p.2
  tails : Q.Arrow × Q.Arrow → List (ℚ × List Q.Arrow)
  valid : ∀ p ∈ pairs, ∀ t ∈ tails p,
    3 ≤ t.2.length ∧ follows Q (Q.source p.1) t.2 (Q.target p.2)

inductive Defining (Q : FiniteQuiver) (R : Relations Q) :
    Q.Presentation → Q.Presentation → Prop
  | unit : Defining Q R (∑ v, vertex Q v) 1
  | idem (u v : Q.Vertex) :
      Defining Q R (vertex Q u * vertex Q v) (if u = v then vertex Q u else 0)
  | left (v : Q.Vertex) (a : Q.Arrow) :
      Defining Q R (vertex Q v * arrow Q a) (if v = Q.source a then arrow Q a else 0)
  | right (a : Q.Arrow) (v : Q.Vertex) :
      Defining Q R (arrow Q a * vertex Q v) (if v = Q.target a then arrow Q a else 0)
  | relation (p : Q.Arrow × Q.Arrow) (hp : p ∈ R.pairs) :
      Defining Q R (arrow Q p.1 * arrow Q p.2)
        ((R.tails p).map fun t => t.1 • pathWord Q t.2).sum

abbrev BoundAlgebra (Q : FiniteQuiver) (R : Relations Q) := RingQuot (Defining Q R)

def admissible (Q : FiniteQuiver) (R : Relations Q) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∀ (u v : Q.Vertex) (word : List Q.Arrow),
    n ≤ word.length → follows Q u word v →
    (RingQuot.mkAlgHom (S := ℚ) (Defining Q R)) (pathWord Q word) = 0

theorem main :
    ∃ (Q : FiniteQuiver) (d : ℕ) (R : ℚ → Relations Q),
      (∀ t, admissible Q (R t) ∧ Module.Finite ℚ (BoundAlgebra Q (R t)) ∧
        Module.finrank ℚ (BoundAlgebra Q (R t)) = d) ∧
      ∀ s t, Nonempty (BoundAlgebra Q (R s) ≃ₐ[ℚ] BoundAlgebra Q (R t)) → s = t := by
  sorry

end OMA.S_mo_390015
