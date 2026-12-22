import Mathlib.Init

/-!
A geometric criterion: a morphism to a product of semistable elliptic
models, generically an isogeny, with each elliptic family having a
multiplicative fiber. In particular the criterion is necessary and
sufficient for the product itself. Use the smooth loci of minimal
regular models.

In the notation below i indexes the factors. For their Hodge lines,
12dᵢ is the degree of the minimal discriminant, the sum of the positive
multiplicities at bad fibers. The indicated isogeny pulls the lines
back into the Hodge bundle as a generically spanning family. For each
rank r quotient bundle Q this gives generating vectors at the generic
point. Expand a nonzero determinant of r vectors in terms of these
generators by multilinearity. The finite expansion below records the
r-tuples of summands, and their contributions to that determinant.
Each nonzero term uses a nonzero bundle map from the tensor product
of the r lines to det Q. The difference of degrees is the degree of
its zero divisor. This is the ordinary line-bundle divisor formula.

We show that every such quotient has slope ≥ 1. For an actual product
the factors themselves are line quotients; the converse follows. The
standard minimal-quotient-slope criterion on complex curves now gives
ampleness.
-/
namespace OMA.S_mo_166193

def sum {X : Type} (d : X → Nat) : List X → Nat
 | [] => 0
 | x::xs => d x + sum d xs

def expand {K : Type} (add : K → K → K) (zero : K) : List K → K
 | [] => zero
 | x::xs => add x (expand add zero xs)

theorem main : ∀ (I Q K : Type) (zero : K) (add : K → K → K)
    (deg : I → Nat) (bad : I → List Nat) (rank det : Q → Nat)
    (terms : Q → List K) (factors : Q → K → List I),
    add zero zero = zero →
    (∀ i, 12 * deg i = sum (fun j => j+1) (bad i)) →
    (∀ q, 0 < rank q) →
    (∀ q, expand add zero (terms q) ≠ zero) →
    (∀ q t, t ∈ terms q → t ≠ zero →
      (factors q t).length = rank q ∧ ∃ z, det q = sum deg (factors q t) + z) →
    ((∀ i, bad i ≠ []) → ∀ q, rank q ≤ det q) ∧
    ((∀ i, ∃ q, det q = deg i) →
      ((∀ q, 0 < det q) ↔ ∀ i, bad i ≠ [])) := by
  sorry
end OMA.S_mo_166193
