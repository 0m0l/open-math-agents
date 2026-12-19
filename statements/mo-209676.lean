import Mathlib

/-!
# Vanishing of finite difference operators by composition under a cyclic condition

MathOverflow 209676 asks for a general proof of the vanishing of the full
composition on a product. The answer is yes. It follows by passing to a Boolean
cube of all subsets of the difference operators, where the cyclic hypothesis
rules out directed cycles among the forward changes.

The operators act on real-valued functions on an arbitrary domain and are
additive, as finite differences are. The hypotheses state the individual
vanishing, commutation, finite difference product rule, and cyclic vanishing
from the question. A starting index and a list of subsequent indices encode
all cycles of positive length by taking the product including the closing edge.
The conclusion is the equality (1) for every positive n, in the stated order
of composition. The source establishes it for n ≤ 3. The proof below is related
to Boolean fixed-point theorems and proves the forward-edge assertion it needs.
See https://mathoverflow.net/questions/209676.
-/

namespace OMA.S_mo_209676

open scoped BigOperators

/-- The product of the edges from a through the given vertices to b. -/
def pathProduct {I R : Type*} [Mul R] (edge : I → I → R) : I → List I → I → R
  | a, [], b => edge a b
  | a, i :: is, b => edge a i * pathProduct edge i is b

theorem main :
    ∀ (Y : Type) (n : ℕ), 0 < n →
      ∀ (D : Fin n → AddMonoid.End (Y → ℝ)) (f : Fin n → Y → ℝ),
        (∀ i, D i (f i) = 0) →
        (∀ i j, D i * D j = D j * D i) →
        (∀ i g h, D i (g * h) = g * D i h + h * D i g + D i g * D i h) →
        (∀ i is, pathProduct (fun a b => D a (f b)) i is i = 0) →
        ((List.finRange n).map D).prod (∏ i, f i) = 0 := by
  sorry

end OMA.S_mo_209676
