import Mathlib

/-!
# Closed forms using an exponential field extension

Source: https://mathoverflow.net/questions/237919
Question by Anixx. Lean formalization by @sturdy4days.

The question asks for an extension in which one can use constants outside ℂ.
The comments specify a field and suggest finite compositions of arithmetic and the
given functions. We take the algebraic reading of the extension. Its exponential
is a homomorphism from addition to multiplication, and its logarithm chooses a
preimage of each nonzero element. Both extend the usual functions on ℂ. No
topology, transfer principle, or restriction on extra periods is imposed.

We ask for identities on the original complex inputs. Inverse functions use
principal values. As usual, exponential gives the trigonometric functions by
field operations. We use exponential alone as the unary operation in one
direction and logarithm alone in the reverse direction. The source gives
illustrations of what a formula could look like, without requiring those identities.
-/

namespace OMA.S_mo_237919

/-- A finite expression in the input and field constants, using field operations
and one unary function. All operations have to be defined on the input domain. -/
inductive Formula {K : Type} [Field K] (j : ℂ →+* K) (op : K → K)
    (valid : Set K) (domain : Set ℂ) : (ℂ → K) → Prop
  | input : Formula j op valid domain j
  | const (c : K) : Formula j op valid domain (fun _ => c)
  | add {f g} : Formula j op valid domain f → Formula j op valid domain g →
      Formula j op valid domain (fun z => f z + g z)
  | sub {f g} : Formula j op valid domain f → Formula j op valid domain g →
      Formula j op valid domain (fun z => f z - g z)
  | mul {f g} : Formula j op valid domain f → Formula j op valid domain g →
      Formula j op valid domain (fun z => f z * g z)
  | div {f g} : Formula j op valid domain f → Formula j op valid domain g →
      (∀ z ∈ domain, g z ≠ 0) → Formula j op valid domain (fun z => f z / g z)
  | apply {f} : Formula j op valid domain f → (∀ z ∈ domain, f z ∈ valid) →
      Formula j op valid domain (fun z => op (f z))

def ClosedForm {K : Type} [Field K] (j : ℂ →+* K) (op : K → K)
    (valid : Set K) (domain : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ g, Formula j op valid domain g ∧ ∀ z ∈ domain, g z = j (f z)

noncomputable def arcSin (z : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * z + (1 - z ^ 2) ^ (1 / 2 : ℂ))

noncomputable def arcCos (z : ℂ) : ℂ :=
  Real.pi / (2 : ℂ) - arcSin z

theorem main :
    ∃ (K : Type) (_ : Field K) (j : ℂ →+* K) (E L : K → K),
      (∀ x y, E (x + y) = E x * E y) ∧
      (∀ x, E x ≠ 0) ∧ (∀ y, y ≠ 0 → E (L y) = y) ∧
      (∀ z, E (j z) = j (Complex.exp z)) ∧
      (∀ z : ℂ, z ≠ 0 → L (j z) = j (Complex.log z)) ∧
      ClosedForm j E Set.univ {z | z ≠ 0} Complex.log ∧
      ClosedForm j E Set.univ Set.univ arcSin ∧
      ClosedForm j E Set.univ Set.univ arcCos ∧
      ClosedForm j E Set.univ {z | z ≠ Complex.I ∧ z ≠ -Complex.I} Complex.arctan ∧
      ClosedForm j L {x | x ≠ 0} Set.univ Complex.exp ∧
      ClosedForm j L {x | x ≠ 0} Set.univ Complex.sin ∧
      ClosedForm j L {x | x ≠ 0} Set.univ Complex.cos ∧
      ClosedForm j L {x | x ≠ 0} {z | Complex.cos z ≠ 0} Complex.tan := by
  sorry

end OMA.S_mo_237919
