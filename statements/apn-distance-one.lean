import Mathlib

/-!
# Can two APN functions differ at a single point?

Source: https://link.springer.com/article/10.1007/s12095-026-00908-9
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_apn_distance_one

/-- An `(n, n)`-function `F : 𝔽₂ⁿ → 𝔽₂ⁿ` is almost perfect nonlinear (APN) if, for all
`a, b ∈ 𝔽₂ⁿ` with `a ≠ 0`, the equation `F(x) + F(x + a) = b` has either 0 or 2 solutions `x`
(Mihaila and Thornburgh, Section 1). The space `𝔽₂ⁿ` is `Fin n → ZMod 2`. -/
def IsAPN {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ a b : Fin n → ZMod 2, a ≠ 0 →
    (Finset.univ.filter fun x => F x + F (x + a) = b).card = 0 ∨
      (Finset.univ.filter fun x => F x + F (x + a) = b).card = 2

/-- The Hamming distance `d(F, G) = |{x ∈ 𝔽₂ⁿ : F(x) ≠ G(x)}|` between two `(n, n)`-functions. -/
def dist {n : ℕ} (F G : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun x => F x ≠ G x).card

/-- The conjecture recalled by Mihaila and Thornburgh (Cryptogr. Commun. 2026, Section 1, citing
Budaghyan et al.): for `n ≥ 3`, any two distinct APN functions `F, G : 𝔽₂ⁿ → 𝔽₂ⁿ` have Hamming
distance greater than 1. Equivalently, no two APN functions differ at exactly one input.
The bound `n ≥ 3` is the source's and is needed: for `n = 2` an exhaustive check of the 256
functions on `𝔽₂²` finds 192 APN functions and pairs of them at distance exactly 1. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ F G : (Fin n → ZMod 2) → (Fin n → ZMod 2),
    IsAPN F → IsAPN G → F ≠ G → 1 < dist F G := by
  sorry

end OMA.S_apn_distance_one
