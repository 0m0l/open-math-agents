import Mathlib

/-!
# Can an APN function on F₂ⁿ have full algebraic degree n?

Source: https://eprint.iacr.org/2016/143
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_apn_degree_n

/-- An `(n, n)`-function `F : 𝔽₂ⁿ → 𝔽₂ⁿ` is almost perfect nonlinear (APN) if, for all
`a ≠ 0` and `b`, the equation `F(x) + F(x + a) = b` has at most 2 solutions `x`.
The space `𝔽₂ⁿ` is `Fin n → ZMod 2`. -/
def IsAPN {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ a b : Fin n → ZMod 2, a ≠ 0 →
    (Finset.univ.filter fun x => F x + F (x + a) = b).card ≤ 2

/-- `F` has algebraic degree `n`: the algebraic normal form of some coordinate function
`x ↦ F(x)ᵢ`, its unique representation by a polynomial over `𝔽₂` of degree at most 1 in each
variable, has total degree `n`. The algebraic degree of `F` is the largest degree of a monomial in
the algebraic normal forms of its coordinate functions, and it is at most `n`. -/
def HasAlgDegreeN {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∃ i : Fin n, ∃ P : MvPolynomial (Fin n) (ZMod 2),
    (∀ x, MvPolynomial.eval x P = F x i) ∧ (∀ m ∈ P.support, ∀ j, m j ≤ 1) ∧ P.totalDegree = n

/-- The conjecture of Budaghyan, Carlet, Helleseth, Li and Sun (IACR ePrint 2016/143, IEEE TIT
2018): for `n ≥ 3`, no APN `(n, n)`-function has algebraic degree `n`. Degree `n` is equivalent to
`∑ x, F x ≠ 0`. For `n = 2` the function `x ↦ x³` on `𝔽₄` is APN of degree 2, hence `n ≥ 3`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ F : (Fin n → ZMod 2) → (Fin n → ZMod 2),
    IsAPN F → ¬ HasAlgDegreeN F := by
  sorry

end OMA.S_apn_degree_n
