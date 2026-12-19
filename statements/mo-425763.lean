import Mathlib

/-!
# The quotient of `𝔸ⁿ` by the standard action of `Sₙ` is `𝔸ⁿ`

Source: https://mathoverflow.net/questions/425763, comment by abx. The question asks whether
`[𝔸ⁿ // G] = [𝔸ⁿ]` in the Grothendieck ring of complex varieties for a finite group `G` acting
linearly. The comment remarks that for the standard action of `Sₙ` on `𝔸ⁿ` (permuting the
coordinates) "the quotient is isomorphic to `𝔸ⁿ`".

Stated here, algebraically: the quotient `𝔸ⁿ // Sₙ` is the spectrum of the ring of invariants,
and the claim is that the `Sₙ`-invariant subalgebra of `ℂ[x₁, …, xₙ]`, written out as the
polynomials `φ` with `rename σ φ = φ` for every permutation `σ` of the variables, is isomorphic
as a `ℂ`-algebra to the polynomial ring `ℂ[y₁, …, yₙ]`, the coordinate ring of `𝔸ⁿ`.

Credit: @yhay81

Not stated here: the question itself (other finite groups `G`, classes in the Grothendieck
ring of varieties), and the identification of `Spec` of the invariant ring with the GIT
quotient as a variety.
-/

namespace OMA.S_mo_425763

open MvPolynomial

/-- The `Sₙ`-invariant polynomials in `n` variables over `ℂ`. -/
def invariants (n : ℕ) : Subalgebra ℂ (MvPolynomial (Fin n) ℂ) where
  carrier := {φ | ∀ σ : Equiv.Perm (Fin n), rename σ φ = φ}
  mul_mem' {a b} ha hb σ := by rw [map_mul, ha σ, hb σ]
  add_mem' {a b} ha hb σ := by rw [map_add, ha σ, hb σ]
  algebraMap_mem' r σ := by rw [algebraMap_eq, rename_C]

/-- The invariant ring of the standard action of `Sₙ` is a polynomial ring in `n` variables. -/
theorem main : ∀ n : ℕ, Nonempty (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] invariants n) := by
  sorry

end OMA.S_mo_425763
