import Mathlib

/-!
# Hilbert polynomial of a union of subschemes of projective space
Source: https://mathoverflow.net/questions/176634

The asker has a subscheme `X` of `P^n` whose saturated ideal is an intersection of ideals
`I_1 ∩ ... ∩ I_m` (a primary decomposition) and asks whether the Hilbert polynomial of `X` can be
expressed through the Hilbert polynomials of the pieces and of their intersections, in the way
that adding a point or a component changes it.

Here `hilbertFn I t` is the dimension over `k` of the degree `t` part of `k[x_0..x_n] / I`
(for a homogeneous ideal `I`), i.e. the Hilbert function.  The claim is the
exact inclusion-exclusion formula for two homogeneous ideals (the scheme `V(I ⊓ J)` is the
union of `V(I)` and `V(J)`, and `V(I ⊔ J)` is their scheme-theoretic intersection):

  `h_{I ∩ J}(t) + h_{I + J}(t) = h_I(t) + h_J(t)` for every `t`,

and consequently any Hilbert polynomials (polynomials agreeing with the Hilbert functions for
large `t`) satisfy `P_{I∩J} + P_{I+J} = P_I + P_J`.

Iterating the two-ideal formula along a primary decomposition `I_1 ∩ ... ∩ I_m` gives the
Hilbert polynomial of `X` from those of the partial intersections and the sums `(I_1 ∩ ... ∩ I_j) + I_{j+1}`.
-/

namespace OMA.S_mo_176634

open MvPolynomial

/-- An ideal is homogeneous if it contains all homogeneous components of its elements. -/
def IsHomogIdeal {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  ∀ p ∈ I, ∀ t : ℕ, homogeneousComponent t p ∈ I

/-- The Hilbert function: `dim_k` of the degree `t` part of `k[x_0..x_{n-1}] / I`,
computed as the quotient of the space of homogeneous polynomials of degree `t`
by those lying in `I`. -/
noncomputable def hilbertFn {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (t : ℕ) : ℕ :=
  Module.finrank k (↥(homogeneousSubmodule (Fin n) k t) ⧸
    (I.restrictScalars k).comap (homogeneousSubmodule (Fin n) k t).subtype)

theorem main : ∀ (k : Type) [Field k] (n : ℕ)
    (I J : Ideal (MvPolynomial (Fin (n + 1)) k)), IsHomogIdeal I → IsHomogIdeal J →
    ((∀ t : ℕ, hilbertFn (I ⊓ J) t + hilbertFn (I ⊔ J) t = hilbertFn I t + hilbertFn J t) ∧
     (∀ P Q R S : Polynomial ℚ,
        (∀ᶠ t : ℕ in Filter.atTop, P.eval (t : ℚ) = hilbertFn (I ⊓ J) t) →
        (∀ᶠ t : ℕ in Filter.atTop, Q.eval (t : ℚ) = hilbertFn (I ⊔ J) t) →
        (∀ᶠ t : ℕ in Filter.atTop, R.eval (t : ℚ) = hilbertFn I t) →
        (∀ᶠ t : ℕ in Filter.atTop, S.eval (t : ℚ) = hilbertFn J t) →
        P + Q = R + S)) := by
  sorry

end OMA.S_mo_176634
