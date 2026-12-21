import Mathlib

/-!
# An analogue of the spin / oscillator representation for the general linear Lie algebra
Source: https://mathoverflow.net/questions/130914

Work over the complex numbers.  The orthogonal Lie algebra embeds in the Clifford algebra of the
orthogonal space.  For `gl_n` the analogue is this: put `W = V ⊕ V*` with `V = ℂⁿ`, with its
natural split quadratic form `Q (v, f) = ∑ i, v i * f i`.  Then there is a linear map
`ρ : gl_n(ℂ) → Cl(W, Q)` into the Clifford algebra that is a homomorphism of Lie algebras
(commutator bracket on both sides), and such that `ρ A` implements the natural action of `gl_n`
on `W = V ⊕ V*` (namely `A · (v, f) = (A v, -(A transpose) f)`) by commutation:
`ρ A * ι w - ι w * ρ A = ι (A · w)`.  In particular `ρ` is injective, and composing with the
spin representation of the Clifford algebra on `Λ V` gives a spin-type representation of `gl_n`
(`Λ V ⊗ det^{-1/2}` after the usual normalisation).  So the picture "embed the Lie algebra into a
Clifford algebra attached to a quadratic space" does have an analogue for `gl_n`.
-/

namespace OMA.S_mo_130914

/-- The split quadratic form `Q (v, f) = ∑ i, v i * f i` on `ℂⁿ × ℂⁿ`. -/
noncomputable def splitForm (n : ℕ) : QuadraticForm ℂ ((Fin n → ℂ) × (Fin n → ℂ)) :=
  ∑ i : Fin n, QuadraticMap.linMulLin
    ((LinearMap.proj i).comp (LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)))
    ((LinearMap.proj i).comp (LinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)))

theorem main : ∀ n : ℕ, ∃ ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] CliffordAlgebra (splitForm n),
    (∀ A B : Matrix (Fin n) (Fin n) ℂ,
      ρ (A * B - B * A) = ρ A * ρ B - ρ B * ρ A) ∧
    (∀ (A : Matrix (Fin n) (Fin n) ℂ) (v f : Fin n → ℂ),
      ρ A * CliffordAlgebra.ι (splitForm n) (v, f) - CliffordAlgebra.ι (splitForm n) (v, f) * ρ A
        = CliffordAlgebra.ι (splitForm n) (A.mulVec v, -(A.transpose.mulVec f))) := by
  sorry

end OMA.S_mo_130914
