import Mathlib

/-!
# Infinitely many equivalence classes of alternating trilinear forms in dimension 9 and above
Source: https://mathoverflow.net/questions/53898

The asker considers the action of `GL(n, ℝ)` on alternating trilinear forms on `ℝ^n` and the resulting
orbit space ("moduli space" `S` of alternating trilinear forms), and states that "by dimension 9, a simple
dimension count will guarantee that one gets an infinite moduli space" (while up to dimension 6 the number
of equivalence classes may be finite; note `dim Λ³(ℝ⁹)* = 84 > 81 = dim GL(9, ℝ)`).

Here an alternating trilinear form on `ℝ^n` is a Mathlib `AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3)`, and
`GL(n, ℝ)` is the group of linear automorphisms `g` of `ℝ^n`, acting by `φ ↦ φ ∘ g` (`compLinearMap`).
`main` says that for every `n ≥ 9` and every finite set `F` of alternating trilinear forms there is an
alternating trilinear form `ψ` which is equivalent to none of the members of `F`; that is, the orbit space
`GL(n, ℝ) \ Λ³(ℝⁿ)*` is infinite for all `n ≥ 9`, in particular for the asker's dimension 9.
-/

namespace OMA.S_mo_53898

theorem main : ∀ n : ℕ, 9 ≤ n →
    ∀ F : Finset (AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3)),
      ∃ ψ : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3), ∀ φ ∈ F, ∀ g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
        ψ ≠ φ.compLinearMap (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  sorry

end OMA.S_mo_53898
