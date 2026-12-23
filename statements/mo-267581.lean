import Mathlib

/-!
# Singular members of the Dwork families

Source: https://mathoverflow.net/questions/267581 (question body). The question uses the Dwork
families `x₁^4 + x₂^4 + x₃^4 + x₄^4 = 4λ x₁x₂x₃x₄` (quartic K3 surfaces) and
`x₁^6 + ⋯ + x₆^6 = 6λ x₁⋯x₆` (sextic Calabi–Yau fourfolds), whose periods give the
hypergeometric functions in the question. The question itself does not state when a member of
these families is a singular hypersurface; this is the standard fact behind using them as
families of smooth K3 / Calabi–Yau varieties, stated here for every degree `n ≥ 2` (so for both
`n = 4` and `n = 6`).

Conventions: for `x : Fin n → ℂ`, `F(x) = Σ xᵢ^n - nλ Π xᵢ`, whose partial derivative in `xᵢ` is
`n xᵢ^(n-1) - nλ Π_{j ≠ i} xⱼ`. A point of `ℂP^(n-1)` is a nonzero vector up to scaling, and it is
a singular point of `F = 0` when `F` and all its partial derivatives vanish there.

Claim: the hypersurface `F = 0` has a singular point exactly when `λ^n = 1`.

Credit: @yhay81

Not stated: the question's use of the words singular K3 surface (Picard number 20, a different
notion), the hypergeometric and `1/π` formulas, and the question's own ask.
-/

namespace OMA.S_mo_267581

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ l : ℂ,
    (∃ x : Fin n → ℂ, x ≠ 0 ∧ ∑ i, x i ^ n = n * l * ∏ i, x i ∧
      ∀ i, (n : ℂ) * x i ^ (n - 1) = n * l * ∏ j ∈ Finset.univ.erase i, x j) ↔ l ^ n = 1 := by
  sorry

end OMA.S_mo_267581
