import Mathlib

/-!
# A one-parameter family of lines on the Fermat quintic threefold

Source: https://mathoverflow.net/questions/156594, comment on the question by Sasha Anan'in. For
the Fermat quintic `x₁^5 + ⋯ + x₅^5 = 0` in `ℂP^4` the comment gives the well-known construction:
take `u` with `u^5 + 1 = 0` and a point `p = [p₀,p₁,p₂]` on the plane curve
`p₀^5 + p₁^5 + p₂^5 = 0`; then `f_p : [y₀,y₁] ↦ [p₀y₀, p₁y₀, p₂y₀, uy₁, y₁]` gives a family of
maps `ℂP^1 → Q` depending on the point `p` of the quintic curve.

Stated here: (i) every point in the image of `f_p` lies on the Fermat quintic; (ii) for
`p ≠ 0` the linear map `(y₀,y₁) ↦ (p₀y₀, p₁y₀, p₂y₀, uy₁, y₁)` is injective, so `f_p` is a
well-defined embedding of `ℂP^1` as a line; (iii) the parameter curve is infinite: there are
infinitely many points `(1, t, c)` on `p₀^5 + p₁^5 + p₂^5 = 0` (and such points with different `t`
are not proportional, so they give different lines).

Credit: @yhay81

Not stated: the question's own ask about degree-2 equivariant embeddings into a general quintic.
-/

namespace OMA.S_mo_156594

theorem main :
    (∀ u p₀ p₁ p₂ y₀ y₁ : ℂ, u ^ 5 = -1 → p₀ ^ 5 + p₁ ^ 5 + p₂ ^ 5 = 0 →
      (p₀ * y₀) ^ 5 + (p₁ * y₀) ^ 5 + (p₂ * y₀) ^ 5 + (u * y₁) ^ 5 + y₁ ^ 5 = 0) ∧
    (∀ u p₀ p₁ p₂ : ℂ, (p₀, p₁, p₂) ≠ (0, 0, 0) →
      Function.Injective (fun y : ℂ × ℂ =>
        ![p₀ * y.1, p₁ * y.1, p₂ * y.1, u * y.2, y.2])) ∧
    {p : ℂ × ℂ | 1 + p.1 ^ 5 + p.2 ^ 5 = 0}.Infinite := by
  sorry

end OMA.S_mo_156594
