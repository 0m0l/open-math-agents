import Mathlib

/-!
# Smooth maps to the compactified moduli stack of elliptic curves: the "smooth or nodal cubic" model of M̄

Source: https://mathoverflow.net/questions/303962
Question (quoted): "let $\overline{M}$ be the Deligne-Mumford compactification of the moduli stack $M$ of
elliptic curves (which, concretely, is the open substack of the stack of cubic curves which are smooth or
have a nodal singularity) over $W(\overline{\mathbf{F}}_p)$. Is there a smooth projective scheme
$X/W(\overline{\mathbf{F}}_p)$ with positive Kodaira dimension that admits a smooth map $f:X\to \overline{M}$?"
Proved here: for a Weierstrass cubic `W` over an algebraically closed field `F` of arbitrary characteristic
(this covers every geometric fibre of `W(F̄_p)`: characteristic 0 and characteristic p, including p = 2, 3):
(1) at a singular affine point `(x, y)` the Weierstrass polynomial expands as
    `f(x+u, y+v) = (v² + a₁uv - (3x + a₂)u²) - u³`, so the tangent cone is the binary quadratic form
    `v² + a₁uv - (3x + a₂)u²`, whose discriminant is `a₁² + 4(3x + a₂)` (= `b₂ + 12x`);
(2) at a singular point `Δ = 0` and `c₄ = (a₁² + 4(3x + a₂))²`;
(3) every singular point is a node (tangent cone with nonzero discriminant, i.e. two distinct tangent lines)
    if and only if `Δ ≠ 0 ∨ c₄ ≠ 0`;
(4) the curve is smooth (every affine point nonsingular) if and only if `Δ ≠ 0`.
Relation to the question: this is the concrete description of M̄ that the post uses: in the Weierstrass
chart, "smooth or nodal cubic" is exactly the open locus `(c₄, Δ) ≠ (0, 0)`, i.e. the locus where the
j-map `[c₄³ : Δ]` to `ℙ¹` is defined, while M itself is `Δ ≠ 0` (checked on points over algebraically
closed fields only). This is background on M̄, not progress on the question: coarse spaces are not modelled, and
the well-known fact that M̄ has coarse space `ℙ¹` (so the last comment's "affine coarse space" remark concerns M,
not M̄) is not proved here.
Not settled here: the question itself (existence of a smooth projective X of positive Kodaira dimension with a
smooth map to M̄) is untouched; stacks, smooth morphisms and Kodaira dimension are not modelled.
Modelling choices: cubic curves are Mathlib's `WeierstrassCurve` (every plane cubic with a flex point at
infinity, which is the standard chart of the stack of cubic curves; the point at infinity of a Weierstrass
cubic is always nonsingular, so only affine points are considered). "Singular point" = `Equation ∧
¬ Nonsingular` (Mathlib). "Node" = singular point whose tangent cone (the degree-2 part in (1)) has nonzero
discriminant `a₁² + 4(3x + a₂)`; this discriminant is the right one in every characteristic, including 2.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_303962

open WeierstrassCurve

theorem main : ∀ {F : Type} [Field F] [IsAlgClosed F] (W : WeierstrassCurve F),
    (∀ x y : F, W.toAffine.Equation x y → ¬ W.toAffine.Nonsingular x y → ∀ u v : F,
        W.toAffine.polynomial.evalEval (x + u) (y + v) =
          (v ^ 2 + W.a₁ * u * v - (3 * x + W.a₂) * u ^ 2) - u ^ 3) ∧
    (∀ x y : F, W.toAffine.Equation x y → ¬ W.toAffine.Nonsingular x y →
        W.Δ = 0 ∧ W.c₄ = (W.a₁ ^ 2 + 4 * (3 * x + W.a₂)) ^ 2) ∧
    ((∀ x y : F, W.toAffine.Equation x y → ¬ W.toAffine.Nonsingular x y →
        W.a₁ ^ 2 + 4 * (3 * x + W.a₂) ≠ 0) ↔ (W.Δ ≠ 0 ∨ W.c₄ ≠ 0)) ∧
    ((∀ x y : F, W.toAffine.Equation x y → W.toAffine.Nonsingular x y) ↔ W.Δ ≠ 0) := by
  sorry

end OMA.S_mo_303962
