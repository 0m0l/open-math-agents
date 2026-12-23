import Mathlib

/-!
# A non-admissible variation of mixed Hodge structure

Source: https://mathoverflow.net/questions/509695

The question asks for an explicit non-admissible variation of mixed Hodge structure on a
smooth open variety, even a curve, and asks how admissibility relates to the local system.
We exhibit a non-admissible variation and an admissible variation on the complex affine
line with the same underlying rational local system and weight filtration.

We use variations of the form `0 → ℚ(1) → V → ℚ(0) → 0` with the constant local system
`ℚ e₀ ⊕ ℚ e₁` and the trivial flat connection. The weight filtration is zero below weight
`-2`, the line `ℚ e₁` at weights `-2` and `-1`, and the full space at weights `0` and
above. The Hodge filtration is zero above degree `0`, the line `ℂ(e₀ + f(z)e₁)` in degree
`0`, and the full space in degrees `-1` and below. On the weight-graded pieces this
induces the fixed polarizable Tate structures of types `(-1,-1)` and `(0,0)`. The only
nontrivial Hodge line is holomorphic exactly when `f` is, and Griffiths transversality
holds since `F⁻¹` is the full bundle.

Compactify the affine line by adding infinity, with coordinate `t = 1/z` there. The
Deligne extension is trivial and the monodromy logarithm is zero, so the relative
monodromy filtration is the weight filtration itself. Admissibility requires that the
extended Hodge filtration have locally free double graded pieces. In this case the
extended `F⁰` must project isomorphically onto the weight-zero quotient, just as it does
on the affine line. Indeed, the cokernel of the projection is the degree `-1` Hodge
graded piece of the weight-zero quotient. It vanishes off the boundary, so local freeness
forces it to vanish at the boundary too. The extended line thus has a unique generator
with `e₀` coefficient `1`. Conversely, a holomorphic extension of the coefficient of
`e₁` gives such a line and the two unchanged Tate graded pieces. This gives the
admissibility condition below in normalized coordinates.
-/

namespace OMA.S_mo_509695

/-- A variation with the fixed local system and Tate filtration described above.
`period` is the `e₁` coefficient of the normalized generator of `F⁰`. -/
structure TateVariation where
  period : ℂ → ℂ
  holomorphic : Differentiable ℂ period

open Filter
open scoped Topology

/-- The normalized Hodge line extends holomorphically in the chart at infinity. -/
def TateVariation.Admissible (V : TateVariation) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (fun t : ℂ => V.period t⁻¹) =ᶠ[𝓝[≠] 0] g

/-- The period `z` gives a non-admissible variation. The period `0` gives an
admissible variation on the same filtered rational local system. -/
theorem main :
    ∃ bad good : TateVariation,
      (∀ z : ℂ, bad.period z = z ∧ good.period z = 0) ∧
        ¬ bad.Admissible ∧ good.Admissible := by
  sorry

end OMA.S_mo_509695
