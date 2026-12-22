import Mathlib

/-!
# Fixed points of a 4-cycle on Elkies' S₄-model of the Klein quartic

Source: https://mathoverflow.net/questions/200172, comments on the question by the asker. They
recall Elkies' `S₄`-model of the Klein quartic,
`Q : x^4 + y^4 + z^4 + a (x^2y^2 + x^2z^2 + y^2z^2) = 0` with `a = 3(-1 + √-7)/2`, on which `S₄`
acts by signed permutation matrices (modulo `±1`), and argue that there is no `S₄`-equivariant
embedding of `Q` into `ℝ^3` with the cube action, because a 4-cycle `σ` fixes no point of `Q`
while `σ^2` fixes four of them.

Conventions: `s` is a square root of `-7` in `ℂ` (either one), `a s = 3(-1 + s)/2`, and `F s` is
the quartic form above. The 4-cycle is the signed permutation matrix `σ(x,y,z) = (y,-x,z)` (a
quarter turn about the `z`-axis), so `σ^2 = diag(-1,-1,1)`. A point `(x:y:z)` of `ℂP^2` is a
nonzero vector up to scaling, and it is fixed by a matrix `g` when `g v = λ v` for some `λ ∈ ℂ`.

Stated here: (i) `F s` is invariant under `σ`; (ii) `σ` fixes no point of `Q`; (iii) the points of
`Q` fixed by `σ^2` are exactly the points `(1 : t : 0)` with `t^4 + a t^2 + 1 = 0`, and there are
exactly four such `t`, so `σ^2` fixes exactly four points of `Q`.

Credit: @yhay81

Not stated: the full `S₄`-action, the non-existence of an equivariant embedding into `ℝ^3`, and
the question's own ask (a nice map of the quartic to `ℝ^3`).
-/

namespace OMA.S_mo_200172

/-- The coefficient `a = 3(-1 + s)/2`, where `s^2 = -7`. -/
noncomputable def a (s : ℂ) : ℂ := 3 * (-1 + s) / 2

/-- Elkies' quartic form. -/
noncomputable def F (s x y z : ℂ) : ℂ :=
  x ^ 4 + y ^ 4 + z ^ 4 + a s * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2)

theorem main : ∀ s : ℂ, s ^ 2 = -7 →
    (∀ x y z : ℂ, F s y (-x) z = F s x y z) ∧
    (¬ ∃ x y z l : ℂ, (x, y, z) ≠ (0, 0, 0) ∧ F s x y z = 0 ∧
        y = l * x ∧ -x = l * y ∧ z = l * z) ∧
    (∀ x y z l : ℂ, (x, y, z) ≠ (0, 0, 0) → F s x y z = 0 →
        -x = l * x → -y = l * y → z = l * z →
        z = 0 ∧ x ≠ 0 ∧ (y / x) ^ 4 + a s * (y / x) ^ 2 + 1 = 0) ∧
    (∀ t : ℂ, t ^ 4 + a s * t ^ 2 + 1 = 0 → F s 1 t 0 = 0) ∧
    {t : ℂ | t ^ 4 + a s * t ^ 2 + 1 = 0}.ncard = 4 := by
  sorry

end OMA.S_mo_200172
