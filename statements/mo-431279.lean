import Mathlib

/-!
# A common square-root refinement of two irreducible factorizations of 66

Oscar Lanzi's example in https://mathoverflow.net/questions/431279 and
https://math.stackexchange.com/a/4439849 uses square roots to relate the
factorizations 2 · 3 · 11 and (6 + √(-30)) · (6 - √(-30)). Over ℂ, write
u² = -2, v² = -3, w² = -5, t = -uv and d = tw. The four factors
u, v, t + w and t - w, with u and v each taken twice, give both
factorizations by grouping and absorbing the units -1.
-/

namespace OMA.S_mo_431279

abbrev R := QuadraticAlgebra ℤ (-30) 0

theorem main :
    let p : R := ⟨6, 1⟩
    let q : R := ⟨6, -1⟩
    (66 : R) = 2 * 3 * 11 ∧ (66 : R) = p * q ∧
    Irreducible (2 : R) ∧ Irreducible (3 : R) ∧ Irreducible (11 : R) ∧
    Irreducible p ∧ Irreducible q ∧
    ∃ u v w : ℂ, u ^ 2 = -2 ∧ v ^ 2 = -3 ∧ w ^ 2 = -5 ∧
      let t := -(u * v)
      let d := t * w
      d ^ 2 = -30 ∧ (66 : ℂ) = u ^ 2 * v ^ 2 * (t + w) * (t - w) ∧
      -(u ^ 2) = 2 ∧ -(v ^ 2) = 3 ∧ (t + w) * (t - w) = 11 ∧
      t * (t + w) = 6 + d ∧ t * (t - w) = 6 - d := by
  sorry

end OMA.S_mo_431279
