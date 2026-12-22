import Mathlib

namespace OMA.S_mo_135849

/--
In Emerton's example for the index of an omitted-prime Hecke algebra (`𝕋(23)` vs `𝕋^{{2}}(23)`),
the subring `ℤ[1 + √5]` has additive index `2` in `ℤ[(1 + √5) / 2]`.
-/
theorem main :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let R : Subring ℝ := Subring.closure {φ}
    let S : Subring ℝ := Subring.closure {1 + Real.sqrt 5}
    S ≤ R ∧ AddSubgroup.relIndex S.toAddSubgroup R.toAddSubgroup = 2 := by
  sorry

end OMA.S_mo_135849
