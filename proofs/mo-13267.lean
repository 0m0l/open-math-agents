import OMAStatements.S_mo_13267
import Mathlib

-- Credit: @xor2k (first proof using a rational basis)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/344138
-- Credit: @a458312 (direct equivalences and divisibility)

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_13267.main := by
  have h : #(ℝ →+ ℝ) = 2 ^ 𝔠 := by
    let e : (ℝ →+ ℝ) ≃ (ℝ →ₗ[ℚ] ℝ) :=
      ⟨AddMonoidHom.toRatLinearMap, LinearMap.toAddMonoidHom, fun _ => rfl, fun _ => rfl⟩
    let b := Module.Basis.ofVectorSpace ℚ ℝ
    rw [mk_congr e, ← mk_congr (b.constr ℚ (M' := ℝ)).toEquiv,
        ← power_def, mk_real, b.mk_eq_rank'', Real.rank_rat_real,
        power_self_eq aleph0_le_continuum]
  refine ⟨?_, h, h.symm ▸ cantor _⟩
  intro f
  ext x
  let n : ℤ := |f x| + 1
  obtain ⟨y, hy⟩ := DivisibleBy.surjective_smul ℝ ℤ (show n ≠ 0 by unfold n; positivity) x
  apply Int.eq_zero_of_abs_lt_dvd (show n ∣ f x from ⟨f y, ?_⟩) (by unfold n; omega)
  rw [← smul_eq_mul, ← map_zsmul]
  exact congrArg f hy.symm
