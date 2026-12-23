import OMAStatements.S_mo_13267
import Mathlib

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_13267.main := by
  have key : #(ℝ →+ ℝ) = 2 ^ 𝔠 := by
    let b := Module.Basis.ofVectorSpace ℚ ℝ
    have hι : #(Module.Basis.ofVectorSpaceIndex ℚ ℝ) = 𝔠 := by
      rw [b.mk_eq_rank'', Real.rank_rat_real]
    have hpow : (𝔠 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) = 2 ^ (𝔠 : Cardinal.{0}) :=
      Cardinal.power_self_eq Cardinal.aleph0_le_continuum
    apply le_antisymm
    · calc #(ℝ →+ ℝ) ≤ #(ℝ → ℝ) := Cardinal.mk_le_of_injective DFunLike.coe_injective
        _ = 2 ^ 𝔠 := by
          rw [← Cardinal.power_def, Cardinal.mk_real, hpow]
    · calc (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0})
          = #(Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ) := by
            rw [← Cardinal.power_def, Cardinal.mk_real, hι, hpow]
        _ ≤ #(ℝ →+ ℝ) := by
          refine Cardinal.mk_le_of_injective
            (f := fun g => (b.constr ℚ g).toAddMonoidHom) ?_
          intro g h hgh
          apply (b.constr ℚ).injective
          ext x
          exact DFunLike.congr_fun hgh x
  refine ⟨?_, key, ?_⟩
  · intro f
    ext x
    have hm : ((((f x).natAbs + 1 : ℕ)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h : f x = (((f x).natAbs + 1 : ℕ) : ℤ) * f (x / (((f x).natAbs + 1 : ℕ) : ℝ)) := by
      rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hm]
    have hd : (((f x).natAbs + 1 : ℕ) : ℤ) ∣ f x := ⟨_, h⟩
    exact Int.eq_zero_of_abs_lt_dvd hd (by rw [Int.abs_eq_natAbs]; omega)
  · rw [key]
    exact Cardinal.cantor _
