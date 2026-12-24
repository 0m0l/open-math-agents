import OMAStatements.S_mo_377151
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_377151

theorem OMA.solution : type_of% @OMA.S_mo_377151.main := by
  constructor
  · intro V _ _ Eff Nef Amp hAdd hAmp
    dsimp only
    constructor
    · intro D hD E hE
      obtain ⟨A, hA, F, hF, rfl⟩ := hD
      exact ⟨A, hA, F + E, hAdd F hF E hE, add_assoc A F E⟩
    · intro D hD P hMax
      obtain ⟨A, hA, E, hE, rfl⟩ := hD
      have hDiff : (A + E) - A ∈ Eff := by
        simpa [add_comm A E] using hE
      exact ⟨A, hA, P - A, hMax A (hAmp hA) hDiff, by
        rw [add_comm A, sub_add_cancel]⟩
  · intro V _ _ I hSym r C a P hOrth hNegDef
    let N : V := ∑ i : Fin r, a i • C i
    change I (P + N) (P + N) ≤ I P P ∧
      (a ≠ 0 → I (P + N) (P + N) < I P P)
    have hPN : I P N = 0 := by
      simp [N, map_sum, hOrth]
    have hNP : I N P = 0 := (hSym N P).trans hPN
    have hExpand : I (P + N) (P + N) = I P P + I N N := by
      simp only [map_add, LinearMap.add_apply, hPN, hNP, add_zero, zero_add]
    rw [hExpand]
    by_cases hz : a = 0
    · subst a
      simp [N]
    · have hQuad : I N N = ∑ i : Fin r, ∑ j : Fin r, a i * a j * I (C i) (C j) := by
        simp only [N, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hSym (C j) (C i)]
      have hStrict : I N N < 0 := hQuad ▸ hNegDef a hz
      exact ⟨by simpa using add_le_add_left hStrict.le (I P P),
        fun _ => by simpa using add_lt_add_left hStrict (I P P)⟩
