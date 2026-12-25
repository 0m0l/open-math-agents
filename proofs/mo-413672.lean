import OMAStatements.S_mo_413672
import Mathlib

open Polynomial OMA.S_mo_413672

private lemma macMahon4_decomp : ∃ Q : Polynomial ℤ,
    macMahon4 = 1 + X + 3 * X ^ 2 + 6 * X ^ 3 + 13 * X ^ 4 + X ^ 5 * Q := by
  refine ⟨18 + 26 * X + 45 * X ^ 2 + 54 * X ^ 3 + 71 * X ^ 4 + 65 * X ^ 5 +
    93 * X ^ 6 + 72 * X ^ 7 + 60 * X ^ 8 + 36 * X ^ 9 + 36 * X ^ 10, ?_⟩
  unfold macMahon4
  ring

theorem OMA.solution : type_of% @OMA.S_mo_413672.main := by
  obtain ⟨Q, hQ⟩ := macMahon4_decomp
  have hkill : ∀ (P : Polynomial ℤ) (k : ℕ), k < 5 → (X ^ 5 * P).coeff k = 0 := by
    intro P k hk
    rw [coeff_X_pow_mul']
    exact if_neg (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c
    exact ⟨sub_self _, fun hc => ⟨by omega, by omega⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hQ] <;>
      simp only [coeff_add, coeff_one, coeff_X,
        hkill Q 0 (by decide), hkill Q 1 (by decide), hkill Q 2 (by decide),
        hkill Q 3 (by decide), hkill Q 4 (by decide)] <;>
      norm_num
  · dsimp only
    have hcomp : macMahon4.comp (-X) =
        1 - X + 3 * X ^ 2 - 6 * X ^ 3 + 13 * X ^ 4 + X ^ 5 * (-(Q.comp (-X))) := by
      rw [hQ]
      simp only [add_comp, mul_comp, one_comp, X_comp, pow_comp, ofNat_comp]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hcomp] <;>
      simp only [coeff_add, coeff_sub, coeff_one, coeff_X, mul_neg, coeff_neg,
        hkill (Q.comp (-X)) 0 (by decide), hkill (Q.comp (-X)) 1 (by decide),
        hkill (Q.comp (-X)) 2 (by decide), hkill (Q.comp (-X)) 3 (by decide),
        hkill (Q.comp (-X)) 4 (by decide), neg_zero] <;>
      norm_num
  · intro K _
    have hf : Module.finrank K ((Fin 6 → K) →ₗ[K] (Fin 3 → K)) = 18 := by
      rw [Module.finrank_linearMap, Module.finrank_fin_fun, Module.finrank_fin_fun]
    refine ⟨by decide, by decide, hf, by omega⟩
