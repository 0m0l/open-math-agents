import OMAStatements.S_mo_451503
import Mathlib

/-!
Each coordinate is at least c/√n ≥ 0, so its square is at least c²/n; summing n of them gives c².
The constant point c/√n attains equality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_451503.main := by
  intro n hn c hc
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hsp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have key : ∑ _i : Fin n, (c / Real.sqrt n) ^ 2 = c ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, hs]
    field_simp
  refine ⟨fun x hx => ?_, ⟨fun _ => c / Real.sqrt n, fun _ => rfl, key⟩⟩
  rw [← key]
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (div_nonneg hc hsp.le) (hx i) 2
