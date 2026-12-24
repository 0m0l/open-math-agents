import OMAStatements.S_mo_93135
import Mathlib.Tactic.FieldSimp

theorem OMA.solution : type_of% @OMA.S_mo_93135.main := by
  intro V _ _ _ Γ A _ _ d hd hreg _
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsumA_nat : ∑ v : V, A.degree v = 2 * A.edgeFinset.card :=
    A.sum_degrees_eq_twice_card_edges
  have hsumG_nat : ∑ v : V, Γ.degree v = 2 * Γ.edgeFinset.card :=
    Γ.sum_degrees_eq_twice_card_edges
  have hsumG_d : ∑ v : V, Γ.degree v = Fintype.card V * d := by
    simp [hreg]
  have hG_edges : (2 : ℝ) * (Γ.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    have hnat : 2 * Γ.edgeFinset.card = Fintype.card V * d := hsumG_nat.symm.trans hsumG_d
    exact_mod_cast hnat
  have hG_ne : (Γ.edgeFinset.card : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hG_edges
    exact mul_ne_zero hV_ne hd_ne hG_edges.symm
  have hsumA : ∑ v : V, (A.degree v : ℝ) = 2 * (A.edgeFinset.card : ℝ) := by
    exact_mod_cast hsumA_nat
  have hLHS : ∑ v : V, (A.degree v : ℝ) / (Γ.degree v : ℝ) =
      (∑ v : V, (A.degree v : ℝ)) / (d : ℝ) := by
    simp_rw [hreg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hLHS, hsumA]
  field_simp [hV_ne, hd_ne, hG_ne]
  rw [mul_right_comm (2 : ℝ), hG_edges, mul_right_comm]
