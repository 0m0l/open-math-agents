import OMAStatements.S_mo_185349
import Mathlib.Tactic

/-!
# Disproof for MathOverflow 185349

Refutes the proposed height lower bound on `F(x, y, z) = x^4 + y^4 - z^4` along nonzero values
by evaluating along the family `(x, y, z) = (m, 1, m)` (`m ≥ 1`), where `F(m, 1, m) = 1 ≠ 0`
and `H(m, 1, m) = m`, contradicting `c * g(H(m, 1, m)) ≤ 1` when `c > 0` and `g → ∞`.
-/

/-- Evaluating `x^4 + y^4 - z^4` along `(m, 1, m)` (`m ≥ 1`) keeps `|F| = 1` while
`H(m, 1, m) = m`, refuting any bound `c * g(H) ≤ |F|` with `c > 0` and `g → atTop`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349.main) := by
  rintro ⟨c, hc_pos, g, hg_top, hbd⟩
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hg_top (2 / c)
  let m : ℕ := max M 1
  have hm_ge : M ≤ m := le_max_left _ _
  have hm_pos : 1 ≤ m := le_max_right _ _
  have hg_m : 2 / c ≤ g m := hM m hm_ge
  have hneq : ((m : ℤ) ^ 4 + (1 : ℤ) ^ 4 - (m : ℤ) ^ 4) ≠ 0 := by omega
  have hH : OMA.S_mo_185349.H (m : ℤ) 1 (m : ℤ) = m := by
    unfold OMA.S_mo_185349.H
    simp [hm_pos]
  have hspec := hbd (m : ℤ) 1 (m : ℤ) hneq
  rw [hH] at hspec
  have hval : |((((m : ℤ) ^ 4 + (1 : ℤ) ^ 4 - (m : ℤ) ^ 4 : ℤ) : ℝ))| = 1 := by
    push_cast
    norm_num
  rw [hval] at hspec
  have hmul : 2 ≤ c * g m := by
    calc
      2 = c * (2 / c) := by field_simp [hc_pos.ne']
      _ ≤ c * g m := mul_le_mul_of_nonneg_left hg_m hc_pos.le
  linarith
