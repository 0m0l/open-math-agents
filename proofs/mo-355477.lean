import OMAStatements.S_mo_355477
import Mathlib

open OMA.S_mo_355477

theorem OMA.solution : type_of% @OMA.S_mo_355477.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F; cases F <;> norm_num [kodairaLCT]
  · intro q m hq hm
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hm_ge : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    refine ⟨(div_le_iff₀ hm_pos).mpr (by nlinarith), ?_⟩
    rw [div_lt_iff₀ hm_pos]
    constructor
    · intro hlt
      have h1 : (1 : ℚ) < (m : ℚ) := by nlinarith
      have h1n : 1 < m := by exact_mod_cast h1
      omega
    · intro h2
      have h2q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2
      nlinarith
  · intro l₁ l₂ h1p h1l h2p h2l
    exact ⟨by linarith, by linarith, by constructor <;> intro h <;> linarith⟩
  · norm_num [kodairaLCT, kodairaEuler]
