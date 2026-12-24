import OMAStatements.S_mo_42284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42284.main := by
  intro R k _ _ _ _ _ r σ hσ hr ⟨x, hx⟩
  have hu0 : x - σ x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hsu : σ (x - σ x) = -(x - σ x) := by simp [hσ]
  have hru : r (x - σ x) = 0 := by simp [hr]
  have h2 : σ 2 = 2 := map_ofNat σ 2
  refine ⟨x - σ x, hu0, hru, pow_ne_zero 2 (mul_ne_zero two_ne_zero hu0), ?_, ?_, ?_⟩
  · intro p
    simp only [OMA.S_mo_42284.F, map_add, map_mul, hσ, hsu]
    ext <;> simp <;> ring
  · intro p
    simp only [OMA.S_mo_42284.F, OMA.S_mo_42284.T, map_add, map_mul, hsu, h2]
    ext <;> simp <;> ring
  · refine ⟨(1,0), (1, x - σ x), (1,0), (0,1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_42284.red]
    · simp [OMA.S_mo_42284.red, hru]
    · simp [OMA.S_mo_42284.F, hu0]
    · simp only [OMA.S_mo_42284.F, map_one, hsu]
      intro h
      have := congrArg Prod.snd h
      simp at this
      rcases this with h | h
      · exact hu0 h
      · exact hx (sub_eq_zero.mp h)
    · simp [OMA.S_mo_42284.F, OMA.S_mo_42284.proportional]
    · simp [OMA.S_mo_42284.F, OMA.S_mo_42284.proportional, hσ]
    · simp [OMA.S_mo_42284.red]
    · simp [OMA.S_mo_42284.red]
    · simp [OMA.S_mo_42284.red, OMA.S_mo_42284.proportional]
