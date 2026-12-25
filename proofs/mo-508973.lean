import OMAStatements.S_mo_508973

/-!
Source: https://mathoverflow.net/questions/508973
Credit: @Kay0k1

SNC valuation model for a blowup of a two-component stratum where the moduli part descends. The exceptional coefficient is a+b-1. Its inequality is redundant for every section, and the unit test detects exactly the non-klt threshold. Not general resolution independence.
-/

open OMA.S_mo_508973

theorem OMA.solution : type_of% @OMA.S_mo_508973.main := by
  intro a b u v w hw
  have cut (x : ℝ) (m : ℤ) : m ≥ ⌊x⌋ ↔ x < (m : ℝ)+1 := by
    rw [ge_iff_le, ← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    rfl
  simp only [cut, Int.cast_zero, zero_add]
  have hh : (u : ℝ) + v ≤ w := by exact_mod_cast hw
  exact ⟨⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by linarith [h.1,h.2]⟩⟩, trivial⟩
