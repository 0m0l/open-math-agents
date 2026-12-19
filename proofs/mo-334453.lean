import OMAStatements.S_mo_334453
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334453.main := by
  intro Tile across
  rintro ⟨v, hv, h⟩
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  rcases h01 with h01 | h01 <;> rcases h02 with h02 | h02 <;> rcases h03 with h03 | h03 <;>
    rcases h12 with h12 | h12 <;> rcases h13 with h13 | h13 <;> rcases h23 with h23 | h23 <;>
    simp_all [hv.eq_iff]
