import OMAStatements.S_oeis_a286015

open Finset OMA.S_oeis_a286015

-- Separate the offset for arbitrary lengths before reducing the indicator sum.
theorem OMA.solution : type_of% @OMA.S_oeis_a286015.main := fun n _ => sum_congr rfl fun j _ => by
  have h1 t k : partTotal t k = k*t + firstRow k := by simp [partTotal, firstRow, sum_add_distrib]
  simp only [h1, entry]
  split_ifs with h
  · obtain ⟨d, hd⟩ := h.2
    obtain rfl : n = (j+1)*d + firstRow (j+1) := by omega
    simp [add_comm]
    simp [firstRow, sum_range_succ, add_mul]
    omega
  · simp
    exact fun t _ e => h ⟨by omega, t, by omega⟩
