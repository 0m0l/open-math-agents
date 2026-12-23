import OMAStatements.S_mse_1731766

open OMA.S_mse_1731766

-- Robert Wilms notes the integer-time obstruction at https://math.stackexchange.com/a/3612145.
-- Choose the unit-speed runner. The other two speeds, 2 and 3, are coprime,
-- so each joint return puts this runner exactly n laps from the start.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1731766.main) := by
  intro h
  obtain ⟨n, -, d⟩ := h 3 (by decide) ![1, 2, 3] (by decide) (by decide) (by decide) 0
  have g : (Finset.univ.erase (0 : Fin 3)).gcd ![1, 2, 3] = 1 := by decide
  norm_num [returnTime, distToStart, g, round_natCast] at d
