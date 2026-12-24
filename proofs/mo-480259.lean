import OMAStatements.S_mo_480259
/-
Source: https://mathoverflow.net/questions/480259
Credit: @Kay0k1
Degree zero coefficient model over the integers: every compatible tower of finite coefficient lists has a unique integral formal power series lift. No spectrum level multiplication or coherence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_480259.main := by
  intro a h
  refine ⟨PowerSeries.mk (fun k => a (k+1) ⟨k, by omega⟩), ?_, ?_⟩
  · intro n i
    rw [PowerSeries.coeff_mk]
    exact h _ _ _ _ rfl
  · intro f hf
    ext k
    rw [PowerSeries.coeff_mk]
    exact hf (k+1) ⟨k, by omega⟩
