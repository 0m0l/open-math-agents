import OMAStatements.S_mo_135826

-- Keep the let-bound correction C, get the residual identity from map_add and hR,
-- and bound the correction with ContinuousLinearMap.le_of_opNorm_le_of_le.
theorem OMA.solution : type_of% @OMA.S_mo_135826.main := by
  intro E F _ _ _ _ T u A V R M hM hV hV0 hR hRA hD C
  have e h : R h (C h) = R h (A h) := (map_add _ _ _).trans (by rw [hR, add_zero])
  exact ⟨by simp [C, hV0], e, by simpa [e], fun N => let ⟨K, hK, b⟩ := hD N;
    ⟨M * K, mul_nonneg hM hK, fun h p q t ht => by
      simpa [C, mul_assoc] using (V h t).le_of_opNorm_le_of_le (hV h t ht) (b h p q)⟩⟩
