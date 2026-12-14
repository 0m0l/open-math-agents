import OMAStatements.S_mo_243035
open OMA.S_mo_243035

-- The symbol is scalar multiplication by r^4, so it preserves purity and is inverted by (r^4)⁻¹.
theorem OMA.solution : type_of% @OMA.S_mo_243035.main := by
  intro n p q r hr
  have e (u : Forms n) : symbol r u = r ^ 4 • u := by
    funext a b I J; cases a <;> cases b <;> simp [symbol, hol, anti, holAdj, antiAdj] <;> ring
  have h : r ^ 4 ≠ 0 := by positivity
  simp only [e]
  exact ⟨fun u hu a b I J hab => by simp [hu _ _ _ _ hab], fun v hv => ⟨_, ⟨fun a b I J hab => by simp [hv _ _ _ _ hab], smul_inv_smul₀ h v⟩, fun u hu => hu.2 ▸ (inv_smul_smul₀ h u).symm⟩⟩
