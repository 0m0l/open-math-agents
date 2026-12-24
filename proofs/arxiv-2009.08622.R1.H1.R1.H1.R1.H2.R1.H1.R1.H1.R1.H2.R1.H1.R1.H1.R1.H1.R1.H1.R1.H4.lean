import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @bigdegenenergy

open scoped nonZeroDivisors

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro A L _ _ _ _ _ _ R _ c hc
  have hx : IsIntegral A (c : L) := hc.tower_top
  have hxInv : IsIntegral A (↑(c⁻¹) : L) := by
    simpa only [Units.val_inv_eq_inv_val] using (hc.inv.tower_top : IsIntegral A (↑c : L)⁻¹)
  let r : R := ⟨c, hx⟩
  let rInv : R := ⟨↑c⁻¹, hxInv⟩
  apply Units.ext
  rw [coe_toPrincipalIdeal, Units.val_one]
  apply le_antisymm
  · exact FractionalIdeal.spanSingleton_le_iff_mem.mpr
      ((FractionalIdeal.mem_one_iff R⁰).mpr ⟨r, rfl⟩)
  · rw [← FractionalIdeal.spanSingleton_one]
    apply FractionalIdeal.spanSingleton_le_iff_mem.mpr
    refine (FractionalIdeal.mem_spanSingleton R⁰).mpr ⟨rInv, ?_⟩
    rw [Algebra.smul_def]
    change (↑c⁻¹ : L) * ↑c = 1
    exact Units.inv_mul c
