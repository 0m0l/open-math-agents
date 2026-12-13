import OMAStatements.S_mo_291727

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_291727.main := by
  intro P Zp Z R h₁ h₂ hZ _ hprod hres
  dsimp only
  have hcancel : (fun p => (Zp p 1)⁻¹ * (Zp p 1 / Zp p 2)) =
      (fun p => (Zp p 2)⁻¹) := by
    funext p
    rw [div_eq_mul_inv, inv_mul_cancel_left₀ (h₁ p)]
  rw [hcancel]
  have hinv := hprod.inv₀ hZ
  refine ⟨hinv, ?_, ?_, ?_⟩
  · rw [hinv.tprod_eq, div_eq_mul_inv]
  · rw [hinv.tprod_eq]
    simpa only [div_eq_mul_inv, mul_assoc] using hres.div_const (Z 2)
  · intro p
    rw [congrFun hcancel p, ← one_div]
    exact (div_left_inj' (h₂ p)).trans eq_comm
