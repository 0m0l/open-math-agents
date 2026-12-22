import OMAStatements.S_mo_299047

open OMA.S_mo_299047 in
theorem OMA.solution : type_of% @OMA.S_mo_299047.main := by
  intro k A B _ _ _ _ _ P Q F G H _ haug hprod hdiff
  have hHs : square P ≤ (square Q).comap H := by
    apply Submodule.mul_le.mpr
    intro m hm n hn
    change H (m * n) ∈ square Q
    rw [hprod]
    apply (square Q).add_mem
    · apply Submodule.mul_mem_mul (show H m ∈ ideal Q from haug m)
      exact (G.augmented n).trans hn
    · apply Submodule.mul_mem_mul _ (show H n ∈ ideal Q from haug n)
      exact (F.augmented (P.parity m)).trans ((P.evenAug m).trans hm)
  funext z
  refine Quotient.inductionOn z ?_
  intro x
  apply Quotient.sound
  change F.f x.val - G.f x.val ∈ bounds Q
  rw [hdiff, add_comm]
  exact Submodule.add_mem_sup (hHs x.property.2) ⟨H x.val, haug x.val, rfl⟩
