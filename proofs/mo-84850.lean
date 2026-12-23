import OMAStatements.S_mo_84850

open OMA.S_mo_84850

theorem OMA.solution : type_of% @OMA.S_mo_84850.main := by
  intro V G _ _ Γ _ hE
  obtain ⟨e⟩ := hE
  constructor
  · rintro ⟨-, h2⟩ a b
    have hne : e.val.1 ≠ e.val.2 := ne_of_gt e.property.1
    have key := congrFun (h2 (fun x => if x = e.val.2 then a⁻¹ else 1)
      (fun x => if x = e.val.1 then b else 1) 1) e
    simp only [shift, Pi.mul_apply, if_neg hne, if_neg hne.symm,
      Pi.one_apply, mul_one, one_mul, inv_one, ↓reduceIte, inv_inv] at key
    exact key.symm
  · intro H
    refine ⟨fun f => funext fun e => ?_, fun g h f => funext fun e => ?_⟩
    · simp [shift]
    · simp only [shift, Pi.mul_apply, mul_inv_rev, mul_assoc]
      congr 1
      rw [← mul_assoc (h e.val.1) (h e.val.2)⁻¹, ← mul_assoc (h e.val.1 * (h e.val.2)⁻¹),
        H (h e.val.1 * (h e.val.2)⁻¹) (g e.val.2)⁻¹]
      simp only [mul_assoc]
