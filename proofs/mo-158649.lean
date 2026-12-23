import OMAStatements.S_mo_158649

open CategoryTheory Abelian OMA.S_mo_158649

theorem OMA.solution : type_of% @OMA.S_mo_158649.main := by
  intro C _ _ _ _ X q _ b hb p
  have aux : ∀ {Y Z : C} {q : ℕ} {c : Ext Y Z q}, Admissible X c →
      ∀ (p r : ℕ) (h : q + p = r),
        Function.Surjective (fun a : Ext Z X p => c.comp a h) ∧
        (0 < p → ∀ a : Ext Z X p, c.comp a h = 0 → a = 0) := by
    intro Y Z q c hc
    induction hc with
    | start W =>
      intro p r h
      obtain rfl : p = r := by omega
      exact ⟨fun y => ⟨y, Ext.mk₀_id_comp y⟩, fun _ a ha => by rwa [Ext.mk₀_id_comp] at ha⟩
    | @step S hS van W q a _ ih =>
      intro p r h
      have h' : 1 + (q + p) = r := by omega
      constructor
      · intro y
        have : Subsingleton (Ext S.X₂ X r) := (show q + p + 1 = r by omega) ▸ van (q + p)
        obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₃ hS X y (Subsingleton.elim _ _) h'
        obtain ⟨x, hx⟩ := (ih p (q + p) rfl).1 u
        exact ⟨x, by dsimp only at hx ⊢; rw [Ext.comp_assoc hS.extClass a x rfl rfl (by omega), hx, hu]⟩
      · intro hp x hx
        rw [Ext.comp_assoc hS.extClass a x rfl rfl (by omega)] at hx
        obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ hS X (a.comp x rfl) h' hx
        have : Subsingleton (Ext S.X₂ X (q + p)) := (show q + p - 1 + 1 = q + p by omega) ▸ van (q + p - 1)
        rw [Subsingleton.elim z 0, Ext.comp_zero] at hz
        exact (ih p (q + p) rfl).2 hp x hz.symm
  have ⟨hs, hk⟩ := aux hb p (p + q) (by omega)
  refine ⟨hs, fun hp x₁ x₂ hx => sub_eq_zero.mp (hk hp (x₁ - x₂) ?_)⟩
  dsimp only at hx
  rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hx, add_neg_cancel]
