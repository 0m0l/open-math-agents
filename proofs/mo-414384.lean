import OMAStatements.S_mo_414384

open OMA.S_mo_414384 List

namespace OMA.P_mo_414384

def ev : F → Prop
  | .atom _ => True
  | .bot => False
  | .top => True
  | .neg a => ¬ ev a
  | .conj a b => ev a ∧ ev b
  | .disj a b => ev a ∨ ev b

def V (Γ Δ : List F) : Prop := (∀ a ∈ Γ, ev a) → ∃ b ∈ Δ, ev b

theorem sound {Γ Δ : List F} (h : PK Γ Δ) : V Γ Δ := by
  induction h with
  | bot => intro h; exact absurd (h _ (mem_singleton_self _)) (by simp [ev])
  | top => intro _; exact ⟨_, mem_singleton_self _, by simp [ev]⟩
  | id n => intro _; exact ⟨_, mem_singleton_self _, by simp [ev]⟩
  | exL p _ ih =>
    intro hΓ; exact ih (fun a ha => hΓ a (p.mem_iff.mp ha))
  | exR p _ ih =>
    intro hΓ; obtain ⟨b, hb, he⟩ := ih hΓ; exact ⟨b, p.mem_iff.mp hb, he⟩
  | wkL _ ih =>
    intro hΓ; exact ih (fun a ha => hΓ a (mem_cons_of_mem _ ha))
  | wkR _ ih =>
    intro hΓ; obtain ⟨b, hb, he⟩ := ih hΓ; exact ⟨b, mem_cons_of_mem _ hb, he⟩
  | ctrL _ ih =>
    intro hΓ; apply ih; intro x hx; simp only [mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hΓ _ (mem_cons_self ..)
    · exact hΓ _ (mem_cons_self ..)
    · exact hΓ _ (mem_cons_of_mem _ hx)
  | ctrR _ ih =>
    intro hΓ; obtain ⟨b, hb, he⟩ := ih hΓ; simp only [mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact ⟨_, mem_cons_self .., he⟩
    · exact ⟨_, mem_cons_self .., he⟩
    · exact ⟨b, mem_cons_of_mem _ hb, he⟩
  | @negL Γ Δ a _ ih =>
    intro hΓ
    obtain ⟨b, hb, he⟩ := ih (fun x hx => hΓ x (mem_cons_of_mem _ hx))
    simp only [mem_cons] at hb
    rcases hb with rfl | hb
    · exact absurd he (hΓ _ (mem_cons_self ..))
    · exact ⟨b, hb, he⟩
  | @negR Γ Δ a _ ih =>
    intro hΓ
    by_cases ha : ev a
    · obtain ⟨b, hb, he⟩ := ih (by
        intro x hx; simp only [mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact hΓ x hx)
      exact ⟨b, mem_cons_of_mem _ hb, he⟩
    · exact ⟨_, mem_cons_self .., ha⟩
  | @andL₁ Γ Δ a b _ ih =>
    intro hΓ; apply ih; intro x hx; simp only [mem_cons] at hx
    rcases hx with rfl | hx
    · exact (hΓ _ (mem_cons_self ..)).1
    · exact hΓ x (mem_cons_of_mem _ hx)
  | @andL₂ Γ Δ a b _ ih =>
    intro hΓ; apply ih; intro x hx; simp only [mem_cons] at hx
    rcases hx with rfl | hx
    · exact (hΓ _ (mem_cons_self ..)).2
    · exact hΓ x (mem_cons_of_mem _ hx)
  | @andR Γ Δ a b _ _ ih1 ih2 =>
    intro hΓ
    obtain ⟨x, hx, hex⟩ := ih1 hΓ
    obtain ⟨y, hy, hey⟩ := ih2 hΓ
    simp only [mem_cons] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact ⟨_, mem_cons_self .., ⟨hex, hey⟩⟩
      · exact ⟨y, mem_cons_of_mem _ hy, hey⟩
    · exact ⟨x, mem_cons_of_mem _ hx, hex⟩
  | @orL Γ Δ a b _ _ ih1 ih2 =>
    intro hΓ
    rcases hΓ _ (mem_cons_self ..) with h | h
    · apply ih1; intro x hx; simp only [mem_cons] at hx
      rcases hx with rfl | hx
      · exact h
      · exact hΓ x (mem_cons_of_mem _ hx)
    · apply ih2; intro x hx; simp only [mem_cons] at hx
      rcases hx with rfl | hx
      · exact h
      · exact hΓ x (mem_cons_of_mem _ hx)
  | @orR₁ Γ Δ a b _ ih =>
    intro hΓ; obtain ⟨x, hx, hex⟩ := ih hΓ; simp only [mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, mem_cons_self .., Or.inl hex⟩
    · exact ⟨x, mem_cons_of_mem _ hx, hex⟩
  | @orR₂ Γ Δ a b _ ih =>
    intro hΓ; obtain ⟨x, hx, hex⟩ := ih hΓ; simp only [mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, mem_cons_self .., Or.inr hex⟩
    · exact ⟨x, mem_cons_of_mem _ hx, hex⟩
  | @cut Γ Δ Ξ Λ a _ _ ih1 ih2 =>
    intro hΓ
    obtain ⟨x, hx, hex⟩ := ih1 (fun y hy => hΓ y (mem_append_left _ hy))
    simp only [mem_cons] at hx
    rcases hx with rfl | hx
    · obtain ⟨z, hz, hez⟩ := ih2 (by
        intro y hy; simp only [mem_cons] at hy
        rcases hy with rfl | hy
        · exact hex
        · exact hΓ y (mem_append_right _ hy))
      exact ⟨z, mem_append_right _ hz, hez⟩
    · exact ⟨x, mem_append_left _ hx, hex⟩

end OMA.P_mo_414384

theorem OMA.solution : type_of% @OMA.S_mo_414384.main := by
  intro h
  obtain ⟨b, hb, _⟩ := OMA.P_mo_414384.sound h (fun a ha => absurd ha (not_mem_nil))
  exact absurd hb (not_mem_nil)
