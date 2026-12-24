import OMAStatements.S_mo_374585

open OMA.S_mo_374585

namespace OMA.P_mo_374585

lemma modelExtension {Sent : Type} (L : LogicSys Sent) (T Arith : Sent → Prop)
    (M₁ M₂ : Sent → Bool) (φ : Sent)
    (h₁ : IsModel L T M₁) (h₂ : IsModel L T M₂)
    (he : ∀ α, Arith α → M₁ α = M₂ α)
    (hp : M₁ φ = true) (hn : M₂ φ = false) :
    ¬ L.Prv T φ ∧ ¬ L.Prv T (L.neg φ) ∧
    (∀ α, Arith α → L.Prv (fun x => T x ∨ (Arith x ∧ M₁ x = true) ∨ x = φ) α →
      L.Prv (fun x => T x ∨ (Arith x ∧ M₁ x = true)) α) ∧
    ¬ CompleteMod L T Arith := by
  have hf : ¬ L.Prv T φ := by
    intro h
    have ht := h₂.2.2.2.2 T φ h₂.1 h
    rw [hn] at ht
    contradiction
  have hg : ¬ L.Prv T (L.neg φ) := by
    intro h
    have ht := h₁.2.2.2.2 T (L.neg φ) h₁.1 h
    rw [h₁.2.1 φ, hp] at ht
    contradiction
  refine ⟨hf, hg, ?_, ?_⟩
  · intro α ha h
    apply L.ax
    right
    refine ⟨ha, h₁.2.2.2.2 _ α ?_ h⟩
    intro x hx
    rcases hx with hx | hx | hx
    · exact h₁.1 x hx
    · exact hx.2
    · simpa [hx] using hp
  · intro h
    let O : Sent → Prop := fun x => M₁ x = true
    let U : Sent → Prop := fun x => T x ∨ (Arith x ∧ O x)
    have hs₁ : ∀ x, U x → M₁ x = true := by
      intro x hx
      rcases hx with hx | hx
      · exact h₁.1 x hx
      · exact hx.2
    have hs₂ : ∀ x, U x → M₂ x = true := by
      intro x hx
      rcases hx with hx | hx
      · exact h₂.1 x hx
      · rw [← he x hx.1]
        exact hx.2
    have ho : ∀ α, Arith α → O α ∨ O (L.neg α) := by
      intro α _
      change M₁ α = true ∨ M₁ (L.neg α) = true
      rw [h₁.2.1]
      cases M₁ α <;> simp
    have hc : Consistent L U := by
      intro hb
      have ht := h₁.2.2.2.2 U L.bot hs₁ hb
      rw [h₁.2.2.2.1] at ht
      contradiction
    rcases h O ho hc φ with ht | ht
    · have hh := h₂.2.2.2.2 U φ hs₂ ht
      rw [hn] at hh
      contradiction
    · have hh := h₁.2.2.2.2 U (L.neg φ) hs₁ ht
      rw [h₁.2.1 φ, hp] at hh
      contradiction

lemma toyModel (v : Bool) : IsModel toySys toyT (toyEval true v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro φ hφ
    change φ = ToySent.a0 at hφ
    subst φ
    rfl
  · intro φ
    rfl
  · intro φ ψ
    rfl
  · rfl
  · intro T φ hT h
    exact h true v hT

lemma toyAgree (α : ToySent) (ha : toyArith α) :
    toyEval true true α = toyEval true false α := by
  rcases ha with h | h <;> rw [h] <;> rfl

end OMA.P_mo_374585

open OMA.P_mo_374585

theorem OMA.solution : type_of% @OMA.S_mo_374585.main := by
  refine ⟨?_, modelExtension, ?_⟩
  · intro Sent L T h hc hcomp
    obtain ⟨R, hp, hn⟩ := h.rosser
    exact (hcomp R).elim (fun h => hc (hp h)) (fun h => hc (hn h))
  · obtain ⟨hp, hn, _, hm⟩ :=
      modelExtension toySys toyT toyArith (toyEval true true) (toyEval true false)
        ToySent.s0 (toyModel true) (toyModel false) toyAgree rfl rfl
    refine ⟨?_, hp, hn, ?_, hm⟩
    · intro h
      have hh := (toyModel true).2.2.2.2 toyT toySys.bot (toyModel true).1 h
      exact Bool.noConfusion hh
    · intro α ha h
      rcases ha with he | he
      · exact toySys.ax toyT α he
      · exfalso
        have hh := h true true (by
          intro x hx
          rcases hx with ht | hx
          · exact (toyModel true).1 x ht
          · subst x
            rfl)
        rw [he] at hh
        exact Bool.noConfusion hh
