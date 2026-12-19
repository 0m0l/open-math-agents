import OMAStatements.S_mo_374585

namespace OMA.P_mo_374585
open OMA.S_mo_374585

private lemma hbl_incompleteness {Sent : Type} (L : LogicSys Sent) (Tstar : Sent → Prop)
    (H : HBLData L Tstar) (hcon : Consistent L Tstar) : ¬ Complete L Tstar := by
  intro hcomp
  rcases H.rosser with ⟨R, hR1, hR2⟩
  rcases hcomp R with h1 | h2
  · exact hcon (hR1 h1)
  · exact hcon (hR2 h2)

private lemma model_separation {Sent : Type} (L : LogicSys Sent) (T Arith : Sent → Prop)
    (M₁ M₂ : Sent → Bool) (φ : Sent)
    (hM1 : IsModel L T M₁) (hM2 : IsModel L T M₂)
    (heq : ∀ α, Arith α → M₁ α = M₂ α)
    (h1 : M₁ φ = true) (h2 : M₂ φ = false) :
    ¬ L.Prv T φ ∧ ¬ L.Prv T (L.neg φ) ∧
    (∀ α, Arith α → L.Prv (fun x => T x ∨ (Arith x ∧ M₁ x = true) ∨ x = φ) α →
      L.Prv (fun x => T x ∨ (Arith x ∧ M₁ x = true)) α) ∧
    ¬ CompleteMod L T Arith := by
  have hnprv1 : ¬ L.Prv T φ := fun hp => by
    have := hM2.2.2.2.2 T φ hM2.1 hp
    rw [h2] at this; cases this
  have hnprv2 : ¬ L.Prv T (L.neg φ) := fun hp => by
    have := hM1.2.2.2.2 T (L.neg φ) hM1.1 hp
    rw [hM1.2.1 φ, h1] at this; cases this
  refine ⟨hnprv1, hnprv2, ?_, ?_⟩
  · intro α hα hp
    have hM1_ext : ∀ ψ, (T ψ ∨ (Arith ψ ∧ M₁ ψ = true) ∨ ψ = φ) → M₁ ψ = true := by
      rintro ψ (hT | ⟨_, hA⟩ | rfl)
      · exact hM1.1 ψ hT
      · exact hA
      · exact h1
    have hM1α : M₁ α = true := hM1.2.2.2.2 _ α hM1_ext hp
    exact L.ax _ α (Or.inr ⟨hα, hM1α⟩)
  · intro hcm
    let O : Sent → Prop := fun α => M₁ α = true
    have hO_comp : ∀ α, Arith α → (O α ∨ O (L.neg α)) := fun α _ => by
      dsimp [O]; rw [hM1.2.1 α]; cases h : M₁ α <;> simp
    have hO_con : Consistent L (fun x => T x ∨ (Arith x ∧ O x)) := by
      intro hbot
      have := hM1.2.2.2.2 _ L.bot (fun ψ hψ => hψ.elim (hM1.1 ψ) (fun h => h.2)) hbot
      rw [hM1.2.2.2.1] at this; cases this
    rcases hcm O hO_comp hO_con φ with hp | hnp
    · have hM2_ext : ∀ ψ, (T ψ ∨ (Arith ψ ∧ O ψ)) → M₂ ψ = true := fun ψ hψ => by
        rcases hψ with hT | ⟨hA, hO⟩
        · exact hM2.1 ψ hT
        · rw [← heq ψ hA]; exact hO
      have := hM2.2.2.2.2 _ φ hM2_ext hp
      rw [h2] at this; cases this
    · have hM1_ext : ∀ ψ, (T ψ ∨ (Arith ψ ∧ O ψ)) → M₁ ψ = true := fun ψ hψ =>
        hψ.elim (hM1.1 ψ) (fun h => h.2)
      have := hM1.2.2.2.2 _ (L.neg φ) hM1_ext hnp
      rw [hM1.2.1 φ, h1] at this; cases this

private lemma toy_witness :
    Consistent toySys toyT ∧
    ¬ toySys.Prv toyT ToySent.s0 ∧
    ¬ toySys.Prv toyT (ToySent.neg ToySent.s0) ∧
    (∀ α, toyArith α →
      toySys.Prv (fun x => toyT x ∨ x = ToySent.s0) α → toySys.Prv toyT α) ∧
    ¬ CompleteMod toySys toyT toyArith := by
  have hcon : Consistent toySys toyT := fun hbot => by
    have := hbot true true (fun ψ hψ => by subst hψ; rfl)
    cases this
  have hM1 : IsModel toySys toyT (toyEval true true) :=
    ⟨fun ψ hψ => by subst hψ; rfl, fun _ => rfl, fun _ _ => rfl, rfl,
     fun T' φ hT' hp => hp true true hT'⟩
  have hM2 : IsModel toySys toyT (toyEval true false) :=
    ⟨fun ψ hψ => by subst hψ; rfl, fun _ => rfl, fun _ _ => rfl, rfl,
     fun T' φ hT' hp => hp true false hT'⟩
  have heq : ∀ α, toyArith α → toyEval true true α = toyEval true false α := by
    intro α hα; rcases hα with rfl | rfl <;> rfl
  have hsep := model_separation toySys toyT toyArith (toyEval true true) (toyEval true false)
    ToySent.s0 hM1 hM2 heq rfl rfl
  refine ⟨hcon, hsep.1, hsep.2.1, ?_, hsep.2.2.2⟩
  intro α hα hp va vs hT
  rcases hα with rfl | rfl
  · exact hT ToySent.a0 rfl
  · have htrue : toyEval true true (ToySent.neg ToySent.a0) = true :=
      hp true true (fun ψ hψ => hψ.elim (fun h => by subst h; rfl) (fun h => by subst h; rfl))
    simp [toyEval] at htrue

end OMA.P_mo_374585

open OMA.S_mo_374585 OMA.P_mo_374585 in
theorem OMA.solution : type_of% @OMA.S_mo_374585.main :=
  ⟨fun L Tstar H hcon => hbl_incompleteness L Tstar H hcon,
   fun L T Arith M₁ M₂ φ hM1 hM2 heq h1 h2 => model_separation L T Arith M₁ M₂ φ hM1 hM2 heq h1 h2,
   toy_witness⟩
