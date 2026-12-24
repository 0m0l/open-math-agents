import OMAStatements.S_mo_131635

open CategoryTheory CategoryTheory.Limits OMA.S_mo_131635

private theorem contract_slide {C : Type*} [Category C] {A B : C}
    {d₁ d₂ : Diagram A B} (h : Slide A B d₁ d₂) :
    d₁.contract = d₂.contract := by
  cases h with
  | left p h q r s =>
    simp [Diagram.contract, Category.assoc]
  | right p q r h s =>
    simp [Diagram.contract, Category.assoc]

private noncomputable def slideEquiv {C : Type*} [Category C] (A B : C) :
    Quot (Slide A B) ≃ Contracted A B where
  toFun := Quot.lift Diagram.contract (fun _ _ h => contract_slide h)
  invFun c := Quot.mk (Slide A B)
    ⟨c.ends, c.ends.U, c.ends.V, 𝟙 c.ends.U, c.left, 𝟙 c.ends.V, c.right⟩
  left_inv q := by
    refine Quot.inductionOn q fun d => ?_
    rcases d with ⟨o, X, Y, p, q', r, s⟩
    change Quot.mk (Slide A B) ⟨o, o.U, o.V, 𝟙 o.U, p ≫ q', 𝟙 o.V, r ≫ s⟩ =
      Quot.mk (Slide A B) ⟨o, X, Y, p, q', r, s⟩
    have h1 : Slide A B
        ⟨o, o.U, o.V, 𝟙 o.U, p ≫ q', 𝟙 o.V, r ≫ s⟩
        ⟨o, X, o.V, p, q', 𝟙 o.V, r ≫ s⟩ := by
      simpa [Category.id_comp] using Slide.left (𝟙 o.U) p q' (𝟙 o.V) (r ≫ s)
    have h2 : Slide A B
        ⟨o, X, o.V, p, q', 𝟙 o.V, r ≫ s⟩
        ⟨o, X, Y, p, q', r, s⟩ := by
      simpa [Category.id_comp] using Slide.right p q' (𝟙 o.V) r s
    exact (Quot.sound h1).trans (Quot.sound h2)
  right_inv c := by
    rcases c with ⟨o, l, r⟩
    simp [Diagram.contract]

theorem OMA.solution : type_of% @OMA.S_mo_131635.main := by
  intro C _ _
  refine ⟨slideEquiv, ?_, ?_⟩
  · intro A B d
    rfl
  · intro A A' B B' a b d
    simp [slideEquiv, Diagram.contract, Diagram.postcompose,
      Contracted.pullbackSpan, Span.postcompose, Category.assoc]
