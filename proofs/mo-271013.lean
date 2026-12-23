import OMAStatements.S_mo_271013

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_271013.main := by
  intro C _ _ A M M_dual μ η ρ ev coev h_unit h_assoc h_tri1 h_tri2
  let eval_transpose : ∀ (X : C) (g : X ⊗ M ⟶ 𝟙_ C),
      (((ρ_ X).inv ≫ (X ◁ coev) ≫ (α_ X M M_dual).inv ≫ (g ▷ M_dual) ≫
        (λ_ M_dual).hom) ▷ M) ≫ ev = g := by
    intro X g
    have h_ev : ((g ▷ M_dual) ▷ M) ≫ ((λ_ M_dual).hom ▷ M) ≫ ev =
        (α_ (X ⊗ M) M_dual M).hom ≫ ((X ⊗ M) ◁ ev) ≫ (ρ_ (X ⊗ M)).hom ≫ g := by
      have h1 : ((λ_ M_dual).hom ▷ M) ≫ ev =
          (α_ (𝟙_ C) M_dual M).hom ≫ (𝟙_ C ◁ ev) ≫ (ρ_ (𝟙_ C)).hom := by
        calc
          ((λ_ M_dual).hom ▷ M) ≫ ev
            = (α_ (𝟙_ C) M_dual M).hom ≫ (λ_ (M_dual ⊗ M)).hom ≫ ev := by
                rw [leftUnitor_tensor_hom]
                simp only [Category.assoc, Iso.hom_inv_id_assoc]
          _ = (α_ (𝟙_ C) M_dual M).hom ≫ (𝟙_ C ◁ ev) ≫ (λ_ (𝟙_ C)).hom := by
                rw [leftUnitor_naturality]
          _ = (α_ (𝟙_ C) M_dual M).hom ≫ (𝟙_ C ◁ ev) ≫ (ρ_ (𝟙_ C)).hom := by
                rw [unitors_equal]
      rw [h1]
      calc
        ((g ▷ M_dual) ▷ M) ≫ (α_ (𝟙_ C) M_dual M).hom ≫ (𝟙_ C ◁ ev) ≫ (ρ_ (𝟙_ C)).hom
          = (α_ (X ⊗ M) M_dual M).hom ≫ (g ▷ (M_dual ⊗ M)) ≫ (𝟙_ C ◁ ev) ≫ (ρ_ (𝟙_ C)).hom := by
              rw [associator_naturality_left_assoc]
        _ = (α_ (X ⊗ M) M_dual M).hom ≫ ((X ⊗ M) ◁ ev) ≫ (g ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
              rw [whisker_exchange_assoc]
        _ = (α_ (X ⊗ M) M_dual M).hom ≫ ((X ⊗ M) ◁ ev) ≫ (ρ_ (X ⊗ M)).hom ≫ g := by
              rw [rightUnitor_naturality]
    simp only [comp_whiskerRight, Category.assoc]
    rw [h_ev]
    have h_coev : ((ρ_ X).inv ▷ M) ≫ ((X ◁ coev) ▷ M) ≫ ((α_ X M M_dual).inv ▷ M) ≫
        (α_ (X ⊗ M) M_dual M).hom ≫ ((X ⊗ M) ◁ ev) ≫ (ρ_ (X ⊗ M)).hom = 𝟙 (X ⊗ M) := by
      have h_inner : (X ◁ ((λ_ M).inv ≫ (coev ▷ M) ≫ (α_ M M_dual M).hom ≫
          (M ◁ ev) ≫ (ρ_ M).hom)) = 𝟙 (X ⊗ M) := by
        rw [h_tri2, whiskerLeft_id]
      rw [← h_inner]
      simp only [whiskerLeft_comp]
      calc
        ((ρ_ X).inv ▷ M) ≫ ((X ◁ coev) ▷ M) ≫ ((α_ X M M_dual).inv ▷ M) ≫
            (α_ (X ⊗ M) M_dual M).hom ≫ ((X ⊗ M) ◁ ev) ≫ (ρ_ (X ⊗ M)).hom
          = (X ◁ (λ_ M).inv) ≫ (α_ X (𝟙_ C) M).inv ≫ ((X ◁ coev) ▷ M) ≫
            ((α_ X M M_dual).inv ▷ M) ≫ (α_ (X ⊗ M) M_dual M).hom ≫
            ((X ⊗ M) ◁ ev) ≫ (ρ_ (X ⊗ M)).hom := by
              have hc : ((ρ_ X).inv ▷ M) = (X ◁ (λ_ M).inv) ≫ (α_ X (𝟙_ C) M).inv := by
                monoidal
              rw [hc, Category.assoc]
        _ = (X ◁ (λ_ M).inv) ≫ (X ◁ (coev ▷ M)) ≫ (α_ X (M ⊗ M_dual) M).inv ≫
            ((α_ X M M_dual).inv ▷ M) ≫ (α_ (X ⊗ M) M_dual M).hom ≫
            ((X ⊗ M) ◁ ev) ≫ (ρ_ (X ⊗ M)).hom := by
              rw [← associator_inv_naturality_middle_assoc]
        _ = (X ◁ (λ_ M).inv) ≫ (X ◁ (coev ▷ M)) ≫ (X ◁ (α_ M M_dual M).hom) ≫
            (α_ X M (M_dual ⊗ M)).inv ≫ ((X ⊗ M) ◁ ev) ≫ (ρ_ (X ⊗ M)).hom := by
              have hc : (α_ X (M ⊗ M_dual) M).inv ≫ ((α_ X M M_dual).inv ▷ M) ≫
                  (α_ (X ⊗ M) M_dual M).hom =
                  (X ◁ (α_ M M_dual M).hom) ≫ (α_ X M (M_dual ⊗ M)).inv := by
                monoidal
              rw [reassoc_of% hc]
        _ = (X ◁ (λ_ M).inv) ≫ (X ◁ (coev ▷ M)) ≫ (X ◁ (α_ M M_dual M).hom) ≫
            (X ◁ (M ◁ ev)) ≫ (α_ X M (𝟙_ C)).inv ≫ (ρ_ (X ⊗ M)).hom := by
              rw [← associator_inv_naturality_right_assoc]
        _ = (X ◁ (λ_ M).inv) ≫ (X ◁ (coev ▷ M)) ≫ (X ◁ (α_ M M_dual M).hom) ≫
            (X ◁ (M ◁ ev)) ≫ (X ◁ (ρ_ M).hom) := by
              have hc : (α_ X M (𝟙_ C)).inv ≫ (ρ_ (X ⊗ M)).hom = X ◁ (ρ_ M).hom := by
                monoidal
              rw [hc]
    rw [← Category.assoc _ _ g, ← Category.assoc _ _ g, ← Category.assoc _ _ g,
      ← Category.assoc _ _ g, ← Category.assoc _ _ g, h_coev, Category.id_comp]
  let act : M_dual ⊗ A ⟶ M_dual :=
    (ρ_ (M_dual ⊗ A)).inv ≫ ((M_dual ⊗ A) ◁ coev) ≫
      (α_ (M_dual ⊗ A) M M_dual).inv ≫ (((α_ M_dual A M).hom ≫ (M_dual ◁ ρ) ≫ ev) ▷ M_dual) ≫
      (λ_ M_dual).hom
  refine ⟨act, ?_, ?_⟩
  · -- Unit law: (M_dual ◁ η) ≫ act = (ρ_ M_dual).hom
    dsimp only [act]
    simp only [comp_whiskerRight, Category.assoc]
    calc
      (M_dual ◁ η) ≫ (ρ_ (M_dual ⊗ A)).inv ≫ ((M_dual ⊗ A) ◁ coev) ≫
          (α_ (M_dual ⊗ A) M M_dual).inv ≫ ((α_ M_dual A M).hom ▷ M_dual) ≫
          ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom
        = (ρ_ (M_dual ⊗ 𝟙_ C)).inv ≫ ((M_dual ◁ η) ▷ 𝟙_ C) ≫ ((M_dual ⊗ A) ◁ coev) ≫
          (α_ (M_dual ⊗ A) M M_dual).inv ≫ ((α_ M_dual A M).hom ▷ M_dual) ≫
          ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
            simp only [rightUnitor_inv_naturality_assoc]
      _ = (ρ_ (M_dual ⊗ 𝟙_ C)).inv ≫ ((M_dual ⊗ 𝟙_ C) ◁ coev) ≫ ((M_dual ◁ η) ▷ (M ⊗ M_dual)) ≫
          (α_ (M_dual ⊗ A) M M_dual).inv ≫ ((α_ M_dual A M).hom ▷ M_dual) ≫
          ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
            rw [← whisker_exchange_assoc]
      _ = (ρ_ (M_dual ⊗ 𝟙_ C)).inv ≫ ((M_dual ⊗ 𝟙_ C) ◁ coev) ≫
          (α_ (M_dual ⊗ 𝟙_ C) M M_dual).inv ≫ (((M_dual ◁ η) ▷ M) ▷ M_dual) ≫
          ((α_ M_dual A M).hom ▷ M_dual) ≫
          ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
            simp only [associator_inv_naturality_left_assoc]
      _ = (ρ_ (M_dual ⊗ 𝟙_ C)).inv ≫ ((M_dual ⊗ 𝟙_ C) ◁ coev) ≫
          (α_ (M_dual ⊗ 𝟙_ C) M M_dual).inv ≫ ((α_ M_dual (𝟙_ C) M).hom ▷ M_dual) ≫
          ((M_dual ◁ (η ▷ M)) ▷ M_dual) ≫
          ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
            simp only [← comp_whiskerRight_assoc, associator_naturality_middle_assoc]
      _ = (ρ_ (M_dual ⊗ 𝟙_ C)).inv ≫ ((M_dual ⊗ 𝟙_ C) ◁ coev) ≫
          (α_ (M_dual ⊗ 𝟙_ C) M M_dual).inv ≫ ((α_ M_dual (𝟙_ C) M).hom ▷ M_dual) ≫
          ((M_dual ◁ (λ_ M).hom) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
            simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc, h_unit]
      _ = (ρ_ M_dual).hom ≫ (ρ_ M_dual).inv ≫ (M_dual ◁ coev) ≫ (α_ M_dual M M_dual).inv ≫
          (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
            have h1 : (ρ_ (M_dual ⊗ 𝟙_ C)).inv ≫ ((M_dual ⊗ 𝟙_ C) ◁ coev) =
                (ρ_ M_dual).hom ≫ (ρ_ M_dual).inv ≫ (M_dual ◁ coev) ≫
                  ((ρ_ M_dual).inv ▷ (M ⊗ M_dual)) := by
              have h2 : (ρ_ (M_dual ⊗ 𝟙_ C)).inv =
                  (ρ_ M_dual).hom ≫ (ρ_ M_dual).inv ≫ ((ρ_ M_dual).inv ▷ 𝟙_ C) := by
                monoidal
              rw [h2, Category.assoc, Category.assoc, whisker_exchange]
            rw [← Category.assoc ((ρ_ (M_dual ⊗ 𝟙_ C)).inv), h1]
            simp only [Category.assoc]
            congr 3
            have h3 : ((ρ_ M_dual).inv ▷ (M ⊗ M_dual)) ≫ (α_ (M_dual ⊗ 𝟙_ C) M M_dual).inv ≫
                ((α_ M_dual (𝟙_ C) M).hom ▷ M_dual) ≫ ((M_dual ◁ (λ_ M).hom) ▷ M_dual) =
                (α_ M_dual M M_dual).inv := by
              monoidal
            rw [reassoc_of% h3]
      _ = (ρ_ M_dual).hom := by
            rw [h_tri1, Category.comp_id]
  · -- Associativity law: (M_dual ◁ μ) ≫ act = (α_ M_dual A A).inv ≫ (act ▷ A) ≫ act
    have h_act_ev : (act ▷ M) ≫ ev = (α_ M_dual A M).hom ≫ (M_dual ◁ ρ) ≫ ev :=
      eval_transpose (M_dual ⊗ A) ((α_ M_dual A M).hom ≫ (M_dual ◁ ρ) ≫ ev)
    have hL : (M_dual ◁ μ) ≫ act =
        (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
        (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫ ((α_ M_dual (A ⊗ A) M).hom ▷ M_dual) ≫
        ((M_dual ◁ (α_ A A M).hom) ▷ M_dual) ≫ ((M_dual ◁ (A ◁ ρ)) ▷ M_dual) ≫
        ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
      dsimp only [act]
      simp only [comp_whiskerRight, Category.assoc]
      calc
        (M_dual ◁ μ) ≫ (ρ_ (M_dual ⊗ A)).inv ≫ ((M_dual ⊗ A) ◁ coev) ≫
            (α_ (M_dual ⊗ A) M M_dual).inv ≫ ((α_ M_dual A M).hom ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom
          = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ◁ μ) ▷ 𝟙_ C) ≫ ((M_dual ⊗ A) ◁ coev) ≫
            (α_ (M_dual ⊗ A) M M_dual).inv ≫ ((α_ M_dual A M).hom ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
              simp only [rightUnitor_inv_naturality_assoc]
        _ = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
            ((M_dual ◁ μ) ▷ (M ⊗ M_dual)) ≫
            (α_ (M_dual ⊗ A) M M_dual).inv ≫ ((α_ M_dual A M).hom ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
              rw [← whisker_exchange_assoc]
        _ = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
            (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫ (((M_dual ◁ μ) ▷ M) ▷ M_dual) ≫
            ((α_ M_dual A M).hom ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
              simp only [associator_inv_naturality_left_assoc]
        _ = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
            (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫ ((α_ M_dual (A ⊗ A) M).hom ▷ M_dual) ≫
            ((M_dual ◁ (μ ▷ M)) ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
              simp only [← comp_whiskerRight_assoc, associator_naturality_middle_assoc]
        _ = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
            (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫ ((α_ M_dual (A ⊗ A) M).hom ▷ M_dual) ≫
            ((M_dual ◁ ((α_ A A M).hom ≫ (A ◁ ρ) ≫ ρ)) ▷ M_dual) ≫
            (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
              simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc, h_assoc]
        _ = _ := by
              simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    have hR : (α_ M_dual A A).inv ≫ (act ▷ A) ≫ act =
        (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
        (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫ ((α_ M_dual (A ⊗ A) M).hom ▷ M_dual) ≫
        ((M_dual ◁ (α_ A A M).hom) ▷ M_dual) ≫ ((M_dual ◁ (A ◁ ρ)) ▷ M_dual) ≫
        ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
      conv_lhs =>
        arg 2
        arg 2
        dsimp only [act]
      simp only [comp_whiskerRight, Category.assoc]
      calc
        (α_ M_dual A A).inv ≫ (act ▷ A) ≫ (ρ_ (M_dual ⊗ A)).inv ≫ ((M_dual ⊗ A) ◁ coev) ≫
            (α_ (M_dual ⊗ A) M M_dual).inv ≫ ((α_ M_dual A M).hom ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom
          = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
            (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫
            (((α_ M_dual A A).inv ▷ M) ▷ M_dual) ≫
            (((act ▷ A) ▷ M) ▷ M_dual) ≫
            ((α_ M_dual A M).hom ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
              simp only [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
                associator_inv_naturality_left_assoc]
        _ = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
            (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫
            (((α_ M_dual A A).inv ▷ M) ▷ M_dual) ≫
            ((α_ (M_dual ⊗ A) A M).hom ▷ M_dual) ≫
            ((act ▷ (A ⊗ M)) ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
              simp only [← comp_whiskerRight_assoc, associator_naturality_left_assoc]
        _ = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
            (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫
            (((α_ M_dual A A).inv ▷ M) ▷ M_dual) ≫
            ((α_ (M_dual ⊗ A) A M).hom ▷ M_dual) ≫
            (((M_dual ⊗ A) ◁ ρ) ▷ M_dual) ≫
            (((act ▷ M) ≫ ev) ▷ M_dual) ≫ (λ_ M_dual).hom := by
              simp only [← comp_whiskerRight_assoc, whisker_exchange_assoc]
        _ = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
            (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫
            (((α_ M_dual A A).inv ▷ M) ▷ M_dual) ≫
            ((α_ (M_dual ⊗ A) A M).hom ▷ M_dual) ≫
            (((M_dual ⊗ A) ◁ ρ) ▷ M_dual) ≫
            ((α_ M_dual A M).hom ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
              rw [h_act_ev]
              simp only [comp_whiskerRight, Category.assoc]
        _ = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
            (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫
            (((α_ M_dual A A).inv ▷ M) ▷ M_dual) ≫
            ((α_ (M_dual ⊗ A) A M).hom ▷ M_dual) ≫
            ((α_ M_dual A (A ⊗ M)).hom ▷ M_dual) ≫
            ((M_dual ◁ (A ◁ ρ)) ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
              simp only [← comp_whiskerRight_assoc, associator_naturality_right_assoc]
        _ = (ρ_ (M_dual ⊗ (A ⊗ A))).inv ≫ ((M_dual ⊗ (A ⊗ A)) ◁ coev) ≫
            (α_ (M_dual ⊗ (A ⊗ A)) M M_dual).inv ≫ ((α_ M_dual (A ⊗ A) M).hom ▷ M_dual) ≫
            ((M_dual ◁ (α_ A A M).hom) ▷ M_dual) ≫ ((M_dual ◁ (A ◁ ρ)) ▷ M_dual) ≫
            ((M_dual ◁ ρ) ▷ M_dual) ≫ (ev ▷ M_dual) ≫ (λ_ M_dual).hom := by
              have hp : ((α_ M_dual A A).inv ▷ M) ≫ (α_ (M_dual ⊗ A) A M).hom ≫
                  (α_ M_dual A (A ⊗ M)).hom =
                  (α_ M_dual (A ⊗ A) M).hom ≫ (M_dual ◁ (α_ A A M).hom) := by
                monoidal
              simp only [← comp_whiskerRight_assoc]
              rw [reassoc_of% hp]
    rw [hL, hR]
