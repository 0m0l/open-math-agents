import OMAStatements.S_mo_427318

namespace OMA.P_mo_427318

open OMA.S_mo_427318

/-! ## Helper Lemmas for `castHom` and `grothCat` -/

section Helpers

private theorem castHom_rfl {D : SmallCat} {a b : D.Obj} (α : D.Hom a b) :
    castHom rfl rfl α = α := rfl

private theorem castHom_trans {D : SmallCat} {a₁ a₂ a₃ b₁ b₂ b₃ : D.Obj}
    (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃)
    (α : D.Hom a₁ b₁) :
    castHom ha₂ hb₂ (castHom ha₁ hb₁ α) = castHom (ha₁.trans ha₂) (hb₁.trans hb₂) α := by
  subst ha₁; subst ha₂; subst hb₁; subst hb₂; rfl

private theorem castHom_comp {D : SmallCat} {a a' b b' c c' : D.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (β : D.Hom b c) (α : D.Hom a b) :
    D.comp (castHom hb hc β) (castHom ha hb α) = castHom ha hc (D.comp β α) := by
  subst ha; subst hb; subst hc; rfl

private theorem castHom_comp_left {D : SmallCat} {a b b' c : D.Obj}
    (hb : b = b') (β : D.Hom b' c) (α : D.Hom a b) :
    D.comp β (castHom rfl hb α) = D.comp (castHom hb.symm rfl β) α := by
  subst hb; rfl

private theorem castHom_inj {D : SmallCat} {a a' b b' : D.Obj}
    (ha : a = a') (hb : b = b') {α β : D.Hom a b}
    (h : castHom ha hb α = castHom ha hb β) : α = β := by
  subst ha; subst hb; exact h

private theorem mapHom_castHom {C : SmallCat} (F : CatFunctor C) {X Y : C.Obj} (f : C.Hom X Y)
    {a a' b b' : (F.obj X).Obj} (ha : a = a') (hb : b = b') (α : (F.obj X).Hom a b) :
    F.mapHom f (castHom ha hb α) =
      castHom (congrArg (F.mapObj f) ha) (congrArg (F.mapObj f) hb) (F.mapHom f α) := by
  subst ha; subst hb; rfl

private theorem groth_hom_ext {C : SmallCat} {F : CatFunctor C}
    {p q : (grothCat C F).Obj} {φ ψ : (grothCat C F).Hom p q}
    (h₁ : φ.1 = ψ.1)
    (h₂ : castHom (congrArg (fun u => F.mapObj u p.2) h₁) rfl φ.2 = ψ.2) :
    φ = ψ := by
  cases φ with | mk f α =>
  cases ψ with | mk g β =>
  dsimp only at h₁ h₂
  subst h₁
  exact congrArg (Sigma.mk f) h₂

private theorem groth_hom_eq_fiber {C : SmallCat} {F : CatFunctor C}
    {p q : (grothCat C F).Obj} {φ ψ : (grothCat C F).Hom p q}
    (h : φ = ψ) :
    castHom (congrArg (fun u => F.mapObj u p.2) (congrArg Sigma.fst h)) rfl φ.2 = ψ.2 := by
  subst h; rfl

private theorem castHom_id_left {D : SmallCat} {a b b' : D.Obj}
    (hb : b = b') (α : D.Hom a b') :
    D.comp (castHom hb rfl (D.id b)) α = castHom rfl hb.symm α := by
  subst hb; exact D.id_comp α

private theorem castHom_id_right {D : SmallCat} {a a' b : D.Obj}
    (ha : a = a') (α : D.Hom a b) :
    D.comp α (castHom ha rfl (D.id a)) = castHom ha rfl α := by
  subst ha; exact D.comp_id α

private theorem castHom_comp_outer_left {D : SmallCat} {a a' b c : D.Obj}
    (ha : a = a') (β : D.Hom b c) (α : D.Hom a b) :
    castHom ha rfl (D.comp β α) = D.comp β (castHom ha rfl α) := by
  subst ha; rfl

private theorem castHom_comp_outer_right {D : SmallCat} {a b c c' : D.Obj}
    (hc : c = c') (β : D.Hom b c) (α : D.Hom a b) :
    castHom rfl hc (D.comp β α) = D.comp (castHom rfl hc β) α := by
  subst hc; rfl

private theorem groth_comp_castHom_helper {D : SmallCat} {a₀ a₁ a₂ b c : D.Obj}
    (h₀₁ : a₀ = a₁) (h₁₂ : a₁ = a₂) (m₁ : D.Hom b c) (m₂ : D.Hom a₀ b) :
    castHom h₁₂ rfl (D.comp m₁ (castHom h₀₁ rfl m₂)) =
      D.comp m₁ (castHom (h₀₁.trans h₁₂) rfl m₂) := by
  subst h₀₁; subst h₁₂; rfl

end Helpers

/-! ## Part 1: Discrete Opfibrations (`Set`-Valued Functors) -/

section DiscreteOpfibration

private theorem preservesFinProdSet_imp_hasPreserved {C : SmallCat} (P : FinProdData C)
    (F : SetFunctor C) (hF : PreservesFinProdSet P F) :
    HasPreservedFinProdSet C F := by
  rcases hF with ⟨⟨⟨x₀⟩, hterm_uniq⟩, hprod_bij⟩
  constructor
  · -- Terminal object in ∫ F preserved by p
    refine ⟨⟨P.term, x₀⟩, ?_, ?_⟩
    · intro p
      refine ⟨⟨P.toTerm p.1, hterm_uniq _ _⟩, trivial, ?_⟩
      intro f _
      exact Subtype.ext (P.toTerm_uniq f.1)
    · intro X
      exact ⟨P.toTerm X, trivial, fun f _ => P.toTerm_uniq f⟩
  · -- Binary products in ∫ F preserved by p
    intro x y
    obtain ⟨z, hz⟩ := (hprod_bij x.1 y.1).2 (x.2, y.2)
    have hz1 : F.map (P.fst x.1 y.1) z = x.2 := congrArg Prod.fst hz
    have hz2 : F.map (P.snd x.1 y.1) z = y.2 := congrArg Prod.snd hz
    refine ⟨⟨P.prod x.1 y.1, z⟩, ⟨P.fst x.1 y.1, hz1⟩, ⟨P.snd x.1 y.1, hz2⟩, ?_, ?_⟩
    · intro w f g
      have hpair : F.map (P.pair f.1 g.1) w.2 = z := by
        apply (hprod_bij x.1 y.1).1
        apply Prod.ext
        · calc F.map (P.fst x.1 y.1) (F.map (P.pair f.1 g.1) w.2)
              = F.map (C.comp (P.fst x.1 y.1) (P.pair f.1 g.1)) w.2 := (F.map_comp _ _ _).symm
            _ = F.map f.1 w.2 := by rw [P.fst_pair]
            _ = x.2 := f.2
            _ = F.map (P.fst x.1 y.1) z := hz1.symm
        · calc F.map (P.snd x.1 y.1) (F.map (P.pair f.1 g.1) w.2)
              = F.map (C.comp (P.snd x.1 y.1) (P.pair f.1 g.1)) w.2 := (F.map_comp _ _ _).symm
            _ = F.map g.1 w.2 := by rw [P.snd_pair]
            _ = y.2 := g.2
            _ = F.map (P.snd x.1 y.1) z := hz2.symm
      refine ⟨⟨P.pair f.1 g.1, hpair⟩,
        ⟨Subtype.ext (P.fst_pair f.1 g.1), Subtype.ext (P.snd_pair f.1 g.1)⟩, ?_⟩
      intro h ⟨hh1, hh2⟩
      exact Subtype.ext (P.pair_uniq h.1 (congrArg Subtype.val hh1) (congrArg Subtype.val hh2))
    · intro W f g
      exact ⟨P.pair f g, ⟨P.fst_pair f g, P.snd_pair f g⟩,
        fun h ⟨hh1, hh2⟩ => P.pair_uniq h hh1 hh2⟩

private theorem hasPreserved_imp_preservesFinProdSet {C : SmallCat} (P : FinProdData C)
    (F : SetFunctor C) (hH : HasPreservedFinProdSet C F) :
    PreservesFinProdSet P F := by
  rcases hH with ⟨⟨t, ht_groth, ht_C⟩, hprod⟩
  constructor
  · -- Terminal object preservation
    let u : C.Hom t.1 P.term := P.toTerm t.1
    obtain ⟨v, _, hv_uniq⟩ := ht_C P.term
    have huv : C.comp u v = C.id P.term := by
      calc C.comp u v = P.toTerm P.term := P.toTerm_uniq _
        _ = C.id P.term := (P.toTerm_uniq (C.id P.term)).symm
    refine ⟨⟨F.map u t.2⟩, ?_⟩
    have hall : ∀ y : F.obj P.term, y = F.map u t.2 := by
      intro y
      obtain ⟨f, _, _⟩ := ht_groth ⟨P.term, y⟩
      have hf : f.1 = v := hv_uniq f.1 trivial
      have hvy : F.map v y = t.2 := hf ▸ f.2
      calc y = F.map (C.id P.term) y := (F.map_id y).symm
        _ = F.map (C.comp u v) y := by rw [huv]
        _ = F.map u (F.map v y) := F.map_comp u v y
        _ = F.map u t.2 := by rw [hvy]
    intro x y
    exact (hall x).trans (hall y).symm
  · -- Binary product preservation
    intro X Y
    constructor
    · -- Injectivity
      intro z₁ z₂ heq
      have h1 : F.map (P.fst X Y) z₁ = F.map (P.fst X Y) z₂ := congrArg Prod.fst heq
      have h2 : F.map (P.snd X Y) z₁ = F.map (P.snd X Y) z₂ := congrArg Prod.snd heq
      let x : F.obj X := F.map (P.fst X Y) z₁
      let y : F.obj Y := F.map (P.snd X Y) z₁
      obtain ⟨w, q₁, q₂, hw_groth, hw_C⟩ := hprod ⟨X, x⟩ ⟨Y, y⟩
      let φ : C.Hom w.1 (P.prod X Y) := P.pair q₁.1 q₂.1
      obtain ⟨ψ, ⟨hψ1, hψ2⟩, hψ_uniq⟩ := hw_C (P.fst X Y) (P.snd X Y)
      have hφψ : C.comp φ ψ = C.id (P.prod X Y) := by
        have hp1 : C.comp (P.fst X Y) (C.comp φ ψ) = P.fst X Y := by
          rw [← C.comp_assoc, P.fst_pair, hψ1]
        have hp2 : C.comp (P.snd X Y) (C.comp φ ψ) = P.snd X Y := by
          rw [← C.comp_assoc, P.snd_pair, hψ2]
        calc C.comp φ ψ = P.pair (P.fst X Y) (P.snd X Y) := P.pair_uniq _ hp1 hp2
          _ = C.id (P.prod X Y) := (P.pair_uniq (C.id _) (C.comp_id _) (C.comp_id _)).symm
      have hlift : ∀ z' : F.obj (P.prod X Y),
          F.map (P.fst X Y) z' = x → F.map (P.snd X Y) z' = y → z' = F.map φ w.2 := by
        intro z' hz1' hz2'
        obtain ⟨h, ⟨hh1, hh2⟩, _⟩ := hw_groth (W := ⟨P.prod X Y, z'⟩) ⟨P.fst X Y, hz1'⟩ ⟨P.snd X Y, hz2'⟩
        have hhψ : h.1 = ψ :=
          hψ_uniq h.1 ⟨congrArg Subtype.val hh1, congrArg Subtype.val hh2⟩
        have hψz : F.map ψ z' = w.2 := hhψ ▸ h.2
        calc z' = F.map (C.id (P.prod X Y)) z' := (F.map_id z').symm
          _ = F.map (C.comp φ ψ) z' := by rw [hφψ]
          _ = F.map φ (F.map ψ z') := F.map_comp φ ψ z'
          _ = F.map φ w.2 := by rw [hψz]
      exact (hlift z₁ rfl rfl).trans (hlift z₂ h1.symm h2.symm).symm
    · -- Surjectivity
      intro ⟨x, y⟩
      obtain ⟨w, q₁, q₂, _, _⟩ := hprod ⟨X, x⟩ ⟨Y, y⟩
      let φ : C.Hom w.1 (P.prod X Y) := P.pair q₁.1 q₂.1
      refine ⟨F.map φ w.2, Prod.ext ?_ ?_⟩
      · calc F.map (P.fst X Y) (F.map φ w.2)
            = F.map (C.comp (P.fst X Y) φ) w.2 := (F.map_comp _ _ _).symm
          _ = F.map q₁.1 w.2 := by rw [P.fst_pair]
          _ = x := q₁.2
      · calc F.map (P.snd X Y) (F.map φ w.2)
            = F.map (C.comp (P.snd X Y) φ) w.2 := (F.map_comp _ _ _).symm
          _ = F.map q₂.1 w.2 := by rw [P.snd_pair]
          _ = y := q₂.2

end DiscreteOpfibration

/-! ## Part 2: Characterization of $p$-Cocartesian Morphisms in $\int F$ -/

section CocartesianChar

private theorem isCocartesian_imp_isIso {C : SmallCat} {F : CatFunctor C}
    {p q : (grothCat C F).Obj} {φ : (grothCat C F).Hom p q}
    (hcoc : IsCocartesian C F φ) : IsIso (F.obj q.1) φ.2 := by
  cases p with | mk pc px =>
  cases q with | mk qc qx =>
  cases φ with | mk f α =>
  dsimp only
  -- Step 1: get left inverse γ of α via universal property applied to (f, id)
  let r₀ : (grothCat C F).Obj := ⟨qc, F.mapObj f px⟩
  let ψ₀ : (grothCat C F).Hom ⟨pc, px⟩ r₀ := ⟨f, (F.obj qc).id (F.mapObj f px)⟩
  obtain ⟨χ, ⟨hχ1, hχ2⟩, _⟩ := hcoc r₀ ψ₀ (C.id qc) (C.id_comp f)
  cases χ with | mk h₀ γ₀ =>
  dsimp only [r₀] at hχ1
  let γ : (F.obj qc).Hom qx (F.mapObj f px) :=
    castHom ((congrArg (fun u => F.mapObj u qx) hχ1).trans (F.mapObj_id qx)) rfl γ₀
  have hγα : (F.obj qc).comp γ α = (F.obj qc).id (F.mapObj f px) := by
    have hfib := groth_hom_eq_fiber hχ2
    dsimp [grothCat, r₀, ψ₀] at hfib
    subst hχ1
    have hmap_id : F.mapHom (C.id qc) α =
        castHom (F.mapObj_id _).symm (F.mapObj_id _).symm α := by
      calc F.mapHom (C.id qc) α
          = castHom rfl rfl (F.mapHom (C.id qc) α) := rfl
        _ = castHom (F.mapObj_id _).symm (F.mapObj_id _).symm
              (castHom (F.mapObj_id _) (F.mapObj_id _) (F.mapHom (C.id qc) α)) :=
            (castHom_trans _ _ _ _ _).symm
        _ = castHom (F.mapObj_id _).symm (F.mapObj_id _).symm α := by
            rw [F.mapHom_id_base]
    rw [hmap_id] at hfib
    have hfib1 : (F.obj qc).comp γ₀
        (castHom rfl (F.mapObj_id qx).symm α) = (F.obj qc).id (F.mapObj f px) := by
      have hstep : (F.obj qc).comp γ₀ (castHom rfl (F.mapObj_id qx).symm α) =
          castHom (congrArg (fun u => F.mapObj u px) (C.id_comp f)) rfl
            ((F.obj qc).comp γ₀
              (castHom (F.mapObj_comp (C.id qc) f px).symm rfl
                (castHom (F.mapObj_id (F.mapObj f px)).symm (F.mapObj_id qx).symm α))) := by
        symm
        refine (groth_comp_castHom_helper _ _ _ _).trans ?_
        congr 1
        exact castHom_trans _ _ _ _ α
      exact hstep.trans hfib
    have hrew : (F.obj qc).comp γ₀ (castHom rfl (F.mapObj_id qx).symm α) =
        (F.obj qc).comp (castHom (F.mapObj_id qx) rfl γ₀) α := by
      have htmp := castHom_comp_left (F.mapObj_id qx).symm γ₀ α
      simpa using htmp
    simpa [γ, castHom_rfl] using hrew.symm.trans hfib1
  -- Step 2: get α ∘ γ = id via uniqueness applied to φ = (f, α)
  obtain ⟨χu, _, huniq⟩ := hcoc ⟨qc, qx⟩ ⟨f, α⟩ (C.id qc) (C.id_comp f)
  let χ₁ : (grothCat C F).Hom ⟨qc, qx⟩ ⟨qc, qx⟩ :=
    ⟨C.id qc, castHom (F.mapObj_id qx).symm rfl ((F.obj qc).id qx)⟩
  let χ₂ : (grothCat C F).Hom ⟨qc, qx⟩ ⟨qc, qx⟩ :=
    ⟨C.id qc, castHom (F.mapObj_id qx).symm rfl ((F.obj qc).comp α γ)⟩
  have h1 : χ₁.1 = C.id qc ∧ (grothCat C F).comp χ₁ ⟨f, α⟩ = ⟨f, α⟩ :=
    ⟨rfl, (grothCat C F).id_comp ⟨f, α⟩⟩
  have h2 : χ₂.1 = C.id qc ∧ (grothCat C F).comp χ₂ ⟨f, α⟩ = ⟨f, α⟩ := by
    refine ⟨rfl, groth_hom_ext (C.id_comp f) ?_⟩
    dsimp [grothCat, χ₂]
    have hmap_id : F.mapHom (C.id qc) α =
        castHom (F.mapObj_id _).symm (F.mapObj_id _).symm α := by
      calc F.mapHom (C.id qc) α
          = castHom rfl rfl (F.mapHom (C.id qc) α) := rfl
        _ = castHom (F.mapObj_id _).symm (F.mapObj_id _).symm
              (castHom (F.mapObj_id _) (F.mapObj_id _) (F.mapHom (C.id qc) α)) :=
            (castHom_trans _ _ _ _ _).symm
        _ = castHom (F.mapObj_id _).symm (F.mapObj_id _).symm α := by
            rw [F.mapHom_id_base]
    have hstep1 : castHom (congrArg (fun u => F.mapObj u px) (C.id_comp f)) rfl
        ((F.obj qc).comp (castHom (F.mapObj_id qx).symm rfl ((F.obj qc).comp α γ))
          (castHom (F.mapObj_comp (C.id qc) f px).symm rfl (F.mapHom (C.id qc) α))) =
        (F.obj qc).comp (castHom (F.mapObj_id qx).symm rfl ((F.obj qc).comp α γ))
          (castHom rfl (F.mapObj_id qx).symm α) := by
      rw [hmap_id]
      refine (groth_comp_castHom_helper _ _ _ _).trans ?_
      congr 1
      exact castHom_trans _ _ _ _ α
    have htmp : (F.obj qc).comp (castHom (F.mapObj_id qx).symm rfl ((F.obj qc).comp α γ))
        (castHom rfl (F.mapObj_id qx).symm α) = (F.obj qc).comp ((F.obj qc).comp α γ) α := by
      have h := castHom_comp rfl (F.mapObj_id qx).symm rfl ((F.obj qc).comp α γ) α
      simpa [castHom_rfl] using h
    calc _ = (F.obj qc).comp (castHom (F.mapObj_id qx).symm rfl ((F.obj qc).comp α γ))
              (castHom rfl (F.mapObj_id qx).symm α) := hstep1
      _ = (F.obj qc).comp ((F.obj qc).comp α γ) α := htmp
      _ = (F.obj qc).comp α ((F.obj qc).comp γ α) := (F.obj qc).comp_assoc α γ α
      _ = (F.obj qc).comp α ((F.obj qc).id (F.mapObj f px)) := by rw [hγα]
      _ = α := (F.obj qc).comp_id α
  have heq : χ₂ = χ₁ := (huniq χ₂ h2).trans (huniq χ₁ h1).symm
  have hfib := groth_hom_eq_fiber heq
  dsimp [χ₁, χ₂] at hfib
  rw [castHom_rfl] at hfib
  exact ⟨γ, hγα, castHom_inj (F.mapObj_id qx).symm rfl hfib⟩

private theorem isIso_imp_isCocartesian {C : SmallCat} {F : CatFunctor C}
    {p q : (grothCat C F).Obj} {φ : (grothCat C F).Hom p q}
    (hiso : IsIso (F.obj q.1) φ.2) : IsCocartesian C F φ := by
  cases p with | mk pc px =>
  cases q with | mk qc qx =>
  cases φ with | mk f α =>
  obtain ⟨γ, hγα, hαγ⟩ := hiso
  dsimp only at hγα hαγ
  intro r ψ h hk
  cases r with | mk rc rx =>
  cases ψ with | mk k β =>
  dsimp only at hk
  let β' : (F.obj rc).Hom (F.mapObj h (F.mapObj f px)) rx :=
    castHom ((congrArg (fun u => F.mapObj u px) hk.symm).trans (F.mapObj_comp h f px)) rfl β
  let χ : (grothCat C F).Hom ⟨qc, qx⟩ ⟨rc, rx⟩ :=
    ⟨h, (F.obj rc).comp β' (F.mapHom h γ)⟩
  refine ⟨χ, ⟨rfl, ?_⟩, ?_⟩
  · -- Verify χ ∘ (f, α) = (k, β)
    refine groth_hom_ext hk ?_
    dsimp [grothCat, χ]
    refine (groth_comp_castHom_helper _ _ _ _).trans ?_
    rw [(F.obj rc).comp_assoc]
    have h1 : ∀ {a₁ a₂ b c : (F.obj rc).Obj} (ha : a₁ = a₂)
        (m₁ : (F.obj rc).Hom b c) (m₂ : (F.obj rc).Hom a₁ b),
        (F.obj rc).comp m₁ (castHom ha rfl m₂) = castHom ha rfl ((F.obj rc).comp m₁ m₂) := by
      intro _ _ _ _ ha m₁ m₂; subst ha; rfl
    have hcancel : (F.obj rc).comp (F.mapHom h γ)
        (castHom ((F.mapObj_comp h f px).symm.trans (congrArg (fun u => F.mapObj u px) hk)) rfl
          (F.mapHom h α)) =
        castHom ((F.mapObj_comp h f px).symm.trans (congrArg (fun u => F.mapObj u px) hk)) rfl
          ((F.obj rc).id (F.mapObj h (F.mapObj f px))) := by
      rw [h1, ← F.mapHom_comp, hγα, F.mapHom_id]
    rw [hcancel, castHom_id_right]
    dsimp [β']
    exact castHom_trans _ _ _ _ β
  · -- Uniqueness of χ
    intro χ' ⟨h1', h2'⟩
    cases χ' with | mk h' δ' =>
    dsimp only at h1'
    refine groth_hom_ext h1' ?_
    subst h1'
    dsimp only [castHom_rfl, χ]
    have hfib := groth_hom_eq_fiber h2'
    dsimp [grothCat] at hfib
    have hfib1 := (groth_comp_castHom_helper _ _ _ _).symm.trans hfib
    have hδ : (F.obj rc).comp δ' (F.mapHom h' α) = β' := by
      dsimp [β']
      have hcomp_c : ∀ {a₁ a₂ b c : (F.obj rc).Obj} (ha : a₁ = a₂)
          (m₁ : (F.obj rc).Hom b c) (m₂ : (F.obj rc).Hom a₁ b),
          (F.obj rc).comp m₁ (castHom ha rfl m₂) = castHom ha rfl ((F.obj rc).comp m₁ m₂) := by
        intro _ _ _ _ ha m₁ m₂; subst ha; rfl
      have hfib2 := (hcomp_c _ _ _).symm.trans hfib1
      have hres := congrArg (castHom ((congrArg (fun u => F.mapObj u px) hk.symm).trans
        (F.mapObj_comp h' f px)) rfl) hfib2
      exact (castHom_trans _ _ _ _ _).symm.trans hres
    calc δ' = (F.obj rc).comp δ' ((F.obj rc).id (F.mapObj h' qx)) := ((F.obj rc).comp_id _).symm
      _ = (F.obj rc).comp δ' (F.mapHom h' ((F.obj qc).id qx)) := by rw [F.mapHom_id]
      _ = (F.obj rc).comp δ' (F.mapHom h' ((F.obj qc).comp α γ)) := by rw [hαγ]
      _ = (F.obj rc).comp δ' ((F.obj rc).comp (F.mapHom h' α) (F.mapHom h' γ)) := by
            rw [F.mapHom_comp]
      _ = (F.obj rc).comp ((F.obj rc).comp δ' (F.mapHom h' α)) (F.mapHom h' γ) :=
            ((F.obj rc).comp_assoc _ _ _).symm
      _ = (F.obj rc).comp β' (F.mapHom h' γ) := by rw [hδ]

private theorem isCocartesian_iff_isIso {C : SmallCat} (F : CatFunctor C)
    {p q : (grothCat C F).Obj} (φ : (grothCat C F).Hom p q) :
    IsCocartesian C F φ ↔ IsIso (F.obj q.1) φ.2 :=
  ⟨isCocartesian_imp_isIso, isIso_imp_isCocartesian⟩

end CocartesianChar

/-! ## Part 3: Exact IFF for `Cat`-Valued Functors (Grothendieck Opfibrations) -/

section CatOpfibration

private theorem preservesFinProdCat_imp_cond {C : SmallCat} (P : FinProdData C)
    (F : CatFunctor C) (hF : PreservesFinProdCat P F) :
    CocartesianFinProdCond P F := by
  rcases hF with ⟨⟨hne1, hterm_uniq⟩, hprod⟩
  refine ⟨⟨hne1, ?_⟩, ?_, ?_⟩
  · -- (a) Every object in fiber over P.term is terminal in ∫ F
    intro x p
    obtain ⟨α, _, hα_uniq⟩ := hterm_uniq (F.mapObj (P.toTerm p.1) p.2) x
    refine ⟨⟨P.toTerm p.1, α⟩, trivial, ?_⟩
    intro φ _
    refine groth_hom_ext (P.toTerm_uniq φ.1) ?_
    exact hα_uniq _ trivial
  · -- (b) Essential surjectivity gives cocartesian projections
    intro X Y x y
    obtain ⟨z, α₁, α₂, hiso₁, hiso₂⟩ := (hprod X Y).1 x y
    refine ⟨z, ⟨P.fst X Y, α₁⟩, ⟨P.snd X Y, α₂⟩, rfl, rfl,
      isIso_imp_isCocartesian hiso₁, isIso_imp_isCocartesian hiso₂⟩
  · -- (c) Full faithfulness makes every cocartesian product cone a product in ∫ F
    intro X Y z
    exact fun {W} φ ψ => by
      cases φ with | mk f β₁ =>
      cases ψ with | mk g β₂ =>
      let h := P.pair f g
      have hf : C.comp (P.fst X Y) h = f := P.fst_pair f g
      have hg : C.comp (P.snd X Y) h = g := P.snd_pair f g
      let β₁' : (F.obj X).Hom (F.mapObj (P.fst X Y) (F.mapObj h W.2)) (F.mapObj (P.fst X Y) z) :=
        castHom ((congrArg (fun u => F.mapObj u W.2) hf.symm).trans (F.mapObj_comp _ _ _)) rfl β₁
      let β₂' : (F.obj Y).Hom (F.mapObj (P.snd X Y) (F.mapObj h W.2)) (F.mapObj (P.snd X Y) z) :=
        castHom ((congrArg (fun u => F.mapObj u W.2) hg.symm).trans (F.mapObj_comp _ _ _)) rfl β₂
      obtain ⟨γ, ⟨hγ1, hγ2⟩, hγ_uniq⟩ := (hprod X Y).2 (F.mapObj h W.2) z β₁' β₂'
      refine ⟨⟨h, γ⟩, ⟨?_, ?_⟩, ?_⟩
      · refine groth_hom_ext hf ?_
        dsimp [grothCat]
        rw [(F.obj X).id_comp, hγ1]
        dsimp [β₁']
        exact (castHom_trans _ _ _ _ _).trans (castHom_trans _ _ _ _ _)
      · refine groth_hom_ext hg ?_
        dsimp [grothCat]
        rw [(F.obj Y).id_comp, hγ2]
        dsimp [β₂']
        exact (castHom_trans _ _ _ _ _).trans (castHom_trans _ _ _ _ _)
      · intro χ ⟨hχ1, hχ2⟩
        cases χ with | mk h' γ' =>
        have hh' : h' = h := P.pair_uniq h' (congrArg Sigma.fst hχ1) (congrArg Sigma.fst hχ2)
        refine groth_hom_ext hh' ?_
        subst hh'
        dsimp only [castHom_rfl]
        apply hγ_uniq
        constructor
        · have h1 := groth_hom_eq_fiber hχ1
          dsimp [grothCat] at h1
          rw [(F.obj X).id_comp] at h1
          have h1' := (castHom_trans _ _ _ _ _).symm.trans h1
          have hres := congrArg (castHom ((congrArg (fun u => F.mapObj u W.2) hf.symm).trans
            (F.mapObj_comp (P.fst X Y) h W.2)) rfl) h1'
          exact (castHom_trans _ _ _ _ _).symm.trans hres
        · have h2 := groth_hom_eq_fiber hχ2
          dsimp [grothCat] at h2
          rw [(F.obj Y).id_comp] at h2
          have h2' := (castHom_trans _ _ _ _ _).symm.trans h2
          have hres := congrArg (castHom ((congrArg (fun u => F.mapObj u W.2) hg.symm).trans
            (F.mapObj_comp (P.snd X Y) h W.2)) rfl) h2'
          exact (castHom_trans _ _ _ _ _).symm.trans hres
private theorem cond_imp_preservesFinProdCat {C : SmallCat} (P : FinProdData C)
    (F : CatFunctor C) (hC : CocartesianFinProdCond P F) :
    PreservesFinProdCat P F := by
  rcases hC with ⟨⟨hne1, hterm_groth⟩, hcoc_exist, hcoc_prod⟩
  refine ⟨⟨hne1, ?_⟩, ?_⟩
  · -- (a) F(1) ≃ 1
    intro a b
    obtain ⟨φ, _, hφ_uniq⟩ := hterm_groth b ⟨P.term, a⟩
    have hφ1 : φ.1 = C.id P.term :=
      (P.toTerm_uniq φ.1).trans (P.toTerm_uniq (C.id P.term)).symm
    let α : (F.obj P.term).Hom a b :=
      castHom ((congrArg (fun u => F.mapObj u a) hφ1).trans (F.mapObj_id a)) rfl φ.2
    refine ⟨α, trivial, ?_⟩
    intro β _
    let ψ : (grothCat C F).Hom ⟨P.term, a⟩ ⟨P.term, b⟩ :=
      ⟨C.id P.term, castHom (F.mapObj_id a).symm rfl β⟩
    have hψ : ψ = φ := hφ_uniq ψ trivial
    have hfib := groth_hom_eq_fiber hψ
    dsimp [ψ] at hfib
    have hres := congrArg (castHom ((congrArg (fun u => F.mapObj u a) hφ1).trans
      (F.mapObj_id a)) rfl) hfib
    rw [castHom_trans, castHom_trans] at hres
    simpa [α, castHom_rfl] using hres
  · -- (b) Essential surjectivity and full faithfulness
    intro X Y
    constructor
    · -- Essential surjectivity
      intro x y
      obtain ⟨z, q₁, q₂, hq₁1, hq₂1, hcoc₁, hcoc₂⟩ := hcoc_exist X Y x y
      have hiso₁ : IsIso (F.obj X) q₁.2 := isCocartesian_imp_isIso hcoc₁
      have hiso₂ : IsIso (F.obj Y) q₂.2 := isCocartesian_imp_isIso hcoc₂
      cases q₁ with | mk f₁ α₁ =>
      cases q₂ with | mk f₂ α₂ =>
      dsimp only at hq₁1 hq₂1 hiso₁ hiso₂
      subst hq₁1; subst hq₂1
      exact ⟨z, α₁, α₂, hiso₁, hiso₂⟩
    · -- Full faithfulness
      intro z₁ z₂ β₁ β₂
      let p1 : (grothCat C F).Hom ⟨P.prod X Y, z₁⟩ ⟨X, F.mapObj (P.fst X Y) z₂⟩ :=
        ⟨P.fst X Y, β₁⟩
      let p2 : (grothCat C F).Hom ⟨P.prod X Y, z₁⟩ ⟨Y, F.mapObj (P.snd X Y) z₂⟩ :=
        ⟨P.snd X Y, β₂⟩
      obtain ⟨χ, ⟨hχ1, hχ2⟩, hχ_uniq⟩ := hcoc_prod X Y z₂ p1 p2
      have hχbase : χ.1 = C.id (P.prod X Y) := by
        have hp1 : C.comp (P.fst X Y) χ.1 = P.fst X Y := congrArg Sigma.fst hχ1
        have hp2 : C.comp (P.snd X Y) χ.1 = P.snd X Y := congrArg Sigma.fst hχ2
        calc χ.1 = P.pair (P.fst X Y) (P.snd X Y) := P.pair_uniq χ.1 hp1 hp2
          _ = C.id (P.prod X Y) := (P.pair_uniq (C.id _) (C.comp_id _) (C.comp_id _)).symm
      let γ : (F.obj (P.prod X Y)).Hom z₁ z₂ :=
        castHom ((congrArg (fun u => F.mapObj u z₁) hχbase).trans (F.mapObj_id z₁)) rfl χ.2
      refine ⟨γ, ⟨?_, ?_⟩, ?_⟩
      · have hfib := groth_hom_eq_fiber hχ1
        dsimp [grothCat, p1] at hfib
        rw [(F.obj X).id_comp] at hfib
        have hfib' := (castHom_trans _ _ _ _ _).symm.trans hfib
        dsimp [γ]
        rw [mapHom_castHom]
        cases χ with | mk f₀ δ₀ =>
        dsimp only at hχbase hfib'
        subst hχbase
        exact hfib'
      · have hfib := groth_hom_eq_fiber hχ2
        dsimp [grothCat, p2] at hfib
        rw [(F.obj Y).id_comp] at hfib
        have hfib' := (castHom_trans _ _ _ _ _).symm.trans hfib
        dsimp [γ]
        rw [mapHom_castHom]
        cases χ with | mk f₀ δ₀ =>
        dsimp only at hχbase hfib'
        subst hχbase
        exact hfib'
      · intro γ' ⟨hγ1', hγ2'⟩
        let χ' : (grothCat C F).Hom ⟨P.prod X Y, z₁⟩ ⟨P.prod X Y, z₂⟩ :=
          ⟨C.id (P.prod X Y), castHom (F.mapObj_id z₁).symm rfl γ'⟩
        have h1' : (grothCat C F).comp ⟨P.fst X Y, (F.obj X).id _⟩ χ' = p1 := by
          refine groth_hom_ext (C.comp_id _) ?_
          dsimp [grothCat, χ', p1]
          rw [(F.obj X).id_comp, mapHom_castHom]
          exact (castHom_trans _ _ _ _ _).trans ((castHom_trans _ _ _ _ _).trans hγ1')
        have h2' : (grothCat C F).comp ⟨P.snd X Y, (F.obj Y).id _⟩ χ' = p2 := by
          refine groth_hom_ext (C.comp_id _) ?_
          dsimp [grothCat, χ', p2]
          rw [(F.obj Y).id_comp, mapHom_castHom]
          exact (castHom_trans _ _ _ _ _).trans ((castHom_trans _ _ _ _ _).trans hγ2')
        have heq : χ' = χ := hχ_uniq χ' ⟨h1', h2'⟩
        have hfib := groth_hom_eq_fiber heq
        dsimp [χ'] at hfib
        have hres := congrArg (castHom ((congrArg (fun u => F.mapObj u z₁) hχbase).trans
          (F.mapObj_id z₁)) rfl) hfib
        rw [castHom_trans, castHom_trans] at hres
        simpa [γ, castHom_rfl] using hres

end CatOpfibration

/-! ## Part 4: Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive `Set`-valued Lawvere model: $F(n) = (\mathrm{Fin}\ n \to \mathrm{Bool})$. -/
private def lawvereBoolSet : SetFunctor lawvereSetCat where
  obj n := Fin n → Bool
  map f x := fun i => x (f i)
  map_id _ := rfl
  map_comp _ _ _ := rfl

private theorem lawvereBoolSet_preserves : PreservesFinProdSet lawvereSetProd lawvereBoolSet := by
  constructor
  · exact ⟨⟨Fin.elim0⟩, fun x y => funext (fun i => Fin.elim0 i)⟩
  · intro m n
    constructor
    · intro z₁ z₂ heq
      have h1 : ∀ i : Fin m, z₁ (lawvereSetProd.fst m n i) = z₂ (lawvereSetProd.fst m n i) :=
        congrFun (congrArg Prod.fst heq)
      have h2 : ∀ j : Fin n, z₁ (lawvereSetProd.snd m n j) = z₂ (lawvereSetProd.snd m n j) :=
        congrFun (congrArg Prod.snd heq)
      funext k
      by_cases hk : k.val < m
      · exact h1 ⟨k.val, hk⟩
      · have hle : m ≤ k.val := Nat.le_of_not_lt hk
        have hsub : m + (k.val - m) = k.val := Nat.add_sub_of_le hle
        have hfin : (⟨m + (k.val - m), hsub.symm ▸ k.isLt⟩ : Fin (m + n)) = k := Fin.ext hsub
        have hj := h2 ⟨k.val - m, Nat.sub_lt_left_of_lt_add hle k.isLt⟩
        dsimp [lawvereSetProd] at hj
        rw [hfin] at hj
        exact hj
    · intro ⟨x, y⟩
      refine ⟨fun k => if h : k.val < m then x ⟨k.val, h⟩
        else y ⟨k.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.isLt⟩, Prod.ext ?_ ?_⟩
      · funext i
        simp [lawvereBoolSet, lawvereSetProd, i.isLt]
      · funext j
        have hnot : ¬ (m + j.val < m) := Nat.not_lt.mpr (Nat.le_add_right m j.val)
        simp [lawvereBoolSet, lawvereSetProd, hnot]

/-- The $n$-fold power of the walking arrow category $\mathbf{2}^n$. -/
private def arrowPowCat (n : Nat) : SmallCat where
  Obj := Fin n → Bool
  Hom a b := PLift (∀ i : Fin n, a i = false ∨ b i = true)
  id a := ⟨fun i => by cases a i <;> simp⟩
  comp {a b c} g f := ⟨fun i => by
    cases f with | up hf =>
    cases g with | up hg =>
    have h1 := hf i; have h2 := hg i
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp_all⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Positive non-discrete `Cat`-valued Lawvere model: $F(n) = \mathbf{2}^n$. -/
private def lawvereArrowCat : CatFunctor lawvereSetCat where
  obj := arrowPowCat
  mapObj f x := fun i => x (f i)
  mapHom := fun {_ _} f {_ _} α => ⟨fun i => α.down (f i)⟩
  mapHom_id _ _ := rfl
  mapHom_comp := fun {_ _} _ {_ _ _} _ _ => rfl
  mapObj_id _ := rfl
  mapObj_comp _ _ _ := rfl
  mapHom_id_base _ := rfl
  mapHom_comp_base := fun {_ _ _} _ _ {_ _} _ => rfl

private theorem lawvereArrowCat_nondiscrete :
    ∃ (a b : (lawvereArrowCat.obj 1).Obj) (α : (lawvereArrowCat.obj 1).Hom a b),
      ¬ IsIso (lawvereArrowCat.obj 1) α := by
  refine ⟨fun _ => false, fun _ => true, ⟨fun _ => Or.inl rfl⟩, ?_⟩
  rintro ⟨⟨g⟩, _, _⟩
  have h := g ⟨0, Nat.zero_lt_one⟩
  simp at h

private theorem lawvereArrowCat_preserves : PreservesFinProdCat lawvereSetProd lawvereArrowCat := by
  constructor
  · refine ⟨⟨Fin.elim0⟩, fun a b => ⟨⟨fun i => Fin.elim0 i⟩, trivial, fun _ _ => rfl⟩⟩
  · intro m n
    constructor
    · -- Essential surjectivity
      intro x y
      let z : Fin (m + n) → Bool := fun k =>
        if h : k.val < m then x ⟨k.val, h⟩
        else y ⟨k.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.isLt⟩
      have hz1 : lawvereArrowCat.mapObj (lawvereSetProd.fst m n) z = x := by
        funext i; simp [lawvereArrowCat, lawvereSetProd, z, i.isLt]
      have hz2 : lawvereArrowCat.mapObj (lawvereSetProd.snd m n) z = y := by
        funext j
        have hnot : ¬ (m + j.val < m) := Nat.not_lt.mpr (Nat.le_add_right m j.val)
        simp [lawvereArrowCat, lawvereSetProd, z, hnot]
      refine ⟨z,
        castHom hz1.symm rfl ((arrowPowCat m).id x),
        castHom hz2.symm rfl ((arrowPowCat n).id y),
        ?_, ?_⟩
      · exact ⟨castHom rfl hz1.symm ((arrowPowCat m).id x), rfl, rfl⟩
      · exact ⟨castHom rfl hz2.symm ((arrowPowCat n).id y), rfl, rfl⟩
    · -- Full faithfulness
      intro z₁ z₂ ⟨β₁⟩ ⟨β₂⟩
      refine ⟨⟨fun k => by
        by_cases hk : k.val < m
        · exact β₁ ⟨k.val, hk⟩
        · have hle : m ≤ k.val := Nat.le_of_not_lt hk
          have hsub : m + (k.val - m) = k.val := Nat.add_sub_of_le hle
          have hfin : (⟨m + (k.val - m), hsub.symm ▸ k.isLt⟩ : Fin (m + n)) = k := Fin.ext hsub
          have hj := β₂ ⟨k.val - m, Nat.sub_lt_left_of_lt_add hle k.isLt⟩
          dsimp [lawvereArrowCat, lawvereSetProd] at hj
          rw [hfin] at hj
          exact hj⟩, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

/-- Negative `Set`-valued witness 1: constant `Bool` functor (fails terminal preservation). -/
private def constBoolSet : SetFunctor lawvereSetCat where
  obj _ := Bool
  map _ b := b
  map_id _ := rfl
  map_comp _ _ _ := rfl

private theorem constBoolSet_not_preserves :
    ¬ PreservesFinProdSet lawvereSetProd constBoolSet := by
  intro ⟨⟨_, huniq⟩, _⟩
  exact Bool.false_ne_true (huniq false true)

/-- Negative `Set`-valued witness 2: preserves terminal ($F(0) = \mathrm{Unit}$),
but fails binary products ($F(n+1) = \mathrm{Bool}$). -/
private def termUnitElseBoolObj : Nat → Type
  | 0 => Unit
  | _ + 1 => Bool

private def termUnitElseBoolMap : ∀ {m n : Nat}, (Fin n → Fin m) →
    termUnitElseBoolObj m → termUnitElseBoolObj n
  | _, 0, _, _ => ()
  | 0, _ + 1, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ _⟩)
  | _ + 1, _ + 1, _, b => b

private def termUnitElseBoolSet : SetFunctor lawvereSetCat where
  obj := termUnitElseBoolObj
  map := termUnitElseBoolMap
  map_id {m} x := by
    cases m with
    | zero => cases x; rfl
    | succ _ => rfl
  map_comp {m n k} g f x := by
    cases k with
    | zero => rfl
    | succ k' =>
        cases n with
        | zero => exact Fin.elim0 (g ⟨0, Nat.zero_lt_succ _⟩)
        | succ n' =>
            cases m with
            | zero => exact Fin.elim0 (f (g ⟨0, Nat.zero_lt_succ _⟩))
            | succ m' => rfl

private theorem termUnitElseBoolSet_not_preserves :
    ¬ PreservesFinProdSet lawvereSetProd termUnitElseBoolSet := by
  intro ⟨_, hbij⟩
  obtain ⟨z, hz⟩ := (hbij 1 1).2 (false, true)
  have h1 : z = false := congrArg Prod.fst hz
  have h2 : z = true := congrArg Prod.snd hz
  exact Bool.false_ne_true (h1.symm.trans h2)

/-- Negative `Cat`-valued witness: constant `arrowCat` on `unitCat`.
The total category $\int F \cong \mathbf{2}$ has all finite products preserved by $p$,
yet $F$ does not preserve finite products because the product projections fail to be
$p$-cocartesian. -/
private def constArrowCat : CatFunctor unitCat where
  obj _ := arrowCat
  mapObj _ a := a
  mapHom := fun {_ _} _ {_ _} α => α
  mapHom_id _ _ := rfl
  mapHom_comp := fun {_ _} _ {_ _ _} _ _ => rfl
  mapObj_id _ := rfl
  mapObj_comp _ _ _ := rfl
  mapHom_id_base _ := rfl
  mapHom_comp_base := fun {_ _ _} _ _ {_ _} _ => rfl

private theorem constArrowCat_has_preserved_finprod :
    HasPreservedFinProdCat unitCat constArrowCat := by
  constructor
  · refine ⟨⟨(), true⟩, ?_, ?_⟩
    · intro p
      refine ⟨⟨(), ⟨Or.inr rfl⟩⟩, trivial, ?_⟩
      intro φ _
      cases φ with | mk u α =>
      cases u; rfl
    · intro X
      exact ⟨(), trivial, fun f _ => by cases f; rfl⟩
  · intro x y
    refine ⟨⟨(), x.2 && y.2⟩,
      ⟨(), ⟨by dsimp [constArrowCat]; cases hx : x.2 <;> cases hy : y.2 <;> simp⟩⟩,
      ⟨(), ⟨by dsimp [constArrowCat]; cases hx : x.2 <;> cases hy : y.2 <;> simp⟩⟩, ?_, ?_⟩
    · intro w f g
      cases f with | mk _ f' =>
      cases f' with | up hf =>
      cases g with | mk _ g' =>
      cases g' with | up hg =>
      dsimp [constArrowCat] at hf hg
      have hpair : w.2 = false ∨ (x.2 && y.2) = true := by
        cases hw : w.2 <;> cases hx : x.2 <;> cases hy : y.2 <;> simp_all <;> rfl
      refine ⟨⟨(), ⟨hpair⟩⟩, ⟨rfl, rfl⟩, ?_⟩
      intro h _
      cases h with | mk u α =>
      cases u; rfl
    · intro W f g
      exact ⟨(), ⟨rfl, rfl⟩, fun h _ => by cases h; rfl⟩

private theorem constArrowCat_not_preserves :
    ¬ PreservesFinProdCat unitCatProd constArrowCat := by
  intro ⟨⟨_, huniq⟩, _⟩
  obtain ⟨⟨h⟩, _, _⟩ := huniq true false
  simp at h

end Witnesses

end OMA.P_mo_427318

open OMA.S_mo_427318 OMA.P_mo_427318 in
/-- Complete constructive solution for MO 427318. -/
theorem OMA.solution : type_of% @OMA.S_mo_427318.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Set-valued IFF
    intro C P F
    exact ⟨preservesFinProdSet_imp_hasPreserved P F, hasPreserved_imp_preservesFinProdSet P F⟩
  · -- (2) Cocartesian morphism characterization
    intro C F p q φ
    exact isCocartesian_iff_isIso F φ
  · -- (3) Cat-valued IFF
    intro C P F
    exact ⟨preservesFinProdCat_imp_cond P F, cond_imp_preservesFinProdCat P F⟩
  · -- (4a) Positive Set-valued Lawvere witness
    refine ⟨lawvereBoolSet, fun _ => rfl, lawvereBoolSet_preserves, ?_⟩
    exact preservesFinProdSet_imp_hasPreserved lawvereSetProd lawvereBoolSet lawvereBoolSet_preserves
  · -- (4b) Positive non-discrete Cat-valued Lawvere witness
    refine ⟨lawvereArrowCat, fun _ => rfl, lawvereArrowCat_nondiscrete,
      lawvereArrowCat_preserves, ?_⟩
    exact preservesFinProdCat_imp_cond lawvereSetProd lawvereArrowCat lawvereArrowCat_preserves
  · -- (5a) Negative Set-valued witness: fails terminal preservation
    refine ⟨constBoolSet, fun _ => rfl, constBoolSet_not_preserves, ?_⟩
    intro h
    exact constBoolSet_not_preserves (hasPreserved_imp_preservesFinProdSet lawvereSetProd constBoolSet h)
  · -- (5b) Negative Set-valued witness: preserves terminal, fails binary products
    refine ⟨termUnitElseBoolSet, ⟨⟨()⟩, fun x y => by cases x; cases y; rfl⟩,
      termUnitElseBoolSet_not_preserves, ?_⟩
    intro h
    exact termUnitElseBoolSet_not_preserves
      (hasPreserved_imp_preservesFinProdSet lawvereSetProd termUnitElseBoolSet h)
  · -- (5c) Negative Cat-valued witness: ∫ F has p-preserved finite products,
    --      yet F does not preserve finite products
    refine ⟨constArrowCat, rfl, constArrowCat_has_preserved_finprod,
      constArrowCat_not_preserves, ?_⟩
    intro h
    exact constArrowCat_not_preserves
      (cond_imp_preservesFinProdCat unitCatProd constArrowCat h)

