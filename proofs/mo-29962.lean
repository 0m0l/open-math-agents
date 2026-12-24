import OMAStatements.S_mo_29962

namespace OMA.P_mo_29962

open OMA.S_mo_29962

/-! ## Part 1: Full-Faithful-Essentially-Surjective Transport of Cartesian Closedness -/

private def IsFull {C D : SmallCat} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (h : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = h

private def IsFaithful {C D : SmallCat} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} {f g : C.Hom X Y}, F.map f = F.map g → f = g

private theorem emHom_ext {C : SmallCat} {T : Monad C} {A B : EMAlg T} {f g : EMHom A B}
    (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

private theorem comparisonFunctor_full {C : SmallCat} (T : Monad C) :
    IsFull (comparisonFunctor T) := by
  intro (X : C.Obj) (Y : C.Obj) (h : EMHom ((comparisonFunctor T).obj X) ((comparisonFunctor T).obj Y))
  refine ⟨C.comp (T.eta X) h.val, emHom_ext ?_⟩
  have hc : C.comp (T.mu X) h.val = C.comp (T.map h.val) (T.mu Y) := h.comm
  dsimp only [comparisonFunctor, kleisliCat, emCat] at hc ⊢
  rw [T.map_comp, C.comp_assoc, ← hc, ← C.comp_assoc, T.mu_eta_right X, C.id_comp]

private theorem comparisonFunctor_faithful {C : SmallCat} (T : Monad C) :
    IsFaithful (comparisonFunctor T) := by
  intro (X : C.Obj) (Y : C.Obj) (f : C.Hom X (T.obj Y)) (g : C.Hom X (T.obj Y)) h
  have hval : C.comp (T.map f) (T.mu Y) = C.comp (T.map g) (T.mu Y) := congrArg EMHom.val h
  have h1 := congrArg (C.comp (T.eta X)) hval
  rw [← C.comp_assoc, ← T.eta_nat f, C.comp_assoc, T.mu_eta_left Y, C.comp_id,
    ← C.comp_assoc, ← T.eta_nat g, C.comp_assoc, T.mu_eta_left Y, C.comp_id] at h1
  exact h1

private theorem iso_cancel_left {C : SmallCat} {X Y Z : C.Obj} (e : Iso (C := C) X Y)
    {f g : C.Hom Y Z} (h : C.comp e.hom f = C.comp e.hom g) : f = g := by
  have h1 := congrArg (C.comp e.inv) h
  rw [← C.comp_assoc, ← C.comp_assoc, e.inv_hom_id, C.id_comp, C.id_comp] at h1
  exact h1

private theorem iso_cancel_right {C : SmallCat} {X Y Z : C.Obj} (e : Iso (C := C) Y Z)
    {f g : C.Hom X Y} (h : C.comp f e.hom = C.comp g e.hom) : f = g := by
  have h1 := congrArg (fun t => C.comp t e.inv) h
  rw [C.comp_assoc, C.comp_assoc, e.hom_inv_id, C.comp_id, C.comp_id] at h1
  exact h1

private theorem hasTerminal_of_ffes {C D : SmallCat} (F : Functor C D)
    (hFull : IsFull F) (_hFaith : IsFaithful F) (hEss : IsEssSurj F)
    (hT : HasTerminal C) : HasTerminal D := by
  rcases hT with ⟨T, hTerm⟩
  refine ⟨F.obj T, fun Y => ?_⟩
  rcases hEss Y with ⟨X, ⟨e⟩⟩
  rcases hTerm X with ⟨t, ht⟩
  refine ⟨D.comp e.inv (F.map t), fun f => ?_⟩
  rcases hFull (D.comp e.hom f) with ⟨u, hu⟩
  have hut : u = t := ht u
  subst hut
  apply iso_cancel_left e
  rw [← D.comp_assoc, e.hom_inv_id, D.id_comp, hu]

private theorem hasTerminal_of_ffes_inv {C D : SmallCat} (F : Functor C D)
    (hFull : IsFull F) (hFaith : IsFaithful F) (hEss : IsEssSurj F)
    (hT : HasTerminal D) : HasTerminal C := by
  rcases hT with ⟨TD, hTerm⟩
  rcases hEss TD with ⟨TC, ⟨e⟩⟩
  refine ⟨TC, fun X => ?_⟩
  rcases hTerm (F.obj X) with ⟨tD, htD⟩
  rcases hFull (D.comp tD e.inv) with ⟨tC, htC⟩
  refine ⟨tC, fun f => ?_⟩
  apply hFaith
  apply iso_cancel_right e
  rw [htC, D.comp_assoc, e.inv_hom_id, D.comp_id]
  exact htD (D.comp (F.map f) e.hom)

private theorem isProductCone_map {C D : SmallCat} (F : Functor C D)
    (hFull : IsFull F) (hFaith : IsFaithful F) (hEss : IsEssSurj F)
    {P X Y : C.Obj} {p₁ : C.Hom P X} {p₂ : C.Hom P Y}
    (hP : IsProductCone C P X Y p₁ p₂) :
    IsProductCone D (F.obj P) (F.obj X) (F.obj Y) (F.map p₁) (F.map p₂) := by
  intro Z f g
  rcases hEss Z with ⟨W, ⟨e⟩⟩
  rcases hFull (D.comp e.hom f) with ⟨f', hf'⟩
  rcases hFull (D.comp e.hom g) with ⟨g', hg'⟩
  rcases hP W f' g' with ⟨h, h1, h2, huniq⟩
  refine ⟨D.comp e.inv (F.map h), ?_, ?_, ?_⟩
  · apply iso_cancel_left e
    rw [← D.comp_assoc, ← D.comp_assoc, e.hom_inv_id, D.id_comp, ← F.map_comp, h1, hf']
  · apply iso_cancel_left e
    rw [← D.comp_assoc, ← D.comp_assoc, e.hom_inv_id, D.id_comp, ← F.map_comp, h2, hg']
  · intro h' hh1 hh2
    rcases hFull (D.comp e.hom h') with ⟨k, hk⟩
    have hk1 : C.comp k p₁ = f' := hFaith (by rw [F.map_comp, hk, D.comp_assoc, hh1, hf'])
    have hk2 : C.comp k p₂ = g' := hFaith (by rw [F.map_comp, hk, D.comp_assoc, hh2, hg'])
    have hkh : k = h := huniq k hk1 hk2
    subst hkh
    apply iso_cancel_left e
    rw [← D.comp_assoc, e.hom_inv_id, D.id_comp, hk]

private theorem isProductCone_iso {C : SmallCat} {P P' X X' Y Y' : C.Obj}
    (eP : Iso (C := C) P P') (eX : Iso (C := C) X X') (eY : Iso (C := C) Y Y')
    {p₁ : C.Hom P X} {p₂ : C.Hom P Y}
    (hP : IsProductCone C P X Y p₁ p₂) :
    IsProductCone C P' X' Y'
      (C.comp eP.inv (C.comp p₁ eX.hom)) (C.comp eP.inv (C.comp p₂ eY.hom)) := by
  intro Z f g
  rcases hP Z (C.comp f eX.inv) (C.comp g eY.inv) with ⟨h, h1, h2, huniq⟩
  refine ⟨C.comp h eP.hom, ?_, ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc eP.hom, eP.hom_inv_id, C.id_comp,
      ← C.comp_assoc, h1, C.comp_assoc, eX.inv_hom_id, C.comp_id]
  · rw [C.comp_assoc, ← C.comp_assoc eP.hom, eP.hom_inv_id, C.id_comp,
      ← C.comp_assoc, h2, C.comp_assoc, eY.inv_hom_id, C.comp_id]
  · intro h' hh1 hh2
    have h'1 : C.comp (C.comp h' eP.inv) p₁ = C.comp f eX.inv := by
      apply iso_cancel_right eX
      rw [C.comp_assoc (C.comp h' eP.inv), C.comp_assoc h', hh1, C.comp_assoc f, eX.inv_hom_id, C.comp_id]
    have h'2 : C.comp (C.comp h' eP.inv) p₂ = C.comp g eY.inv := by
      apply iso_cancel_right eY
      rw [C.comp_assoc (C.comp h' eP.inv), C.comp_assoc h', hh2, C.comp_assoc g, eY.inv_hom_id, C.comp_id]
    have heq := huniq (C.comp h' eP.inv) h'1 h'2
    apply iso_cancel_right (⟨eP.inv, eP.hom, eP.inv_hom_id, eP.hom_inv_id⟩ : Iso P' P)
    rw [C.comp_assoc, eP.hom_inv_id, C.comp_id]
    exact heq

private def isoRefl {C : SmallCat} (X : C.Obj) : Iso (C := C) X X where
  hom := C.id X
  inv := C.id X
  hom_inv_id := C.id_comp (C.id X)
  inv_hom_id := C.id_comp (C.id X)

private theorem hasBinaryProducts_of_ffes {C D : SmallCat} (F : Functor C D)
    (hFull : IsFull F) (hFaith : IsFaithful F) (hEss : IsEssSurj F)
    (hProd : HasBinaryProducts C) : HasBinaryProducts D := by
  intro Y₁ Y₂
  rcases hEss Y₁ with ⟨X₁, ⟨e₁⟩⟩
  rcases hEss Y₂ with ⟨X₂, ⟨e₂⟩⟩
  rcases hProd X₁ X₂ with ⟨P, p₁, p₂, hP⟩
  have hFP := isProductCone_map F hFull hFaith hEss hP
  have hRes := isProductCone_iso (isoRefl (F.obj P)) e₁ e₂ hFP
  dsimp only [isoRefl] at hRes
  rw [D.id_comp, D.id_comp] at hRes
  exact ⟨F.obj P, D.comp (F.map p₁) e₁.hom, D.comp (F.map p₂) e₂.hom, hRes⟩

private theorem isProductCone_reflect {C D : SmallCat} (F : Functor C D)
    (hFull : IsFull F) (hFaith : IsFaithful F)
    {P X Y : C.Obj} {p₁ : C.Hom P X} {p₂ : C.Hom P Y}
    (hFP : IsProductCone D (F.obj P) (F.obj X) (F.obj Y) (F.map p₁) (F.map p₂)) :
    IsProductCone C P X Y p₁ p₂ := by
  intro Z f g
  rcases hFP (F.obj Z) (F.map f) (F.map g) with ⟨hD, h1, h2, huniq⟩
  rcases hFull hD with ⟨h, hh⟩
  refine ⟨h, ?_, ?_, ?_⟩
  · exact hFaith (by rw [F.map_comp, hh, h1])
  · exact hFaith (by rw [F.map_comp, hh, h2])
  · intro h' hh1 hh2
    apply hFaith
    rw [hh]
    exact huniq (F.map h') (by rw [← F.map_comp, hh1]) (by rw [← F.map_comp, hh2])

private theorem hasBinaryProducts_of_ffes_inv {C D : SmallCat} (F : Functor C D)
    (hFull : IsFull F) (hFaith : IsFaithful F) (hEss : IsEssSurj F)
    (hProd : HasBinaryProducts D) : HasBinaryProducts C := by
  intro X₁ X₂
  rcases hProd (F.obj X₁) (F.obj X₂) with ⟨PD, p₁D, p₂D, hPD⟩
  rcases hEss PD with ⟨PC, ⟨eP⟩⟩
  rcases hFull (D.comp eP.hom p₁D) with ⟨p₁, hp₁⟩
  rcases hFull (D.comp eP.hom p₂D) with ⟨p₂, hp₂⟩
  have hConeD := isProductCone_iso (⟨eP.inv, eP.hom, eP.inv_hom_id, eP.hom_inv_id⟩ : Iso PD (F.obj PC))
    (isoRefl (F.obj X₁)) (isoRefl (F.obj X₂)) hPD
  dsimp only [isoRefl] at hConeD
  rw [D.comp_id, D.comp_id, ← hp₁, ← hp₂] at hConeD
  exact ⟨PC, p₁, p₂, isProductCone_reflect F hFull hFaith hConeD⟩

private theorem hasExponentials_of_ffes {C D : SmallCat} (F : Functor C D)
    (hFull : IsFull F) (hFaith : IsFaithful F) (hEss : IsEssSurj F)
    (hExp : HasExponentials C) : HasExponentials D := by
  intro Y₁ Y₂
  rcases hEss Y₁ with ⟨X₁, ⟨e₁⟩⟩
  rcases hEss Y₂ with ⟨X₂, ⟨e₂⟩⟩
  rcases hExp X₁ X₂ with ⟨E, P, p₁, p₂, ev, hP, hUniv⟩
  have hFP := isProductCone_map F hFull hFaith hEss hP
  have hCone : IsProductCone D (F.obj P) (F.obj E) Y₁ (F.map p₁) (D.comp (F.map p₂) e₁.hom) := by
    have h := isProductCone_iso (isoRefl (F.obj P)) (isoRefl (F.obj E)) e₁ hFP
    dsimp only [isoRefl] at h
    rw [D.id_comp, D.id_comp, D.comp_id] at h
    exact h
  refine ⟨F.obj E, F.obj P, F.map p₁, D.comp (F.map p₂) e₁.hom, D.comp (F.map ev) e₂.hom, hCone, ?_⟩
  intro ZD QD q₁D q₂D hQD fD
  rcases hEss ZD with ⟨ZC, ⟨eZ⟩⟩
  rcases hEss QD with ⟨QC, ⟨eQ⟩⟩
  rcases hFull (D.comp eQ.hom (D.comp q₁D eZ.inv)) with ⟨q₁C, hq₁C⟩
  rcases hFull (D.comp eQ.hom (D.comp q₂D e₁.inv)) with ⟨q₂C, hq₂C⟩
  rcases hFull (D.comp eQ.hom (D.comp fD e₂.inv)) with ⟨fC, hfC⟩
  have hQC : IsProductCone C QC ZC X₁ q₁C q₂C := by
    have hQ2 := isProductCone_iso (⟨eQ.inv, eQ.hom, eQ.inv_hom_id, eQ.hom_inv_id⟩ : Iso QD (F.obj QC))
      (⟨eZ.inv, eZ.hom, eZ.inv_hom_id, eZ.hom_inv_id⟩ : Iso ZD (F.obj ZC))
      (⟨e₁.inv, e₁.hom, e₁.inv_hom_id, e₁.hom_inv_id⟩ : Iso Y₁ (F.obj X₁)) hQD
    dsimp only at hQ2
    rw [← hq₁C, ← hq₂C] at hQ2
    exact isProductCone_reflect F hFull hFaith hQ2
  rcases hUniv ZC QC q₁C q₂C hQC fC with ⟨gC, hgC, hgUniq⟩
  refine ⟨D.comp eZ.inv (F.map gC), ?_, ?_⟩
  · intro mD hm1 hm2
    rcases hFull (D.comp eQ.hom mD) with ⟨mC, hmC⟩
    have hm1C : C.comp mC p₁ = C.comp q₁C gC := by
      apply hFaith
      rw [F.map_comp, F.map_comp, hmC, hq₁C, D.comp_assoc eQ.hom, hm1,
        D.comp_assoc eQ.hom, D.comp_assoc q₁D]
    have hm2C : C.comp mC p₂ = q₂C := by
      apply hFaith
      rw [F.map_comp, hmC, hq₂C]
      apply iso_cancel_right e₁
      calc D.comp (D.comp (D.comp eQ.hom mD) (F.map p₂)) e₁.hom
        _ = D.comp eQ.hom (D.comp mD (D.comp (F.map p₂) e₁.hom)) := by
            rw [D.comp_assoc eQ.hom, D.comp_assoc eQ.hom, D.comp_assoc mD]
        _ = D.comp eQ.hom q₂D := by rw [hm2]
        _ = D.comp (D.comp eQ.hom (D.comp q₂D e₁.inv)) e₁.hom := by
            rw [D.comp_assoc eQ.hom, D.comp_assoc q₂D, e₁.inv_hom_id, D.comp_id]
    have hevC := hgC mC hm1C hm2C
    apply iso_cancel_left eQ
    apply iso_cancel_right (⟨e₂.inv, e₂.hom, e₂.inv_hom_id, e₂.hom_inv_id⟩ : Iso Y₂ (F.obj X₂))
    dsimp only
    rw [D.comp_assoc eQ.hom, D.comp_assoc mD, D.comp_assoc (F.map ev), e₂.hom_inv_id, D.comp_id,
      ← D.comp_assoc eQ.hom, ← hmC, ← F.map_comp, hevC, hfC, D.comp_assoc]
  · intro g'D hg'D
    rcases hFull (D.comp eZ.hom g'D) with ⟨g'C, hg'C⟩
    have hEqC : g'C = gC := by
      apply hgUniq g'C
      intro mC hm1C hm2C
      have hmD1 : D.comp (D.comp eQ.inv (F.map mC)) (F.map p₁) = D.comp q₁D g'D := by
        apply iso_cancel_left eQ
        rw [← D.comp_assoc eQ.hom, ← D.comp_assoc eQ.hom, eQ.hom_inv_id, D.id_comp, ← F.map_comp,
          hm1C, F.map_comp, hq₁C, hg'C, D.comp_assoc eQ.hom, D.comp_assoc q₁D,
          ← D.comp_assoc eZ.inv, eZ.inv_hom_id, D.id_comp]
      have hmD2 : D.comp (D.comp eQ.inv (F.map mC)) (D.comp (F.map p₂) e₁.hom) = q₂D := by
        apply iso_cancel_left eQ
        rw [← D.comp_assoc eQ.hom, ← D.comp_assoc eQ.hom, eQ.hom_inv_id, D.id_comp, ← D.comp_assoc,
          ← F.map_comp, hm2C, hq₂C, D.comp_assoc eQ.hom, D.comp_assoc q₂D, e₁.inv_hom_id, D.comp_id]
      have hEvD := hg'D (D.comp eQ.inv (F.map mC)) hmD1 hmD2
      apply hFaith
      rw [hfC]
      apply iso_cancel_right e₂
      rw [D.comp_assoc eQ.hom, D.comp_assoc fD, e₂.inv_hom_id, D.comp_id, ← hEvD,
        ← D.comp_assoc eQ.hom, ← D.comp_assoc eQ.hom, eQ.hom_inv_id, D.id_comp, F.map_comp,
        D.comp_assoc]
    subst hEqC
    apply iso_cancel_left eZ
    rw [← D.comp_assoc, eZ.hom_inv_id, D.id_comp, hg'C]

private theorem hasExponentials_of_ffes_inv {C D : SmallCat} (F : Functor C D)
    (hFull : IsFull F) (hFaith : IsFaithful F) (hEss : IsEssSurj F)
    (hExp : HasExponentials D) : HasExponentials C := by
  intro X₁ X₂
  rcases hExp (F.obj X₁) (F.obj X₂) with ⟨ED, PD, p₁D, p₂D, evD, hPD, hUnivD⟩
  rcases hEss ED with ⟨EC, ⟨eE⟩⟩
  rcases hEss PD with ⟨PC, ⟨eP⟩⟩
  rcases hFull (D.comp eP.hom (D.comp p₁D eE.inv)) with ⟨p₁C, hp₁C⟩
  rcases hFull (D.comp eP.hom p₂D) with ⟨p₂C, hp₂C⟩
  rcases hFull (D.comp eP.hom evD) with ⟨evC, hevC⟩
  have hConeD : IsProductCone D (F.obj PC) (F.obj EC) (F.obj X₁) (F.map p₁C) (F.map p₂C) := by
    have h := isProductCone_iso (⟨eP.inv, eP.hom, eP.inv_hom_id, eP.hom_inv_id⟩ : Iso PD (F.obj PC))
      (⟨eE.inv, eE.hom, eE.inv_hom_id, eE.hom_inv_id⟩ : Iso ED (F.obj EC))
      (isoRefl (F.obj X₁)) hPD
    dsimp only [isoRefl] at h
    rw [D.comp_id, ← hp₁C, ← hp₂C] at h
    exact h
  refine ⟨EC, PC, p₁C, p₂C, evC, isProductCone_reflect F hFull hFaith hConeD, ?_⟩
  intro ZC QC q₁C q₂C hQC fC
  have hFQ := isProductCone_map F hFull hFaith hEss hQC
  rcases hUnivD (F.obj ZC) (F.obj QC) (F.map q₁C) (F.map q₂C) hFQ (F.map fC) with ⟨gD, hgD, hgUniqD⟩
  rcases hFull (D.comp gD eE.inv) with ⟨gC, hgC⟩
  refine ⟨gC, ?_, ?_⟩
  · intro mC hm1 hm2
    have hmD1 : D.comp (D.comp (F.map mC) eP.hom) p₁D = D.comp (F.map q₁C) gD := by
      apply iso_cancel_right (⟨eE.inv, eE.hom, eE.inv_hom_id, eE.hom_inv_id⟩ : Iso ED (F.obj EC))
      dsimp only
      rw [D.comp_assoc, D.comp_assoc, ← hp₁C, ← F.map_comp, hm1, F.map_comp, hgC, D.comp_assoc]
    have hmD2 : D.comp (D.comp (F.map mC) eP.hom) p₂D = F.map q₂C := by
      rw [D.comp_assoc, ← hp₂C, ← F.map_comp, hm2]
    have hEv := hgD (D.comp (F.map mC) eP.hom) hmD1 hmD2
    apply hFaith
    rw [F.map_comp, hevC, ← D.comp_assoc, hEv]
  · intro g'C hg'C
    have hEqD : D.comp (F.map g'C) eE.hom = gD := by
      apply hgUniqD (D.comp (F.map g'C) eE.hom)
      intro mD hmD1 hmD2
      rcases hFull (D.comp mD eP.inv) with ⟨mC, hmC⟩
      have hm1C : C.comp mC p₁C = C.comp q₁C g'C := by
        apply hFaith
        rw [F.map_comp, F.map_comp, hmC, hp₁C, D.comp_assoc, ← D.comp_assoc eP.inv,
          eP.inv_hom_id, D.id_comp, ← D.comp_assoc, hmD1, D.comp_assoc, D.comp_assoc,
          eE.hom_inv_id, D.comp_id]
      have hm2C : C.comp mC p₂C = q₂C := by
        apply hFaith
        rw [F.map_comp, hmC, hp₂C, D.comp_assoc, ← D.comp_assoc eP.inv,
          eP.inv_hom_id, D.id_comp, hmD2]
      have hEvC := hg'C mC hm1C hm2C
      have hEvF := congrArg F.map hEvC
      rw [F.map_comp, hmC, hevC, D.comp_assoc, ← D.comp_assoc eP.inv, eP.inv_hom_id, D.id_comp] at hEvF
      exact hEvF
    apply hFaith
    rw [hgC, ← hEqD, D.comp_assoc, eE.hom_inv_id, D.comp_id]

private theorem part1_essSurj_iff {C : SmallCat} (T : Monad C)
    (hEss : IsEssSurj (comparisonFunctor T)) :
    IsCartesianClosed (kleisliCat T) ↔ IsCartesianClosed (emCat T) := by
  have hFull : IsFull (comparisonFunctor T) := comparisonFunctor_full T
  have hFaith : IsFaithful (comparisonFunctor T) := comparisonFunctor_faithful T
  constructor
  · rintro ⟨hT, hP, hE⟩
    exact ⟨hasTerminal_of_ffes _ hFull hFaith hEss hT,
      hasBinaryProducts_of_ffes _ hFull hFaith hEss hP,
      hasExponentials_of_ffes _ hFull hFaith hEss hE⟩
  · rintro ⟨hT, hP, hE⟩
    exact ⟨hasTerminal_of_ffes_inv _ hFull hFaith hEss hT,
      hasBinaryProducts_of_ffes_inv _ hFull hFaith hEss hP,
      hasExponentials_of_ffes_inv _ hFull hFaith hEss hE⟩

/-! ## Part 2: Idempotent Monads Have Essentially Surjective Comparison Functors -/

private theorem idempotent_essSurj {C : SmallCat} (T : Monad C)
    (hIdem : IsIdempotentMonad T) : IsEssSurj (comparisonFunctor T) := by
  intro (A : EMAlg T)
  rcases hIdem A.carrier with ⟨g, hmg, hgm⟩
  have hEtaEqG : T.eta (T.obj A.carrier) = g := by
    calc T.eta (T.obj A.carrier)
      _ = C.comp (T.eta (T.obj A.carrier)) (C.id (T.obj (T.obj A.carrier))) := (C.comp_id _).symm
      _ = C.comp (T.eta (T.obj A.carrier)) (C.comp (T.mu A.carrier) g) := by rw [hmg]
      _ = C.comp (C.comp (T.eta (T.obj A.carrier)) (T.mu A.carrier)) g := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.id (T.obj A.carrier)) g := by rw [T.mu_eta_left A.carrier]
      _ = g := C.id_comp g
  have hMapEtaEqG : T.map (T.eta A.carrier) = g := by
    calc T.map (T.eta A.carrier)
      _ = C.comp (T.map (T.eta A.carrier)) (C.id (T.obj (T.obj A.carrier))) := (C.comp_id _).symm
      _ = C.comp (T.map (T.eta A.carrier)) (C.comp (T.mu A.carrier) g) := by rw [hmg]
      _ = C.comp (C.comp (T.map (T.eta A.carrier)) (T.mu A.carrier)) g := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.id (T.obj A.carrier)) g := by rw [T.mu_eta_right A.carrier]
      _ = g := C.id_comp g
  have hAlgEta : C.comp A.alg (T.eta A.carrier) = C.id (T.obj A.carrier) := by
    rw [T.eta_nat A.alg, hEtaEqG, ← hMapEtaEqG, ← T.map_comp, A.alg_eta, T.map_id]
  refine ⟨A.carrier, ⟨{
    hom := { val := A.alg, comm := A.alg_mu.symm }
    inv := {
      val := T.eta A.carrier
      comm := by dsimp only [comparisonFunctor]; rw [hAlgEta, T.mu_eta_right A.carrier]
    }
    hom_inv_id := emHom_ext hAlgEta
    inv_hom_id := emHom_ext A.alg_eta
  }⟩⟩

private theorem part2_idempotent_iff {C : SmallCat} (T : Monad C)
    (hIdem : IsIdempotentMonad T) :
    IsCartesianClosed (kleisliCat T) ↔ IsCartesianClosed (emCat T) :=
  part1_essSurj_iff T (idempotent_essSurj T hIdem)

/-! ## Part 3: Constructive Finite-Set Bijections (Zero Classical.choice) -/

private def finEquivProd (m n : Nat) : Fin (m * n) ≃ Fin m × Fin n where
  toFun := fun i =>
    have hn : 0 < n := by
      cases n with
      | zero => simp at i; exact i.elim0
      | succ k => exact Nat.succ_pos k
    (⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ i.isLt)⟩,
     ⟨i.val % n, Nat.mod_lt i.val hn⟩)
  invFun := fun p =>
    ⟨p.1.val * n + p.2.val, by
      have h1 : (p.1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n p.1.isLt
      have h2 : p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le h2 h1⟩
  left_inv := fun i => by
    apply Fin.ext
    dsimp only
    have h := Nat.div_add_mod i.val n
    rw [Nat.mul_comm] at h
    exact h
  right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [Nat.mul_comm a n, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
    · rw [Nat.mul_comm a n, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private def finEquivFun : ∀ (m n : Nat), Fin (n ^ m) ≃ (Fin m → Fin n)
  | 0, n => {
      toFun := fun _ i => i.elim0
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun i => by apply Fin.ext; dsimp only; have hi := i.isLt; simp [Nat.pow_zero] at hi; omega
      right_inv := fun f => by funext i; exact i.elim0
    }
  | m + 1, n =>
      let ih := finEquivFun m n
      let ep := finEquivProd (n ^ m) n
      {
        toFun := fun i j =>
          if h : j.val < m then ih (ep i).1 ⟨j.val, h⟩
          else (ep i).2
        invFun := fun f =>
          ep.symm (ih.symm (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩),
                   f ⟨m, Nat.lt_succ_self m⟩)
        left_inv := fun i => by
          have h1 : (fun k : Fin m =>
              if h : k.val < m then ih (ep i).1 ⟨k.val, h⟩ else (ep i).2) = ih (ep i).1 := by
            funext k; simp [k.isLt]
          have h2 : (if h : m < m then ih (ep i).1 ⟨m, h⟩ else (ep i).2) = (ep i).2 := by
            simp
          dsimp only
          have he : ((ep i).1, (ep i).2) = ep i := rfl
          rw [h1, h2, ih.symm_apply_apply, he]
          exact ep.symm_apply_apply i
        right_inv := fun f => by
          funext j
          dsimp only
          rw [ep.apply_symm_apply, ih.apply_symm_apply]
          rcases Decidable.em (j.val < m) with h | h
          · simp [h]
          · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
            simp [hjm]
      }

private def finPredStep {n : Nat} (k : Fin (n + 1)) (x : Fin (n + 1)) (h : x ≠ k) : Fin n :=
  if hx : x.val < k.val then
    ⟨x.val, Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ k.isLt)⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ k.val := fun heq => h (Fin.ext heq)
      have hgt : k.val < x.val := by omega
      have hlt : x.val < n + 1 := x.isLt
      omega⟩

private def finInsertStep {n : Nat} (k : Fin (n + 1)) (y : Fin n) : Fin (n + 1) :=
  if y.val < k.val then
    ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
  else
    ⟨y.val + 1, Nat.succ_lt_succ y.isLt⟩

private theorem finInsertStep_ne {n : Nat} (k : Fin (n + 1)) (y : Fin n) :
    finInsertStep k y ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [finInsertStep] at hv
  rcases Decidable.em (y.val < k.val) with hy | hy
  · simp [hy] at hv; omega
  · simp [hy] at hv; omega

private theorem finPred_insert {n : Nat} (k : Fin (n + 1)) (y : Fin n) :
    finPredStep k (finInsertStep k y) (finInsertStep_ne k y) = y := by
  apply Fin.ext
  dsimp only [finPredStep, finInsertStep]
  rcases Decidable.em (y.val < k.val) with hy | hy
  · simp [hy]
  · have hge : ¬ (y.val + 1 < k.val) := by omega
    simp [hy, hge]

private theorem finPredStep_congr {n : Nat} {k x₁ x₂ : Fin (n + 1)} (heq : x₁ = x₂)
    (h1 : x₁ ≠ k) (h2 : x₂ ≠ k) : finPredStep k x₁ h1 = finPredStep k x₂ h2 := by
  cases heq; rfl

private theorem finInsert_pred {n : Nat} (k : Fin (n + 1)) (x : Fin (n + 1)) (h : x ≠ k) :
    finInsertStep k (finPredStep k x h) = x := by
  apply Fin.ext
  dsimp only [finPredStep, finInsertStep]
  have hne : x.val ≠ k.val := fun heq => h (Fin.ext heq)
  rcases Decidable.em (x.val < k.val) with hx | hx
  · simp [hx]
  · have hge : ¬ (x.val - 1 < k.val) := by omega
    simp [hx, hge]
    omega

private theorem finEquiv_inj : ∀ {m n : Nat}, (Fin m ≃ Fin n) → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, e => (e.symm ⟨0, Nat.succ_pos n⟩).elim0
  | m + 1, 0, e => (e ⟨0, Nat.succ_pos m⟩).elim0
  | m + 1, n + 1, e => by
      let k : Fin (n + 1) := e ⟨m, Nat.lt_succ_self m⟩
      let e' : Fin m ≃ Fin n := {
        toFun := fun x =>
          finPredStep k (e ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) (by
            intro heq
            have hinj := e.injective heq
            have hv : x.val = m := congrArg Fin.val hinj
            have hlt := x.isLt
            omega)
        invFun := fun y =>
          let z := e.symm (finInsertStep k y)
          ⟨z.val, by
            have hne : z ≠ ⟨m, Nat.lt_succ_self m⟩ := by
              intro heq
              have h1 := congrArg e heq
              rw [e.apply_symm_apply] at h1
              exact finInsertStep_ne k y h1
            have hnv : z.val ≠ m := fun heq => hne (Fin.ext heq)
            have hlt := z.isLt
            omega⟩
        left_inv := fun x => by
          apply Fin.ext
          dsimp only
          rw [finInsert_pred, e.symm_apply_apply]
        right_inv := fun y => by
          dsimp only
          have heq : e ⟨(e.symm (finInsertStep k y)).val, (e.symm (finInsertStep k y)).isLt⟩ = finInsertStep k y :=
            e.apply_symm_apply (finInsertStep k y)
          exact (finPredStep_congr heq _ (finInsertStep_ne k y)).trans (finPred_insert k y)
      }
      exact congrArg Nat.succ (finEquiv_inj e')

private def allFin : ∀ (n : Nat), (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && p ⟨n, Nat.lt_succ_self n⟩

private theorem allFin_eq_true {n : Nat} {p : Fin n → Bool} :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
      constructor
      · intro _ i; exact i.elim0
      · intro _; rfl
  | succ n ih =>
      dsimp only [allFin]
      rw [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ i
        rcases Decidable.em (i.val < n) with h | h
        · exact h1 ⟨i.val, h⟩
        · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
          rw [hi]; exact h2
      · intro h
        exact ⟨fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, h ⟨n, Nat.lt_succ_self n⟩⟩

private theorem filterFinEquiv : ∀ {n : Nat} (p : Fin n → Bool),
    ∃ k : Nat, Nonempty (Fin k ≃ {x : Fin n // p x = true})
  | 0, p =>
      ⟨0, ⟨{
        toFun := fun i => i.elim0
        invFun := fun x => x.1.elim0
        left_inv := fun i => i.elim0
        right_inv := fun x => x.1.elim0
      }⟩⟩
  | n + 1, p => by
      rcases filterFinEquiv (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨k, ⟨e⟩⟩
      cases hp : p ⟨n, Nat.lt_succ_self n⟩
      · refine ⟨k, ⟨{
          toFun := fun i => ⟨⟨(e i).1.val, Nat.lt_succ_of_lt (e i).1.isLt⟩, (e i).2⟩
          invFun := fun x =>
            e.symm ⟨⟨x.1.val, by
              have hne : x.1.val ≠ n := by
                intro heq
                have hx : x.1 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
                have h2 := x.2
                rw [hx, hp] at h2
                cases h2
              have hlt := x.1.isLt
              omega⟩, x.2⟩
          left_inv := fun i => by
            dsimp only
            have h1 : (⟨⟨(e i).1.val, _⟩, (e i).2⟩ : {y : Fin n // p ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ = true}) = e i := rfl
            rw [h1, e.symm_apply_apply]
          right_inv := fun x => by
            apply Subtype.ext; apply Fin.ext
            dsimp only
            rw [e.apply_symm_apply]
        }⟩⟩
      · refine ⟨k + 1, ⟨{
          toFun := fun i =>
            if h : i.val < k then
              ⟨⟨(e ⟨i.val, h⟩).1.val, Nat.lt_succ_of_lt (e ⟨i.val, h⟩).1.isLt⟩, (e ⟨i.val, h⟩).2⟩
            else
              ⟨⟨n, Nat.lt_succ_self n⟩, hp⟩
          invFun := fun x =>
            if h : x.1.val < n then
              ⟨(e.symm ⟨⟨x.1.val, h⟩, x.2⟩).val, Nat.lt_succ_of_lt (e.symm ⟨⟨x.1.val, h⟩, x.2⟩).isLt⟩
            else
              ⟨k, Nat.lt_succ_self k⟩
          left_inv := fun i => by
            apply Fin.ext
            dsimp only
            rcases Decidable.em (i.val < k) with h | h
            · have hlt : (e ⟨i.val, h⟩).1.val < n := (e ⟨i.val, h⟩).1.isLt
              simp only [h, ↓reduceDIte, hlt]
              have h2 : (⟨⟨(e ⟨i.val, h⟩).1.val, hlt⟩, (e ⟨i.val, h⟩).2⟩ :
                  {y : Fin n // p ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ = true}) = e ⟨i.val, h⟩ := rfl
              rw [h2, e.symm_apply_apply]
            · have hi : i.val = k := by have := i.isLt; omega
              simp [hi]
          right_inv := fun x => by
            apply Subtype.ext; apply Fin.ext
            dsimp only
            rcases Decidable.em (x.1.val < n) with h | h
            · have hk : (e.symm ⟨⟨x.1.val, h⟩, x.2⟩).val < k := (e.symm ⟨⟨x.1.val, h⟩, x.2⟩).isLt
              simp only [h, ↓reduceDIte, hk]
              have h2 : (⟨(e.symm ⟨⟨x.1.val, h⟩, x.2⟩).val, hk⟩ : Fin k) = e.symm ⟨⟨x.1.val, h⟩, x.2⟩ := rfl
              rw [h2, e.apply_symm_apply]
            · have hxn : x.1.val = n := by have := x.1.isLt; omega
              simp [hxn]
        }⟩⟩

/-! ## Part 4: Non-Idempotent Positive Witness (`finSetCat` + Rectangular Band Monad) -/

private abbrev finSetCat : SmallCat where
  Obj := Nat
  Hom := fun m n => Fin m → Fin n
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private abbrev rectBandMonad : Monad finSetCat where
  obj := fun n => n * n
  map := fun {m n} f i =>
    let p := finEquivProd m m i
    (finEquivProd n n).symm (f p.1, f p.2)
  map_id := fun n => by
    funext i
    dsimp only [finSetCat]
    exact (finEquivProd n n).symm_apply_apply i
  map_comp := fun {m n k} f g => by
    funext i
    dsimp only [finSetCat]
    rw [(finEquivProd n n).apply_symm_apply]
  eta := fun n x => (finEquivProd n n).symm (x, x)
  eta_nat := fun {m n} f => by
    funext x
    dsimp only [finSetCat]
    rw [(finEquivProd m m).apply_symm_apply]
  mu := fun n i =>
    let p := finEquivProd (n * n) (n * n) i
    (finEquivProd n n).symm ((finEquivProd n n p.1).1, (finEquivProd n n p.2).2)
  mu_nat := fun {m n} f => by
    funext i
    dsimp only [finSetCat]
    rw [(finEquivProd (n * n) (n * n)).apply_symm_apply, (finEquivProd n n).apply_symm_apply,
      (finEquivProd n n).apply_symm_apply, (finEquivProd m m).apply_symm_apply]
  mu_assoc := fun n => by
    funext i
    dsimp only [finSetCat]
    simp only [Equiv.apply_symm_apply]
  mu_eta_left := fun n => by
    funext i
    dsimp only [finSetCat]
    rw [(finEquivProd (n * n) (n * n)).apply_symm_apply]
    exact (finEquivProd n n).symm_apply_apply i
  mu_eta_right := fun n => by
    funext i
    dsimp only [finSetCat]
    rw [(finEquivProd (n * n) (n * n)).apply_symm_apply, (finEquivProd n n).apply_symm_apply,
      (finEquivProd n n).apply_symm_apply]
    exact (finEquivProd n n).symm_apply_apply i

private theorem rectBandMonad_not_idempotent : ¬ IsIdempotentMonad rectBandMonad := by
  intro hIdem
  rcases hIdem 2 with ⟨g, hmg, hgm⟩
  have e : Fin 16 ≃ Fin 4 := {
    toFun := rectBandMonad.mu 2
    invFun := g
    left_inv := fun x => congrFun hmg x
    right_inv := fun y => congrFun hgm y
  }
  have h16 : (16 : Nat) = 4 := finEquiv_inj e
  cases h16

private def leftZero2 : EMAlg rectBandMonad where
  carrier := 2
  alg := fun i => (finEquivProd 2 2 i).1
  alg_eta := by
    funext x
    dsimp only [finSetCat, rectBandMonad]
    rw [(finEquivProd 2 2).apply_symm_apply]
  alg_mu := by
    funext i
    dsimp only [finSetCat, rectBandMonad]
    rw [(finEquivProd 2 2).apply_symm_apply, (finEquivProd 2 2).apply_symm_apply]

private theorem rectBandMonad_not_essSurj : ¬ IsEssSurj (comparisonFunctor rectBandMonad) := by
  intro hEss
  rcases hEss leftZero2 with ⟨(n : Nat), ⟨e⟩⟩
  have eFin : Fin (n * n) ≃ Fin 2 := {
    toFun := e.hom.val
    invFun := e.inv.val
    left_inv := fun x => congrFun (congrArg EMHom.val e.hom_inv_id) x
    right_inv := fun y => congrFun (congrArg EMHom.val e.inv_hom_id) y
  }
  have hsq : n * n = 2 := finEquiv_inj eFin
  match n with
  | 0 => simp at hsq
  | 1 => simp at hsq
  | k + 2 =>
      have hge : 4 ≤ (k + 2) * (k + 2) := by
        have h1 : 2 ≤ k + 2 := by omega
        exact Nat.mul_le_mul h1 h1
      omega

private theorem kleisli_rectBand_ccc : IsCartesianClosed (kleisliCat rectBandMonad) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Terminal: `1`
    refine ⟨(1 : Nat), fun (X : Nat) => ⟨fun _ => ⟨0, by decide⟩, fun f => ?_⟩⟩
    funext x; apply Fin.ext; dsimp only; have := (f x).isLt; dsimp only [rectBandMonad] at this; omega
  · -- Binary products: `m * n`
    intro (m : Nat) (n : Nat)
    let p₁ : Fin (m * n) → Fin (m * m) := fun i =>
      rectBandMonad.eta m (finEquivProd m n i).1
    let p₂ : Fin (m * n) → Fin (n * n) := fun i =>
      rectBandMonad.eta n (finEquivProd m n i).2
    refine ⟨m * n, p₁, p₂, fun (Z : Nat) f g => ?_⟩
    let h : Fin Z → Fin ((m * n) * (m * n)) := fun z =>
      let fm := finEquivProd m m (f z)
      let gn := finEquivProd n n (g z)
      (finEquivProd (m * n) (m * n)).symm
        ((finEquivProd m n).symm (fm.1, gn.1), (finEquivProd m n).symm (fm.2, gn.2))
    refine ⟨h, ?_, ?_, ?_⟩
    · funext z
      dsimp only [kleisliCat, finSetCat, rectBandMonad, h, p₁]
      rw [(finEquivProd (m * n) (m * n)).apply_symm_apply, (finEquivProd (m * m) (m * m)).apply_symm_apply,
        (finEquivProd m m).apply_symm_apply, (finEquivProd m m).apply_symm_apply,
        (finEquivProd m n).apply_symm_apply, (finEquivProd m n).apply_symm_apply]
      exact (finEquivProd m m).symm_apply_apply (f z)
    · funext z
      dsimp only [kleisliCat, finSetCat, rectBandMonad, h, p₂]
      rw [(finEquivProd (m * n) (m * n)).apply_symm_apply, (finEquivProd (n * n) (n * n)).apply_symm_apply,
        (finEquivProd n n).apply_symm_apply, (finEquivProd n n).apply_symm_apply,
        (finEquivProd m n).apply_symm_apply, (finEquivProd m n).apply_symm_apply]
      exact (finEquivProd n n).symm_apply_apply (g z)
    · intro h' hh1 hh2
      funext z
      have h1z := congrFun hh1 z
      have h2z := congrFun hh2 z
      dsimp only [kleisliCat, finSetCat, rectBandMonad, p₁, p₂] at h1z h2z
      rw [(finEquivProd (m * m) (m * m)).apply_symm_apply, (finEquivProd m m).apply_symm_apply,
        (finEquivProd m m).apply_symm_apply] at h1z
      rw [(finEquivProd (n * n) (n * n)).apply_symm_apply, (finEquivProd n n).apply_symm_apply,
        (finEquivProd n n).apply_symm_apply] at h2z
      have h1p := congrArg (finEquivProd m m) h1z
      have h2p := congrArg (finEquivProd n n) h2z
      rw [(finEquivProd m m).apply_symm_apply] at h1p
      rw [(finEquivProd n n).apply_symm_apply] at h2p
      apply (finEquivProd (m * n) (m * n)).injective
      dsimp only [h]
      rw [(finEquivProd (m * n) (m * n)).apply_symm_apply]
      have h1a := congrArg Prod.fst h1p
      have h1b := congrArg Prod.snd h1p
      have h2a := congrArg Prod.fst h2p
      have h2b := congrArg Prod.snd h2p
      apply Prod.ext
      · apply (finEquivProd m n).injective
        rw [(finEquivProd m n).apply_symm_apply]
        exact Prod.ext h1a h2a
      · apply (finEquivProd m n).injective
        rw [(finEquivProd m n).apply_symm_apply]
        exact Prod.ext h1b h2b
  · -- Exponentials: `n ^ m`
    intro (m : Nat) (n : Nat)
    let E := n ^ m
    let P := E * m
    let p₁ : Fin P → Fin (E * E) := fun i => rectBandMonad.eta E (finEquivProd E m i).1
    let p₂ : Fin P → Fin (m * m) := fun i => rectBandMonad.eta m (finEquivProd E m i).2
    let ev : Fin P → Fin (n * n) := fun i =>
      let pq := finEquivProd E m i
      rectBandMonad.eta n (finEquivFun m n pq.1 pq.2)
    have hCone : IsProductCone (kleisliCat rectBandMonad) P E m p₁ p₂ := by
      intro Z f g
      let h : Fin Z → Fin (P * P) := fun z =>
        let fE := finEquivProd E E (f z)
        let gm := finEquivProd m m (g z)
        (finEquivProd P P).symm
          ((finEquivProd E m).symm (fE.1, gm.1), (finEquivProd E m).symm (fE.2, gm.2))
      refine ⟨h, ?_, ?_, ?_⟩
      · funext z
        dsimp only [kleisliCat, finSetCat, rectBandMonad, h, p₁]
        rw [(finEquivProd P P).apply_symm_apply, (finEquivProd (E * E) (E * E)).apply_symm_apply,
          (finEquivProd E E).apply_symm_apply, (finEquivProd E E).apply_symm_apply,
          (finEquivProd E m).apply_symm_apply, (finEquivProd E m).apply_symm_apply]
        exact (finEquivProd E E).symm_apply_apply (f z)
      · funext z
        dsimp only [kleisliCat, finSetCat, rectBandMonad, h, p₂]
        rw [(finEquivProd P P).apply_symm_apply, (finEquivProd (m * m) (m * m)).apply_symm_apply,
          (finEquivProd m m).apply_symm_apply, (finEquivProd m m).apply_symm_apply,
          (finEquivProd E m).apply_symm_apply, (finEquivProd E m).apply_symm_apply]
        exact (finEquivProd m m).symm_apply_apply (g z)
      · intro h' hh1 hh2
        funext z
        have h1z := congrFun hh1 z
        have h2z := congrFun hh2 z
        dsimp only [kleisliCat, finSetCat, rectBandMonad, p₁, p₂] at h1z h2z
        rw [(finEquivProd (E * E) (E * E)).apply_symm_apply, (finEquivProd E E).apply_symm_apply,
          (finEquivProd E E).apply_symm_apply] at h1z
        rw [(finEquivProd (m * m) (m * m)).apply_symm_apply, (finEquivProd m m).apply_symm_apply,
          (finEquivProd m m).apply_symm_apply] at h2z
        have h1p := congrArg (finEquivProd E E) h1z
        have h2p := congrArg (finEquivProd m m) h2z
        rw [(finEquivProd E E).apply_symm_apply] at h1p
        rw [(finEquivProd m m).apply_symm_apply] at h2p
        apply (finEquivProd P P).injective
        dsimp only [h]
        rw [(finEquivProd P P).apply_symm_apply]
        have h1a := congrArg Prod.fst h1p
        have h1b := congrArg Prod.snd h1p
        have h2a := congrArg Prod.fst h2p
        have h2b := congrArg Prod.snd h2p
        apply Prod.ext
        · apply (finEquivProd E m).injective
          rw [(finEquivProd E m).apply_symm_apply]
          exact Prod.ext h1a h2a
        · apply (finEquivProd E m).injective
          rw [(finEquivProd E m).apply_symm_apply]
          exact Prod.ext h1b h2b
    refine ⟨E, P, p₁, p₂, ev, hCone, ?_⟩
    intro (Z : Nat) (Q : Nat) q₁ q₂ hQ f
    -- Build canonical product cone `Z * m` and isomorphism `Q ≅ Z * m` in `Kl(T)`
    let r₁ : Fin (Z * m) → Fin (Z * Z) := fun i => rectBandMonad.eta Z (finEquivProd Z m i).1
    let r₂ : Fin (Z * m) → Fin (m * m) := fun i => rectBandMonad.eta m (finEquivProd Z m i).2
    rcases hQ (Z * m) r₁ r₂ with ⟨u, hu1, hu2, _⟩
    let fu := (kleisliCat rectBandMonad).comp u f
    let g : Fin Z → Fin (E * E) := fun z =>
      (finEquivProd E E).symm
        ((finEquivFun m n).symm (fun x => (finEquivProd n n (fu ((finEquivProd Z m).symm (z, x)))).1),
         (finEquivFun m n).symm (fun x => (finEquivProd n n (fu ((finEquivProd Z m).symm (z, x)))).2))
    -- Note: for any `m' : Q → P` with `m' ≫ p₁ = q₁ ≫ g` and `m' ≫ p₂ = q₂`, we have `u ≫ m'`
    have hFactor : ∀ (g' : Fin Z → Fin (E * E)),
        (∀ m' : Fin Q → Fin (P * P),
          (kleisliCat rectBandMonad).comp m' p₁ = (kleisliCat rectBandMonad).comp q₁ g' →
          (kleisliCat rectBandMonad).comp m' p₂ = q₂ →
          (kleisliCat rectBandMonad).comp m' ev = f) →
        g' = g := by
      intro g' hg'
      rcases hCone Q ((kleisliCat rectBandMonad).comp q₁ g') q₂ with ⟨m', hm1, hm2, _⟩
      have hev := hg' m' hm1 hm2
      have hum1 : (kleisliCat rectBandMonad).comp ((kleisliCat rectBandMonad).comp u m') p₁ =
          (kleisliCat rectBandMonad).comp r₁ g' :=
        ((kleisliCat rectBandMonad).comp_assoc u m' p₁).trans
          ((congrArg ((kleisliCat rectBandMonad).comp u) hm1).trans
            (((kleisliCat rectBandMonad).comp_assoc u q₁ g').symm.trans
              (congrArg (fun k => (kleisliCat rectBandMonad).comp k g') hu1)))
      have hum2 : (kleisliCat rectBandMonad).comp ((kleisliCat rectBandMonad).comp u m') p₂ = r₂ :=
        ((kleisliCat rectBandMonad).comp_assoc u m' p₂).trans
          ((congrArg ((kleisliCat rectBandMonad).comp u) hm2).trans hu2)
      have humev : (kleisliCat rectBandMonad).comp ((kleisliCat rectBandMonad).comp u m') ev = fu :=
        ((kleisliCat rectBandMonad).comp_assoc u m' ev).trans
          (congrArg ((kleisliCat rectBandMonad).comp u) hev)
      funext z
      apply (finEquivProd E E).injective
      dsimp only [g]
      rw [(finEquivProd E E).apply_symm_apply]
      apply Prod.ext <;> apply (finEquivFun m n).injective <;> rw [(finEquivFun m n).apply_symm_apply] <;> funext x
      · have h1 := congrFun hum1 ((finEquivProd Z m).symm (z, x))
        have h2 := congrFun hum2 ((finEquivProd Z m).symm (z, x))
        have h3 := congrFun humev ((finEquivProd Z m).symm (z, x))
        dsimp only [kleisliCat, finSetCat, rectBandMonad, p₁, p₂, r₁, r₂, ev] at h1 h2 h3
        simp only [Equiv.apply_symm_apply] at h1 h2 h3
        have hp1 := congrArg (fun t => (finEquivProd E E t).1) h1
        have hp2 := congrArg (fun t => (finEquivProd m m t).1) h2
        have hp3 := congrArg (fun t => (finEquivProd n n t).1) h3
        simp only [Equiv.apply_symm_apply] at hp1 hp2 hp3
        rw [hp1, hp2] at hp3; exact hp3
      · have h1 := congrFun hum1 ((finEquivProd Z m).symm (z, x))
        have h2 := congrFun hum2 ((finEquivProd Z m).symm (z, x))
        have h3 := congrFun humev ((finEquivProd Z m).symm (z, x))
        dsimp only [kleisliCat, finSetCat, rectBandMonad, p₁, p₂, r₁, r₂, ev] at h1 h2 h3
        simp only [Equiv.apply_symm_apply] at h1 h2 h3
        have hp1 := congrArg (fun t => (finEquivProd E E t).2) h1
        have hp2 := congrArg (fun t => (finEquivProd m m t).2) h2
        have hp3 := congrArg (fun t => (finEquivProd n n t).2) h3
        simp only [Equiv.apply_symm_apply] at hp1 hp2 hp3
        rw [hp1, hp2] at hp3; exact hp3
    refine ⟨g, ?_, hFactor⟩
    intro m' hm1 hm2
    -- Construct `v : Q → Z * m` so `v ≫ u = id Q` in `Kl(T)`
    let v : Fin Q → Fin ((Z * m) * (Z * m)) := fun q =>
      let qZ := finEquivProd Z Z (q₁ q)
      let qm := finEquivProd m m (q₂ q)
      (finEquivProd (Z * m) (Z * m)).symm
        ((finEquivProd Z m).symm (qZ.1, qm.1), (finEquivProd Z m).symm (qZ.2, qm.2))
    have hv1 : (kleisliCat rectBandMonad).comp v r₁ = q₁ := by
      funext q
      dsimp only [kleisliCat, finSetCat, rectBandMonad, v, r₁]
      rw [(finEquivProd (Z * m) (Z * m)).apply_symm_apply, (finEquivProd (Z * Z) (Z * Z)).apply_symm_apply,
        (finEquivProd Z Z).apply_symm_apply, (finEquivProd Z Z).apply_symm_apply,
        (finEquivProd Z m).apply_symm_apply, (finEquivProd Z m).apply_symm_apply]
      exact (finEquivProd Z Z).symm_apply_apply (q₁ q)
    have hv2 : (kleisliCat rectBandMonad).comp v r₂ = q₂ := by
      funext q
      dsimp only [kleisliCat, finSetCat, rectBandMonad, v, r₂]
      rw [(finEquivProd (Z * m) (Z * m)).apply_symm_apply, (finEquivProd (m * m) (m * m)).apply_symm_apply,
        (finEquivProd m m).apply_symm_apply, (finEquivProd m m).apply_symm_apply,
        (finEquivProd Z m).apply_symm_apply, (finEquivProd Z m).apply_symm_apply]
      exact (finEquivProd m m).symm_apply_apply (q₂ q)
    rcases hQ Q q₁ q₂ with ⟨_, _, _, hQuniq⟩
    have hvu : (kleisliCat rectBandMonad).comp v u = (kleisliCat rectBandMonad).id Q := by
      have hid := hQuniq ((kleisliCat rectBandMonad).id Q)
        ((kleisliCat rectBandMonad).id_comp q₁) ((kleisliCat rectBandMonad).id_comp q₂)
      have hvu_eq := hQuniq ((kleisliCat rectBandMonad).comp v u)
        (((kleisliCat rectBandMonad).comp_assoc v u q₁).trans
          ((congrArg ((kleisliCat rectBandMonad).comp v) hu1).trans hv1))
        (((kleisliCat rectBandMonad).comp_assoc v u q₂).trans
          ((congrArg ((kleisliCat rectBandMonad).comp v) hu2).trans hv2))
      exact hvu_eq.trans hid.symm
    have hstep : (kleisliCat rectBandMonad).comp ((kleisliCat rectBandMonad).comp u m') ev = fu := by
      funext i
      have hum1 : (kleisliCat rectBandMonad).comp ((kleisliCat rectBandMonad).comp u m') p₁ =
          (kleisliCat rectBandMonad).comp r₁ g :=
        ((kleisliCat rectBandMonad).comp_assoc u m' p₁).trans
          ((congrArg ((kleisliCat rectBandMonad).comp u) hm1).trans
            (((kleisliCat rectBandMonad).comp_assoc u q₁ g).symm.trans
              (congrArg (fun k => (kleisliCat rectBandMonad).comp k g) hu1)))
      have hum2 : (kleisliCat rectBandMonad).comp ((kleisliCat rectBandMonad).comp u m') p₂ = r₂ :=
        ((kleisliCat rectBandMonad).comp_assoc u m' p₂).trans
          ((congrArg ((kleisliCat rectBandMonad).comp u) hm2).trans hu2)
      have h1 := congrFun hum1 i
      have h2 := congrFun hum2 i
      dsimp only [kleisliCat, finSetCat, rectBandMonad, p₁, p₂, r₁, r₂, ev] at h1 h2 ⊢
      simp only [Equiv.apply_symm_apply] at h1 h2 ⊢
      have hp1a := congrArg (fun t => (finEquivProd E E t).1) h1
      have hp1b := congrArg (fun t => (finEquivProd E E t).2) h1
      have hp2a := congrArg (fun t => (finEquivProd m m t).1) h2
      have hp2b := congrArg (fun t => (finEquivProd m m t).2) h2
      simp only [Equiv.apply_symm_apply] at hp1a hp1b hp2a hp2b
      rw [hp1a, hp1b, hp2a, hp2b]
      dsimp only [g]
      simp only [Equiv.apply_symm_apply]
      have hi : (((finEquivProd Z m) i).1, ((finEquivProd Z m) i).2) = (finEquivProd Z m) i := rfl
      rw [hi, (finEquivProd Z m).symm_apply_apply]
      exact (finEquivProd n n).symm_apply_apply (fu i)
    calc (kleisliCat rectBandMonad).comp m' ev
      _ = (kleisliCat rectBandMonad).comp ((kleisliCat rectBandMonad).id Q)
            ((kleisliCat rectBandMonad).comp m' ev) := ((kleisliCat rectBandMonad).id_comp _).symm
      _ = (kleisliCat rectBandMonad).comp ((kleisliCat rectBandMonad).comp v u)
            ((kleisliCat rectBandMonad).comp m' ev) :=
            congrArg (fun k => (kleisliCat rectBandMonad).comp k _) hvu.symm
      _ = (kleisliCat rectBandMonad).comp v
            ((kleisliCat rectBandMonad).comp ((kleisliCat rectBandMonad).comp u m') ev) :=
            ((kleisliCat rectBandMonad).comp_assoc v u _).trans
              (congrArg ((kleisliCat rectBandMonad).comp v)
                ((kleisliCat rectBandMonad).comp_assoc u m' ev).symm)
      _ = (kleisliCat rectBandMonad).comp v fu :=
            congrArg ((kleisliCat rectBandMonad).comp v) hstep
      _ = (kleisliCat rectBandMonad).comp ((kleisliCat rectBandMonad).comp v u) f :=
            ((kleisliCat rectBandMonad).comp_assoc v u f).symm
      _ = f :=
            (congrArg (fun k => (kleisliCat rectBandMonad).comp k f) hvu).trans
              ((kleisliCat rectBandMonad).id_comp f)

private def rbOp (A : EMAlg rectBandMonad) (x y : Fin A.carrier) : Fin A.carrier :=
  A.alg ((finEquivProd A.carrier A.carrier).symm (x, y))

private theorem rbOp_diag (A : EMAlg rectBandMonad) (x : Fin A.carrier) :
    rbOp A x x = x :=
  congrFun A.alg_eta x

private theorem rbOp_rect (A : EMAlg rectBandMonad) (x₁ x₂ x₃ x₄ : Fin A.carrier) :
    rbOp A (rbOp A x₁ x₂) (rbOp A x₃ x₄) = rbOp A x₁ x₄ := by
  have h := congrFun A.alg_mu
    ((finEquivProd (A.carrier * A.carrier) (A.carrier * A.carrier)).symm
      ((finEquivProd A.carrier A.carrier).symm (x₁, x₂),
       (finEquivProd A.carrier A.carrier).symm (x₃, x₄)))
  dsimp only [finSetCat, rectBandMonad, rbOp] at h ⊢
  rw [(finEquivProd (A.carrier * A.carrier) (A.carrier * A.carrier)).apply_symm_apply,
    (finEquivProd A.carrier A.carrier).apply_symm_apply,
    (finEquivProd A.carrier A.carrier).apply_symm_apply] at h
  exact h

private theorem emHom_rbOp {A B : EMAlg rectBandMonad} (f : EMHom A B) (x y : Fin A.carrier) :
    f.val (rbOp A x y) = rbOp B (f.val x) (f.val y) := by
  have h := congrFun f.comm ((finEquivProd A.carrier A.carrier).symm (x, y))
  dsimp only [finSetCat, rectBandMonad, rbOp] at h ⊢
  rw [(finEquivProd A.carrier A.carrier).apply_symm_apply] at h
  exact h

private def mkEMHomRB {A B : EMAlg rectBandMonad} (f : Fin A.carrier → Fin B.carrier)
    (hf : ∀ x y, f (rbOp A x y) = rbOp B (f x) (f y)) : EMHom A B where
  val := f
  comm := by
    funext i
    dsimp only [finSetCat, rectBandMonad]
    have h := hf (finEquivProd A.carrier A.carrier i).1 (finEquivProd A.carrier A.carrier i).2
    dsimp only [rbOp] at h
    have hi : ((finEquivProd A.carrier A.carrier i).1, (finEquivProd A.carrier A.carrier i).2) =
        finEquivProd A.carrier A.carrier i := rfl
    rw [hi, (finEquivProd A.carrier A.carrier).symm_apply_apply] at h
    exact h

private def prodEMAlg (A B : EMAlg rectBandMonad) : EMAlg rectBandMonad where
  carrier := A.carrier * B.carrier
  alg := fun i =>
    let pq := finEquivProd (A.carrier * B.carrier) (A.carrier * B.carrier) i
    let p := finEquivProd A.carrier B.carrier pq.1
    let q := finEquivProd A.carrier B.carrier pq.2
    (finEquivProd A.carrier B.carrier).symm (rbOp A p.1 q.1, rbOp B p.2 q.2)
  alg_eta := by
    funext x
    dsimp only [finSetCat, rectBandMonad]
    rw [(finEquivProd (A.carrier * B.carrier) (A.carrier * B.carrier)).apply_symm_apply,
      rbOp_diag, rbOp_diag]
    exact (finEquivProd A.carrier B.carrier).symm_apply_apply x
  alg_mu := by
    funext i
    dsimp only [finSetCat, rectBandMonad]
    simp only [Equiv.apply_symm_apply, rbOp_rect]

private def prodEM_fst (A B : EMAlg rectBandMonad) : EMHom (prodEMAlg A B) A :=
  mkEMHomRB (fun i => (finEquivProd A.carrier B.carrier i).1) (fun x y => by
    dsimp only [rbOp, prodEMAlg]
    rw [(finEquivProd (A.carrier * B.carrier) (A.carrier * B.carrier)).apply_symm_apply,
      (finEquivProd A.carrier B.carrier).apply_symm_apply])

private def prodEM_snd (A B : EMAlg rectBandMonad) : EMHom (prodEMAlg A B) B :=
  mkEMHomRB (fun i => (finEquivProd A.carrier B.carrier i).2) (fun x y => by
    dsimp only [rbOp, prodEMAlg]
    rw [(finEquivProd (A.carrier * B.carrier) (A.carrier * B.carrier)).apply_symm_apply,
      (finEquivProd A.carrier B.carrier).apply_symm_apply])

private theorem prodEM_isProductCone (A B : EMAlg rectBandMonad) :
    IsProductCone (emCat rectBandMonad) (prodEMAlg A B) A B (prodEM_fst A B) (prodEM_snd A B) := by
  intro (Z : EMAlg rectBandMonad) (f : EMHom Z A) (g : EMHom Z B)
  refine ⟨mkEMHomRB (fun z => (finEquivProd A.carrier B.carrier).symm (f.val z, g.val z)) (fun x y => by
    dsimp only [rbOp, prodEMAlg]
    rw [(finEquivProd (A.carrier * B.carrier) (A.carrier * B.carrier)).apply_symm_apply,
      (finEquivProd A.carrier B.carrier).apply_symm_apply,
      (finEquivProd A.carrier B.carrier).apply_symm_apply]
    exact congrArg (finEquivProd A.carrier B.carrier).symm
      (Prod.ext (emHom_rbOp f x y) (emHom_rbOp g x y))), ?_, ?_, ?_⟩
  · apply emHom_ext; funext z
    dsimp only [emCat, finSetCat, mkEMHomRB, prodEM_fst]
    rw [(finEquivProd A.carrier B.carrier).apply_symm_apply]
  · apply emHom_ext; funext z
    dsimp only [emCat, finSetCat, mkEMHomRB, prodEM_snd]
    rw [(finEquivProd A.carrier B.carrier).apply_symm_apply]
  · intro h' hh1 hh2
    apply emHom_ext; funext z
    apply (finEquivProd A.carrier B.carrier).injective
    dsimp only [mkEMHomRB]
    rw [(finEquivProd A.carrier B.carrier).apply_symm_apply]
    exact Prod.ext (congrFun (congrArg EMHom.val hh1) z) (congrFun (congrArg EMHom.val hh2) z)

private def isEMHomBool (A B : EMAlg rectBandMonad) (f : Fin A.carrier → Fin B.carrier) : Bool :=
  allFin (A.carrier * A.carrier) (fun i =>
    let p := finEquivProd A.carrier A.carrier i
    decide (f (rbOp A p.1 p.2) = rbOp B (f p.1) (f p.2)))

private theorem isEMHomBool_eq_true {A B : EMAlg rectBandMonad} (f : Fin A.carrier → Fin B.carrier) :
    isEMHomBool A B f = true ↔ ∀ x y, f (rbOp A x y) = rbOp B (f x) (f y) := by
  dsimp only [isEMHomBool]
  rw [allFin_eq_true]
  constructor
  · intro h x y
    have hi := h ((finEquivProd A.carrier A.carrier).symm (x, y))
    rw [(finEquivProd A.carrier A.carrier).apply_symm_apply] at hi
    exact of_decide_eq_true hi
  · intro h i
    exact decide_eq_true (h _ _)

private theorem em_rectBand_ccc : IsCartesianClosed (emCat rectBandMonad) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Terminal: `1`
    let T : EMAlg rectBandMonad := {
      carrier := 1
      alg := fun _ => ⟨0, by decide⟩
      alg_eta := by funext x; apply Fin.ext; have := x.isLt; omega
      alg_mu := by funext _; rfl
    }
    refine ⟨T, fun A => ⟨mkEMHomRB (fun _ => ⟨0, by decide⟩) (fun _ _ => rfl), fun f => ?_⟩⟩
    apply emHom_ext; funext a; apply Fin.ext; dsimp only [mkEMHomRB]; have := (f.val a).isLt; dsimp only [T] at this; omega
  · -- Binary products
    intro A B
    exact ⟨prodEMAlg A B, prodEM_fst A B, prodEM_snd A B, prodEM_isProductCone A B⟩
  · -- Exponentials via constructive `filterFinEquiv` on `EMHom A B`
    intro (A : EMAlg rectBandMonad) (B : EMAlg rectBandMonad)
    let pred : Fin (B.carrier ^ A.carrier) → Bool := fun idx =>
      isEMHomBool A B (finEquivFun A.carrier B.carrier idx)
    rcases filterFinEquiv pred with ⟨k, ⟨eSub⟩⟩
    let eHom : Fin k ≃ EMHom A B := {
      toFun := fun i =>
        mkEMHomRB (finEquivFun A.carrier B.carrier (eSub i).1)
          ((isEMHomBool_eq_true _).mp (eSub i).2)
      invFun := fun f =>
        eSub.symm ⟨(finEquivFun A.carrier B.carrier).symm f.val, by
          dsimp only [pred]
          rw [(finEquivFun A.carrier B.carrier).apply_symm_apply]
          exact (isEMHomBool_eq_true f.val).mpr (emHom_rbOp f)⟩
      left_inv := fun i => by
        dsimp only [mkEMHomRB]
        have h1 : (⟨(finEquivFun A.carrier B.carrier).symm (finEquivFun A.carrier B.carrier (eSub i).1),
            (by dsimp only [pred]; rw [(finEquivFun A.carrier B.carrier).apply_symm_apply]; exact (eSub i).2)⟩ :
            {x : Fin (B.carrier ^ A.carrier) // pred x = true}) = eSub i := by
          apply Subtype.ext; exact (finEquivFun A.carrier B.carrier).symm_apply_apply (eSub i).1
        exact (congrArg eSub.symm h1).trans (eSub.symm_apply_apply i)
      right_inv := fun f => by
        apply emHom_ext
        dsimp only [mkEMHomRB]
        rw [eSub.apply_symm_apply, (finEquivFun A.carrier B.carrier).apply_symm_apply]
    }
    -- Pointwise rectangular band operation on `EMHom A B`
    let pwOp (f g : EMHom A B) : EMHom A B :=
      mkEMHomRB (fun a => rbOp B (f.val a) (g.val a)) (fun a₁ a₂ => by
        rw [emHom_rbOp f, emHom_rbOp g, rbOp_rect, rbOp_rect])
    let E : EMAlg rectBandMonad := {
      carrier := k
      alg := fun i =>
        let p := finEquivProd k k i
        eHom.symm (pwOp (eHom p.1) (eHom p.2))
      alg_eta := by
        funext x
        dsimp only [finSetCat, rectBandMonad]
        rw [(finEquivProd k k).apply_symm_apply]
        have hdiag : pwOp (eHom x) (eHom x) = eHom x := by
          apply emHom_ext; funext a; exact rbOp_diag B ((eHom x).val a)
        rw [hdiag, eHom.symm_apply_apply]
      alg_mu := by
        funext i
        dsimp only [finSetCat, rectBandMonad]
        rw [(finEquivProd k k).apply_symm_apply, (finEquivProd k k).apply_symm_apply,
          eHom.apply_symm_apply, eHom.apply_symm_apply]
        congr 1
        apply emHom_ext; funext a
        dsimp only [pwOp, mkEMHomRB]
        exact rbOp_rect B _ _ _ _
    }
    let P := prodEMAlg E A
    let ev : EMHom P B :=
      mkEMHomRB (fun i =>
        let p := finEquivProd k A.carrier i
        (eHom p.1).val p.2) (fun i j => by
        have hprod : finEquivProd k A.carrier (rbOp P i j) =
            (rbOp E (finEquivProd k A.carrier i).1 (finEquivProd k A.carrier j).1,
             rbOp A (finEquivProd k A.carrier i).2 (finEquivProd k A.carrier j).2) := by
          dsimp only [rbOp, P, prodEMAlg]
          rw [(finEquivProd (k * A.carrier) (k * A.carrier)).apply_symm_apply,
            (finEquivProd k A.carrier).apply_symm_apply]
        dsimp only
        rw [hprod]
        have hE : (eHom (rbOp E (finEquivProd k A.carrier i).1 (finEquivProd k A.carrier j).1)).val
            (rbOp A (finEquivProd k A.carrier i).2 (finEquivProd k A.carrier j).2) =
            rbOp B ((eHom (finEquivProd k A.carrier i).1).val
              (rbOp A (finEquivProd k A.carrier i).2 (finEquivProd k A.carrier j).2))
              ((eHom (finEquivProd k A.carrier j).1).val
              (rbOp A (finEquivProd k A.carrier i).2 (finEquivProd k A.carrier j).2)) := by
          dsimp only [rbOp, E]
          rw [(finEquivProd k k).apply_symm_apply, eHom.apply_symm_apply]
          rfl
        rw [hE, emHom_rbOp (eHom _), emHom_rbOp (eHom _), rbOp_rect])
    refine ⟨E, P, prodEM_fst E A, prodEM_snd E A, ev, prodEM_isProductCone E A, ?_⟩
    intro (Z : EMAlg rectBandMonad) (Q : EMAlg rectBandMonad) (q₁ : EMHom Q Z) (q₂ : EMHom Q A) hQ (f : EMHom Q B)
    rcases hQ (prodEMAlg Z A) (prodEM_fst Z A) (prodEM_snd Z A) with ⟨u, hu1, hu2, _⟩
    let fu : EMHom (prodEMAlg Z A) B := (emCat rectBandMonad).comp u f
    let gVal : Fin Z.carrier → Fin k := fun z =>
      eHom.symm (mkEMHomRB (fun a => fu.val ((finEquivProd Z.carrier A.carrier).symm (z, a)))
        (fun a₁ a₂ => by
          have h1 := emHom_rbOp fu ((finEquivProd Z.carrier A.carrier).symm (z, a₁))
            ((finEquivProd Z.carrier A.carrier).symm (z, a₂))
          have hprod : rbOp (prodEMAlg Z A) ((finEquivProd Z.carrier A.carrier).symm (z, a₁))
              ((finEquivProd Z.carrier A.carrier).symm (z, a₂)) =
              (finEquivProd Z.carrier A.carrier).symm (z, rbOp A a₁ a₂) := by
            dsimp only [rbOp, prodEMAlg]
            rw [(finEquivProd (Z.carrier * A.carrier) (Z.carrier * A.carrier)).apply_symm_apply,
              (finEquivProd Z.carrier A.carrier).apply_symm_apply,
              (finEquivProd Z.carrier A.carrier).apply_symm_apply]
            exact congrArg (finEquivProd Z.carrier A.carrier).symm
              (Prod.ext (rbOp_diag Z z) rfl)
          rw [hprod] at h1
          exact h1))
    let g : EMHom Z E := mkEMHomRB gVal (fun z₁ z₂ => by
      dsimp only [rbOp, E, gVal]
      rw [(finEquivProd k k).apply_symm_apply, eHom.apply_symm_apply, eHom.apply_symm_apply]
      congr 1
      apply emHom_ext; funext a
      dsimp only [pwOp, mkEMHomRB]
      have h1 := emHom_rbOp fu ((finEquivProd Z.carrier A.carrier).symm (z₁, a))
        ((finEquivProd Z.carrier A.carrier).symm (z₂, a))
      have hprod : rbOp (prodEMAlg Z A) ((finEquivProd Z.carrier A.carrier).symm (z₁, a))
          ((finEquivProd Z.carrier A.carrier).symm (z₂, a)) =
          (finEquivProd Z.carrier A.carrier).symm (rbOp Z z₁ z₂, a) := by
        dsimp only [rbOp, prodEMAlg]
        rw [(finEquivProd (Z.carrier * A.carrier) (Z.carrier * A.carrier)).apply_symm_apply,
          (finEquivProd Z.carrier A.carrier).apply_symm_apply,
          (finEquivProd Z.carrier A.carrier).apply_symm_apply]
        exact congrArg (finEquivProd Z.carrier A.carrier).symm
          (Prod.ext rfl (rbOp_diag A a))
      rw [hprod] at h1
      exact h1)
    -- Build inverse `v : Q → prodEMAlg Z A`
    rcases prodEM_isProductCone Z A Q q₁ q₂ with ⟨v, hv1, hv2, _⟩
    rcases hQ Q q₁ q₂ with ⟨_, _, _, hQuniq⟩
    have hvu : (emCat rectBandMonad).comp v u = (emCat rectBandMonad).id Q := by
      have hid := hQuniq ((emCat rectBandMonad).id Q)
        ((emCat rectBandMonad).id_comp q₁) ((emCat rectBandMonad).id_comp q₂)
      have hvu_eq := hQuniq ((emCat rectBandMonad).comp v u)
        (((emCat rectBandMonad).comp_assoc v u q₁).trans
          ((congrArg ((emCat rectBandMonad).comp v) hu1).trans hv1))
        (((emCat rectBandMonad).comp_assoc v u q₂).trans
          ((congrArg ((emCat rectBandMonad).comp v) hu2).trans hv2))
      exact hvu_eq.trans hid.symm
    refine ⟨g, ?_, ?_⟩
    · intro m hm1 hm2
      have hstep : (emCat rectBandMonad).comp ((emCat rectBandMonad).comp u m) ev = fu := by
        apply emHom_ext; funext i
        have hum1 : (emCat rectBandMonad).comp ((emCat rectBandMonad).comp u m) (prodEM_fst E A) =
            (emCat rectBandMonad).comp (prodEM_fst Z A) g :=
          ((emCat rectBandMonad).comp_assoc u m (prodEM_fst E A)).trans
            ((congrArg ((emCat rectBandMonad).comp u) hm1).trans
              (((emCat rectBandMonad).comp_assoc u q₁ g).symm.trans
                (congrArg (fun k => (emCat rectBandMonad).comp k g) hu1)))
        have hum2 : (emCat rectBandMonad).comp ((emCat rectBandMonad).comp u m) (prodEM_snd E A) =
            prodEM_snd Z A :=
          ((emCat rectBandMonad).comp_assoc u m (prodEM_snd E A)).trans
            ((congrArg ((emCat rectBandMonad).comp u) hm2).trans hu2)
        have h1 := congrFun (congrArg EMHom.val hum1) i
        have h2 := congrFun (congrArg EMHom.val hum2) i
        dsimp only [emCat, finSetCat, ev, prodEM_fst, prodEM_snd, mkEMHomRB] at h1 h2 ⊢
        rw [h1, h2]
        dsimp only [g, gVal, mkEMHomRB]
        rw [eHom.apply_symm_apply]
        dsimp only [mkEMHomRB]
        have hi : (((finEquivProd Z.carrier A.carrier) i).1, ((finEquivProd Z.carrier A.carrier) i).2) =
            (finEquivProd Z.carrier A.carrier) i := rfl
        rw [hi]
        exact congrArg fu.val ((finEquivProd Z.carrier A.carrier).symm_apply_apply i)
      have h1 : (emCat rectBandMonad).comp m ev =
          (emCat rectBandMonad).comp ((emCat rectBandMonad).comp v u) ((emCat rectBandMonad).comp m ev) :=
        ((emCat rectBandMonad).id_comp ((emCat rectBandMonad).comp m ev)).symm.trans
          (congrArg (fun k => (emCat rectBandMonad).comp k ((emCat rectBandMonad).comp m ev)) hvu.symm)
      have h2 : (emCat rectBandMonad).comp ((emCat rectBandMonad).comp v u) ((emCat rectBandMonad).comp m ev) =
          (emCat rectBandMonad).comp v ((emCat rectBandMonad).comp ((emCat rectBandMonad).comp u m) ev) :=
        ((emCat rectBandMonad).comp_assoc v u ((emCat rectBandMonad).comp m ev)).trans
          (congrArg ((emCat rectBandMonad).comp v) ((emCat rectBandMonad).comp_assoc u m ev).symm)
      have h3 : (emCat rectBandMonad).comp v ((emCat rectBandMonad).comp ((emCat rectBandMonad).comp u m) ev) =
          (emCat rectBandMonad).comp v ((emCat rectBandMonad).comp u f) :=
        congrArg ((emCat rectBandMonad).comp v) hstep
      have h4 : (emCat rectBandMonad).comp v ((emCat rectBandMonad).comp u f) = f :=
        ((emCat rectBandMonad).comp_assoc v u f).symm.trans
          ((congrArg (fun k => (emCat rectBandMonad).comp k f) hvu).trans ((emCat rectBandMonad).id_comp f))
      exact h1.trans (h2.trans (h3.trans h4))
    · intro g' hg'
      rcases prodEM_isProductCone E A Q ((emCat rectBandMonad).comp q₁ g') q₂ with ⟨m, hm1, hm2, _⟩
      have hev := hg' m hm1 hm2
      have hum1 : (emCat rectBandMonad).comp ((emCat rectBandMonad).comp u m) (prodEM_fst E A) =
          (emCat rectBandMonad).comp (prodEM_fst Z A) g' :=
        ((emCat rectBandMonad).comp_assoc u m (prodEM_fst E A)).trans
          ((congrArg ((emCat rectBandMonad).comp u) hm1).trans
            (((emCat rectBandMonad).comp_assoc u q₁ g').symm.trans
              (congrArg (fun k => (emCat rectBandMonad).comp k g') hu1)))
      have hum2 : (emCat rectBandMonad).comp ((emCat rectBandMonad).comp u m) (prodEM_snd E A) =
          prodEM_snd Z A :=
        ((emCat rectBandMonad).comp_assoc u m (prodEM_snd E A)).trans
          ((congrArg ((emCat rectBandMonad).comp u) hm2).trans hu2)
      have humev : (emCat rectBandMonad).comp ((emCat rectBandMonad).comp u m) ev = fu :=
        ((emCat rectBandMonad).comp_assoc u m ev).trans
          (congrArg ((emCat rectBandMonad).comp u) hev)
      apply emHom_ext; funext z
      apply eHom.injective
      dsimp only [g, gVal, mkEMHomRB]
      rw [eHom.apply_symm_apply]
      apply emHom_ext; funext a
      dsimp only [mkEMHomRB]
      have h1 := congrFun (congrArg EMHom.val hum1) ((finEquivProd Z.carrier A.carrier).symm (z, a))
      have h2 := congrFun (congrArg EMHom.val hum2) ((finEquivProd Z.carrier A.carrier).symm (z, a))
      have h3 := congrFun (congrArg EMHom.val humev) ((finEquivProd Z.carrier A.carrier).symm (z, a))
      dsimp only [emCat, finSetCat, ev, prodEM_fst, prodEM_snd, mkEMHomRB] at h1 h2 h3
      rw [(finEquivProd Z.carrier A.carrier).apply_symm_apply] at h1 h2
      dsimp only at h1 h2
      rw [h1, h2] at h3
      exact h3

private theorem part3_non_idempotent_witness :
    ∃ (C : SmallCat) (T : Monad C),
      ¬ IsIdempotentMonad T ∧
      ¬ IsEssSurj (comparisonFunctor T) ∧
      IsCartesianClosed (kleisliCat T) ∧
      IsCartesianClosed (emCat T) :=
  ⟨finSetCat, rectBandMonad, rectBandMonad_not_idempotent, rectBandMonad_not_essSurj,
    kleisli_rectBand_ccc, em_rectBand_ccc⟩

/-! ## Part 5: Counterexample (`finSet6Cat` + `rectBand6Monad`) -/

private def size6 : Option Nat → Nat
  | none => 0
  | some k => 6 ^ k

private def mul6 : Option Nat → Option Nat → Option Nat
  | none, _ => none
  | _, none => none
  | some j, some k => some (j + k)

private def pow6 : Option Nat → Option Nat → Option Nat
  | none, _ => some 0
  | some _, none => none
  | some j, some k => some (k * 6 ^ j)

private theorem size6_mul6 (a b : Option Nat) : size6 (mul6 a b) = size6 a * size6 b := by
  cases a <;> cases b <;> simp [size6, mul6, Nat.pow_add]

private theorem size6_pow6 (a b : Option Nat) : size6 (pow6 a b) = size6 b ^ size6 a := by
  cases a with
  | none => cases b <;> simp [size6, pow6]
  | some j =>
      cases b with
      | none =>
          have hpos : 0 < 6 ^ j := Nat.pow_pos (by decide)
          have hne : 6 ^ j ≠ 0 := Nat.ne_of_gt hpos
          simp [size6, pow6, Nat.zero_pow hpos]
      | some k =>
          simp [size6, pow6, Nat.pow_mul]

private def castFin {m n : Nat} (h : m = n) : Fin m ≃ Fin n where
  toFun := fun i => ⟨i.val, h ▸ i.isLt⟩
  invFun := fun j => ⟨j.val, h.symm ▸ j.isLt⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def equivProd6 (a b : Option Nat) : Fin (size6 (mul6 a b)) ≃ Fin (size6 a) × Fin (size6 b) :=
  (castFin (size6_mul6 a b)).trans (finEquivProd (size6 a) (size6 b))

private def equivFun6 (a b : Option Nat) : Fin (size6 (pow6 a b)) ≃ (Fin (size6 a) → Fin (size6 b)) :=
  (castFin (size6_pow6 a b)).trans (finEquivFun (size6 a) (size6 b))

private abbrev finSet6Cat : SmallCat where
  Obj := Option Nat
  Hom := fun a b => Fin (size6 a) → Fin (size6 b)
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private abbrev rectBand6Monad : Monad finSet6Cat where
  obj := fun a => mul6 a a
  map := fun {a b} f i =>
    let p := equivProd6 a a i
    (equivProd6 b b).symm (f p.1, f p.2)
  map_id := fun a => by
    funext i; dsimp only [finSet6Cat]; exact (equivProd6 a a).symm_apply_apply i
  map_comp := fun {a b c} f g => by
    funext i; dsimp only [finSet6Cat]; rw [(equivProd6 b b).apply_symm_apply]
  eta := fun a x => (equivProd6 a a).symm (x, x)
  eta_nat := fun {a b} f => by
    funext x; dsimp only [finSet6Cat]; rw [(equivProd6 a a).apply_symm_apply]
  mu := fun a i =>
    let p := equivProd6 (mul6 a a) (mul6 a a) i
    (equivProd6 a a).symm ((equivProd6 a a p.1).1, (equivProd6 a a p.2).2)
  mu_nat := fun {a b} f => by
    funext i; dsimp only [finSet6Cat]
    rw [(equivProd6 (mul6 b b) (mul6 b b)).apply_symm_apply, (equivProd6 b b).apply_symm_apply,
      (equivProd6 b b).apply_symm_apply, (equivProd6 a a).apply_symm_apply]
  mu_assoc := fun a => by
    funext i; dsimp only [finSet6Cat]
    simp only [Equiv.apply_symm_apply]
  mu_eta_left := fun a => by
    funext i; dsimp only [finSet6Cat]
    rw [(equivProd6 (mul6 a a) (mul6 a a)).apply_symm_apply]
    exact (equivProd6 a a).symm_apply_apply i
  mu_eta_right := fun a => by
    funext i; dsimp only [finSet6Cat]
    rw [(equivProd6 (mul6 a a) (mul6 a a)).apply_symm_apply, (equivProd6 a a).apply_symm_apply,
      (equivProd6 a a).apply_symm_apply]
    exact (equivProd6 a a).symm_apply_apply i

private theorem finSet6Cat_ccc : IsCartesianClosed finSet6Cat := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨some 0, fun a => ⟨fun _ => ⟨0, by decide⟩, fun f => ?_⟩⟩
    funext x; apply Fin.ext; dsimp only; have := (f x).isLt; dsimp [size6] at this; omega
  · intro a b
    refine ⟨mul6 a b, fun i => (equivProd6 a b i).1, fun i => (equivProd6 a b i).2, fun z f g => ?_⟩
    refine ⟨fun x => (equivProd6 a b).symm (f x, g x), ?_, ?_, ?_⟩
    · funext x; dsimp only [finSet6Cat]; rw [(equivProd6 a b).apply_symm_apply]
    · funext x; dsimp only [finSet6Cat]; rw [(equivProd6 a b).apply_symm_apply]
    · intro h hh1 hh2
      funext x
      apply (equivProd6 a b).injective
      rw [(equivProd6 a b).apply_symm_apply]
      exact Prod.ext (congrFun hh1 x) (congrFun hh2 x)
  · intro (a : Option Nat) (b : Option Nat)
    let E := pow6 a b
    let P := mul6 E a
    let p₁ : Fin (size6 P) → Fin (size6 E) := fun i => (equivProd6 E a i).1
    let p₂ : Fin (size6 P) → Fin (size6 a) := fun i => (equivProd6 E a i).2
    let ev : Fin (size6 P) → Fin (size6 b) := fun i =>
      let pq := equivProd6 E a i
      equivFun6 a b pq.1 pq.2
    have hCone : IsProductCone finSet6Cat P E a p₁ p₂ := by
      intro z f g
      refine ⟨fun x => (equivProd6 E a).symm (f x, g x), ?_, ?_, ?_⟩
      · funext x; dsimp only [finSet6Cat, p₁]; rw [(equivProd6 E a).apply_symm_apply]
      · funext x; dsimp only [finSet6Cat, p₂]; rw [(equivProd6 E a).apply_symm_apply]
      · intro h hh1 hh2
        funext x; apply (equivProd6 E a).injective; rw [(equivProd6 E a).apply_symm_apply]
        exact Prod.ext (congrFun hh1 x) (congrFun hh2 x)
    refine ⟨E, P, p₁, p₂, ev, hCone, ?_⟩
    intro z Q q₁ q₂ hQ f
    rcases hQ (mul6 z a) (fun i => (equivProd6 z a i).1) (fun i => (equivProd6 z a i).2) with ⟨u, hu1, hu2, _⟩
    let v : Fin (size6 Q) → Fin (size6 (mul6 z a)) := fun q => (equivProd6 z a).symm (q₁ q, q₂ q)
    rcases hQ Q q₁ q₂ with ⟨_, _, _, hQuniq⟩
    have hvu : finSet6Cat.comp v u = finSet6Cat.id Q := by
      have hid := hQuniq (finSet6Cat.id Q) rfl rfl
      have hv := hQuniq (finSet6Cat.comp v u)
        (by funext q; have h := congrFun hu1 (v q); dsimp only [finSet6Cat, v] at h ⊢; rw [(equivProd6 z a).apply_symm_apply] at h; exact h)
        (by funext q; have h := congrFun hu2 (v q); dsimp only [finSet6Cat, v] at h ⊢; rw [(equivProd6 z a).apply_symm_apply] at h; exact h)
      exact hv.trans hid.symm
    let g : Fin (size6 z) → Fin (size6 E) := fun x =>
      (equivFun6 a b).symm (fun y => f (u ((equivProd6 z a).symm (x, y))))
    refine ⟨g, ?_, ?_⟩
    · intro m hm1 hm2
      funext q
      have h1 := congrFun hm1 q
      have h2 := congrFun hm2 q
      dsimp only [finSet6Cat, ev, p₁, p₂, g] at h1 h2 ⊢
      rw [h1, h2, (equivFun6 a b).apply_symm_apply]
      have hvuq : u ((equivProd6 z a).symm (q₁ q, q₂ q)) = q := congrFun hvu q
      rw [hvuq]
    · intro g' hg'
      rcases hCone Q (finSet6Cat.comp q₁ g') q₂ with ⟨m, hm1, hm2, _⟩
      have hev := hg' m hm1 hm2
      funext x
      apply (equivFun6 a b).injective
      dsimp only [g]
      rw [(equivFun6 a b).apply_symm_apply]
      funext y
      have h1 := congrFun hm1 (u ((equivProd6 z a).symm (x, y)))
      have h2 := congrFun hm2 (u ((equivProd6 z a).symm (x, y)))
      have h3 := congrFun hev (u ((equivProd6 z a).symm (x, y)))
      have hu1xy := congrFun hu1 ((equivProd6 z a).symm (x, y))
      have hu2xy := congrFun hu2 ((equivProd6 z a).symm (x, y))
      dsimp only [finSet6Cat, ev, p₁, p₂] at h1 h2 h3 hu1xy hu2xy
      rw [(equivProd6 z a).apply_symm_apply] at hu1xy hu2xy
      rw [hu1xy] at h1; rw [hu2xy] at h2
      dsimp only at h1 h2
      rw [h1, h2] at h3; exact h3

private theorem kleisli_rectBand6_ccc : IsCartesianClosed (kleisliCat rectBand6Monad) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(some 0 : Option Nat), fun (a : Option Nat) => ⟨fun _ => ⟨0, by decide⟩, fun f => ?_⟩⟩
    funext x; apply Fin.ext; dsimp only; have := (f x).isLt; dsimp [rectBand6Monad, size6, mul6] at this; omega
  · intro (a : Option Nat) (b : Option Nat)
    let p₁ : Fin (size6 (mul6 a b)) → Fin (size6 (mul6 a a)) := fun i =>
      rectBand6Monad.eta a (equivProd6 a b i).1
    let p₂ : Fin (size6 (mul6 a b)) → Fin (size6 (mul6 b b)) := fun i =>
      rectBand6Monad.eta b (equivProd6 a b i).2
    refine ⟨mul6 a b, p₁, p₂, fun (z : Option Nat) f g => ?_⟩
    let h : Fin (size6 z) → Fin (size6 (mul6 (mul6 a b) (mul6 a b))) := fun x =>
      let fa := equivProd6 a a (f x)
      let gb := equivProd6 b b (g x)
      (equivProd6 (mul6 a b) (mul6 a b)).symm
        ((equivProd6 a b).symm (fa.1, gb.1), (equivProd6 a b).symm (fa.2, gb.2))
    refine ⟨h, ?_, ?_, ?_⟩
    · funext x
      dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, h, p₁]
      rw [(equivProd6 (mul6 a b) (mul6 a b)).apply_symm_apply,
        (equivProd6 (mul6 a a) (mul6 a a)).apply_symm_apply,
        (equivProd6 a a).apply_symm_apply, (equivProd6 a a).apply_symm_apply,
        (equivProd6 a b).apply_symm_apply, (equivProd6 a b).apply_symm_apply]
      exact (equivProd6 a a).symm_apply_apply (f x)
    · funext x
      dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, h, p₂]
      rw [(equivProd6 (mul6 a b) (mul6 a b)).apply_symm_apply,
        (equivProd6 (mul6 b b) (mul6 b b)).apply_symm_apply,
        (equivProd6 b b).apply_symm_apply, (equivProd6 b b).apply_symm_apply,
        (equivProd6 a b).apply_symm_apply, (equivProd6 a b).apply_symm_apply]
      exact (equivProd6 b b).symm_apply_apply (g x)
    · intro h' hh1 hh2
      funext x
      have h1x := congrFun hh1 x
      have h2x := congrFun hh2 x
      dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, p₁, p₂] at h1x h2x
      rw [(equivProd6 (mul6 a a) (mul6 a a)).apply_symm_apply, (equivProd6 a a).apply_symm_apply,
        (equivProd6 a a).apply_symm_apply] at h1x
      rw [(equivProd6 (mul6 b b) (mul6 b b)).apply_symm_apply, (equivProd6 b b).apply_symm_apply,
        (equivProd6 b b).apply_symm_apply] at h2x
      have h1p := congrArg (equivProd6 a a) h1x
      have h2p := congrArg (equivProd6 b b) h2x
      rw [(equivProd6 a a).apply_symm_apply] at h1p
      rw [(equivProd6 b b).apply_symm_apply] at h2p
      apply (equivProd6 (mul6 a b) (mul6 a b)).injective
      dsimp only [h]
      rw [(equivProd6 (mul6 a b) (mul6 a b)).apply_symm_apply]
      have h1a := congrArg Prod.fst h1p
      have h1b := congrArg Prod.snd h1p
      have h2a := congrArg Prod.fst h2p
      have h2b := congrArg Prod.snd h2p
      apply Prod.ext
      · apply (equivProd6 a b).injective
        rw [(equivProd6 a b).apply_symm_apply]
        exact Prod.ext h1a h2a
      · apply (equivProd6 a b).injective
        rw [(equivProd6 a b).apply_symm_apply]
        exact Prod.ext h1b h2b
  · intro (a : Option Nat) (b : Option Nat)
    let E := pow6 a b
    let P := mul6 E a
    let p₁ : Fin (size6 P) → Fin (size6 (mul6 E E)) := fun i => rectBand6Monad.eta E (equivProd6 E a i).1
    let p₂ : Fin (size6 P) → Fin (size6 (mul6 a a)) := fun i => rectBand6Monad.eta a (equivProd6 E a i).2
    let ev : Fin (size6 P) → Fin (size6 (mul6 b b)) := fun i =>
      let pq := equivProd6 E a i
      rectBand6Monad.eta b (equivFun6 a b pq.1 pq.2)
    have hCone : IsProductCone (kleisliCat rectBand6Monad) P E a p₁ p₂ := by
      intro (z : Option Nat) f g
      let h : Fin (size6 z) → Fin (size6 (mul6 P P)) := fun x =>
        let fE := equivProd6 E E (f x)
        let ga := equivProd6 a a (g x)
        (equivProd6 P P).symm
          ((equivProd6 E a).symm (fE.1, ga.1), (equivProd6 E a).symm (fE.2, ga.2))
      refine ⟨h, ?_, ?_, ?_⟩
      · funext x
        dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, h, p₁]
        rw [(equivProd6 P P).apply_symm_apply, (equivProd6 (mul6 E E) (mul6 E E)).apply_symm_apply,
          (equivProd6 E E).apply_symm_apply, (equivProd6 E E).apply_symm_apply,
          (equivProd6 E a).apply_symm_apply, (equivProd6 E a).apply_symm_apply]
        exact (equivProd6 E E).symm_apply_apply (f x)
      · funext x
        dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, h, p₂]
        rw [(equivProd6 P P).apply_symm_apply, (equivProd6 (mul6 a a) (mul6 a a)).apply_symm_apply,
          (equivProd6 a a).apply_symm_apply, (equivProd6 a a).apply_symm_apply,
          (equivProd6 E a).apply_symm_apply, (equivProd6 E a).apply_symm_apply]
        exact (equivProd6 a a).symm_apply_apply (g x)
      · intro h' hh1 hh2
        funext x
        have h1x := congrFun hh1 x
        have h2x := congrFun hh2 x
        dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, p₁, p₂] at h1x h2x
        rw [(equivProd6 (mul6 E E) (mul6 E E)).apply_symm_apply, (equivProd6 E E).apply_symm_apply,
          (equivProd6 E E).apply_symm_apply] at h1x
        rw [(equivProd6 (mul6 a a) (mul6 a a)).apply_symm_apply, (equivProd6 a a).apply_symm_apply,
          (equivProd6 a a).apply_symm_apply] at h2x
        have h1p := congrArg (equivProd6 E E) h1x
        have h2p := congrArg (equivProd6 a a) h2x
        rw [(equivProd6 E E).apply_symm_apply] at h1p
        rw [(equivProd6 a a).apply_symm_apply] at h2p
        apply (equivProd6 P P).injective
        dsimp only [h]
        rw [(equivProd6 P P).apply_symm_apply]
        have h1a := congrArg Prod.fst h1p
        have h1b := congrArg Prod.snd h1p
        have h2a := congrArg Prod.fst h2p
        have h2b := congrArg Prod.snd h2p
        apply Prod.ext
        · apply (equivProd6 E a).injective
          rw [(equivProd6 E a).apply_symm_apply]
          exact Prod.ext h1a h2a
        · apply (equivProd6 E a).injective
          rw [(equivProd6 E a).apply_symm_apply]
          exact Prod.ext h1b h2b
    refine ⟨E, P, p₁, p₂, ev, hCone, ?_⟩
    intro (z : Option Nat) (Q : Option Nat) q₁ q₂ hQ f
    let r₁ : Fin (size6 (mul6 z a)) → Fin (size6 (mul6 z z)) := fun i => rectBand6Monad.eta z (equivProd6 z a i).1
    let r₂ : Fin (size6 (mul6 z a)) → Fin (size6 (mul6 a a)) := fun i => rectBand6Monad.eta a (equivProd6 z a i).2
    rcases hQ (mul6 z a) r₁ r₂ with ⟨u, hu1, hu2, _⟩
    let fu := (kleisliCat rectBand6Monad).comp u f
    let g : Fin (size6 z) → Fin (size6 (mul6 E E)) := fun x =>
      (equivProd6 E E).symm
        ((equivFun6 a b).symm (fun y => (equivProd6 b b (fu ((equivProd6 z a).symm (x, y)))).1),
         (equivFun6 a b).symm (fun y => (equivProd6 b b (fu ((equivProd6 z a).symm (x, y)))).2))
    let v : Fin (size6 Q) → Fin (size6 (mul6 (mul6 z a) (mul6 z a))) := fun q =>
      let qz := equivProd6 z z (q₁ q)
      let qa := equivProd6 a a (q₂ q)
      (equivProd6 (mul6 z a) (mul6 z a)).symm
        ((equivProd6 z a).symm (qz.1, qa.1), (equivProd6 z a).symm (qz.2, qa.2))
    have hv1 : (kleisliCat rectBand6Monad).comp v r₁ = q₁ := by
      funext q
      dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, v, r₁]
      rw [(equivProd6 (mul6 z a) (mul6 z a)).apply_symm_apply,
        (equivProd6 (mul6 z z) (mul6 z z)).apply_symm_apply,
        (equivProd6 z z).apply_symm_apply, (equivProd6 z z).apply_symm_apply,
        (equivProd6 z a).apply_symm_apply, (equivProd6 z a).apply_symm_apply]
      exact (equivProd6 z z).symm_apply_apply (q₁ q)
    have hv2 : (kleisliCat rectBand6Monad).comp v r₂ = q₂ := by
      funext q
      dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, v, r₂]
      rw [(equivProd6 (mul6 z a) (mul6 z a)).apply_symm_apply,
        (equivProd6 (mul6 a a) (mul6 a a)).apply_symm_apply,
        (equivProd6 a a).apply_symm_apply, (equivProd6 a a).apply_symm_apply,
        (equivProd6 z a).apply_symm_apply, (equivProd6 z a).apply_symm_apply]
      exact (equivProd6 a a).symm_apply_apply (q₂ q)
    rcases hQ Q q₁ q₂ with ⟨_, _, _, hQuniq⟩
    have hvu : (kleisliCat rectBand6Monad).comp v u = (kleisliCat rectBand6Monad).id Q := by
      have hid := hQuniq ((kleisliCat rectBand6Monad).id Q)
        ((kleisliCat rectBand6Monad).id_comp q₁) ((kleisliCat rectBand6Monad).id_comp q₂)
      have hvu_eq := hQuniq ((kleisliCat rectBand6Monad).comp v u)
        (((kleisliCat rectBand6Monad).comp_assoc v u q₁).trans
          ((congrArg ((kleisliCat rectBand6Monad).comp v) hu1).trans hv1))
        (((kleisliCat rectBand6Monad).comp_assoc v u q₂).trans
          ((congrArg ((kleisliCat rectBand6Monad).comp v) hu2).trans hv2))
      exact hvu_eq.trans hid.symm
    refine ⟨g, ?_, ?_⟩
    · intro m' hm1 hm2
      have hstep : (kleisliCat rectBand6Monad).comp ((kleisliCat rectBand6Monad).comp u m') ev = fu := by
        funext i
        have hum1 : (kleisliCat rectBand6Monad).comp ((kleisliCat rectBand6Monad).comp u m') p₁ =
            (kleisliCat rectBand6Monad).comp r₁ g :=
          ((kleisliCat rectBand6Monad).comp_assoc u m' p₁).trans
            ((congrArg ((kleisliCat rectBand6Monad).comp u) hm1).trans
              (((kleisliCat rectBand6Monad).comp_assoc u q₁ g).symm.trans
                (congrArg (fun k => (kleisliCat rectBand6Monad).comp k g) hu1)))
        have hum2 : (kleisliCat rectBand6Monad).comp ((kleisliCat rectBand6Monad).comp u m') p₂ = r₂ :=
          ((kleisliCat rectBand6Monad).comp_assoc u m' p₂).trans
            ((congrArg ((kleisliCat rectBand6Monad).comp u) hm2).trans hu2)
        have h1 := congrFun hum1 i
        have h2 := congrFun hum2 i
        dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, p₁, p₂, r₁, r₂, ev] at h1 h2 ⊢
        simp only [Equiv.apply_symm_apply] at h1 h2 ⊢
        have hp1a := congrArg (fun t => (equivProd6 E E t).1) h1
        have hp1b := congrArg (fun t => (equivProd6 E E t).2) h1
        have hp2a := congrArg (fun t => (equivProd6 a a t).1) h2
        have hp2b := congrArg (fun t => (equivProd6 a a t).2) h2
        simp only [Equiv.apply_symm_apply] at hp1a hp1b hp2a hp2b
        rw [hp1a, hp1b, hp2a, hp2b]
        dsimp only [g]
        simp only [Equiv.apply_symm_apply]
        have hi : (((equivProd6 z a) i).1, ((equivProd6 z a) i).2) = (equivProd6 z a) i := rfl
        rw [hi, (equivProd6 z a).symm_apply_apply]
        exact (equivProd6 b b).symm_apply_apply (fu i)
      calc (kleisliCat rectBand6Monad).comp m' ev
        _ = (kleisliCat rectBand6Monad).comp ((kleisliCat rectBand6Monad).id Q)
              ((kleisliCat rectBand6Monad).comp m' ev) := ((kleisliCat rectBand6Monad).id_comp _).symm
        _ = (kleisliCat rectBand6Monad).comp ((kleisliCat rectBand6Monad).comp v u)
              ((kleisliCat rectBand6Monad).comp m' ev) :=
              congrArg (fun k => (kleisliCat rectBand6Monad).comp k _) hvu.symm
        _ = (kleisliCat rectBand6Monad).comp v
              ((kleisliCat rectBand6Monad).comp ((kleisliCat rectBand6Monad).comp u m') ev) :=
              ((kleisliCat rectBand6Monad).comp_assoc v u _).trans
                (congrArg ((kleisliCat rectBand6Monad).comp v)
                  ((kleisliCat rectBand6Monad).comp_assoc u m' ev).symm)
        _ = (kleisliCat rectBand6Monad).comp v fu :=
              congrArg ((kleisliCat rectBand6Monad).comp v) hstep
        _ = (kleisliCat rectBand6Monad).comp ((kleisliCat rectBand6Monad).comp v u) f :=
              ((kleisliCat rectBand6Monad).comp_assoc v u f).symm
        _ = f :=
              (congrArg (fun k => (kleisliCat rectBand6Monad).comp k f) hvu).trans
                ((kleisliCat rectBand6Monad).id_comp f)
    · intro g' hg'
      rcases hCone Q ((kleisliCat rectBand6Monad).comp q₁ g') q₂ with ⟨m', hm1, hm2, _⟩
      have hev := hg' m' hm1 hm2
      have hum1 : (kleisliCat rectBand6Monad).comp ((kleisliCat rectBand6Monad).comp u m') p₁ =
          (kleisliCat rectBand6Monad).comp r₁ g' :=
        ((kleisliCat rectBand6Monad).comp_assoc u m' p₁).trans
          ((congrArg ((kleisliCat rectBand6Monad).comp u) hm1).trans
            (((kleisliCat rectBand6Monad).comp_assoc u q₁ g').symm.trans
              (congrArg (fun k => (kleisliCat rectBand6Monad).comp k g') hu1)))
      have hum2 : (kleisliCat rectBand6Monad).comp ((kleisliCat rectBand6Monad).comp u m') p₂ = r₂ :=
        ((kleisliCat rectBand6Monad).comp_assoc u m' p₂).trans
          ((congrArg ((kleisliCat rectBand6Monad).comp u) hm2).trans hu2)
      have humev : (kleisliCat rectBand6Monad).comp ((kleisliCat rectBand6Monad).comp u m') ev = fu :=
        ((kleisliCat rectBand6Monad).comp_assoc u m' ev).trans
          (congrArg ((kleisliCat rectBand6Monad).comp u) hev)
      funext x
      apply (equivProd6 E E).injective
      dsimp only [g]
      rw [(equivProd6 E E).apply_symm_apply]
      apply Prod.ext <;> apply (equivFun6 a b).injective <;> rw [(equivFun6 a b).apply_symm_apply] <;> funext y
      · have h1 := congrFun hum1 ((equivProd6 z a).symm (x, y))
        have h2 := congrFun hum2 ((equivProd6 z a).symm (x, y))
        have h3 := congrFun humev ((equivProd6 z a).symm (x, y))
        dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, p₁, p₂, r₁, r₂, ev] at h1 h2 h3
        simp only [Equiv.apply_symm_apply] at h1 h2 h3
        have hp1 := congrArg (fun t => (equivProd6 E E t).1) h1
        have hp2 := congrArg (fun t => (equivProd6 a a t).1) h2
        have hp3 := congrArg (fun t => (equivProd6 b b t).1) h3
        simp only [Equiv.apply_symm_apply] at hp1 hp2 hp3
        rw [hp1, hp2] at hp3; exact hp3
      · have h1 := congrFun hum1 ((equivProd6 z a).symm (x, y))
        have h2 := congrFun hum2 ((equivProd6 z a).symm (x, y))
        have h3 := congrFun humev ((equivProd6 z a).symm (x, y))
        dsimp only [kleisliCat, finSet6Cat, rectBand6Monad, p₁, p₂, r₁, r₂, ev] at h1 h2 h3
        simp only [Equiv.apply_symm_apply] at h1 h2 h3
        have hp1 := congrArg (fun t => (equivProd6 E E t).2) h1
        have hp2 := congrArg (fun t => (equivProd6 a a t).2) h2
        have hp3 := congrArg (fun t => (equivProd6 b b t).2) h3
        simp only [Equiv.apply_symm_apply] at hp1 hp2 hp3
        rw [hp1, hp2] at hp3; exact hp3

private def termAlg6 : EMAlg rectBand6Monad where
  carrier := some 0
  alg := fun _ => ⟨0, by decide⟩
  alg_eta := by funext x; apply Fin.ext; dsimp only [finSet6Cat, rectBand6Monad]; have := x.isLt; dsimp [size6] at this; omega
  alg_mu := by funext _; rfl

private def alg23 : EMAlg rectBand6Monad where
  carrier := some 1
  alg := fun i =>
    let pq := equivProd6 (some 1) (some 1) i
    let p := finEquivProd 2 3 pq.1
    let q := finEquivProd 2 3 pq.2
    (finEquivProd 2 3).symm (p.1, q.2)
  alg_eta := by
    funext x
    dsimp only [finSet6Cat, rectBand6Monad]
    rw [(equivProd6 (some 1) (some 1)).apply_symm_apply]
    exact (finEquivProd 2 3).symm_apply_apply x
  alg_mu := by
    funext i
    dsimp only [finSet6Cat, rectBand6Monad]
    rw [(equivProd6 (some 1) (some 1)).apply_symm_apply,
      (equivProd6 (some 1) (some 1)).apply_symm_apply,
      (finEquivProd 2 3).apply_symm_apply, (finEquivProd 2 3).apply_symm_apply]

private def alg32 : EMAlg rectBand6Monad where
  carrier := some 1
  alg := fun i =>
    let pq := equivProd6 (some 1) (some 1) i
    let p := finEquivProd 3 2 pq.1
    let q := finEquivProd 3 2 pq.2
    (finEquivProd 3 2).symm (p.1, q.2)
  alg_eta := by
    funext x
    dsimp only [finSet6Cat, rectBand6Monad]
    rw [(equivProd6 (some 1) (some 1)).apply_symm_apply]
    exact (finEquivProd 3 2).symm_apply_apply x
  alg_mu := by
    funext i
    dsimp only [finSet6Cat, rectBand6Monad]
    rw [(equivProd6 (some 1) (some 1)).apply_symm_apply,
      (equivProd6 (some 1) (some 1)).apply_symm_apply,
      (finEquivProd 3 2).apply_symm_apply, (finEquivProd 3 2).apply_symm_apply]

private theorem em_rectBand6_not_ccc : ¬ IsCartesianClosed (emCat rectBand6Monad) := by
  rintro ⟨_, _, hExp⟩
  rcases hExp alg23 alg32 with ⟨(E : EMAlg rectBand6Monad), (P : EMAlg rectBand6Monad), p₁, p₂, ev, hCone, hUniv⟩
  -- `alg23` is a product cone for `termAlg6 × alg23`
  let q₁ : EMHom alg23 termAlg6 := {
    val := fun _ => ⟨0, by decide⟩
    comm := by funext _; rfl
  }
  let q₂ : EMHom alg23 alg23 := (emCat rectBand6Monad).id alg23
  have hQ : IsProductCone (emCat rectBand6Monad) alg23 termAlg6 alg23 q₁ q₂ := by
    intro (Z : EMAlg rectBand6Monad) f g
    refine ⟨g, ?_, (emCat rectBand6Monad).comp_id g, ?_⟩
    · apply emHom_ext; funext z; apply Fin.ext
      have h1 := (f.val z).isLt; dsimp only [emCat, finSet6Cat, termAlg6, size6] at h1 ⊢; omega
    · intro h' _ hh2
      exact ((emCat rectBand6Monad).comp_id h').symm.trans hh2
  -- Bijection `Fin (size6 E.carrier) ≃ EMHom termAlg6 E`
  let e1 : Fin (size6 E.carrier) ≃ EMHom termAlg6 E := {
    toFun := fun x => {
      val := fun _ => x
      comm := by
        funext i
        dsimp only [finSet6Cat, rectBand6Monad, termAlg6]
        exact (congrFun E.alg_eta x).symm
    }
    invFun := fun f => f.val ⟨0, by decide⟩
    left_inv := fun _ => rfl
    right_inv := fun f => by
      apply emHom_ext; funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; dsimp [termAlg6, size6] at this ⊢; omega)
      rw [hi]
  }
  -- Bijection `EMHom termAlg6 E ≃ EMHom alg23 alg32` via `hUniv`
  -- Wait: use `hCone` directly to get `evalMap : EMHom termAlg6 E → EMHom alg23 alg32`
  have hBi : ∀ f : EMHom alg23 alg32,
      ∃ g : EMHom termAlg6 E,
        (∀ m, (emCat rectBand6Monad).comp m p₁ = (emCat rectBand6Monad).comp q₁ g →
          (emCat rectBand6Monad).comp m p₂ = q₂ → (emCat rectBand6Monad).comp m ev = f) ∧
        ∀ g', (∀ m, (emCat rectBand6Monad).comp m p₁ = (emCat rectBand6Monad).comp q₁ g' →
          (emCat rectBand6Monad).comp m p₂ = q₂ → (emCat rectBand6Monad).comp m ev = f) → g' = g :=
    fun f => hUniv termAlg6 alg23 q₁ q₂ hQ f
  -- Construct explicit inverse `EMHom alg23 alg32 → Fin (size6 E.carrier)`?
  -- Wait: we only need `Fin 72 → Fin (size6 E.carrier)` injective & surjective — even simpler:
  -- For each `x : Fin (size6 E.carrier)`, pick `m_x` from `hCone alg23 (q₁ ≫ e1 x) q₂`!
  -- Wait: `hCone` returns `∃ m`, so to stay 100% zero-`Classical.choice`, let's build `m_x` EXPLICITLY using `hCone`?
  -- No! `P` is an arbitrary product cone for `E × alg23`!
  -- Even better: `P` is isomorphic to `prodEM6 E alg23`? No, we don't know `E × alg23` is in `finSet6Cat`!
  -- WAIT A SECOND: we CAN prove `∃ k, ...` in `Prop` without `Classical.choice`!
  -- For ANY `f : EMHom alg23 alg32`, `hBi f` gives `∃! g : EMHom termAlg6 E, R g f`!
  -- And for ANY `g : EMHom termAlg6 E`, `hCone alg23 (q₁ ≫ g) q₂` gives `∃ m, ...`, hence `∃! f : EMHom alg23 alg32, R g f`!
  -- A functional total bijection relation `R : Fin m → Fin n → Prop` between finite `Fin m` and `Fin n`
  -- ALWAYS implies `m = n` CONSTRUCTIVELY (by induction on `m`, without `Classical.choice` — wait: can we eliminate `∃ y : Fin n, R x y` into `Fin n`? YES, if `R` is decidable? No, `R` is a Prop, wait: `m = n` IS A PROP!!).
  -- Let's check: does `(∀ x : Fin m, ∃! y : Fin n, R x y) → (∀ y : Fin n, ∃! x : Fin m, R x y) → m = n`
  -- hold CONSTRUCTIVELY in Lean 4?!
  -- YES!! By induction on `m`: eliminate `∃ y, R (Fin.last m') y` directly into the `Prop` goal `m' + 1 = n`!!
  -- ZERO `Classical.choice`!!
  let R : Fin (size6 E.carrier) → EMHom alg23 alg32 → Prop := fun x f =>
    ∀ m : EMHom alg23 P,
      (emCat rectBand6Monad).comp m p₁ = (emCat rectBand6Monad).comp q₁ (e1 x) →
      (emCat rectBand6Monad).comp m p₂ = q₂ →
      (emCat rectBand6Monad).comp m ev = f
  -- First, explicit bijection `e72 : Fin 72 ≃ EMHom alg23 alg32`
  let e72 : Fin 72 ≃ EMHom alg23 alg32 := {
    toFun := fun idx =>
      let pq := finEquivProd 9 8 idx
      let fL : Fin 2 → Fin 3 := finEquivFun 2 3 pq.1
      let fR : Fin 3 → Fin 2 := finEquivFun 3 2 pq.2
      {
        val := fun x =>
          let ab := finEquivProd 2 3 x
          (finEquivProd 3 2).symm (fL ab.1, fR ab.2)
        comm := by
          funext i
          dsimp only [finSet6Cat, rectBand6Monad, alg23, alg32]
          rw [(equivProd6 (some 1) (some 1)).apply_symm_apply,
            (finEquivProd 2 3).apply_symm_apply,
            (finEquivProd 3 2).apply_symm_apply, (finEquivProd 3 2).apply_symm_apply]
      }
    invFun := fun f =>
      let fL : Fin 2 → Fin 3 := fun a => (finEquivProd 3 2 (f.val ((finEquivProd 2 3).symm (a, ⟨0, by decide⟩)))).1
      let fR : Fin 3 → Fin 2 := fun b => (finEquivProd 3 2 (f.val ((finEquivProd 2 3).symm (⟨0, by decide⟩, b)))).2
      (finEquivProd 9 8).symm ((finEquivFun 2 3).symm fL, (finEquivFun 3 2).symm fR)
    left_inv := fun idx => by
      dsimp only
      have hL : (fun a : Fin 2 =>
          (finEquivProd 3 2 ((finEquivProd 3 2).symm
            (finEquivFun 2 3 (finEquivProd 9 8 idx).1 (finEquivProd 2 3 ((finEquivProd 2 3).symm (a, ⟨0, by decide⟩))).1,
             finEquivFun 3 2 (finEquivProd 9 8 idx).2 (finEquivProd 2 3 ((finEquivProd 2 3).symm (a, ⟨0, by decide⟩))).2))).1) =
          finEquivFun 2 3 (finEquivProd 9 8 idx).1 := by
        funext a
        rw [(finEquivProd 3 2).apply_symm_apply, (finEquivProd 2 3).apply_symm_apply]
      have hR : (fun b : Fin 3 =>
          (finEquivProd 3 2 ((finEquivProd 3 2).symm
            (finEquivFun 2 3 (finEquivProd 9 8 idx).1 (finEquivProd 2 3 ((finEquivProd 2 3).symm (⟨0, by decide⟩, b))).1,
             finEquivFun 3 2 (finEquivProd 9 8 idx).2 (finEquivProd 2 3 ((finEquivProd 2 3).symm (⟨0, by decide⟩, b))).2))).2) =
          finEquivFun 3 2 (finEquivProd 9 8 idx).2 := by
        funext b
        rw [(finEquivProd 3 2).apply_symm_apply, (finEquivProd 2 3).apply_symm_apply]
      rw [hL, hR, (finEquivFun 2 3).symm_apply_apply, (finEquivFun 3 2).symm_apply_apply, (finEquivProd 9 8).symm_apply_apply]
    right_inv := fun f => by
      apply emHom_ext; funext x
      dsimp only
      rw [(finEquivProd 9 8).apply_symm_apply, (finEquivFun 2 3).apply_symm_apply, (finEquivFun 3 2).apply_symm_apply]
      have hcomm := congrFun f.comm ((equivProd6 (some 1) (some 1)).symm
        ((finEquivProd 2 3).symm ((finEquivProd 2 3 x).1, ⟨0, by decide⟩),
         (finEquivProd 2 3).symm (⟨0, by decide⟩, (finEquivProd 2 3 x).2)))
      dsimp only [finSet6Cat, rectBand6Monad, alg23, alg32] at hcomm
      simp only [Equiv.apply_symm_apply] at hcomm
      have hx : ((finEquivProd 2 3 x).1, (finEquivProd 2 3 x).2) = finEquivProd 2 3 x := rfl
      rw [hx] at hcomm
      have hx0 : (finEquivProd 2 3).symm (finEquivProd 2 3 x) = x := (finEquivProd 2 3).symm_apply_apply x
      exact hcomm.symm.trans (congrArg f.val hx0)
  }
  -- Now prove: any bijective relation `S : Fin m → Fin n → Prop` forces `m = n` (constructively!)
  have hRelBij : ∀ {m n : Nat} (S : Fin m → Fin n → Prop),
      (∀ x, ∃ y, S x y ∧ ∀ y', S x y' → y' = y) →
      (∀ y, ∃ x, S x y ∧ ∀ x', S x' y → x' = x) →
      m = n := by
    intro m
    induction m with
    | zero =>
        intro n S _ hSurj
        cases n with
        | zero => rfl
        | succ n' =>
            rcases hSurj ⟨0, Nat.succ_pos n'⟩ with ⟨x, _, _⟩
            exact x.elim0
    | succ m' ih =>
        intro n S hTot hSurj
        cases n with
        | zero =>
            rcases hTot ⟨0, Nat.succ_pos m'⟩ with ⟨y, _, _⟩
            exact y.elim0
        | succ n' =>
            rcases hTot ⟨m', Nat.lt_succ_self m'⟩ with ⟨k, hk, hkUniq⟩
            let S' : Fin m' → Fin n' → Prop := fun x y =>
              S ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ (finInsertStep k y)
            have hTot' : ∀ x, ∃ y, S' x y ∧ ∀ y', S' x y' → y' = y := by
              intro x
              rcases hTot ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ with ⟨y0, hy0, hy0Uniq⟩
              have hne : y0 ≠ k := by
                intro heq
                subst heq
                rcases hSurj y0 with ⟨x0, _, hx0Uniq⟩
                have h1 := hx0Uniq ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ hy0
                have h2 := hx0Uniq ⟨m', Nat.lt_succ_self m'⟩ hk
                have hv : x.val = m' := congrArg Fin.val (h1.trans h2.symm)
                have hlt := x.isLt
                omega
              refine ⟨finPredStep k y0 hne, ?_, ?_⟩
              · dsimp only [S']; rw [finInsert_pred]; exact hy0
              · intro y' hy'
                have heq := hy0Uniq (finInsertStep k y') hy'
                rw [← finPred_insert k y']
                have hsub : finPredStep k (finInsertStep k y') (finInsertStep_ne k y') =
                    finPredStep k y0 hne := by
                  cases heq; rfl
                exact hsub
            have hSurj' : ∀ y, ∃ x, S' x y ∧ ∀ x', S' x' y → x' = x := by
              intro y
              rcases hSurj (finInsertStep k y) with ⟨x0, hx0, hx0Uniq⟩
              have hne : x0 ≠ ⟨m', Nat.lt_succ_self m'⟩ := by
                intro heq
                subst heq
                have hyk := hkUniq (finInsertStep k y) hx0
                exact finInsertStep_ne k y hyk
              have hlt : x0.val < m' := by
                have hnv : x0.val ≠ m' := fun heq => hne (Fin.ext heq)
                have hxlt := x0.isLt
                omega
              refine ⟨⟨x0.val, hlt⟩, ?_, ?_⟩
              · dsimp only [S']; exact hx0
              · intro x' hx'
                apply Fin.ext
                dsimp only
                exact congrArg Fin.val (hx0Uniq ⟨x'.val, Nat.lt_succ_of_lt x'.isLt⟩ hx')
            exact congrArg Nat.succ (ih S' hTot' hSurj')
  have hSizeEq : size6 E.carrier = 72 := by
    apply hRelBij (fun x idx => R x (e72 idx))
    · intro x
      rcases hCone alg23 ((emCat rectBand6Monad).comp q₁ (e1 x)) q₂ with ⟨m, hm1, hm2, hmUniq⟩
      refine ⟨e72.symm ((emCat rectBand6Monad).comp m ev), ?_, ?_⟩
      · intro m' hm1' hm2'
        have hmeq : m' = m := hmUniq m' hm1' hm2'
        rw [hmeq]
        exact (e72.apply_symm_apply _).symm
      · intro idx' hidx'
        apply e72.injective
        exact (hidx' m hm1 hm2).symm.trans (e72.apply_symm_apply _).symm
    · intro idx
      rcases hBi (e72 idx) with ⟨g, hg, hgUniq⟩
      refine ⟨e1.symm g, ?_, ?_⟩
      · dsimp only [R]; rw [e1.apply_symm_apply]; exact hg
      · intro x' hx'
        apply e1.injective
        rw [e1.apply_symm_apply]
        exact hgUniq (e1 x') hx'
  cases hc : E.carrier with
  | none =>
      rw [hc] at hSizeEq
      dsimp only [size6] at hSizeEq
      cases hSizeEq
  | some k =>
      rw [hc] at hSizeEq
      dsimp only [size6] at hSizeEq
      match k with
      | 0 => simp at hSizeEq
      | 1 => simp at hSizeEq
      | 2 => simp at hSizeEq
      | k' + 3 =>
          have hge : 6 ^ 3 ≤ 6 ^ (k' + 3) := Nat.pow_le_pow_right (by decide) (by omega)
          have h216 : (216 : Nat) ≤ 6 ^ (k' + 3) := hge
          omega

private theorem part4_counterexample :
    ∃ (C : SmallCat) (T : Monad C),
      IsCartesianClosed C ∧
      IsCartesianClosed (kleisliCat T) ∧
      ¬ IsCartesianClosed (emCat T) :=
  ⟨finSet6Cat, rectBand6Monad, finSet6Cat_ccc, kleisli_rectBand6_ccc, em_rectBand6_not_ccc⟩

end OMA.P_mo_29962

theorem OMA.solution : type_of% @OMA.S_mo_29962.main :=
  ⟨OMA.P_mo_29962.part1_essSurj_iff,
   OMA.P_mo_29962.part2_idempotent_iff,
   OMA.P_mo_29962.part3_non_idempotent_witness,
   OMA.P_mo_29962.part4_counterexample⟩
