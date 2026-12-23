import OMAStatements.S_mo_218136

open OMA.S_mo_218136
open CategoryTheory Limits HomotopicalAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_218136.main := by
  intro C _ W₁ W₂ _ _ α _ _ _ _ r M _ _ _ _ X
  let hi (c : C) : IsInitial ((⊥_ (C ⥤ M)).obj c) :=
    IsInitial.isInitialObj ((evaluation C M).obj c) (⊥_ (C ⥤ M)) initialIsInitial
  let ht (c : C) : IsTerminal ((⊤_ (C ⥤ M)).obj c) :=
    IsTerminal.isTerminalObj ((evaluation C M).obj c) (⊤_ (C ⥤ M)) terminalIsTerminal
  have hL (c : C) : IsIso (latchingMap r (⊥_ (C ⥤ M)) c) := by
    let F := latchingForget r c ⋙ (⊥_ (C ⥤ M))
    let hi' (j : LatchingCategory r c) : IsInitial (F.obj j) :=
      hi ((latchingForget r c).obj j)
    let h : IsInitial (colimit F) := IsInitial.ofUniqueHom
      (fun Y => colimit.desc F {
        pt := Y
        ι := {
          app := fun j => (hi' j).to Y
          naturality := fun j k f => (hi' j).hom_ext _ _ } })
      (fun Y m => by
        apply colimit.hom_ext
        intro j
        exact (hi' j).hom_ext _ _)
    exact isIso_of_isInitial h (hi c) _
  have hM (c : C) : IsIso (matchingMap r (⊤_ (C ⥤ M)) c) := by
    let F := matchingForget r c ⋙ (⊤_ (C ⥤ M))
    let ht' (j : MatchingCategory r c) : IsTerminal (F.obj j) :=
      ht ((matchingForget r c).obj j)
    let h : IsTerminal (limit F) := IsTerminal.ofUniqueHom
      (fun Y => limit.lift F {
        pt := Y
        π := {
          app := fun j => (ht' j).from Y
          naturality := fun j k f => (ht' k).hom_ext _ _ } })
      (fun Y m => by
        apply limit.hom_ext
        intro j
        exact (ht' j).hom_ext _ _)
    exact isIso_of_isTerminal (ht c) h _
  have h₁ (c : C) : pushout.inr (latchingMap r (⊥_ (C ⥤ M)) c)
      (latchingMapHom r (initial.to X) c) ≫
      relLatchingMap r (initial.to X) c = latchingMap r X c := by
    simp only [relLatchingMap, pushout.inr_desc]
  have h₂ (c : C) : relMatchingMap r (terminal.from X) c ≫
      pullback.snd (matchingMap r (⊤_ (C ⥤ M)) c) (matchingMapHom r (terminal.from X) c)
      = matchingMap r X c := by
    simp only [relMatchingMap, pullback.lift_snd]
  have h₃ (c : C) : Cofibration (relLatchingMap r (initial.to X) c) ↔
      Cofibration (latchingMap r X c) := by
    haveI := hL c
    simp only [cofibration_iff]
    simpa only [h₁ c] using ((cofibrations M).cancel_left_of_respectsIso
      (pushout.inr (latchingMap r (⊥_ (C ⥤ M)) c) (latchingMapHom r (initial.to X) c))
      (relLatchingMap r (initial.to X) c)).symm
  have h₄ (c : C) : Fibration (relMatchingMap r (terminal.from X) c) ↔
      Fibration (matchingMap r X c) := by
    haveI := hM c
    simp only [fibration_iff]
    simpa only [h₂ c] using ((fibrations M).cancel_right_of_respectsIso
      (relMatchingMap r (terminal.from X) c)
      (pullback.snd (matchingMap r (⊤_ (C ⥤ M)) c)
        (matchingMapHom r (terminal.from X) c))).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    haveI := hL c
    exact ⟨(Over.isoMk (asIso (pushout.inr (latchingMap r (⊥_ (C ⥤ M)) c)
      (latchingMapHom r (initial.to X) c))) (h₁ c)).symm⟩
  · intro c
    haveI := hM c
    exact ⟨Under.isoMk (asIso (pullback.snd (matchingMap r (⊤_ (C ⥤ M)) c)
      (matchingMapHom r (terminal.from X) c))) (h₂ c)⟩
  · letI := reedyCategoryWithCofibrations r M
    constructor
    · intro h c
      exact (h₃ c).mp (h.mem c)
    · intro h
      exact ⟨fun c => (h₃ c).mpr (h c)⟩
  · letI := reedyCategoryWithFibrations r M
    constructor
    · intro h c
      exact (h₄ c).mp (h.mem c)
    · intro h
      exact ⟨fun c => (h₄ c).mpr (h c)⟩
