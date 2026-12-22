import OMAStatements.S_mo_401903

open OMA.S_mo_401903
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_401903.main := by
  classical
  intro k _ _ _ C _ _ _ _ _ _ _ γ hf hs
  obtain ⟨j, hu, ht, htr⟩ := hs
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨hunit, hunitne, hd, n, S, hS, hdec⟩ := hf
  letI : Simple (𝟙_ C) := hunit
  letI (X Y : C) : FiniteDimensional k (X ⟶ Y) := hd X Y
  have hmap {X Y : C} (c : k) (f : X ⟶ Y) :
      (doubleDual C).map (c • f) = c • (doubleDual C).map f := by
    have hm {A B : C} (g : A ⟶ B) : dualMap (c • g) = c • dualMap g := by
      simp [dualMap, rightAdjointMate]
    change dualMap (dualMap (c • f)) = c • dualMap (dualMap f)
    rw [hm, hm]
  have hsplit {Z : C} (p : 𝟙_ C ⟶ Z) (hp : p ≠ 0) :
      ∃ q : Z ⟶ 𝟙_ C, p ≫ q = 𝟙 _ := by
    obtain ⟨m, s, ⟨e⟩⟩ := hdec Z
    have he : ∃ i : Fin m, p ≫ e.hom ≫ biproduct.π (S ∘ s) i ≠ 0 := by
      by_contra H
      push_neg at H
      apply hp
      apply (cancel_mono e.hom).mp
      apply biproduct.hom_ext
      intro i
      simpa [Category.assoc] using H i
    obtain ⟨i, hi⟩ := he
    letI : Simple ((S ∘ s) i) := (hS (s i)).1
    let r := p ≫ e.hom ≫ biproduct.π (S ∘ s) i
    letI : IsIso r := isIso_of_hom_simple hi
    refine ⟨e.hom ≫ biproduct.π (S ∘ s) i ≫ inv r, ?_⟩
    calc
      _ = r ≫ inv r := by dsimp [r]; simp only [Category.assoc]
      _ = _ := IsIso.hom_inv_id r
  have hsimple (X : C) (hX : Simple X) :
      j.hom.app X ≫ (doubleDual C).map (j.hom.app X) = γ.iso.hom.app X := by
    letI : Simple X := hX
    let Q := (doubleDual C).obj X
    let D := dual X
    let J : X ≅ Q := j.app X
    letI : Simple Q := Simple.of_iso J.symm
    letI : ExactPairing X D := dualPair X
    letI : ExactPairing D Q := dualPair D
    let p : 𝟙_ C ⟶ Q ⊗ D := ExactPairing.coevaluation X D ≫ (J.hom ▷ D)
    let ev : Q ⊗ D ⟶ 𝟙_ C := ExactPairing.evaluation D Q
    have hp : p ≠ 0 := by
      intro H
      have H' := congrArg (fun f => f ≫ (J.inv ▷ D)) H
      have hz : ExactPairing.coevaluation X D = 0 := by
        simpa [p, Category.assoc, ← comp_whiskerRight] using H'
      have h := ExactPairing.evaluation_coevaluation X D
      rw [hz] at h
      simp at h
      apply id_nonzero X
      have hh := congrArg (fun f => (λ_ X).inv ≫ f ≫ (ρ_ X).hom) h
      simpa using hh.symm
    obtain ⟨q, hq⟩ := hsplit p hp
    let E := tensorRightHomEquiv Q D Q (𝟙_ C)
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (E q ≫ (λ_ Q).hom)
    have hc' : E q = c • (λ_ Q).inv := by
      apply (cancel_mono (λ_ Q).hom).mp
      simpa using hc.symm
    have hev : E.symm ((λ_ Q).inv) = ev := by
      change (λ_ Q).inv ▷ D ≫ (α_ (𝟙_ C) Q D).hom ≫
        (𝟙_ C) ◁ ExactPairing.evaluation D Q ≫ (ρ_ (𝟙_ C)).hom = ev
      dsimp [ev]
      monoidal
    have hq' : q = c • ev := by
      calc
        q = E.symm (E q) := (E.symm_apply_apply q).symm
        _ = E.symm (c • (λ_ Q).inv) := congrArg E.symm hc'
        _ = c • E.symm ((λ_ Q).inv) := by simp [E, tensorRightHomEquiv]
        _ = c • ev := congrArg (c • ·) hev
    have hn : traceToDoubleDual J.hom ≠ 0 := by
      intro hz
      apply hunitne
      rw [← hq, hq']
      change p ≫ (c • ev) = 0
      rw [Linear.comp_smul]
      change ExactPairing.coevaluation X D ≫ (J.hom ▷ D) ≫ ev = 0 at hz
      dsimp only [p]
      simp only [Category.assoc] at hz ⊢
      change c • (ExactPairing.coevaluation X D ≫ (J.hom ▷ D) ≫ ev) = 0
      rw [hz, smul_zero]
    obtain ⟨a, ha, hb⟩ := γ.balanced X hX
    obtain ⟨d, hd'⟩ := endomorphism_simple_eq_smul_id k (a.hom ≫ J.inv)
    have had : a.hom = d • J.hom := by
      apply (cancel_mono J.inv).mp
      simpa using hd'.symm
    have hda : d • a.inv = J.inv := by
      apply (cancel_epi J.hom).mp
      rw [Linear.comp_smul, ← Linear.smul_comp, ← had]
      simp
    have hbal := htr X (𝟙 X)
    change traceToDoubleDual (𝟙 X ≫ J.hom) = traceFromDoubleDual (J.inv ≫ 𝟙 X) at hbal
    rw [Category.id_comp, Category.comp_id] at hbal
    have h1 : traceToDoubleDual a.hom = d • traceToDoubleDual J.hom := by
      rw [had]
      change ExactPairing.coevaluation X D ≫ ((d • J.hom) ▷ D) ≫ ev =
        d • (ExactPairing.coevaluation X D ≫ (J.hom ▷ D) ≫ ev)
      rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    have h2 : d • traceFromDoubleDual a.inv = traceFromDoubleDual J.inv := by
      rw [← hda]
      change d • (ExactPairing.coevaluation D Q ≫ (D ◁ a.inv) ≫ ExactPairing.evaluation X D) =
        ExactPairing.coevaluation D Q ≫ (D ◁ (d • a.inv)) ≫ ExactPairing.evaluation X D
      rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    have hdd : d * d = 1 := by
      apply smul_left_injective k hn
      change (d * d) • traceToDoubleDual J.hom = (1 : k) • traceToDoubleDual J.hom
      rw [mul_smul, ← h1, hb, h2, ← hbal, one_smul]
    rw [had, hmap] at ha
    change J.hom ≫ (doubleDual C).map J.hom = γ.iso.hom.app X
    simpa [smul_smul, ← mul_smul, hdd] using ha
  let sq : ∀ X : C, X ⟶ (doubleDual C ⋙ doubleDual C).obj X :=
    fun X => j.hom.app X ≫ (doubleDual C).map (j.hom.app X)
  have hnat {X Y : C} (f : X ⟶ Y) :
      f ≫ sq Y = sq X ≫ (doubleDual C ⋙ doubleDual C).map f := by
    dsimp [sq]
    have h : f ≫ j.hom.app Y = j.hom.app X ≫ (doubleDual C).map f := j.hom.naturality f
    rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
  have hall (X : C) : sq X = γ.iso.hom.app X := by
    obtain ⟨m, s, ⟨e⟩⟩ := hdec X
    apply (cancel_epi e.inv).mp
    apply biproduct.hom_ext'
    intro i
    simp only [← Category.assoc]
    rw [hnat (biproduct.ι (S ∘ s) i ≫ e.inv)]
    have hh : sq ((S ∘ s) i) = γ.iso.hom.app ((S ∘ s) i) := hsimple _ (hS (s i)).1
    rw [hh]
    exact (γ.iso.hom.naturality _).symm
  refine ⟨𝟭 C, inferInstance, fun X => ⟨j.app X, hall X⟩,
    inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro X Y f
    exact (j.hom.naturality f).symm
  · intro X Y g _
    exact ⟨g, rfl⟩
  · simp [Intertwines, doubleDual]
    exact hu.symm
  · intro X Y
    simp [Intertwines, doubleDual]
    exact (ht X Y).symm
