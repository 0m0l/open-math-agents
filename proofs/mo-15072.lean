import OMAStatements.S_mo_15072
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_15072.main := by
  intro C D _ _ _ _ _ _ _ _ _ _ _ _ tC tD L R adj _ _ _ _ _ n hLE hGE hac a b hab hn F G hF hG hG'
  have : L.Additive := inferInstance
  have heart : ∀ (A : C), tC.IsLE A 0 → tC.IsGE A 0 →
      (∀ (W : C), tC.IsLE W n → (∀ f : W ⟶ A, L.map f = 0 → f = 0) ∧ (∀ g : L.obj W ⟶ L.obj A, ∃ f, L.map f = g)) ∧
      (∀ (W : C), tC.IsLE W (n+1) → ∀ f : W ⟶ A, L.map f = 0 → f = 0) := by
    intro A h0 h0'
    have hiso := hac A h0 h0'
    have hAn : tC.IsLE A n := tC.isLE_of_le A 0 n (by omega)
    have lift : ∀ (W : C), tC.IsLE W n → ∀ e : W ⟶ R.obj (L.obj A), ∃ s : W ⟶ A, s ≫ adj.unit.app A = e := by
      intro W hW e
      refine ⟨tC.liftTruncLE e n ≫ inv ((tC.truncLE (n:ℤ)).map (adj.unit.app A)) ≫ (tC.truncLEι n).app A, ?_⟩
      have h1 : inv ((tC.truncLE (n:ℤ)).map (adj.unit.app A)) ≫ (tC.truncLEι n).app A ≫ adj.unit.app A
          = (tC.truncLEι n).app (R.obj (L.obj A)) := by
        rw [IsIso.inv_comp_eq]
        exact ((tC.truncLEι n).naturality (adj.unit.app A)).symm
      simp only [Category.assoc]
      erw [h1]
      exact tC.liftTruncLE_ι e n
    have inj : ∀ (W : C), tC.IsLE W n → ∀ f f' : W ⟶ A, f ≫ adj.unit.app A = f' ≫ adj.unit.app A → f = f' := by
      intro W hW f f' h
      have : (tC.truncLEι n).app A ≫ adj.unit.app A
          = (tC.truncLE (n:ℤ)).map (adj.unit.app A) ≫ (tC.truncLEι n).app (R.obj (L.obj A)) :=
        ((tC.truncLEι n).naturality (adj.unit.app A)).symm
      have key : ∀ f : W ⟶ A, tC.liftTruncLE (f ≫ adj.unit.app A) n
          = (f ≫ inv ((tC.truncLEι n).app A)) ≫ (tC.truncLE (n:ℤ)).map (adj.unit.app A) := by
        intro f
        apply tC.to_truncLE_obj_ext
        rw [tC.liftTruncLE_ι]
        simp only [Category.assoc]
        erw [← this]
        rw [IsIso.inv_hom_id_assoc]
      have k := key f
      rw [h, key f'] at k
      rw [cancel_mono, cancel_mono] at k
      exact k.symm
    have unit0 : ∀ (W : C) (f : W ⟶ A), L.map f = 0 → f ≫ adj.unit.app A = 0 := by
      intro W f hf
      have := adj.unit_naturality f
      rw [hf] at this
      have hR : R.Additive := inferInstance
      rw [R.map_zero, comp_zero] at this
      exact this.symm
    have I1 : ∀ (W : C), tC.IsLE W n → ∀ f : W ⟶ A, L.map f = 0 → f = 0 := by
      intro W hW f hf
      apply inj W hW
      rw [unit0 W f hf, zero_comp]
    refine ⟨fun W hW => ⟨I1 W hW, ?_⟩, ?_⟩
    · intro g
      obtain ⟨s, hs⟩ := lift W hW (adj.homEquiv _ _ g)
      refine ⟨s, (adj.homEquiv _ _).injective ?_⟩
      rw [← hs, adj.homEquiv_unit]
      exact adj.unit_naturality s
    · intro W hW f hf
      obtain ⟨Q, g, δ, hT⟩ := distinguished_cocone_triangle (adj.unit.app A)
      have vanish : ∀ (V : C), tC.IsLE V n → ∀ q : V ⟶ Q, q = 0 := by
        intro V hV q
        obtain ⟨E, i, p, hE⟩ := distinguished_cocone_triangle₂ (q ≫ δ)
        obtain ⟨e, he, -⟩ := complete_distinguished_triangle_morphism₂ _ _ hE hT (𝟙 A) q (by erw [CategoryTheory.Functor.map_id, Category.comp_id]; rfl)
        have hEn : tC.IsLE E n := tC.isLE₂ _ hE n hAn hV
        obtain ⟨r, hr⟩ := lift E hEn e
        have hir : i ≫ r = 𝟙 A := by
          apply inj A hAn
          rw [Category.assoc, hr]
          change i ≫ e = 𝟙 A ≫ adj.unit.app A at he
          first
            | exact he
            | (erw [Category.id_comp]; exact he)
            | (erw [Category.id_comp] at he; exact he)
        have h3 : (q ≫ δ) ≫ i⟦(1:ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hE
        have hqd : q ≫ δ = 0 := by
          have k : (q ≫ δ) ≫ (i ≫ r)⟦(1:ℤ)⟧' = 0 := by
            rw [Functor.map_comp]
            exact (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ r⟦(1:ℤ)⟧') h3).trans zero_comp)
          erw [hir, CategoryTheory.Functor.map_id] at k
          exact (Category.comp_id _).symm.trans k
        obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₃ _ hT q hqd
        obtain ⟨s, hs⟩ := lift V hV t
        have h12 : adj.unit.app A ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
        change q = t ≫ g at ht
        rw [ht, ← hs]
        exact (Category.assoc _ _ _).trans ((congrArg (fun z => s ≫ z) h12).trans comp_zero)
      have h1 : f⟦(1:ℤ)⟧' ≫ (adj.unit.app A)⟦(1:ℤ)⟧' = 0 := by
        rw [← Functor.map_comp, unit0 W f hf, Functor.map_zero]
      obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₁ _ hT (f⟦(1:ℤ)⟧') h1
      have hWs : tC.IsLE (W⟦(1:ℤ)⟧) n := tC.isLE_shift W (n+1) 1 n (by omega)
      change f⟦(1:ℤ)⟧' = q ≫ δ at hq
      rw [vanish _ hWs q] at hq
      replace hq := hq.trans zero_comp
      exact (shiftFunctor C (1:ℤ)).map_injective (by rw [hq, Functor.map_zero])
  let I : C → C → Prop := fun W X => ∀ f : W ⟶ X, L.map f = 0 → f = 0
  let S : C → C → Prop := fun W X => ∀ g : L.obj W ⟶ L.obj X, ∃ f : W ⟶ X, L.map f = g
  have Iiso : ∀ {W X W' X' : C}, (W ≅ W') → (X ≅ X') → I W X → I W' X' := by
    intro W X W' X' u v h f hf
    have := h (u.hom ≫ f ≫ v.inv) (by simp [hf])
    have := congrArg (fun z => u.inv ≫ z ≫ v.hom) this
    simpa using this
  have Siso : ∀ {W X W' X' : C}, (W ≅ W') → (X ≅ X') → S W X → S W' X' := by
    intro W X W' X' u v h g
    obtain ⟨f, hf⟩ := h (L.map u.hom ≫ g ≫ L.map v.inv)
    refine ⟨u.inv ≫ f ≫ v.hom, ?_⟩
    rw [L.map_comp, L.map_comp, hf]
    simp [← Functor.map_comp, ← Functor.map_comp_assoc]
  have Ish : ∀ (s : ℤ) {W X : C}, I W X → I (W⟦s⟧) (X⟦s⟧) := by
    intro s W X h f hf
    obtain ⟨f', rfl⟩ := (shiftFunctor C s).map_surjective f
    have e := (L.commShiftIso s).hom.naturality f'
    simp only [Functor.comp_map] at e
    rw [hf, zero_comp] at e
    have : (L.map f')⟦s⟧' = 0 := by
      rw [← cancel_epi ((L.commShiftIso s).hom.app W), comp_zero]
      exact e.symm
    have : L.map f' = 0 := (shiftFunctor D s).map_injective (by rw [this, Functor.map_zero])
    rw [h f' this, Functor.map_zero]
  have Ssh : ∀ (s : ℤ) {W X : C}, S W X → S (W⟦s⟧) (X⟦s⟧) := by
    intro s W X h g
    obtain ⟨g', hg'⟩ := (shiftFunctor D s).map_surjective
      ((L.commShiftIso s).inv.app W ≫ g ≫ (L.commShiftIso s).hom.app X)
    obtain ⟨f, hf⟩ := h g'
    refine ⟨f⟦s⟧', ?_⟩
    have e := (L.commShiftIso s).hom.naturality f
    simp only [Functor.comp_map] at e
    rw [hf, hg'] at e
    rw [← cancel_mono ((L.commShiftIso s).hom.app X), e]
    simp
  let P : C → Prop := fun X => (∀ W, tC.IsLE W (a+n) → I W X ∧ S W X) ∧ (∀ W, tC.IsLE W (a+n+1) → I W X)
  have base : ∀ (X : C) (m : ℤ), a ≤ m → tC.IsGE X m → tC.IsLE X m → P X := by
    intro X m hm h1 h2
    have hA1 : tC.IsLE (X⟦m⟧) 0 := tC.isLE_shift X m m 0 (by omega)
    have hA2 : tC.IsGE (X⟦m⟧) 0 := tC.isGE_shift X m m 0 (by omega)
    obtain ⟨H1, H2⟩ := heart _ hA1 hA2
    have eX : (X⟦m⟧)⟦-m⟧ ≅ X := (shiftEquiv C m).unitIso.symm.app X
    have eW : ∀ W : C, (W⟦m⟧)⟦-m⟧ ≅ W := fun W => (shiftEquiv C m).unitIso.symm.app W
    constructor
    · intro W hW
      have : tC.IsLE (W⟦m⟧) (a+n-m) := tC.isLE_shift W (a+n) m _ (by omega)
      have : tC.IsLE (W⟦m⟧) n := tC.isLE_of_le _ (a+n-m) n (by omega)
      obtain ⟨x, y⟩ := H1 _ this
      exact ⟨Iiso (eW W) eX (Ish (-m) x), Siso (eW W) eX (Ssh (-m) y)⟩
    · intro W hW
      have : tC.IsLE (W⟦m⟧) (a+n+1-m) := tC.isLE_shift W (a+n+1) m _ (by omega)
      have : tC.IsLE (W⟦m⟧) (n+1) := tC.isLE_of_le _ (a+n+1-m) (n+1) (by omega)
      exact Iiso (eW W) eX (Ish (-m) (H2 _ this))
  have ext : ∀ T ∈ distTriang C, P T.obj₁ → P T.obj₃ → P T.obj₂ := by
    intro T hT h1 h3
    have hLT := L.map_distinguished T hT
    have down : ∀ (W : C) (k : ℤ), tC.IsLE W k → tC.IsLE (W⟦(-1:ℤ)⟧) (k+1) :=
      fun W k h => tC.isLE_shift W k (-1) (k+1) (by omega)
    have up : ∀ (W : C) (k : ℤ), tC.IsLE W (k+1) → tC.IsLE (W⟦(1:ℤ)⟧) k :=
      fun W k h => tC.isLE_shift W (k+1) 1 k (by omega)
    have em : ∀ W : C, (W⟦(-1:ℤ)⟧)⟦(1:ℤ)⟧ ≅ W := fun W => (shiftEquiv C (1:ℤ)).counitIso.app W
    have ep : ∀ W : C, (W⟦(1:ℤ)⟧)⟦(-1:ℤ)⟧ ≅ W := fun W => (shiftEquiv C (1:ℤ)).unitIso.symm.app W
    have inj2 : ∀ W : C, I W T.obj₁ → I W T.obj₃ → S W (T.obj₃⟦(-1:ℤ)⟧) → I W T.obj₂ := by
      intro W i1 i3 s3 f hf
      have a1 : f ≫ T.mor₂ = 0 := i3 _ (by rw [L.map_comp, hf, zero_comp])
      obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₂ T hT f a1
      have hT' := inv_rot_of_distTriang T hT
      have hLT' := L.map_distinguished _ hT'
      have a2 : L.map h ≫ L.map T.mor₁ = 0 := by rw [← L.map_comp, ← hh, hf]
      have : ∃ m : L.obj W ⟶ L.obj (T.invRotate.obj₁), L.map h = m ≫ L.map T.invRotate.mor₁ := by
        obtain ⟨m, hm⟩ := Triangle.coyoneda_exact₂ _ hLT' (L.map h) a2
        exact ⟨m, hm⟩
      obtain ⟨m, hm⟩ := this
      obtain ⟨m', hm'⟩ := s3 m
      have a3 : h - (m' ≫ T.invRotate.mor₁ : W ⟶ T.obj₁) = 0 := by
        apply i1
        rw [L.map_sub, sub_eq_zero, hm]
        exact ((L.map_comp _ _).trans (congrArg (fun z => z ≫ L.map T.invRotate.mor₁) hm')).symm
      rw [sub_eq_zero] at a3
      have z : T.invRotate.mor₁ ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hT'
      rw [hh, a3]
      exact (Category.assoc _ _ _).trans ((congrArg (fun y => m' ≫ y) z).trans comp_zero)
    constructor
    · intro W hW
      have hW1 : tC.IsLE W (a+n+1) := tC.isLE_of_le W (a+n) _ (by omega)
      have s3 : S W (T.obj₃⟦(-1:ℤ)⟧) := by
        have := up W (a+n-1) (by simpa using hW)
        have : tC.IsLE (W⟦(1:ℤ)⟧) (a+n) := tC.isLE_of_le _ (a+n-1) _ (by omega)
        exact Siso (ep W) (Iso.refl _) (Ssh (-1) (h3.1 _ this).2)
      refine ⟨inj2 W (h1.1 W hW).1 (h3.1 W hW).1 s3, ?_⟩
      intro g
      obtain ⟨h3', e3⟩ := (h3.1 W hW).2 (g ≫ L.map T.mor₂)
      have i1' : I W (T.obj₁⟦(1:ℤ)⟧) :=
        Iiso (em W) (Iso.refl _) (Ish 1 (h1.2 _ (down W _ hW)))
      have z23 : T.mor₂ ≫ T.mor₃ = 0 := comp_distTriang_mor_zero₂₃ _ hT
      have a1 : h3' ≫ T.mor₃ = 0 := by
        apply i1'
        rw [L.map_comp, e3, Category.assoc, ← L.map_comp, z23, L.map_zero, comp_zero]
      obtain ⟨h2, e2⟩ := Triangle.coyoneda_exact₃ T hT h3' a1
      have a2 : (g - L.map h2) ≫ L.map T.mor₂ = 0 := by
        rw [Preadditive.sub_comp, ← L.map_comp, ← e2, e3, sub_self]
      obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ hLT (g - L.map h2) a2
      change L.obj W ⟶ L.obj T.obj₁ at k
      change g - L.map h2 = k ≫ L.map T.mor₁ at hk
      obtain ⟨h1', e1⟩ := (h1.1 W hW).2 k
      refine ⟨h2 + h1' ≫ T.mor₁, ?_⟩
      rw [L.map_add, L.map_comp, e1, ← hk]
      abel
    · intro W hW
      have s3 : S W (T.obj₃⟦(-1:ℤ)⟧) := by
        have := up W (a+n) hW
        exact Siso (ep W) (Iso.refl _) (Ssh (-1) (h3.1 _ this).2)
      exact inj2 W (h1.2 W hW) (h3.2 W hW) s3
  have all : ∀ (k : ℕ) (X : C) (m : ℤ), a ≤ m → tC.IsGE X m → tC.IsLE X (m+k) → P X := by
    intro k
    induction k with
    | zero =>
      intro X m hm h1 h2
      exact base X m hm h1 (by simpa using h2)
    | succ k ih =>
      intro X m hm h1 h2
      obtain ⟨X1, Y, hX1, hY, u, v, w, hT⟩ := tC.exists_triangle X (m+k) (m+k+1) rfl
      have hX1' : tC.IsLE X1 (m+k) := ⟨hX1⟩
      have hY' : tC.IsGE Y (m+k+1) := ⟨hY⟩
      have g1 : tC.IsGE X1 m := by
        have : tC.IsGE (Y⟦(-1:ℤ)⟧) (m+k+2) := tC.isGE_shift Y (m+k+1) (-1) _ (by omega)
        have : tC.IsGE (Y⟦(-1:ℤ)⟧) m := tC.isGE_of_ge _ m (m+k+2) (by omega)
        exact tC.isGE₂ _ (inv_rot_of_distTriang _ hT) m this h1
      have g3 : tC.IsLE Y (m+k+1) := by
        have : tC.IsLE X (m+k+1) := tC.isLE_of_le X (m+(k+1:ℕ)) _ (by push_cast; omega)
        have : tC.IsLE (X1⟦(1:ℤ)⟧) (m+k-1) := tC.isLE_shift X1 (m+k) 1 _ (by omega)
        have : tC.IsLE (X1⟦(1:ℤ)⟧) (m+k+1) := tC.isLE_of_le _ (m+k-1) _ (by omega)
        exact tC.isLE₂ _ (rot_of_distTriang _ hT) (m+k+1) ‹tC.IsLE X (m+k+1)› this
      exact ext _ hT (ih X1 m hm g1 hX1') (base Y (m+k+1) (by omega) hY' g3)
  have PG : P G := all (b-a).toNat G a le_rfl hG (by
    have : a + ((b-a).toNat : ℤ) = b := by omega
    rw [this]; exact hG')
  have hF' : tC.IsLE F (a+n) := tC.isLE_of_le F b _ (by omega)
  obtain ⟨x, y⟩ := PG.1 F hF'
  refine ⟨fun f f' h => ?_, y⟩
  have := x (f - f') (by rw [L.map_sub]; exact sub_eq_zero.mpr h)
  exact sub_eq_zero.mp this
