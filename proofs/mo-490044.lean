import OMAStatements.S_mo_490044

namespace OMA.P_mo_490044

open OMA.S_mo_490044

/-! ## Section 1: Basic `castHom` and `castObj1` Lemmas -/

private lemma castObj1_rfl (K : StrictTwoCat) {A B : K.Obj} (f : (K.HomCat A B).Obj) :
    K.castObj1 rfl rfl f = f := rfl

private lemma castObj1_trans (K : StrictTwoCat) {A B A' B' A'' B'' : K.Obj}
    (hA : A = A') (hB : B = B') (hA' : A' = A'') (hB' : B' = B'')
    (f : (K.HomCat A B).Obj) :
    K.castObj1 hA' hB' (K.castObj1 hA hB f) = K.castObj1 (hA.trans hA') (hB.trans hB') f := by
  cases hA; cases hB; cases hA'; cases hB'; rfl

private lemma castObj1_comp1 (K : StrictTwoCat) {A B C A' B' C' : K.Obj}
    (hA : A = A') (hB : B = B') (hC : C = C')
    (g : (K.HomCat B C).Obj) (f : (K.HomCat A B).Obj) :
    K.castObj1 hA hC (K.comp1 g f) = K.comp1 (K.castObj1 hB hC g) (K.castObj1 hA hB f) := by
  cases hA; cases hB; cases hC; rfl

private lemma castObj1_eq_iff (K : StrictTwoCat) {A B A' B' : K.Obj}
    (hA : A = A') (hB : B = B') (f : (K.HomCat A B).Obj) (g : (K.HomCat A' B').Obj) :
    K.castObj1 hA hB f = g ↔ f = K.castObj1 hA.symm hB.symm g := by
  cases hA; cases hB; rfl

private lemma castObj1_inj (K : StrictTwoCat) {A B A' B' : K.Obj}
    (hA : A = A') (hB : B = B') {f g : (K.HomCat A B).Obj}
    (h : K.castObj1 hA hB f = K.castObj1 hA hB g) : f = g := by
  cases hA; cases hB; exact h

private lemma castHom_castHom (C : SmallCat) {X Y X' Y' X'' Y'' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hX' : X' = X'') (hY' : Y' = Y'') (f : C.Hom X Y) :
    C.castHom hX' hY' (C.castHom hX hY f) = C.castHom (hX.trans hX') (hY.trans hY') f := by
  cases hX; cases hY; cases hX'; cases hY'; rfl

private lemma castHom_eq_iff (C : SmallCat) {X Y X' Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) (g : C.Hom X' Y') :
    C.castHom hX hY f = g ↔ f = C.castHom hX.symm hY.symm g := by
  cases hX; cases hY; rfl

private lemma map2_castHom {E B : StrictTwoCat} (P : StrictTwoFunctor E B)
    {x y : E.Obj} {f g f' g' : (E.HomCat x y).Obj}
    (hf : f = f') (hg : g = g') (α : (E.HomCat x y).Hom f g) :
    P.map2 ((E.HomCat x y).castHom hf hg α) =
      (B.HomCat (P.obj x) (P.obj y)).castHom
        (congrArg P.map1 hf) (congrArg P.map1 hg) (P.map2 α) := by
  cases hf; cases hg; rfl

private lemma whiskerRight_castHom (K : StrictTwoCat) {A B C : K.Obj}
    {g₁ g₂ g₁' g₂' : (K.HomCat B C).Obj}
    (h₁ : g₁ = g₁') (h₂ : g₂ = g₂') (β : (K.HomCat B C).Hom g₁ g₂)
    (f : (K.HomCat A B).Obj) :
    K.whiskerRight ((K.HomCat B C).castHom h₁ h₂ β) f =
      (K.HomCat A C).castHom
        (congrArg (fun k => K.comp1 k f) h₁) (congrArg (fun k => K.comp1 k f) h₂)
        (K.whiskerRight β f) := by
  cases h₁; cases h₂; rfl

/-! ## Section 2: Vertical Isomorphisms and Preservation of 2-Opcartesianness -/

private lemma vertIso_symm {E B : StrictTwoCat} {P : StrictTwoFunctor E B}
    {x y : E.Obj} {f : (E.HomCat x y).Obj} (hf : IsVerticalIso P f) :
    ∃ (g : (E.HomCat y x).Obj),
      IsVerticalIso P g ∧ E.comp1 g f = E.id1 x ∧ E.comp1 f g = E.id1 y := by
  rcases hf with ⟨h, g, hfp, hgp, hgf, hfg⟩
  exact ⟨g, ⟨h.symm, f, hgp, hfp, hfg, hgf⟩, hgf, hfg⟩

private lemma is2Opcart_comp_vertIso_left {E B : StrictTwoCat} {P : StrictTwoFunctor E B}
    {x y y' : E.Obj} {g : (E.HomCat x y).Obj} {i : (E.HomCat y y').Obj}
    (hg : Is2Opcartesian P g) (hi : IsVerticalIso P i) :
    Is2Opcartesian P (E.comp1 i g) := by
  rcases hi with ⟨hproj, inv, hip, hinvp, hinv_i, hi_inv⟩
  -- Helper that abstracts over the equality `P.obj y = P.obj y'`
  have h1 : Is1Opcartesian P (E.comp1 i g) := by
    intro z h w hw
    have hpi : ∀ {A A' : B.Obj} (hA : A = A')
        (pi : (B.HomCat A A').Obj) (pinv : (B.HomCat A' A).Obj)
        (pg : (B.HomCat (P.obj x) A).Obj) (w' : (B.HomCat A' (P.obj z)).Obj),
        B.castObj1 hA rfl pi = B.id1 A' →
        B.castObj1 hA.symm rfl pinv = B.id1 A →
        B.comp1 w' (B.comp1 pi pg) = B.comp1 (B.comp1 w' pi) pg ∧
        B.comp1 (B.comp1 w' pi) pinv = w' ∧
        ∀ (k' : (B.HomCat A (P.obj z)).Obj), B.comp1 (B.comp1 k' pinv) pi = k' := by
      intro A A' hA pi pinv pg w' hpi' hpinv'
      cases hA
      dsimp only [StrictTwoCat.castObj1] at hpi' hpinv'
      rw [hpi', hpinv']
      refine ⟨(B.comp1_assoc w' (B.id1 A) pg).symm, ?_, ?_⟩
      · rw [B.comp1_id1, B.comp1_id1]
      · intro k'; rw [B.comp1_id1, B.comp1_id1]
    rcases hpi hproj (P.map1 i) (P.map1 inv) (P.map1 g) w hip hinvp with ⟨hass, hwi, hkw⟩
    have hw' : B.comp1 (B.comp1 w (P.map1 i)) (P.map1 g) = P.map1 h := by
      rw [← hass, ← P.map1_comp1 i g, hw]
    rcases hg.1 z h (B.comp1 w (P.map1 i)) hw' with ⟨k', ⟨hk'p, hk'c⟩, hk'uniq⟩
    refine ⟨E.comp1 k' inv, ⟨?_, ?_⟩, ?_⟩
    · rw [P.map1_comp1, hk'p, hwi]
    · rw [← E.comp1_assoc, E.comp1_assoc k' inv i, hinv_i, E.comp1_id1, hk'c]
    · intro k ⟨hkp, hkc⟩
      have hki : E.comp1 k i = k' := by
        apply hk'uniq
        refine ⟨?_, ?_⟩
        · rw [P.map1_comp1, hkp]
        · rw [E.comp1_assoc, hkc]
      calc k = E.comp1 k (E.id1 y') := (E.comp1_id1 k).symm
        _ = E.comp1 k (E.comp1 i inv) := by rw [hi_inv]
        _ = E.comp1 (E.comp1 k i) inv := (E.comp1_assoc k i inv).symm
        _ = E.comp1 k' inv := by rw [hki]
  refine ⟨h1, ?_⟩
  intro z k₁ k₂ β γ hβγ
  -- Generalize over `A = P.obj y`, `A' = P.obj y'` to eliminate `hproj`
  have h2cell :
      ∀ {A A' : B.Obj} (hA : A = A')
        (pi : (B.HomCat A A').Obj) (pinv : (B.HomCat A' A).Obj)
        (pk₁ pk₂ : (B.HomCat A' (P.obj z)).Obj)
        (pg : (B.HomCat (P.obj x) A).Obj)
        (γ₀ : (B.HomCat A' (P.obj z)).Hom pk₁ pk₂),
        B.castObj1 hA rfl pi = B.id1 A' →
        B.castObj1 hA.symm rfl pinv = B.id1 A →
        ∃ (e₁ : B.comp1 pk₁ pi = B.castObj1 hA.symm rfl pk₁)
          (e₂ : B.comp1 pk₂ pi = B.castObj1 hA.symm rfl pk₂),
          True := by
    intro A A' hA pi pinv pk₁ pk₂ pg γ₀ hpi' _
    cases hA
    dsimp only [StrictTwoCat.castObj1] at hpi' ⊢
    rw [hpi']
    exact ⟨B.comp1_id1 pk₁, B.comp1_id1 pk₂, trivial⟩
  -- Directly construct the 2-cell lifting using `inv`
  let β' : (E.HomCat x z).Hom (E.comp1 (E.comp1 k₁ i) g) (E.comp1 (E.comp1 k₂ i) g) :=
    (E.HomCat x z).castHom (E.comp1_assoc k₁ i g).symm (E.comp1_assoc k₂ i g).symm β
  have hpi_comp : ∀ (k : (E.HomCat y' z).Obj),
      B.comp1 (P.map1 k) (P.map1 i) = B.castObj1 hproj.symm rfl (P.map1 k) := by
    intro k
    have haux : ∀ {A A' : B.Obj} (hA : A = A')
        (pi : (B.HomCat A A').Obj) (pk : (B.HomCat A' (P.obj z)).Obj),
        B.castObj1 hA rfl pi = B.id1 A' →
        B.comp1 pk pi = B.castObj1 hA.symm rfl pk := by
      intro A A' hA pi pk hpi'; cases hA; dsimp only [StrictTwoCat.castObj1] at hpi' ⊢; rw [hpi', B.comp1_id1]
    exact haux hproj (P.map1 i) (P.map1 k) hip
  have hki₁ : P.map1 (E.comp1 k₁ i) = B.castObj1 hproj.symm rfl (P.map1 k₁) :=
    (P.map1_comp1 k₁ i).trans (hpi_comp k₁)
  have hki₂ : P.map1 (E.comp1 k₂ i) = B.castObj1 hproj.symm rfl (P.map1 k₂) :=
    (P.map1_comp1 k₂ i).trans (hpi_comp k₂)
  -- Transport `γ` into `B.HomCat (P.obj y) (P.obj z)` via `B.whiskerRight γ (P.map1 i)`
  let γ' : (B.HomCat (P.obj y) (P.obj z)).Hom (P.map1 (E.comp1 k₁ i)) (P.map1 (E.comp1 k₂ i)) :=
    (B.HomCat (P.obj y) (P.obj z)).castHom (P.map1_comp1 k₁ i).symm (P.map1_comp1 k₂ i).symm
      (B.whiskerRight γ (P.map1 i))
  have hβ'γ' :
      (B.HomCat (P.obj x) (P.obj z)).castHom (P.map1_comp1 (E.comp1 k₁ i) g)
        (P.map1_comp1 (E.comp1 k₂ i) g) (P.map2 β') =
      B.whiskerRight γ' (P.map1 g) := by
    dsimp only [β', γ']
    rw [map2_castHom, castHom_castHom, whiskerRight_castHom]
    have h3 := B.whiskerRight_comp1 γ (P.map1 i) (P.map1 g)
    have h4 : (B.HomCat (P.obj x) (P.obj z)).castHom
        (P.map1_comp1 k₁ (E.comp1 i g)) (P.map1_comp1 k₂ (E.comp1 i g)) (P.map2 β) =
        B.whiskerRight γ (P.map1 (E.comp1 i g)) := hβγ
    have h5 := P.map1_comp1 i g
    have haux : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : (B.HomCat (P.obj x) (P.obj z)).Obj}
        {ig : (B.HomCat (P.obj x) (P.obj y')).Obj}
        (hig : ig = B.comp1 (P.map1 i) (P.map1 g))
        (h_ab₁ : a₁ = b₁) (h_ab₂ : a₂ = b₂)
        (h_ac₁ : a₁ = c₁) (h_ac₂ : a₂ = c₂)
        (h_bd₁ : b₁ = d₁) (h_bd₂ : b₂ = d₂)
        (h_cd₁ : c₁ = d₁) (h_cd₂ : c₂ = d₂)
        (p : (B.HomCat (P.obj x) (P.obj z)).Hom a₁ a₂)
        (q : (B.HomCat (P.obj x) (P.obj z)).Hom b₁ b₂)
        (r : (B.HomCat (P.obj x) (P.obj z)).Hom c₁ c₂),
        (B.HomCat (P.obj x) (P.obj z)).castHom h_ac₁ h_ac₂ p = r →
        (B.HomCat (P.obj x) (P.obj z)).castHom h_bd₁ h_bd₂ q =
          (B.HomCat (P.obj x) (P.obj z)).castHom h_cd₁ h_cd₂ r →
        (B.HomCat (P.obj x) (P.obj z)).castHom h_ab₁ h_ab₂ p = q := by
      intro _ _ _ _ _ _ _ _ _ hig h_ab₁ h_ab₂ h_ac₁ h_ac₂ h_bd₁ h_bd₂ h_cd₁ h_cd₂ p q r hp hq
      cases hig; cases h_ab₁; cases h_ab₂; cases h_ac₁; cases h_ac₂; cases h_bd₁; cases h_bd₂
      dsimp only [SmallCat.castHom] at hp hq ⊢
      rw [hq, hp]
    refine haux h5 _ _ (P.map1_comp1 k₁ (E.comp1 i g)) (P.map1_comp1 k₂ (E.comp1 i g))
      ((congrArg (fun k => B.comp1 k (P.map1 g)) (P.map1_comp1 k₁ i)).trans
        (B.comp1_assoc (P.map1 k₁) (P.map1 i) (P.map1 g)))
      ((congrArg (fun k => B.comp1 k (P.map1 g)) (P.map1_comp1 k₂ i)).trans
        (B.comp1_assoc (P.map1 k₂) (P.map1 i) (P.map1 g)))
      (congrArg (fun k => B.comp1 (P.map1 k₁) k) h5)
      (congrArg (fun k => B.comp1 (P.map1 k₂) k) h5)
      (P.map2 β) _ (B.whiskerRight γ (P.map1 (E.comp1 i g))) h4 ?_
    rw [castHom_castHom]
    have h3' : ∀ {ig : (B.HomCat (P.obj x) (P.obj y')).Obj}
        (hig : ig = B.comp1 (P.map1 i) (P.map1 g)),
        (B.HomCat (P.obj x) (P.obj z)).castHom (B.comp1_assoc (P.map1 k₁) (P.map1 i) (P.map1 g))
          (B.comp1_assoc (P.map1 k₂) (P.map1 i) (P.map1 g))
          (B.whiskerRight (B.whiskerRight γ (P.map1 i)) (P.map1 g)) =
        (B.HomCat (P.obj x) (P.obj z)).castHom
          (congrArg (fun k => B.comp1 (P.map1 k₁) k) hig)
          (congrArg (fun k => B.comp1 (P.map1 k₂) k) hig)
          (B.whiskerRight γ ig) := by
      intro ig hig; cases hig; exact h3
    exact h3' h5
  rcases hg.2 z (E.comp1 k₁ i) (E.comp1 k₂ i) β' γ' hβ'γ' with ⟨α', ⟨hα'p, hα'w⟩, hα'uniq⟩
  have hki_inv₁ : E.comp1 (E.comp1 k₁ i) inv = k₁ := by
    rw [E.comp1_assoc, hi_inv, E.comp1_id1]
  have hki_inv₂ : E.comp1 (E.comp1 k₂ i) inv = k₂ := by
    rw [E.comp1_assoc, hi_inv, E.comp1_id1]
  let α : (E.HomCat y' z).Hom k₁ k₂ :=
    (E.HomCat y' z).castHom hki_inv₁ hki_inv₂ (E.whiskerRight α' inv)
  have hα_p : P.map2 α = γ := by
    dsimp only [α]
    rw [map2_castHom]
    have hw := P.map2_whiskerRight α' inv
    rw [hα'p] at hw
    dsimp only [γ'] at hw
    rw [whiskerRight_castHom] at hw
    have hcomp := B.whiskerRight_comp1 γ (P.map1 i) (P.map1 inv)
    have hinv_id : B.comp1 (P.map1 i) (P.map1 inv) = B.id1 (P.obj y') := by
      rw [← P.map1_comp1, hi_inv, P.map1_id1]
    have haux : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : (B.HomCat (P.obj y') (P.obj z)).Obj}
        {id' : (B.HomCat (P.obj y') (P.obj y')).Obj}
        (hid' : id' = B.id1 (P.obj y'))
        (h_ab₁ : a₁ = b₁) (h_ab₂ : a₂ = b₂)
        (h_bc₁ : b₁ = c₁) (h_bc₂ : b₂ = c₂)
        (h_ad₁ : a₁ = P.map1 k₁) (h_ad₂ : a₂ = P.map1 k₂)
        (h_cd₁ : c₁ = P.map1 k₁) (h_cd₂ : c₂ = P.map1 k₂)
        (p : (B.HomCat (P.obj y') (P.obj z)).Hom a₁ a₂)
        (q : (B.HomCat (P.obj y') (P.obj z)).Hom c₁ c₂),
        (B.HomCat (P.obj y') (P.obj z)).castHom h_ab₁ h_ab₂ p =
          (B.HomCat (P.obj y') (P.obj z)).castHom h_bc₁.symm h_bc₂.symm q →
        (B.HomCat (P.obj y') (P.obj z)).castHom h_cd₁ h_cd₂ q = γ →
        (B.HomCat (P.obj y') (P.obj z)).castHom h_ad₁ h_ad₂ p = γ := by
      intro _ _ _ _ _ _ _ hid' h_ab₁ h_ab₂ h_bc₁ h_bc₂ h_ad₁ h_ad₂ h_cd₁ h_cd₂ p q hp hq
      cases hid'; cases h_ab₁; cases h_ab₂; cases h_bc₁; cases h_bc₂; cases h_ad₁; cases h_ad₂
      dsimp only [SmallCat.castHom] at hp hq ⊢
      rw [hp, hq]
    refine haux hinv_id (P.map1_comp1 (E.comp1 k₁ i) inv) (P.map1_comp1 (E.comp1 k₂ i) inv)
      (congrArg (fun k => B.comp1 k (P.map1 inv)) (P.map1_comp1 k₁ i))
      (congrArg (fun k => B.comp1 k (P.map1 inv)) (P.map1_comp1 k₂ i))
      (congrArg P.map1 hki_inv₁) (congrArg P.map1 hki_inv₂)
      ((B.comp1_assoc (P.map1 k₁) (P.map1 i) (P.map1 inv)).trans
        ((congrArg (fun k => B.comp1 (P.map1 k₁) k) hinv_id).trans (B.comp1_id1 (P.map1 k₁))))
      ((B.comp1_assoc (P.map1 k₂) (P.map1 i) (P.map1 inv)).trans
        ((congrArg (fun k => B.comp1 (P.map1 k₂) k) hinv_id).trans (B.comp1_id1 (P.map1 k₂))))
      (P.map2 (E.whiskerRight α' inv)) (B.whiskerRight (B.whiskerRight γ (P.map1 i)) (P.map1 inv))
      hw ?_
    have hrid : ∀ {id' : (B.HomCat (P.obj y') (P.obj y')).Obj} (hid' : id' = B.id1 (P.obj y')),
        (B.HomCat (P.obj y') (P.obj z)).castHom
          ((congrArg (fun k => B.comp1 (P.map1 k₁) k) hid').trans (B.comp1_id1 (P.map1 k₁)))
          ((congrArg (fun k => B.comp1 (P.map1 k₂) k) hid').trans (B.comp1_id1 (P.map1 k₂)))
          (B.whiskerRight γ id') = γ := by
      intro id' hid'; cases hid'; exact B.whiskerRight_id1 γ
    rw [← castHom_castHom (B.HomCat (P.obj y') (P.obj z))
      (B.comp1_assoc (P.map1 k₁) (P.map1 i) (P.map1 inv))
      (B.comp1_assoc (P.map1 k₂) (P.map1 i) (P.map1 inv))]
    rw [hcomp]
    exact hrid hinv_id
  have hα_w : E.whiskerRight α (E.comp1 i g) = β := by
    dsimp only [α]
    rw [whiskerRight_castHom]
    have hcomp := E.whiskerRight_comp1 α' inv (E.comp1 i g)
    have hinv_ig : E.comp1 inv (E.comp1 i g) = g := by
      rw [← E.comp1_assoc, hinv_i, E.id1_comp1]
    have hstep : ∀ {g' : (E.HomCat x y).Obj} (hg' : g' = g),
        (E.HomCat x z).castHom
          ((congrArg (fun k => E.comp1 (E.comp1 k₁ i) k) hg').trans (E.comp1_assoc k₁ i g))
          ((congrArg (fun k => E.comp1 (E.comp1 k₂ i) k) hg').trans (E.comp1_assoc k₂ i g))
          (E.whiskerRight α' g') = β := by
      intro g' hg'; cases hg'
      rw [hα'w]
      dsimp only [β']
      rw [castHom_castHom]
      rfl
    have h1' := hstep hinv_ig
    rw [← hcomp, castHom_castHom] at h1'
    exact h1'
  refine ⟨α, ⟨hα_p, hα_w⟩, ?_⟩
  intro α₁ ⟨hα₁p, hα₁w⟩
  have hα₁_i : E.whiskerRight α₁ i = α' := by
    apply hα'uniq
    refine ⟨?_, ?_⟩
    · have hw := P.map2_whiskerRight α₁ i
      rw [hα₁p] at hw
      exact (castHom_eq_iff (B.HomCat (P.obj y) (P.obj z))
        (P.map1_comp1 k₁ i) (P.map1_comp1 k₂ i) _ _).mp hw
    · have hc := E.whiskerRight_comp1 α₁ i g
      rw [hα₁w] at hc
      exact (castHom_eq_iff (E.HomCat x z) (E.comp1_assoc k₁ i g) (E.comp1_assoc k₂ i g) _ _).mp hc
  dsimp only [α]
  rw [← hα₁_i]
  have hc := E.whiskerRight_comp1 α₁ i inv
  have hrid : ∀ {id' : (E.HomCat y' y').Obj} (hid' : id' = E.id1 y'),
      (E.HomCat y' z).castHom
        ((congrArg (fun k => E.comp1 k₁ k) hid').trans (E.comp1_id1 k₁))
        ((congrArg (fun k => E.comp1 k₂ k) hid').trans (E.comp1_id1 k₂))
        (E.whiskerRight α₁ id') = α₁ := by
    intro id' hid'; cases hid'; exact E.whiskerRight_id1 α₁
  have hfinal := hrid hi_inv
  rw [← hc, castHom_castHom] at hfinal
  exact hfinal.symm

private lemma is2Opcart_comp_vertIso_right {E B : StrictTwoCat} {P : StrictTwoFunctor E B}
    {x' x y : E.Obj} {g : (E.HomCat x y).Obj} {a : (E.HomCat x' x).Obj}
    (hg : Is2Opcartesian P g) (ha : IsVerticalIso P a) :
    Is2Opcartesian P (E.comp1 g a) := by
  rcases ha with ⟨hproj, inv, hap, hinvp, hinv_a, ha_inv⟩
  have h1 : Is1Opcartesian P (E.comp1 g a) := by
    intro z h w hw
    have hw' : B.comp1 w (P.map1 g) = P.map1 (E.comp1 h inv) := by
      have haux : ∀ {A' A : B.Obj} (hA : A' = A)
          (pa : (B.HomCat A' A).Obj) (pinv : (B.HomCat A A').Obj)
          (pg : (B.HomCat A (P.obj y)).Obj) (ph : (B.HomCat A' (P.obj z)).Obj),
          B.castObj1 hA rfl pa = B.id1 A →
          B.castObj1 hA.symm rfl pinv = B.id1 A' →
          B.comp1 w (B.comp1 pg pa) = ph →
          B.comp1 w pg = B.comp1 ph pinv := by
        intro A' A hA pa pinv pg ph hpa' hpinv' hweq
        cases hA
        dsimp only [StrictTwoCat.castObj1] at hpa' hpinv'
        rw [hpa', B.comp1_id1] at hweq
        rw [hpinv', hweq, B.comp1_id1]
      rw [P.map1_comp1 h inv]
      exact haux hproj (P.map1 a) (P.map1 inv) (P.map1 g) (P.map1 h) hap hinvp
        (by rw [← P.map1_comp1 g a]; exact hw)
    rcases hg.1 z (E.comp1 h inv) w hw' with ⟨k, ⟨hkp, hkc⟩, hkuniq⟩
    refine ⟨k, ⟨hkp, ?_⟩, ?_⟩
    · calc E.comp1 k (E.comp1 g a) = E.comp1 (E.comp1 k g) a := (E.comp1_assoc k g a).symm
        _ = E.comp1 (E.comp1 h inv) a := by rw [hkc]
        _ = E.comp1 h (E.comp1 inv a) := E.comp1_assoc h inv a
        _ = E.comp1 h (E.id1 x') := by rw [hinv_a]
        _ = h := E.comp1_id1 h
    · intro k' ⟨hk'p, hk'c⟩
      apply hkuniq
      refine ⟨hk'p, ?_⟩
      calc E.comp1 k' g = E.comp1 (E.comp1 k' g) (E.id1 x) := (E.comp1_id1 _).symm
        _ = E.comp1 (E.comp1 k' g) (E.comp1 a inv) := by rw [ha_inv]
        _ = E.comp1 (E.comp1 k' (E.comp1 g a)) inv := by rw [← E.comp1_assoc, E.comp1_assoc k' g a]
        _ = E.comp1 h inv := by rw [hk'c]
  refine ⟨h1, ?_⟩
  intro z k₁ k₂ β γ hβγ
  have hkga_inv₁ : E.comp1 (E.comp1 k₁ (E.comp1 g a)) inv = E.comp1 k₁ g := by
    rw [E.comp1_assoc, E.comp1_assoc, ha_inv, E.comp1_id1]
  have hkga_inv₂ : E.comp1 (E.comp1 k₂ (E.comp1 g a)) inv = E.comp1 k₂ g := by
    rw [E.comp1_assoc, E.comp1_assoc, ha_inv, E.comp1_id1]
  let β' : (E.HomCat x z).Hom (E.comp1 k₁ g) (E.comp1 k₂ g) :=
    (E.HomCat x z).castHom hkga_inv₁ hkga_inv₂ (E.whiskerRight β inv)
  have hβ'γ :
      (B.HomCat (P.obj x) (P.obj z)).castHom (P.map1_comp1 k₁ g) (P.map1_comp1 k₂ g) (P.map2 β') =
      B.whiskerRight γ (P.map1 g) := by
    dsimp only [β']
    rw [map2_castHom]
    have hw := P.map2_whiskerRight β inv
    have hcomp := B.whiskerRight_comp1 γ (P.map1 (E.comp1 g a)) (P.map1 inv)
    have hga_inv : B.comp1 (P.map1 (E.comp1 g a)) (P.map1 inv) = P.map1 g := by
      rw [← P.map1_comp1, E.comp1_assoc, ha_inv, E.comp1_id1]
    have hstep : ∀ {g' : (B.HomCat (P.obj x) (P.obj y)).Obj} (hg' : g' = P.map1 g),
        (B.HomCat (P.obj x) (P.obj z)).castHom
          (congrArg (fun k => B.comp1 (P.map1 k₁) k) hg')
          (congrArg (fun k => B.comp1 (P.map1 k₂) k) hg')
          (B.whiskerRight γ g') = B.whiskerRight γ (P.map1 g) := by
      intro g' hg'; cases hg'; rfl
    have haux : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : (B.HomCat (P.obj x) (P.obj z)).Obj}
        (h_ab₁ : a₁ = b₁) (h_ab₂ : a₂ = b₂)
        (h_bc₁ : b₁ = c₁) (h_bc₂ : b₂ = c₂)
        (h_ad₁ : a₁ = B.comp1 (P.map1 k₁) (P.map1 g)) (h_ad₂ : a₂ = B.comp1 (P.map1 k₂) (P.map1 g))
        (h_cd₁ : c₁ = B.comp1 (P.map1 k₁) (P.map1 g)) (h_cd₂ : c₂ = B.comp1 (P.map1 k₂) (P.map1 g))
        (p : (B.HomCat (P.obj x) (P.obj z)).Hom a₁ a₂)
        (q : (B.HomCat (P.obj x) (P.obj z)).Hom c₁ c₂),
        (B.HomCat (P.obj x) (P.obj z)).castHom h_ab₁ h_ab₂ p =
          (B.HomCat (P.obj x) (P.obj z)).castHom h_bc₁.symm h_bc₂.symm q →
        (B.HomCat (P.obj x) (P.obj z)).castHom h_cd₁ h_cd₂ q = B.whiskerRight γ (P.map1 g) →
        (B.HomCat (P.obj x) (P.obj z)).castHom h_ad₁ h_ad₂ p = B.whiskerRight γ (P.map1 g) := by
      intro _ _ _ _ _ _ h_ab₁ h_ab₂ h_bc₁ h_bc₂ h_ad₁ h_ad₂ h_cd₁ h_cd₂ p q hp hq
      cases h_ab₁; cases h_ab₂; cases h_bc₁; cases h_bc₂; cases h_ad₁; cases h_ad₂
      dsimp only [SmallCat.castHom] at hp hq ⊢
      rw [hp, hq]
    have hw' : (B.HomCat (P.obj x) (P.obj z)).castHom
        (P.map1_comp1 (E.comp1 k₁ (E.comp1 g a)) inv)
        (P.map1_comp1 (E.comp1 k₂ (E.comp1 g a)) inv)
        (P.map2 (E.whiskerRight β inv)) =
        (B.HomCat (P.obj x) (P.obj z)).castHom
        (congrArg (fun k => B.comp1 k (P.map1 inv)) (P.map1_comp1 k₁ (E.comp1 g a))).symm
        (congrArg (fun k => B.comp1 k (P.map1 inv)) (P.map1_comp1 k₂ (E.comp1 g a))).symm
        (B.whiskerRight (B.whiskerRight γ (P.map1 (E.comp1 g a))) (P.map1 inv)) := by
      rw [hw, ← hβγ, whiskerRight_castHom]
      rw [castHom_castHom]
      rfl
    rw [castHom_castHom]
    refine haux (P.map1_comp1 (E.comp1 k₁ (E.comp1 g a)) inv)
      (P.map1_comp1 (E.comp1 k₂ (E.comp1 g a)) inv)
      (congrArg (fun k => B.comp1 k (P.map1 inv)) (P.map1_comp1 k₁ (E.comp1 g a)))
      (congrArg (fun k => B.comp1 k (P.map1 inv)) (P.map1_comp1 k₂ (E.comp1 g a)))
      ((congrArg P.map1 hkga_inv₁).trans (P.map1_comp1 k₁ g))
      ((congrArg P.map1 hkga_inv₂).trans (P.map1_comp1 k₂ g))
      ((B.comp1_assoc (P.map1 k₁) (P.map1 (E.comp1 g a)) (P.map1 inv)).trans
        (congrArg (fun k => B.comp1 (P.map1 k₁) k) hga_inv))
      ((B.comp1_assoc (P.map1 k₂) (P.map1 (E.comp1 g a)) (P.map1 inv)).trans
        (congrArg (fun k => B.comp1 (P.map1 k₂) k) hga_inv))
      _ _ hw' ?_
    rw [← castHom_castHom (B.HomCat (P.obj x) (P.obj z))
      (B.comp1_assoc (P.map1 k₁) (P.map1 (E.comp1 g a)) (P.map1 inv))
      (B.comp1_assoc (P.map1 k₂) (P.map1 (E.comp1 g a)) (P.map1 inv))]
    rw [hcomp]
    exact hstep hga_inv
  rcases hg.2 z k₁ k₂ β' γ hβ'γ with ⟨α, ⟨hαp, hαw⟩, hαuniq⟩
  refine ⟨α, ⟨hαp, ?_⟩, ?_⟩
  · have hc := E.whiskerRight_comp1 α g a
    rw [hαw] at hc
    dsimp only [β'] at hc
    rw [whiskerRight_castHom, castHom_castHom] at hc
    have hc2 := E.whiskerRight_comp1 β inv a
    have hrid : ∀ {id' : (E.HomCat x' x').Obj} (hid' : id' = E.id1 x'),
        (E.HomCat x' z).castHom
          ((congrArg (fun k => E.comp1 (E.comp1 k₁ (E.comp1 g a)) k) hid').trans (E.comp1_id1 _))
          ((congrArg (fun k => E.comp1 (E.comp1 k₂ (E.comp1 g a)) k) hid').trans (E.comp1_id1 _))
          (E.whiskerRight β id') = β := by
      intro id' hid'; cases hid'; exact E.whiskerRight_id1 β
    have hfin := hrid hinv_a
    rw [← hc2, castHom_castHom] at hfin
    rw [← hc, hfin]
  · intro α₁ ⟨hα₁p, hα₁w⟩
    apply hαuniq
    refine ⟨hα₁p, ?_⟩
    dsimp only [β']
    rw [← hα₁w]
    have hc := E.whiskerRight_comp1 α₁ (E.comp1 g a) inv
    have hstep : ∀ {g' : (E.HomCat x y).Obj} (hg' : g' = g),
        (E.HomCat x z).castHom
          (congrArg (fun k => E.comp1 k₁ k) hg')
          (congrArg (fun k => E.comp1 k₂ k) hg')
          (E.whiskerRight α₁ g') = E.whiskerRight α₁ g := by
      intro g' hg'; cases hg'; rfl
    have hga_inv_E : E.comp1 (E.comp1 g a) inv = g := by
      rw [E.comp1_assoc, ha_inv, E.comp1_id1]
    have hfin := hstep hga_inv_E
    rw [← hc, castHom_castHom] at hfin
    exact hfin.symm

/-! ## Section 3: Uniqueness of 1-Cartesian / 1-Opcartesian Lifts up to Vertical Iso -/

private lemma vertIso_of_two_1opcart {E B : StrictTwoCat} {P : StrictTwoFunctor E B}
    {x y₁ y₂ : E.Obj} {g₁ : (E.HomCat x y₁).Obj} {g₂ : (E.HomCat x y₂).Obj}
    (hg₁ : Is1Opcartesian P g₁) (hg₂ : Is1Opcartesian P g₂)
    (hproj : P.obj y₁ = P.obj y₂)
    (hgp : B.castObj1 rfl hproj (P.map1 g₁) = P.map1 g₂)
    (m : (E.HomCat y₁ y₂).Obj)
    (hmp : B.castObj1 hproj rfl (P.map1 m) = B.id1 (P.obj y₂))
    (hmc : E.comp1 m g₁ = g₂) :
    IsVerticalIso P m := by
  have hw2 : B.comp1 (B.castObj1 hproj rfl (B.id1 (P.obj y₁))) (P.map1 g₂) = P.map1 g₁ := by
    have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂)
        (pg₁ : (B.HomCat (P.obj x) A₁).Obj) (pg₂ : (B.HomCat (P.obj x) A₂).Obj),
        B.castObj1 rfl hA pg₁ = pg₂ →
        B.comp1 (B.castObj1 hA rfl (B.id1 A₁)) pg₂ = pg₁ := by
      intro A₁ A₂ hA pg₁ pg₂ heq; cases hA; cases heq; exact B.id1_comp1 pg₁
    exact haux hproj (P.map1 g₁) (P.map1 g₂) hgp
  rcases hg₂ y₁ g₁ (B.castObj1 hproj rfl (B.id1 (P.obj y₁))) hw2 with ⟨n, ⟨hnp, hnc⟩, _⟩
  have hnp' : B.castObj1 hproj.symm rfl (P.map1 n) = B.id1 (P.obj y₁) := by
    rw [hnp, castObj1_trans]; rfl
  have hnm : E.comp1 n m = E.id1 y₁ := by
    rcases hg₁ y₁ g₁ (B.id1 (P.obj y₁)) (B.id1_comp1 (P.map1 g₁)) with ⟨_, _, h1⟩
    have h_nm_p : P.map1 (E.comp1 n m) = B.id1 (P.obj y₁) := by
      rw [P.map1_comp1]
      have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂)
          (pm : (B.HomCat A₁ A₂).Obj) (pn : (B.HomCat A₂ A₁).Obj),
          B.castObj1 hA rfl pm = B.id1 A₂ →
          B.castObj1 hA.symm rfl pn = B.id1 A₁ →
          B.comp1 pn pm = B.id1 A₁ := by
        intro A₁ A₂ hA pm pn h1' h2'; cases hA; dsimp only [StrictTwoCat.castObj1] at h1' h2'
        rw [h1', h2', B.id1_comp1]
      exact haux hproj (P.map1 m) (P.map1 n) hmp hnp'
    have h_nm_c : E.comp1 (E.comp1 n m) g₁ = g₁ := by
      rw [E.comp1_assoc, hmc, hnc]
    have hid_p : P.map1 (E.id1 y₁) = B.id1 (P.obj y₁) := P.map1_id1 y₁
    have hid_c : E.comp1 (E.id1 y₁) g₁ = g₁ := E.id1_comp1 g₁
    exact (h1 (E.comp1 n m) ⟨h_nm_p, h_nm_c⟩).trans (h1 (E.id1 y₁) ⟨hid_p, hid_c⟩).symm
  have hmn : E.comp1 m n = E.id1 y₂ := by
    rcases hg₂ y₂ g₂ (B.id1 (P.obj y₂)) (B.id1_comp1 (P.map1 g₂)) with ⟨_, _, h2⟩
    have h_mn_p : P.map1 (E.comp1 m n) = B.id1 (P.obj y₂) := by
      rw [P.map1_comp1]
      have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂)
          (pm : (B.HomCat A₁ A₂).Obj) (pn : (B.HomCat A₂ A₁).Obj),
          B.castObj1 hA rfl pm = B.id1 A₂ →
          B.castObj1 hA.symm rfl pn = B.id1 A₁ →
          B.comp1 pm pn = B.id1 A₂ := by
        intro A₁ A₂ hA pm pn h1' h2'; cases hA; dsimp only [StrictTwoCat.castObj1] at h1' h2'
        rw [h1', h2', B.id1_comp1]
      exact haux hproj (P.map1 m) (P.map1 n) hmp hnp'
    have h_mn_c : E.comp1 (E.comp1 m n) g₂ = g₂ := by
      rw [E.comp1_assoc, hnc, hmc]
    exact (h2 (E.comp1 m n) ⟨h_mn_p, h_mn_c⟩).trans
      (h2 (E.id1 y₂) ⟨P.map1_id1 y₂, E.id1_comp1 g₂⟩).symm
  exact ⟨hproj, n, hmp, hnp', hnm, hmn⟩

private lemma exists_vertIso_of_two_1opcart {E B : StrictTwoCat} {P : StrictTwoFunctor E B}
    {x y₁ y₂ : E.Obj} {g₁ : (E.HomCat x y₁).Obj} {g₂ : (E.HomCat x y₂).Obj}
    (hg₁ : Is1Opcartesian P g₁) (hg₂ : Is1Opcartesian P g₂)
    (hproj : P.obj y₁ = P.obj y₂)
    (hgp : B.castObj1 rfl hproj (P.map1 g₁) = P.map1 g₂) :
    ∃ (m : (E.HomCat y₁ y₂).Obj),
      IsVerticalIso P m ∧
      B.castObj1 hproj rfl (P.map1 m) = B.id1 (P.obj y₂) ∧
      E.comp1 m g₁ = g₂ := by
  have hw : B.comp1 (B.castObj1 hproj.symm rfl (B.id1 (P.obj y₂))) (P.map1 g₁) = P.map1 g₂ := by
    have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂)
        (pg₁ : (B.HomCat (P.obj x) A₁).Obj) (pg₂ : (B.HomCat (P.obj x) A₂).Obj),
        B.castObj1 rfl hA pg₁ = pg₂ →
        B.comp1 (B.castObj1 hA.symm rfl (B.id1 A₂)) pg₁ = pg₂ := by
      intro A₁ A₂ hA pg₁ pg₂ heq; cases hA; cases heq; exact B.id1_comp1 pg₁
    exact haux hproj (P.map1 g₁) (P.map1 g₂) hgp
  rcases hg₁ y₂ g₂ (B.castObj1 hproj.symm rfl (B.id1 (P.obj y₂))) hw with ⟨m, ⟨hmp, hmc⟩, _⟩
  have hmp' : B.castObj1 hproj rfl (P.map1 m) = B.id1 (P.obj y₂) := by
    rw [hmp, castObj1_trans]; rfl
  exact ⟨m, vertIso_of_two_1opcart hg₁ hg₂ hproj hgp m hmp' hmc, hmp', hmc⟩

private lemma exists_vertIso_of_two_1cart {E B : StrictTwoCat} {P : StrictTwoFunctor E B}
    {x₁ x₂ y : E.Obj} {f₁ : (E.HomCat x₁ y).Obj} {f₂ : (E.HomCat x₂ y).Obj}
    (hf₁ : Is1Cartesian P f₁) (hf₂ : Is1Cartesian P f₂)
    (hproj : P.obj x₁ = P.obj x₂)
    (hfp : B.castObj1 hproj rfl (P.map1 f₁) = P.map1 f₂) :
    ∃ (a : (E.HomCat x₁ x₂).Obj),
      IsVerticalIso P a ∧
      B.castObj1 hproj rfl (P.map1 a) = B.id1 (P.obj x₂) ∧
      E.comp1 f₂ a = f₁ := by
  have hw₁ : B.comp1 (P.map1 f₂) (B.castObj1 hproj.symm rfl (B.id1 (P.obj x₂))) = P.map1 f₁ := by
    have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂)
        (pf₁ : (B.HomCat A₁ (P.obj y)).Obj) (pf₂ : (B.HomCat A₂ (P.obj y)).Obj),
        B.castObj1 hA rfl pf₁ = pf₂ →
        B.comp1 pf₂ (B.castObj1 hA.symm rfl (B.id1 A₂)) = pf₁ := by
      intro A₁ A₂ hA pf₁ pf₂ heq; cases hA; cases heq; exact B.comp1_id1 pf₁
    exact haux hproj (P.map1 f₁) (P.map1 f₂) hfp
  rcases hf₂ x₁ f₁ (B.castObj1 hproj.symm rfl (B.id1 (P.obj x₂))) hw₁ with ⟨a, ⟨hap, hac⟩, _⟩
  have hap' : B.castObj1 hproj rfl (P.map1 a) = B.id1 (P.obj x₂) := by
    rw [hap, castObj1_trans]; rfl
  have hw₂ : B.comp1 (P.map1 f₁) (B.castObj1 hproj rfl (B.id1 (P.obj x₁))) = P.map1 f₂ := by
    have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂)
        (pf₁ : (B.HomCat A₁ (P.obj y)).Obj) (pf₂ : (B.HomCat A₂ (P.obj y)).Obj),
        B.castObj1 hA rfl pf₁ = pf₂ →
        B.comp1 pf₁ (B.castObj1 hA rfl (B.id1 A₁)) = pf₂ := by
      intro A₁ A₂ hA pf₁ pf₂ heq; cases hA; cases heq; exact B.comp1_id1 pf₁
    exact haux hproj (P.map1 f₁) (P.map1 f₂) hfp
  rcases hf₁ x₂ f₂ (B.castObj1 hproj rfl (B.id1 (P.obj x₁))) hw₂ with ⟨b, ⟨hbp, hbc⟩, _⟩
  have hbp' : B.castObj1 hproj.symm rfl (P.map1 b) = B.id1 (P.obj x₁) := by
    rw [hbp, castObj1_trans]; rfl
  have hba : E.comp1 b a = E.id1 x₁ := by
    rcases hf₁ x₁ f₁ (B.id1 (P.obj x₁)) (B.comp1_id1 (P.map1 f₁)) with ⟨_, _, h1⟩
    have h_ba_p : P.map1 (E.comp1 b a) = B.id1 (P.obj x₁) := by
      rw [P.map1_comp1]
      have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂)
          (pa : (B.HomCat A₁ A₂).Obj) (pb : (B.HomCat A₂ A₁).Obj),
          B.castObj1 hA rfl pa = B.id1 A₂ →
          B.castObj1 hA.symm rfl pb = B.id1 A₁ →
          B.comp1 pb pa = B.id1 A₁ := by
        intro A₁ A₂ hA pa pb h1' h2'; cases hA; dsimp only [StrictTwoCat.castObj1] at h1' h2'
        rw [h1', h2', B.id1_comp1]
      exact haux hproj (P.map1 a) (P.map1 b) hap' hbp'
    have h_ba_c : E.comp1 f₁ (E.comp1 b a) = f₁ := by
      rw [← E.comp1_assoc, hbc, hac]
    exact (h1 (E.comp1 b a) ⟨h_ba_p, h_ba_c⟩).trans
      (h1 (E.id1 x₁) ⟨P.map1_id1 x₁, E.comp1_id1 f₁⟩).symm
  have hab : E.comp1 a b = E.id1 x₂ := by
    rcases hf₂ x₂ f₂ (B.id1 (P.obj x₂)) (B.comp1_id1 (P.map1 f₂)) with ⟨_, _, h2⟩
    have h_ab_p : P.map1 (E.comp1 a b) = B.id1 (P.obj x₂) := by
      rw [P.map1_comp1]
      have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂)
          (pa : (B.HomCat A₁ A₂).Obj) (pb : (B.HomCat A₂ A₁).Obj),
          B.castObj1 hA rfl pa = B.id1 A₂ →
          B.castObj1 hA.symm rfl pb = B.id1 A₁ →
          B.comp1 pa pb = B.id1 A₂ := by
        intro A₁ A₂ hA pa pb h1' h2'; cases hA; dsimp only [StrictTwoCat.castObj1] at h1' h2'
        rw [h1', h2', B.id1_comp1]
      exact haux hproj (P.map1 a) (P.map1 b) hap' hbp'
    have h_ab_c : E.comp1 f₂ (E.comp1 a b) = f₂ := by
      rw [← E.comp1_assoc, hac, hbc]
    exact (h2 (E.comp1 a b) ⟨h_ab_p, h_ab_c⟩).trans
      (h2 (E.id1 x₂) ⟨P.map1_id1 x₂, E.comp1_id1 f₂⟩).symm
  exact ⟨a, ⟨hproj, b, hap', hbp', hba, hab⟩, hap', hac⟩

/-! ## Section 4: Part (1) — Three-Way Beck-Chevalley Equivalence -/

private lemma oneLifting_imp_mateIso {E B : StrictTwoCat} {P : StrictTwoFunctor E B}
    (C : ClovenTwoBifibration P) (S : CommSquare B)
    (h1 : Satisfies1LiftingBC P S) : SatisfiesMateIsoBC C S := by
  intro eY hY q' v' eW eZ u' p' eX pX m hmp hmc
  have hW : P.obj eW = S.W := C.cartObj_proj eY q'
  have hZ : P.obj eZ = S.Z := C.opcartObj_proj eY v'
  have hX : P.obj eX = S.X := C.cartObj_proj eZ u'
  have hpX : P.obj pX = S.X := C.opcartObj_proj eW p'
  have hφt_p : B.castObj1 hW hX (P.map1 (E.comp1 m (C.opcartLift eW p'))) = S.p := by
    rw [P.map1_comp1, castObj1_comp1 B hW hpX hX, hmp, B.id1_comp1]
    have h := C.opcartLift_proj eW p'
    dsimp only [p'] at h
    have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂)
        (f : (B.HomCat A₁ S.X).Obj) (g : (B.HomCat A₂ S.X).Obj),
        f = B.castObj1 hA.symm rfl g → B.castObj1 hA rfl f = g := by
      intro _ _ hA f g heq; cases hA; exact heq
    have h' : B.castObj1 hW hpX (P.map1 (C.opcartLift eW p')) =
        B.castObj1 hW rfl (B.castObj1 rfl hpX (P.map1 (C.opcartLift eW p'))) := by
      rw [castObj1_trans]
    rw [h', h]
    exact haux hW _ _ rfl
  have hψt_p : B.castObj1 hW hY (P.map1 (C.cartLift eY q')) = S.q := by
    have h := C.cartLift_proj eY q'
    have h' : B.castObj1 hW hY (P.map1 (C.cartLift eY q')) =
        B.castObj1 rfl hY (B.castObj1 hW rfl (P.map1 (C.cartLift eY q'))) := by
      rw [castObj1_trans]
    rw [h', h]
    dsimp only [q']
    rw [castObj1_trans]; rfl
  have hψ_p : B.castObj1 hX hZ (P.map1 (C.cartLift eZ u')) = S.u := by
    have h := C.cartLift_proj eZ u'
    have h' : B.castObj1 hX hZ (P.map1 (C.cartLift eZ u')) =
        B.castObj1 rfl hZ (B.castObj1 hX rfl (P.map1 (C.cartLift eZ u'))) := by
      rw [castObj1_trans]
    rw [h', h]
    dsimp only [u']
    rw [castObj1_trans]; rfl
  have hφ_p : B.castObj1 hY hZ (P.map1 (C.opcartLift eY v')) = S.v := by
    have h := C.opcartLift_proj eY v'
    have h' : B.castObj1 hY hZ (P.map1 (C.opcartLift eY v')) =
        B.castObj1 hY rfl (B.castObj1 rfl hZ (P.map1 (C.opcartLift eY v'))) := by
      rw [castObj1_trans]
    rw [h', h]
    dsimp only [v']
    rw [castObj1_trans]; rfl
  have hop_comp : Is1Opcartesian P (E.comp1 m (C.opcartLift eW p')) :=
    h1 eW eX eY eZ hW hX hY hZ
      (E.comp1 m (C.opcartLift eW p')) (C.cartLift eY q')
      (C.cartLift eZ u') (C.opcartLift eY v')
      hφt_p hψt_p hψ_p hφ_p hmc
      (C.cartLift_is2Cart eY q') (C.cartLift_is2Cart eZ u') (C.opcartLift_is2Opcart eY v')
  have hproj_eq : P.obj pX = P.obj eX := hpX.trans hX.symm
  have hgp : B.castObj1 rfl hproj_eq (P.map1 (C.opcartLift eW p')) =
      P.map1 (E.comp1 m (C.opcartLift eW p')) := by
    have hη_p : B.castObj1 hW hpX (P.map1 (C.opcartLift eW p')) = S.p := by
      have h := C.opcartLift_proj eW p'
      have h' : B.castObj1 hW hpX (P.map1 (C.opcartLift eW p')) =
          B.castObj1 hW rfl (B.castObj1 rfl hpX (P.map1 (C.opcartLift eW p'))) := by
        rw [castObj1_trans]
      rw [h', h]; dsimp only [p']; rw [castObj1_trans]; rfl
    have h1' := (castObj1_eq_iff B hW hpX _ _).mp hη_p
    have h2' := (castObj1_eq_iff B hW hX _ _).mp hφt_p
    rw [h1', h2', castObj1_trans]
  have hmp' : B.castObj1 hproj_eq rfl (P.map1 m) = B.id1 (P.obj eX) := by
    have h1' := (castObj1_eq_iff B hpX hX _ _).mp hmp
    rw [h1', castObj1_trans]
    have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂),
        B.castObj1 hA.symm hA.symm (B.id1 A₂) = B.id1 A₁ := by
      intro _ _ hA; cases hA; rfl
    exact haux hX
  exact vertIso_of_two_1opcart (C.opcartLift_is2Opcart eW p').1 hop_comp hproj_eq hgp m hmp' rfl

private lemma mateIso_imp_twoLifting {E B : StrictTwoCat} {P : StrictTwoFunctor E B}
    (C : ClovenTwoBifibration P) (S : CommSquare B)
    (hm : SatisfiesMateIsoBC C S) : Satisfies2LiftingBC P S := by
  intro eW eX eY eZ hW hX hY hZ φt ψt ψ φ hφtp hψtp hψp hφp hsq hψt hψ hφ
  -- Step 1: Build the canonical chosen square for `eY`
  let q' : (B.HomCat S.W (P.obj eY)).Obj := B.castObj1 rfl hY.symm S.q
  let v' : (B.HomCat (P.obj eY) S.Z).Obj := B.castObj1 hY.symm rfl S.v
  let eW₀ := C.cartObj eY q'
  let eZ₀ := C.opcartObj eY v'
  let u' : (B.HomCat S.X (P.obj eZ₀)).Obj := B.castObj1 rfl (C.opcartObj_proj eY v').symm S.u
  let p' : (B.HomCat (P.obj eW₀) S.X).Obj := B.castObj1 (C.cartObj_proj eY q').symm rfl S.p
  let eX₀ := C.cartObj eZ₀ u'
  let pX₀ := C.opcartObj eW₀ p'
  have hW₀ : P.obj eW₀ = S.W := C.cartObj_proj eY q'
  have hZ₀ : P.obj eZ₀ = S.Z := C.opcartObj_proj eY v'
  have hX₀ : P.obj eX₀ = S.X := C.cartObj_proj eZ₀ u'
  have hpX₀ : P.obj pX₀ = S.X := C.opcartObj_proj eW₀ p'
  have hψt₀_p : B.castObj1 hW₀ hY (P.map1 (C.cartLift eY q')) = S.q := by
    have h := C.cartLift_proj eY q'
    have h' : B.castObj1 hW₀ hY (P.map1 (C.cartLift eY q')) =
        B.castObj1 rfl hY (B.castObj1 hW₀ rfl (P.map1 (C.cartLift eY q'))) := by rw [castObj1_trans]
    rw [h', h]; dsimp only [q']; rw [castObj1_trans]; rfl
  have hφ₀_p : B.castObj1 hY hZ₀ (P.map1 (C.opcartLift eY v')) = S.v := by
    have h := C.opcartLift_proj eY v'
    have h' : B.castObj1 hY hZ₀ (P.map1 (C.opcartLift eY v')) =
        B.castObj1 hY rfl (B.castObj1 rfl hZ₀ (P.map1 (C.opcartLift eY v'))) := by rw [castObj1_trans]
    rw [h', h]; dsimp only [v']; rw [castObj1_trans]; rfl
  have hψ₀_p : B.castObj1 hX₀ hZ₀ (P.map1 (C.cartLift eZ₀ u')) = S.u := by
    have h := C.cartLift_proj eZ₀ u'
    have h' : B.castObj1 hX₀ hZ₀ (P.map1 (C.cartLift eZ₀ u')) =
        B.castObj1 rfl hZ₀ (B.castObj1 hX₀ rfl (P.map1 (C.cartLift eZ₀ u'))) := by rw [castObj1_trans]
    rw [h', h]; dsimp only [u']; rw [castObj1_trans]; rfl
  have hη₀_p : B.castObj1 hW₀ hpX₀ (P.map1 (C.opcartLift eW₀ p')) = S.p := by
    have h := C.opcartLift_proj eW₀ p'
    have h' : B.castObj1 hW₀ hpX₀ (P.map1 (C.opcartLift eW₀ p')) =
        B.castObj1 hW₀ rfl (B.castObj1 rfl hpX₀ (P.map1 (C.opcartLift eW₀ p'))) := by rw [castObj1_trans]
    rw [h', h]; dsimp only [p']; rw [castObj1_trans]; rfl
  -- Step 2: Obtain the canonical `φt₀ : eW₀ -> eX₀` and mate `m : pX₀ -> eX₀`
  let p_W₀X₀ : (B.HomCat (P.obj eW₀) (P.obj eX₀)).Obj := B.castObj1 hW₀.symm hX₀.symm S.p
  have hw_φt₀ : B.comp1 (P.map1 (C.cartLift eZ₀ u')) p_W₀X₀ =
      P.map1 (E.comp1 (C.opcartLift eY v') (C.cartLift eY q')) := by
    rw [P.map1_comp1]
    apply castObj1_inj B hW₀ hZ₀
    rw [castObj1_comp1 B hW₀ hX₀ hZ₀, castObj1_comp1 B hW₀ hY hZ₀, hψ₀_p, hφ₀_p, hψt₀_p]
    dsimp only [p_W₀X₀]
    rw [castObj1_trans]
    exact S.comm
  rcases (C.cartLift_is2Cart eZ₀ u').1 eW₀ (E.comp1 (C.opcartLift eY v') (C.cartLift eY q'))
      p_W₀X₀ hw_φt₀ with ⟨φt₀, ⟨hφt₀p, hφt₀c⟩, hφt₀uniq⟩
  let id_pX₀eX₀ : (B.HomCat (P.obj pX₀) (P.obj eX₀)).Obj := B.castObj1 hpX₀.symm hX₀.symm (B.id1 S.X)
  have hw_m : B.comp1 id_pX₀eX₀ (P.map1 (C.opcartLift eW₀ p')) = P.map1 φt₀ := by
    rw [hφt₀p]
    apply castObj1_inj B hW₀ hX₀
    rw [castObj1_comp1 B hW₀ hpX₀ hX₀, hη₀_p]
    dsimp only [id_pX₀eX₀, p_W₀X₀]
    rw [castObj1_trans, castObj1_trans, castObj1_rfl, castObj1_rfl, B.id1_comp1]
  rcases (C.opcartLift_is2Opcart eW₀ p').1 eX₀ φt₀ id_pX₀eX₀ hw_m with ⟨m, ⟨hmp, hmc⟩, _⟩
  have hmp' : B.castObj1 hpX₀ hX₀ (P.map1 m) = B.id1 S.X := by
    rw [hmp]; dsimp only [id_pX₀eX₀]; rw [castObj1_trans]; rfl
  have hm_iso : IsVerticalIso P m := hm eY hY m hmp' (by rw [hmc, hφt₀c])
  have hφt₀_2op : Is2Opcartesian P φt₀ := by
    rw [← hmc]
    exact is2Opcart_comp_vertIso_left (C.opcartLift_is2Opcart eW₀ p') hm_iso
  -- Step 3: Compare the arbitrary square `(eW, eX, eY, eZ)` with `(eW₀, eX₀, eY, eZ₀)` via vertical isos
  have hW_eq : P.obj eW = P.obj eW₀ := hW.trans hW₀.symm
  have hψt_cmp : B.castObj1 hW_eq rfl (P.map1 ψt) = P.map1 (C.cartLift eY q') := by
    apply castObj1_inj B hW₀ hY
    rw [castObj1_trans, hψt₀_p, hψtp]
  rcases exists_vertIso_of_two_1cart hψt.1 (C.cartLift_is2Cart eY q').1 hW_eq hψt_cmp with
    ⟨a, ha_iso, hap, hac⟩
  have hZ_eq : P.obj eZ = P.obj eZ₀ := hZ.trans hZ₀.symm
  have hφ_cmp : B.castObj1 rfl hZ_eq (P.map1 φ) = P.map1 (C.opcartLift eY v') := by
    apply castObj1_inj B hY hZ₀
    rw [castObj1_trans, hφ₀_p, hφp]
  rcases exists_vertIso_of_two_1opcart hφ.1 (C.opcartLift_is2Opcart eY v').1 hZ_eq hφ_cmp with
    ⟨b, hb_iso, hbp, hbc⟩
  have hX_eq : P.obj eX = P.obj eX₀ := hX.trans hX₀.symm
  have hbψ_p : B.castObj1 hX_eq rfl (P.map1 (E.comp1 b ψ)) = P.map1 (C.cartLift eZ₀ u') := by
    apply castObj1_inj B hX₀ hZ₀
    rw [castObj1_trans, P.map1_comp1, castObj1_comp1 B hX hZ hZ₀, hψ₀_p, hψp]
    have hbp' : B.castObj1 hZ hZ₀ (P.map1 b) = B.id1 S.Z := by
      have h1' : B.castObj1 hZ hZ₀ (P.map1 b) =
          B.castObj1 hZ₀ hZ₀ (B.castObj1 hZ_eq rfl (P.map1 b)) := by rw [castObj1_trans]
      rw [h1', hbp]
      have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂), B.castObj1 hA hA (B.id1 A₁) = B.id1 A₂ := by
        intro _ _ hA; cases hA; rfl
      exact haux hZ₀
    rw [hbp', B.id1_comp1]
  have hbψ_1cart : Is1Cartesian P (E.comp1 b ψ) := by
    rcases hb_iso with ⟨hb_proj, binv, hbp_, hbinvp, hbinv_b, hb_binv⟩
    intro z h w hw
    have hw' : B.comp1 (P.map1 ψ) w = P.map1 (E.comp1 binv h) := by
      rw [P.map1_comp1]
      have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂)
          (pb : (B.HomCat A₁ A₂).Obj) (pbinv : (B.HomCat A₂ A₁).Obj)
          (pψ : (B.HomCat (P.obj eX) A₁).Obj) (ph : (B.HomCat (P.obj z) A₂).Obj),
          B.castObj1 hA rfl pb = B.id1 A₂ →
          B.castObj1 hA.symm rfl pbinv = B.id1 A₁ →
          B.comp1 (B.comp1 pb pψ) w = ph →
          B.comp1 pψ w = B.comp1 pbinv ph := by
        intro A₁ A₂ hA pb pbinv pψ ph h1' h2' heq
        cases hA; dsimp only [StrictTwoCat.castObj1] at h1' h2'
        rw [h1', B.id1_comp1] at heq
        rw [h2', heq, B.id1_comp1]
      rw [P.map1_comp1] at hw
      exact haux hb_proj (P.map1 b) (P.map1 binv) (P.map1 ψ) (P.map1 h) hbp_ hbinvp hw
    rcases hψ.1 z (E.comp1 binv h) w hw' with ⟨k, ⟨hkp, hkc⟩, hkuniq⟩
    refine ⟨k, ⟨hkp, ?_⟩, ?_⟩
    · rw [E.comp1_assoc, hkc, ← E.comp1_assoc, hb_binv, E.id1_comp1]
    · intro k' ⟨hk'p, hk'c⟩
      apply hkuniq
      refine ⟨hk'p, ?_⟩
      calc E.comp1 ψ k' = E.comp1 (E.id1 eZ) (E.comp1 ψ k') := (E.id1_comp1 _).symm
        _ = E.comp1 (E.comp1 binv b) (E.comp1 ψ k') := by rw [hbinv_b]
        _ = E.comp1 binv (E.comp1 (E.comp1 b ψ) k') := by rw [E.comp1_assoc, ← E.comp1_assoc b ψ k']
        _ = E.comp1 binv h := by rw [hk'c]
  rcases exists_vertIso_of_two_1cart hbψ_1cart (C.cartLift_is2Cart eZ₀ u').1 hX_eq hbψ_p with
    ⟨c, hc_iso, hcp, hcc⟩
  -- Step 4: Show `c ∘ φt = φt₀ ∘ a`, hence `φt = c⁻¹ ∘ (φt₀ ∘ a)` is 2-opcartesian!
  have hcφt_eq : E.comp1 c φt = E.comp1 φt₀ a := by
    rcases (C.cartLift_is2Cart eZ₀ u').1 eW
      (E.comp1 (C.cartLift eZ₀ u') (E.comp1 c φt)) (P.map1 (E.comp1 c φt))
      (P.map1_comp1 _ _).symm with ⟨_, _, huniq⟩
    have hp_eq : P.map1 (E.comp1 φt₀ a) = P.map1 (E.comp1 c φt) := by
      apply castObj1_inj B hW hX₀
      rw [P.map1_comp1, P.map1_comp1, castObj1_comp1 B hW hW₀ hX₀, castObj1_comp1 B hW hX hX₀]
      have hap' : B.castObj1 hW hW₀ (P.map1 a) = B.id1 S.W := by
        have h1' : B.castObj1 hW hW₀ (P.map1 a) =
            B.castObj1 hW₀ hW₀ (B.castObj1 hW_eq rfl (P.map1 a)) := by rw [castObj1_trans]
        rw [h1', hap]
        have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂), B.castObj1 hA hA (B.id1 A₁) = B.id1 A₂ := by
          intro _ _ hA; cases hA; rfl
        exact haux hW₀
      have hcp' : B.castObj1 hX hX₀ (P.map1 c) = B.id1 S.X := by
        have h1' : B.castObj1 hX hX₀ (P.map1 c) =
            B.castObj1 hX₀ hX₀ (B.castObj1 hX_eq rfl (P.map1 c)) := by rw [castObj1_trans]
        rw [h1', hcp]
        have haux : ∀ {A₁ A₂ : B.Obj} (hA : A₁ = A₂), B.castObj1 hA hA (B.id1 A₁) = B.id1 A₂ := by
          intro _ _ hA; cases hA; rfl
        exact haux hX₀
      rw [hap', hcp', hφt₀p, hφtp]
      dsimp only [p_W₀X₀]
      rw [castObj1_trans, castObj1_rfl, B.comp1_id1, B.id1_comp1]
    have hc_eq : E.comp1 (C.cartLift eZ₀ u') (E.comp1 φt₀ a) =
        E.comp1 (C.cartLift eZ₀ u') (E.comp1 c φt) := by
      calc E.comp1 (C.cartLift eZ₀ u') (E.comp1 φt₀ a)
          = E.comp1 (E.comp1 (C.cartLift eZ₀ u') φt₀) a := (E.comp1_assoc _ _ _).symm
        _ = E.comp1 (E.comp1 (C.opcartLift eY v') (C.cartLift eY q')) a := by rw [hφt₀c]
        _ = E.comp1 (C.opcartLift eY v') (E.comp1 (C.cartLift eY q') a) := E.comp1_assoc _ _ _
        _ = E.comp1 (E.comp1 b φ) ψt := by rw [hac, hbc]
        _ = E.comp1 b (E.comp1 φ ψt) := E.comp1_assoc _ _ _
        _ = E.comp1 b (E.comp1 ψ φt) := by rw [← hsq]
        _ = E.comp1 (E.comp1 b ψ) φt := (E.comp1_assoc _ _ _).symm
        _ = E.comp1 (E.comp1 (C.cartLift eZ₀ u') c) φt := by rw [← hcc]
        _ = E.comp1 (C.cartLift eZ₀ u') (E.comp1 c φt) := E.comp1_assoc _ _ _
    exact (huniq (E.comp1 c φt) ⟨rfl, rfl⟩).trans (huniq (E.comp1 φt₀ a) ⟨hp_eq, hc_eq⟩).symm
  rcases vertIso_symm hc_iso with ⟨cinv, hcinv_iso, hcinv_c, _⟩
  have hφt_fac : φt = E.comp1 cinv (E.comp1 φt₀ a) := by
    rw [← hcφt_eq, ← E.comp1_assoc, hcinv_c, E.id1_comp1]
  rw [hφt_fac]
  exact is2Opcart_comp_vertIso_left (is2Opcart_comp_vertIso_right hφt₀_2op ha_iso) hcinv_iso

/-! ## Section 5: Part (2) — `sq2x2` is a Strict 2-Pullback -/

theorem sq2x2_isStrict2Pullback : IsStrict2Pullback sq2x2 := by
  refine ⟨?_, ?_⟩
  · intro T f g _
    cases T with | mk a b =>
    cases a <;> cases b
    · exact ⟨(), ⟨rfl, rfl⟩, fun h _ => by cases h; rfl⟩
    · exact Empty.elim f
    · exact Empty.elim g
    · exact Empty.elim f
  · intro T h₁ h₂ α β _
    exact ⟨(), ⟨rfl, rfl⟩, fun γ _ => by cases γ; rfl⟩

/-! ## Section 6: Part (3) — Positive Witness (`prodTwoCat gridTwoCat walkingTwoCell`) -/

def prodBifib (B C : StrictTwoCat) : ClovenTwoBifibration (fstTwoFunctor B C) where
  cartObj {A} y _ := (A, y.2)
  cartObj_proj _ _ := rfl
  cartLift y u := (u, C.id1 y.2)
  cartLift_proj _ _ := rfl
  cartLift_is2Cart {A} y u := by
    refine ⟨?_, ?_⟩
    · intro z h w hw
      refine ⟨(w, h.2), ⟨rfl, Prod.ext hw (C.id1_comp1 h.2)⟩, ?_⟩
      intro k ⟨hkp, hkc⟩
      have h2 : k.2 = h.2 := by
        have := congrArg Prod.snd hkc
        dsimp only [prodTwoCat] at this
        rw [C.id1_comp1] at this
        exact this
      exact Prod.ext hkp h2
    · intro z k₁ k₂ β γ hβγ
      refine ⟨(γ, (C.HomCat z.2 y.2).castHom (C.id1_comp1 k₁.2) (C.id1_comp1 k₂.2) β.2), ⟨rfl, ?_⟩, ?_⟩
      · refine Prod.ext ?_ ?_
        · exact hβγ.symm
        · have h1 : ∀ {f₁ f₂ : (C.HomCat z.2 y.2).Obj}
              (w : (C.HomCat z.2 y.2).Hom (C.comp1 (C.id1 y.2) f₁) (C.comp1 (C.id1 y.2) f₂)),
              C.whiskerLeft (C.id1 y.2)
                ((C.HomCat z.2 y.2).castHom (C.id1_comp1 f₁) (C.id1_comp1 f₂) w) = w := by
            intro f₁ f₂ w
            have h := C.whiskerLeft_id1 ((C.HomCat z.2 y.2).castHom (C.id1_comp1 f₁) (C.id1_comp1 f₂) w)
            have h' := (castHom_eq_iff (C.HomCat z.2 y.2) (C.id1_comp1 f₁) (C.id1_comp1 f₂) _ _).mp h
            rw [castHom_castHom] at h'
            exact h'
          exact h1 β.2
      · intro α ⟨hαp, hαw⟩
        have h2 : α.2 = (C.HomCat z.2 y.2).castHom (C.id1_comp1 k₁.2) (C.id1_comp1 k₂.2) β.2 := by
          have := congrArg Prod.snd hαw
          dsimp only [prodTwoCat] at this
          rw [← this, C.whiskerLeft_id1]
        exact Prod.ext hαp h2
  opcartObj {D} x _ := (D, x.2)
  opcartObj_proj _ _ := rfl
  opcartLift x v := (v, C.id1 x.2)
  opcartLift_proj _ _ := rfl
  opcartLift_is2Opcart {D} x v := by
    refine ⟨?_, ?_⟩
    · intro z h w hw
      refine ⟨(w, h.2), ⟨rfl, Prod.ext hw (C.comp1_id1 h.2)⟩, ?_⟩
      intro k ⟨hkp, hkc⟩
      have h2 : k.2 = h.2 := by
        have := congrArg Prod.snd hkc
        dsimp only [prodTwoCat] at this
        rw [C.comp1_id1] at this
        exact this
      exact Prod.ext hkp h2
    · intro z k₁ k₂ β γ hβγ
      refine ⟨(γ, (C.HomCat x.2 z.2).castHom (C.comp1_id1 k₁.2) (C.comp1_id1 k₂.2) β.2), ⟨rfl, ?_⟩, ?_⟩
      · refine Prod.ext hβγ.symm ?_
        have h1 : ∀ {f₁ f₂ : (C.HomCat x.2 z.2).Obj}
            (w : (C.HomCat x.2 z.2).Hom (C.comp1 f₁ (C.id1 x.2)) (C.comp1 f₂ (C.id1 x.2))),
            C.whiskerRight
              ((C.HomCat x.2 z.2).castHom (C.comp1_id1 f₁) (C.comp1_id1 f₂) w) (C.id1 x.2) = w := by
          intro f₁ f₂ w
          have h := C.whiskerRight_id1 ((C.HomCat x.2 z.2).castHom (C.comp1_id1 f₁) (C.comp1_id1 f₂) w)
          have h' := (castHom_eq_iff (C.HomCat x.2 z.2) (C.comp1_id1 f₁) (C.comp1_id1 f₂) _ _).mp h
          rw [castHom_castHom] at h'
          exact h'
        exact h1 β.2
      · intro α ⟨hαp, hαw⟩
        have h2 : α.2 = (C.HomCat x.2 z.2).castHom (C.comp1_id1 k₁.2) (C.comp1_id1 k₂.2) β.2 := by
          have := congrArg Prod.snd hαw
          dsimp only [prodTwoCat] at this
          rw [← this, C.whiskerRight_id1]
        exact Prod.ext hαp h2

theorem prodBifib_mateIso (B C : StrictTwoCat) (S : CommSquare B) :
    SatisfiesMateIsoBC (prodBifib B C) S := by
  intro eY hY q' v' eW eZ u' p' eX pX m hmp hmc
  have hm1 : m.1 = B.id1 S.X := hmp
  have hm2 : m.2 = C.id1 eY.2 := by
    have h := congrArg Prod.snd hmc
    dsimp only [eW, eZ, eX, pX, prodBifib, prodTwoCat] at h
    rw [C.id1_comp1, C.comp1_id1, C.id1_comp1] at h
    exact h
  refine ⟨rfl, (B.id1 S.X, C.id1 eY.2), hm1, rfl, ?_, ?_⟩
  · exact Prod.ext
      (by change B.comp1 (B.id1 S.X) m.1 = B.id1 S.X; rw [hm1]; exact B.id1_comp1 (B.id1 S.X))
      (by change C.comp1 (C.id1 eY.2) m.2 = C.id1 eY.2; rw [hm2]; exact C.id1_comp1 (C.id1 eY.2))
  · exact Prod.ext
      (by change B.comp1 m.1 (B.id1 S.X) = B.id1 S.X; rw [hm1]; exact B.id1_comp1 (B.id1 S.X))
      (by change C.comp1 m.2 (C.id1 eY.2) = C.id1 eY.2; rw [hm2]; exact C.id1_comp1 (C.id1 eY.2))

/-! ## Section 7: Part (4) — Negative Witness (`badBifib` over `gridTwoCat`) -/

def BadFiber : Bool × Bool → Type
  | (false, false) => Unit
  | (true, false) => Bool
  | (false, true) => Bool
  | (true, true) => Unit

def badLe (x y : (A : Bool × Bool) × BadFiber A) : Bool :=
  match x, y with
  | ⟨(false, false), _⟩, ⟨_, _⟩ => true
  | ⟨(true, false), a⟩, ⟨(true, false), b⟩ => !a || b
  | ⟨(true, false), _⟩, ⟨(true, true), _⟩ => true
  | ⟨(false, true), a⟩, ⟨(false, true), b⟩ => !a || b
  | ⟨(false, true), _⟩, ⟨(true, true), _⟩ => true
  | ⟨(true, true), _⟩, ⟨(true, true), _⟩ => true
  | _, _ => false

def badHomCat (x y : (A : Bool × Bool) × BadFiber A) : SmallCat where
  Obj := if badLe x y then Unit else Empty
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def badId1 (x : (A : Bool × Bool) × BadFiber A) : (badHomCat x x).Obj := by
  rcases x with ⟨⟨a, b⟩, fx⟩
  cases a <;> cases b
  · exact ()
  · cases fx <;> exact ()
  · cases fx <;> exact ()
  · exact ()

def badComp1 {x y z : (A : Bool × Bool) × BadFiber A}
    (g : (badHomCat y z).Obj) (f : (badHomCat x y).Obj) : (badHomCat x z).Obj := by
  rcases x with ⟨⟨a₁, a₂⟩, fx⟩
  rcases y with ⟨⟨b₁, b₂⟩, fy⟩
  rcases z with ⟨⟨c₁, c₂⟩, fz⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂
  all_goals try exact ()
  all_goals try exact Empty.elim f
  all_goals try exact Empty.elim g
  · cases fx <;> cases fy <;> cases fz
    all_goals first | exact () | exact Empty.elim f | exact Empty.elim g
  · cases fx <;> cases fy <;> cases fz
    all_goals first | exact () | exact Empty.elim f | exact Empty.elim g

def badE : StrictTwoCat where
  Obj := (A : Bool × Bool) × BadFiber A
  HomCat := badHomCat
  id1 := badId1
  comp1 := badComp1
  id1_comp1 {x y} f := by
    rcases x with ⟨⟨a₁, a₂⟩, fx⟩
    rcases y with ⟨⟨b₁, b₂⟩, fy⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
    all_goals try (cases f; rfl)
    all_goals try exact Empty.elim f
    · cases fx <;> cases fy
      all_goals first | (cases f; rfl) | exact Empty.elim f
    · cases fx <;> cases fy
      all_goals first | (cases f; rfl) | exact Empty.elim f
  comp1_id1 {x y} f := by
    rcases x with ⟨⟨a₁, a₂⟩, fx⟩
    rcases y with ⟨⟨b₁, b₂⟩, fy⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
    all_goals try (cases f; rfl)
    all_goals try exact Empty.elim f
    · cases fx <;> cases fy
      all_goals first | (cases f; rfl) | exact Empty.elim f
    · cases fx <;> cases fy
      all_goals first | (cases f; rfl) | exact Empty.elim f
  comp1_assoc {w x y z} h g f := by
    rcases w with ⟨⟨a₁, a₂⟩, fw⟩
    rcases x with ⟨⟨b₁, b₂⟩, fx⟩
    rcases y with ⟨⟨c₁, c₂⟩, fy⟩
    rcases z with ⟨⟨d₁, d₂⟩, fz⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂
    all_goals try rfl
    all_goals try exact Empty.elim f
    all_goals try exact Empty.elim g
    all_goals try exact Empty.elim h
    · cases fw <;> cases fx <;> cases fy <;> cases fz
      all_goals first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
    · cases fw <;> cases fx <;> cases fy <;> cases fz
      all_goals first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  whiskerLeft {_ _ _} _ {_ _} _ := ()
  whiskerRight _ _ := ()
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp := by intros; rfl
  whiskerRight_id _ _ := rfl
  whiskerRight_comp _ _ _ := rfl
  interchange _ _ := rfl
  whiskerRight_id1 _ := rfl
  whiskerRight_comp1 _ _ _ := rfl
  whiskerLeft_id1 _ := rfl
  whiskerLeft_comp1 := by intros; rfl
  whisker_assoc := by intros; rfl

def badP : StrictTwoFunctor badE gridTwoCat where
  obj x := x.1
  map1 {x y} f := by
    rcases x with ⟨⟨a₁, a₂⟩, fx⟩
    rcases y with ⟨⟨b₁, b₂⟩, fy⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
    all_goals first | exact () | exact Empty.elim f
  map2 _ := ()
  map1_id1 x := by
    rcases x with ⟨⟨a, b⟩, fx⟩
    cases a <;> cases b <;> rfl
  map1_comp1 {x y z} g f := by
    rcases x with ⟨⟨a₁, a₂⟩, fx⟩
    rcases y with ⟨⟨b₁, b₂⟩, fy⟩
    rcases z with ⟨⟨c₁, c₂⟩, fz⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂
    all_goals rfl
  map2_id _ := rfl
  map2_comp _ _ := rfl
  map2_whiskerLeft := by intros; rfl
  map2_whiskerRight _ _ := rfl

def badCartObj {A : Bool × Bool} (y : badE.Obj) (u : (gridTwoCat.HomCat A y.1).Obj) : badE.Obj :=
  match A, y, u with
  | (false, false), _, _ => ⟨(false, false), ()⟩
  | (true, false), ⟨(true, false), fy⟩, _ => ⟨(true, false), fy⟩
  | (true, false), ⟨(true, true), _⟩, _ => ⟨(true, false), true⟩
  | (false, true), ⟨(false, true), fy⟩, _ => ⟨(false, true), fy⟩
  | (false, true), ⟨(true, true), _⟩, _ => ⟨(false, true), true⟩
  | (true, true), ⟨(true, true), _⟩, _ => ⟨(true, true), ()⟩
  | (true, false), ⟨(false, false), _⟩, e => Empty.elim e
  | (true, false), ⟨(false, true), _⟩, e => Empty.elim e
  | (false, true), ⟨(false, false), _⟩, e => Empty.elim e
  | (false, true), ⟨(true, false), _⟩, e => Empty.elim e
  | (true, true), ⟨(false, false), _⟩, e => Empty.elim e
  | (true, true), ⟨(true, false), _⟩, e => Empty.elim e
  | (true, true), ⟨(false, true), _⟩, e => Empty.elim e

def badOpcartObj {C : Bool × Bool} (x : badE.Obj) (v : (gridTwoCat.HomCat x.1 C).Obj) : badE.Obj :=
  match C, x, v with
  | (false, false), ⟨(false, false), _⟩, _ => ⟨(false, false), ()⟩
  | (true, false), ⟨(false, false), _⟩, _ => ⟨(true, false), false⟩
  | (true, false), ⟨(true, false), fx⟩, _ => ⟨(true, false), fx⟩
  | (false, true), ⟨(false, false), _⟩, _ => ⟨(false, true), false⟩
  | (false, true), ⟨(false, true), fx⟩, _ => ⟨(false, true), fx⟩
  | (true, true), _, _ => ⟨(true, true), ()⟩
  | (false, false), ⟨(true, false), _⟩, e => Empty.elim e
  | (false, false), ⟨(false, true), _⟩, e => Empty.elim e
  | (false, false), ⟨(true, true), _⟩, e => Empty.elim e
  | (true, false), ⟨(false, true), _⟩, e => Empty.elim e
  | (true, false), ⟨(true, true), _⟩, e => Empty.elim e
  | (false, true), ⟨(true, false), _⟩, e => Empty.elim e
  | (false, true), ⟨(true, true), _⟩, e => Empty.elim e

def badBifib : ClovenTwoBifibration badP where
  cartObj := badCartObj
  cartObj_proj {A} y u := by
    rcases A with ⟨a₁, a₂⟩
    rcases y with ⟨⟨b₁, b₂⟩, fy⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
    all_goals first | rfl | exact Empty.elim u
  cartLift {A} y u := by
    rcases A with ⟨a₁, a₂⟩
    rcases y with ⟨⟨b₁, b₂⟩, fy⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
    all_goals try exact ()
    all_goals try exact Empty.elim u
    · cases fy <;> exact ()
    · cases fy <;> exact ()
  cartLift_proj {A} y u := by
    rcases A with ⟨a₁, a₂⟩
    rcases y with ⟨⟨b₁, b₂⟩, fy⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
    all_goals first | (cases u; rfl) | exact Empty.elim u
  cartLift_is2Cart {A} y u := by
    refine ⟨?_, fun _ _ _ _ _ _ => ⟨(), ⟨rfl, rfl⟩, fun α _ => by cases α; rfl⟩⟩
    intro z h w _
    rcases A with ⟨a₁, a₂⟩
    rcases y with ⟨⟨b₁, b₂⟩, fy⟩
    rcases z with ⟨⟨c₁, c₂⟩, fz⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂
    all_goals try exact Empty.elim u
    all_goals try exact Empty.elim w
    all_goals try exact ⟨(), ⟨by cases w; rfl, by cases h; rfl⟩, fun k _ => by cases k; rfl⟩
    · cases fz <;> cases fy
      all_goals first
        | exact Empty.elim h
        | exact ⟨(), ⟨by cases w; rfl, by cases h; rfl⟩, fun k _ => by cases k; rfl⟩
    · cases fz <;>
        exact ⟨(), ⟨by cases w; rfl, by cases h; rfl⟩, fun k _ => by cases k; rfl⟩
    · cases fz <;> cases fy
      all_goals first
        | exact Empty.elim h
        | exact ⟨(), ⟨by cases w; rfl, by cases h; rfl⟩, fun k _ => by cases k; rfl⟩
    · cases fz <;>
        exact ⟨(), ⟨by cases w; rfl, by cases h; rfl⟩, fun k _ => by cases k; rfl⟩
  opcartObj := badOpcartObj
  opcartObj_proj {C} x v := by
    rcases C with ⟨c₁, c₂⟩
    rcases x with ⟨⟨a₁, a₂⟩, fx⟩
    cases c₁ <;> cases c₂ <;> cases a₁ <;> cases a₂
    all_goals first | rfl | exact Empty.elim v
  opcartLift {C} x v := by
    rcases C with ⟨c₁, c₂⟩
    rcases x with ⟨⟨a₁, a₂⟩, fx⟩
    cases c₁ <;> cases c₂ <;> cases a₁ <;> cases a₂
    all_goals try exact ()
    all_goals try exact Empty.elim v
    · cases fx <;> exact ()
    · cases fx <;> exact ()
  opcartLift_proj {C} x v := by
    rcases C with ⟨c₁, c₂⟩
    rcases x with ⟨⟨a₁, a₂⟩, fx⟩
    cases c₁ <;> cases c₂ <;> cases a₁ <;> cases a₂
    all_goals first | (cases v; rfl) | exact Empty.elim v
  opcartLift_is2Opcart {C} x v := by
    refine ⟨?_, fun _ _ _ _ _ _ => ⟨(), ⟨rfl, rfl⟩, fun α _ => by cases α; rfl⟩⟩
    intro z h w _
    rcases C with ⟨c₁, c₂⟩
    rcases x with ⟨⟨a₁, a₂⟩, fx⟩
    rcases z with ⟨⟨d₁, d₂⟩, fz⟩
    cases c₁ <;> cases c₂ <;> cases a₁ <;> cases a₂ <;> cases d₁ <;> cases d₂
    all_goals try exact Empty.elim v
    all_goals try exact Empty.elim w
    all_goals try exact ⟨(), ⟨by cases w; rfl, by cases h; rfl⟩, fun k _ => by cases k; rfl⟩
    all_goals cases fx <;> cases fz
    all_goals first
      | exact Empty.elim h
      | exact ⟨(), ⟨by cases w; rfl, by cases h; rfl⟩, fun k _ => by cases k; rfl⟩

theorem badBifib_not_mateIso : ¬ SatisfiesMateIsoBC badBifib sq2x2 := by
  intro h
  have hiso := h ⟨(false, true), false⟩ rfl () rfl rfl
  rcases hiso with ⟨_, g, _, _, _, _⟩
  exact Empty.elim g

theorem threeWayEquiv (E B : StrictTwoCat) (P : StrictTwoFunctor E B)
    (C : ClovenTwoBifibration P) (S : CommSquare B) :
    (Satisfies2LiftingBC P S ↔ Satisfies1LiftingBC P S) ∧
    (Satisfies2LiftingBC P S ↔ SatisfiesMateIsoBC C S) := by
  have h21 : Satisfies2LiftingBC P S → Satisfies1LiftingBC P S :=
    fun h2 eW eX eY eZ hW hX hY hZ φt ψt ψ φ h1 h2' h3 h4 h5 h6 h7 h8 =>
      (h2 eW eX eY eZ hW hX hY hZ φt ψt ψ φ h1 h2' h3 h4 h5 h6 h7 h8).1
  have h1m : Satisfies1LiftingBC P S → SatisfiesMateIsoBC C S := oneLifting_imp_mateIso C S
  have hm2 : SatisfiesMateIsoBC C S → Satisfies2LiftingBC P S := mateIso_imp_twoLifting C S
  exact ⟨⟨h21, fun h1 => hm2 (h1m h1)⟩, ⟨fun h2 => h1m (h21 h2), hm2⟩⟩

end OMA.P_mo_490044

/-! ## Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_490044.main := by
  open OMA.S_mo_490044 OMA.P_mo_490044 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Three-way Beck-Chevalley equivalence
    exact threeWayEquiv
  · -- (2) `sq2x2` is a genuine strict 2-pullback square
    exact sq2x2_isStrict2Pullback
  · -- (3) Non-degenerate positive witness with non-identity vertical 2-cell
    refine ⟨prodBifib gridTwoCat walkingTwoCell, ?_, ?_, prodBifib_mateIso gridTwoCat walkingTwoCell sq2x2⟩
    · refine ⟨((false, false), false), ((false, false), true), ((), false), ((), true),
        rfl, ?_, ⟨((), ())⟩, ⟨fun e => Empty.elim e.2⟩⟩
      intro heq
      exact Bool.false_ne_true (congrArg Prod.snd heq)
    · exact (threeWayEquiv _ _ _ (prodBifib gridTwoCat walkingTwoCell) sq2x2).2.mpr
        (prodBifib_mateIso gridTwoCat walkingTwoCell sq2x2)
  · -- (4) Non-degenerate negative witness over `sq2x2`
    refine ⟨badE, badP, badBifib, ?_, badBifib_not_mateIso⟩
    intro h2
    exact badBifib_not_mateIso ((threeWayEquiv badE gridTwoCat badP badBifib sq2x2).2.mp h2)
