import OMAStatements.S_mo_307192

namespace OMA.P_mo_307192

open OMA.S_mo_307192

/-! ### Helper Lemmas on `CatChain` -/

private lemma catChain_ext {C : SmallCat} {n : Nat} {σ τ : CatChain C n}
    (hobj : σ.obj = τ.obj)
    (hmor : ∀ (i j : Fin (n + 1)) (h : i.val ≤ j.val),
      σ.mor i j h = hobj ▸ τ.mor i j h) : σ = τ := by
  cases σ with
  | mk obj₁ mor₁ id₁ comp₁ =>
    cases τ with
    | mk obj₂ mor₂ id₂ comp₂ =>
      dsimp only at hobj hmor
      subst hobj
      have hm : mor₁ = mor₂ := by
        funext i j h
        exact hmor i j h
      subst hm
      rfl

private def mkChain0 {C : SmallCat} (X : C.Obj) : CatChain C 0 where
  obj := fun _ => X
  mor := fun _ _ _ => C.id X
  mor_id := fun _ => rfl
  mor_comp := fun _ _ _ _ _ => C.id_comp (C.id X)

private def mkChain1 {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) : CatChain C 1 where
  obj := fun i => if i.val = 0 then X else Y
  mor := fun i j h =>
    if hi : i.val = 0 then
      if hj : j.val = 0 then by
        simp only [hi, hj, ↓reduceIte]; exact C.id X
      else by
        simp only [hi, hj, ↓reduceIte]; exact f
    else by
      have hj : j.val ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte]; exact C.id Y
  mor_id := fun i => by
    have hi := i.isLt; rcases i with ⟨iv, _⟩; rcases iv with _ | _ | _
    · rfl
    · rfl
    · omega
  mor_comp := fun i j k hij hjk => by
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩; rcases k with ⟨kv, _⟩
    dsimp only at hi hj hk hij hjk ⊢
    rcases iv with _ | _ | _ <;> rcases jv with _ | _ | _ <;> rcases kv with _ | _ | _ <;>
      first | exact C.id_comp _ | exact C.comp_id _ | omega

private lemma mkChain1_inj {C : SmallCat} {X Y : C.Obj} {f g : C.Hom X Y}
    (h : mkChain1 f = mkChain1 g) : f = g := by
  injection h with _ hm
  exact congrFun (congrFun (congrFun hm ⟨0, by omega⟩) ⟨1, by omega⟩) (Nat.zero_le 1)

private lemma catChain1_ext_const {C : SmallCat} {X : C.Obj} {σ τ : CatChain C 1}
    (hσ : ∀ i, σ.obj i = X) (hτ : ∀ i, τ.obj i = X)
    (hm : cast (by rw [hσ ⟨0, by omega⟩, hσ ⟨1, by omega⟩]) (σ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) =
          cast (by rw [hτ ⟨0, by omega⟩, hτ ⟨1, by omega⟩]) (τ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))) :
    σ = τ := by
  cases σ with | mk o1 m1 id1 _ =>
  cases τ with | mk o2 m2 id2 _ =>
  dsimp only at hσ hτ hm
  have ho1 : o1 = fun _ => X := funext hσ
  have ho2 : o2 = fun _ => X := funext hτ
  subst ho1; subst ho2
  refine catChain_ext rfl ?_
  intro i j hij
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact (id1 ⟨0, by omega⟩).trans (id2 ⟨0, by omega⟩).symm
  | ⟨1, _⟩, ⟨1, _⟩ => exact (id1 ⟨1, by omega⟩).trans (id2 ⟨1, by omega⟩).symm
  | ⟨0, _⟩, ⟨1, _⟩ => exact hm
  | ⟨1, _⟩, ⟨0, _⟩ => simp only at hij; omega

private lemma chain0_eq_mkChain0 {C : SmallCat} (σ : CatChain C 0) :
    σ = mkChain0 (σ.obj ⟨0, Nat.zero_lt_succ 0⟩) := by
  cases σ with | mk o m idm cm =>
  dsimp only
  generalize hX : o ⟨0, Nat.zero_lt_succ 0⟩ = X
  have hobj : o = fun _ => X := by
    funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hi, hX]
  subst hobj
  refine catChain_ext rfl ?_
  intro i j _
  have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
  have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
  subst hi; subst hj
  exact idm ⟨0, Nat.zero_lt_succ 0⟩

private lemma chain0_ext {C : SmallCat} {σ τ : CatChain C 0}
    (h : σ.obj ⟨0, Nat.zero_lt_succ 0⟩ = τ.obj ⟨0, Nat.zero_lt_succ 0⟩) : σ = τ := by
  rw [chain0_eq_mkChain0 σ, chain0_eq_mkChain0 τ, h]

private lemma nerve_eq_of_faces {G : SmallGrpd} {m' : Nat} {x y : (nerve G).S (m' + 2)}
    (hfaces : ∀ k : Fin (m' + 3), (nerve G).face k x = (nerve G).face k y) : x = y := by
  have hobj : x.obj = y.obj := by
    funext i
    let k : Fin (m' + 3) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk : k ≠ i := by
      intro heq; have := congrArg Fin.val heq; dsimp only [k] at this; split at this <;> dsimp only at this <;> omega
    let i' : Fin (m' + 2) := if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩
    have hi' : coface k i' = i := by
      apply Fin.ext; simp only [coface, i']
      have hne : i.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
      split
      · rfl
      · split <;> dsimp only at * <;> omega
    have hf := congrArg (fun σ => σ.obj i') (hfaces k)
    dsimp only [nerve] at hf
    rwa [hi'] at hf
  cases x with | mk ox mx idx cx =>
  cases y with | mk oy my idy cy =>
  dsimp only at hobj
  subst hobj
  refine catChain_ext rfl ?_
  intro i j hij
  let k : Fin (m' + 3) :=
    if i.val ≠ 0 ∧ j.val ≠ 0 then ⟨0, by omega⟩
    else if i.val ≠ 1 ∧ j.val ≠ 1 then ⟨1, by omega⟩
    else ⟨2, by omega⟩
  have hki : k.val ≠ i.val := by
    dsimp only [k]; split; dsimp only; omega; split; dsimp only; omega; dsimp only; omega
  have hkj : k.val ≠ j.val := by
    dsimp only [k]; split; dsimp only; omega; split; dsimp only; omega; dsimp only; omega
  let i' : Fin (m' + 2) := if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩
  let j' : Fin (m' + 2) := if h : j.val < k.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩
  have hi' : coface k i' = i := by
    apply Fin.ext; simp only [coface, i']
    split
    · rfl
    · split <;> dsimp only at * <;> omega
  have hj' : coface k j' = j := by
    apply Fin.ext; simp only [coface, j']
    split
    · rfl
    · split <;> dsimp only at * <;> omega
  have hij' : i'.val ≤ j'.val := by
    dsimp only [i', j']; split <;> split <;> dsimp only <;> omega
  have hf := hfaces k
  dsimp only [nerve] at hf
  injection hf with _ hmor_eq
  have h1 := congrFun (congrFun (congrFun hmor_eq i') j') hij'
  have hstep : ∀ (a b : Fin (m' + 3)) (hab : a.val ≤ b.val) (ha : a = i) (hb : b = j),
      mx a b hab = my a b hab → mx i j hij = my i j hij := by
    intro a b hab ha hb h; subst ha; subst hb; exact h
  exact hstep _ _ _ hi' hj' h1

/-! ### Part 1a: `IsMinimalKan (nerve G) ↔ IsSkeletal G` -/

private lemma part1a_minimal_iff_skeletal (G : SmallGrpd) :
    IsMinimalKan (nerve G) ↔ IsSkeletal G := by
  constructor
  · intro hmin X Y f
    let e : (nerve G).S 1 := mkChain1 (C := G.toCat) f
    have hhom : HomotRelBdry (nerve G) 0 ((nerve G).face ⟨1, by omega⟩ e) ((nerve G).face ⟨0, by omega⟩ e) :=
      ⟨e, rfl, rfl⟩
    have heq := hmin 0 _ _ hhom
    have hobj := congrArg (fun σ => σ.obj ⟨0, Nat.zero_lt_succ 0⟩) heq
    exact hobj
  · intro hskel n x y hhom
    cases n with
    | zero =>
      rcases hhom with ⟨e, he1, he0⟩
      apply chain0_ext
      have hmor : G.Hom (e.obj ⟨0, by omega⟩) (e.obj ⟨1, by omega⟩) :=
        e.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
      have heq := hskel _ _ hmor
      have h1 : x.obj ⟨0, by omega⟩ = e.obj ⟨0, by omega⟩ := by
        rw [← he1]; rfl
      have h0 : y.obj ⟨0, by omega⟩ = e.obj ⟨1, by omega⟩ := by
        rw [← he0]; rfl
      rw [h1, h0, heq]
    | succ m =>
      rcases hhom with ⟨hfaces, h, hh1, hh2, hhrest⟩
      cases m with
      | zero =>
        -- `n = 1`: `h : (nerve G).S 2` has `d_1 h = x`, `d_2 h = y`, `d_0 h = s_0 (d_0 x)`
        subst hh1; subst hh2
        have hd0 := hhrest ⟨0, by omega⟩
        cases h with | mk oh mh idh comph =>
        have h01 : oh ⟨0, by omega⟩ = oh ⟨1, by omega⟩ :=
          hskel _ _ (mh ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
        have h12 : oh ⟨1, by omega⟩ = oh ⟨2, by omega⟩ :=
          hskel _ _ (mh ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1))
        generalize hX : oh ⟨0, by omega⟩ = X at h01
        have hoh : oh = fun _ => X := by
          funext i; match i with
          | ⟨0, _⟩ => exact hX
          | ⟨1, _⟩ => exact h01.symm
          | ⟨2, _⟩ => exact h12.symm.trans h01.symm
        subst hoh
        have hm12 : mh ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1) = G.id X := by
          dsimp only [nerve] at hd0
          injection hd0 with _ hmeq
          have h1 := congrFun (congrFun (congrFun hmeq ⟨0, by omega⟩) ⟨1, by omega⟩) (Nat.zero_le 1)
          exact h1.trans (idh ⟨2, by omega⟩)
        have hm_eq : mh ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2) =
            mh ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) := by
          rw [← comph ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 1) (Nat.le_succ 1), hm12]
          exact G.id_comp _
        exact catChain1_ext_const (X := X) (fun _ => rfl) (fun _ => rfl) hm_eq
      | succ m' => exact nerve_eq_of_faces hfaces

/-! ### Part 1b: Rigidity of Minimal Groupoid Nerves -/

private lemma part1b_rigidity (G₁ G₂ : SmallGrpd) (f : SSetMap (nerve G₁) (nerve G₂))
    (_hs1 : IsSkeletal G₁) (hs2 : IsSkeletal G₂)
    (hsurj0 : ∀ y : (nerve G₂).S 0, ∃ x : (nerve G₁).S 0, f.map 0 x = y)
    (hinj0 : ∀ x₁ x₂ : (nerve G₁).S 0, f.map 0 x₁ = f.map 0 x₂ → x₁ = x₂)
    (hsurj1 : ∀ (x : (nerve G₁).S 0) (e₂ : (nerve G₂).S 1),
      (nerve G₂).face ⟨1, by omega⟩ e₂ = f.map 0 x →
      (nerve G₂).face ⟨0, by omega⟩ e₂ = f.map 0 x →
      ∃ e₁ : (nerve G₁).S 1,
        (nerve G₁).face ⟨1, by omega⟩ e₁ = x ∧
        (nerve G₁).face ⟨0, by omega⟩ e₁ = x ∧
        f.map 1 e₁ = e₂)
    (hinj1 : ∀ (e₁ e₁' : (nerve G₁).S 1), f.map 1 e₁ = f.map 1 e₁' → e₁ = e₁') :
    IsSSetIso f := by
  -- Define inverse on objects `gObj : G₂.Obj → G₁.Obj`
  let fObj : G₁.Obj → G₂.Obj := fun X => (f.map 0 (mkChain0 X)).obj ⟨0, Nat.zero_lt_succ 0⟩
  have hfObj_eq : ∀ (n : Nat) (σ : (nerve G₁).S n) (i : Fin (n + 1)),
      (f.map n σ).obj i = fObj (σ.obj i) := by
    intro n
    induction n with
    | zero =>
      intro σ i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      subst hi
      rw [chain0_eq_mkChain0 σ]; rfl
    | succ m ih =>
      intro σ i
      let k : Fin (m + 2) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let i' : Fin (m + 1) := if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩
      have hi' : coface k i' = i := by
        apply Fin.ext; simp only [coface, i']
        have hne : i.val ≠ k.val := by dsimp only [k]; split; dsimp only; omega; dsimp only; omega
        split
        · rfl
        · split <;> dsimp only at * <;> omega
      have hface := congrArg (fun τ => τ.obj i') (f.map_face k σ)
      have h1 : ((nerve G₂).face k (f.map (m + 1) σ)).obj i' = (f.map (m + 1) σ).obj i := by
        dsimp only [nerve]; rw [hi']
      rw [← h1, ← hface, ih ((nerve G₁).face k σ) i']
      dsimp only [nerve]; rw [hi']
  have hfObj_inj : ∀ X Y : G₁.Obj, fObj X = fObj Y → X = Y := by
    intro X Y h
    have h0 : f.map 0 (mkChain0 X) = f.map 0 (mkChain0 Y) := chain0_ext h
    exact congrArg (fun σ => σ.obj ⟨0, Nat.zero_lt_succ 0⟩) (hinj0 _ _ h0)
  have hfObj_surj : ∀ Y : G₂.Obj, ∃ X : G₁.Obj, fObj X = Y := by
    intro Y
    rcases hsurj0 (mkChain0 Y) with ⟨x, hx⟩
    refine ⟨x.obj ⟨0, Nat.zero_lt_succ 0⟩, ?_⟩
    have h1 := congrArg (fun σ => σ.obj ⟨0, Nat.zero_lt_succ 0⟩) hx
    rw [chain0_eq_mkChain0 x] at hx
    exact congrArg (fun σ => σ.obj ⟨0, Nat.zero_lt_succ 0⟩) hx
  let gObj : G₂.Obj → G₁.Obj := fun Y => Classical.choose (hfObj_surj Y)
  have hgObj_right : ∀ Y : G₂.Obj, fObj (gObj Y) = Y := fun Y => Classical.choose_spec (hfObj_surj Y)
  have hgObj_left : ∀ X : G₁.Obj, gObj (fObj X) = X := fun X => hfObj_inj _ _ (hgObj_right (fObj X))
  -- Define `gMor : G₂.Hom Y₁ Y₂ → G₁.Hom (gObj Y₁) (gObj Y₂)`
  have hloop_surj : ∀ (Y : G₂.Obj) (u : G₂.Hom Y Y),
      ∃ e₁ : (nerve G₁).S 1,
        (nerve G₁).face ⟨1, by omega⟩ e₁ = mkChain0 (gObj Y) ∧
        (nerve G₁).face ⟨0, by omega⟩ e₁ = mkChain0 (gObj Y) ∧
        f.map 1 e₁ = mkChain1 (C := G₂.toCat) u := by
    intro Y u
    apply hsurj1 (mkChain0 (gObj Y)) (mkChain1 (C := G₂.toCat) u)
    · apply chain0_ext; exact (hgObj_right Y).symm
    · apply chain0_ext; exact (hgObj_right Y).symm
  let gMorLoop (Y : G₂.Obj) (u : G₂.Hom Y Y) : G₁.Hom (gObj Y) (gObj Y) :=
    let e₁ := Classical.choose (hloop_surj Y u)
    have hspec := Classical.choose_spec (hloop_surj Y u)
    have h0 : e₁.obj ⟨0, by omega⟩ = gObj Y := congrArg (fun σ => σ.obj ⟨0, by omega⟩) hspec.1
    have h1 : e₁.obj ⟨1, by omega⟩ = gObj Y := congrArg (fun σ => σ.obj ⟨0, by omega⟩) hspec.2.1
    cast (by rw [h0, h1]; rfl) (e₁.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
  have hgMorLoop_spec : ∀ (Y : G₂.Obj) (u : G₂.Hom Y Y),
      f.map 1 (mkChain1 (C := G₁.toCat) (gMorLoop Y u)) = mkChain1 (C := G₂.toCat) u := by
    intro Y u
    let e₁ := Classical.choose (hloop_surj Y u)
    have hspec := Classical.choose_spec (hloop_surj Y u)
    have heq : mkChain1 (C := G₁.toCat) (gMorLoop Y u) = e₁ := by
      have h0 : e₁.obj ⟨0, by omega⟩ = gObj Y := congrArg (fun σ => σ.obj ⟨0, by omega⟩) hspec.1
      have h1 : e₁.obj ⟨1, by omega⟩ = gObj Y := congrArg (fun σ => σ.obj ⟨0, by omega⟩) hspec.2.1
      refine catChain1_ext_const (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        (fun i => by match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1) ?_
      dsimp only [mkChain1, gMorLoop]
      rfl
    rw [heq]; exact hspec.2.2
  -- General `gMor` using `hs2 : IsSkeletal G₂`
  let gMor : ∀ {Y₁ Y₂ : G₂.Obj}, G₂.Hom Y₁ Y₂ → G₁.Hom (gObj Y₁) (gObj Y₂) :=
    fun {Y₁ Y₂} u =>
      have heq : Y₁ = Y₂ := hs2 Y₁ Y₂ u
      heq ▸ gMorLoop Y₁ (heq ▸ u)
  have hgMor_id : ∀ Y : G₂.Obj, gMor (G₂.id Y) = G₁.id (gObj Y) := by
    intro Y
    have h1 : f.map 1 (mkChain1 (C := G₁.toCat) (gMor (G₂.id Y))) =
        f.map 1 (mkChain1 (C := G₁.toCat) (G₁.id (gObj Y))) := by
      have hl : f.map 1 (mkChain1 (C := G₁.toCat) (gMor (G₂.id Y))) = mkChain1 (C := G₂.toCat) (G₂.id Y) :=
        hgMorLoop_spec Y (G₂.id Y)
      have hr : mkChain1 (C := G₁.toCat) (G₁.id (gObj Y)) = (nerve G₁).degen ⟨0, by omega⟩ (mkChain0 (gObj Y)) :=
        catChain1_ext_const (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun _ => rfl) rfl
      have hr2 : mkChain1 (C := G₂.toCat) (G₂.id Y) = (nerve G₂).degen ⟨0, by omega⟩ (mkChain0 Y) :=
        catChain1_ext_const (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun _ => rfl) rfl
      exact hl.trans (hr2.trans
        ((congrArg ((nerve G₂).degen ⟨0, by omega⟩) (chain0_ext (hgObj_right Y).symm)).trans
          ((f.map_degen ⟨0, by omega⟩ (mkChain0 (gObj Y))).symm.trans
            (congrArg (f.map 1) hr.symm))))
    exact mkChain1_inj (hinj1 _ _ h1)
  have hgMor_comp : ∀ {Y₁ Y₂ Y₃ : G₂.Obj} (v : G₂.Hom Y₂ Y₃) (u : G₂.Hom Y₁ Y₂),
      gMor (G₂.comp v u) = G₁.comp (gMor v) (gMor u) := by
    intro Y₁ Y₂ Y₃ v u
    have h12 : Y₁ = Y₂ := hs2 Y₁ Y₂ u
    have h23 : Y₂ = Y₃ := hs2 Y₂ Y₃ v
    subst h12; subst h23
    -- Build 2-simplex `τ` in `nerve G₁` with `0→1 = gMor u`, `1→2 = gMor v`, `0→2 = G₁.comp (gMor v) (gMor u)`
    let τ : (nerve G₁).S 2 :=
      { obj := fun _ => gObj Y₁
        mor := fun i j _ =>
          if i.val = 0 ∧ j.val = 1 then gMor u
          else if i.val = 1 ∧ j.val = 2 then gMor v
          else if i.val = 0 ∧ j.val = 2 then G₁.comp (gMor v) (gMor u)
          else G₁.id (gObj Y₁)
        mor_id := fun i => by
          match i with
          | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        mor_comp := fun i j k hij hjk => by
          have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
          rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩; rcases k with ⟨kv, _⟩
          dsimp only at hi hj hk hij hjk ⊢
          rcases iv with _ | _ | _ | _ <;> rcases jv with _ | _ | _ | _ <;> rcases kv with _ | _ | _ | _ <;>
            first | exact G₁.id_comp _ | exact G₁.comp_id _ | rfl | omega }
    have hface2 : (nerve G₁).face ⟨2, by omega⟩ τ = mkChain1 (C := G₁.toCat) (gMor u) :=
      catChain1_ext_const (fun _ => rfl) (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) rfl
    have hface0 : (nerve G₁).face ⟨0, by omega⟩ τ = mkChain1 (C := G₁.toCat) (gMor v) :=
      catChain1_ext_const (fun _ => rfl) (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) rfl
    have hface1 : (nerve G₁).face ⟨1, by omega⟩ τ = mkChain1 (C := G₁.toCat) (G₁.comp (gMor v) (gMor u)) :=
      catChain1_ext_const (fun _ => rfl) (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) rfl
    have hf2 : (nerve G₂).face ⟨2, by omega⟩ (f.map 2 τ) = mkChain1 (C := G₂.toCat) u := by
      rw [← f.map_face, hface2]; exact hgMorLoop_spec Y₁ u
    have hf0 : (nerve G₂).face ⟨0, by omega⟩ (f.map 2 τ) = mkChain1 (C := G₂.toCat) v := by
      rw [← f.map_face, hface0]; exact hgMorLoop_spec Y₁ v
    have hf1 : (nerve G₂).face ⟨1, by omega⟩ (f.map 2 τ) = mkChain1 (C := G₂.toCat) (G₂.comp v u) := by
      have hobj_τ : (f.map 2 τ).obj = fun _ => Y₁ := by
        funext i; rw [hfObj_eq 2 τ i]; exact hgObj_right Y₁
      generalize f.map 2 τ = τ₂ at hf2 hf0 hobj_τ ⊢
      cases τ₂ with | mk o m idm cm =>
      dsimp only at hobj_τ ⊢
      subst hobj_τ
      have hm01 : m ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) = u := by
        have h1 : mkChain1 (C := G₂.toCat) (m ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) =
            (nerve G₂).face ⟨2, by omega⟩ ⟨fun _ => Y₁, m, idm, cm⟩ :=
          catChain1_ext_const (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun _ => rfl) rfl
        exact mkChain1_inj (h1.trans hf2)
      have hm12 : m ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1) = v := by
        have h1 : mkChain1 (C := G₂.toCat) (m ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) =
            (nerve G₂).face ⟨0, by omega⟩ ⟨fun _ => Y₁, m, idm, cm⟩ :=
          catChain1_ext_const (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun _ => rfl) rfl
        exact mkChain1_inj (h1.trans hf0)
      exact catChain1_ext_const (X := Y₁) (fun _ => rfl) (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        (by
          change m ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2) = G₂.comp v u
          rw [← cm ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 1) (Nat.le_succ 1), hm01, hm12]; rfl)
    have hcomp_eq : f.map 1 (mkChain1 (C := G₁.toCat) (gMor (G₂.comp v u))) =
        f.map 1 (mkChain1 (C := G₁.toCat) (G₁.comp (gMor v) (gMor u))) := by
      rw [hgMorLoop_spec Y₁ (G₂.comp v u), ← hf1, ← f.map_face, hface1]
    exact mkChain1_inj (hinj1 _ _ hcomp_eq)
  -- Construct `g := nerveMap gObj gMor hgMor_id hgMor_comp`!
  let g : SSetMap (nerve G₂) (nerve G₁) := nerveMap gObj gMor hgMor_id hgMor_comp
  have hfg1 : ∀ e : (nerve G₂).S 1, f.map 1 (g.map 1 e) = e := by
    intro e
    have h01 : e.obj ⟨0, by omega⟩ = e.obj ⟨1, by omega⟩ :=
      hs2 _ _ (e.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
    cases e with | mk oe me ide ce =>
    dsimp only at h01
    generalize hY : oe ⟨0, by omega⟩ = Y at h01
    have hoe : oe = fun _ => Y := by
      funext i; match i with | ⟨0, _⟩ => exact hY | ⟨1, _⟩ => exact h01.symm
    subst hoe
    have he_eq : (⟨fun _ => Y, me, ide, ce⟩ : (nerve G₂).S 1) =
        mkChain1 (C := G₂.toCat) (me ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) :=
      catChain1_ext_const (fun _ => rfl) (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) rfl
    rw [he_eq]
    have hg_eq : g.map 1 (mkChain1 (C := G₂.toCat) (me ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))) =
        mkChain1 (C := G₁.toCat) (gMor (me ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))) :=
      catChain1_ext_const (X := gObj Y) (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) rfl
    rw [hg_eq]
    exact hgMorLoop_spec Y _
  have hgf1 : ∀ e : (nerve G₁).S 1, g.map 1 (f.map 1 e) = e :=
    fun e => hinj1 _ _ (hfg1 (f.map 1 e))
  -- Lift `hgf1` and `hfg1` to all dimensions `n` by induction on `n` (using `face` for `n ≥ 2`)!
  have hgf : ∀ n (x : (nerve G₁).S n), g.map n (f.map n x) = x := by
    intro n
    induction n with
    | zero =>
      intro x; apply chain0_ext
      dsimp only [g, nerveMap]
      rw [hfObj_eq 0 x ⟨0, by omega⟩]; exact hgObj_left _
    | succ m ih =>
      cases m with
      | zero => exact hgf1
      | succ m' =>
        intro x
        exact nerve_eq_of_faces (fun k => by rw [← g.map_face, ← f.map_face, ih])
  have hfg : ∀ n (y : (nerve G₂).S n), f.map n (g.map n y) = y := by
    intro n
    induction n with
    | zero =>
      intro y; apply chain0_ext
      rw [hfObj_eq 0 (g.map 0 y) ⟨0, by omega⟩]; exact hgObj_right _
    | succ m ih =>
      cases m with
      | zero => exact hfg1
      | succ m' =>
        intro y
        exact nerve_eq_of_faces (fun k => by rw [← f.map_face, ← g.map_face, ih])
  exact ⟨g, hgf, hfg⟩

/-! ### Part 2: Rezk Classification Diagram `rezkNerve C` -/

private lemma part2_rezk_path_lifting (C : SmallCat) :
    HasPathLifting (matching1 (rezkNerve C)) := by
  intro e₀ b hb
  rcases b with ⟨b₁, b₀⟩
  have hb₁ : (nerve (ChainGrpd C 0)).face ⟨1, by omega⟩ b₁ =
      ((rezkNerve C).hFace ⟨1, by omega⟩).map 0 e₀ := congrArg Prod.fst hb
  have hb₀ : (nerve (ChainGrpd C 0)).face ⟨1, by omega⟩ b₀ =
      ((rezkNerve C).hFace ⟨0, by omega⟩).map 0 e₀ := congrArg Prod.snd hb
  -- Extract the 1-chain `F := e₀.obj 0` and the two isomorphisms `α : F.obj 0 ≅ X₁`, `β : F.obj 1 ≅ Y₁`
  let F : CatChain C 1 := e₀.obj ⟨0, Nat.zero_lt_succ 0⟩
  let X₁ : C.Obj := (b₁.obj ⟨1, by omega⟩).obj ⟨0, by omega⟩
  let Y₁ : C.Obj := (b₀.obj ⟨1, by omega⟩).obj ⟨0, by omega⟩
  have hX₀ : (b₁.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩ = F.obj ⟨0, by omega⟩ :=
    congrArg (fun σ => (σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩) hb₁
  have hY₀ : (b₀.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩ = F.obj ⟨1, by omega⟩ :=
    congrArg (fun σ => (σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩) hb₀
  let α : CatIso C (F.obj ⟨0, by omega⟩) X₁ :=
    hX₀ ▸ (b₁.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).comp ⟨0, by omega⟩
  let β : CatIso C (F.obj ⟨1, by omega⟩) Y₁ :=
    hY₀ ▸ (b₀.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).comp ⟨0, by omega⟩
  let u : C.Hom (F.obj ⟨0, by omega⟩) (F.obj ⟨1, by omega⟩) :=
    F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)
  let F' : CatChain C 1 := mkChain1 (C.comp β.hom (C.comp u α.inv))
  let iso : ChainIso C 1 F F' :=
    { comp := fun i => match i with
        | ⟨0, _⟩ => α
        | ⟨1, _⟩ => β
      nat := fun i j hij => by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ =>
          rw [F.mor_id ⟨0, by omega⟩, F'.mor_id ⟨0, by omega⟩, C.comp_id, C.id_comp]
        | ⟨1, _⟩, ⟨1, _⟩ =>
          rw [F.mor_id ⟨1, by omega⟩, F'.mor_id ⟨1, by omega⟩, C.comp_id, C.id_comp]
        | ⟨0, _⟩, ⟨1, _⟩ =>
          change C.comp β.hom u = C.comp (C.comp β.hom (C.comp u α.inv)) α.hom
          rw [C.comp_assoc β.hom, C.comp_assoc u, α.inv_hom, C.comp_id]
        | ⟨1, _⟩, ⟨0, _⟩ => simp only at hij; omega }
  let e : ((rezkNerve C).level 1).S 1 := mkChain1 (C := (ChainGrpd C 1).toCat) iso
  have hchain1_eq : ∀ (σ τ : CatChain (ChainGrpd C 0).toCat 1)
      (h0 : σ.obj ⟨0, by omega⟩ = τ.obj ⟨0, by omega⟩)
      (h1 : σ.obj ⟨1, by omega⟩ = τ.obj ⟨1, by omega⟩)
      (hm : ∀ (ho : σ.obj = τ.obj),
        σ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) =
        ho ▸ τ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)),
      σ = τ := by
    intro σ τ h0 h1 hm
    have hobj : σ.obj = τ.obj := by
      funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
    apply catChain_ext hobj
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      cases σ with | mk o1 m1 id1 _ =>
      cases τ with | mk o2 m2 id2 _ =>
      dsimp only at hobj ⊢; subst hobj; exact (id1 ⟨0, by omega⟩).trans (id2 ⟨0, by omega⟩).symm
    | ⟨1, _⟩, ⟨1, _⟩ =>
      cases σ with | mk o1 m1 id1 _ =>
      cases τ with | mk o2 m2 id2 _ =>
      dsimp only at hobj ⊢; subst hobj; exact (id1 ⟨1, by omega⟩).trans (id2 ⟨1, by omega⟩).symm
    | ⟨0, _⟩, ⟨1, _⟩ => exact hm hobj
    | ⟨1, _⟩, ⟨0, _⟩ => simp only at hij; omega
  refine ⟨e, ?_, ?_⟩
  · apply chain0_ext
    change F = e₀.obj ⟨0, by omega⟩; rfl
  · apply Prod.ext
    · refine hchain1_eq _ _ ?_ ?_ ?_
      · exact chain0_ext hX₀.symm
      · exact chain0_ext rfl
      · intro hobj
        have hcomp_eq : ∀ (A B : CatChain C 0) (u₁ u₂ : ChainIso C 0 A B),
            u₁.comp ⟨0, by omega⟩ = u₂.comp ⟨0, by omega⟩ → u₁ = u₂ := by
          intro A B u₁ u₂ hc
          cases u₁; cases u₂; congr 1; funext a
          have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega); subst ha; exact hc
        apply hcomp_eq
        have : ∀ (σ τ : CatChain (ChainGrpd C 0).toCat 1) (ho : σ.obj = τ.obj)
            (h0 : (τ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩ = (σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩)
            (h1 : (τ.obj ⟨1, by omega⟩).obj ⟨0, by omega⟩ = (σ.obj ⟨1, by omega⟩).obj ⟨0, by omega⟩),
            (ho ▸ τ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).comp ⟨0, by omega⟩ =
            h0 ▸ h1 ▸ (τ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).comp ⟨0, by omega⟩ := by
          intro σ τ ho h0 h1; cases σ; cases τ; dsimp only at ho h0 h1 ⊢; subst ho; rfl
        rw [this _ _ hobj hX₀ rfl]
        rfl
    · refine hchain1_eq _ _ ?_ ?_ ?_
      · exact chain0_ext hY₀.symm
      · exact chain0_ext rfl
      · intro hobj
        have hcomp_eq : ∀ (A B : CatChain C 0) (u₁ u₂ : ChainIso C 0 A B),
            u₁.comp ⟨0, by omega⟩ = u₂.comp ⟨0, by omega⟩ → u₁ = u₂ := by
          intro A B u₁ u₂ hc
          cases u₁; cases u₂; congr 1; funext a
          have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega); subst ha; exact hc
        apply hcomp_eq
        have : ∀ (σ τ : CatChain (ChainGrpd C 0).toCat 1) (ho : σ.obj = τ.obj)
            (h0 : (τ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩ = (σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩)
            (h1 : (τ.obj ⟨1, by omega⟩).obj ⟨0, by omega⟩ = (σ.obj ⟨1, by omega⟩).obj ⟨0, by omega⟩),
            (ho ▸ τ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).comp ⟨0, by omega⟩ =
            h0 ▸ h1 ▸ (τ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)).comp ⟨0, by omega⟩ := by
          intro σ τ ho h0 h1; cases σ; cases τ; dsimp only at ho h0 h1 ⊢; subst ho; rfl
        rw [this _ _ hobj hY₀ rfl]
        rfl

private lemma part2_rezk_iso_homotopic (C : SmallCat) (σ : ((rezkNerve C).level 1).S 0)
    (hiso : ∃ inv : C.Hom ((σ.obj ⟨0, by omega⟩).obj ⟨1, by omega⟩)
                          ((σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩),
      C.comp inv ((σ.obj ⟨0, by omega⟩).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) =
        C.id ((σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩) ∧
      C.comp ((σ.obj ⟨0, by omega⟩).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) inv =
        C.id ((σ.obj ⟨0, by omega⟩).obj ⟨1, by omega⟩)) :
    ∃ (x : ((rezkNerve C).level 0).S 0),
      HomotRelBdry ((rezkNerve C).level 1) 0
        (((rezkNerve C).hDegen ⟨0, by omega⟩).map 0 x) σ := by
  rcases hiso with ⟨inv, hinv1, hinv2⟩
  let F := σ.obj ⟨0, by omega⟩
  let x : ((rezkNerve C).level 0).S 0 := mkChain0 (mkChain0 (F.obj ⟨0, by omega⟩))
  let F₀ : CatChain C 1 := (((rezkNerve C).hDegen ⟨0, by omega⟩).map 0 x).obj ⟨0, by omega⟩
  let iso : ChainIso C 1 F₀ F :=
    { comp := fun i => match i with
        | ⟨0, _⟩ => (Core C).id (F.obj ⟨0, by omega⟩)
        | ⟨1, _⟩ => ⟨F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1), inv, hinv1, hinv2⟩
      nat := fun i j hij => by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ =>
          rw [F₀.mor_id ⟨0, by omega⟩, F.mor_id ⟨0, by omega⟩, C.comp_id, C.id_comp]
        | ⟨1, _⟩, ⟨1, _⟩ =>
          rw [F₀.mor_id ⟨1, by omega⟩, F.mor_id ⟨1, by omega⟩, C.comp_id, C.id_comp]
        | ⟨0, _⟩, ⟨1, _⟩ =>
          change C.comp (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (C.id (F.obj ⟨0, by omega⟩)) =
            C.comp (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (C.id (F.obj ⟨0, by omega⟩))
          rfl
        | ⟨1, _⟩, ⟨0, _⟩ => simp only at hij; omega }
  refine ⟨x, mkChain1 (C := (ChainGrpd C 1).toCat) iso, ?_, ?_⟩
  · apply chain0_ext; rfl
  · apply chain0_ext; rfl

/-! ### Part 3: Universal Reedy-Fibrancy Obstruction -/

private lemma part3a_obstruction (M₀ M₁ : SSet) (d₀ d₁ : SSetMap M₁ M₀) (s₀ : SSetMap M₀ M₁)
    (hd0 : ∀ n x, d₀.map n (s₀.map n x) = x)
    (hd1 : ∀ n x, d₁.map n (s₀.map n x) = x)
    (hiso : IsSSetIso s₀)
    (hloop : ∃ (x : M₀.S 0) (γ : M₀.S 1),
      M₀.face ⟨1, by omega⟩ γ = x ∧
      M₀.face ⟨0, by omega⟩ γ = x ∧
      γ ≠ M₀.degen ⟨0, by omega⟩ x) :
    ¬ HasPathLifting (SSetMap.pair d₁ d₀) := by
  intro hlift
  rcases hiso with ⟨t, hts, hst⟩
  rcases hloop with ⟨x, γ, hγ1, _, hγne⟩
  have hb : (M₀.prod M₀).face ⟨1, by omega⟩ (M₀.degen ⟨0, by omega⟩ x, γ) =
      (SSetMap.pair d₁ d₀).map 0 (s₀.map 0 x) := by
    apply Prod.ext
    · change M₀.face ⟨1, by omega⟩ (M₀.degen ⟨0, by omega⟩ x) = d₁.map 0 (s₀.map 0 x)
      rw [M₀.face1_degen0, hd1]
    · change M₀.face ⟨1, by omega⟩ γ = d₀.map 0 (s₀.map 0 x)
      rw [hγ1, hd0]
  rcases hlift (s₀.map 0 x) (M₀.degen ⟨0, by omega⟩ x, γ) hb with ⟨e, _, he⟩
  have he1 : d₁.map 1 e = M₀.degen ⟨0, by omega⟩ x := congrArg Prod.fst he
  have he0 : d₀.map 1 e = γ := congrArg Prod.snd he
  have h1 : t.map 1 e = M₀.degen ⟨0, by omega⟩ x := by
    rw [← hd1 1 (t.map 1 e), hst 1 e, he1]
  have h0 : t.map 1 e = γ := by
    rw [← hd0 1 (t.map 1 e), hst 1 e, he0]
  exact hγne (h0.symm.trans h1)

private lemma part3b_bz2_minimal : IsMinimalKan (nerve BZ2) :=
  (part1a_minimal_iff_skeletal BZ2).mpr (fun _ _ _ => rfl)

private lemma part3c_rezk_bz2_not_minimal : ¬ IsMinimalKan ((rezkNerve BZ2.toCat).level 1) := by
  change ¬ IsMinimalKan (nerve (ChainGrpd BZ2.toCat 1))
  rw [part1a_minimal_iff_skeletal (ChainGrpd BZ2.toCat 1)]
  intro hskel
  let F : CatChain BZ2.toCat 1 := mkChain1 (C := BZ2.toCat) (X := ()) (Y := ()) false
  let G : CatChain BZ2.toCat 1 := mkChain1 (C := BZ2.toCat) (X := ()) (Y := ()) true
  let iso : ChainIso BZ2.toCat 1 F G :=
    { comp := fun i => match i with
        | ⟨0, _⟩ => ⟨false, false, rfl, rfl⟩
        | ⟨1, _⟩ => ⟨true, true, rfl, rfl⟩
      nat := fun i j hij => by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => rfl
        | ⟨1, _⟩, ⟨0, _⟩ => simp only at hij; omega }
  have hFG : F = G := hskel F G iso
  have hmor := congrArg (fun σ => σ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) hFG
  exact Bool.noConfusion hmor

private lemma part3d_bz2_no_reedy (M₁ : SSet) (d₀ d₁ : SSetMap M₁ (nerve BZ2))
    (s₀ : SSetMap (nerve BZ2) M₁)
    (hd0 : ∀ n x, d₀.map n (s₀.map n x) = x)
    (hd1 : ∀ n x, d₁.map n (s₀.map n x) = x)
    (hiso : IsSSetIso s₀) :
    ¬ HasPathLifting (SSetMap.pair d₁ d₀) := by
  apply part3a_obstruction (nerve BZ2) M₁ d₀ d₁ s₀ hd0 hd1 hiso
  refine ⟨mkChain0 (C := BZ2.toCat) (), mkChain1 (C := BZ2.toCat) (X := ()) (Y := ()) true, ?_, ?_, ?_⟩
  · apply chain0_ext; rfl
  · apply chain0_ext; rfl
  · intro h
    have hmor := congrArg (fun σ => σ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) h
    exact Bool.noConfusion hmor

/-! ### Part 4: Positive Levelwise Minimal Replacement `constMinimal G` -/

private lemma part4_constMinimal (G : SmallGrpd) (hskel : IsSkeletal G) (p : Nat) :
    IsMinimalKan ((constMinimal G).level p) ∧
    ∃ (ι : SSetMap ((constMinimal G).level p) ((rezkNerve G.toCat).level p))
      (r : SSetMap ((rezkNerve G.toCat).level p) ((constMinimal G).level p)),
      (∀ n x, r.map n (ι.map n x) = x) ∧
      NerveHomotopic (SSetMap.comp ι r) (SSetMap.id ((rezkNerve G.toCat).level p)) := by
  refine ⟨(part1a_minimal_iff_skeletal G).mpr hskel, ?_⟩
  let constChain (X : G.Obj) : CatChain G.toCat p :=
    { obj := fun _ => X
      mor := fun _ _ _ => G.id X
      mor_id := fun _ => rfl
      mor_comp := fun _ _ _ _ _ => G.id_comp (G.id X) }
  let ι : SSetMap (nerve G) (nerve (ChainGrpd G.toCat p)) :=
    nerveMap constChain
      (fun {X Y} f =>
        { comp := fun _ => ⟨f, G.inv f, G.inv_comp f, G.comp_inv f⟩
          nat := fun _ _ _ => (G.comp_id f).trans (G.id_comp f).symm })
      (fun X => by
        congr 1; funext i; dsimp only [Core, SmallGrpd.toCat]
        have hinv : G.inv (G.id X) = G.id X := by
          have := G.comp_inv (G.id X); rwa [G.id_comp] at this
        congr 1)
      (fun {X Y Z} g f => by
        congr 1; funext i; dsimp only [Core, SmallGrpd.toCat]
        have hinv : G.inv (G.comp g f) = G.comp (G.inv f) (G.inv g) := by
          have h1 : G.comp (G.inv (G.comp g f)) (G.comp (G.comp g f) (G.comp (G.inv f) (G.inv g))) =
              G.comp (G.inv (G.comp g f)) (G.id Z) := by
            congr 1
            rw [G.comp_assoc, ← G.comp_assoc f (G.inv f), G.comp_inv, G.id_comp, G.comp_inv]
          rw [← G.comp_assoc, G.inv_comp, G.id_comp, G.comp_id] at h1
          exact h1.symm
        congr 1)
  let r : SSetMap (nerve (ChainGrpd G.toCat p)) (nerve G) :=
    nerveMap (fun F => F.obj ⟨0, Nat.zero_lt_succ p⟩)
      (fun α => (α.comp ⟨0, Nat.zero_lt_succ p⟩).hom)
      (fun _ => rfl)
      (fun _ _ => rfl)
  refine ⟨ι, r, ?_, ?_⟩
  · intro n x
    cases x; rfl
  · intro σ
    let F : CatChain G.toCat p := σ.obj ⟨0, Nat.zero_lt_succ 0⟩
    let F₀ : CatChain G.toCat p := constChain (F.obj ⟨0, Nat.zero_lt_succ p⟩)
    let iso : ChainIso G.toCat p F₀ F :=
      { comp := fun i =>
          let u := F.mor ⟨0, Nat.zero_lt_succ p⟩ i (Nat.zero_le i.val)
          ⟨u, G.inv u, G.inv_comp u, G.comp_inv u⟩
        nat := fun i j hij =>
          (G.comp_id _).trans (F.mor_comp ⟨0, Nat.zero_lt_succ p⟩ i j (Nat.zero_le _) hij).symm }
    refine ⟨mkChain1 (C := (ChainGrpd G.toCat p).toCat) iso, ?_, ?_⟩
    · apply chain0_ext; rfl
    · apply chain0_ext; rfl

/-! ### Part 5: Positive Reedy-Fibrant Case (Discrete-Core Categories) -/

private lemma part5a_discrete_core (C : SmallCat) (hdisc : IsDiscreteGrpd (Core C)) :
    (∀ p : Nat, IsMinimalKan ((rezkNerve C).level p)) ∧
    HasPathLifting (matching1 (rezkNerve C)) := by
  refine ⟨fun p => (part1a_minimal_iff_skeletal (ChainGrpd C p)).mpr ?_, part2_rezk_path_lifting C⟩
  intro F G α
  have hobj : F.obj = G.obj := by
    funext i
    exact hdisc.1 (F.obj i) (G.obj i) (α.comp i)
  apply catChain_ext hobj
  intro i j hij
  cases F with | mk oF mF idF _ =>
  cases G with | mk oG mG idG _ =>
  dsimp only at hobj ⊢; subst hobj
  have hi : α.comp i = (Core C).id (oF i) := hdisc.2 (oF i) (α.comp i)
  have hj : α.comp j = (Core C).id (oF j) := hdisc.2 (oF j) (α.comp j)
  have hnat := α.nat i j hij
  rw [hi, hj] at hnat
  dsimp only [Core] at hnat
  rw [C.id_comp, C.comp_id] at hnat
  exact hnat

private lemma part5b_walking_arrow_discrete : IsDiscreteGrpd (Core WalkingArrow) := by
  constructor
  · intro X Y f
    rcases f with ⟨⟨hf⟩, ⟨hi⟩, _, _⟩
    cases X <;> cases Y
    · rfl
    · rcases hi with h | h <;> cases h
    · rcases hf with h | h <;> cases h
    · rfl
  · intro X f
    rcases f with ⟨⟨hf⟩, ⟨hi⟩, _, _⟩
    rfl

end OMA.P_mo_307192

theorem OMA.solution : type_of% @OMA.S_mo_307192.main :=
  ⟨⟨OMA.P_mo_307192.part1a_minimal_iff_skeletal,
    OMA.P_mo_307192.part1b_rigidity⟩,
   fun C => ⟨OMA.P_mo_307192.part2_rezk_path_lifting C,
             OMA.P_mo_307192.part2_rezk_iso_homotopic C⟩,
   ⟨OMA.P_mo_307192.part3a_obstruction,
    OMA.P_mo_307192.part3b_bz2_minimal,
    OMA.P_mo_307192.part3c_rezk_bz2_not_minimal,
    OMA.P_mo_307192.part3d_bz2_no_reedy⟩,
   OMA.P_mo_307192.part4_constMinimal,
   ⟨OMA.P_mo_307192.part5a_discrete_core,
    OMA.P_mo_307192.part5b_walking_arrow_discrete,
    (OMA.P_mo_307192.part5a_discrete_core _ OMA.P_mo_307192.part5b_walking_arrow_discrete).1,
    (OMA.P_mo_307192.part5a_discrete_core _ OMA.P_mo_307192.part5b_walking_arrow_discrete).2⟩⟩
