import OMAStatements.S_mo_311789

open OMA.S_mo_311789

namespace OMA.P_mo_311789

theorem transFac (C : Cat) (I : TransfiniteIndex) (S : HirschhornSystem C I) {y a : I.Idx}
    (hya : I.le y a) (gy : C.Hom (S.V.obj y) (S.Z.obj y))
    (hgy : C.comp (S.u y) gy = C.comp (S.retr y) (S.j y)) :
    C.comp (S.u a) (C.comp (S.Z.trans hya) gy) =
      C.comp (S.retr a) (C.comp (S.j a) (S.V.trans hya)) := by
  calc C.comp (S.u a) (C.comp (S.Z.trans hya) gy)
      = C.comp (C.comp (S.u a) (S.Z.trans hya)) gy := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp (S.X.trans hya) (S.u y)) gy := by rw [S.u_nat]
    _ = C.comp (S.X.trans hya) (C.comp (S.retr y) (S.j y)) := by rw [C.comp_assoc, hgy]
    _ = C.comp (C.comp (S.retr a) (S.Xtilde.trans hya)) (S.j y) := by
        rw [S.retr_nat, C.comp_assoc]
    _ = C.comp (S.retr a) (C.comp (S.j a) (S.V.trans hya)) := by rw [S.j_nat, C.comp_assoc]

theorem innerFac (C : Cat) {Xt_b Xt_a V_b V_a codT Za Xa : C.Obj}
    (τ : C.Hom Xt_b Xt_a) (jb : C.Hom V_b Xt_b) (ja : C.Hom V_a Xt_a) (phiT : C.Hom codT Xt_a)
    (P : InnerICellPresentation C τ jb ja phiT)
    (ua : C.Hom Za Xa) (hua : IsMono C ua) (ra : C.Hom Xt_a Xa)
    (wb : C.Hom V_b Za) (hwb : C.comp ua wb = C.comp ra (C.comp τ jb))
    (wc : C.Hom codT Za) (hwc : C.comp ua wc = C.comp ra phiT) :
    ∃ w : C.Hom V_a Za, C.comp ua w = C.comp ra ja := by
  have natE : ∀ {y d : P.J.Idx} (hyd : P.J.le y d),
      C.comp (P.xtSeq.trans (P.le_top d)) (C.comp (P.incl d) (P.vSeq.trans hyd)) =
        C.comp (P.xtSeq.trans (P.le_top y)) (P.incl y) := by
    intro y d hyd
    rw [P.incl_nat, ← C.comp_assoc, P.xtSeq.trans_comp]
  have key : ∀ ξ, ∃ w : C.Hom (P.vSeq.obj ξ) Za,
      C.comp ua w = C.comp ra (C.comp P.xtEnd (C.comp (P.xtSeq.trans (P.le_top ξ)) (P.incl ξ))) := by
    intro ξ
    refine WellFounded.induction (C := fun ξ => ∃ w : C.Hom (P.vSeq.obj ξ) Za,
      C.comp ua w = C.comp ra (C.comp P.xtEnd (C.comp (P.xtSeq.trans (P.le_top ξ)) (P.incl ξ))))
      P.J.wf ξ ?_
    intro ξ ih
    match hk : P.J.classify ξ with
    | .zero hξ =>
      subst hξ
      refine ⟨C.comp wb P.startIsoV_inv, ?_⟩
      calc C.comp ua (C.comp wb P.startIsoV_inv)
          = C.comp (C.comp ua wb) P.startIsoV_inv := (C.comp_assoc _ _ _).symm
        _ = C.comp (C.comp ra (C.comp τ jb)) P.startIsoV_inv := by rw [hwb]
        _ = C.comp (C.comp ra (C.comp P.xtEnd (C.comp (P.xtSeq.trans (P.le_top P.J.zero))
              (C.comp (P.incl P.J.zero) P.startIsoV)))) P.startIsoV_inv := by rw [P.start_compat]
        _ = _ := by simp only [C.comp_assoc, P.startIsoV_lr, C.comp_id]
    | .succ ξ' hlt' =>
      obtain ⟨w', hw'⟩ := ih ξ' hlt'
      have hn := natE (P.J.le_of_lt hlt')
      rcases P.step ξ ξ' hlt' hk with ⟨inv, linv, rinv⟩ |
        ⟨cD, cC, cM, aV, cV, po, cInD, istep, icell⟩
      · refine ⟨C.comp w' inv, ?_⟩
        calc C.comp ua (C.comp w' inv) = C.comp (C.comp ua w') inv := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp ra (C.comp P.xtEnd (C.comp (P.xtSeq.trans (P.le_top ξ'))
                (P.incl ξ')))) inv := by rw [hw']
          _ = C.comp (C.comp ra (C.comp P.xtEnd (C.comp (P.xtSeq.trans (P.le_top ξ))
                (C.comp (P.incl ξ) (P.vSeq.trans (P.J.le_of_lt hlt')))))) inv := by rw [hn]
          _ = _ := by simp only [C.comp_assoc, rinv, C.comp_id]
      · have compat : C.comp w' aV = C.comp (C.comp wc cInD) cM := by
          refine hua _ _ ?_
          calc C.comp ua (C.comp w' aV)
              = C.comp (C.comp ua w') aV := (C.comp_assoc _ _ _).symm
            _ = C.comp (C.comp ra (C.comp P.xtEnd (C.comp (P.xtSeq.trans (P.le_top ξ))
                  (C.comp (P.incl ξ) (P.vSeq.trans (P.J.le_of_lt hlt')))))) aV := by rw [hw', hn]
            _ = C.comp ra (C.comp (C.comp (C.comp P.xtEnd (P.xtSeq.trans (P.le_top ξ)))
                  (C.comp (P.incl ξ) cV)) cM) := by simp only [C.comp_assoc, po.comm]
            _ = C.comp ra (C.comp (C.comp phiT cInD) cM) := by rw [icell]
            _ = C.comp ua (C.comp (C.comp wc cInD) cM) := by simp only [← C.comp_assoc, hwc]
        refine ⟨po.desc w' (C.comp wc cInD) compat, ?_⟩
        apply po.uniq
        · calc C.comp (C.comp ua (po.desc w' (C.comp wc cInD) compat)) (P.vSeq.trans (P.J.le_of_lt hlt'))
              = C.comp ua w' := by rw [C.comp_assoc, po.fac_left]
            _ = _ := by rw [hw', ← hn]; simp only [C.comp_assoc]
        · calc C.comp (C.comp ua (po.desc w' (C.comp wc cInD) compat)) cV
              = C.comp (C.comp ua wc) cInD := by simp only [C.comp_assoc, po.fac_right]
            _ = C.comp (C.comp ra phiT) cInD := by rw [hwc]
            _ = _ := by simp only [C.comp_assoc]; rw [← icell]; simp only [C.comp_assoc]
    | .limit =>
      have hcol := P.limitColimit ξ hk
      obtain ⟨w, hw⟩ : ∃ w : ∀ y, P.J.lt y ξ → C.Hom (P.vSeq.obj y) Za, ∀ y hy,
          C.comp ua (w y hy) = C.comp ra (C.comp P.xtEnd
            (C.comp (P.xtSeq.trans (P.le_top y)) (P.incl y))) :=
        ⟨fun y hy => Classical.choose (ih y hy), fun y hy => Classical.choose_spec (ih y hy)⟩
      have compat : ∀ {y d} (hyd : P.J.le y d) (hd : P.J.lt d ξ),
          C.comp (w d hd) (P.vSeq.trans hyd) = w y (P.J.lt_of_le_of_lt hyd hd) := by
        intro y d hyd hd
        refine hua _ _ ?_
        calc C.comp ua (C.comp (w d hd) (P.vSeq.trans hyd))
            = C.comp (C.comp ua (w d hd)) (P.vSeq.trans hyd) := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp ra (C.comp P.xtEnd (C.comp (P.xtSeq.trans (P.le_top d))
                (P.incl d)))) (P.vSeq.trans hyd) := by rw [hw d hd]
          _ = C.comp ra (C.comp P.xtEnd (C.comp (P.xtSeq.trans (P.le_top y)) (P.incl y))) := by
              simp only [C.comp_assoc]; rw [natE hyd]
          _ = C.comp ua (w y _) := (hw y _).symm
      refine ⟨hcol.desc w compat, ?_⟩
      apply hcol.uniq
      intro y hy
      calc C.comp (C.comp ua (hcol.desc w compat)) (P.vSeq.trans (P.J.le_of_lt hy))
          = C.comp ua (w y hy) := by rw [C.comp_assoc, hcol.fac w compat y hy]
        _ = _ := by rw [hw y hy]; simp only [C.comp_assoc]; rw [natE (P.J.le_of_lt hy)]
  obtain ⟨w, hw⟩ := key P.top
  refine ⟨C.comp w P.endIsoV_inv, ?_⟩
  have etop : P.xtSeq.trans (P.le_top P.top) = C.id (P.xtSeq.obj P.top) := P.xtSeq.trans_refl _
  calc C.comp ua (C.comp w P.endIsoV_inv) = C.comp (C.comp ua w) P.endIsoV_inv :=
        (C.comp_assoc _ _ _).symm
    _ = C.comp ra (C.comp P.xtEnd (C.comp (P.incl P.top) P.endIsoV_inv)) := by
        rw [hw, etop]; simp only [C.comp_assoc, C.id_comp]
    _ = C.comp ra ja := by rw [P.end_compat]

theorem part1 : ∀ (C : Cat) (I : TransfiniteIndex) (S : HirschhornSystem C I),
      CoversUsedCells C I S →
      ∃ f : ∀ a : I.Idx, C.Hom (S.V.obj a) (S.Z.obj a),
        (∀ a, C.comp (S.u a) (f a) = C.comp (S.retr a) (S.j a)) ∧
        (∀ {a b} (h : I.le a b),
          C.comp (f b) (S.V.trans h) = C.comp (S.Z.trans h) (f a)) ∧
        (∀ a (g : C.Hom (S.V.obj a) (S.Z.obj a)),
          C.comp (S.u a) g = C.comp (S.retr a) (S.j a) → g = f a) := by
  intro C I S hcov
  have key : ∀ a, ∃ g : C.Hom (S.V.obj a) (S.Z.obj a),
      C.comp (S.u a) g = C.comp (S.retr a) (S.j a) := by
    intro a
    refine WellFounded.induction (C := fun a => ∃ g : C.Hom (S.V.obj a) (S.Z.obj a),
      C.comp (S.u a) g = C.comp (S.retr a) (S.j a)) I.wf a ?_
    intro a ih
    match hk : I.classify a with
    | .zero ha =>
      subst ha
      exact ⟨C.comp S.zeroIsoZ (C.comp (S.retr I.zero) (S.j I.zero)), by
        rw [← C.comp_assoc (S.u I.zero) S.zeroIsoZ, S.zeroIsoZ_compat, C.id_comp]⟩
    | .succ b hlt =>
      obtain ⟨gb, hgb⟩ := ih b hlt
      have hwb := transFac C I S (I.le_of_lt hlt) gb hgb
      match hv : S.vStep a b hlt hk with
      | .noCells inv linv rinv =>
        refine ⟨C.comp (C.comp (S.Z.trans (I.le_of_lt hlt)) gb) inv, ?_⟩
        calc C.comp (S.u a) (C.comp (C.comp (S.Z.trans (I.le_of_lt hlt)) gb) inv)
            = C.comp (C.comp (S.u a) (C.comp (S.Z.trans (I.le_of_lt hlt)) gb)) inv :=
              (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp (S.retr a) (C.comp (S.j a) (S.V.trans (I.le_of_lt hlt)))) inv := by
              rw [hwb]
          _ = C.comp (S.retr a) (S.j a) := by simp only [C.comp_assoc, rinv, C.comp_id]
      | .hasCells P =>
        have hz : S.inZ a b hlt hk := hcov a b hlt hk (by rw [hv]; exact True.intro)
        have hwb' : C.comp (S.u a) (C.comp (S.Z.trans (I.le_of_lt hlt)) gb) =
            C.comp (S.retr a) (C.comp (S.Xtilde.trans (I.le_of_lt hlt)) (S.j b)) := by
          rw [hwb, S.j_nat]
        have hwc : C.comp (S.u a) (C.comp (S.zCellMap a b hlt hk hz) (S.rStep a b hlt hk).q) =
            C.comp (S.retr a) (S.rStep a b hlt hk).phiTilde := by
          rw [← C.comp_assoc (S.u a), S.zCellMap_compat, (S.rStep a b hlt hk).retr_cell]
        exact innerFac C _ (S.j b) (S.j a) _ P (S.u a) (S.u_mono a) (S.retr a) _ hwb' _ hwc
    | .limit =>
      have hcol := S.vLimit a hk
      obtain ⟨g, hg⟩ : ∃ g : ∀ y, I.lt y a → C.Hom (S.V.obj y) (S.Z.obj y), ∀ y hy,
          C.comp (S.u y) (g y hy) = C.comp (S.retr y) (S.j y) :=
        ⟨fun y hy => Classical.choose (ih y hy), fun y hy => Classical.choose_spec (ih y hy)⟩
      obtain ⟨c, hc⟩ : ∃ c : ∀ y, I.lt y a → C.Hom (S.V.obj y) (S.Z.obj a), ∀ y hy,
          C.comp (S.u a) (c y hy) =
            C.comp (S.retr a) (C.comp (S.j a) (S.V.trans (I.le_of_lt hy))) :=
        ⟨fun y hy => C.comp (S.Z.trans (I.le_of_lt hy)) (g y hy),
          fun y hy => transFac C I S _ (g y hy) (hg y hy)⟩
      have compat : ∀ {y d} (hyd : I.le y d) (hd : I.lt d a),
          C.comp (c d hd) (S.V.trans hyd) = c y (I.lt_of_le_of_lt hyd hd) := by
        intro y d hyd hd
        refine S.u_mono a _ _ ?_
        calc C.comp (S.u a) (C.comp (c d hd) (S.V.trans hyd))
            = C.comp (C.comp (S.u a) (c d hd)) (S.V.trans hyd) := (C.comp_assoc _ _ _).symm
          _ = C.comp (S.retr a) (C.comp (S.j a)
                (C.comp (S.V.trans (I.le_of_lt hd)) (S.V.trans hyd))) := by
              rw [hc d hd]; simp only [C.comp_assoc]
          _ = C.comp (S.retr a) (C.comp (S.j a)
                (S.V.trans (I.le_of_lt (I.lt_of_le_of_lt hyd hd)))) := by rw [S.V.trans_comp]
          _ = C.comp (S.u a) (c y _) := (hc y _).symm
      refine ⟨hcol.desc c compat, ?_⟩
      apply hcol.uniq
      intro y hy
      calc C.comp (C.comp (S.u a) (hcol.desc c compat)) (S.V.trans (I.le_of_lt hy))
          = C.comp (S.u a) (c y hy) := by rw [C.comp_assoc, hcol.fac c compat y hy]
        _ = _ := by rw [hc y hy]; simp only [C.comp_assoc]
  obtain ⟨f, hf⟩ : ∃ f : ∀ a, C.Hom (S.V.obj a) (S.Z.obj a),
      ∀ a, C.comp (S.u a) (f a) = C.comp (S.retr a) (S.j a) :=
    ⟨fun a => Classical.choose (key a), fun a => Classical.choose_spec (key a)⟩
  refine ⟨f, hf, ?_, ?_⟩
  · intro a b h
    refine S.u_mono b _ _ ?_
    calc C.comp (S.u b) (C.comp (f b) (S.V.trans h))
        = C.comp (C.comp (S.u b) (f b)) (S.V.trans h) := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp (S.retr b) (S.j b)) (S.V.trans h) := by rw [hf b]
      _ = _ := by rw [C.comp_assoc]; exact (transFac C I S h _ (hf a)).symm
  · intro a g hg
    exact S.u_mono a _ _ (hg.trans (hf a).symm)

/-! Counterexample -/

def elim0' {α : Sort _} (x : Fin 0) : α := absurd x.isLt (Nat.not_lt_zero _)

abbrev fin2Index : TransfiniteIndex where
  Idx := Fin 2
  lt a b := a.val < b.val
  le a b := a.val ≤ b.val
  wf := InvImage.wf (fun a : Fin 2 => a.val) Nat.lt_wfRel.wf
  le_refl _ := Nat.le_refl _
  le_trans h1 h2 := Nat.le_trans h1 h2
  le_of_lt h := Nat.le_of_lt h
  lt_of_le_of_lt h1 h2 := Nat.lt_of_le_of_lt h1 h2
  zero := ⟨0, by decide⟩
  zero_le _ := Nat.zero_le _
  classify a :=
    match a with
    | ⟨0, _⟩ => StageKind.zero rfl
    | ⟨1, _⟩ => StageKind.succ ⟨0, by decide⟩ Nat.zero_lt_one

theorem fin2_not_limit (η : Fin 2) (h : fin2Index.classify η = StageKind.limit) : False := by
  match η, h with
  | ⟨0, _⟩, h => cases h
  | ⟨1, _⟩, h => cases h

theorem fin3_not_limit (η : Fin 3) (h : fin3Index.classify η = StageKind.limit) : False := by
  match η, h with
  | ⟨0, _⟩, h => cases h
  | ⟨1, _⟩, h => cases h
  | ⟨2, _⟩, h => cases h

def finSeq (I : TransfiniteIndex) (n : I.Idx → Nat) (hn : ∀ {a b}, I.le a b → n a ≤ n b) :
    TransfiniteSeq FinSetCat I where
  obj := n
  trans h := Fin.castLE (hn h)
  trans_refl _ := rfl
  trans_comp _ _ := rfl

def Xs : TransfiniteSeq FinSetCat fin3Index :=
  finSeq fin3Index (fun a => Fin.val a) (fun h => h)

def Zs : TransfiniteSeq FinSetCat fin3Index :=
  finSeq fin3Index (fun _ => 0) (fun _ => Nat.le_refl 0)

def inObj (b a : Fin 3) (ξ : Fin 2) : Nat := if ξ.val = 0 then b.val else a.val

theorem inObj_mono (b a : Fin 3) (hba : b.val < a.val) {ξ η : Fin 2} (h : ξ.val ≤ η.val) :
    inObj b a ξ ≤ inObj b a η := by
  unfold inObj; split <;> split <;> omega

theorem inObj_le (b a : Fin 3) (hba : b.val < a.val) (ξ : Fin 2) : inObj b a ξ ≤ a.val := by
  unfold inObj; split <;> omega

theorem inObj_zero (b a : Fin 3) : inObj b a ⟨0, by decide⟩ = b.val := by simp [inObj]

theorem inObj_one (b a : Fin 3) : inObj b a ⟨1, by decide⟩ = a.val := by simp [inObj]

def inSeq (b a : Fin 3) (hba : b.val < a.val) : TransfiniteSeq FinSetCat fin2Index :=
  finSeq fin2Index (inObj b a) (fun h => inObj_mono b a hba h)

def idPushout {m n : Nat} (σ : FinSetCat.Hom m n) :
    PushoutSquare FinSetCat (FinSetCat.id m) σ σ (FinSetCat.id n) where
  comm := rfl
  desc _ v _ := v
  fac_left _ _ h := h.symm
  fac_right _ _ _ := rfl
  uniq _ _ _ h := h

def kCell {m n : Nat} (σ : FinSetCat.Hom m n) : KCellStep FinSetCat σ where
  dom := m
  cod := n
  cell := σ
  attach := FinSetCat.id m
  cellMap := FinSetCat.id n
  pushout := idPushout σ

def rCell {m n : Nat} (σ : FinSetCat.Hom m n) :
    RetractCellData FinSetCat (kCell σ) (FinSetCat.id n) where
  codTilde := n
  q := FinSetCat.id n
  phiTilde := FinSetCat.id n
  retr_cell := rfl

def innerPres (b a : Fin 3) (hba : fin3Index.lt b a) :
    InnerICellPresentation FinSetCat (Xs.trans (fin3Index.le_of_lt hba))
      (FinSetCat.id (Xs.obj b)) (FinSetCat.id (Xs.obj a)) (FinSetCat.id (Xs.obj a)) where
  J := fin2Index
  top := ⟨1, by decide⟩
  le_top ξ := Nat.le_of_lt_succ ξ.isLt
  xtSeq := inSeq b a hba
  vSeq := inSeq b a hba
  incl _ := FinSetCat.id _
  incl_nat _ := rfl
  startIsoV := Fin.castLE (Nat.le_of_eq (inObj_zero b a).symm)
  startIsoV_inv := Fin.castLE (Nat.le_of_eq (inObj_zero b a))
  startIsoV_lr := rfl
  startIsoV_rl := rfl
  endIsoV := Fin.castLE (inObj_le b a hba ⟨1, by decide⟩)
  endIsoV_inv := Fin.castLE (Nat.le_of_eq (inObj_one b a).symm)
  endIsoV_lr := rfl
  endIsoV_rl := rfl
  xtEnd := Fin.castLE (inObj_le b a hba ⟨1, by decide⟩)
  start_compat := rfl
  end_compat := rfl
  step ξ ξ' h _ := InnerICellStep.attached (inObj b a ξ') (inObj b a ξ)
    ((inSeq b a hba).trans (fin2Index.le_of_lt h)) (FinSetCat.id _) (FinSetCat.id _)
    (idPushout _) (Fin.castLE (inObj_le b a hba ξ)) rfl rfl
  limitColimit η hη := (fin2_not_limit η hη).elim

def cex : HirschhornSystem FinSetCat fin3Index where
  X := Xs
  Xtilde := Xs
  Z := Zs
  V := Xs
  sect _ := FinSetCat.id _
  retr _ := FinSetCat.id _
  retr_sect _ := rfl
  retr_nat _ := rfl
  u _ := fun x => elim0' x
  u_mono _ := fun f _ _ => funext fun x => elim0' (f x)
  u_nat _ := funext fun x => elim0' x
  j _ := FinSetCat.id _
  j_nat _ := rfl
  zeroIsoZ := fun x => elim0' x
  zeroIsoZ_compat := funext fun x => elim0' x
  kStep _ _ h _ := kCell (Xs.trans (fin3Index.le_of_lt h))
  rStep _ _ h _ := rCell (Xs.trans (fin3Index.le_of_lt h))
  inZ _ _ _ _ := False
  zCellMap _ _ _ _ hz := hz.elim
  zCellMap_compat _ _ _ _ hz := hz.elim
  vStep a b h _ := OuterVStep.hasCells (innerPres b a h)
  vLimit μ hμ := (fin3_not_limit μ hμ).elim

theorem notCov : ¬ CoversUsedCells FinSetCat fin3Index cex := by
  intro hc
  exact hc ⟨1, by decide⟩ ⟨0, by decide⟩ Nat.zero_lt_one rfl True.intro

theorem noF : ¬ ∃ f : FinSetCat.Hom (cex.V.obj ⟨2, by decide⟩) (cex.Z.obj ⟨2, by decide⟩),
    FinSetCat.comp (cex.u ⟨2, by decide⟩) f =
      FinSetCat.comp (cex.retr ⟨2, by decide⟩) (cex.j ⟨2, by decide⟩) := by
  rintro ⟨f, _⟩
  exact elim0' (f (⟨0, by decide⟩ : Fin 2))

end OMA.P_mo_311789

theorem OMA.solution : type_of% @OMA.S_mo_311789.main :=
  ⟨OMA.P_mo_311789.part1, OMA.P_mo_311789.cex, OMA.P_mo_311789.notCov, OMA.P_mo_311789.noF⟩
