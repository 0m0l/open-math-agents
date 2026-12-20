import OMAStatements.S_mo_304621

open OMA.S_mo_304621

namespace W3_mo_304621

/-! ### Part A: Simplicial colimits ↔ Reflexive coequalizers -/

private def simpCoconeApp {C : Cat} (X : SimpObj C) {Z : C.Obj}
    (f : C.Hom (X.obj 0) Z) : ∀ n : Nat, C.Hom (X.obj n) Z
  | 0 => f
  | n + 1 => C.comp (simpCoconeApp X f n) (X.face n 0)

private def simpCoconeOfZero {C : Cat} (X : SimpObj C) {Z : C.Obj}
    (f : C.Hom (X.obj 0) Z)
    (hf : C.comp f (X.face 0 0) = C.comp f (X.face 0 ⟨1, by omega⟩)) :
    SimpCocone X where
  pt := Z
  app := simpCoconeApp X f
  comm_face n i := by
    induction n with
    | zero =>
      rcases i with ⟨k, hk⟩
      match k with
      | 0 => rfl
      | 1 => exact hf.symm
    | succ n ih =>
      rcases i with ⟨k, hk⟩
      cases k with
      | zero => rfl
      | succ j =>
        change C.comp (C.comp (simpCoconeApp X f n) (X.face n 0))
                 (X.face (n + 1) (Fin.succ ⟨j, by omega⟩)) =
               C.comp (C.comp (simpCoconeApp X f n) (X.face n 0)) (X.face (n + 1) 0)
        rw [C.comp_assoc, X.face_zero_face_succ n ⟨j, by omega⟩, ← C.comp_assoc, ih ⟨j, by omega⟩]
        rfl
  comm_degen n i := by
    induction n with
    | zero =>
      rcases i with ⟨k, hk⟩
      match k with
      | 0 =>
        change C.comp (C.comp f (X.face 0 0)) (X.degen 0 0) = f
        rw [C.comp_assoc, X.face_zero_degen_zero 0, C.comp_id]
    | succ n ih =>
      rcases i with ⟨k, hk⟩
      cases k with
      | zero =>
        change C.comp (C.comp (simpCoconeApp X f (n + 1)) (X.face (n + 1) 0))
                 (X.degen (n + 1) 0) = simpCoconeApp X f (n + 1)
        rw [C.comp_assoc, X.face_zero_degen_zero (n + 1), C.comp_id]
      | succ j =>
        change C.comp (C.comp (simpCoconeApp X f (n + 1)) (X.face (n + 1) 0))
                 (X.degen (n + 1) (Fin.succ ⟨j, by omega⟩)) = simpCoconeApp X f (n + 1)
        rw [C.comp_assoc, X.face_zero_degen_succ n ⟨j, by omega⟩, ← C.comp_assoc,
            ih ⟨j, by omega⟩]
        rfl

private theorem simpCocone_app_eq_of_zero {C : Cat} {X : SimpObj C}
    (K : SimpCocone X) (K' : SimpCocone X) (m : C.Hom K.pt K'.pt)
    (h0 : C.comp m (K.app 0) = K'.app 0) :
    ∀ n : Nat, C.comp m (K.app n) = K'.app n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [← K.comm_face n 0, ← C.comp_assoc, ih, K'.comm_face n 0]

private theorem simpColimit_uniq_zero {C : Cat} {X : SimpObj C}
    (col : SimpColimit X) {Z : C.Obj} (m₁ m₂ : C.Hom col.cocone.pt Z)
    (h : C.comp m₁ (col.cocone.app 0) = C.comp m₂ (col.cocone.app 0)) :
    m₁ = m₂ := by
  have hf : C.comp (C.comp m₁ (col.cocone.app 0)) (X.face 0 0) =
            C.comp (C.comp m₁ (col.cocone.app 0)) (X.face 0 ⟨1, by omega⟩) := by
    rw [C.comp_assoc, col.cocone.comm_face 0 0, C.comp_assoc, col.cocone.comm_face 0 ⟨1, by omega⟩]
  let K := simpCoconeOfZero X (C.comp m₁ (col.cocone.app 0)) hf
  have h1 : m₁ = col.desc K := col.uniq K m₁ (simpCocone_app_eq_of_zero col.cocone K m₁ rfl)
  have h2 : m₂ = col.desc K := col.uniq K m₂ (simpCocone_app_eq_of_zero col.cocone K m₂ h.symm)
  exact h1.trans h2.symm

private def reflCoeqOfSimpColimit {C : Cat} {X : SimpObj C} (col : SimpColimit X) :
    ReflCoequalizer (X.face 0 0) (X.face 0 ⟨1, by omega⟩) (X.degen 0 0) where
  pt := col.cocone.pt
  π := col.cocone.app 0
  cond := (col.cocone.comm_face 0 0).trans (col.cocone.comm_face 0 ⟨1, by omega⟩).symm
  desc f hf := col.desc (simpCoconeOfZero X f hf)
  fac f hf := col.fac (simpCoconeOfZero X f hf) 0
  uniq f hf m hm :=
    col.uniq (simpCoconeOfZero X f hf) m
      (simpCocone_app_eq_of_zero col.cocone (simpCoconeOfZero X f hf) m hm)

private def simpColimitOfReflCoeq {C : Cat} {X : SimpObj C}
    (rc : ReflCoequalizer (X.face 0 0) (X.face 0 ⟨1, by omega⟩) (X.degen 0 0)) :
    SimpColimit X where
  cocone := simpCoconeOfZero X rc.π rc.cond
  desc K := rc.desc (K.app 0)
    ((K.comm_face 0 0).trans (K.comm_face 0 ⟨1, by omega⟩).symm)
  fac K n := by
    induction n with
    | zero => exact rc.fac (K.app 0) _
    | succ n ih =>
      have hassoc : C.comp (rc.desc (K.app 0) ((K.comm_face 0 0).trans (K.comm_face 0 ⟨1, by omega⟩).symm))
          (C.comp ((simpCoconeOfZero X rc.π rc.cond).app n) (X.face n 0)) =
          C.comp (C.comp (rc.desc (K.app 0) ((K.comm_face 0 0).trans (K.comm_face 0 ⟨1, by omega⟩).symm))
            ((simpCoconeOfZero X rc.π rc.cond).app n)) (X.face n 0) :=
        (C.comp_assoc _ _ _).symm
      exact hassoc.trans ((congrArg (fun u => C.comp u (X.face n 0)) ih).trans (K.comm_face n 0))
  uniq K m hm := rc.uniq (K.app 0) _ m (hm 0)

private theorem simpColimit_iff_reflCoeq (C : Cat) (X : SimpObj C) :
    Nonempty (SimpColimit X) ↔
      Nonempty (ReflCoequalizer (X.face 0 0) (X.face 0 ⟨1, by omega⟩) (X.degen 0 0)) :=
  ⟨fun ⟨col⟩ => ⟨reflCoeqOfSimpColimit col⟩, fun ⟨rc⟩ => ⟨simpColimitOfReflCoeq rc⟩⟩

private theorem isIso_iff_isReflCoequalizer {C : Cat} {X₀ X₁ Q₁ Q₂ : C.Obj}
    {d₀ d₁ : C.Hom X₁ X₀} {s₀ : C.Hom X₀ X₁}
    (rc : ReflCoequalizer d₀ d₁ s₀)
    (hQ₁ : rc.pt = Q₁)
    (π₂ : C.Hom X₀ Q₂)
    (hπ₂ : C.comp π₂ d₀ = C.comp π₂ d₁)
    (α : C.Hom Q₁ Q₂)
    (hα : C.comp α (hQ₁ ▸ rc.π) = π₂) :
    IsIso α ↔ IsReflCoequalizer d₀ d₁ s₀ Q₂ π₂ := by
  subst hQ₁
  constructor
  · rintro ⟨β, hβα, hαβ⟩
    refine ⟨hπ₂, ?_⟩
    intro Z f hf
    refine ⟨C.comp (rc.desc f hf) β, ?_, ?_⟩
    · dsimp only
      rw [C.comp_assoc, ← hα, ← C.comp_assoc β, hβα, C.id_comp, rc.fac f hf]
    · intro m hm
      have hmα : C.comp (C.comp m α) rc.π = f := by
        rw [C.comp_assoc, hα, hm]
      have heq : C.comp m α = rc.desc f hf := rc.uniq f hf (C.comp m α) hmα
      rw [← heq, C.comp_assoc, hαβ, C.comp_id]
  · rintro ⟨_, huniq⟩
    obtain ⟨β, hβ, _⟩ := huniq rc.π rc.cond
    refine ⟨β, ?_, ?_⟩
    · have h1 : C.comp (C.comp β α) rc.π = rc.π := by
        rw [C.comp_assoc, hα, hβ]
      have h2 := rc.uniq rc.π rc.cond (C.comp β α) h1
      have h3 := rc.uniq rc.π rc.cond (C.id rc.pt) (C.id_comp rc.π)
      exact h2.trans h3.symm
    · obtain ⟨u, _, hu⟩ := huniq π₂ hπ₂
      have h1 : C.comp (C.comp α β) π₂ = π₂ := by
        rw [C.comp_assoc, hβ, hα]
      have h2 := hu (C.comp α β) h1
      have h3 := hu (C.id Q₂) (C.id_comp π₂)
      exact h2.trans h3.symm

private theorem barComparison_isIso_iff
    (C D : MonCat) (F : MonFunctor C D) (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))) :
    IsIso (barComparison F M N colC colD) ↔
      IsReflCoequalizer
        ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0)
        ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩)
        ((barSimp (mapRightMod F M) (mapLeftMod F N)).degen 0 0)
        (F.obj colC.cocone.pt)
        (D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom) := by
  let K := barImageCocone F M N colC.cocone
  have hπ₂ : D.comp (K.app 0) ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0) =
             D.comp (K.app 0) ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩) :=
    (K.comm_face 0 0).trans (K.comm_face 0 ⟨1, by omega⟩).symm
  exact isIso_iff_isReflCoequalizer (reflCoeqOfSimpColimit colD) rfl (K.app 0) hπ₂
    (barComparison F M N colC colD) (colD.fac K 0)

/-! ### Part B: Identity and composition laws for `barComparison` -/

private theorem barComparison_id_isIso
    (C : MonCat) (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
    (col : SimpColimit (barSimp M N))
    (colId : SimpColimit (barSimp (mapRightMod (MonFunctor.id C) M)
      (mapLeftMod (MonFunctor.id C) N))) :
    IsIso (barComparison (MonFunctor.id C) M N col colId) := by
  rw [barComparison_isIso_iff]
  have h0 : C.comp ((MonFunctor.id C).map (col.cocone.app 0))
              (barObjIso (MonFunctor.id C) M N 0).hom = col.cocone.app 0 := by
    change C.comp (col.cocone.app 0)
             (C.comp (C.id _) (C.tensorHom (C.id _) (C.id _))) = col.cocone.app 0
    rw [C.tensor_id, C.id_comp, C.comp_id]
  have hface0 : (barSimp (mapRightMod (MonFunctor.id C) M) (mapLeftMod (MonFunctor.id C) N)).face 0 0 =
                (barSimp M N).face 0 0 := by
    change C.comp (C.tensorHom (C.comp M.act (C.id _)) (C.id _)) (C.assoc _ _ _).inv =
           C.comp (C.tensorHom M.act (C.id _)) (C.assoc _ _ _).inv
    rw [C.comp_id]
  have hface1 : (barSimp (mapRightMod (MonFunctor.id C) M) (mapLeftMod (MonFunctor.id C) N)).face 0 ⟨1, by omega⟩ =
                (barSimp M N).face 0 ⟨1, by omega⟩ := by
    change C.tensorHom (C.id _) (C.comp N.act (C.id _)) = C.tensorHom (C.id _) N.act
    rw [C.comp_id]
  rw [h0, hface0, hface1]
  let rc := reflCoeqOfSimpColimit col
  refine ⟨rc.cond, fun f hf => ⟨rc.desc f hf, rc.fac f hf, fun m hm => rc.uniq f hf m hm⟩⟩

private theorem rightMod_heq {E : MonCat} {A₁ A₂ : MonoidObj E} (hA : A₁ = A₂)
    (M₁ : RightMod A₁) (M₂ : RightMod A₂)
    (hc : M₁.carrier = M₂.carrier) (hact : HEq M₁.act M₂.act) : HEq M₁ M₂ := by
  subst hA
  cases M₁; cases M₂
  dsimp only at hc hact
  subst hc
  cases eq_of_heq hact
  rfl

private theorem leftMod_heq {E : MonCat} {A₁ A₂ : MonoidObj E} (hA : A₁ = A₂)
    (N₁ : LeftMod A₁) (N₂ : LeftMod A₂)
    (hc : N₁.carrier = N₂.carrier) (hact : HEq N₁.act N₂.act) : HEq N₁ N₂ := by
  subst hA
  cases N₁; cases N₂
  dsimp only at hc hact
  subst hc
  cases eq_of_heq hact
  rfl

private theorem barSimp_comp_eq
    {C D E : MonCat} (F : MonFunctor C D) (G : MonFunctor D E)
    {A : MonoidObj C} (M : RightMod A) (N : LeftMod A) :
    barSimp (mapRightMod (MonFunctor.comp G F) M) (mapLeftMod (MonFunctor.comp G F) N) =
    barSimp (mapRightMod G (mapRightMod F M)) (mapLeftMod G (mapLeftMod F N)) := by
  have hA : mapMonoid (MonFunctor.comp G F) A = mapMonoid G (mapMonoid F A) := by
    cases A with
    | mk carrier mul one mul_assoc one_mul mul_one =>
      dsimp only [mapMonoid, MonFunctor.comp, CatFunctor.comp]
      congr 1
      · rw [G.map_comp, E.comp_assoc]
      · rw [G.map_comp, E.comp_assoc]
  have hM : HEq (mapRightMod (MonFunctor.comp G F) M) (mapRightMod G (mapRightMod F M)) := by
    apply rightMod_heq hA _ _ rfl
    apply heq_of_eq
    show E.comp (G.map (F.map M.act))
           (E.comp (G.map (F.mapTensor M.carrier A.carrier).hom)
             (G.mapTensor (F.obj M.carrier) (F.obj A.carrier)).hom) =
         E.comp (G.map (D.comp (F.map M.act) (F.mapTensor M.carrier A.carrier).hom))
           (G.mapTensor (F.obj M.carrier) (F.obj A.carrier)).hom
    rw [G.map_comp, E.comp_assoc]
  have hN : HEq (mapLeftMod (MonFunctor.comp G F) N) (mapLeftMod G (mapLeftMod F N)) := by
    apply leftMod_heq hA _ _ rfl
    apply heq_of_eq
    show E.comp (G.map (F.map N.act))
           (E.comp (G.map (F.mapTensor A.carrier N.carrier).hom)
             (G.mapTensor (F.obj A.carrier) (F.obj N.carrier)).hom) =
         E.comp (G.map (D.comp (F.map N.act) (F.mapTensor A.carrier N.carrier).hom))
           (G.mapTensor (F.obj A.carrier) (F.obj N.carrier)).hom
    rw [G.map_comp, E.comp_assoc]
  have hbar : ∀ {A₁ A₂ : MonoidObj E} (M₁ : RightMod A₁) (N₁ : LeftMod A₁)
      (M₂ : RightMod A₂) (N₂ : LeftMod A₂),
      A₁ = A₂ → HEq M₁ M₂ → HEq N₁ N₂ → barSimp M₁ N₁ = barSimp M₂ N₂ := by
    intro A₁ A₂ M₁ N₁ M₂ N₂ h1 h2 h3
    subst h1
    cases eq_of_heq h2
    cases eq_of_heq h3
    rfl
  exact hbar _ _ _ _ hA hM hN

private theorem simpColimit_iso_of_eq {C : Cat} {X Y : SimpObj C} (h : X = Y)
    (colX : SimpColimit X) (colY : SimpColimit Y) :
    ∃ iso : Iso C colX.cocone.pt colY.cocone.pt,
      HEq (C.comp iso.hom (colX.cocone.app 0)) (colY.cocone.app 0) := by
  subst h
  refine ⟨⟨colX.desc colY.cocone, colY.desc colX.cocone, ?_, ?_⟩, heq_of_eq (colX.fac colY.cocone 0)⟩
  · have h1 := colX.uniq colX.cocone (C.comp (colY.desc colX.cocone) (colX.desc colY.cocone))
      (fun n => by rw [C.comp_assoc, colX.fac, colY.fac])
    have h2 := colX.uniq colX.cocone (C.id colX.cocone.pt) (fun n => C.id_comp _)
    exact h1.trans h2.symm
  · have h1 := colY.uniq colY.cocone (C.comp (colX.desc colY.cocone) (colY.desc colX.cocone))
      (fun n => by rw [C.comp_assoc, colY.fac, colX.fac])
    have h2 := colY.uniq colY.cocone (C.id colY.cocone.pt) (fun n => C.id_comp _)
    exact h1.trans h2.symm

private theorem barComparison_comp
    (C D E : MonCat) (F : MonFunctor C D) (G : MonFunctor D E)
    (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N)))
    (colE : SimpColimit (barSimp (mapRightMod (MonFunctor.comp G F) M)
      (mapLeftMod (MonFunctor.comp G F) N)))
    (colE' : SimpColimit (barSimp (mapRightMod G (mapRightMod F M))
      (mapLeftMod G (mapLeftMod F N)))) :
    ∃ iso : Iso E.toCat colE.cocone.pt colE'.cocone.pt,
      barComparison (MonFunctor.comp G F) M N colC colE =
        E.comp (G.map (barComparison F M N colC colD))
          (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') iso.hom) := by
  obtain ⟨iso, hhom0_heq⟩ := simpColimit_iso_of_eq (barSimp_comp_eq F G M N) colE colE'
  have hhom0 : E.comp iso.hom (colE.cocone.app 0) = colE'.cocone.app 0 := eq_of_heq hhom0_heq
  refine ⟨iso, ?_⟩
  apply simpColimit_uniq_zero colE
  have hfacE : E.comp (barComparison (MonFunctor.comp G F) M N colC colE) (colE.cocone.app 0) =
      E.comp (G.map (F.map (colC.cocone.app 0))) (barObjIso (MonFunctor.comp G F) M N 0).hom :=
    colE.fac (barImageCocone (MonFunctor.comp G F) M N colC.cocone) 0
  have hfacE' : E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') (colE'.cocone.app 0) =
      E.comp (G.map (colD.cocone.app 0)) (barObjIso G (mapRightMod F M) (mapLeftMod F N) 0).hom :=
    colE'.fac (barImageCocone G (mapRightMod F M) (mapLeftMod F N) colD.cocone) 0
  have hfacD : D.comp (barComparison F M N colC colD) (colD.cocone.app 0) =
      D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom :=
    colD.fac (barImageCocone F M N colC.cocone) 0
  have hstep1 : E.comp (E.comp (G.map (barComparison F M N colC colD))
          (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') iso.hom))
          (colE.cocone.app 0) =
      E.comp (G.map (barComparison F M N colC colD))
        (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE')
          (E.comp iso.hom (colE.cocone.app 0))) := by
    rw [E.comp_assoc, E.comp_assoc]
  refine hfacE.trans (Eq.symm (hstep1.trans ?_))
  refine (congrArg (fun u => E.comp (G.map (barComparison F M N colC colD))
    (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') u)) hhom0).trans ?_
  refine (congrArg (E.comp (G.map (barComparison F M N colC colD))) hfacE').trans ?_
  rw [← E.comp_assoc, ← G.map_comp, hfacD, G.map_comp, E.comp_assoc]
  congr 1
  change E.comp (G.map (D.comp (F.mapTensor M.carrier N.carrier).hom (D.tensorHom (D.id _) (D.id _))))
           (E.comp (G.mapTensor (F.obj M.carrier) (F.obj N.carrier)).hom (E.tensorHom (E.id _) (E.id _))) =
         E.comp (E.comp (G.map (F.mapTensor M.carrier N.carrier).hom)
           (G.mapTensor (F.obj M.carrier) (F.obj N.carrier)).hom) (E.tensorHom (E.id _) (E.id _))
  rw [E.tensor_id, D.tensor_id, E.comp_id, D.comp_id, E.comp_id]

/-! ### Part C: Three sufficient criteria (3a, 3b, 3c) -/

private theorem barObjIso_comm_face0
    {C D : MonCat} (F : MonFunctor C D) {A : MonoidObj C} (M : RightMod A) (N : LeftMod A)
    (i : Fin 2) :
    D.comp (barObjIso F M N 0).hom ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 i) =
    D.comp (F.map ((barSimp M N).face 0 i)) (barObjIso F M N 1).hom := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 =>
    change D.comp (D.comp (F.mapTensor M.carrier N.carrier).hom (D.tensorHom (D.id _) (D.id _)))
        (D.comp (D.tensorHom (D.comp (F.map M.act) (F.mapTensor M.carrier A.carrier).hom) (D.id _))
          (D.assoc _ _ _).inv) =
      D.comp (F.map (C.comp (C.tensorHom M.act (C.id N.carrier)) (C.assoc M.carrier A.carrier N.carrier).inv))
        (D.comp (F.mapTensor M.carrier (C.tensorObj A.carrier N.carrier)).hom
          (D.tensorHom (D.id _) (D.comp (F.mapTensor A.carrier N.carrier).hom (D.tensorHom (D.id _) (D.id _)))))
    rw [D.tensor_id, D.comp_id, D.tensor_id, D.comp_id, F.map_comp]
    have hAssocInv :
        D.comp (F.map (C.assoc M.carrier A.carrier N.carrier).inv)
          (D.comp (F.mapTensor M.carrier (C.tensorObj A.carrier N.carrier)).hom
            (D.tensorHom (D.id _) (F.mapTensor A.carrier N.carrier).hom)) =
        D.comp (F.mapTensor (C.tensorObj M.carrier A.carrier) N.carrier).hom
          (D.comp (D.tensorHom (F.mapTensor M.carrier A.carrier).hom (D.id _))
            (D.assoc (F.obj M.carrier) (F.obj A.carrier) (F.obj N.carrier)).inv) := by
      have ha := F.mapAssoc M.carrier A.carrier N.carrier
      have h1 := congrArg (fun u => D.comp (F.map (C.assoc _ _ _).inv)
        (D.comp u (D.assoc _ _ _).inv)) ha
      rw [← D.comp_assoc, ← D.comp_assoc (F.map (C.assoc _ _ _).inv), ← F.map_comp,
        (C.assoc _ _ _).inv_hom, F.map_id, D.id_comp] at h1
      simp only [D.comp_assoc] at h1
      rw [(D.assoc _ _ _).hom_inv, D.comp_id] at h1
      exact h1.symm
    rw [D.comp_assoc, hAssocInv, ← D.comp_assoc, ← D.comp_assoc (F.map (C.tensorHom M.act _)),
        F.mapTensor_natural, F.map_id, D.comp_assoc, D.comp_assoc,
        ← D.comp_assoc (D.tensorHom (F.map M.act) _), ← D.tensor_comp, D.id_comp]
  | 1 =>
    change D.comp (D.comp (F.mapTensor M.carrier N.carrier).hom (D.tensorHom (D.id _) (D.id _)))
        (D.tensorHom (D.id _) (D.comp (F.map N.act) (F.mapTensor A.carrier N.carrier).hom)) =
      D.comp (F.map (C.tensorHom (C.id M.carrier) N.act))
        (D.comp (F.mapTensor M.carrier (C.tensorObj A.carrier N.carrier)).hom
          (D.tensorHom (D.id _) (D.comp (F.mapTensor A.carrier N.carrier).hom (D.tensorHom (D.id _) (D.id _)))))
    rw [D.tensor_id, D.comp_id, D.tensor_id, D.comp_id, ← D.comp_assoc,
        F.mapTensor_natural, F.map_id, D.comp_assoc, ← D.tensor_comp, D.id_comp]

private theorem leftAdjoint_preserves_bar
    (C D : MonCat) (F : MonFunctor C D) (R : CatFunctor D.toCat C.toCat)
    (hadj : Nonempty (Adjunction F.toCatFunctor R))
    (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))) :
    IsIso (barComparison F M N colC colD) := by
  rcases hadj with ⟨adj⟩
  rw [barComparison_isIso_iff]
  let K := barImageCocone F M N colC.cocone
  have hπ : D.comp (K.app 0) ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0) =
            D.comp (K.app 0) ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩) :=
    (K.comm_face 0 0).trans (K.comm_face 0 ⟨1, by omega⟩).symm
  refine ⟨hπ, ?_⟩
  intro Z f hf
  let rcC := reflCoeqOfSimpColimit colC
  let f' : D.Hom (F.obj ((barSimp M N).obj 0)) Z := D.comp f (barObjIso F M N 0).inv
  have hf' : D.comp f' (F.map ((barSimp M N).face 0 0)) =
             D.comp f' (F.map ((barSimp M N).face 0 ⟨1, by omega⟩)) := by
    have hinv : ∀ i : Fin 2,
        D.comp (barObjIso F M N 0).inv (F.map ((barSimp M N).face 0 i)) =
        D.comp ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 i) (barObjIso F M N 1).inv := by
      intro i
      have h1 := congrArg (fun u => D.comp (barObjIso F M N 0).inv (D.comp u (barObjIso F M N 1).inv))
        (barObjIso_comm_face0 F M N i)
      simp only [← D.comp_assoc, (barObjIso F M N 0).inv_hom, D.id_comp] at h1
      simp only [D.comp_assoc, (barObjIso F M N 1).hom_inv, D.comp_id] at h1
      exact h1.symm
    calc D.comp f' (F.map ((barSimp M N).face 0 0))
        = D.comp f (D.comp (barObjIso F M N 0).inv (F.map ((barSimp M N).face 0 0))) :=
          D.comp_assoc _ _ _
      _ = D.comp f (D.comp ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0)
            (barObjIso F M N 1).inv) := by rw [hinv 0]
      _ = D.comp (D.comp f ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0))
            (barObjIso F M N 1).inv := (D.comp_assoc _ _ _).symm
      _ = D.comp (D.comp f ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩))
            (barObjIso F M N 1).inv := by rw [hf]
      _ = D.comp f (D.comp ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩)
            (barObjIso F M N 1).inv) := D.comp_assoc _ _ _
      _ = D.comp f (D.comp (barObjIso F M N 0).inv
            (F.map ((barSimp M N).face 0 ⟨1, by omega⟩))) := by rw [← hinv ⟨1, by omega⟩]
      _ = D.comp f' (F.map ((barSimp M N).face 0 ⟨1, by omega⟩)) := (D.comp_assoc _ _ _).symm
  have hR : C.comp (adj.toRight f') ((barSimp M N).face 0 0) =
            C.comp (adj.toRight f') ((barSimp M N).face 0 ⟨1, by omega⟩) := by
    rw [← adj.natural_left, ← adj.natural_left, hf']
  let m : D.Hom (F.obj colC.cocone.pt) Z := adj.toLeft (rcC.desc (adj.toRight f') hR)
  refine ⟨m, ?_, ?_⟩
  · have h1 : adj.toRight (D.comp m (F.map (colC.cocone.app 0))) = adj.toRight f' := by
      have hri : adj.toRight m = rcC.desc (adj.toRight f') hR :=
        adj.right_inv (rcC.desc (adj.toRight f') hR)
      exact (adj.natural_left (colC.cocone.app 0) m).trans
        ((congrArg (fun g => C.comp g (colC.cocone.app 0)) hri).trans
          (rcC.fac (adj.toRight f') hR))
    have h2 : D.comp m (F.map (colC.cocone.app 0)) = f' := by
      rw [← adj.left_inv (D.comp m (F.map (colC.cocone.app 0))), h1, adj.left_inv]
    dsimp only
    rw [← D.comp_assoc, h2]
    change D.comp (D.comp f (barObjIso F M N 0).inv) (barObjIso F M N 0).hom = f
    rw [D.comp_assoc, (barObjIso F M N 0).inv_hom, D.comp_id]
  · intro m' hm'
    have hm'' : D.comp m' (F.map (colC.cocone.app 0)) = f' := by
      have h1 := congrArg (fun u => D.comp u (barObjIso F M N 0).inv) hm'
      simp only [D.comp_assoc, (barObjIso F M N 0).hom_inv, D.comp_id] at h1
      exact h1
    have h1 : C.comp (adj.toRight m') (colC.cocone.app 0) = adj.toRight f' := by
      rw [← adj.natural_left, hm'']
    have h2 : adj.toRight m' = rcC.desc (adj.toRight f') hR := rcC.uniq (adj.toRight f') hR _ h1
    rw [← adj.left_inv m', h2]

private def reflCoeqOfSplit {C : Cat} {X : SimpObj C} (sp : SplitSimpObj X) :
    ReflCoequalizer (X.face 0 0) (X.face 0 ⟨1, by omega⟩) (X.degen 0 0) where
  pt := sp.augObj
  π := sp.aug
  cond := sp.aug_coeq
  desc f _ := C.comp f sp.splitAug
  fac f hf := by
    rw [C.comp_assoc, ← sp.face1_split0, ← C.comp_assoc, ← hf, C.comp_assoc,
        sp.face0_split0, C.comp_id]
  uniq f _ m hm := by
    rw [← hm, C.comp_assoc, sp.aug_splitAug, C.comp_id]

private def mapSplitSimpObj {C D : Cat} (F : CatFunctor C D) {X : SimpObj C}
    (sp : SplitSimpObj X) : SplitSimpObj (mapSimpObj F X) where
  augObj := F.obj sp.augObj
  aug := F.map sp.aug
  aug_coeq := by dsimp only [mapSimpObj]; rw [← F.map_comp, sp.aug_coeq, F.map_comp]
  splitAug := F.map sp.splitAug
  aug_splitAug := by dsimp only [mapSimpObj]; rw [← F.map_comp, sp.aug_splitAug, F.map_id]
  split0 := F.map sp.split0
  face0_split0 := by dsimp only [mapSimpObj]; rw [← F.map_comp, sp.face0_split0, F.map_id]
  face1_split0 := by dsimp only [mapSimpObj]; rw [← F.map_comp, sp.face1_split0, F.map_comp]

private theorem split_preserves_bar
    (C D : MonCat) (F : MonFunctor C D) (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N)))
    (hsp : Nonempty (SplitSimpObj (barSimp M N))) :
    IsIso (barComparison F M N colC colD) := by
  rcases hsp with ⟨sp⟩
  rw [barComparison_isIso_iff]
  let rcC := reflCoeqOfSimpColimit colC
  let rcSp := reflCoeqOfSplit sp
  -- colC.cocone.pt is isomorphic to sp.augObj
  let u : C.Hom colC.cocone.pt sp.augObj := rcC.desc sp.aug sp.aug_coeq
  let v : C.Hom sp.augObj colC.cocone.pt := rcSp.desc (colC.cocone.app 0) rcC.cond
  have hu : C.comp u (colC.cocone.app 0) = sp.aug := rcC.fac sp.aug sp.aug_coeq
  have hv : C.comp v sp.aug = colC.cocone.app 0 := rcSp.fac (colC.cocone.app 0) rcC.cond
  have huv : C.comp u v = C.id sp.augObj := by
    have h1 : C.comp (C.comp u v) sp.aug = sp.aug := by
      rw [C.comp_assoc, hv, hu]
    exact (rcSp.uniq sp.aug sp.aug_coeq _ h1).trans (rcSp.uniq sp.aug sp.aug_coeq _ (C.id_comp _)).symm
  have hvu : C.comp v u = C.id colC.cocone.pt := by
    have h1 : C.comp (C.comp v u) (colC.cocone.app 0) = colC.cocone.app 0 := by
      rw [C.comp_assoc, hu, hv]
    exact (rcC.uniq _ rcC.cond _ h1).trans (rcC.uniq _ rcC.cond _ (C.id_comp _)).symm
  -- Build a split coequalizer directly for (F(colC.pt), F(app 0) ∘ barObjIso 0)
  let K := barImageCocone F M N colC.cocone
  have hπ : D.comp (K.app 0) ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0) =
            D.comp (K.app 0) ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩) :=
    (K.comm_face 0 0).trans (K.comm_face 0 ⟨1, by omega⟩).symm
  refine ⟨hπ, ?_⟩
  intro Z f hf
  -- Use the split coequalizer F(sp) transported along barObjIso 0 and F(u), F(v)
  let sA : D.Hom (F.obj colC.cocone.pt) ((barSimp (mapRightMod F M) (mapLeftMod F N)).obj 0) :=
    D.comp (barObjIso F M N 0).inv (D.comp (F.map sp.splitAug) (F.map u))
  have hπ_sA : D.comp (K.app 0) sA = D.id (F.obj colC.cocone.pt) := by
    change D.comp (D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom)
             (D.comp (barObjIso F M N 0).inv (D.comp (F.map sp.splitAug) (F.map u))) = _
    rw [D.comp_assoc, ← D.comp_assoc (barObjIso F M N 0).hom, (barObjIso F M N 0).hom_inv,
        D.id_comp, ← D.comp_assoc, ← F.map_comp, ← F.map_comp]
    have h1 : C.comp (C.comp (colC.cocone.app 0) sp.splitAug) u = C.id colC.cocone.pt := hvu
    rw [h1, F.map_id]
  let s0 : D.Hom ((barSimp (mapRightMod F M) (mapLeftMod F N)).obj 0)
                 ((barSimp (mapRightMod F M) (mapLeftMod F N)).obj 1) :=
    D.comp (barObjIso F M N 1).inv (D.comp (F.map sp.split0) (barObjIso F M N 0).hom)
  have hd0_s0 : D.comp ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0) s0 = D.id _ := by
    have h1 : D.comp (barObjIso F M N 0).hom
                (D.comp ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0) s0) =
              (barObjIso F M N 0).hom := by
      rw [← D.comp_assoc, barObjIso_comm_face0 F M N 0, D.comp_assoc]
      change D.comp (F.map ((barSimp M N).face 0 0))
               (D.comp (barObjIso F M N 1).hom
                 (D.comp (barObjIso F M N 1).inv (D.comp (F.map sp.split0) (barObjIso F M N 0).hom))) = _
      rw [← D.comp_assoc (barObjIso F M N 1).hom, (barObjIso F M N 1).hom_inv, D.id_comp,
          ← D.comp_assoc, ← F.map_comp, sp.face0_split0, F.map_id, D.id_comp]
    have h2 := congrArg (fun w => D.comp (barObjIso F M N 0).inv w) h1
    simp only [← D.comp_assoc, (barObjIso F M N 0).inv_hom, D.id_comp] at h2
    exact h2
  have hd1_s0 : D.comp ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩) s0 =
                D.comp sA (D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom) := by
    have hu0 : C.comp u (colC.cocone.app 0) = sp.aug := rcC.fac sp.aug sp.aug_coeq
    have h1 : D.comp (barObjIso F M N 0).hom
                (D.comp ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩) s0) =
              D.comp (barObjIso F M N 0).hom
                (D.comp sA (D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom)) := by
      rw [← D.comp_assoc, barObjIso_comm_face0 F M N ⟨1, by omega⟩, D.comp_assoc]
      change D.comp (F.map ((barSimp M N).face 0 ⟨1, by omega⟩))
               (D.comp (barObjIso F M N 1).hom
                 (D.comp (barObjIso F M N 1).inv (D.comp (F.map sp.split0) (barObjIso F M N 0).hom))) =
             D.comp (barObjIso F M N 0).hom
               (D.comp (D.comp (barObjIso F M N 0).inv (D.comp (F.map sp.splitAug) (F.map u)))
                 (D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom))
      rw [← D.comp_assoc (barObjIso F M N 1).hom, (barObjIso F M N 1).hom_inv, D.id_comp,
          ← D.comp_assoc, ← F.map_comp, sp.face1_split0]
      rw [← D.comp_assoc, ← D.comp_assoc (barObjIso F M N 0).hom, (barObjIso F M N 0).hom_inv,
          D.id_comp, D.comp_assoc, ← D.comp_assoc (F.map u), ← F.map_comp, hu0,
          ← D.comp_assoc, ← F.map_comp]
    have h2 := congrArg (fun w => D.comp (barObjIso F M N 0).inv w) h1
    simp only [← D.comp_assoc, (barObjIso F M N 0).inv_hom, D.id_comp] at h2
    rw [D.comp_assoc] at h2
    exact h2
  refine ⟨D.comp f sA, ?_, ?_⟩
  · dsimp only
    rw [D.comp_assoc, ← hd1_s0, ← D.comp_assoc, ← hf, D.comp_assoc, hd0_s0, D.comp_id]
  · intro m hm
    have hπ_sA' : D.comp (D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom) sA =
                  D.id (F.obj colC.cocone.pt) := hπ_sA
    rw [← hm, D.comp_assoc, hπ_sA', D.comp_id]

private theorem isIso_comp {C : Cat} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsIso g) (hf : IsIso f) : IsIso (C.comp g f) := by
  rcases hg with ⟨g', hg1, hg2⟩
  rcases hf with ⟨f', hf1, hf2⟩
  refine ⟨C.comp f' g', ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc g', hg1, C.id_comp, hf1]
  · rw [C.comp_assoc, ← C.comp_assoc f, hf2, C.id_comp, hg2]

private theorem isIso_of_comp_right {C : Cat} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hcomp : IsIso (C.comp g f)) (hf : IsIso f) : IsIso g := by
  rcases hcomp with ⟨h, hh1, hh2⟩
  rcases hf with ⟨f', hf1, hf2⟩
  refine ⟨C.comp f h, ?_, ?_⟩
  · have h1 : C.comp (C.comp f h) g = C.comp f (C.comp (C.comp h g) (C.comp f f')) := by
      rw [hf2, C.comp_id, C.comp_assoc]
    rw [h1, ← C.comp_assoc (C.comp h g), C.comp_assoc h g f, hh1, C.id_comp, hf2]
  · rw [← C.comp_assoc, hh2]

private theorem conservative_reflects_bar
    (C D E : MonCat) (F : MonFunctor C D) (G : MonFunctor D E)
    (hcons : IsConservative G.toCatFunctor)
    (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N)))
    (colE : SimpColimit (barSimp (mapRightMod (MonFunctor.comp G F) M)
      (mapLeftMod (MonFunctor.comp G F) N)))
    (colE' : SimpColimit (barSimp (mapRightMod G (mapRightMod F M))
      (mapLeftMod G (mapLeftMod F N))))
    (hGF : IsIso (barComparison (MonFunctor.comp G F) M N colC colE))
    (hG : IsIso (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE')) :
    IsIso (barComparison F M N colC colD) := by
  obtain ⟨iso, heq⟩ := barComparison_comp C D E F G A M N colC colD colE colE'
  apply hcons
  rw [heq] at hGF
  exact isIso_of_comp_right hGF (isIso_comp hG ⟨iso.inv, iso.inv_hom, iso.hom_inv⟩)

/-! ### Part D: Separation witness (4a) — `X ↦ X × X` on `Set` -/

private def setMonCat : MonCat where
  Obj := Type
  Hom X Y := X → Y
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensorObj X Y := X × Y
  tensorHom f g p := (f p.1, g p.2)
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  unit := PUnit
  assoc _ _ _ :=
    { hom := fun p => (p.1.1, (p.1.2, p.2))
      inv := fun p => ((p.1, p.2.1), p.2.2)
      inv_hom := rfl
      hom_inv := rfl }
  assoc_natural _ _ _ := rfl
  leftUnitor _ :=
    { hom := fun p => p.2
      inv := fun x => (PUnit.unit, x)
      inv_hom := rfl
      hom_inv := rfl }
  leftUnitor_natural _ := rfl
  rightUnitor _ :=
    { hom := fun p => p.1
      inv := fun x => (x, PUnit.unit)
      inv_hom := rfl
      hom_inv := rfl }
  rightUnitor_natural _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

private def diagMonFunctor : MonFunctor setMonCat setMonCat where
  obj X := X × X
  map f p := (f p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
  mapUnit :=
    { hom := fun _ => (PUnit.unit, PUnit.unit)
      inv := fun _ => PUnit.unit
      inv_hom := rfl
      hom_inv := rfl }
  mapTensor _ _ :=
    { hom := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      inv := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      inv_hom := rfl
      hom_inv := rfl }
  mapTensor_natural _ _ := rfl
  mapAssoc _ _ _ := rfl
  mapLeftUnitor _ := rfl
  mapRightUnitor _ := rfl

private inductive ReflRel {X₀ X₁ : Type} (d₀ d₁ : X₁ → X₀) : X₀ → X₀ → Prop where
  | refl (x : X₀) : ReflRel d₀ d₁ x x
  | step (e : X₁) : ReflRel d₀ d₁ (d₀ e) (d₁ e)
  | symm {x y : X₀} : ReflRel d₀ d₁ x y → ReflRel d₀ d₁ y x
  | trans {x y z : X₀} : ReflRel d₀ d₁ x y → ReflRel d₀ d₁ y z → ReflRel d₀ d₁ x z

private theorem diag_preserves_reflCoeq {X₀ X₁ Q : Type}
    (d₀ d₁ : X₁ → X₀) (s₀ : X₀ → X₁)
    (hs₀ : ∀ x, d₀ (s₀ x) = x) (hs₁ : ∀ x, d₁ (s₀ x) = x)
    (π : X₀ → Q)
    (rc : ReflCoequalizer (C := setMonCat.toCat) d₀ d₁ s₀)
    (hQ : rc.pt = Q) (hπ : (hQ ▸ rc.π) = π) :
    IsReflCoequalizer (C := setMonCat.toCat)
      (fun p : X₁ × X₁ => (d₀ p.1, d₀ p.2))
      (fun p : X₁ × X₁ => (d₁ p.1, d₁ p.2))
      (fun p : X₀ × X₀ => (s₀ p.1, s₀ p.2))
      (Q × Q)
      (fun p : X₀ × X₀ => (π p.1, π p.2)) := by
  subst hQ
  subst hπ
  -- First show that π x = π y ↔ ReflRel d₀ d₁ x y
  let setoid : Setoid X₀ :=
    ⟨ReflRel d₀ d₁, ⟨ReflRel.refl, ReflRel.symm, ReflRel.trans⟩⟩
  let Q' := Quotient setoid
  let π' : X₀ → Q' := Quotient.mk setoid
  have hπ'_cond : setMonCat.comp π' d₀ = setMonCat.comp π' d₁ := by
    funext e
    exact Quotient.sound (ReflRel.step e)
  let toQ' : rc.pt → Q' := rc.desc π' hπ'_cond
  have htoQ' : ∀ x, toQ' (rc.π x) = π' x := fun x => congrFun (rc.fac π' hπ'_cond) x
  have hπ_surj : ∀ q : rc.pt, ∃ x : X₀, rc.π x = q := by
    let fromQ' : Q' → rc.pt := Quotient.lift rc.π (fun x y h => by
      induction h with
      | refl _ => rfl
      | step e => exact congrFun rc.cond e
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2)
    have hcomp : setMonCat.comp fromQ' toQ' = setMonCat.id rc.pt := by
      have h1 : setMonCat.comp (setMonCat.comp fromQ' toQ') rc.π = rc.π := by
        funext x; change fromQ' (toQ' (rc.π x)) = rc.π x; rw [htoQ']; rfl
      exact (rc.uniq rc.π rc.cond _ h1).trans (rc.uniq rc.π rc.cond _ rfl).symm
    intro q
    have hq : fromQ' (toQ' q) = q := congrFun hcomp q
    obtain ⟨x, hx⟩ := Quotient.exists_rep (toQ' q)
    refine ⟨x, ?_⟩
    rw [← hq, ← hx]
    rfl
  have hrel_of_eq : ∀ {x y : X₀}, rc.π x = rc.π y → ReflRel d₀ d₁ x y := by
    intro x y h
    have h1 : π' x = π' y := by rw [← htoQ' x, ← htoQ' y, h]
    exact Quotient.exact h1
  refine ⟨?_, ?_⟩
  · funext p
    exact Prod.ext (congrFun rc.cond p.1) (congrFun rc.cond p.2)
  · intro Z f hf
    have hstep1 : ∀ (x₁ x₂ y : X₀), ReflRel d₀ d₁ x₁ x₂ → f (x₁, y) = f (x₂, y) := by
      intro x₁ x₂ y h
      induction h with
      | refl _ => rfl
      | step e =>
        have h1 := congrFun hf (e, s₀ y)
        dsimp only [setMonCat] at h1
        rw [hs₀ y, hs₁ y] at h1
        exact h1
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    have hstep2 : ∀ (x y₁ y₂ : X₀), ReflRel d₀ d₁ y₁ y₂ → f (x, y₁) = f (x, y₂) := by
      intro x y₁ y₂ h
      induction h with
      | refl _ => rfl
      | step e =>
        have h1 := congrFun hf (s₀ x, e)
        dsimp only [setMonCat] at h1
        rw [hs₀ x, hs₁ x] at h1
        exact h1
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    have hwell : ∀ {x₁ x₂ y₁ y₂ : X₀}, rc.π x₁ = rc.π x₂ → rc.π y₁ = rc.π y₂ →
        f (x₁, y₁) = f (x₂, y₂) := by
      intro x₁ x₂ y₁ y₂ hx hy
      exact (hstep1 x₁ x₂ y₁ (hrel_of_eq hx)).trans (hstep2 x₂ y₁ y₂ (hrel_of_eq hy))
    let m : rc.pt × rc.pt → Z := fun p =>
      f (Classical.choose (hπ_surj p.1), Classical.choose (hπ_surj p.2))
    refine ⟨m, ?_, ?_⟩
    · funext p
      exact hwell (Classical.choose_spec (hπ_surj (rc.π p.1)))
                  (Classical.choose_spec (hπ_surj (rc.π p.2)))
    · intro m' hm'
      funext p
      cases p with
      | mk q₁ q₂ =>
        obtain ⟨x, rfl⟩ := hπ_surj q₁
        obtain ⟨y, rfl⟩ := hπ_surj q₂
        have h1 : m' (rc.π x, rc.π y) = f (x, y) := congrFun hm' (x, y)
        have h2 : m (rc.π x, rc.π y) = f (x, y) :=
          hwell (Classical.choose_spec (hπ_surj (rc.π x)))
                (Classical.choose_spec (hπ_surj (rc.π y)))
        exact h1.trans h2.symm

private theorem diag_preserves_bar
    (A : MonoidObj setMonCat) (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod diagMonFunctor M) (mapLeftMod diagMonFunctor N))) :
    IsIso (barComparison diagMonFunctor M N colC colD) := by
  rw [barComparison_isIso_iff]
  let X := barSimp M N
  let rc := reflCoeqOfSimpColimit colC
  have hs₀ : ∀ x, X.face 0 0 (X.degen 0 0 x) = x := fun x => congrFun (X.face_zero_degen_zero 0) x
  have hs₁ : ∀ x, X.face 0 ⟨1, by omega⟩ (X.degen 0 0 x) = x :=
    fun x => congrFun (X.face_one_degen_zero 0) x
  have hdiag := diag_preserves_reflCoeq (X.face 0 0) (X.face 0 ⟨1, by omega⟩) (X.degen 0 0)
    hs₀ hs₁ (colC.cocone.app 0) rc rfl rfl
  -- Transport along the explicit bijections barObjIso 0 and barObjIso 1
  let e0 := barObjIso diagMonFunctor M N 0
  let e1 := barObjIso diagMonFunctor M N 1
  let d₀' := (barSimp (mapRightMod diagMonFunctor M) (mapLeftMod diagMonFunctor N)).face 0 0
  let d₁' := (barSimp (mapRightMod diagMonFunctor M) (mapLeftMod diagMonFunctor N)).face 0 ⟨1, by omega⟩
  have hcomm0 : ∀ p, e0.hom (d₀' p) = (X.face 0 0 (e1.hom p).1, X.face 0 0 (e1.hom p).2) :=
    fun _ => rfl
  have hcomm1 : ∀ p, e0.hom (d₁' p) = (X.face 0 ⟨1, by omega⟩ (e1.hom p).1,
                                       X.face 0 ⟨1, by omega⟩ (e1.hom p).2) :=
    fun _ => rfl
  refine ⟨?_, ?_⟩
  · funext p
    show (colC.cocone.app 0 (e0.hom (d₀' p)).1, colC.cocone.app 0 (e0.hom (d₀' p)).2) =
         (colC.cocone.app 0 (e0.hom (d₁' p)).1, colC.cocone.app 0 (e0.hom (d₁' p)).2)
    rw [hcomm0, hcomm1]
    exact Prod.ext (congrFun rc.cond _) (congrFun rc.cond _)
  · intro Z f hf
    let f' : (X.obj 0 × X.obj 0) → Z := fun p => f (e0.inv p)
    have hf' : setMonCat.comp f' (fun p : X.obj 1 × X.obj 1 => (X.face 0 0 p.1, X.face 0 0 p.2)) =
               setMonCat.comp f' (fun p : X.obj 1 × X.obj 1 =>
                 (X.face 0 ⟨1, by omega⟩ p.1, X.face 0 ⟨1, by omega⟩ p.2)) := by
      funext p
      have h1 := congrFun hf (e1.inv p)
      have he1 : e1.hom (e1.inv p) = p := congrFun e1.hom_inv p
      have h2 : e0.inv (X.face 0 0 p.1, X.face 0 0 p.2) = d₀' (e1.inv p) := by
        have := congrArg e0.inv (hcomm0 (e1.inv p))
        rw [he1] at this
        have hinv : e0.inv (e0.hom (d₀' (e1.inv p))) = d₀' (e1.inv p) := congrFun e0.inv_hom _
        exact this.symm.trans hinv
      have h3 : e0.inv (X.face 0 ⟨1, by omega⟩ p.1, X.face 0 ⟨1, by omega⟩ p.2) = d₁' (e1.inv p) := by
        have := congrArg e0.inv (hcomm1 (e1.inv p))
        rw [he1] at this
        have hinv : e0.inv (e0.hom (d₁' (e1.inv p))) = d₁' (e1.inv p) := congrFun e0.inv_hom _
        exact this.symm.trans hinv
      show f (e0.inv (X.face 0 0 p.1, X.face 0 0 p.2)) =
           f (e0.inv (X.face 0 ⟨1, by omega⟩ p.1, X.face 0 ⟨1, by omega⟩ p.2))
      rw [h2, h3]
      exact h1
    obtain ⟨m, hm, huniq⟩ := hdiag.2 f' hf'
    refine ⟨m, ?_, ?_⟩
    · funext p
      have h1 := congrFun hm (e0.hom p)
      have hinv : e0.inv (e0.hom p) = p := congrFun e0.inv_hom p
      change m (colC.cocone.app 0 (e0.hom p).1, colC.cocone.app 0 (e0.hom p).2) = f p
      rw [← hinv]
      exact h1
    · intro m' hm'
      apply huniq m'
      funext p
      have h1 := congrFun hm' (e0.inv p)
      have hinv : e0.hom (e0.inv p) = p := congrFun e0.hom_inv p
      change m' (colC.cocone.app 0 p.1, colC.cocone.app 0 p.2) = f (e0.inv p)
      rw [← hinv]
      exact h1

private theorem diag_not_preserves_coprod :
    ¬ PreservesBinaryCoproducts diagMonFunctor.toCatFunctor := by
  intro hpres
  let copC : BinaryCoproduct setMonCat.toCat PUnit PUnit :=
    { pt := Sum PUnit PUnit
      inl := Sum.inl
      inr := Sum.inr
      desc := fun f g s => match s with | Sum.inl x => f x | Sum.inr y => g y
      fac_inl := fun _ _ => rfl
      fac_inr := fun _ _ => rfl
      uniq := fun _ _ m h1 h2 => by
        funext s
        cases s with
        | inl x => exact congrFun h1 x
        | inr y => exact congrFun h2 y }
  let copD : BinaryCoproduct setMonCat.toCat (PUnit × PUnit) (PUnit × PUnit) :=
    { pt := Sum (PUnit × PUnit) (PUnit × PUnit)
      inl := Sum.inl
      inr := Sum.inr
      desc := fun f g s => match s with | Sum.inl x => f x | Sum.inr y => g y
      fac_inl := fun _ _ => rfl
      fac_inr := fun _ _ => rfl
      uniq := fun _ _ m h1 h2 => by
        funext s
        cases s with
        | inl x => exact congrFun h1 x
        | inr y => exact congrFun h2 y }
  obtain ⟨inv, _, hhom_inv⟩ := hpres PUnit PUnit copC copD
  let a : Sum PUnit PUnit × Sum PUnit PUnit := (Sum.inl PUnit.unit, Sum.inr PUnit.unit)
  have ha : copD.desc (diagMonFunctor.map copC.inl) (diagMonFunctor.map copC.inr) (inv a) = a :=
    congrFun hhom_inv a
  cases hinv : inv a with
  | inl p =>
    rw [hinv] at ha
    injection ha with _ h2
    contradiction
  | inr p =>
    rw [hinv] at ha
    injection ha with h1 _
    contradiction

/-! ### Part E: Counterexample (4b) — `(-)^{ℤ/2} : ℤ/2-Set → Set` -/

private structure Z2Set where
  carrier : Type
  inv : carrier → carrier
  inv_inv : ∀ x, inv (inv x) = x

private structure Z2Hom (X Y : Z2Set) where
  toFun : X.carrier → Y.carrier
  equiv : ∀ x, toFun (X.inv x) = Y.inv (toFun x)

private theorem z2Hom_ext {X Y : Z2Set} {f g : Z2Hom X Y} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g; congr 1; funext x; exact h x

private def z2MonCat : MonCat where
  Obj := Z2Set
  Hom := Z2Hom
  id X := ⟨fun x => x, fun _ => rfl⟩
  comp g f := ⟨fun x => g.toFun (f.toFun x), fun x => by rw [f.equiv, g.equiv]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensorObj X Y :=
    ⟨X.carrier × Y.carrier, fun p => (X.inv p.1, Y.inv p.2),
     fun p => Prod.ext (X.inv_inv p.1) (Y.inv_inv p.2)⟩
  tensorHom f g :=
    ⟨fun p => (f.toFun p.1, g.toFun p.2),
     fun p => Prod.ext (f.equiv p.1) (g.equiv p.2)⟩
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  unit := ⟨PUnit, fun _ => PUnit.unit, fun _ => rfl⟩
  assoc _ _ _ :=
    { hom := ⟨fun p => (p.1.1, (p.1.2, p.2)), fun _ => rfl⟩
      inv := ⟨fun p => ((p.1, p.2.1), p.2.2), fun _ => rfl⟩
      inv_hom := rfl
      hom_inv := rfl }
  assoc_natural _ _ _ := rfl
  leftUnitor _ :=
    { hom := ⟨fun p => p.2, fun _ => rfl⟩
      inv := ⟨fun x => (PUnit.unit, x), fun _ => rfl⟩
      inv_hom := rfl
      hom_inv := rfl }
  leftUnitor_natural _ := rfl
  rightUnitor _ :=
    { hom := ⟨fun p => p.1, fun _ => rfl⟩
      inv := ⟨fun x => (x, PUnit.unit), fun _ => rfl⟩
      inv_hom := rfl
      hom_inv := rfl }
  rightUnitor_natural _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

private def fixedMonFunctor : MonFunctor z2MonCat setMonCat where
  obj X := { x : X.carrier // X.inv x = x }
  map f p := ⟨f.toFun p.1, by rw [← f.equiv, p.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  mapUnit :=
    { hom := fun _ => ⟨PUnit.unit, rfl⟩
      inv := fun _ => PUnit.unit
      inv_hom := rfl
      hom_inv := rfl }
  mapTensor _ _ :=
    { hom := fun p => ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
      inv := fun p => (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
      inv_hom := rfl
      hom_inv := rfl }
  mapTensor_natural _ _ := rfl
  mapAssoc _ _ _ := rfl
  mapLeftUnitor _ := rfl
  mapRightUnitor _ := rfl

private def z2BoolTriv : Z2Set where
  carrier := Bool
  inv b := b
  inv_inv _ := rfl

private def z2BoolSwap : Z2Set where
  carrier := Bool
  inv b := !b
  inv_inv b := by cases b <;> rfl

private def z2MonoidA : MonoidObj z2MonCat where
  carrier := z2BoolTriv
  mul := ⟨fun p => xor p.1 p.2, fun _ => rfl⟩
  one := ⟨fun _ => false, fun _ => rfl⟩
  mul_assoc := z2Hom_ext fun p => by
    cases p with | mk p1 c => cases p1 with | mk a b => cases a <;> cases b <;> cases c <;> rfl
  one_mul := z2Hom_ext fun p => by cases p with | mk u b => cases b <;> rfl
  mul_one := z2Hom_ext fun p => by cases p with | mk a u => cases a <;> rfl

private def z2RightModM : RightMod z2MonoidA where
  carrier := z2BoolSwap
  act := ⟨fun p => xor p.1 p.2, fun p => by cases p with | mk a b => cases a <;> cases b <;> rfl⟩
  act_assoc := z2Hom_ext fun p => by
    cases p with | mk p1 c => cases p1 with | mk a b => cases a <;> cases b <;> cases c <;> rfl
  act_one := z2Hom_ext fun p => by cases p with | mk a u => cases a <;> rfl

private def z2LeftModN : LeftMod z2MonoidA where
  carrier := z2MonCat.unit
  act := ⟨fun _ => PUnit.unit, fun _ => rfl⟩
  act_assoc := rfl
  one_act := rfl

private def z2ColC : SimpColimit (barSimp z2RightModM z2LeftModN) :=
  simpColimitOfReflCoeq
    { pt := z2MonCat.unit
      π := ⟨fun _ => PUnit.unit, fun _ => rfl⟩
      cond := rfl
      desc := fun {Z} f hf =>
        ⟨fun _ => f.toFun (false, PUnit.unit), fun _ => by
          have h1 : f.toFun (true, PUnit.unit) = f.toFun (false, PUnit.unit) := by
            have := congrArg (fun h => h.toFun (false, (true, PUnit.unit))) hf
            exact this
          have h2 := f.equiv (false, PUnit.unit)
          exact h1.symm.trans h2⟩
      fac := fun {Z} f hf => z2Hom_ext fun p => by
        cases p with
        | mk b u =>
          cases u
          cases b with
          | false => rfl
          | true =>
            have := congrArg (fun h => h.toFun (false, (true, PUnit.unit))) hf
            exact this.symm
      uniq := fun {Z} f _ m hm => z2Hom_ext fun u => by
        cases u
        exact congrArg (fun h => h.toFun (false, PUnit.unit)) hm }

private def z2ColD : SimpColimit (barSimp (mapRightMod fixedMonFunctor z2RightModM)
    (mapLeftMod fixedMonFunctor z2LeftModN)) :=
  simpColimitOfReflCoeq
    { pt := Empty
      π := fun p => by
        have h := p.1.2
        cases hb : p.1.1 <;> simp [z2RightModM, z2BoolSwap, hb] at h
      cond := by
        funext p
        have h := p.1.2
        cases hb : p.1.1 <;> simp [z2RightModM, z2BoolSwap, hb] at h
      desc := fun _ _ e => Empty.elim e
      fac := fun _ _ => by
        funext p
        have h := p.1.2
        cases hb : p.1.1 <;> simp [z2RightModM, z2BoolSwap, hb] at h
      uniq := fun _ _ _ _ => by
        funext e
        exact Empty.elim e }

private theorem fixed_not_preserves_bar :
    ¬ IsIso (barComparison fixedMonFunctor z2RightModM z2LeftModN z2ColC z2ColD) := by
  rintro ⟨inv, _, _⟩
  exact Empty.elim (inv ⟨PUnit.unit, rfl⟩)

end W3_mo_304621

theorem OMA.solution : type_of% @OMA.S_mo_304621.main := by
  refine ⟨W3_mo_304621.barComparison_id_isIso,
          W3_mo_304621.barComparison_comp,
          W3_mo_304621.simpColimit_iff_reflCoeq,
          W3_mo_304621.barComparison_isIso_iff,
          W3_mo_304621.leftAdjoint_preserves_bar,
          fun C D F X ⟨sp⟩ =>
            ⟨⟨W3_mo_304621.simpColimitOfReflCoeq (W3_mo_304621.reflCoeqOfSplit sp)⟩,
             ⟨W3_mo_304621.simpColimitOfReflCoeq
                (W3_mo_304621.reflCoeqOfSplit (W3_mo_304621.mapSplitSimpObj F sp))⟩⟩,
          W3_mo_304621.split_preserves_bar,
          W3_mo_304621.conservative_reflects_bar,
          ⟨W3_mo_304621.setMonCat, W3_mo_304621.setMonCat, W3_mo_304621.diagMonFunctor,
           W3_mo_304621.diag_preserves_bar, W3_mo_304621.diag_not_preserves_coprod⟩,
          ⟨W3_mo_304621.z2MonCat, W3_mo_304621.setMonCat, W3_mo_304621.fixedMonFunctor,
           W3_mo_304621.z2MonoidA, W3_mo_304621.z2RightModM, W3_mo_304621.z2LeftModN,
           W3_mo_304621.z2ColC, W3_mo_304621.z2ColD, W3_mo_304621.fixed_not_preserves_bar⟩⟩
