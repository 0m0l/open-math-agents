import OMAStatements.S_mo_234550

open OMA.S_mo_234550

namespace OMA.P_mo_234550

universe u

/-! ### Category, Iso, Natural Iso, and Adjunction Helpers -/

lemma isEpi_comp {C : CatObj.{u}} {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : IsEpi C f) (hg : IsEpi C g) : IsEpi C (C.comp g f) := by
  intro W u v h
  rw [← C.assoc, ← C.assoc] at h
  exact hg _ _ (hf _ _ h)

def isoRefl {C : CatObj.{u}} (X : C.Obj) : IsoObj C X X where
  toHom := C.id X
  invHom := C.id X
  inv_to := C.id_comp (C.id X)
  to_inv := C.id_comp (C.id X)

def isoSymm {C : CatObj.{u}} {X Y : C.Obj} (e : IsoObj C X Y) : IsoObj C Y X where
  toHom := e.invHom
  invHom := e.toHom
  inv_to := e.to_inv
  to_inv := e.inv_to

def isoTrans {C : CatObj.{u}} {X Y Z : C.Obj}
    (e₁ : IsoObj C X Y) (e₂ : IsoObj C Y Z) : IsoObj C X Z where
  toHom := C.comp e₂.toHom e₁.toHom
  invHom := C.comp e₁.invHom e₂.invHom
  inv_to := by
    rw [C.assoc, ← C.assoc e₂.invHom e₂.toHom e₁.toHom, e₂.inv_to, C.id_comp, e₁.inv_to]
  to_inv := by
    rw [C.assoc, ← C.assoc e₁.toHom e₁.invHom e₂.invHom, e₁.to_inv, C.id_comp, e₂.to_inv]

def mapIso {C D : CatObj.{u}} (F : FunctorObj C D) {X Y : C.Obj}
    (e : IsoObj C X Y) : IsoObj D (F.mapObj X) (F.mapObj Y) where
  toHom := F.mapHom e.toHom
  invHom := F.mapHom e.invHom
  inv_to := by rw [← F.map_comp, e.inv_to, F.map_id]
  to_inv := by rw [← F.map_comp, e.to_inv, F.map_id]

def natIsoSymm {C D : CatObj.{u}} {F G : FunctorObj C D}
    (α : NatIso F G) : NatIso G F where
  app X := isoSymm (α.app X)
  natural {X Y} f := by
    dsimp [isoSymm]
    calc
      D.comp (α.app Y).invHom (G.mapHom f)
          = D.comp (α.app Y).invHom (D.comp (G.mapHom f) (D.id (G.mapObj X))) := by
              rw [D.comp_id]
      _   = D.comp (α.app Y).invHom
              (D.comp (G.mapHom f) (D.comp (α.app X).toHom (α.app X).invHom)) := by
              rw [(α.app X).to_inv]
      _   = D.comp (α.app Y).invHom
              (D.comp (D.comp (G.mapHom f) (α.app X).toHom) (α.app X).invHom) := by
              rw [D.assoc]
      _   = D.comp (α.app Y).invHom
              (D.comp (D.comp (α.app Y).toHom (F.mapHom f)) (α.app X).invHom) := by
              rw [α.natural]
      _   = D.comp (D.comp (α.app Y).invHom (D.comp (α.app Y).toHom (F.mapHom f)))
              (α.app X).invHom := by
              rw [← D.assoc]
      _   = D.comp (D.comp (D.comp (α.app Y).invHom (α.app Y).toHom) (F.mapHom f))
              (α.app X).invHom := by
              rw [← D.assoc (α.app Y).invHom]
      _   = D.comp (F.mapHom f) (α.app X).invHom := by
              rw [(α.app Y).inv_to, D.id_comp]

def natIsoTrans {C D : CatObj.{u}} {F G H : FunctorObj C D}
    (α : NatIso F G) (β : NatIso G H) : NatIso F H where
  app X := isoTrans (α.app X) (β.app X)
  natural {X Y} f := by
    dsimp [isoTrans]
    rw [D.assoc, α.natural, ← D.assoc, β.natural, D.assoc]

def natIsoWhiskerLeft {C D E : CatObj.{u}} (H : FunctorObj D E)
    {F G : FunctorObj C D} (α : NatIso F G) :
    NatIso (compFunctor H F) (compFunctor H G) where
  app X := mapIso H (α.app X)
  natural {X Y} f := by
    dsimp [compFunctor, mapIso]
    rw [← H.map_comp, α.natural, H.map_comp]

def natIsoWhiskerRight {C D E : CatObj.{u}} {F G : FunctorObj D E}
    (α : NatIso F G) (H : FunctorObj C D) :
    NatIso (compFunctor F H) (compFunctor G H) where
  app X := α.app (H.mapObj X)
  natural {X Y} f := by
    dsimp [compFunctor]
    exact α.natural (H.mapHom f)

def natIsoCompAssoc {B C D E : CatObj.{u}}
    (H : FunctorObj D E) (G : FunctorObj C D) (F : FunctorObj B C) :
    NatIso (compFunctor H (compFunctor G F)) (compFunctor (compFunctor H G) F) where
  app X := isoRefl _
  natural {X Y} f := by
    dsimp [compFunctor, isoRefl]
    rw [E.id_comp, E.comp_id]

def natIsoIdComp {C D : CatObj.{u}} (F : FunctorObj C D) :
    NatIso (compFunctor (idFunctor D) F) F where
  app X := isoRefl _
  natural {X Y} f := by
    dsimp [compFunctor, idFunctor, isoRefl]
    rw [D.id_comp, D.comp_id]

def adjUnit {C D : CatObj.{u}} {L : FunctorObj C D} {R : FunctorObj D C}
    (adj : Adjunction L R) (A : C.Obj) : C.Hom A (R.mapObj (L.mapObj A)) :=
  adj.homEquiv (D.id (L.mapObj A))

def adjCounit {C D : CatObj.{u}} {L : FunctorObj C D} {R : FunctorObj D C}
    (adj : Adjunction L R) (X : D.Obj) : D.Hom (L.mapObj (R.mapObj X)) X :=
  adj.homEquivInv (C.id (R.mapObj X))

lemma adj_homEquivInv_eq {C D : CatObj.{u}} {L : FunctorObj C D} {R : FunctorObj D C}
    (adj : Adjunction L R) {A : C.Obj} {X : D.Obj} (g : C.Hom A (R.mapObj X)) :
    adj.homEquivInv g = D.comp (adjCounit adj X) (L.mapHom g) := by
  have h : adj.homEquiv (D.comp (adjCounit adj X) (L.mapHom g)) = g := by
    rw [adj.nat_left]
    dsimp [adjCounit]
    rw [adj.right_inv, C.id_comp]
  calc
    adj.homEquivInv g
        = adj.homEquivInv (adj.homEquiv (D.comp (adjCounit adj X) (L.mapHom g))) := by
            rw [h]
    _   = D.comp (adjCounit adj X) (L.mapHom g) := adj.left_inv _

lemma adj_counit_nat {C D : CatObj.{u}} {L : FunctorObj C D} {R : FunctorObj D C}
    (adj : Adjunction L R) {X Y : D.Obj} (k : D.Hom X Y) :
    D.comp k (adjCounit adj X) = D.comp (adjCounit adj Y) (L.mapHom (R.mapHom k)) := by
  have h1 : adj.homEquiv (D.comp k (adjCounit adj X)) = R.mapHom k := by
    rw [adj.nat_right]
    dsimp [adjCounit]
    rw [adj.right_inv, C.comp_id]
  have h2 : adj.homEquiv (D.comp (adjCounit adj Y) (L.mapHom (R.mapHom k))) = R.mapHom k := by
    rw [adj.nat_left]
    dsimp [adjCounit]
    rw [adj.right_inv, C.id_comp]
  calc
    D.comp k (adjCounit adj X)
        = adj.homEquivInv (adj.homEquiv (D.comp k (adjCounit adj X))) := (adj.left_inv _).symm
    _   = adj.homEquivInv (adj.homEquiv (D.comp (adjCounit adj Y) (L.mapHom (R.mapHom k)))) := by
            rw [h1, h2]
    _   = D.comp (adjCounit adj Y) (L.mapHom (R.mapHom k)) := adj.left_inv _

lemma adj_unit_nat {C D : CatObj.{u}} {L : FunctorObj C D} {R : FunctorObj D C}
    (adj : Adjunction L R) {A B : C.Obj} (h : C.Hom A B) :
    C.comp (adjUnit adj B) h = C.comp (R.mapHom (L.mapHom h)) (adjUnit adj A) := by
  dsimp [adjUnit]
  rw [← adj.nat_left, ← adj.nat_right, D.id_comp, D.comp_id]

def rightAdjointUnique {C D : CatObj.{u}} {L : FunctorObj C D}
    {R₁ R₂ : FunctorObj D C} (adj₁ : Adjunction L R₁) (adj₂ : Adjunction L R₂) :
    NatIso R₁ R₂ where
  app X :=
    { toHom := adj₂.homEquiv (adjCounit adj₁ X)
      invHom := adj₁.homEquiv (adjCounit adj₂ X)
      inv_to := by
        rw [← adj₁.nat_left, ← adj_homEquivInv_eq adj₂, adj₂.left_inv]
        dsimp [adjCounit]
        exact adj₁.right_inv _
      to_inv := by
        rw [← adj₂.nat_left, ← adj_homEquivInv_eq adj₁, adj₁.left_inv]
        dsimp [adjCounit]
        exact adj₂.right_inv _ }
  natural {X Y} f := by
    dsimp
    rw [← adj₂.nat_left, ← adj_counit_nat adj₁ f, adj₂.nat_right]

lemma adjUnitIsoOfFullFaithful {C D : CatObj.{u}} {L : FunctorObj C D}
    {R : FunctorObj D C} (adj : Adjunction L R) (hff : IsFullFaithful L) :
    Nonempty (NatIso (idFunctor C) (compFunctor R L)) := by
  refine ⟨{
    app := fun A =>
      let h := hff (adjCounit adj (L.mapObj A))
      { toHom := adjUnit adj A
        invHom := Classical.choose h
        inv_to := by
          have hspec := Classical.choose_spec h
          have hL : L.mapHom (C.comp (Classical.choose h) (adjUnit adj A)) = D.id (L.mapObj A) := by
            rw [L.map_comp, hspec.1]
            rw [← adj_homEquivInv_eq adj]
            dsimp [adjUnit]
            exact adj.left_inv _
          have hL_id : L.mapHom (C.id A) = D.id (L.mapObj A) := L.map_id A
          have hid := hff (D.id (L.mapObj A))
          have h1 : C.comp (Classical.choose h) (adjUnit adj A) = Classical.choose hid :=
            (Classical.choose_spec hid).2 _ hL
          have h2 : C.id A = Classical.choose hid :=
            (Classical.choose_spec hid).2 _ hL_id
          exact h1.trans h2.symm
        to_inv := by
          have hspec := Classical.choose_spec h
          dsimp [adjUnit, idFunctor, compFunctor]
          rw [← adj.nat_left, D.id_comp, hspec.1]
          dsimp [adjCounit]
          exact adj.right_inv _ }
    natural := by
      intro X Y f
      dsimp [idFunctor, compFunctor]
      exact adj_unit_nat adj f }⟩

def adjComp {C D E : CatObj.{u}}
    {L₁ : FunctorObj C D} {R₁ : FunctorObj D C} (adj₁ : Adjunction L₁ R₁)
    {L₂ : FunctorObj D E} {R₂ : FunctorObj E D} (adj₂ : Adjunction L₂ R₂) :
    Adjunction (compFunctor L₂ L₁) (compFunctor R₁ R₂) where
  homEquiv {A} {X} f := adj₁.homEquiv (adj₂.homEquiv (f : E.Hom (L₂.mapObj (L₁.mapObj A)) X))
  homEquivInv {A} {X} g :=
    adj₂.homEquivInv (adj₁.homEquivInv (g : C.Hom A (R₁.mapObj (R₂.mapObj X))))
  left_inv {A} {X} f := by
    dsimp [compFunctor] at f ⊢
    rw [adj₁.left_inv, adj₂.left_inv]
  right_inv {A} {X} g := by
    dsimp [compFunctor] at g ⊢
    rw [adj₂.right_inv, adj₁.right_inv]
  nat_left {A B} {X} h f := by
    dsimp [compFunctor] at f ⊢
    rw [adj₂.nat_left, adj₁.nat_left]
  nat_right {A} {X Y} k f := by
    dsimp [compFunctor] at f ⊢
    rw [adj₂.nat_right, adj₁.nat_right]

def adjCongrLeft {C D : CatObj.{u}} {L₁ L₂ : FunctorObj C D}
    (α : NatIso L₁ L₂) {R : FunctorObj D C} (adj : Adjunction L₂ R) :
    Adjunction L₁ R where
  homEquiv {A} {X} f := adj.homEquiv (D.comp f (α.app A).invHom)
  homEquivInv {A} {X} g := D.comp (adj.homEquivInv g) (α.app A).toHom
  left_inv {A} {X} f := by
    rw [adj.left_inv, D.assoc, (α.app A).inv_to, D.comp_id]
  right_inv {A} {X} g := by
    rw [D.assoc, (α.app A).to_inv, D.comp_id, adj.right_inv]
  nat_left {A B} {X} h f := by
    have hnat := (natIsoSymm α).natural h
    dsimp [natIsoSymm, isoSymm] at hnat
    rw [D.assoc, ← hnat, ← D.assoc, adj.nat_left]
  nat_right {A} {X Y} k f := by
    rw [D.assoc, adj.nat_right]

def catEquivAdjunction {C D : CatObj.{u}} (E : CatEquiv C D) :
    Adjunction E.fwd E.bwd :=
  let η_to (A : C.Obj) : C.Hom A (E.bwd.mapObj (E.fwd.mapObj A)) :=
    (E.unitIso.app A).toHom
  let η_inv (A : C.Obj) : C.Hom (E.bwd.mapObj (E.fwd.mapObj A)) A :=
    (E.unitIso.app A).invHom
  let ε_to (X : D.Obj) : D.Hom (E.fwd.mapObj (E.bwd.mapObj X)) X :=
    (E.counitIso.app X).toHom
  let ε_inv (X : D.Obj) : D.Hom X (E.fwd.mapObj (E.bwd.mapObj X)) :=
    (E.counitIso.app X).invHom
  have hη_to_inv : ∀ A, C.comp (η_to A) (η_inv A) = C.id (E.bwd.mapObj (E.fwd.mapObj A)) :=
    fun A => (E.unitIso.app A).to_inv
  have hε_to_inv : ∀ X, D.comp (ε_to X) (ε_inv X) = D.id X :=
    fun X => (E.counitIso.app X).to_inv
  have hη_nat : ∀ {A B : C.Obj} (h : C.Hom A B),
      C.comp (η_to B) h = C.comp (E.bwd.mapHom (E.fwd.mapHom h)) (η_to A) :=
    fun h => E.unitIso.natural h
  have hε_nat : ∀ {X Y : D.Obj} (u : D.Hom X Y),
      D.comp (ε_to Y) (E.fwd.mapHom (E.bwd.mapHom u)) = D.comp u (ε_to X) :=
    fun u => E.counitIso.natural u
  let k (X : D.Obj) : C.Hom (E.bwd.mapObj X) (E.bwd.mapObj X) :=
    C.comp (E.bwd.mapHom (ε_to X)) (η_to (E.bwd.mapObj X))
  let kInv (X : D.Obj) : C.Hom (E.bwd.mapObj X) (E.bwd.mapObj X) :=
    C.comp (η_inv (E.bwd.mapObj X)) (E.bwd.mapHom (ε_inv X))
  have hk : ∀ X, C.comp (k X) (kInv X) = C.id (E.bwd.mapObj X) := by
    intro X
    dsimp [k, kInv]
    rw [C.assoc, ← C.assoc (η_to (E.bwd.mapObj X)) (η_inv (E.bwd.mapObj X)),
      hη_to_inv (E.bwd.mapObj X), C.id_comp, ← E.bwd.map_comp, hε_to_inv X, E.bwd.map_id]
  have hG_faithful : ∀ {X Y : D.Obj} (u v : D.Hom X Y),
      E.bwd.mapHom u = E.bwd.mapHom v → u = v := by
    intro X Y u v huv
    have h1 : D.comp u (ε_to X) = D.comp v (ε_to X) := by
      calc
        D.comp u (ε_to X)
            = D.comp (ε_to Y) (E.fwd.mapHom (E.bwd.mapHom u)) := (hε_nat u).symm
        _   = D.comp (ε_to Y) (E.fwd.mapHom (E.bwd.mapHom v)) := by rw [huv]
        _   = D.comp v (ε_to X) := hε_nat v
    calc
      u   = D.comp u (D.id X) := (D.comp_id u).symm
      _   = D.comp u (D.comp (ε_to X) (ε_inv X)) := by rw [hε_to_inv X]
      _   = D.comp (D.comp u (ε_to X)) (ε_inv X) := (D.assoc _ _ _).symm
      _   = D.comp (D.comp v (ε_to X)) (ε_inv X) := by rw [h1]
      _   = D.comp v (D.comp (ε_to X) (ε_inv X)) := D.assoc _ _ _
      _   = D.comp v (D.id X) := by rw [hε_to_inv X]
      _   = v := D.comp_id v
  let heq {A : C.Obj} {X : D.Obj} (f : D.Hom (E.fwd.mapObj A) X) :
      C.Hom A (E.bwd.mapObj X) :=
    C.comp (E.bwd.mapHom f) (η_to A)
  let heqInv {A : C.Obj} {X : D.Obj} (g : C.Hom A (E.bwd.mapObj X)) :
      D.Hom (E.fwd.mapObj A) X :=
    D.comp (ε_to X) (E.fwd.mapHom (C.comp (kInv X) g))
  have hright : ∀ {A : C.Obj} {X : D.Obj} (g : C.Hom A (E.bwd.mapObj X)),
      heq (heqInv g) = g := by
    intro A X g
    dsimp [heq, heqInv]
    rw [E.bwd.map_comp, C.assoc, ← hη_nat (C.comp (kInv X) g),
      ← C.assoc, ← C.assoc, hk X, C.id_comp]
  { homEquiv := heq
    homEquivInv := heqInv
    left_inv := by
      intro A X f
      apply hG_faithful
      have hr := hright (heq f)
      dsimp [heq] at hr
      calc
        E.bwd.mapHom (heqInv (heq f))
            = C.comp (E.bwd.mapHom (heqInv (heq f)))
                (C.id (E.bwd.mapObj (E.fwd.mapObj A))) := (C.comp_id _).symm
        _   = C.comp (E.bwd.mapHom (heqInv (heq f)))
                (C.comp (η_to A) (η_inv A)) := by rw [hη_to_inv A]
        _   = C.comp (C.comp (E.bwd.mapHom (heqInv (heq f))) (η_to A))
                (η_inv A) := (C.assoc _ _ _).symm
        _   = C.comp (C.comp (E.bwd.mapHom f) (η_to A)) (η_inv A) := by rw [hr]
        _   = C.comp (E.bwd.mapHom f) (C.comp (η_to A) (η_inv A)) := C.assoc _ _ _
        _   = C.comp (E.bwd.mapHom f) (C.id (E.bwd.mapObj (E.fwd.mapObj A))) := by
                rw [hη_to_inv A]
        _   = E.bwd.mapHom f := C.comp_id _
    right_inv := hright
    nat_left := by
      intro A B X h f
      dsimp [heq]
      rw [E.bwd.map_comp, C.assoc, ← hη_nat h, ← C.assoc]
    nat_right := by
      intro A X Y k_mor f
      dsimp [heq]
      rw [E.bwd.map_comp, C.assoc] }

/-! ### Part 1: Dual Special Adjoint Functor Theorem (Wide-Pushout Construction) -/

lemma pushout_epi {C : CatObj.{u}} {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom X Z}
    (P : PushoutCocone C f g) (hf : IsEpi C f) : IsEpi C P.inr := by
  intro W u v h
  have h1 : C.comp (C.comp u P.inl) f = C.comp (C.comp v P.inl) f := by
    rw [C.assoc, C.assoc, P.comm, ← C.assoc, ← C.assoc, h]
  have h2 := hf _ _ h1
  have hu : u = P.desc (C.comp u P.inl) (C.comp u P.inr) (by rw [C.assoc, C.assoc, P.comm]) :=
    P.uniq _ _ _ u rfl rfl
  have hv : v = P.desc (C.comp u P.inl) (C.comp u P.inr) (by rw [C.assoc, C.assoc, P.comm]) :=
    P.uniq _ _ _ v h2.symm h.symm
  exact hu.trans hv.symm

lemma coeq_epi {C : CatObj.{u}} {X Y : C.Obj} {f g : C.Hom X Y}
    (P : CoeqCocone C f g) : IsEpi C P.pi := by
  intro W u v h
  have hc : C.comp (C.comp u P.pi) f = C.comp (C.comp u P.pi) g := by
    rw [C.assoc, C.assoc, P.comm]
  have hu : u = P.desc (C.comp u P.pi) hc := P.uniq _ hc u rfl
  have hv : v = P.desc (C.comp u P.pi) hc := P.uniq _ hc v h.symm
  exact hu.trans hv.symm

lemma widePushout_base_epi {C : CatObj.{u}} {P : C.Obj} {I : Type u}
    {B : I → C.Obj} {f : ∀ i, C.Hom P (B i)} (W : WidePushoutCocone C B f)
    (hf : ∀ i, IsEpi C (f i)) : IsEpi C W.base := by
  intro Z u v h
  have hi : ∀ i, C.comp u (W.inl i) = C.comp v (W.inl i) := by
    intro i
    apply hf i
    rw [C.assoc, C.assoc, W.comm i, h]
  have hc : ∀ i, C.comp (C.comp u (W.inl i)) (f i) = C.comp u W.base := by
    intro i
    rw [C.assoc, W.comm i]
  have hu : u = W.desc (C.comp u W.base) (fun i => C.comp u (W.inl i)) hc :=
    W.uniq _ _ hc u rfl (fun _ => rfl)
  have hv : v = W.desc (C.comp u W.base) (fun i => C.comp u (W.inl i)) hc :=
    W.uniq _ _ hc v h.symm (fun i => (hi i).symm)
  exact hu.trans hv.symm

abbrev p0Idx {QCat MCat : CatObj.{u}} (_HQ : HasSmallColimits QCat)
    (G : GeneratingSetData QCat _HQ) (ι : FunctorObj QCat MCat) (X : MCat.Obj) : Type u :=
  Σ i : G.Idx, MCat.Hom (ι.mapObj (G.gen i)) X

abbrev p0Cocone {QCat MCat : CatObj.{u}} (HQ : HasSmallColimits QCat)
    (G : GeneratingSetData QCat HQ) (ι : FunctorObj QCat MCat) (X : MCat.Obj) :
    CoprodCocone QCat (fun p : p0Idx HQ G ι X => G.gen p.1) :=
  HQ.coprod (fun p : p0Idx HQ G ι X => G.gen p.1)

abbrev eps0Pair {QCat MCat : CatObj.{u}} (HQ : HasSmallColimits QCat)
    (G : GeneratingSetData QCat HQ) (ι : FunctorObj QCat MCat)
    (Hι : PreservesColimits ι HQ) (X : MCat.Obj) :=
  Hι.presCoprod (fun p : p0Idx HQ G ι X => G.gen p.1) (fun p => p.2)

abbrev qxIdx {QCat MCat : CatObj.{u}} (HQ : HasSmallColimits QCat)
    (G : GeneratingSetData QCat HQ) (CW : CoWellPoweredData QCat)
    (ι : FunctorObj QCat MCat) (Hι : PreservesColimits ι HQ) (X : MCat.Obj) : Type u :=
  Σ α : CW.QuotIdx (p0Cocone HQ G ι X).obj,
    { β : MCat.Hom (ι.mapObj (CW.quotObj (p0Cocone HQ G ι X).obj α)) X //
      MCat.comp β (ι.mapHom (CW.quotMor (p0Cocone HQ G ι X).obj α)) = (eps0Pair HQ G ι Hι X).1 }

abbrev qxCocone {QCat MCat : CatObj.{u}} (HQ : HasSmallColimits QCat)
    (G : GeneratingSetData QCat HQ) (CW : CoWellPoweredData QCat)
    (ι : FunctorObj QCat MCat) (Hι : PreservesColimits ι HQ) (X : MCat.Obj) :
    WidePushoutCocone QCat
      (fun p : qxIdx HQ G CW ι Hι X => CW.quotObj (p0Cocone HQ G ι X).obj p.1)
      (fun p : qxIdx HQ G CW ι Hι X => CW.quotMor (p0Cocone HQ G ι X).obj p.1) :=
  HQ.widePushout
    (fun p : qxIdx HQ G CW ι Hι X => CW.quotObj (p0Cocone HQ G ι X).obj p.1)
    (fun p : qxIdx HQ G CW ι Hι X => CW.quotMor (p0Cocone HQ G ι X).obj p.1)

abbrev epsXPair {QCat MCat : CatObj.{u}} (HQ : HasSmallColimits QCat)
    (G : GeneratingSetData QCat HQ) (CW : CoWellPoweredData QCat)
    (ι : FunctorObj QCat MCat) (Hι : PreservesColimits ι HQ) (X : MCat.Obj) :=
  Hι.presWidePushout
    (fun p : qxIdx HQ G CW ι Hι X => CW.quotObj (p0Cocone HQ G ι X).obj p.1)
    (fun p : qxIdx HQ G CW ι Hι X => CW.quotMor (p0Cocone HQ G ι X).obj p.1)
    (eps0Pair HQ G ι Hι X).1
    (fun p => p.2.1)
    (fun p => p.2.2)

def qxLift {QCat MCat : CatObj.{u}} (HQ : HasSmallColimits QCat)
    (G : GeneratingSetData QCat HQ) (CW : CoWellPoweredData QCat)
    (ι : FunctorObj QCat MCat) (Hι : PreservesColimits ι HQ)
    (X : MCat.Obj) {Y : QCat.Obj} (f : MCat.Hom (ι.mapObj Y) X) :
    { m : QCat.Hom Y (qxCocone HQ G CW ι Hι X).obj //
      MCat.comp (epsXPair HQ G CW ι Hι X).1 (ι.mapHom m) = f ∧
      ∀ m', MCat.comp (epsXPair HQ G CW ι Hι X).1 (ι.mapHom m') = f → m' = m } := by
  let P₀ := p0Cocone HQ G ι X
  let ε₀ := (eps0Pair HQ G ι Hι X).1
  let QX := qxCocone HQ G CW ι Hι X
  let εX := (epsXPair HQ G CW ι Hι X).1
  let SYIdx := Σ i : G.Idx, QCat.Hom (G.gen i) Y
  let SY := HQ.coprod (fun p : SYIdx => G.gen p.1)
  let cY : QCat.Hom SY.obj Y := SY.desc (fun p => p.2)
  let kY : QCat.Hom SY.obj P₀.obj :=
    SY.desc (fun p => P₀.inl ⟨p.1, MCat.comp f (ι.mapHom p.2)⟩)
  let BY := HQ.pushout cY kY
  have hcY_epi : IsEpi QCat cY := G.canon_epi Y
  have hqY_epi : IsEpi QCat BY.inr := pushout_epi BY hcY_epi
  have hcompat : MCat.comp f (ι.mapHom cY) = MCat.comp ε₀ (ι.mapHom kY) := by
    let hfam : ∀ p : SYIdx, MCat.Hom (ι.mapObj (G.gen p.1)) X :=
      fun p => MCat.comp f (ι.mapHom p.2)
    let pres := Hι.presCoprod (fun p : SYIdx => G.gen p.1) hfam
    have hL : ∀ p : SYIdx,
        MCat.comp (MCat.comp f (ι.mapHom cY)) (ι.mapHom (SY.inl p)) = hfam p := by
      intro p
      rw [MCat.assoc, ← ι.map_comp, SY.fac]
    have hR : ∀ p : SYIdx,
        MCat.comp (MCat.comp ε₀ (ι.mapHom kY)) (ι.mapHom (SY.inl p)) = hfam p := by
      intro p
      rw [MCat.assoc, ← ι.map_comp, SY.fac]
      exact (eps0Pair HQ G ι Hι X).2.1 ⟨p.1, hfam p⟩
    exact (pres.2.2 _ hL).trans (pres.2.2 _ hR).symm
  let βYPair := Hι.presPushout cY kY f ε₀ hcompat
  let βY := βYPair.1
  let pick := CW.pickQuot BY.inr hqY_epi
  let α := pick.1.1
  let iso := pick.1.2
  have hpick : QCat.comp iso.toHom BY.inr = CW.quotMor P₀.obj α := pick.2
  let β : MCat.Hom (ι.mapObj (CW.quotObj P₀.obj α)) X :=
    MCat.comp βY (ι.mapHom iso.invHom)
  have hβ : MCat.comp β (ι.mapHom (CW.quotMor P₀.obj α)) = ε₀ := by
    dsimp [β]
    rw [← hpick, ι.map_comp, MCat.assoc, ← MCat.assoc (ι.mapHom iso.invHom),
      ← ι.map_comp iso.invHom iso.toHom, iso.inv_to, ι.map_id, MCat.id_comp]
    exact βYPair.2.2.1
  let p₀ : qxIdx HQ G CW ι Hι X := ⟨α, ⟨β, hβ⟩⟩
  let m : QCat.Hom Y QX.obj := QCat.comp (QX.inl p₀) (QCat.comp iso.toHom BY.inl)
  have hm : MCat.comp εX (ι.mapHom m) = f := by
    dsimp [m]
    rw [ι.map_comp, ← MCat.assoc εX, (epsXPair HQ G CW ι Hι X).2.2.1 p₀]
    dsimp [p₀, β]
    rw [ι.map_comp, MCat.assoc βY, ← MCat.assoc (ι.mapHom iso.invHom),
      ← ι.map_comp iso.invHom iso.toHom, iso.inv_to, ι.map_id, MCat.id_comp]
    exact βYPair.2.1
  have huniq : ∀ m', MCat.comp εX (ι.mapHom m') = f → m' = m := by
    intro m' hm'
    let C := HQ.coeq m' m
    have hcomm : MCat.comp εX (ι.mapHom m') = MCat.comp εX (ι.mapHom m) :=
      hm'.trans hm.symm
    let γPair := Hι.presCoeq m' m εX hcomm
    let γ := γPair.1
    have hbase_epi : IsEpi QCat QX.base :=
      widePushout_base_epi QX (fun p => CW.quotMor_epi P₀.obj p.1)
    have hpi_epi : IsEpi QCat C.pi := coeq_epi C
    have hpb_epi : IsEpi QCat (QCat.comp C.pi QX.base) :=
      isEpi_comp hbase_epi hpi_epi
    let pick' := CW.pickQuot (QCat.comp C.pi QX.base) hpb_epi
    let α' := pick'.1.1
    let iso' := pick'.1.2
    have hpick' : QCat.comp iso'.toHom (QCat.comp C.pi QX.base) = CW.quotMor P₀.obj α' :=
      pick'.2
    let β' : MCat.Hom (ι.mapObj (CW.quotObj P₀.obj α')) X :=
      MCat.comp γ (ι.mapHom iso'.invHom)
    have hβ' : MCat.comp β' (ι.mapHom (CW.quotMor P₀.obj α')) = ε₀ := by
      dsimp [β']
      rw [← hpick', ι.map_comp, MCat.assoc, ← MCat.assoc (ι.mapHom iso'.invHom),
        ← ι.map_comp iso'.invHom iso'.toHom, iso'.inv_to, ι.map_id, MCat.id_comp,
        ι.map_comp, ← MCat.assoc, γPair.2.1, (epsXPair HQ G CW ι Hι X).2.1]
    let p' : qxIdx HQ G CW ι Hι X := ⟨α', ⟨β', hβ'⟩⟩
    let σ : QCat.Hom QX.obj QX.obj := QCat.comp (QX.inl p') (QCat.comp iso'.toHom C.pi)
    have hσ_base : QCat.comp σ QX.base = QCat.comp (QCat.id QX.obj) QX.base := by
      dsimp [σ]
      rw [QCat.assoc, QCat.assoc, hpick', QX.comm p', QCat.id_comp]
    have hσ : σ = QCat.id QX.obj := hbase_epi _ _ hσ_base
    calc
      m'  = QCat.comp (QCat.id QX.obj) m' := (QCat.id_comp m').symm
      _   = QCat.comp σ m' := by rw [hσ]
      _   = QCat.comp (QX.inl p') (QCat.comp iso'.toHom (QCat.comp C.pi m')) := by
              dsimp [σ]
              rw [QCat.assoc, QCat.assoc]
      _   = QCat.comp (QX.inl p') (QCat.comp iso'.toHom (QCat.comp C.pi m)) := by
              rw [C.comm]
      _   = QCat.comp σ m := by
              dsimp [σ]
              rw [QCat.assoc, QCat.assoc]
      _   = QCat.comp (QCat.id QX.obj) m := by rw [hσ]
      _   = m := QCat.id_comp m
  exact ⟨m, hm, huniq⟩

def saftRightAdjoint {QCat MCat : CatObj.{u}} (HQ : HasSmallColimits QCat)
    (G : GeneratingSetData QCat HQ) (CW : CoWellPoweredData QCat)
    (ι : FunctorObj QCat MCat) (Hι : PreservesColimits ι HQ) : FunctorObj MCat QCat where
  mapObj X := (qxCocone HQ G CW ι Hι X).obj
  mapHom {X Y} k := (qxLift HQ G CW ι Hι Y (MCat.comp k (epsXPair HQ G CW ι Hι X).1)).1
  map_id X := by
    let L := qxLift HQ G CW ι Hι X (MCat.comp (MCat.id X) (epsXPair HQ G CW ι Hι X).1)
    have h := L.2.2 (QCat.id (qxCocone HQ G CW ι Hι X).obj) (by
      rw [ι.map_id, MCat.comp_id, MCat.id_comp])
    exact h.symm
  map_comp {X Y Z} g f := by
    let Lgf := qxLift HQ G CW ι Hι Z
      (MCat.comp (MCat.comp g f) (epsXPair HQ G CW ι Hι X).1)
    let Lf := qxLift HQ G CW ι Hι Y (MCat.comp f (epsXPair HQ G CW ι Hι X).1)
    let Lg := qxLift HQ G CW ι Hι Z (MCat.comp g (epsXPair HQ G CW ι Hι Y).1)
    have h := Lgf.2.2 (QCat.comp Lg.1 Lf.1) (by
      rw [ι.map_comp, ← MCat.assoc, Lg.2.1, MCat.assoc, Lf.2.1, ← MCat.assoc])
    exact h.symm

def saftAdjunction {QCat MCat : CatObj.{u}} (HQ : HasSmallColimits QCat)
    (G : GeneratingSetData QCat HQ) (CW : CoWellPoweredData QCat)
    (ι : FunctorObj QCat MCat) (Hι : PreservesColimits ι HQ) :
    Adjunction ι (saftRightAdjoint HQ G CW ι Hι) where
  homEquiv {A} {X} f := (qxLift HQ G CW ι Hι X f).1
  homEquivInv {A} {X} g := MCat.comp (epsXPair HQ G CW ι Hι X).1 (ι.mapHom g)
  left_inv {A} {X} f := (qxLift HQ G CW ι Hι X f).2.1
  right_inv {A} {X} g := by
    let L := qxLift HQ G CW ι Hι X (MCat.comp (epsXPair HQ G CW ι Hι X).1 (ι.mapHom g))
    exact (L.2.2 g rfl).symm
  nat_left {A B} {X} h f := by
    let L₁ := qxLift HQ G CW ι Hι X (MCat.comp f (ι.mapHom h))
    let L₂ := qxLift HQ G CW ι Hι X f
    have h1 : ι.mapHom (QCat.comp L₂.1 h) = MCat.comp (ι.mapHom L₂.1) (ι.mapHom h) :=
      ι.map_comp L₂.1 h
    have h2 : MCat.comp (epsXPair HQ G CW ι Hι X).1 (ι.mapHom (QCat.comp L₂.1 h)) =
        MCat.comp f (ι.mapHom h) := by
      rw [h1, ← MCat.assoc, L₂.2.1]
    exact (L₁.2.2 (QCat.comp L₂.1 h) h2).symm
  nat_right {A} {X Y} k f := by
    let L₁ := qxLift HQ G CW ι Hι Y (MCat.comp k f)
    let Lk := qxLift HQ G CW ι Hι Y (MCat.comp k (epsXPair HQ G CW ι Hι X).1)
    let L₂ := qxLift HQ G CW ι Hι X f
    have h1 : ι.mapHom (QCat.comp Lk.1 L₂.1) = MCat.comp (ι.mapHom Lk.1) (ι.mapHom L₂.1) :=
      ι.map_comp Lk.1 L₂.1
    have h2 : MCat.comp (epsXPair HQ G CW ι Hι Y).1 (ι.mapHom (QCat.comp Lk.1 L₂.1)) =
        MCat.comp k f := by
      rw [h1, ← MCat.assoc, Lk.2.1, MCat.assoc, L₂.2.1]
    exact (L₁.2.2 (QCat.comp Lk.1 L₂.1) h2).symm

/-! ### Part 3: Inherited Grothendieck Site & Ringed Site Helpers -/

lemma isCartesian_id {C : CatObj.{u}} (F : FibredCat C) (X : F.total.Obj) :
    IsCartesian F.proj (F.total.id X) := by
  intro Z ψ h hh
  rw [F.proj.map_id, C.id_comp] at hh
  refine ⟨ψ, hh.symm, F.total.id_comp ψ, ?_⟩
  intro u' _ hu'
  rw [F.total.id_comp] at hu'
  exact hu'

lemma isCartesian_comp {C : CatObj.{u}} (F : FibredCat C) {X Y Z : F.total.Obj}
    {ψ : F.total.Hom Y Z} {φ : F.total.Hom X Y}
    (hψ : IsCartesian F.proj ψ) (hφ : IsCartesian F.proj φ) :
    IsCartesian F.proj (F.total.comp ψ φ) := by
  intro W χ h hh
  rw [F.proj.map_comp, C.assoc] at hh
  obtain ⟨v, hv1, hv2, hvuniq⟩ := hψ χ (C.comp (F.proj.mapHom φ) h) hh
  obtain ⟨u, hu1, hu2, huuniq⟩ := hφ v h hv1.symm
  refine ⟨u, hu1, ?_, ?_⟩
  · rw [F.total.assoc, hu2, hv2]
  · intro u' hu'1 hu'2
    have hcomp : F.total.comp ψ (F.total.comp φ u') = χ := by
      rw [← F.total.assoc]
      exact hu'2
    have hmap : F.proj.mapHom (F.total.comp φ u') = C.comp (F.proj.mapHom φ) h := by
      rw [F.proj.map_comp, hu'1]
    have hfeq := hvuniq (F.total.comp φ u') hmap hcomp
    exact huuniq u' hu'1 hfeq

lemma coverFam_eq {C : CatObj.{u}} {U : C.Obj} {I : Type u}
    {dom₁ dom₂ : I → C.Obj}
    {mor₁ : ∀ i, C.Hom (dom₁ i) U}
    {mor₂ : ∀ i, C.Hom (dom₂ i) U}
    (hdom : ∀ i, dom₁ i = dom₂ i)
    (hmor : ∀ i, HEq (mor₁ i) (mor₂ i)) :
    (⟨I, dom₁, mor₁⟩ : CoverFam C U) = ⟨I, dom₂, mor₂⟩ := by
  have hd : dom₁ = dom₂ := funext hdom
  subst hd
  congr 1
  funext i
  exact eq_of_heq (hmor i)

lemma cast_id_comp_heq {C : CatObj.{u}} {A U Z : C.Obj}
    (hEq : A = U) (g : C.Hom A Z) (f : C.Hom U Z)
    (hg : C.comp g (cast (congrArg (C.Hom U) hEq.symm) (C.id U)) = f) :
    HEq g f := by
  cases hEq
  simp only [cast_eq] at hg
  rw [C.comp_id] at hg
  exact heq_of_eq hg

lemma lift_pb_comm {C : CatObj.{u}} {A U V W Z : C.Obj}
    (hEq : A = U) (pφ : C.Hom A V) (f : C.Hom U V)
    (hf : C.comp pφ (cast (congrArg (C.Hom U) hEq.symm) (C.id U)) = f)
    (m₁ : C.Hom V W) (m₂ : C.Hom Z W) (g : C.Hom U Z)
    (hcomm : C.comp m₁ f = C.comp m₂ g) :
    C.comp m₁ pφ = C.comp m₂ (cast (congrArg (fun T => C.Hom T Z) hEq.symm) g) := by
  cases hEq
  simp only [cast_eq, C.comp_id] at hf ⊢
  rw [hf]
  exact hcomm

lemma lift_cocont_eq {C : CatObj.{u}} {A U W : C.Obj}
    (hEq : A = U) (pφ : C.Hom A W) (f : C.Hom U W)
    (hf : C.comp pφ (cast (congrArg (C.Hom U) hEq.symm) (C.id U)) = f) :
    pφ = C.comp f (cast (congrArg (fun T => C.Hom T U) hEq.symm) (C.id U)) := by
  cases hEq
  simp only [cast_eq, C.comp_id] at hf ⊢
  exact hf

end OMA.P_mo_234550

theorem OMA.solution : type_of% @OMA.S_mo_234550.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro QCat MCat HQ G CW ι Hι
    let Q := OMA.P_mo_234550.saftRightAdjoint HQ G CW ι Hι
    let adj := OMA.P_mo_234550.saftAdjunction HQ G CW ι Hι
    refine ⟨Q, adj, ?_, ?_⟩
    · intro Q' adj'
      exact ⟨OMA.P_mo_234550.rightAdjointUnique adj adj'⟩
    · intro hff
      exact OMA.P_mo_234550.adjUnitIsoOfFullFaithful adj hff
  · intro Q₁ M₁ Q₂ M₂ ι₁ ι₂ Q₁R Q₂R adjι₁ adjι₂ fPull fPush adjf fPullQC α
    refine ⟨?_, ?_⟩
    · intro fPushQC adjQC
      have adjL := OMA.P_mo_234550.adjComp adjι₁ adjf
      have adjR := OMA.P_mo_234550.adjCongrLeft α (OMA.P_mo_234550.adjComp adjQC adjι₂)
      exact ⟨OMA.P_mo_234550.rightAdjointUnique adjL adjR⟩
    · intro E hE
      have adjE := OMA.P_mo_234550.catEquivAdjunction E
      rw [hE] at adjE
      have adjL := OMA.P_mo_234550.adjComp adjι₁ adjf
      have adjR := OMA.P_mo_234550.adjCongrLeft α (OMA.P_mo_234550.adjComp adjE adjι₂)
      have hiso₁ : NatIso (compFunctor Q₁R fPush) (compFunctor E.bwd Q₂R) :=
        OMA.P_mo_234550.rightAdjointUnique adjL adjR
      have hiso₂ : NatIso (compFunctor E.fwd (compFunctor Q₁R fPush))
          (compFunctor E.fwd (compFunctor E.bwd Q₂R)) :=
        OMA.P_mo_234550.natIsoWhiskerLeft E.fwd hiso₁
      have hiso₃ : NatIso (compFunctor E.fwd (compFunctor E.bwd Q₂R))
          (compFunctor (compFunctor E.fwd E.bwd) Q₂R) :=
        OMA.P_mo_234550.natIsoCompAssoc E.fwd E.bwd Q₂R
      have hiso₄ : NatIso (compFunctor (compFunctor E.fwd E.bwd) Q₂R)
          (compFunctor (idFunctor Q₂) Q₂R) :=
        OMA.P_mo_234550.natIsoWhiskerRight E.counitIso Q₂R
      have hiso₅ : NatIso (compFunctor (idFunctor Q₂) Q₂R) Q₂R :=
        OMA.P_mo_234550.natIsoIdComp Q₂R
      exact ⟨OMA.P_mo_234550.natIsoSymm
        (OMA.P_mo_234550.natIsoTrans hiso₂
          (OMA.P_mo_234550.natIsoTrans hiso₃
            (OMA.P_mo_234550.natIsoTrans hiso₄ hiso₅)))⟩
  · intro C S F O
    let Sχ : GrothSite F.total :=
      { IsCover := fun {X} 𝒰 => InheritedCover S F 𝒰
        id_cover := fun X => by
          refine ⟨fun _ => OMA.P_mo_234550.isCartesian_id F X, ?_⟩
          have heq : (⟨PUnit, fun _ => F.proj.mapObj X,
              fun _ => F.proj.mapHom (F.total.id X)⟩ : CoverFam C (F.proj.mapObj X)) =
              ⟨PUnit, fun _ => F.proj.mapObj X, fun _ => C.id (F.proj.mapObj X)⟩ := by
            congr 1
            funext _
            exact F.proj.map_id X
          rw [heq]
          exact S.id_cover (F.proj.mapObj X)
        pb_cover := fun {X Y} φ 𝒰 h𝒰 => by
          rcases h𝒰 with ⟨hcart, hcov⟩
          obtain ⟨𝒱C, h𝒱C, hpb⟩ := S.pb_cover (F.proj.mapHom φ)
            ⟨𝒰.Idx, fun i => F.proj.mapObj (𝒰.dom i), fun i => F.proj.mapHom (𝒰.mor i)⟩ hcov
          let lift (j : 𝒱C.Idx) := F.cartLift Y (𝒱C.mor j)
          let 𝒱 : CoverFam F.total Y :=
            ⟨𝒱C.Idx, fun j => (lift j).1, fun j => (lift j).2.1⟩
          refine ⟨𝒱, ⟨fun j => (lift j).2.2.2.1, ?_⟩, ?_⟩
          · have hfam : (⟨𝒱.Idx, fun j => F.proj.mapObj (𝒱.dom j),
                fun j => F.proj.mapHom (𝒱.mor j)⟩ : CoverFam C (F.proj.mapObj Y)) = 𝒱C := by
              apply OMA.P_mo_234550.coverFam_eq
              · intro j
                exact (lift j).2.2.1
              · intro j
                exact OMA.P_mo_234550.cast_id_comp_heq (lift j).2.2.1
                  (F.proj.mapHom (lift j).2.1) (𝒱C.mor j) (lift j).2.2.2.2
            rw [hfam]
            exact h𝒱C
          · intro j
            obtain ⟨i, g, hcomm⟩ := hpb j
            let g' : C.Hom (F.proj.mapObj (𝒱.dom j)) (F.proj.mapObj (𝒰.dom i)) :=
              cast (congrArg (fun T => C.Hom T (F.proj.mapObj (𝒰.dom i)))
                (lift j).2.2.1.symm) g
            have hcomm' : C.comp (F.proj.mapHom (𝒰.mor i)) g' =
                F.proj.mapHom (F.total.comp φ (𝒱.mor j)) := by
              rw [F.proj.map_comp]
              exact (OMA.P_mo_234550.lift_pb_comm (lift j).2.2.1
                (F.proj.mapHom (lift j).2.1) (𝒱C.mor j) (lift j).2.2.2.2
                (F.proj.mapHom φ) (F.proj.mapHom (𝒰.mor i)) g hcomm).symm
            obtain ⟨u, _, hu2, _⟩ := hcart i (F.total.comp φ (𝒱.mor j)) g' hcomm'
            exact ⟨i, u, hu2.symm⟩
        trans_cover := fun {X} 𝒰 h𝒰 𝒱 h𝒱 => by
          rcases h𝒰 with ⟨hcart𝒰, hcov𝒰⟩
          refine ⟨?_, ?_⟩
          · intro p
            exact OMA.P_mo_234550.isCartesian_comp F (hcart𝒰 p.1) ((h𝒱 p.1).1 p.2)
          · have htrans := S.trans_cover
              ⟨𝒰.Idx, fun i => F.proj.mapObj (𝒰.dom i), fun i => F.proj.mapHom (𝒰.mor i)⟩
              hcov𝒰
              (fun i => ⟨(𝒱 i).Idx, fun j => F.proj.mapObj ((𝒱 i).dom j),
                fun j => F.proj.mapHom ((𝒱 i).mor j)⟩)
              (fun i => (h𝒱 i).2)
            have hfam : (⟨Σ i : 𝒰.Idx, (𝒱 i).Idx,
                fun p => F.proj.mapObj ((𝒱 p.1).dom p.2),
                fun p => F.proj.mapHom (F.total.comp (𝒰.mor p.1) ((𝒱 p.1).mor p.2))⟩ :
                CoverFam C (F.proj.mapObj X)) =
                ⟨Σ i : 𝒰.Idx, (𝒱 i).Idx,
                  fun p => F.proj.mapObj ((𝒱 p.1).dom p.2),
                  fun p => C.comp (F.proj.mapHom (𝒰.mor p.1))
                    (F.proj.mapHom ((𝒱 p.1).mor p.2))⟩ := by
              congr 1
              funext p
              exact F.proj.map_comp _ _
            rw [hfam]
            exact htrans }
    let Oχ : RingPresheaf F.total :=
      { ring := fun X => O.ring (F.proj.mapObj X)
        res := fun φ => O.res (F.proj.mapHom φ)
        res_id := fun X x => by rw [F.proj.map_id, O.res_id]
        res_comp := fun f g x => by rw [F.proj.map_comp, O.res_comp] }
    refine ⟨Sχ, Oχ, ?_, ?_, ?_, ?_⟩
    · intro X 𝒰
      exact Iff.rfl
    · intro X 𝒰 h𝒰
      exact h𝒰.2
    · intro X 𝒰 h𝒰
      let lift (i : 𝒰.Idx) := F.cartLift X (𝒰.mor i)
      let 𝒱 : CoverFam F.total X :=
        ⟨𝒰.Idx, fun i => (lift i).1, fun i => (lift i).2.1⟩
      refine ⟨𝒱, ⟨fun i => (lift i).2.2.2.1, ?_⟩, ?_⟩
      · have hfam : (⟨𝒱.Idx, fun i => F.proj.mapObj (𝒱.dom i),
            fun i => F.proj.mapHom (𝒱.mor i)⟩ : CoverFam C (F.proj.mapObj X)) = 𝒰 := by
          apply OMA.P_mo_234550.coverFam_eq
          · intro i
            exact (lift i).2.2.1
          · intro i
            exact OMA.P_mo_234550.cast_id_comp_heq (lift i).2.2.1
              (F.proj.mapHom (lift i).2.1) (𝒰.mor i) (lift i).2.2.2.2
        rw [hfam]
        exact h𝒰
      · intro i
        let g : C.Hom (F.proj.mapObj (𝒱.dom i)) (𝒰.dom i) :=
          cast (congrArg (fun T => C.Hom T (𝒰.dom i)) (lift i).2.2.1.symm) (C.id (𝒰.dom i))
        refine ⟨i, g, ?_⟩
        exact OMA.P_mo_234550.lift_cocont_eq (lift i).2.2.1
          (F.proj.mapHom (lift i).2.1) (𝒰.mor i) (lift i).2.2.2.2
    · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
