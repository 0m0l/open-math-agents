import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_354628

/-- A small category (with morphisms in `Type`). -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a category `C`. -/
def IsIso {C : Cat} {x y : C.Obj} (f : C.Hom x y) : Prop :=
  ∃ g : C.Hom y x, C.comp f g = C.id x ∧ C.comp g f = C.id y

/-- A functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z} (f : C.Hom x y) (g : C.Hom y z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Composition of functors `G ∘ F` (diagrammatic order: `F` then `G`). -/
def Functor.comp {C D E : Cat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun x => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- A natural isomorphism `F ≅ G` between functors `C → D`. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  hom : ∀ x, D.Hom (F.obj x) (G.obj x)
  inv : ∀ x, D.Hom (G.obj x) (F.obj x)
  hom_inv : ∀ x, D.comp (hom x) (inv x) = D.id (F.obj x)
  inv_hom : ∀ x, D.comp (inv x) (hom x) = D.id (G.obj x)
  naturality : ∀ {x y} (f : C.Hom x y),
    D.comp (F.map f) (hom y) = D.comp (hom x) (G.map f)

/-- An adjunction `L ⊣ R` specified by a natural bijection of hom-sets. -/
structure Adjunction {C D : Cat} (L : Functor C D) (R : Functor D C) where
  homEquiv : ∀ (x : C.Obj) (y : D.Obj), D.Hom (L.obj x) y ≃ C.Hom x (R.obj y)
  nat_left : ∀ {x' x : C.Obj} {y : D.Obj} (f : C.Hom x' x) (g : D.Hom (L.obj x) y),
    homEquiv x' y (D.comp (L.map f) g) = C.comp f (homEquiv x y g)
  nat_right : ∀ {x : C.Obj} {y y' : D.Obj} (g : D.Hom (L.obj x) y) (h : D.Hom y y'),
    homEquiv x y' (D.comp g h) = C.comp (homEquiv x y g) (R.map h)

/-- Unit of an adjunction `L ⊣ R`. -/
def Adjunction.unit {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (x : C.Obj) : C.Hom x (R.obj (L.obj x)) :=
  adj.homEquiv x (L.obj x) (D.id (L.obj x))

/-- Counit of an adjunction `L ⊣ R`. -/
def Adjunction.counit {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (y : D.Obj) : D.Hom (L.obj (R.obj y)) y :=
  (adj.homEquiv (R.obj y) y).symm (C.id (R.obj y))

/-- An adjunction `L ⊣ R` is an adjoint equivalence if every unit and counit is an isomorphism. -/
def IsAdjointEquiv {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) : Prop :=
  (∀ x, IsIso (adj.unit x)) ∧ (∀ y, IsIso (adj.counit y))

/-- Product category `C × C` (modeling sheaves/spaces over the fold cover `pt ⊔ pt`). -/
def ProdCat (C : Cat) : Cat where
  Obj := C.Obj × C.Obj
  Hom := fun x y => C.Hom x.1 y.1 × C.Hom x.2 y.2
  id := fun x => (C.id x.1, C.id x.2)
  comp := fun f g => (C.comp f.1 g.1, C.comp f.2 g.2)
  id_comp := fun f => Prod.ext (C.id_comp f.1) (C.id_comp f.2)
  comp_id := fun f => Prod.ext (C.comp_id f.1) (C.comp_id f.2)
  comp_assoc := fun f g h => Prod.ext (C.comp_assoc f.1 g.1 h.1) (C.comp_assoc f.2 g.2 h.2)

/-- Diagonal pullback functor `Δ : C → C × C` for the fold map `pt ⊔ pt → pt`. -/
def diagFunctor (C : Cat) : Functor C (ProdCat C) where
  obj := fun x => (x, x)
  map := fun f => (f, f)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Product of a functor `F : C → D` with itself: `F × F : C × C → D × D`. -/
def prodFunctor {C D : Cat} (F : Functor C D) : Functor (ProdCat C) (ProdCat D) where
  obj := fun x => (F.obj x.1, F.obj x.2)
  map := fun f => (F.map f.1, F.map f.2)
  map_id := fun x => Prod.ext (F.map_id x.1) (F.map_id x.2)
  map_comp := fun f g => Prod.ext (F.map_comp f.1 g.1) (F.map_comp f.2 g.2)

/-- A square of unstable/stable pullback–pushforward adjunctions and suspension–loop
    adjunctions over fixed categories `HX, HY, SX, SY`, equipped with a natural isomorphism
    `α : Σ^∞_Y ∘ f*_H ≅ f*_S ∘ Σ^∞_X`. -/
structure DirectImageSuspensionSquare (HX HY SX SY : Cat) where
  fPullH : Functor HX HY
  fPushH : Functor HY HX
  adjH : Adjunction fPullH fPushH
  fPullS : Functor SX SY
  fPushS : Functor SY SX
  adjS : Adjunction fPullS fPushS
  suspX : Functor HX SX
  loopX : Functor SX HX
  adjX : Adjunction suspX loopX
  suspY : Functor HY SY
  loopY : Functor SY HY
  adjY : Adjunction suspY loopY
  pullComm : NatIso (Functor.comp fPullH suspY) (Functor.comp suspX fPullS)

/-- The canonical Beck–Chevalley mate (exchange transformation)
    `β_E : Σ^∞_X (f_*^H E) → f_*^S (Σ^∞_Y E)` associated to `pullComm`. -/
def directImageMate {HX HY SX SY : Cat} (sq : DirectImageSuspensionSquare HX HY SX SY)
    (E : HY.Obj) :
    SX.Hom (sq.suspX.obj (sq.fPushH.obj E)) (sq.fPushS.obj (sq.suspY.obj E)) :=
  sq.adjS.homEquiv (sq.suspX.obj (sq.fPushH.obj E)) (sq.suspY.obj E)
    (SY.comp (sq.pullComm.inv (sq.fPushH.obj E)) (sq.suspY.map (sq.adjH.counit E)))

/-- Pointed sets (unstable pointed spaces model `H_•(pt)`). -/
structure PtdSet where
  ty : Type
  pt : ty

/-- Pointed maps between pointed sets. -/
abbrev PtdHom (A B : PtdSet) : Type :=
  { f : A.ty → B.ty // f A.pt = B.pt }

/-- The category of pointed sets. -/
def PtdSetCat : Cat where
  Obj := PtdSet
  Hom := PtdHom
  id := fun _ => ⟨fun a => a, rfl⟩
  comp := fun f g => ⟨fun a => g.val (f.val a), by dsimp only; rw [f.property, g.property]⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The terminal pointed set `1 = ({*}, *)`. -/
def PtdUnit : PtdSet := ⟨Unit, ()⟩

/-- The 0-sphere `S^0 = (Bool, false)`. -/
def PtdS0 : PtdSet := ⟨Bool, false⟩

/-- Direct image functor `f_*^H(A, B) = A × B` on pointed sets for `f : pt ⊔ pt → pt`. -/
def ptdProdFunctor : Functor (ProdCat PtdSetCat) PtdSetCat where
  obj := fun p => ⟨p.1.ty × p.2.ty, (p.1.pt, p.2.pt)⟩
  map := fun fg => ⟨fun ab => (fg.1.val ab.1, fg.2.val ab.2),
    Prod.ext fg.1.property fg.2.property⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Complete join-semilattices (additive/semiadditive stable shadow `SH(pt)` where finite
    products are biproducts). -/
structure CompleteSupLat where
  ty : Type
  le : ty → ty → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  sup : (ty → Prop) → ty
  le_sup : ∀ P x, P x → le x (sup P)
  sup_le : ∀ P u, (∀ x, P x → le x u) → le (sup P) u

/-- Bottom element of a complete join-semilattice. -/
def CompleteSupLat.bot (L : CompleteSupLat) : L.ty := L.sup (fun _ => False)

/-- Join-preserving morphisms of complete join-semilattices. -/
abbrev SupLatHom (L M : CompleteSupLat) : Type :=
  { f : L.ty → M.ty // ∀ P : L.ty → Prop, f (L.sup P) = M.sup (fun y => ∃ x, P x ∧ f x = y) }

/-- The category of complete join-semilattices. -/
def SupLatCat : Cat where
  Obj := CompleteSupLat
  Hom := SupLatHom
  id := fun L => ⟨fun x => x, fun P =>
    L.le_antisymm
      (L.sup_le P _ fun x hx => L.le_sup _ x ⟨x, hx, rfl⟩)
      (L.sup_le _ (L.sup P) fun _ ⟨x, hx, hEq⟩ => hEq ▸ L.le_sup P x hx)⟩
  comp := fun {L M N} f g => ⟨fun x => g.val (f.val x), fun P => by
    dsimp only; rw [f.property P, g.property]
    exact N.le_antisymm
      (N.sup_le _ _ fun z ⟨y, ⟨x, hx, hfx⟩, hgy⟩ =>
        N.le_sup _ z ⟨x, hx, hfx ▸ hgy⟩)
      (N.sup_le _ _ fun z ⟨x, hx, hgfx⟩ =>
        N.le_sup _ z ⟨f.val x, ⟨x, hx, rfl⟩, hgfx⟩)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Direct image functor `f_*^S(L, M) = L × M` (biproduct) on complete join-semilattices. -/
def supLatProdFunctor : Functor (ProdCat SupLatCat) SupLatCat where
  obj := fun p =>
    { ty := p.1.ty × p.2.ty
      le := fun a b => p.1.le a.1 b.1 ∧ p.2.le a.2 b.2
      le_refl := fun a => ⟨p.1.le_refl a.1, p.2.le_refl a.2⟩
      le_trans := fun h1 h2 => ⟨p.1.le_trans h1.1 h2.1, p.2.le_trans h1.2 h2.2⟩
      le_antisymm := fun h1 h2 => Prod.ext (p.1.le_antisymm h1.1 h2.1) (p.2.le_antisymm h1.2 h2.2)
      sup := fun P => (p.1.sup (fun x => ∃ y, P (x, y)), p.2.sup (fun y => ∃ x, P (x, y)))
      le_sup := fun P a ha => ⟨p.1.le_sup _ a.1 ⟨a.2, ha⟩, p.2.le_sup _ a.2 ⟨a.1, ha⟩⟩
      sup_le := fun P u hu =>
        ⟨p.1.sup_le _ u.1 fun x ⟨y, hxy⟩ => (hu (x, y) hxy).1,
         p.2.sup_le _ u.2 fun y ⟨x, hxy⟩ => (hu (x, y) hxy).2⟩ }
  map := fun {LM LM'} fg =>
    ⟨fun ab => (fg.1.val ab.1, fg.2.val ab.2), fun P => by
      apply Prod.ext
      · dsimp only
        rw [fg.1.property]
        exact LM'.1.le_antisymm
          (LM'.1.sup_le _ _ fun x' ⟨x, ⟨y, hP⟩, hx'⟩ =>
            LM'.1.le_sup _ x' ⟨fg.2.val y, ⟨(x, y), hP, Prod.ext hx' rfl⟩⟩)
          (LM'.1.sup_le _ _ fun x' ⟨_, ⟨⟨x, y⟩, hP, hEq⟩⟩ =>
            LM'.1.le_sup _ x' ⟨x, ⟨y, hP⟩, congrArg Prod.fst hEq⟩)
      · dsimp only
        rw [fg.2.property]
        exact LM'.2.le_antisymm
          (LM'.2.sup_le _ _ fun y' ⟨y, ⟨x, hP⟩, hy'⟩ =>
            LM'.2.le_sup _ y' ⟨fg.1.val x, ⟨(x, y), hP, Prod.ext rfl hy'⟩⟩)
          (LM'.2.sup_le _ _ fun y' ⟨_, ⟨⟨x, y⟩, hP, hEq⟩⟩ =>
            LM'.2.le_sup _ y' ⟨y, ⟨x, hP⟩, congrArg Prod.snd hEq⟩)⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Reduced powerset `Σ^∞(A)` = subsets of `A` containing the basepoint `A.pt`,
    forming the free complete join-semilattice on `A` (left adjoint to the forgetful functor). -/
def powPtdObj (A : PtdSet) : CompleteSupLat where
  ty := { S : A.ty → Prop // S A.pt }
  le := fun S T => ∀ a, S.val a → T.val a
  le_refl := fun _ _ h => h
  le_trans := fun h1 h2 a ha => h2 a (h1 a ha)
  le_antisymm := fun h1 h2 => Subtype.ext (funext fun a => propext ⟨h1 a, h2 a⟩)
  sup := fun P => ⟨fun a => a = A.pt ∨ ∃ S, P S ∧ S.val a, Or.inl rfl⟩
  le_sup := fun P S hS a ha => Or.inr ⟨S, hS, ha⟩
  sup_le := fun P U hU a ha => by
    rcases ha with rfl | ⟨S, hS, hSa⟩
    · exact U.property
    · exact hU S hS a hSa

/-- **Direct image and infinite suspension: canonical mate, equivalence criterion, and
    smooth finite étale counterexample (MO 354628).**

    1. *Canonical Mate Naturality*: For every square of adjunctions
       `(f*_H ⊣ f_*^H)`, `(f*_S ⊣ f_*^S)`, `(Σ^∞_X ⊣ Ω^∞_X)`, `(Σ^∞_Y ⊣ Ω^∞_Y)` with
       `α : Σ^∞_Y ∘ f*_H ≅ f*_S ∘ Σ^∞_X`, the Beck–Chevalley mate
       `β : Σ^∞_X ∘ f_*^H ⇒ f_*^S ∘ Σ^∞_Y` is a natural transformation.
    2. *Positive Criterion (Adjoint Equivalence)*: Whenever `f*_H ⊣ f_*^H` and
       `f*_S ⊣ f_*^S` are adjoint equivalences (e.g. `f` an isomorphism), every component
       `β_E` is an isomorphism in `SX`.
    3. *Concrete Smooth Finite Étale Model (`f : pt ⊔ pt → pt` on `PtdSet ⇄ CompleteSupLat`)*:
       There exists a `DirectImageSuspensionSquare` `sq` over
       `(PtdSetCat, ProdCat PtdSetCat, SupLatCat, ProdCat SupLatCat)` with
       `fPullH = Δ`, `fPushH = ptdProdFunctor`, `fPullS = Δ`, `fPushS = supLatProdFunctor`,
       such that:
       - (3a) *Positive witness*: for every pointed set `A`, the mate at `(A, 1)` IS an
         isomorphism (`IsIso (directImageMate sq (A, PtdUnit))`), since the cross-effect vanishes;
       - (3b) *Negative witness (smooth counterexample)*: at `(S^0, S^0)`, the mate
         `directImageMate sq (PtdS0, PtdS0)` is NOT an isomorphism (the cross-term
         `{(true, true)}` vs `{(true, false), (false, true)}` breaks injectivity). -/
theorem main :
    -- (1) Naturality of the canonical Beck–Chevalley mate β : Σ^∞_X ∘ f_*^H ⇒ f_*^S ∘ Σ^∞_Y
    (∀ {HX HY SX SY : Cat} (sq : DirectImageSuspensionSquare HX HY SX SY)
       {E E' : HY.Obj} (g : HY.Hom E E'),
      SX.comp (sq.suspX.map (sq.fPushH.map g)) (directImageMate sq E') =
      SX.comp (directImageMate sq E) (sq.fPushS.map (sq.suspY.map g))) ∧
    -- (2) Positive criterion: adjoint equivalences force β_E to be an isomorphism
    (∀ {HX HY SX SY : Cat} (sq : DirectImageSuspensionSquare HX HY SX SY),
      IsAdjointEquiv sq.adjH → IsAdjointEquiv sq.adjS →
      ∀ (E : HY.Obj), IsIso (directImageMate sq E)) ∧
    -- (3) Smooth finite étale model f : pt ⊔ pt → pt with both positive and negative witnesses
    (∃ sq : DirectImageSuspensionSquare PtdSetCat (ProdCat PtdSetCat) SupLatCat (ProdCat SupLatCat),
      sq.fPullH = diagFunctor PtdSetCat ∧
      sq.fPushH = ptdProdFunctor ∧
      sq.fPullS = diagFunctor SupLatCat ∧
      sq.fPushS = supLatProdFunctor ∧
      -- (3a) Positive witness: β_{(A, 1)} is an isomorphism for every pointed set A
      (∀ A : PtdSet, IsIso (directImageMate sq (A, PtdUnit))) ∧
      -- (3b) Negative witness: β_{(S^0, S^0)} is NOT an isomorphism
      (¬ IsIso (directImageMate sq (PtdS0, PtdS0)))) := by
  sorry

end OMA.S_mo_354628
