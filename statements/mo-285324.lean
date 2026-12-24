import Mathlib

/-!
# Do isomorphisms of finite type algebraic stacks over Spec ℤ spread out?

Source: https://mathoverflow.net/questions/285324

Formalizes MO 285324:
Let `X` and `Y` be finite type algebraic stacks over `Spec ℤ`. Assume that `X_ℚ` and `Y_ℚ` are
isomorphic over `Spec ℚ`. Does there necessarily exist a nonempty étale scheme `U` over `Spec ℤ`
(in particular, an étale open `U = Spec O_{K,S}` of `Spec ℤ`) such that `X_U` and `Y_U` are
isomorphic over `U`?

Conventions:
* Following the Stacks Project (Tags 0230, 044O, 04T5, 04YA), a smooth groupoid in schemes over a
  base scheme `S` consists of `S`-schemes `obj` (`U`) and `hom` (`R`) with smooth source and target
  morphisms `src, tgt : R ⟶ U` and a functorial groupoid structure on `T`-valued points. Every
  smooth groupoid in schemes presents an algebraic stack `[U / R]` over `S` whose fiber over an
  `S`-scheme `T` is the groupoid `Torsor G T` of fppf `(U, R)`-torsors over `T`.
* The algebraic stack `[U / R]` is of finite type over `S` (`IsFiniteType`) when `U ⟶ S` is
  quasi-compact and locally of finite type (`QuasiCompact` and `LocallyOfFiniteType`), without
  requiring quasi-separatedness or finite presentation of the diagonal.
* Two algebraic stacks presented by `X, Y` are isomorphic over `W : Over S` (`StacksIsomorphicOver`)
  when their fibered categories of fppf torsors over `Over W.left` are equivalent compatibly with
  pullback along morphisms of `W`-schemes.
* An étale open of `Spec ℤ` is a nonempty scheme `U` with an étale morphism `U ⟶ Spec ℤ`
  (`Nonempty U.left ∧ Etale U.hom`), which encompasses every `Spec O_{K,S}` for a number field `K`
  and finite set of primes `S` containing all ramified primes.
-/

namespace OMA.S_mo_285324

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

/-- The base scheme `Spec ℤ`. -/
abbrev specZ : Scheme.{0} :=
  Spec (CommRingCat.of ℤ)

/-- The generic point `Spec ℚ` viewed as a scheme over `Spec ℤ`. -/
def specQOverZ : Over specZ :=
  Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ)))

/-- View a `T`-scheme `V : Over T.left` as an `S`-scheme via `V.hom ≫ T.hom`. -/
def toOverBase {S : Scheme.{0}} (T : Over S) (V : Over T.left) : Over S :=
  Over.mk (V.hom ≫ T.hom)

/-- View a morphism of `T`-schemes as a morphism of `S`-schemes. -/
def toOverBaseMap {S : Scheme.{0}} (T : Over S) {V' V : Over T.left} (f : V' ⟶ V) :
    toOverBase T V' ⟶ toOverBase T V :=
  Over.homMk f.left
    ((Category.assoc f.left V.hom T.hom).symm.trans (congrArg (· ≫ T.hom) (Over.w f)))

/-- Canonical isomorphism `toOverBase T' V ≅ toOverBase T ((Over.map f.left).obj V)` for
`f : T' ⟶ T` in `Over S`. -/
def overMapBaseIso {S : Scheme.{0}} {T' T : Over S} (f : T' ⟶ T) (V : Over T'.left) :
    toOverBase T' V ≅ toOverBase T ((Over.map f.left).obj V) where
  hom := Over.homMk (𝟙 V.left)
    ((Category.id_comp _).trans
      ((Category.assoc V.hom f.left T.hom).trans (congrArg (V.hom ≫ ·) (Over.w f))))
  inv := Over.homMk (𝟙 V.left)
    ((Category.id_comp _).trans
      (((Category.assoc V.hom f.left T.hom).trans (congrArg (V.hom ≫ ·) (Over.w f))).symm))
  hom_inv_id := Over.OverMorphism.ext (Category.id_comp (𝟙 V.left))
  inv_hom_id := Over.OverMorphism.ext (Category.id_comp (𝟙 V.left))

/-- A smooth groupoid in schemes over a base scheme `S` (Stacks Project Tag 0230), presenting an
algebraic stack `[obj / hom]` over `S` (Tag 04T5). -/
structure SmoothGroupoidOver (S : Scheme.{0}) where
  /-- The scheme of objects (atlas) `U ⟶ S`. -/
  obj : Over S
  /-- The scheme of morphisms `R ⟶ S`. -/
  hom : Over S
  /-- The source morphism `s : R ⟶ U`. -/
  src : hom ⟶ obj
  /-- The target morphism `t : R ⟶ U`. -/
  tgt : hom ⟶ obj
  /-- The source morphism is smooth. -/
  smooth_src : Smooth src.left
  /-- The target morphism is smooth. -/
  smooth_tgt : Smooth tgt.left
  /-- The identity section `e : U ⟶ R`. -/
  idHom : obj ⟶ hom
  /-- The inversion morphism `i : R ⟶ R`. -/
  invHom : hom ⟶ hom
  /-- Functorial composition on `T`-valued points (`r₁ ∘ r₂` when `s(r₁) = t(r₂)`). -/
  comp : ∀ (T : Over S) (r₁ r₂ : T ⟶ hom), r₁ ≫ src = r₂ ≫ tgt → (T ⟶ hom)
  /-- `s ∘ e = id`. -/
  src_id : idHom ≫ src = 𝟙 obj
  /-- `t ∘ e = id`. -/
  tgt_id : idHom ≫ tgt = 𝟙 obj
  /-- `s ∘ i = t`. -/
  src_inv : invHom ≫ src = tgt
  /-- `t ∘ i = s`. -/
  tgt_inv : invHom ≫ tgt = src
  /-- `s(r₁ ∘ r₂) = s(r₂)`. -/
  src_comp : ∀ (T : Over S) (r₁ r₂ : T ⟶ hom) (h : r₁ ≫ src = r₂ ≫ tgt),
    comp T r₁ r₂ h ≫ src = r₂ ≫ src
  /-- `t(r₁ ∘ r₂) = t(r₁)`. -/
  tgt_comp : ∀ (T : Over S) (r₁ r₂ : T ⟶ hom) (h : r₁ ≫ src = r₂ ≫ tgt),
    comp T r₁ r₂ h ≫ tgt = r₁ ≫ tgt
  /-- Left identity law. -/
  comp_id_left : ∀ (T : Over S) (r : T ⟶ hom) (h : (r ≫ tgt ≫ idHom) ≫ src = r ≫ tgt),
    comp T (r ≫ tgt ≫ idHom) r h = r
  /-- Right identity law. -/
  comp_id_right : ∀ (T : Over S) (r : T ⟶ hom) (h : r ≫ src = (r ≫ src ≫ idHom) ≫ tgt),
    comp T r (r ≫ src ≫ idHom) h = r
  /-- Left inverse law. -/
  comp_inv_left : ∀ (T : Over S) (r : T ⟶ hom) (h : (r ≫ invHom) ≫ src = r ≫ tgt),
    comp T (r ≫ invHom) r h = r ≫ src ≫ idHom
  /-- Right inverse law. -/
  comp_inv_right : ∀ (T : Over S) (r : T ⟶ hom) (h : r ≫ src = (r ≫ invHom) ≫ tgt),
    comp T r (r ≫ invHom) h = r ≫ tgt ≫ idHom
  /-- Associativity of composition. -/
  comp_assoc : ∀ (T : Over S) (r₁ r₂ r₃ : T ⟶ hom)
    (h₁₂ : r₁ ≫ src = r₂ ≫ tgt) (h₂₃ : r₂ ≫ src = r₃ ≫ tgt)
    (hL : comp T r₁ r₂ h₁₂ ≫ src = r₃ ≫ tgt) (hR : r₁ ≫ src = comp T r₂ r₃ h₂₃ ≫ tgt),
    comp T (comp T r₁ r₂ h₁₂) r₃ hL = comp T r₁ (comp T r₂ r₃ h₂₃) hR
  /-- Naturality of composition with respect to pullback along `f : T' ⟶ T`. -/
  map_comp : ∀ ⦃T' T : Over S⦄ (f : T' ⟶ T) (r₁ r₂ : T ⟶ hom)
    (h : r₁ ≫ src = r₂ ≫ tgt) (h' : (f ≫ r₁) ≫ src = (f ≫ r₂) ≫ tgt),
    f ≫ comp T r₁ r₂ h = comp T' (f ≫ r₁) (f ≫ r₂) h'

/-- The algebraic stack presented by `G` is of finite type over `S` when its atlas `G.obj ⟶ S`
is quasi-compact and locally of finite type (Stacks Project Tag 04YA). -/
def SmoothGroupoidOver.IsFiniteType {S : Scheme.{0}} (G : SmoothGroupoidOver S) : Prop :=
  QuasiCompact G.obj.hom ∧ LocallyOfFiniteType G.obj.hom

/-- An fppf `G`-torsor (principal `(obj, hom)`-bundle) over an `S`-scheme `T` (Stacks Project
Tag 044O): an fppf sheaf on `Over T.left` with an anchor to `G.obj` and a locally nonempty,
simply transitive left action of `G.hom`. -/
structure Torsor {S : Scheme.{0}} (G : SmoothGroupoidOver S) (T : Over S) where
  /-- Underlying presheaf of sections on `Over T.left`. -/
  presheaf : (Over T.left)ᵒᵖ ⥤ Type 0
  /-- Fppf sheaf condition. -/
  isSheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over T.left) presheaf
  /-- Anchor map `P(V) → U(V)`. -/
  anchor : ∀ (V : Over T.left), presheaf.obj (op V) → (toOverBase T V ⟶ G.obj)
  /-- Naturality of the anchor map. -/
  anchor_map : ∀ ⦃V' V : Over T.left⦄ (f : V' ⟶ V) (p : presheaf.obj (op V)),
    anchor V' (presheaf.map f.op p) = toOverBaseMap T f ≫ anchor V p
  /-- Left action of `G.hom` along the anchor. -/
  act : ∀ (V : Over T.left) (r : toOverBase T V ⟶ G.hom) (p : presheaf.obj (op V)),
    r ≫ G.src = anchor V p → presheaf.obj (op V)
  /-- `anchor (r • p) = t(r)`. -/
  anchor_act : ∀ (V : Over T.left) (r : toOverBase T V ⟶ G.hom) (p : presheaf.obj (op V))
    (h : r ≫ G.src = anchor V p),
    anchor V (act V r p h) = r ≫ G.tgt
  /-- Identity action law. -/
  id_act : ∀ (V : Over T.left) (p : presheaf.obj (op V))
    (h : (anchor V p ≫ G.idHom) ≫ G.src = anchor V p),
    act V (anchor V p ≫ G.idHom) p h = p
  /-- Associativity of the action. -/
  comp_act : ∀ (V : Over T.left) (r₁ r₂ : toOverBase T V ⟶ G.hom) (p : presheaf.obj (op V))
    (h₂ : r₂ ≫ G.src = anchor V p)
    (h₁₂ : r₁ ≫ G.src = r₂ ≫ G.tgt)
    (h₁ : r₁ ≫ G.src = anchor V (act V r₂ p h₂))
    (hc : G.comp (toOverBase T V) r₁ r₂ h₁₂ ≫ G.src = anchor V p),
    act V (G.comp (toOverBase T V) r₁ r₂ h₁₂) p hc = act V r₁ (act V r₂ p h₂) h₁
  /-- Naturality of the action with respect to pullback. -/
  map_act : ∀ ⦃V' V : Over T.left⦄ (f : V' ⟶ V) (r : toOverBase T V ⟶ G.hom)
    (p : presheaf.obj (op V)) (h : r ≫ G.src = anchor V p)
    (h' : (toOverBaseMap T f ≫ r) ≫ G.src = anchor V' (presheaf.map f.op p)),
    presheaf.map f.op (act V r p h) =
      act V' (toOverBaseMap T f ≫ r) (presheaf.map f.op p) h'
  /-- Fppf-local existence of sections over every `V : Over T.left`. -/
  locally_nonempty : ∀ (V : Over T.left),
    ∃ R ∈ (Scheme.fppfTopology.over T.left) V,
      ∀ ⦃W : Over T.left⦄ (g : W ⟶ V), R g → Nonempty (presheaf.obj (op W))
  /-- Simple transitivity of the `G.hom`-action on sections. -/
  simply_transitive : ∀ (V : Over T.left) (p₁ p₂ : presheaf.obj (op V)),
    ∃! (r : toOverBase T V ⟶ G.hom), ∃ (h : r ≫ G.src = anchor V p₁), act V r p₁ h = p₂

/-- A morphism of fppf `G`-torsors over `T`. -/
structure TorsorHom {S : Scheme.{0}} {G : SmoothGroupoidOver S} {T : Over S}
    (P Q : Torsor G T) where
  /-- Underlying natural transformation of presheaves. -/
  nat : P.presheaf ⟶ Q.presheaf
  /-- Preservation of the anchor map. -/
  anchor_eq : ∀ (V : Over T.left) (p : P.presheaf.obj (op V)),
    Q.anchor V (nat.app (op V) p) = P.anchor V p
  /-- Equivariance with respect to the `G.hom`-action. -/
  act_eq : ∀ (V : Over T.left) (r : toOverBase T V ⟶ G.hom) (p : P.presheaf.obj (op V))
    (hP : r ≫ G.src = P.anchor V p) (hQ : r ≫ G.src = Q.anchor V (nat.app (op V) p)),
    nat.app (op V) (P.act V r p hP) = Q.act V r (nat.app (op V) p) hQ

/-- Identity morphism of a `G`-torsor. -/
def torsorHomId {S : Scheme.{0}} {G : SmoothGroupoidOver S} {T : Over S}
    (P : Torsor G T) : TorsorHom P P where
  nat := 𝟙 P.presheaf
  anchor_eq _ _ := rfl
  act_eq _ _ _ _ _ := rfl

/-- Composition of morphisms of `G`-torsors. -/
def torsorHomComp {S : Scheme.{0}} {G : SmoothGroupoidOver S} {T : Over S}
    {P Q R : Torsor G T} (α : TorsorHom P Q) (β : TorsorHom Q R) : TorsorHom P R where
  nat := α.nat ≫ β.nat
  anchor_eq V p := (β.anchor_eq V (α.nat.app (op V) p)).trans (α.anchor_eq V p)
  act_eq V r p hP hR :=
    (congrArg (β.nat.app (op V)) (α.act_eq V r p hP (hP.trans (α.anchor_eq V p).symm))).trans
      (β.act_eq V r (α.nat.app (op V) p) (hP.trans (α.anchor_eq V p).symm) hR)

/-- The fiber category of fppf `G`-torsors over `T`. -/
instance torsorCategory {S : Scheme.{0}} (G : SmoothGroupoidOver S) (T : Over S) :
    Category.{1} (Torsor G T) where
  Hom P Q := TorsorHom P Q
  id P := torsorHomId P
  comp α β := torsorHomComp α β
  id_comp {X Y} α :=
    (fun (x y : TorsorHom X Y) (h : x.nat = y.nat) =>
      match x, y, h with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl)
      (torsorHomComp (torsorHomId X) α) α (Category.id_comp α.nat)
  comp_id {X Y} α :=
    (fun (x y : TorsorHom X Y) (h : x.nat = y.nat) =>
      match x, y, h with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl)
      (torsorHomComp α (torsorHomId Y)) α (Category.comp_id α.nat)
  assoc {W _X _Y Z} α β γ :=
    (fun (x y : TorsorHom W Z) (h : x.nat = y.nat) =>
      match x, y, h with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl)
      (torsorHomComp (torsorHomComp α β) γ)
      (torsorHomComp α (torsorHomComp β γ))
      (Category.assoc α.nat β.nat γ.nat)

/-- Pullback of an fppf `G`-torsor along a morphism `f : T' ⟶ T` in `Over S`. -/
def torsorPullbackObj {S : Scheme.{0}} (G : SmoothGroupoidOver S)
    {T' T : Over S} (f : T' ⟶ T) (P : Torsor G T) : Torsor G T' where
  presheaf := (Over.map f.left).op ⋙ P.presheaf
  isSheaf :=
    ((Scheme.fppfTopology.overMapPullback (Type 0) f.left).obj ⟨P.presheaf, P.isSheaf⟩).property
  anchor V p := (overMapBaseIso f V).hom ≫ P.anchor ((Over.map f.left).obj V) p
  anchor_map V' _V g p :=
    (congrArg ((overMapBaseIso f V').hom ≫ ·)
      (P.anchor_map ((Over.map f.left).map g) p)).trans
      (Over.OverMorphism.ext
        ((Category.id_comp _).trans
          (congrArg (g.left ≫ ·) (Category.id_comp _).symm)))
  act V r p h :=
    P.act ((Over.map f.left).obj V) ((overMapBaseIso f V).inv ≫ r) p
      (Over.OverMorphism.ext
        ((Category.id_comp _).trans
          ((congrArg CommaMorphism.left h).trans (Category.id_comp _))))
  anchor_act V r p _h :=
    (congrArg ((overMapBaseIso f V).hom ≫ ·)
      (P.anchor_act ((Over.map f.left).obj V) ((overMapBaseIso f V).inv ≫ r) p _)).trans
      (Over.OverMorphism.ext
        ((Category.id_comp _).trans (congrArg (· ≫ G.tgt.left) (Category.id_comp _))))
  id_act V p _h :=
    let actCongr : ∀ {x y : toOverBase T ((Over.map f.left).obj V) ⟶ G.hom}
        (hx : x ≫ G.src = P.anchor ((Over.map f.left).obj V) p)
        (hy : y ≫ G.src = P.anchor ((Over.map f.left).obj V) p),
        x = y → P.act ((Over.map f.left).obj V) x p hx = P.act ((Over.map f.left).obj V) y p hy
      | _, _, _, _, rfl => rfl
    (actCongr _
      ((Category.assoc _ _ _).trans
        ((congrArg (P.anchor ((Over.map f.left).obj V) p ≫ ·) G.src_id).trans
          (Category.comp_id _)))
      (Over.OverMorphism.ext
        ((Category.id_comp _).trans
          (congrArg (· ≫ G.idHom.left) (Category.id_comp _))))).trans
      (P.id_act ((Over.map f.left).obj V) p _)
  comp_act V r₁ r₂ p h₂ h₁₂ _h₁ _hc :=
    let actCongr : ∀ {x y : toOverBase T ((Over.map f.left).obj V) ⟶ G.hom}
        (hx : x ≫ G.src = P.anchor ((Over.map f.left).obj V) p)
        (hy : y ≫ G.src = P.anchor ((Over.map f.left).obj V) p),
        x = y → P.act ((Over.map f.left).obj V) x p hx = P.act ((Over.map f.left).obj V) y p hy
      | _, _, _, _, rfl => rfl
    let h₁₂' : ((overMapBaseIso f V).inv ≫ r₁) ≫ G.src =
        ((overMapBaseIso f V).inv ≫ r₂) ≫ G.tgt :=
      (Category.assoc _ _ _).trans
        ((congrArg ((overMapBaseIso f V).inv ≫ ·) h₁₂).trans (Category.assoc _ _ _).symm)
    let h₂' : ((overMapBaseIso f V).inv ≫ r₂) ≫ G.src = P.anchor ((Over.map f.left).obj V) p :=
      Over.OverMorphism.ext
        ((Category.id_comp _).trans
          ((congrArg CommaMorphism.left h₂).trans (Category.id_comp _)))
    let hc' : G.comp (toOverBase T ((Over.map f.left).obj V))
        ((overMapBaseIso f V).inv ≫ r₁) ((overMapBaseIso f V).inv ≫ r₂) h₁₂' ≫ G.src =
        P.anchor ((Over.map f.left).obj V) p :=
      (G.src_comp _ _ _ h₁₂').trans h₂'
    let h₁' : ((overMapBaseIso f V).inv ≫ r₁) ≫ G.src =
        P.anchor ((Over.map f.left).obj V)
          (P.act ((Over.map f.left).obj V) ((overMapBaseIso f V).inv ≫ r₂) p h₂') :=
      h₁₂'.trans (P.anchor_act ((Over.map f.left).obj V) ((overMapBaseIso f V).inv ≫ r₂) p h₂').symm
    (actCongr _ hc' (G.map_comp (overMapBaseIso f V).inv r₁ r₂ h₁₂ h₁₂')).trans
      (P.comp_act ((Over.map f.left).obj V)
        ((overMapBaseIso f V).inv ≫ r₁) ((overMapBaseIso f V).inv ≫ r₂) p h₂' h₁₂' h₁' hc')
  map_act V' V g r p _h h' :=
    let p' := P.presheaf.map ((Over.map f.left).map g).op p
    let actCongr : ∀ {x y : toOverBase T ((Over.map f.left).obj V') ⟶ G.hom}
        (hx : x ≫ G.src = P.anchor ((Over.map f.left).obj V') p')
        (hy : y ≫ G.src = P.anchor ((Over.map f.left).obj V') p'),
        x = y → P.act ((Over.map f.left).obj V') x p' hx = P.act ((Over.map f.left).obj V') y p' hy
      | _, _, _, _, rfl => rfl
    let hreq : toOverBaseMap T ((Over.map f.left).map g) ≫ (overMapBaseIso f V).inv ≫ r =
        (overMapBaseIso f V').inv ≫ toOverBaseMap T' g ≫ r :=
      Over.OverMorphism.ext
        ((congrArg (g.left ≫ ·) (Category.id_comp r.left)).trans (Category.id_comp _).symm)
    let hy' : ((overMapBaseIso f V').inv ≫ toOverBaseMap T' g ≫ r) ≫ G.src =
        P.anchor ((Over.map f.left).obj V') p' :=
      Over.OverMorphism.ext
        ((Category.id_comp _).trans ((congrArg CommaMorphism.left h').trans (Category.id_comp _)))
    let hmid : (toOverBaseMap T ((Over.map f.left).map g) ≫ (overMapBaseIso f V).inv ≫ r) ≫ G.src =
        P.anchor ((Over.map f.left).obj V') p' :=
      (congrArg (· ≫ G.src) hreq).trans hy'
    (P.map_act ((Over.map f.left).map g) ((overMapBaseIso f V).inv ≫ r) p _ hmid).trans
      (actCongr hmid hy' hreq)
  locally_nonempty V :=
    Exists.elim (P.locally_nonempty ((Over.map f.left).obj V)) fun R hR =>
      ⟨(Sieve.overEquiv V).symm (Sieve.overEquiv ((Over.map f.left).obj V) R),
        Scheme.fppfTopology.overEquiv_symm_mem_over V _
          ((Scheme.fppfTopology.mem_over_iff R).mp hR.1),
        fun W g hg =>
          let eW : (Over.map f.left).obj W ⟶ Over.mk (g.left ≫ ((Over.map f.left).obj V).hom) :=
            Over.homMk (𝟙 W.left)
              ((Category.id_comp _).trans
                ((Category.assoc g.left V.hom f.left).symm.trans
                  (congrArg (· ≫ f.left) (Over.w g))))
          Nonempty.map (P.presheaf.map eW.op)
            (hR.2 (Over.homMk g.left rfl)
              ((Sieve.overEquiv_iff R g.left).mp ((Sieve.overEquiv_symm_iff _ g).mp hg)))⟩
  simply_transitive V p₁ p₂ :=
    Exists.elim (P.simply_transitive ((Over.map f.left).obj V) p₁ p₂) fun r₀ hr₀ =>
      let actCongr : ∀ {x y : toOverBase T ((Over.map f.left).obj V) ⟶ G.hom}
          (hx : x ≫ G.src = P.anchor ((Over.map f.left).obj V) p₁)
          (hy : y ≫ G.src = P.anchor ((Over.map f.left).obj V) p₁),
          x = y → P.act ((Over.map f.left).obj V) x p₁ hx = P.act ((Over.map f.left).obj V) y p₁ hy
        | _, _, _, _, rfl => rfl
      ⟨(overMapBaseIso f V).hom ≫ r₀,
        ⟨(Category.assoc _ _ _).trans (congrArg ((overMapBaseIso f V).hom ≫ ·) hr₀.1.choose),
          (actCongr _ hr₀.1.choose
            (Over.OverMorphism.ext
              ((Category.id_comp _).trans (Category.id_comp _)))).trans hr₀.1.choose_spec⟩,
        fun r ⟨_, hr_act⟩ =>
          have hinv : (overMapBaseIso f V).inv ≫ r = r₀ :=
            hr₀.2 ((overMapBaseIso f V).inv ≫ r) ⟨_, hr_act⟩
          Over.OverMorphism.ext
            ((Category.id_comp r.left).symm.trans
              ((Category.id_comp (𝟙 V.left ≫ r.left)).symm.trans
                (congrArg (𝟙 V.left ≫ ·) (congrArg CommaMorphism.left hinv))))⟩

/-- Pullback of a morphism of fppf `G`-torsors along `f : T' ⟶ T`. -/
def torsorPullbackMap {S : Scheme.{0}} (G : SmoothGroupoidOver S)
    {T' T : Over S} (f : T' ⟶ T) {P Q : Torsor G T} (α : TorsorHom P Q) :
    TorsorHom (torsorPullbackObj G f P) (torsorPullbackObj G f Q) where
  nat := Functor.whiskerLeft (Over.map f.left).op α.nat
  anchor_eq V p :=
    congrArg ((overMapBaseIso f V).hom ≫ ·) (α.anchor_eq ((Over.map f.left).obj V) p)
  act_eq V r p _hP _hQ :=
    α.act_eq ((Over.map f.left).obj V) ((overMapBaseIso f V).inv ≫ r) p _ _

/-- The pullback functor `Torsor G T ⥤ Torsor G T'` along a morphism `f : T' ⟶ T` in `Over S`. -/
def torsorPullback {S : Scheme.{0}} (G : SmoothGroupoidOver S)
    {T' T : Over S} (f : T' ⟶ T) : Torsor G T ⥤ Torsor G T' where
  obj P := torsorPullbackObj G f P
  map α := torsorPullbackMap G f α
  map_id P :=
    (fun (x y : TorsorHom (torsorPullbackObj G f P) (torsorPullbackObj G f P))
        (h : x.nat = y.nat) =>
      match x, y, h with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl)
      (torsorPullbackMap G f (torsorHomId P))
      (torsorHomId (torsorPullbackObj G f P))
      (Functor.whiskerLeft_id (Over.map f.left).op)
  map_comp {X _Y Z} α β :=
    (fun (x y : TorsorHom (torsorPullbackObj G f X) (torsorPullbackObj G f Z))
        (h : x.nat = y.nat) =>
      match x, y, h with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl)
      (torsorPullbackMap G f (torsorHomComp α β))
      (torsorHomComp (torsorPullbackMap G f α) (torsorPullbackMap G f β))
      (Functor.whiskerLeft_comp (Over.map f.left).op α.nat β.nat)

/-- Two algebraic stacks presented by smooth groupoids `X, Y` over `S` are isomorphic over
`W : Over S` when their fibered categories of fppf torsors over `Over W.left` are equivalent
compatibly with pullback along morphisms of `W`-schemes. -/
def StacksIsomorphicOver {S : Scheme.{0}} (W : Over S)
    (X Y : SmoothGroupoidOver S) : Prop :=
  ∃ (F : ∀ T : Over W.left, Torsor X (toOverBase W T) ⥤ Torsor Y (toOverBase W T)),
    (∀ T : Over W.left, (F T).IsEquivalence) ∧
    (∀ ⦃T' T : Over W.left⦄ (f : T' ⟶ T),
      Nonempty (F T ⋙ torsorPullback Y (toOverBaseMap W f) ≅
        torsorPullback X (toOverBaseMap W f) ⋙ F T'))

/-- MO 285324: If `X` and `Y` are finite type algebraic stacks over `Spec ℤ` whose base changes
to `Spec ℚ` are isomorphic over `Spec ℚ`, does there always exist a nonempty étale scheme `U`
over `Spec ℤ` over which `X` and `Y` become isomorphic? -/
theorem main :
    ∀ (X Y : SmoothGroupoidOver specZ),
      X.IsFiniteType → Y.IsFiniteType →
      StacksIsomorphicOver specQOverZ X Y →
      ∃ (U : Over specZ), Nonempty U.left ∧ Etale U.hom ∧ StacksIsomorphicOver U X Y := by
  sorry

end

end OMA.S_mo_285324
