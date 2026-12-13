import Mathlib.Logic.Basic

/-!
# Counit Functor Associated to a Bicartesian Fibration (`mo-415320`)

Given a bicartesian fibration `P : E -> S` over a base category `S`, every morphism
`psi : s' -> s` in `S` induces a contravariant pullback functor `G(psi) : E_s -> E_{s'}`
(via cartesian lifts) together with a left adjoint covariant pushforward functor
`F(psi) : E_{s'} -> E_s` (via cocartesian lifts), so `F(psi) -| G(psi)`.

For any object `s` of `S` and `x` in the fiber `E_s`:
1. Each morphism `psi : s' -> s` yields an adjunction `F(psi) -| G(psi)` between the
   fibers `E_{s'}` and `E_s`.
2. There exists a counit functor `coun(P, s, x) : S_{/s} -> E_s` sending
   `(psi : s' -> s) |-> F(psi)(G(psi)(x))`, equipped with a natural transformation
   `eps : coun(P, s, x) => const_x` whose component at `psi` is the adjunction counit
   `F(psi)(G(psi)(x)) -> x`, and any two such counit functors are naturally isomorphic
   over `const_x`.
3. Equivalence invariance and canonical uniqueness: for any bicartesian equivalence
   `E : P ~= Q` over `S`, the induced fiber functor `E_s : E_s(P) -> E_s(Q)` is an
   equivalence of categories, and there is a canonical natural isomorphism
   `Phi : E_s o coun(P, s, x) ~= coun(Q, s, E_s(x))` commuting with the counit
   natural transformations, unique among natural transformations compatible with the
   canonical cartesian/cocartesian comparison lifts.
-/

namespace OMA.S_mo_415320

/-! ### Categories, Functors, Natural Isomorphisms, Equivalences, and Adjunctions -/

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure Fun (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- The identity functor on `C`. -/
def Fun.id (C : Cat) : Fun C C where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors `G o F`. -/
def Fun.comp {C D E : Cat} (G : Fun D E) (F : Fun C D) : Fun C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  map_id x := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- The constant functor `C -> D` at `d`. -/
def Fun.const (C D : Cat) (d : D.Obj) : Fun C D where
  obj _ := d
  map _ := D.id d
  map_id _ := rfl
  map_comp _ _ := (D.id_comp (D.id d)).symm

/-- A natural transformation between functors `F, G : C -> D`. -/
structure NatTrans {C D : Cat} (F G : Fun C D) where
  app : ∀ x, D.Hom (F.obj x) (G.obj x)
  naturality : ∀ {x y} (f : C.Hom x y),
    D.comp (G.map f) (app x) = D.comp (app y) (F.map f)

/-- A natural isomorphism between functors `F, G : C -> D`. -/
structure NatIso {C D : Cat} (F G : Fun C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ x, D.comp (hom.app x) (inv.app x) = D.id (G.obj x)
  inv_hom : ∀ x, D.comp (inv.app x) (hom.app x) = D.id (F.obj x)

/-- An equivalence of small categories. -/
structure CatEquiv (C D : Cat) where
  toFun : Fun C D
  invFun : Fun D C
  unitIso : NatIso (Fun.id C) (Fun.comp invFun toFun)
  counitIso : NatIso (Fun.comp toFun invFun) (Fun.id D)

/-- An adjunction `L -| R` given by unit, counit, and the triangle identities. -/
structure Adjunction {C D : Cat} (L : Fun C D) (R : Fun D C) where
  unit : NatTrans (Fun.id C) (Fun.comp R L)
  counit : NatTrans (Fun.comp L R) (Fun.id D)
  left_triangle : ∀ c, D.comp (counit.app (L.obj c)) (L.map (unit.app c)) = D.id (L.obj c)
  right_triangle : ∀ d, C.comp (R.map (counit.app d)) (unit.app (R.obj d)) = C.id (R.obj d)

/-! ### Slice Categories `S_{/s}` -/

/-- An object of the slice category `S_{/s}`: a morphism `dom -> s` in `S`. -/
structure SliceObj (S : Cat) (s : S.Obj) where
  dom : S.Obj
  hom : S.Hom dom s

/-- A morphism in the slice category `S_{/s}`. -/
structure SliceHom {S : Cat} {s : S.Obj} (a b : SliceObj S s) where
  mor : S.Hom a.dom b.dom
  comm : S.comp b.hom mor = a.hom

/-- The slice category `S_{/s}` over an object `s` of `S`. -/
def sliceCat (S : Cat) (s : S.Obj) : Cat where
  Obj := SliceObj S s
  Hom a b := SliceHom a b
  id a := ⟨S.id a.dom, S.comp_id a.hom⟩
  comp g f := ⟨S.comp g.mor f.mor, by rw [← S.comp_assoc, g.comm, f.comm]⟩
  id_comp f := by cases f; dsimp only; congr 1; exact S.id_comp _
  comp_id f := by cases f; dsimp only; congr 1; exact S.comp_id _
  comp_assoc h g f := by
    cases h; cases g; cases f; dsimp only; congr 1; exact S.comp_assoc _ _ _

/-! ### Fibers, Cartesian/Cocartesian Lifts, and Bicartesian Fibrations -/

/-- Dependent equality of morphisms in `S` along endpoint equalities `ha` and `hb`. -/
def OverEq {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : S.Hom a₁ b₁) (g : S.Hom a₂ b₂) : Prop :=
  Eq.ndrec (motive := fun t => S.Hom a₂ t)
    (Eq.ndrec (motive := fun t => S.Hom t b₁) f ha) hb = g

/-- An object of the fiber `E_s` of `p : E -> S` over `s`. -/
structure FiberObj {E S : Cat} (p : Fun E S) (s : S.Obj) where
  ob : E.Obj
  over : p.obj ob = s

/-- A vertical morphism in the fiber `E_s` (lying over `id_s`). -/
structure FiberHom {E S : Cat} (p : Fun E S) {s : S.Obj} (x y : FiberObj p s) where
  mor : E.Hom x.ob y.ob
  over : OverEq x.over y.over (p.map mor) (S.id s)

/-- The fiber category `E_s` of a functor `p : E -> S` over `s`. -/
def fiberCat {E S : Cat} (p : Fun E S) (s : S.Obj) : Cat where
  Obj := FiberObj p s
  Hom x y := FiberHom p x y
  id x :=
    ⟨E.id x.ob, by
      rw [p.map_id]
      cases x with
      | mk ob h => cases h; rfl⟩
  comp {x y z} g f :=
    ⟨E.comp g.mor f.mor, by
      have aux : ∀ {a b c : S.Obj} (ha : a = s) (hb : b = s) (hc : c = s)
          (gm : S.Hom b c) (fm : S.Hom a b),
          OverEq hb hc gm (S.id s) → OverEq ha hb fm (S.id s) →
          OverEq ha hc (S.comp gm fm) (S.id s) := by
        intro a b c ha hb hc gm fm hg hf
        cases ha; cases hb; cases hc
        dsimp only [OverEq] at hg hf ⊢
        rw [hg, hf, S.id_comp]
      rw [p.map_comp]
      exact aux x.over y.over z.over (p.map g.mor) (p.map f.mor) g.over f.over⟩
  id_comp f := by cases f; dsimp only; congr 1; exact E.id_comp _
  comp_id f := by cases f; dsimp only; congr 1; exact E.comp_id _
  comp_assoc h g f := by
    cases h; cases g; cases f; dsimp only; congr 1; exact E.comp_assoc _ _ _

/-- Constructive universal property of a `p`-cartesian morphism `c : x -> y`. -/
structure CartesianData {E S : Cat} (p : Fun E S) {x y : E.Obj} (c : E.Hom x y) where
  factor : ∀ {z : E.Obj} (u : E.Hom z y) (g : S.Hom (p.obj z) (p.obj x)),
    S.comp (p.map c) g = p.map u → E.Hom z x
  factor_comp : ∀ {z : E.Obj} (u : E.Hom z y) (g : S.Hom (p.obj z) (p.obj x))
    (h : S.comp (p.map c) g = p.map u), E.comp c (factor u g h) = u
  factor_over : ∀ {z : E.Obj} (u : E.Hom z y) (g : S.Hom (p.obj z) (p.obj x))
    (h : S.comp (p.map c) g = p.map u), p.map (factor u g h) = g
  factor_uniq : ∀ {z : E.Obj} (u : E.Hom z y) (g : S.Hom (p.obj z) (p.obj x))
    (v₁ v₂ : E.Hom z x),
    E.comp c v₁ = u → p.map v₁ = g → E.comp c v₂ = u → p.map v₂ = g → v₁ = v₂

/-- Constructive universal property of a `p`-cocartesian morphism `k : x -> y`. -/
structure CocartesianData {E S : Cat} (p : Fun E S) {x y : E.Obj} (k : E.Hom x y) where
  factor : ∀ {z : E.Obj} (u : E.Hom x z) (g : S.Hom (p.obj y) (p.obj z)),
    S.comp g (p.map k) = p.map u → E.Hom y z
  factor_comp : ∀ {z : E.Obj} (u : E.Hom x z) (g : S.Hom (p.obj y) (p.obj z))
    (h : S.comp g (p.map k) = p.map u), E.comp (factor u g h) k = u
  factor_over : ∀ {z : E.Obj} (u : E.Hom x z) (g : S.Hom (p.obj y) (p.obj z))
    (h : S.comp g (p.map k) = p.map u), p.map (factor u g h) = g
  factor_uniq : ∀ {z : E.Obj} (u : E.Hom x z) (g : S.Hom (p.obj y) (p.obj z))
    (v₁ v₂ : E.Hom y z),
    E.comp v₁ k = u → p.map v₁ = g → E.comp v₂ k = u → p.map v₂ = g → v₁ = v₂

/-- A bicartesian fibration `proj : total -> S` equipped with cartesian (pullback)
    and cocartesian (pushforward) lifts. -/
structure BicartFib (S : Cat) where
  total : Cat
  proj : Fun total S
  pbObj : ∀ {a b : S.Obj}, S.Hom a b → FiberObj proj b → FiberObj proj a
  pbMor : ∀ {a b : S.Obj} (f : S.Hom a b) (y : FiberObj proj b),
    total.Hom (pbObj f y).ob y.ob
  pbOver : ∀ {a b : S.Obj} (f : S.Hom a b) (y : FiberObj proj b),
    OverEq (pbObj f y).over y.over (proj.map (pbMor f y)) f
  pbCart : ∀ {a b : S.Obj} (f : S.Hom a b) (y : FiberObj proj b),
    CartesianData proj (pbMor f y)
  pfObj : ∀ {a b : S.Obj}, S.Hom a b → FiberObj proj a → FiberObj proj b
  pfMor : ∀ {a b : S.Obj} (f : S.Hom a b) (x : FiberObj proj a),
    total.Hom x.ob (pfObj f x).ob
  pfOver : ∀ {a b : S.Obj} (f : S.Hom a b) (x : FiberObj proj a),
    OverEq x.over (pfObj f x).over (proj.map (pfMor f x)) f
  pfCocart : ∀ {a b : S.Obj} (f : S.Hom a b) (x : FiberObj proj a),
    CocartesianData proj (pfMor f x)

/-- A morphism of bicartesian fibrations over `S` preserving cartesian and cocartesian lifts. -/
structure BicartMor {S : Cat} (P Q : BicartFib S) where
  toFun : Fun P.total Q.total
  comm_obj : ∀ x, Q.proj.obj (toFun.obj x) = P.proj.obj x
  comm_map : ∀ {x y} (u : P.total.Hom x y),
    OverEq (comm_obj x) (comm_obj y) (Q.proj.map (toFun.map u)) (P.proj.map u)
  preserves_cart : ∀ {x y} (c : P.total.Hom x y),
    CartesianData P.proj c → CartesianData Q.proj (toFun.map c)
  preserves_cocart : ∀ {x y} (k : P.total.Hom x y),
    CocartesianData P.proj k → CocartesianData Q.proj (toFun.map k)

/-- The induced fiber functor `E_s(P) -> E_s(Q)` of a morphism of bicartesian fibrations. -/
def fiberFun {S : Cat} {P Q : BicartFib S} (H : BicartMor P Q) (s : S.Obj) :
    Fun (fiberCat P.proj s) (fiberCat Q.proj s) where
  obj x := ⟨H.toFun.obj x.ob, Eq.trans (H.comm_obj x.ob) x.over⟩
  map {x y} u :=
    ⟨H.toFun.map u.mor, by
      have aux : ∀ {a₁ a₂ b₁ b₂ : S.Obj} (ha1 : a₁ = a₂) (hb1 : b₁ = b₂)
          (ha2 : a₂ = s) (hb2 : b₂ = s) (f₁ : S.Hom a₁ b₁) (f₂ : S.Hom a₂ b₂),
          OverEq ha1 hb1 f₁ f₂ → OverEq ha2 hb2 f₂ (S.id s) →
          OverEq (Eq.trans ha1 ha2) (Eq.trans hb1 hb2) f₁ (S.id s) := by
        intro a₁ a₂ b₁ b₂ ha1 hb1 ha2 hb2 f₁ f₂ h1 h2
        cases ha1; cases hb1; cases ha2; cases hb2
        dsimp only [OverEq] at h1 h2 ⊢
        rw [h1, h2]
      exact aux (H.comm_obj x.ob) (H.comm_obj y.ob) x.over y.over
        (Q.proj.map (H.toFun.map u.mor)) (P.proj.map u.mor) (H.comm_map u.mor) u.over⟩
  map_id x := by
    show FiberHom.mk _ _ = FiberHom.mk _ _
    congr 1; exact H.toFun.map_id x.ob
  map_comp g f := by
    show FiberHom.mk _ _ = FiberHom.mk _ _
    congr 1; exact H.toFun.map_comp g.mor f.mor

/-- An equivalence of bicartesian fibrations over `S` via vertical unit and counit isomorphisms. -/
structure BicartEquiv {S : Cat} (P Q : BicartFib S) where
  toMor : BicartMor P Q
  invMor : BicartMor Q P
  unitIso : NatIso (Fun.id P.total) (Fun.comp invMor.toFun toMor.toFun)
  counitIso : NatIso (Fun.comp toMor.toFun invMor.toFun) (Fun.id Q.total)
  unit_over : ∀ x,
    OverEq rfl (Eq.trans (invMor.comm_obj (toMor.toFun.obj x)) (toMor.comm_obj x))
      (P.proj.map (unitIso.hom.app x)) (S.id (P.proj.obj x))
  counit_over : ∀ y,
    OverEq (Eq.trans (toMor.comm_obj (invMor.toFun.obj y)) (invMor.comm_obj y)) rfl
      (Q.proj.map (counitIso.hom.app y)) (S.id (Q.proj.obj y))

/-- Universal characterization of the counit functor `(coun, eps)` for `(P, s, x)`:
    - on objects, `coun(psi : s' -> s) = F(psi)(G(psi)(x))`;
    - `eps_psi : F(psi)(G(psi)(x)) -> x` factors the cartesian lift through the cocartesian lift;
    - on morphisms `alpha : psi_1 -> psi_2` in `S_{/s}`, `coun(alpha)` is uniquely determined by
      compatibility with the cartesian transition `u` between `G(psi_1)(x)` and `G(psi_2)(x)`. -/
def IsCounitFunctor {S : Cat} (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s)
    (coun : Fun (sliceCat S s) (fiberCat P.proj s))
    (eps : NatTrans coun (Fun.const (sliceCat S s) (fiberCat P.proj s) x)) : Prop :=
  ∃ hobj : ∀ a : SliceObj S s, coun.obj a = P.pfObj a.hom (P.pbObj a.hom x),
    (∀ a : SliceObj S s,
      P.total.comp (eps.app a).mor
        (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
          (P.pfMor a.hom (P.pbObj a.hom x)) (hobj a).symm) =
      P.pbMor a.hom x) ∧
    (∀ {a b : SliceObj S s} (α : SliceHom a b)
      (u : P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob),
      P.total.comp (P.pbMor b.hom x) u = P.pbMor a.hom x →
      OverEq (P.pbObj a.hom x).over (P.pbObj b.hom x).over (P.proj.map u) α.mor →
      P.total.comp (coun.map α).mor
        (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
          (P.pfMor a.hom (P.pbObj a.hom x)) (hobj a).symm) =
      P.total.comp
        (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj b.hom x).ob w.ob)
          (P.pfMor b.hom (P.pbObj b.hom x)) (hobj b).symm)
        u)

/-- Main theorem (`mo-415320`):
    1. Every bicartesian fibration `P` over `S` yields an adjunction `F(psi) -| G(psi)`
       between fibers for every morphism `psi : s' -> s`.
    2. For every `s` in `S` and `x` in `E_s`, the counit functor
       `coun(P, s, x) : S_{/s} -> E_s` sending `psi |-> F(psi)(G(psi)(x))` exists together
       with its natural counit `eps : coun => const_x`, and any two such counit functors
       are naturally isomorphic over `const_x`.
    3. For any bicartesian equivalence `E : P ~= Q` over `S`, the induced fiber functor
       `E_s : E_s(P) -> E_s(Q)` is an equivalence of categories, and there is a canonical
       natural isomorphism `Phi : E_s o coun(P, s, x) ~= coun(Q, s, E_s(x))` commuting
       with the counit natural transformations and unique among all natural transformations
       compatible with the canonical cartesian/cocartesian comparison lifts. -/
theorem main :
    (∀ (S : Cat) (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s),
      ∃ (F : Fun (fiberCat P.proj s') (fiberCat P.proj s))
        (G : Fun (fiberCat P.proj s) (fiberCat P.proj s')),
        (∀ y, F.obj y = P.pfObj ψ y) ∧
        (∀ x, G.obj x = P.pbObj ψ x) ∧
        Nonempty (Adjunction F G)) ∧
    (∀ (S : Cat) (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s),
      (∃ (coun : Fun (sliceCat S s) (fiberCat P.proj s))
         (eps : NatTrans coun (Fun.const (sliceCat S s) (fiberCat P.proj s) x)),
         IsCounitFunctor P s x coun eps) ∧
      (∀ coun₁ eps₁ coun₂ eps₂,
        IsCounitFunctor P s x coun₁ eps₁ →
        IsCounitFunctor P s x coun₂ eps₂ →
        ∃ Φ : NatIso coun₁ coun₂,
          ∀ a, (fiberCat P.proj s).comp (eps₂.app a) (Φ.hom.app a) = eps₁.app a)) ∧
    (∀ (S : Cat) (P Q : BicartFib S) (E : BicartEquiv P Q)
        (s : S.Obj) (x : FiberObj P.proj s)
        (counP : Fun (sliceCat S s) (fiberCat P.proj s))
        (epsP : NatTrans counP (Fun.const (sliceCat S s) (fiberCat P.proj s) x))
        (counQ : Fun (sliceCat S s) (fiberCat Q.proj s))
        (epsQ : NatTrans counQ
          (Fun.const (sliceCat S s) (fiberCat Q.proj s) ((fiberFun E.toMor s).obj x))),
      IsCounitFunctor P s x counP epsP →
      IsCounitFunctor Q s ((fiberFun E.toMor s).obj x) counQ epsQ →
      (∃ eqv : CatEquiv (fiberCat P.proj s) (fiberCat Q.proj s),
        eqv.toFun = fiberFun E.toMor s) ∧
      (∃ Φ : NatIso (Fun.comp (fiberFun E.toMor s) counP) counQ,
        (∀ a : SliceObj S s,
          (fiberCat Q.proj s).comp (epsQ.app a) (Φ.hom.app a) =
            (fiberFun E.toMor s).map (epsP.app a)) ∧
        (∀ (Ψ : NatTrans (Fun.comp (fiberFun E.toMor s) counP) counQ),
          (∀ (a : SliceObj S s)
            (hP : counP.obj a = P.pfObj a.hom (P.pbObj a.hom x))
            (hQ : counQ.obj a = Q.pfObj a.hom (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)))
            (θ : Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob)
              (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).ob),
            Q.total.comp (Q.pbMor a.hom ((fiberFun E.toMor s).obj x)) θ =
              E.toMor.toFun.map (P.pbMor a.hom x) →
            OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over)
              (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
              (Q.proj.map θ) (S.id a.dom) →
            Q.total.comp (Ψ.app a).mor
              (Eq.ndrec
                (motive := fun w =>
                  Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob)
                    ((fiberFun E.toMor s).obj w).ob)
                (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) hP.symm) =
            Q.total.comp
              (Eq.ndrec
                (motive := fun w =>
                  Q.total.Hom (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).ob w.ob)
                (Q.pfMor a.hom (Q.pbObj a.hom ((fiberFun E.toMor s).obj x))) hQ.symm)
              θ) →
          ∀ a, Ψ.app a = Φ.hom.app a))) := by
  sorry

end OMA.S_mo_415320
