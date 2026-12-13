import OMAStatements.S_mo_415320
import Mathlib
-- Credit: @pankajarm
namespace OMA.X224w8E

open OMA.S_mo_415320

def eqH (S : Cat) {a b : S.Obj} (h : a = b) : S.Hom a b := h ▸ S.id a

theorem eqH_self (S : Cat) {a : S.Obj} (h : a = a) : eqH S h = S.id a := rfl

theorem eqH_comp (S : Cat) {a b c : S.Obj} (h1 : a = b) (h2 : b = c) :
    S.comp (eqH S h2) (eqH S h1) = eqH S (h1.trans h2) := by
  cases h1; cases h2; exact S.id_comp _

theorem eqH_comp_assoc (S : Cat) {a b c d : S.Obj} (h1 : a = b) (h2 : b = c) (f : S.Hom d a) :
    S.comp (eqH S h2) (S.comp (eqH S h1) f) = S.comp (eqH S (h1.trans h2)) f := by
  rw [← S.comp_assoc, eqH_comp]

theorem overEq_iff (S : Cat) {a₁ a₂ b₁ b₂ : S.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : S.Hom a₁ b₁) (g : S.Hom a₂ b₂) :
    OverEq ha hb f g ↔ f = S.comp (eqH S hb.symm) (S.comp g (eqH S ha)) := by
  cases ha; cases hb
  show f = g ↔ f = S.comp (S.id _) (S.comp g (S.id _))
  rw [S.id_comp, S.comp_id]

section fib

variable {E S : Cat} {p : Fun E S} {s : S.Obj}

theorem FH_ext {x y : FiberObj p s} (f g : FiberHom p x y) (h : f.mor = g.mor) : f = g := by
  cases f; cases g; cases h; rfl

theorem FO_ext {x y : FiberObj p s} (h : x.ob = y.ob) : x = y := by
  cases x; cases y; cases h; rfl

theorem vert_iff (x y : FiberObj p s) (m : E.Hom x.ob y.ob) :
    OverEq x.over y.over (p.map m) (S.id s) ↔ p.map m = eqH S (x.over.trans y.over.symm) := by
  rw [overEq_iff, S.id_comp, eqH_comp]

def mkFH (x y : FiberObj p s) (m : E.Hom x.ob y.ob)
    (h : p.map m = eqH S (x.over.trans y.over.symm)) : FiberHom p x y :=
  ⟨m, (vert_iff x y m).mpr h⟩

theorem FH_vert {x y : FiberObj p s} (f : FiberHom p x y) :
    p.map f.mor = eqH S (x.over.trans y.over.symm) := (vert_iff x y f.mor).mp f.over

theorem cart_FH {a b : E.Obj} {cm : E.Hom a b} (c : CartesianData p cm) {x y : FiberObj p s}
    (hy : y.ob = a) (f g : FiberHom p x y)
    (h : E.comp cm (hy ▸ f.mor) = E.comp cm (hy ▸ g.mor)) : f = g := by
  obtain ⟨yo, yov⟩ := y
  simp only at hy
  subst hy
  apply FH_ext
  have hf := FH_vert f
  have hg := FH_vert g
  exact c.factor_uniq _ _ f.mor g.mor rfl rfl h.symm (hg.trans hf.symm)

theorem cocart_FH {a b : E.Obj} {k : E.Hom a b} (c : CocartesianData p k) {x y : FiberObj p s}
    (hx : x.ob = b) (f g : FiberHom p x y)
    (h : E.comp (hx ▸ f.mor) k = E.comp (hx ▸ g.mor) k) : f = g := by
  obtain ⟨xo, xov⟩ := x
  simp only at hx
  subst hx
  apply FH_ext
  have hf := FH_vert f
  have hg := FH_vert g
  exact c.factor_uniq _ _ f.mor g.mor rfl rfl h.symm (hg.trans hf.symm)

end fib

section bic

variable {S : Cat} (P : BicartFib S)

theorem pb_map {a b : S.Obj} (f : S.Hom a b) (y : FiberObj P.proj b) :
    P.proj.map (P.pbMor f y) =
      S.comp (eqH S y.over.symm) (S.comp f (eqH S (P.pbObj f y).over)) :=
  (overEq_iff _ _ _ _ _).mp (P.pbOver f y)

theorem pf_map {a b : S.Obj} (f : S.Hom a b) (x : FiberObj P.proj a) :
    P.proj.map (P.pfMor f x) =
      S.comp (eqH S (P.pfObj f x).over.symm) (S.comp f (eqH S x.over)) :=
  (overEq_iff _ _ _ _ _).mp (P.pfOver f x)

end bic


section fib0

variable {E S : Cat} {p : Fun E S} {s : S.Obj}

theorem cart_FH0 {b : E.Obj} {x y : FiberObj p s} {cm : E.Hom y.ob b} (c : CartesianData p cm)
    (f g : FiberHom p x y) (h : E.comp cm f.mor = E.comp cm g.mor) : f = g :=
  cart_FH c rfl f g h

theorem cocart_FH0 {a : E.Obj} {x y : FiberObj p s} {k : E.Hom a x.ob} (c : CocartesianData p k)
    (f g : FiberHom p x y) (h : E.comp f.mor k = E.comp g.mor k) : f = g :=
  cocart_FH c rfl f g h

end fib0

section part1

variable {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s)

def Gmap {x y : FiberObj P.proj s} (m : FiberHom P.proj x y) :
    FiberHom P.proj (P.pbObj ψ x) (P.pbObj ψ y) :=
  mkFH _ _ ((P.pbCart ψ y).factor (P.total.comp m.mor (P.pbMor ψ x))
    (eqH S ((P.pbObj ψ x).over.trans (P.pbObj ψ y).over.symm)) (by
      rw [P.proj.map_comp, pb_map, pb_map, FH_vert]
      simp only [S.comp_assoc, eqH_comp_assoc, eqH_comp]))
    ((P.pbCart ψ y).factor_over _ _ _)

theorem Gmap_spec {x y : FiberObj P.proj s} (m : FiberHom P.proj x y) :
    P.total.comp (P.pbMor ψ y) (Gmap P ψ m).mor = P.total.comp m.mor (P.pbMor ψ x) :=
  (P.pbCart ψ y).factor_comp _ _ _

def Fmap {y y' : FiberObj P.proj s'} (m : FiberHom P.proj y y') :
    FiberHom P.proj (P.pfObj ψ y) (P.pfObj ψ y') :=
  mkFH _ _ ((P.pfCocart ψ y).factor (P.total.comp (P.pfMor ψ y') m.mor)
    (eqH S ((P.pfObj ψ y).over.trans (P.pfObj ψ y').over.symm)) (by
      rw [P.proj.map_comp, pf_map, pf_map, FH_vert]
      simp only [S.comp_assoc, eqH_comp_assoc, eqH_comp]))
    ((P.pfCocart ψ y).factor_over _ _ _)

theorem Fmap_spec {y y' : FiberObj P.proj s'} (m : FiberHom P.proj y y') :
    P.total.comp (Fmap P ψ m).mor (P.pfMor ψ y) = P.total.comp (P.pfMor ψ y') m.mor :=
  (P.pfCocart ψ y).factor_comp _ _ _

def GF : Fun (fiberCat P.proj s) (fiberCat P.proj s') where
  obj := P.pbObj ψ
  map := Gmap P ψ
  map_id x := by
    apply cart_FH0 (P.pbCart ψ x)
    erw [Gmap_spec]
    show P.total.comp (P.total.id _) _ = P.total.comp _ (P.total.id _)
    erw [P.total.id_comp, P.total.comp_id]
  map_comp g f := by
    apply cart_FH0 (P.pbCart ψ _)
    have h1 := Gmap_spec P ψ g
    have h2 := Gmap_spec P ψ f
    have h3 := Gmap_spec P ψ ((fiberCat P.proj s).comp g f)
    refine h3.trans ?_
    show _ = P.total.comp _ (P.total.comp (Gmap P ψ g).mor (Gmap P ψ f).mor)
    rw [← P.total.comp_assoc _ (Gmap P ψ g).mor, h1, P.total.comp_assoc g.mor, h2]
    exact P.total.comp_assoc _ _ _

def FF : Fun (fiberCat P.proj s') (fiberCat P.proj s) where
  obj := P.pfObj ψ
  map := Fmap P ψ
  map_id x := by
    apply cocart_FH0 (P.pfCocart ψ x)
    erw [Fmap_spec]
    show P.total.comp _ (P.total.id _) = P.total.comp (P.total.id _) _
    erw [P.total.id_comp, P.total.comp_id]
  map_comp g f := by
    apply cocart_FH0 (P.pfCocart ψ _)
    have h1 := Fmap_spec P ψ g
    have h2 := Fmap_spec P ψ f
    have h3 := Fmap_spec P ψ ((fiberCat P.proj s').comp g f)
    refine h3.trans ?_
    show _ = P.total.comp (P.total.comp (Fmap P ψ g).mor (Fmap P ψ f).mor) _
    rw [P.total.comp_assoc (Fmap P ψ g).mor, h2, ← P.total.comp_assoc _ _ f.mor, h1]
    exact (P.total.comp_assoc _ _ _).symm

def unitApp (y : FiberObj P.proj s') : FiberHom P.proj y (P.pbObj ψ (P.pfObj ψ y)) :=
  mkFH _ _ ((P.pbCart ψ (P.pfObj ψ y)).factor (P.pfMor ψ y)
    (eqH S (y.over.trans (P.pbObj ψ (P.pfObj ψ y)).over.symm)) (by
      erw [pb_map, pf_map]
      simp only [S.comp_assoc, eqH_comp_assoc, eqH_comp]))
    ((P.pbCart ψ _).factor_over _ _ _)

theorem unit_spec (y : FiberObj P.proj s') :
    P.total.comp (P.pbMor ψ (P.pfObj ψ y)) (unitApp P ψ y).mor = P.pfMor ψ y :=
  (P.pbCart ψ _).factor_comp _ _ _

def counitApp (x : FiberObj P.proj s) : FiberHom P.proj (P.pfObj ψ (P.pbObj ψ x)) x :=
  mkFH _ _ ((P.pfCocart ψ (P.pbObj ψ x)).factor (P.pbMor ψ x)
    (eqH S ((P.pfObj ψ (P.pbObj ψ x)).over.trans x.over.symm)) (by
      erw [pb_map, pf_map]
      simp only [S.comp_assoc, eqH_comp_assoc, eqH_comp]))
    ((P.pfCocart ψ _).factor_over _ _ _)

theorem counit_spec (x : FiberObj P.proj s) :
    P.total.comp (counitApp P ψ x).mor (P.pfMor ψ (P.pbObj ψ x)) = P.pbMor ψ x :=
  (P.pfCocart ψ _).factor_comp _ _ _

def adj : Adjunction (FF P ψ) (GF P ψ) where
  unit := ⟨unitApp P ψ, fun {x y} f => by
    apply cart_FH0 (P.pbCart ψ (P.pfObj ψ y))
    show P.total.comp _ (P.total.comp (Gmap P ψ (Fmap P ψ f)).mor (unitApp P ψ x).mor) =
      P.total.comp _ (P.total.comp (unitApp P ψ y).mor f.mor)
    erw [← P.total.comp_assoc, Gmap_spec, P.total.comp_assoc, unit_spec, Fmap_spec,
      ← P.total.comp_assoc, unit_spec]⟩
  counit := ⟨counitApp P ψ, fun {x y} f => by
    apply cocart_FH0 (P.pfCocart ψ (P.pbObj ψ x))
    show P.total.comp (P.total.comp f.mor (counitApp P ψ x).mor) _ =
      P.total.comp (P.total.comp (counitApp P ψ y).mor (Fmap P ψ (Gmap P ψ f)).mor) _
    erw [P.total.comp_assoc, counit_spec, P.total.comp_assoc, Fmap_spec, ← P.total.comp_assoc,
      counit_spec, Gmap_spec]⟩
  left_triangle c := by
    apply cocart_FH0 (P.pfCocart ψ c)
    show P.total.comp (P.total.comp (counitApp P ψ _).mor (Fmap P ψ (unitApp P ψ c)).mor) _ =
      P.total.comp (P.total.id _) _
    erw [P.total.comp_assoc, Fmap_spec, ← P.total.comp_assoc, counit_spec, unit_spec,
      P.total.id_comp]
  right_triangle d := by
    apply cart_FH0 (P.pbCart ψ d)
    show P.total.comp _ (P.total.comp (Gmap P ψ (counitApp P ψ d)).mor (unitApp P ψ _).mor) =
      P.total.comp _ (P.total.id _)
    erw [← P.total.comp_assoc, Gmap_spec, P.total.comp_assoc, unit_spec, counit_spec,
      P.total.comp_id]

theorem part1 :
    ∃ (F : Fun (fiberCat P.proj s') (fiberCat P.proj s))
        (G : Fun (fiberCat P.proj s) (fiberCat P.proj s')),
        (∀ y, F.obj y = P.pfObj ψ y) ∧
        (∀ x, G.obj x = P.pbObj ψ x) ∧
        Nonempty (Adjunction F G) :=
  ⟨FF P ψ, GF P ψ, fun _ => rfl, fun _ => rfl, ⟨adj P ψ⟩⟩

end part1


section eqfh

variable {E S : Cat} {p : Fun E S} {s : S.Obj}

def eqFH {x y : FiberObj p s} (h : x = y) : FiberHom p x y := h ▸ (fiberCat p s).id x

theorem eqFH_self {x : FiberObj p s} (h : x = x) : eqFH h = (fiberCat p s).id x := rfl

theorem eqFH_comp {x y z : FiberObj p s} (h1 : x = y) (h2 : y = z) :
    (fiberCat p s).comp (eqFH h2) (eqFH h1) = eqFH (h1.trans h2) := by
  cases h1; cases h2; exact (fiberCat p s).id_comp _

theorem eqFH_comp_assoc {w x y z : FiberObj p s} (h1 : x = y) (h2 : y = z)
    (f : FiberHom p w x) :
    (fiberCat p s).comp (eqFH h2) ((fiberCat p s).comp (eqFH h1) f) =
      (fiberCat p s).comp (eqFH (h1.trans h2)) f := by
  cases h1; cases h2
  exact congrArg ((fiberCat p s).comp ((fiberCat p s).id _)) ((fiberCat p s).id_comp f)

end eqfh

section part2

variable {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)

def gA {a b : SliceObj S s} (α : SliceHom a b) :
    S.Hom (P.proj.obj (P.pbObj a.hom x).ob) (P.proj.obj (P.pbObj b.hom x).ob) :=
  S.comp (eqH S (P.pbObj b.hom x).over.symm) (S.comp α.mor (eqH S (P.pbObj a.hom x).over))

def uA {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob :=
  (P.pbCart b.hom x).factor (P.pbMor a.hom x) (gA P x α) (by
    have hc : ∀ {d} (f : S.Hom d a.dom), S.comp b.hom (S.comp α.mor f) = S.comp a.hom f := by
      intro d f; rw [← S.comp_assoc, α.comm]
    rw [pb_map, pb_map, gA]
    simp only [S.comp_assoc, eqH_comp_assoc, eqH_comp, eqH_self, S.id_comp, hc])

theorem uA_spec {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.comp (P.pbMor b.hom x) (uA P x α) = P.pbMor a.hom x :=
  (P.pbCart b.hom x).factor_comp _ _ _

theorem uA_over {a b : SliceObj S s} (α : SliceHom a b) :
    P.proj.map (uA P x α) = gA P x α :=
  (P.pbCart b.hom x).factor_over _ _ _

theorem uA_uniq {a b : SliceObj S s} (α : SliceHom a b)
    (u : P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob)
    (hu : P.total.comp (P.pbMor b.hom x) u = P.pbMor a.hom x)
    (hov : OverEq (P.pbObj a.hom x).over (P.pbObj b.hom x).over (P.proj.map u) α.mor) :
    u = uA P x α :=
  (P.pbCart b.hom x).factor_uniq _ (gA P x α) u (uA P x α) hu
    ((overEq_iff _ _ _ _ _).mp hov) (uA_spec P x α) (uA_over P x α)

def counMap {a b : SliceObj S s} (α : SliceHom a b) : FiberHom P.proj ((P.pfObj a.hom (P.pbObj a.hom x))) ((P.pfObj b.hom (P.pbObj b.hom x))) :=
  mkFH _ _ ((P.pfCocart a.hom (P.pbObj a.hom x)).factor
    (P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (uA P x α))
    (eqH S ((P.pfObj a.hom (P.pbObj a.hom x)).over.trans
      (P.pfObj b.hom (P.pbObj b.hom x)).over.symm)) (by
      have hc : ∀ {d} (f : S.Hom d a.dom), S.comp b.hom (S.comp α.mor f) = S.comp a.hom f := by
        intro d f; rw [← S.comp_assoc, α.comm]
      rw [P.proj.map_comp, pf_map, pf_map, uA_over, gA]
      simp only [S.comp_assoc, eqH_comp_assoc, eqH_comp, eqH_self, S.id_comp, hc]))
    ((P.pfCocart a.hom _).factor_over _ _ _)

theorem counMap_spec {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.comp (counMap P x α).mor (P.pfMor a.hom (P.pbObj a.hom x)) =
      P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (uA P x α) :=
  (P.pfCocart a.hom _).factor_comp _ _ _

theorem uA_id (a : SliceObj S s) : uA P x ((sliceCat S s).id a) = P.total.id _ := by
  symm
  apply uA_uniq
  · exact P.total.comp_id _
  · rw [overEq_iff, P.proj.map_id]
    show _ = S.comp _ (S.comp (S.id a.dom) _)
    rw [S.id_comp, eqH_comp, eqH_self]

theorem uA_comp {a b c : SliceObj S s} (β : SliceHom b c) (α : SliceHom a b) :
    uA P x ((sliceCat S s).comp β α) = P.total.comp (uA P x β) (uA P x α) := by
  symm
  apply uA_uniq
  · rw [← P.total.comp_assoc, uA_spec, uA_spec]
  · rw [overEq_iff, P.proj.map_comp, uA_over, uA_over, gA, gA]
    show _ = S.comp _ (S.comp (S.comp β.mor α.mor) _)
    simp only [S.comp_assoc, eqH_comp_assoc, eqH_comp, eqH_self, S.id_comp]

def coun : Fun (sliceCat S s) (fiberCat P.proj s) where
  obj a := P.pfObj a.hom (P.pbObj a.hom x)
  map := counMap P x
  map_id a := by
    apply cocart_FH0 (P.pfCocart a.hom (P.pbObj a.hom x))
    erw [counMap_spec, uA_id]
    show _ = P.total.comp (P.total.id _) _
    rw [P.total.id_comp, P.total.comp_id]
  map_comp β α := by
    apply cocart_FH0 (P.pfCocart _ (P.pbObj _ x))
    have h1 := counMap_spec P x β
    have h2 := counMap_spec P x α
    have h3 := counMap_spec P x ((sliceCat S s).comp β α)
    refine h3.trans ?_
    show _ = P.total.comp (P.total.comp (counMap P x β).mor (counMap P x α).mor) _
    erw [uA_comp]
    exact ((P.total.comp_assoc _ _ _).trans ((congrArg _ h2).trans
      ((P.total.comp_assoc _ _ _).symm.trans ((congrArg (fun t => P.total.comp t _) h1).trans
        (P.total.comp_assoc _ _ _))))).symm

def epsApp (a : SliceObj S s) : FiberHom P.proj ((P.pfObj a.hom (P.pbObj a.hom x))) x :=
  mkFH _ _ ((P.pfCocart a.hom (P.pbObj a.hom x)).factor (P.pbMor a.hom x)
    (eqH S (((P.pfObj a.hom (P.pbObj a.hom x))).over.trans x.over.symm)) (by
      rw [pf_map, pb_map]
      simp only [S.comp_assoc, eqH_comp_assoc, eqH_comp]))
    ((P.pfCocart a.hom _).factor_over _ _ _)

theorem eps_spec (a : SliceObj S s) :
    P.total.comp (epsApp P x a).mor (P.pfMor a.hom (P.pbObj a.hom x)) = P.pbMor a.hom x :=
  (P.pfCocart a.hom _).factor_comp _ _ _

def epsN : NatTrans (coun P x) (Fun.const (sliceCat S s) (fiberCat P.proj s) x) where
  app := epsApp P x
  naturality {a b} α := by
    apply cocart_FH0 (P.pfCocart a.hom (P.pbObj a.hom x))
    show P.total.comp (P.total.comp (P.total.id _) (epsApp P x a).mor) _ =
      P.total.comp (P.total.comp (epsApp P x b).mor (counMap P x α).mor) _
    erw [P.total.id_comp, eps_spec, P.total.comp_assoc, counMap_spec, ← P.total.comp_assoc,
      eps_spec, uA_spec]

theorem isCoun : IsCounitFunctor P s x (coun P x) (epsN P x) := by
  refine ⟨fun a => rfl, fun a => eps_spec P x a, ?_⟩
  intro a b α u hu hov
  show P.total.comp (counMap P x α).mor (P.pfMor a.hom (P.pbObj a.hom x)) =
    P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) u
  rw [uA_uniq P x α u hu hov, counMap_spec]

theorem map_char {a b : SliceObj S s} (α : SliceHom a b) (Y Z : FiberObj P.proj s)
    (h1 : Y = (P.pfObj a.hom (P.pbObj a.hom x))) (h2 : Z = (P.pfObj b.hom (P.pbObj b.hom x))) (m : FiberHom P.proj Y Z)
    (H : ∀ (u : P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob),
      P.total.comp (P.pbMor b.hom x) u = P.pbMor a.hom x →
      OverEq (P.pbObj a.hom x).over (P.pbObj b.hom x).over (P.proj.map u) α.mor →
      P.total.comp m.mor
        (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
          (P.pfMor a.hom (P.pbObj a.hom x)) h1.symm) =
      P.total.comp
        (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj b.hom x).ob w.ob)
          (P.pfMor b.hom (P.pbObj b.hom x)) h2.symm)
        u) :
    (fiberCat P.proj s).comp (eqFH h2) m = (fiberCat P.proj s).comp (counMap P x α) (eqFH h1) := by
  subst h1; subst h2
  have key : m = counMap P x α := by
    apply cocart_FH0 (P.pfCocart a.hom (P.pbObj a.hom x))
    rw [counMap_spec]
    exact H (uA P x α) (uA_spec P x α) ((overEq_iff _ _ _ _ _).mpr (uA_over P x α))
  subst key
  exact ((fiberCat P.proj s).id_comp _).trans ((fiberCat P.proj s).comp_id _).symm

theorem eps_char (a : SliceObj S s) (Y : FiberObj P.proj s) (h : Y = (P.pfObj a.hom (P.pbObj a.hom x)))
    (e : FiberHom P.proj Y x)
    (H : P.total.comp e.mor
        (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
          (P.pfMor a.hom (P.pbObj a.hom x)) h.symm) = P.pbMor a.hom x) :
    e = (fiberCat P.proj s).comp (epsApp P x a) (eqFH h) := by
  subst h
  have key : e = epsApp P x a := by
    apply cocart_FH0 (P.pfCocart a.hom (P.pbObj a.hom x))
    rw [eps_spec]
    exact H
  subst key
  exact ((fiberCat P.proj s).comp_id _).symm

end part2


theorem eqH_cancel (C : Cat) {W Y Z : C.Obj} (h : Y = Z) (m : C.Hom W Y) (n : C.Hom W Z)
    (H : C.comp (eqH C h) m = n) : m = C.comp (eqH C h.symm) n := by
  cases h
  rw [← H]
  show m = C.comp (C.id _) (C.comp (C.id _) m)
  rw [C.id_comp, C.id_comp]

theorem natAlg (C : Cat) {A1 B1 A2 B2 XA XB : C.Obj} (N : C.Hom XA XB) (ha1 : A1 = XA)
    (hb1 : B1 = XB) (ha2 : A2 = XA) (hb2 : B2 = XB) :
    C.comp (C.comp (eqH C hb2.symm) (C.comp N (eqH C ha2))) (eqH C (ha1.trans ha2.symm)) =
      C.comp (eqH C (hb1.trans hb2.symm)) (C.comp (eqH C hb1.symm) (C.comp N (eqH C ha1))) := by
  cases ha1; cases hb1; cases ha2; cases hb2
  show C.comp (C.comp (C.id _) (C.comp N (C.id _))) (C.id _) =
    C.comp (C.id _) (C.comp (C.id _) (C.comp N (C.id _)))
  rw [C.id_comp, C.id_comp, C.comp_id]

theorem epsAlg (C : Cat) {A1 A2 X Z : C.Obj} (e : C.Hom X Z) (h1 : A1 = X) (h2 : A2 = X) :
    C.comp (C.comp e (eqH C h2)) (eqH C (h1.trans h2.symm)) = C.comp e (eqH C h1) := by
  cases h1; cases h2
  show C.comp (C.comp e (C.id _)) (C.id _) = C.comp e (C.id _)
  rw [C.comp_id]

theorem part2 {S : Cat} (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s) :
      (∃ (coun : Fun (sliceCat S s) (fiberCat P.proj s))
         (eps : NatTrans coun (Fun.const (sliceCat S s) (fiberCat P.proj s) x)),
         IsCounitFunctor P s x coun eps) ∧
      (∀ coun₁ eps₁ coun₂ eps₂,
        IsCounitFunctor P s x coun₁ eps₁ →
        IsCounitFunctor P s x coun₂ eps₂ →
        ∃ Φ : NatIso coun₁ coun₂,
          ∀ a, (fiberCat P.proj s).comp (eps₂.app a) (Φ.hom.app a) = eps₁.app a) := by
  refine ⟨⟨coun P x, epsN P x, isCoun P x⟩, ?_⟩
  intro coun₁ eps₁ coun₂ eps₂ H1 H2
  obtain ⟨h1, he1, hm1⟩ := H1
  obtain ⟨h2, he2, hm2⟩ := H2
  have M1 : ∀ {a b : (sliceCat S s).Obj} (α : (sliceCat S s).Hom a b),
      coun₁.map α = (fiberCat P.proj s).comp (eqH (fiberCat P.proj s) (h1 b).symm) ((fiberCat P.proj s).comp (counMap P x α) (eqH (fiberCat P.proj s) (h1 a))) :=
    fun α => eqH_cancel (fiberCat P.proj s) (h1 _) _ _
      (map_char P x α _ _ (h1 _) (h1 _) (coun₁.map α) (fun u hu hov => hm1 α u hu hov))
  have M2 : ∀ {a b : (sliceCat S s).Obj} (α : (sliceCat S s).Hom a b),
      coun₂.map α = (fiberCat P.proj s).comp (eqH (fiberCat P.proj s) (h2 b).symm) ((fiberCat P.proj s).comp (counMap P x α) (eqH (fiberCat P.proj s) (h2 a))) :=
    fun α => eqH_cancel (fiberCat P.proj s) (h2 _) _ _
      (map_char P x α _ _ (h2 _) (h2 _) (coun₂.map α) (fun u hu hov => hm2 α u hu hov))
  have E1 : ∀ a, eps₁.app a = (fiberCat P.proj s).comp (epsApp P x a) (eqH (fiberCat P.proj s) (h1 a)) :=
    fun a => eps_char P x a _ (h1 a) (eps₁.app a) (he1 a)
  have E2 : ∀ a, eps₂.app a = (fiberCat P.proj s).comp (epsApp P x a) (eqH (fiberCat P.proj s) (h2 a)) :=
    fun a => eps_char P x a _ (h2 a) (eps₂.app a) (he2 a)
  refine ⟨⟨⟨fun a => eqH (fiberCat P.proj s) ((h1 a).trans (h2 a).symm), fun {a b} α => ?_⟩,
    ⟨fun a => eqH (fiberCat P.proj s) ((h2 a).trans (h1 a).symm), fun {a b} α => ?_⟩,
    fun a => ?_, fun a => ?_⟩, fun a => ?_⟩
  · rw [M1, M2]
    exact natAlg _ (counMap P x α) (h1 a) (h1 b) (h2 a) (h2 b)
  · rw [M1, M2]
    exact natAlg _ (counMap P x α) (h2 a) (h2 b) (h1 a) (h1 b)
  · rw [eqH_comp, eqH_self]
  · rw [eqH_comp, eqH_self]
  · show (fiberCat P.proj s).comp (eps₂.app a) (eqH (fiberCat P.proj s) ((h1 a).trans (h2 a).symm)) = eps₁.app a
    rw [E1, E2]
    exact epsAlg _ (epsApp P x a) (h1 a) (h2 a)


theorem Fun_map_eqH {C D : Cat} (F : Fun C D) {a b : C.Obj} (h : a = b) :
    F.map (eqH C h) = eqH D (congrArg F.obj h) := by
  cases h; exact F.map_id a

section isoF

variable {E S : Cat} {p : Fun E S} {s : S.Obj}

def fiberIso (F G : Fun (fiberCat p s) (fiberCat p s))
    (h : ∀ x, E.Hom (F.obj x).ob (G.obj x).ob) (hinv : ∀ x, E.Hom (G.obj x).ob (F.obj x).ob)
    (hvert : ∀ x, p.map (h x) = eqH S ((F.obj x).over.trans (G.obj x).over.symm))
    (nat : ∀ {x y} (f : (fiberCat p s).Hom x y), E.comp (G.map f).mor (h x) = E.comp (h y) (F.map f).mor)
    (hi : ∀ x, E.comp (h x) (hinv x) = E.id _) (ih : ∀ x, E.comp (hinv x) (h x) = E.id _) :
    NatIso F G :=
  have hv2 : ∀ x, p.map (hinv x) = eqH S ((G.obj x).over.trans (F.obj x).over.symm) := by
    intro x
    have e1 := congrArg p.map (ih x)
    rw [p.map_comp, p.map_id, hvert] at e1
    have e2 := congrArg (fun t => S.comp t (eqH S ((G.obj x).over.trans (F.obj x).over.symm))) e1
    simp only [S.comp_assoc, eqH_comp, eqH_self, S.comp_id, S.id_comp] at e2
    exact e2
  { hom := ⟨fun x => mkFH _ _ (h x) (hvert x), fun f => FH_ext _ _ (nat f)⟩
    inv := ⟨fun x => mkFH _ _ (hinv x) (hv2 x), fun {x y} f => FH_ext _ _ (by
      show E.comp (F.map f).mor (hinv x) = E.comp (hinv y) (G.map f).mor
      calc E.comp (F.map f).mor (hinv x)
          = E.comp (E.comp (hinv y) (h y)) (E.comp (F.map f).mor (hinv x)) := by
            rw [ih, E.id_comp]
        _ = E.comp (hinv y) (E.comp (E.comp (h y) (F.map f).mor) (hinv x)) := by
            simp only [E.comp_assoc]
        _ = E.comp (hinv y) (E.comp (E.comp (G.map f).mor (h x)) (hinv x)) := by rw [nat]
        _ = E.comp (hinv y) (G.map f).mor := by rw [E.comp_assoc, hi, E.comp_id])⟩
    hom_inv := fun x => FH_ext _ _ (hi x)
    inv_hom := fun x => FH_ext _ _ (ih x) }

end isoF

theorem part3a {S : Cat} (P Q : BicartFib S) (E : BicartEquiv P Q) (s : S.Obj) :
    ∃ eqv : CatEquiv (fiberCat P.proj s) (fiberCat Q.proj s), eqv.toFun = fiberFun E.toMor s := by
  refine ⟨⟨fiberFun E.toMor s, fiberFun E.invMor s,
    fiberIso _ _ (fun x => E.unitIso.hom.app x.ob) (fun x => E.unitIso.inv.app x.ob)
      (fun x => ?_) (fun f => E.unitIso.hom.naturality f.mor) (fun x => E.unitIso.hom_inv x.ob)
      (fun x => E.unitIso.inv_hom x.ob),
    fiberIso _ _ (fun y => E.counitIso.hom.app y.ob) (fun y => E.counitIso.inv.app y.ob)
      (fun y => ?_) (fun f => E.counitIso.hom.naturality f.mor) (fun y => E.counitIso.hom_inv y.ob)
      (fun y => E.counitIso.inv_hom y.ob)⟩, rfl⟩
  · have := (overEq_iff _ _ _ _ _).mp (E.unit_over x.ob)
    exact this.trans ((congrArg _ (S.id_comp _)).trans (eqH_comp _ _ _))
  · have := (overEq_iff _ _ _ _ _).mp (E.counit_over y.ob)
    exact this.trans ((congrArg _ (S.id_comp _)).trans (eqH_comp _ _ _))


section algC

variable (C : Cat)

theorem natAlg2 {A1 B1 XA XB A2 B2 YA YB : C.Obj} (ha1 : A1 = XA) (hb1 : B1 = XB)
    (ha2 : A2 = YA) (hb2 : B2 = YB) (NP : C.Hom XA XB) (NQ : C.Hom YA YB) (Fa : C.Hom XA YA)
    (Fb : C.Hom XB YB) (hcan : C.comp NQ Fa = C.comp Fb NP) :
    C.comp (C.comp (eqH C hb2.symm) (C.comp NQ (eqH C ha2)))
      (C.comp (eqH C ha2.symm) (C.comp Fa (eqH C ha1))) =
    C.comp (C.comp (eqH C hb2.symm) (C.comp Fb (eqH C hb1)))
      (C.comp (eqH C hb1.symm) (C.comp NP (eqH C ha1))) := by
  cases ha1; cases hb1; cases ha2; cases hb2
  show C.comp (C.comp (C.id _) (C.comp NQ (C.id _))) (C.comp (C.id _) (C.comp Fa (C.id _))) =
    C.comp (C.comp (C.id _) (C.comp Fb (C.id _))) (C.comp (C.id _) (C.comp NP (C.id _)))
  simp only [C.id_comp, C.comp_id, hcan]

theorem natAlg3 {A1 B1 XA XB A2 B2 YA YB : C.Obj} (ha1 : A1 = XA) (hb1 : B1 = XB)
    (ha2 : A2 = YA) (hb2 : B2 = YB) (NP : C.Hom XA XB) (NQ : C.Hom YA YB) (Ga : C.Hom YA XA)
    (Gb : C.Hom YB XB) (hcan : C.comp NP Ga = C.comp Gb NQ) :
    C.comp (C.comp (eqH C hb1.symm) (C.comp NP (eqH C ha1)))
      (C.comp (eqH C ha1.symm) (C.comp Ga (eqH C ha2))) =
    C.comp (C.comp (eqH C hb1.symm) (C.comp Gb (eqH C hb2)))
      (C.comp (eqH C hb2.symm) (C.comp NQ (eqH C ha2))) := by
  cases ha1; cases hb1; cases ha2; cases hb2
  show C.comp (C.comp (C.id _) (C.comp NP (C.id _))) (C.comp (C.id _) (C.comp Ga (C.id _))) =
    C.comp (C.comp (C.id _) (C.comp Gb (C.id _))) (C.comp (C.id _) (C.comp NQ (C.id _)))
  simp only [C.id_comp, C.comp_id, hcan]

theorem isoAlg {A1 XA A2 YA : C.Obj} (ha1 : A1 = XA) (ha2 : A2 = YA) (Fa : C.Hom XA YA)
    (Ga : C.Hom YA XA) (h : C.comp Fa Ga = C.id _) :
    C.comp (C.comp (eqH C ha2.symm) (C.comp Fa (eqH C ha1)))
      (C.comp (eqH C ha1.symm) (C.comp Ga (eqH C ha2))) = C.id _ := by
  cases ha1; cases ha2
  show C.comp (C.comp (C.id _) (C.comp Fa (C.id _))) (C.comp (C.id _) (C.comp Ga (C.id _))) =
    C.id _
  simp only [C.id_comp, C.comp_id, h]

theorem inv_nat {XA XB YA YB : C.Obj} (NP : C.Hom XA XB) (NQ : C.Hom YA YB) (Fa : C.Hom XA YA)
    (Ga : C.Hom YA XA) (Fb : C.Hom XB YB) (Gb : C.Hom YB XB) (hFa : C.comp Fa Ga = C.id _)
    (hGb : C.comp Gb Fb = C.id _) (hcan : C.comp NQ Fa = C.comp Fb NP) :
    C.comp NP Ga = C.comp Gb NQ := by
  calc C.comp NP Ga = C.comp (C.comp Gb Fb) (C.comp NP Ga) := by rw [hGb, C.id_comp]
    _ = C.comp Gb (C.comp (C.comp Fb NP) Ga) := by simp only [C.comp_assoc]
    _ = C.comp Gb (C.comp (C.comp NQ Fa) Ga) := by rw [hcan]
    _ = C.comp Gb NQ := by rw [C.comp_assoc, hFa, C.comp_id]

theorem epsAlg2 {A1 XA A2 YA Z : C.Obj} (ha1 : A1 = XA) (ha2 : A2 = YA) (eQ : C.Hom YA Z)
    (Fa : C.Hom XA YA) (eP : C.Hom XA Z) (h : C.comp eQ Fa = eP) :
    C.comp (C.comp eQ (eqH C ha2)) (C.comp (eqH C ha2.symm) (C.comp Fa (eqH C ha1))) =
      C.comp eP (eqH C ha1) := by
  cases ha1; cases ha2
  show C.comp (C.comp eQ (C.id _)) (C.comp (C.id _) (C.comp Fa (C.id _))) = C.comp eP (C.id _)
  simp only [C.id_comp, C.comp_id, ← h]

end algC

section part3

variable {S : Cat} (P Q : BicartFib S) (H : BicartMor P Q) {s : S.Obj} (x : FiberObj P.proj s)

abbrev Ex : FiberObj Q.proj s := ⟨H.toFun.obj x.ob, (H.comm_obj x.ob).trans x.over⟩

theorem Hmap (u : P.total.Hom a b) :
    Q.proj.map (H.toFun.map u) =
      S.comp (eqH S (H.comm_obj b).symm) (S.comp (P.proj.map u) (eqH S (H.comm_obj a))) :=
  (overEq_iff _ _ _ _ _).mp (H.comm_map u)

def thA (a : SliceObj S s) :
    Q.total.Hom (H.toFun.obj (P.pbObj a.hom x).ob) (Q.pbObj a.hom (Ex P Q H x)).ob :=
  (Q.pbCart a.hom (Ex P Q H x)).factor (H.toFun.map (P.pbMor a.hom x))
    (eqH S ((H.comm_obj _).trans ((P.pbObj a.hom x).over.trans
      (Q.pbObj a.hom (Ex P Q H x)).over.symm))) (by
      erw [pb_map, Hmap, pb_map]
      simp only [Ex, S.comp_assoc, eqH_comp_assoc, eqH_comp])


abbrev HO (y : FiberObj P.proj s) : FiberObj Q.proj s :=
  ⟨H.toFun.obj y.ob, (H.comm_obj y.ob).trans y.over⟩

def HM {y z : FiberObj P.proj s} (f : FiberHom P.proj y z) :
    FiberHom Q.proj (HO P Q H y) (HO P Q H z) := (fiberFun H s).map f

theorem HM_mor {y z : FiberObj P.proj s} (f : FiberHom P.proj y z) :
    (HM P Q H f).mor = H.toFun.map f.mor := rfl

theorem thA_spec (a : SliceObj S s) :
    Q.total.comp (Q.pbMor a.hom (Ex P Q H x)) (thA P Q H x a) = H.toFun.map (P.pbMor a.hom x) :=
  (Q.pbCart a.hom (Ex P Q H x)).factor_comp _ _ _

theorem thA_over (a : SliceObj S s) :
    Q.proj.map (thA P Q H x a) = eqH S ((H.comm_obj _).trans ((P.pbObj a.hom x).over.trans
      (Q.pbObj a.hom (Ex P Q H x)).over.symm)) :=
  (Q.pbCart a.hom (Ex P Q H x)).factor_over _ _ _

def thI (a : SliceObj S s) :
    Q.total.Hom (Q.pbObj a.hom (Ex P Q H x)).ob (H.toFun.obj (P.pbObj a.hom x).ob) :=
  (H.preserves_cart _ (P.pbCart a.hom x)).factor (Q.pbMor a.hom (Ex P Q H x))
    (eqH S ((Q.pbObj a.hom (Ex P Q H x)).over.trans ((P.pbObj a.hom x).over.symm.trans
      (H.comm_obj _).symm))) (by
      rw [Hmap, pb_map, pb_map]
      simp only [Ex, S.comp_assoc, eqH_comp_assoc, eqH_comp])

theorem thI_spec (a : SliceObj S s) :
    Q.total.comp (H.toFun.map (P.pbMor a.hom x)) (thI P Q H x a) = Q.pbMor a.hom (Ex P Q H x) :=
  (H.preserves_cart _ (P.pbCart a.hom x)).factor_comp _ _ _

theorem thI_over (a : SliceObj S s) :
    Q.proj.map (thI P Q H x a) = eqH S ((Q.pbObj a.hom (Ex P Q H x)).over.trans
      ((P.pbObj a.hom x).over.symm.trans (H.comm_obj _).symm)) :=
  (H.preserves_cart _ (P.pbCart a.hom x)).factor_over _ _ _

theorem thA_thI (a : SliceObj S s) :
    Q.total.comp (thA P Q H x a) (thI P Q H x a) = Q.total.id _ :=
  (Q.pbCart a.hom (Ex P Q H x)).factor_uniq _ (S.id _) _ _
    (by rw [← Q.total.comp_assoc, thA_spec, thI_spec])
    (by rw [Q.proj.map_comp, thA_over, thI_over, eqH_comp]; rfl)
    (Q.total.comp_id _) (Q.proj.map_id _)

theorem thI_thA (a : SliceObj S s) :
    Q.total.comp (thI P Q H x a) (thA P Q H x a) = Q.total.id _ :=
  (H.preserves_cart _ (P.pbCart a.hom x)).factor_uniq _ (S.id _) _ _
    (by rw [← Q.total.comp_assoc, thI_spec, thA_spec])
    (by rw [Q.proj.map_comp, thA_over, thI_over, eqH_comp]; rfl)
    (Q.total.comp_id _) (Q.proj.map_id _)

def PhC (a : SliceObj S s) :
    FiberHom Q.proj (HO P Q H (P.pfObj a.hom (P.pbObj a.hom x)))
      (Q.pfObj a.hom (Q.pbObj a.hom (Ex P Q H x))) :=
  mkFH _ _ ((H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x))).factor
    (Q.total.comp (Q.pfMor a.hom (Q.pbObj a.hom (Ex P Q H x))) (thA P Q H x a))
    (eqH S ((H.comm_obj _).trans ((P.pfObj a.hom (P.pbObj a.hom x)).over.trans
      (Q.pfObj a.hom (Q.pbObj a.hom (Ex P Q H x))).over.symm))) (by
      rw [Q.proj.map_comp, Hmap, pf_map, pf_map, thA_over]
      simp only [Ex, S.comp_assoc, eqH_comp_assoc, eqH_comp]))
    ((H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x))).factor_over _ _ _)

theorem PhC_spec (a : SliceObj S s) :
    Q.total.comp (PhC P Q H x a).mor (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) =
      Q.total.comp (Q.pfMor a.hom (Q.pbObj a.hom (Ex P Q H x))) (thA P Q H x a) :=
  (H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x))).factor_comp _ _ _

def PhI (a : SliceObj S s) :
    FiberHom Q.proj (Q.pfObj a.hom (Q.pbObj a.hom (Ex P Q H x)))
      (HO P Q H (P.pfObj a.hom (P.pbObj a.hom x))) :=
  mkFH _ _ ((Q.pfCocart a.hom (Q.pbObj a.hom (Ex P Q H x))).factor
    (Q.total.comp (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) (thI P Q H x a))
    (eqH S ((Q.pfObj a.hom (Q.pbObj a.hom (Ex P Q H x))).over.trans
      ((P.pfObj a.hom (P.pbObj a.hom x)).over.symm.trans (H.comm_obj _).symm))) (by
      rw [Q.proj.map_comp, Hmap, pf_map, pf_map, thI_over]
      simp only [Ex, S.comp_assoc, eqH_comp_assoc, eqH_comp]))
    ((Q.pfCocart a.hom (Q.pbObj a.hom (Ex P Q H x))).factor_over _ _ _)

theorem PhI_spec (a : SliceObj S s) :
    Q.total.comp (PhI P Q H x a).mor (Q.pfMor a.hom (Q.pbObj a.hom (Ex P Q H x))) =
      Q.total.comp (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) (thI P Q H x a) :=
  (Q.pfCocart a.hom (Q.pbObj a.hom (Ex P Q H x))).factor_comp _ _ _

theorem PhC_PhI (a : SliceObj S s) :
    (fiberCat Q.proj s).comp (PhC P Q H x a) (PhI P Q H x a) = (fiberCat Q.proj s).id _ := by
  apply cocart_FH0 (Q.pfCocart a.hom (Q.pbObj a.hom (Ex P Q H x)))
  show Q.total.comp (Q.total.comp (PhC P Q H x a).mor (PhI P Q H x a).mor) _ =
    Q.total.comp (Q.total.id _) _
  rw [Q.total.comp_assoc, PhI_spec, ← Q.total.comp_assoc, PhC_spec, Q.total.comp_assoc,
    thA_thI, Q.total.comp_id, Q.total.id_comp]

theorem PhI_PhC (a : SliceObj S s) :
    (fiberCat Q.proj s).comp (PhI P Q H x a) (PhC P Q H x a) = (fiberCat Q.proj s).id _ := by
  apply cocart_FH0 (H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x)))
  show Q.total.comp (Q.total.comp (PhI P Q H x a).mor (PhC P Q H x a).mor) _ =
    Q.total.comp (Q.total.id _) _
  rw [Q.total.comp_assoc, PhC_spec, ← Q.total.comp_assoc, PhI_spec, Q.total.comp_assoc,
    thI_thA, Q.total.comp_id, Q.total.id_comp]

theorem uth {a b : SliceObj S s} (α : SliceHom a b) :
    Q.total.comp (uA Q (Ex P Q H x) α) (thA P Q H x a) =
      Q.total.comp (thA P Q H x b) (H.toFun.map (uA P x α)) :=
  (Q.pbCart b.hom (Ex P Q H x)).factor_uniq (H.toFun.map (P.pbMor a.hom x)) _
    (Q.total.comp (uA Q (Ex P Q H x) α) (thA P Q H x a))
    (Q.total.comp (thA P Q H x b) (H.toFun.map (uA P x α)))
    (by rw [← Q.total.comp_assoc, uA_spec, thA_spec]) rfl
    (by rw [← Q.total.comp_assoc, thA_spec, ← H.toFun.map_comp, uA_spec])
    (by
      rw [Q.proj.map_comp, Q.proj.map_comp, uA_over, thA_over, thA_over, Hmap, uA_over, gA, gA]
      simp only [Ex, S.comp_assoc, eqH_comp_assoc, eqH_comp])

theorem canNat {a b : SliceObj S s} (α : SliceHom a b) :
    (fiberCat Q.proj s).comp (counMap Q (Ex P Q H x) α) (PhC P Q H x a) =
      (fiberCat Q.proj s).comp (PhC P Q H x b) (HM P Q H (counMap P x α)) := by
  apply cocart_FH0 (H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x)))
  show Q.total.comp (Q.total.comp (counMap Q (Ex P Q H x) α).mor (PhC P Q H x a).mor) _ =
    Q.total.comp (Q.total.comp (PhC P Q H x b).mor (H.toFun.map (counMap P x α).mor)) _
  rw [Q.total.comp_assoc, PhC_spec, ← Q.total.comp_assoc, counMap_spec, Q.total.comp_assoc,
    Q.total.comp_assoc, ← H.toFun.map_comp, counMap_spec, H.toFun.map_comp,
    ← Q.total.comp_assoc (PhC P Q H x b).mor, PhC_spec, Q.total.comp_assoc, uth]

theorem canEps (a : SliceObj S s) :
    (fiberCat Q.proj s).comp (epsApp Q (Ex P Q H x) a) (PhC P Q H x a) =
      HM P Q H (epsApp P x a) := by
  apply cocart_FH0 (H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x)))
  show Q.total.comp (Q.total.comp (epsApp Q (Ex P Q H x) a).mor (PhC P Q H x a).mor) _ =
    Q.total.comp (H.toFun.map (epsApp P x a).mor) _
  rw [Q.total.comp_assoc, PhC_spec, ← Q.total.comp_assoc, eps_spec, thA_spec,
    ← H.toFun.map_comp, eps_spec]

theorem thA_ov (a : SliceObj S s) : OverEq (Eq.trans (H.comm_obj _) (P.pbObj a.hom x).over)
    (Q.pbObj a.hom (Ex P Q H x)).over (Q.proj.map (thA P Q H x a)) (S.id a.dom) := by
  rw [overEq_iff, S.id_comp, eqH_comp, thA_over]

theorem psi_char (a : SliceObj S s) (Y : FiberObj P.proj s) (Z : FiberObj Q.proj s)
    (hP : Y = P.pfObj a.hom (P.pbObj a.hom x))
    (hQ : Z = Q.pfObj a.hom (Q.pbObj a.hom (Ex P Q H x)))
    (m : FiberHom Q.proj (HO P Q H Y) Z)
    (Hm : Q.total.comp m.mor
        (Eq.ndrec (motive := fun w => Q.total.Hom (H.toFun.obj (P.pbObj a.hom x).ob)
          (HO P Q H w).ob)
          (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) hP.symm) =
      Q.total.comp (Eq.ndrec (motive := fun w => Q.total.Hom (Q.pbObj a.hom (Ex P Q H x)).ob w.ob)
          (Q.pfMor a.hom (Q.pbObj a.hom (Ex P Q H x))) hQ.symm) (thA P Q H x a)) :
    m = (fiberCat Q.proj s).comp (eqH (fiberCat Q.proj s) hQ.symm)
      ((fiberCat Q.proj s).comp (PhC P Q H x a)
        (eqH (fiberCat Q.proj s) (congrArg (HO P Q H) hP))) := by
  subst hP; subst hQ
  have key : m = PhC P Q H x a := by
    apply cocart_FH0 (H.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x)))
    rw [PhC_spec]
    exact Hm
  subst key
  exact ((congrArg _ ((fiberCat Q.proj s).comp_id _)).trans
    ((fiberCat Q.proj s).id_comp _)).symm

end part3

section algC2

variable (C : Cat)

theorem natAlg2' {A1 B1 XA XB A2 B2 YA YB : C.Obj} (ha1 : A1 = XA) (hb1 : B1 = XB)
    (ha2 : A2 = YA) (hb2 : B2 = YB) (NP : C.Hom XA XB) (NQ : C.Hom YA YB) (Fa : C.Hom XA YA)
    (Fb : C.Hom XB YB) (mQ : C.Hom A2 B2) (mP : C.Hom A1 B1)
    (hQ' : mQ = C.comp (eqH C hb2.symm) (C.comp NQ (eqH C ha2)))
    (hP' : mP = C.comp (eqH C hb1.symm) (C.comp NP (eqH C ha1)))
    (hcan : C.comp NQ Fa = C.comp Fb NP) :
    C.comp mQ (C.comp (eqH C ha2.symm) (C.comp Fa (eqH C ha1))) =
    C.comp (C.comp (eqH C hb2.symm) (C.comp Fb (eqH C hb1))) mP := by
  subst hQ' hP'
  exact natAlg2 C ha1 hb1 ha2 hb2 NP NQ Fa Fb hcan

theorem natAlg3' {A1 B1 XA XB A2 B2 YA YB : C.Obj} (ha1 : A1 = XA) (hb1 : B1 = XB)
    (ha2 : A2 = YA) (hb2 : B2 = YB) (NP : C.Hom XA XB) (NQ : C.Hom YA YB) (Ga : C.Hom YA XA)
    (Gb : C.Hom YB XB) (mQ : C.Hom A2 B2) (mP : C.Hom A1 B1)
    (hQ' : mQ = C.comp (eqH C hb2.symm) (C.comp NQ (eqH C ha2)))
    (hP' : mP = C.comp (eqH C hb1.symm) (C.comp NP (eqH C ha1)))
    (hcan : C.comp NP Ga = C.comp Gb NQ) :
    C.comp mP (C.comp (eqH C ha1.symm) (C.comp Ga (eqH C ha2))) =
    C.comp (C.comp (eqH C hb1.symm) (C.comp Gb (eqH C hb2))) mQ := by
  subst hQ' hP'
  exact natAlg3 C ha1 hb1 ha2 hb2 NP NQ Ga Gb hcan

theorem funConj {D : Cat} (F : Fun C D) {A B X Y : C.Obj} (ha : A = X) (hb : B = Y)
    (N : C.Hom X Y) :
    F.map (C.comp (eqH C hb.symm) (C.comp N (eqH C ha))) =
      D.comp (eqH D (congrArg F.obj hb).symm) (D.comp (F.map N) (eqH D (congrArg F.obj ha))) := by
  rw [F.map_comp, F.map_comp, Fun_map_eqH, Fun_map_eqH]

theorem epsAlg2' {A1 XA A2 YA Z : C.Obj} (ha1 : A1 = XA) (ha2 : A2 = YA) (eQ : C.Hom YA Z)
    (Fa : C.Hom XA YA) (eP : C.Hom XA Z) (mQ : C.Hom A2 Z) (hQ' : mQ = C.comp eQ (eqH C ha2))
    (mP : C.Hom A1 Z) (hP' : mP = C.comp eP (eqH C ha1)) (h : C.comp eQ Fa = eP) :
    C.comp mQ (C.comp (eqH C ha2.symm) (C.comp Fa (eqH C ha1))) = mP := by
  subst hQ' hP'
  exact epsAlg2 C ha1 ha2 eQ Fa eP h

theorem funEps {D : Cat} (F : Fun C D) {A X Z : C.Obj} (h : A = X) (e : C.Hom X Z) :
    F.map (C.comp e (eqH C h)) = D.comp (F.map e) (eqH D (congrArg F.obj h)) := by
  rw [F.map_comp, Fun_map_eqH]

end algC2

theorem part3b {S : Cat} (P Q : BicartFib S) (H : BicartMor P Q)
    {s : S.Obj} (x : FiberObj P.proj s)
    (counP : Fun (sliceCat S s) (fiberCat P.proj s))
    (epsP : NatTrans counP (Fun.const (sliceCat S s) (fiberCat P.proj s) x))
    (counQ : Fun (sliceCat S s) (fiberCat Q.proj s))
    (epsQ : NatTrans counQ
      (Fun.const (sliceCat S s) (fiberCat Q.proj s) ((fiberFun H s).obj x)))
    (HP : IsCounitFunctor P s x counP epsP)
    (HQ : IsCounitFunctor Q s ((fiberFun H s).obj x) counQ epsQ) :
      (∃ Φ : NatIso (Fun.comp (fiberFun H s) counP) counQ,
        (∀ a : SliceObj S s,
          (fiberCat Q.proj s).comp (epsQ.app a) (Φ.hom.app a) =
            (fiberFun H s).map (epsP.app a)) ∧
        (∀ (Ψ : NatTrans (Fun.comp (fiberFun H s) counP) counQ),
          (∀ (a : SliceObj S s)
            (hP : counP.obj a = P.pfObj a.hom (P.pbObj a.hom x))
            (hQ : counQ.obj a = Q.pfObj a.hom (Q.pbObj a.hom ((fiberFun H s).obj x)))
            (θ : Q.total.Hom (H.toFun.obj (P.pbObj a.hom x).ob)
              (Q.pbObj a.hom ((fiberFun H s).obj x)).ob),
            Q.total.comp (Q.pbMor a.hom ((fiberFun H s).obj x)) θ =
              H.toFun.map (P.pbMor a.hom x) →
            OverEq (Eq.trans (H.comm_obj _) (P.pbObj a.hom x).over)
              (Q.pbObj a.hom ((fiberFun H s).obj x)).over
              (Q.proj.map θ) (S.id a.dom) →
            Q.total.comp (Ψ.app a).mor
              (Eq.ndrec
                (motive := fun w =>
                  Q.total.Hom (H.toFun.obj (P.pbObj a.hom x).ob)
                    ((fiberFun H s).obj w).ob)
                (H.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) hP.symm) =
            Q.total.comp
              (Eq.ndrec
                (motive := fun w =>
                  Q.total.Hom (Q.pbObj a.hom ((fiberFun H s).obj x)).ob w.ob)
                (Q.pfMor a.hom (Q.pbObj a.hom ((fiberFun H s).obj x))) hQ.symm)
              θ) →
          ∀ a, Ψ.app a = Φ.hom.app a)) := by
  obtain ⟨h1, he1, hm1⟩ := HP
  obtain ⟨h2, he2, hm2⟩ := HQ
  have M1 : ∀ {a b : (sliceCat S s).Obj} (α : (sliceCat S s).Hom a b),
      counP.map α = (fiberCat P.proj s).comp (eqH (fiberCat P.proj s) (h1 b).symm)
        ((fiberCat P.proj s).comp (counMap P x α) (eqH (fiberCat P.proj s) (h1 a))) :=
    fun α => eqH_cancel (fiberCat P.proj s) (h1 _) _ _
      (map_char P x α _ _ (h1 _) (h1 _) (counP.map α) (fun u hu hov => hm1 α u hu hov))
  have M2 : ∀ {a b : (sliceCat S s).Obj} (α : (sliceCat S s).Hom a b),
      counQ.map α = (fiberCat Q.proj s).comp (eqH (fiberCat Q.proj s) (h2 b).symm)
        ((fiberCat Q.proj s).comp (counMap Q (Ex P Q H x) α) (eqH (fiberCat Q.proj s) (h2 a))) :=
    fun α => eqH_cancel (fiberCat Q.proj s) (h2 _) _ _
      (map_char Q (Ex P Q H x) α _ _ (h2 _) (h2 _) (counQ.map α)
        (fun u hu hov => hm2 α u hu hov))
  have E1 : ∀ a, epsP.app a = (fiberCat P.proj s).comp (epsApp P x a)
      (eqH (fiberCat P.proj s) (h1 a)) :=
    fun a => eps_char P x a _ (h1 a) (epsP.app a) (he1 a)
  have E2 : ∀ a, epsQ.app a = (fiberCat Q.proj s).comp (epsApp Q (Ex P Q H x) a)
      (eqH (fiberCat Q.proj s) (h2 a)) :=
    fun a => eps_char Q (Ex P Q H x) a _ (h2 a) (epsQ.app a) (he2 a)
  have FM1 : ∀ {a b : SliceObj S s} (α : SliceHom a b),
      (fiberFun H s).map (counP.map α) =
        (fiberCat Q.proj s).comp
          (eqH (fiberCat Q.proj s) (congrArg (HO P Q H) (h1 b)).symm)
          ((fiberCat Q.proj s).comp (HM P Q H (counMap P x α))
            (eqH (fiberCat Q.proj s) (congrArg (HO P Q H) (h1 a)))) := by
    intro a b α
    exact (congrArg (fun t => (fiberFun H s).map t) (M1 α)).trans
      (funConj _ (fiberFun H s) (h1 a) (h1 b) (counMap P x α))
  refine ⟨⟨⟨fun a => (fiberCat Q.proj s).comp (eqH (fiberCat Q.proj s) (h2 a).symm)
        ((fiberCat Q.proj s).comp (PhC P Q H x a)
          (eqH (fiberCat Q.proj s) (congrArg (HO P Q H) (h1 a)))),
      fun {a b} α => ?_⟩,
    ⟨fun a => (fiberCat Q.proj s).comp
        (eqH (fiberCat Q.proj s) (congrArg (HO P Q H) (h1 a)).symm)
        ((fiberCat Q.proj s).comp (PhI P Q H x a) (eqH (fiberCat Q.proj s) (h2 a))),
      fun {a b} α => ?_⟩, fun a => ?_, fun a => ?_⟩, fun a => ?_, fun Ψ hΨ a => ?_⟩
  · show (fiberCat Q.proj s).comp (counQ.map α) _ =
      (fiberCat Q.proj s).comp _ ((fiberFun H s).map (counP.map α))
    exact natAlg2' _ (congrArg (HO P Q H) (h1 a)) (congrArg (HO P Q H) (h1 b)) (h2 a) (h2 b)
      _ _ _ _ _ _ (M2 α) (FM1 α) (canNat P Q H x α)
  · show (fiberCat Q.proj s).comp ((fiberFun H s).map (counP.map α)) _ =
      (fiberCat Q.proj s).comp _ (counQ.map α)
    exact natAlg3' _ (congrArg (HO P Q H) (h1 a)) (congrArg (HO P Q H) (h1 b)) (h2 a) (h2 b)
      _ _ _ _ _ _ (M2 α) (FM1 α) (inv_nat _ _ _ _ _ _ _ (PhC_PhI P Q H x a)
      (PhI_PhC P Q H x b) (canNat P Q H x α))
  · exact isoAlg _ _ _ _ _ (PhC_PhI P Q H x a)
  · exact isoAlg _ _ _ _ _ (PhI_PhC P Q H x a)
  · show (fiberCat Q.proj s).comp (epsQ.app a) _ = (fiberFun H s).map (epsP.app a)
    exact epsAlg2' _ (congrArg (HO P Q H) (h1 a)) (h2 a) _ _ _ _ (E2 a) _
      ((congrArg (fun t => (fiberFun H s).map t) (E1 a)).trans
        (funEps _ (fiberFun H s) (h1 a) (epsApp P x a))) (canEps P Q H x a)
  · have hth := thA_spec P Q H x a
    have hov := thA_ov P Q H x a
    exact psi_char P Q H x a _ _ (h1 a) (h2 a) (Ψ.app a)
      (hΨ a (h1 a) (h2 a) (thA P Q H x a) hth hov)

end OMA.X224w8E

theorem OMA.solution : type_of% @OMA.S_mo_415320.main :=
  ⟨fun _ P _ _ ψ => OMA.X224w8E.part1 P ψ, fun _ P s x => OMA.X224w8E.part2 P s x,
    fun _ P Q E s x counP epsP counQ epsQ HP HQ =>
      ⟨OMA.X224w8E.part3a P Q E s,
        OMA.X224w8E.part3b P Q E.toMor x counP epsP counQ epsQ HP HQ⟩⟩
