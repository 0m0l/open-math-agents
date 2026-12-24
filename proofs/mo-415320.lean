import OMAStatements.S_mo_415320
import Mathlib

-- Problem: mo-415320
-- Upstream: https://mathoverflow.net/questions/415320
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_415320
namespace OMA.Aux_mo_415320
variable {S T : Cat} {p : Fun T S} {a b c : S.Obj}

def tr {i j : S.Obj} (h : i = a) (k : j = b) (f : S.Hom a b) : S.Hom i j := by
  cases h; cases k; exact f

theorem overIff {i j : S.Obj} {h : i = a} {k : j = b} {u : S.Hom i j} {f : S.Hom a b} :
    OverEq h k u f ↔ u = tr h k f := by cases h; cases k; exact Iff.rfl

theorem mul {i j l : S.Obj} {h : i = a} {k : j = b} {m : l = c}
    {u : S.Hom i j} {v : S.Hom j l} {f : S.Hom a b} {g : S.Hom b c}
    (hv : OverEq k m v g) (hu : OverEq h k u f) :
    OverEq h m (S.comp v u) (S.comp g f) := by
  cases h; cases k; cases m
  exact congrArg₂ (fun r t => S.comp r t) hv hu

theorem prod {i j l : T.Obj} {h : p.obj i = a} {k : p.obj j = b} {m : p.obj l = c}
    {u : T.Hom i j} {v : T.Hom j l} {f : S.Hom a b} {g : S.Hom b c}
    (hv : OverEq k m (p.map v) g) (hu : OverEq h k (p.map u) f) :
    OverEq h m (p.map (T.comp v u)) (S.comp g f) := by
  rw [p.map_comp]; exact mul hv hu

variable {x : FiberObj p a} {y : FiberObj p b} {z : FiberObj p c}
  {u : T.Hom x.ob y.ob} {v : T.Hom y.ob z.ob} {f : S.Hom a b} {g : S.Hom b c}

def liftC (D : CartesianData p v) (hv : OverEq y.over z.over (p.map v) g)
    (w : T.Hom x.ob z.ob) (r : S.Hom a b)
    (hw : OverEq x.over z.over (p.map w) (S.comp g r)) :
    {t : T.Hom x.ob y.ob // T.comp v t = w ∧ OverEq x.over y.over (p.map t) r} := by
  have e := (overIff.mp (mul hv (overIff.mpr (rfl : tr x.over y.over r = _)))).trans (overIff.mp hw).symm
  exact ⟨D.factor w _ e, D.factor_comp w _ e, overIff.mpr (D.factor_over w _ e)⟩

def liftK (D : CocartesianData p u) (hu : OverEq x.over y.over (p.map u) f)
    (w : T.Hom x.ob z.ob) (r : S.Hom b c)
    (hw : OverEq x.over z.over (p.map w) (S.comp r f)) :
    {t : T.Hom y.ob z.ob // T.comp t u = w ∧ OverEq y.over z.over (p.map t) r} := by
  have e := (overIff.mp (mul (overIff.mpr (rfl : tr y.over z.over r = _)) hu)).trans (overIff.mp hw).symm
  exact ⟨D.factor w _ e, D.factor_comp w _ e, overIff.mpr (D.factor_over w _ e)⟩

theorem ext {d e : FiberObj p a} {i j : FiberHom p d e} (h : i.mor = j.mor) : i = j := by
  cases i; cases j; cases h; rfl

theorem cancelC {d e : FiberObj p a} {l : T.Obj} {t : T.Hom e.ob l}
    (D : CartesianData p t) {i j : FiberHom p d e}
    (h : T.comp t i.mor = T.comp t j.mor) : i = j :=
  ext (D.factor_uniq _ _ _ _ h (overIff.mp i.over) rfl (overIff.mp j.over))

theorem cancelK {d e : FiberObj p a} {l : T.Obj} {t : T.Hom l d.ob}
    (D : CocartesianData p t) {i j : FiberHom p d e}
    (h : T.comp i.mor t = T.comp j.mor t) : i = j :=
  ext (D.factor_uniq _ _ _ _ h (overIff.mp i.over) rfl (overIff.mp j.over))


variable (P : BicartFib S) (r : S.Hom a b)

def left {d : FiberObj P.proj a} {e : FiberObj P.proj b}
    (w : P.total.Hom d.ob e.ob) (h : OverEq d.over e.over (P.proj.map w) r) :
    {i : FiberHom P.proj (P.pfObj r d) e // P.total.comp i.mor (P.pfMor r d) = w} :=
  let t := liftK (P.pfCocart r d) (P.pfOver r d) w (S.id b) (by rw [S.id_comp]; exact h)
  ⟨⟨t.val,t.property.2⟩,t.property.1⟩

def right {d : FiberObj P.proj a} {e : FiberObj P.proj b}
    (w : P.total.Hom d.ob e.ob) (h : OverEq d.over e.over (P.proj.map w) r) :
    {i : FiberHom P.proj d (P.pbObj r e) // P.total.comp (P.pbMor r e) i.mor = w} :=
  let t := liftC (P.pbCart r e) (P.pbOver r e) w (S.id a) (by rw [S.comp_id]; exact h)
  ⟨⟨t.val,t.property.2⟩,t.property.1⟩

def fm {d e : FiberObj P.proj a} (i : FiberHom P.proj d e) :=
  left P r (P.total.comp (P.pfMor r e) i.mor)
    (by simpa only [S.comp_id] using prod (P.pfOver r e) i.over)

def gm {d e : FiberObj P.proj b} (i : FiberHom P.proj d e) :=
  right P r (P.total.comp i.mor (P.pbMor r d))
    (by simpa only [S.id_comp] using prod i.over (P.pbOver r d))

def F : Fun (fiberCat P.proj a) (fiberCat P.proj b) where
  obj := P.pfObj r
  map i := (fm P r i).val
  map_id d := by
    apply cancelK (P.pfCocart r d)
    dsimp only [fiberCat]
    erw [(fm P r _).property, P.total.id_comp, P.total.comp_id]
  map_comp {d e l} j i := by
    apply cancelK (P.pfCocart r d)
    dsimp only [fiberCat]
    erw [(fm P r _).property, P.total.comp_assoc, (fm P r i).property,
      ← P.total.comp_assoc (fm P r j).val.mor, (fm P r j).property, P.total.comp_assoc]

def G : Fun (fiberCat P.proj b) (fiberCat P.proj a) where
  obj := P.pbObj r
  map i := (gm P r i).val
  map_id d := by
    apply cancelC (P.pbCart r d)
    dsimp only [fiberCat]
    erw [(gm P r _).property, P.total.id_comp, P.total.comp_id]
  map_comp {d e l} j i := by
    apply cancelC (P.pbCart r l)
    dsimp only [fiberCat]
    erw [(gm P r _).property, ← P.total.comp_assoc, (gm P r j).property,
      P.total.comp_assoc j.mor (P.pbMor r e), (gm P r i).property, P.total.comp_assoc]


def eta (d : FiberObj P.proj a) := right P r (P.pfMor r d) (P.pfOver r d)
def eps (e : FiberObj P.proj b) := left P r (P.pbMor r e) (P.pbOver r e)

def adj : Adjunction (F P r) (G P r) where
  unit := {
    app := fun d => (eta P r d).val
    naturality := by
      intro d e i
      apply cancelC (P.pbCart r (P.pfObj r e))
      dsimp only [Fun.comp, Fun.id, F, G, fiberCat]
      erw [← P.total.comp_assoc, (gm P r _).property, P.total.comp_assoc,
        (eta P r d).property, (fm P r i).property, ← P.total.comp_assoc,
        (eta P r e).property] }
  counit := {
    app := fun e => (eps P r e).val
    naturality := by
      intro d e i
      apply cancelK (P.pfCocart r (P.pbObj r d))
      dsimp only [Fun.comp, Fun.id, F, G, fiberCat]
      erw [P.total.comp_assoc, (eps P r d).property, P.total.comp_assoc,
        (fm P r _).property, ← P.total.comp_assoc, (eps P r e).property,
        (gm P r i).property] }
  left_triangle d := by
    apply cancelK (P.pfCocart r d)
    dsimp only [F, G, fiberCat]
    erw [P.total.comp_assoc, (fm P r _).property, ← P.total.comp_assoc,
      (eps P r _).property, (eta P r _).property, P.total.id_comp]
  right_triangle e := by
    apply cancelC (P.pbCart r e)
    dsimp only [F, G, fiberCat]
    erw [← P.total.comp_assoc, (gm P r _).property, P.total.comp_assoc,
      (eta P r _).property, (eps P r _).property, P.total.comp_id]


variable {s : S.Obj} {X : FiberObj p s} {A B C : SliceObj S s}
  {Y Z W : FiberObj p s}

structure Node (X : FiberObj p s) (A : SliceObj S s) (Y : FiberObj p s) where
  d : FiberObj p A.dom
  h : T.Hom d.ob X.ob
  k : T.Hom d.ob Y.ob
  ho : OverEq d.over X.over (p.map h) A.hom
  ko : OverEq d.over Y.over (p.map k) A.hom
  hc : CartesianData p h
  kc : CocartesianData p k

namespace Node
variable (L : Node X A Y) (M : Node X B Z) (N : Node X C W)

def trans (i : SliceHom A B) :=
  liftC M.hc M.ho L.h i.mor (by rw [i.comm]; exact L.ho)

def step (i : SliceHom A B) :
    {t : FiberHom p Y Z // T.comp t.mor L.k = T.comp M.k (L.trans M i).val} :=
  let u := L.trans M i
  let v := liftK L.kc L.ko (T.comp M.k u.val) (S.id s)
    (by rw [S.id_comp, ← i.comm]; exact prod M.ko u.property.2)
  ⟨⟨v.val,v.property.2⟩,v.property.1⟩

theorem rule (i : SliceHom A B) (t : T.Hom L.d.ob M.d.ob)
    (ht : T.comp M.h t = L.h) (ot : OverEq L.d.over M.d.over (p.map t) i.mor) :
    T.comp (L.step M i).val.mor L.k = T.comp M.k t := by
  rw [(L.step M i).property]
  exact congrArg (fun w => T.comp M.k w)
    (M.hc.factor_uniq _ _ _ _ (L.trans M i).property.1
      (overIff.mp (L.trans M i).property.2) ht (overIff.mp ot))

theorem ident : (L.step L ((sliceCat S s).id A)).val = (fiberCat p s).id Y := by
  apply cancelK L.kc
  dsimp only [fiberCat]
  erw [L.rule L ((sliceCat S s).id A) (T.id L.d.ob) (T.comp_id _) (by
    rw [p.map_id]
    have aux (i j : S.Obj) (h : i = j) : OverEq h h (S.id i) (S.id j) := by cases h; rfl
    exact aux _ _ L.d.over), T.comp_id, T.id_comp]

theorem chain (j : SliceHom B C) (i : SliceHom A B) :
    (fiberCat p s).comp (M.step N j).val (L.step M i).val =
      (L.step N ((sliceCat S s).comp j i)).val := by
  apply cancelK L.kc
  dsimp only [fiberCat]
  rw [T.comp_assoc, (L.step M i).property, ← T.comp_assoc, (M.step N j).property,
    T.comp_assoc]
  exact (L.rule N _ _ (by rw [← T.comp_assoc, (M.trans N j).property.1,
    (L.trans M i).property.1]) (prod (M.trans N j).property.2 (L.trans M i).property.2)).symm

theorem commute (i : SliceHom A B) (e : FiberHom p Y X) (f : FiberHom p Z X)
    (he : T.comp e.mor L.k = L.h) (hf : T.comp f.mor M.k = M.h) :
    (fiberCat p s).comp f (L.step M i).val = e := by
  apply cancelK L.kc
  dsimp only [fiberCat]
  rw [T.comp_assoc, (L.step M i).property, ← T.comp_assoc, hf, (L.trans M i).property.1, he]
end Node


abbrev CF (p : Fun T S) (s : S.Obj) := Fun (sliceCat S s) (fiberCat p s)
abbrev EP (U : CF p s) (X : FiberObj p s) :=
  NatTrans U (Fun.const (sliceCat S s) (fiberCat p s) X)

structure Diagram {U : CF p s} (e : EP U X) where
  n : ∀ A : SliceObj S s, Node X A (U.obj A)
  ev : ∀ A, T.comp (e.app A).mor (n A).k = (n A).h
  arr : ∀ {A B : SliceObj S s} (i : SliceHom A B), U.map i = ((n A).step (n B) i).val

namespace Diagram
variable {U V : CF p s} {e : EP U X} {f : EP V X} (D : Diagram e) (H : Diagram f)

def nt : NatTrans U V where
  app A := ((D.n A).step (H.n A) ((sliceCat S s).id A)).val
  naturality := by
    intro A B i
    erw [H.arr i, D.arr i, Node.chain, Node.chain, (sliceCat S s).id_comp,
      (sliceCat S s).comp_id]

def iso : NatIso U V where
  hom := D.nt H
  inv := H.nt D
  hom_inv A := by
    dsimp only [nt]
    erw [Node.chain, (sliceCat S s).id_comp, Node.ident]
  inv_hom A := by
    dsimp only [nt]
    erw [Node.chain, (sliceCat S s).id_comp, Node.ident]

theorem compat (A : SliceObj S s) :
    (fiberCat p s).comp (f.app A) ((D.iso H).hom.app A) = e.app A :=
  Node.commute (D.n A) (H.n A) _ _ _ (D.ev A) (H.ev A)
end Diagram

variable (x₀ : FiberObj P.proj s)
def standard (A : SliceObj S s) : Node x₀ A (P.pfObj A.hom (P.pbObj A.hom x₀)) :=
  ⟨_, P.pbMor A.hom x₀, P.pfMor A.hom _, P.pbOver _ _, P.pfOver _ _,
    P.pbCart _ _, P.pfCocart _ _⟩

def coun : CF P.proj s where
  obj A := P.pfObj A.hom (P.pbObj A.hom x₀)
  map {A B} i := ((standard P x₀ A).step (standard P x₀ B) i).val
  map_id A := (standard P x₀ A).ident
  map_comp {A B C} j i := (Node.chain (standard P x₀ A) (standard P x₀ B)
    (standard P x₀ C) j i).symm

def ce : EP (coun P x₀) x₀ where
  app A := (eps P A.hom x₀).val
  naturality := by
    intro A B i
    refine ((fiberCat P.proj s).id_comp _).trans ?_
    exact (Node.commute (standard P x₀ A) (standard P x₀ B) i _ _
      (eps P A.hom x₀).property (eps P B.hom x₀).property).symm

theorem good : IsCounitFunctor P s x₀ (coun P x₀) (ce P x₀) :=
  ⟨fun _ => rfl, fun A => (eps P A.hom x₀).property,
    fun {A B} => Node.rule (standard P x₀ A) (standard P x₀ B)⟩


def chosen (A : SliceObj S s) {y : FiberObj P.proj s}
    (h : y = P.pfObj A.hom (P.pbObj A.hom x₀)) : Node x₀ A y where
  d := P.pbObj A.hom x₀
  h := P.pbMor A.hom x₀
  k := Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj A.hom x₀).ob w.ob)
    (P.pfMor A.hom (P.pbObj A.hom x₀)) h.symm
  ho := P.pbOver _ _
  ko := by subst y; exact P.pfOver _ _
  hc := P.pbCart _ _
  kc := by subst y; exact P.pfCocart _ _

theorem build {U : CF P.proj s} {e : EP U x₀}
    (h : IsCounitFunctor P s x₀ U e) :
    ∃ (q : ∀ A : SliceObj S s, U.obj A = P.pfObj A.hom (P.pbObj A.hom x₀))
      (D : Diagram e), ∀ A, D.n A = chosen P x₀ A (q A) := by
  obtain ⟨q, he, hm⟩ := h
  let n := fun A => chosen P x₀ A (q A)
  refine ⟨q, ⟨n, he, ?_⟩, fun _ => rfl⟩
  intro A B i
  apply cancelK (n A).kc
  exact (hm i _ ((n A).trans (n B) i).property.1
    ((n A).trans (n B) i).property.2).trans ((n A).step (n B) i).property.symm

variable {P} {Q : BicartFib S} (J : BicartMor P Q)

theorem combine {i j l m : S.Obj} {hi : i = j} {hl : l = m}
    {hj : j = a} {hm : m = b} {u : S.Hom i l} {v : S.Hom j m} {w : S.Hom a b}
    (h : OverEq hi hl u v) (k : OverEq hj hm v w) :
    OverEq (hi.trans hj) (hl.trans hm) u w := by
  cases hi; cases hl; cases hj; cases hm
  exact Eq.trans h k

variable {x₀ : FiberObj P.proj s} {y₀ : FiberObj P.proj s}
def mapped (L : Node x₀ A y₀) :
    Node ((fiberFun J s).obj x₀) A ((fiberFun J s).obj y₀) where
  d := (fiberFun J A.dom).obj L.d
  h := J.toFun.map L.h
  k := J.toFun.map L.k
  ho := combine (J.comm_map _) L.ho
  ko := combine (J.comm_map _) L.ko
  hc := J.preserves_cart _ L.hc
  kc := J.preserves_cocart _ L.kc

variable {U : CF P.proj s} {e : EP U x₀}
def me : EP (Fun.comp (fiberFun J s) U) ((fiberFun J s).obj x₀) where
  app A := (fiberFun J s).map (e.app A)
  naturality := by
    intro A B i
    refine ((fiberCat Q.proj s).id_comp _).trans ?_
    have h := e.naturality i
    have hh := ((fiberCat P.proj s).id_comp (e.app A)).symm.trans h
    exact (congrArg (fun t => (fiberFun J s).map t) hh).trans
      ((fiberFun J s).map_comp _ _)


def md (D : Diagram e) : Diagram (me J (e := e)) where
  n A := mapped J (D.n A)
  ev A := (J.toFun.map_comp _ _).symm.trans (congrArg (fun t => J.toFun.map t) (D.ev A))
  arr := by
    intro A B i
    let L := D.n A
    let M := D.n B
    let t := L.trans M i
    apply cancelK (mapped J L).kc
    change Q.total.comp (J.toFun.map (U.map i).mor) (J.toFun.map L.k) = _
    erw [D.arr i, ← J.toFun.map_comp]
    refine Eq.trans (congrArg (fun w => J.toFun.map w) (L.step M i).property) ?_
    rw [J.toFun.map_comp]
    exact ((mapped J L).rule (mapped J M) i (J.toFun.map t.val)
      ((J.toFun.map_comp _ _).symm.trans (congrArg (fun w => J.toFun.map w) t.property.1))
      (combine (J.comm_map _) t.property.2)).symm

theorem inverseOver {i j : S.Obj} {hi : i = s} {hj : j = s}
    {u : S.Hom i j} {v : S.Hom j i}
    (h : OverEq hi hj u (S.id s)) (k : S.comp v u = S.id i) :
    OverEq hj hi v (S.id s) := by
  cases hi; cases hj
  change u = S.id _ at h
  rw [h, S.comp_id] at k
  exact k

def restrictF (R : Fun T T) (h : ∀ i, p.obj (R.obj i) = p.obj i)
    (k : ∀ {i j} (u : T.Hom i j), OverEq (h i) (h j) (p.map (R.map u)) (p.map u))
    (s : S.Obj) : Fun (fiberCat p s) (fiberCat p s) where
  obj X := ⟨R.obj X.ob, (h X.ob).trans X.over⟩
  map u := ⟨R.map u.mor, combine (k _) u.over⟩
  map_id _ := ext (R.map_id _)
  map_comp _ _ := ext (R.map_comp _ _)

def restrictIso {R V : Fun T T} {h : ∀ i, p.obj (R.obj i) = p.obj i}
    {l : ∀ i, p.obj (V.obj i) = p.obj i}
    (k : ∀ {i j} (u : T.Hom i j), OverEq (h i) (h j) (p.map (R.map u)) (p.map u))
    (m : ∀ {i j} (u : T.Hom i j), OverEq (l i) (l j) (p.map (V.map u)) (p.map u))
    (I : NatIso R V)
    (w : ∀ i, OverEq (h i) (l i) (p.map (I.hom.app i)) (S.id (p.obj i)))
    (s : S.Obj) : NatIso (restrictF R h k s) (restrictF V l m s) where
  hom := {
    app X := ⟨I.hom.app X.ob, by
      have aux {i : S.Obj} (e : i = s) : OverEq e e (S.id i) (S.id s) := by cases e; rfl
      exact combine (w X.ob) (aux X.over)⟩
    naturality u := ext (I.hom.naturality u.mor) }
  inv := {
    app X := ⟨I.inv.app X.ob, by
      have aux {i : S.Obj} (e : i = s) : OverEq e e (S.id i) (S.id s) := by cases e; rfl
      apply inverseOver (combine (w X.ob) (aux X.over))
      erw [← p.map_comp, I.inv_hom, p.map_id]⟩
    naturality u := ext (I.inv.naturality u.mor) }
  hom_inv _ := ext (I.hom_inv _)
  inv_hom _ := ext (I.inv_hom _)


def eqv (E : BicartEquiv P Q) (s : S.Obj) : CatEquiv (fiberCat P.proj s) (fiberCat Q.proj s) where
  toFun := fiberFun E.toMor s
  invFun := fiberFun E.invMor s
  unitIso := restrictIso (R := Fun.id P.total) (V := Fun.comp E.invMor.toFun E.toMor.toFun) (p := P.proj) (h := fun _ => rfl)
    (l := fun i => (E.invMor.comm_obj (E.toMor.toFun.obj i)).trans (E.toMor.comm_obj i))
    (fun _ => rfl) (fun u => combine (E.invMor.comm_map _) (E.toMor.comm_map u))
    E.unitIso E.unit_over s
  counitIso := restrictIso (V := Fun.id Q.total) (R := Fun.comp E.toMor.toFun E.invMor.toFun) (p := Q.proj) (l := fun _ => rfl)
    (h := fun i => (E.toMor.comm_obj (E.invMor.toFun.obj i)).trans (E.invMor.comm_obj i))
    (fun u => combine (E.toMor.comm_map _) (E.invMor.comm_map u)) (fun _ => rfl)
    E.counitIso E.counit_over s


theorem castMap (A : SliceObj S s) {y : FiberObj P.proj s}
    (h : y = P.pfObj A.hom (P.pbObj A.hom x₀)) :
    Eq.ndrec (motive := fun w => Q.total.Hom (J.toFun.obj (P.pbObj A.hom x₀).ob)
      ((fiberFun J s).obj w).ob)
      (J.toFun.map (P.pfMor A.hom (P.pbObj A.hom x₀))) h.symm =
      (mapped J (chosen P x₀ A h)).k := by
  subst y
  rfl

end OMA.Aux_mo_415320
open OMA.Aux_mo_415320

theorem OMA.solution : type_of% @OMA.S_mo_415320.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S P a b r
    exact ⟨F P r, G P r, fun _ => rfl, fun _ => rfl, ⟨adj P r⟩⟩
  · intro S P s x
    refine ⟨⟨coun P x, ce P x, good P x⟩, ?_⟩
    intro U e V f h k
    obtain ⟨_, D, _⟩ := build P x h
    obtain ⟨_, H, _⟩ := build P x k
    exact ⟨D.iso H, D.compat H⟩
  · intro S P Q E s x U e V f h k
    obtain ⟨q, D, hd⟩ := build P x h
    obtain ⟨r, H, hh⟩ := build Q _ k
    let J := E.toMor
    refine ⟨⟨eqv E s, rfl⟩, (md J D).iso H, (md J D).compat H, ?_⟩
    intro Ψ hΨ A
    change Ψ.app A = ((mapped J (D.n A)).step (H.n A) ((sliceCat S s).id A)).val
    erw [hd A, hh A]
    let L := mapped J (chosen P x A (q A))
    let M := chosen Q ((fiberFun J s).obj x) A (r A)
    let i : SliceHom A A := (sliceCat S s).id A
    let t := L.trans M i
    apply cancelK L.kc
    have w := hΨ A (q A) (r A) t.val t.property.1 t.property.2
    erw [castMap J A (q A)] at w
    exact w.trans (L.step M i).property.symm

