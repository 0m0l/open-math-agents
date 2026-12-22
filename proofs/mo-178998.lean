import OMAStatements.S_mo_178998
import Mathlib

-- Problem: mo-178998
-- Upstream: https://mathoverflow.net/questions/178998
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_178998
open OMA.S_mo_178998

variable {C D : SmallCat} {F G : CatFunctor C D}

def side (F G : CatFunctor C D) : Bool → CatFunctor C D
  | false => F
  | true => G

def step (t : NatTrans F G) (a b : Bool) (h : a ≤ b) {x y : C.Obj}
    (f : C.Hom x y) : D.Hom ((side F G a).obj x) ((side F G b).obj y) :=
  match a, b, h with
  | false, false, _ => F.map f
  | true, true, _ => G.map f
  | false, true, _ => D.comp (G.map f) (t.app x)
  | true, false, h => by contradiction

lemma chain (t : NatTrans F G) (a b c : Bool) (h : a ≤ b) (k : b ≤ c)
    {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y) :
    D.comp (step t b c k g) (step t a b h f) = step t a c (le_trans h k) (C.comp g f) := by
  cases a <;> cases b <;> cases c <;> try contradiction
  · exact (F.map_comp g f).symm
  · exact (D.assoc (G.map g) (t.app y) (F.map f)).trans
      ((congrArg (D.comp (G.map g)) (t.naturality f).symm).trans
      ((D.assoc (G.map g) (G.map f) (t.app x)).symm.trans
      (congrArg (fun m => D.comp m (t.app x)) (G.map_comp g f).symm)))
  · exact (D.assoc (G.map g) (G.map f) (t.app x)).symm.trans
      (congrArg (fun m => D.comp m (t.app x)) (G.map_comp g f).symm)
  · exact (G.map_comp g f).symm

lemma same (t : NatTrans F G) (a : Bool) (x : C.Obj) :
    step t a a le_rfl (C.id x) = D.id ((side F G a).obj x) := by
  cases a
  · exact F.map_id _
  · exact G.map_id _

def bit {n} (u : MonoMap n 1) (i : Fin (n+1)) := decide ((u.fn i).val = 1)

lemma rising {n} (u : MonoMap n 1) (i j : Fin (n+1)) (h : i.val ≤ j.val) :
    bit u i ≤ bit u j := by
  have := u.monotone i j h
  simp [bit, Bool.le_iff_imp]
  omega

def prism (t : NatTrans F G) {n} (s : NerveSimplex C n) (u : MonoMap n 1) :
    NerveSimplex D n where
  vert i := (side F G (bit u i)).obj (s.vert i)
  edge i j h := step t _ _ (rising u i j h) (s.edge i j h)
  edge_id i := by
    rw [s.edge_id]
    exact same t _ _
  edge_comp i j k h l := by rw [chain, s.edge_comp]

def homot (t : NatTrans F G) : SimpHomotopy (nerveMap F) (nerveMap G) where
  hom := { app := fun p => prism t p.1 p.2, natural := fun _ _ => rfl }
  at_zero _ := rfl
  at_one _ := rfl

def liftEq (e : CatEquiv C D) : SimpHomotopyEquiv (nerve C) (nerve D) where
  toFun := nerveMap e.toFun
  invFun := nerveMap e.invFun
  left_inv := homot e.unitIso.inv
  right_inv := homot e.counitIso.hom

variable {X Y Z : SimpSet}

def transfer (e : SimpHomotopyEquiv X Y) (p : SimpMap Y Z) (q : SimpMap Z Y)
    (l : ∀ {n} (x : Y.obj n), q.app (p.app x) = x)
    (r : ∀ {n} (x : Z.obj n), p.app (q.app x) = x) : SimpHomotopyEquiv X Z where
  toFun := p.comp e.toFun
  invFun := e.invFun.comp q
  left_inv := {
    hom := e.left_inv.hom
    at_zero := by intro n x; simp only [e.left_inv.at_zero, SimpMap.comp, l]
    at_one := e.left_inv.at_one }
  right_inv := {
    hom := {
      app := fun x => p.app (e.right_inv.hom.app (q.app x.1, x.2))
      natural := by
        intro m n f x
        refine Eq.trans ?_ ((congrArg p.app (e.right_inv.hom.natural f (q.app x.1, x.2))).trans
          (p.natural f _))
        simp only [SimpProd, q.natural] }
    at_zero := by intro n x; rw [show _ = _ from congrArg p.app (e.right_inv.at_zero (q.app x))]; rfl
    at_one := by intro n x; exact (congrArg p.app (e.right_inv.at_one (q.app x))).trans (r x) }

def point (x : C.Obj) (n : Nat) : NerveSimplex C n where
  vert _ := x
  edge _ _ _ := C.id x
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := C.id_comp _

lemma term (e : CatEquiv C TerminalCat) : IsSimpContractible (nerve C) := by
  refine ⟨transfer (liftEq e) ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
    ⟨fun {_} _ => point (C := TerminalCat) PUnit.unit _, fun _ _ => rfl⟩ ?_ (fun _ => rfl)⟩
  intro n x
  cases x
  rfl

def splitN : SimpMap (nerve (ProdCat C D)) (SimpProd (nerve C) (nerve D)) where
  app s := (⟨fun i => (s.vert i).1, fun i j h => (s.edge i j h).1,
    fun i => congrArg Prod.fst (s.edge_id i),
    fun i j k h l => congrArg Prod.fst (s.edge_comp i j k h l)⟩,
    ⟨fun i => (s.vert i).2, fun i j h => (s.edge i j h).2,
    fun i => congrArg Prod.snd (s.edge_id i),
    fun i j k h l => congrArg Prod.snd (s.edge_comp i j k h l)⟩)
  natural _ _ := rfl

def joinN : SimpMap (SimpProd (nerve C) (nerve D)) (nerve (ProdCat C D)) where
  app s := ⟨fun i => (s.1.vert i, s.2.vert i),
    fun i j h => (s.1.edge i j h, s.2.edge i j h),
    fun i => Prod.ext (s.1.edge_id i) (s.2.edge_id i),
    fun i j k h l => Prod.ext (s.1.edge_comp i j k h l) (s.2.edge_comp i j k h l)⟩
  natural _ _ := rfl

structure Arrow (a b : Bool) where
  val : Bool
  bound : val ≤ a
  reach : a ≤ b

def interval (a b : Bool) : SmallCat where
  Obj := Arrow a b
  Hom x y := PLift (x.val ≤ y.val)
  id _ := ⟨le_rfl⟩
  comp g f := ⟨le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def model {T : Type} (r : T → Bool) : Strict2Cat where
  Obj := T
  Hom x y := interval (r x) (r y)
  id1 x := ⟨r x, le_rfl, le_rfl⟩
  hcompObj g f := ⟨g.val ⊓ f.val, le_trans inf_le_right f.bound, le_trans f.reach g.reach⟩
  hcompMap g f := ⟨inf_le_inf g.down f.down⟩
  hcomp_id _ _ := rfl
  hcomp_comp _ _ _ _ := rfl
  id1_hcompObj := by
    intro x y f
    cases f with
    | mk v h k => simp only [inf_eq_right.mpr (le_trans h k)]; rfl
  hcompObj_id1 := by
    intro x y f
    cases f with
    | mk v h k => simp only [inf_eq_left.mpr h]; rfl
  hcompObj_assoc := by
    intro w x y z h g f
    simp only [inf_assoc]; rfl

abbrev line := interval true true
def lo : line.Obj := ⟨false, by decide, le_rfl⟩
def hi : line.Obj := ⟨true, le_rfl, le_rfl⟩

lemma impossible (h : line.Hom hi lo) : False := by
  have k : true ≤ false := h.down
  contradiction

lemma contract : IsSimpContractible (nerve line) := by
  let K : CatFunctor line line :=
    ⟨fun _ => lo, fun _ => line.id lo, fun _ => rfl, fun _ _ => rfl⟩
  let t : NatTrans K (CatFunctor.id line) :=
    ⟨fun x => ⟨Bool.false_le x.val⟩, fun _ => rfl⟩
  exact ⟨{
    toFun := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
    invFun := ⟨fun _ => point (C := line) lo _, fun _ _ => rfl⟩
    left_inv := homot t
    right_inv := ⟨⟨fun _ => PUnit.unit, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩ }⟩

structure Thin (C : SmallCat) where
  arrow : ∀ x y, C.Hom x y
  uniq : ∀ {x y} (f g : C.Hom x y), f = g

def indiscrete (d : Thin D) (f : C.Obj → D.Obj) : CatFunctor C D where
  obj := f
  map _ := d.arrow _ _
  map_id _ := d.uniq _ _
  map_comp _ _ := d.uniq _ _

def uniqueIso (d : Thin D) (F G : CatFunctor C D) : NatIso F G where
  hom := ⟨fun _ => d.arrow _ _, fun _ => d.uniq _ _⟩
  inv := ⟨fun _ => d.arrow _ _, fun _ => d.uniq _ _⟩
  hom_inv _ := d.uniq _ _
  inv_hom _ := d.uniq _ _


structure Arr (x y : (Fin 3)) where
  val : Bool
  reach : x ≤ y
  low : x = 0 → val = false
  high : x = y → x ≠ 0 → val = true

def cat (x y : (Fin 3)) : SmallCat where
  Obj := Arr x y
  Hom a b := PLift (a.val ≤ b.val)
  id _ := ⟨le_rfl⟩
  comp g f := ⟨le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma arrExt {x y : (Fin 3)} {a b : Arr x y} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

def M : Strict2Cat where
  Obj := (Fin 3)
  Hom := cat
  id1 x := ⟨decide (x ≠ 0), le_rfl, by simp_all, by simp⟩
  hcompObj := by
    intro x y z g f
    refine ⟨g.val ⊓ f.val, le_trans f.reach g.reach, ?_, ?_⟩
    · intro h
      rw [f.low h]
      exact inf_eq_right.mpr (Bool.false_le _)
    · intro h k
      have l := f.reach
      have m := g.reach
      rw [f.high (by omega) k, g.high (by omega) (by omega)]
      rfl
  hcompMap g f := ⟨inf_le_inf g.down f.down⟩
  hcomp_id _ _ := rfl
  hcomp_comp _ _ _ _ := rfl
  id1_hcompObj := by
    intro x y f
    apply arrExt
    apply inf_eq_right.mpr
    by_cases h : y = 0
    · have := f.reach
      rw [f.low (by omega)]
      exact Bool.false_le _
    · simp [h]
  hcompObj_id1 := by
    intro x y f
    apply arrExt
    apply inf_eq_left.mpr
    by_cases h : x = 0
    · rw [f.low h]
      exact Bool.false_le _
    · simp [h]
  hcompObj_assoc := by
    intro w x y z h g f
    exact arrExt (inf_assoc h.val g.val f.val)

def arrow (b : Bool) : Arr 1 2 := ⟨b, by decide, by simp, by simp⟩
abbrev cones (x : (Fin 3)) := PseudoEqCat M x (A := (1 : Fin 3)) (B := (2 : Fin 3)) (arrow false) (arrow true)

lemma bottom {x : (Fin 3)} (p : (cones x).Obj) : x = 0 := by
  have h : (true ⊓ p.mor.val) ≤ (false ⊓ p.mor.val) := p.iso.inv.down
  have l : x ≤ (1 : (Fin 3)) := p.mor.reach
  by_contra k
  rw [p.mor.high (by omega) k] at h
  exact absurd h (by decide)

def coneThin (x : (Fin 3)) : Thin (cones x) where
  arrow p q := ⟨⟨by
    rw [p.mor.low (bottom p)]
    exact Bool.false_le _⟩, rfl⟩
  uniq f g := by
    obtain ⟨⟨a⟩, _⟩ := f
    obtain ⟨⟨b⟩, _⟩ := g
    rfl

def sourceThin (x : (Fin 3)) : Thin (cat x 0) where
  arrow p q := ⟨by
    have := p.reach
    rw [p.low (by omega)]
    exact Bool.false_le _⟩
  uniq f g := by cases f; cases g; rfl

def makeCone (x : (Fin 3)) (p : Arr x 0) : (cones x).Obj := by
  have := p.reach
  have hx : x = 0 := by omega
  subst x
  exact ⟨⟨false, by decide, fun _ => rfl, by simp⟩,
    ⟨⟨le_rfl⟩, ⟨le_rfl⟩, rfl, rfl⟩⟩

lemma pseudo : IsBicatPseudoEqualizer M (A := (1 : Fin 3)) (B := (2 : Fin 3)) (arrow false) (arrow true) (0 : Fin 3) := by
  intro x
  let c := sourceThin x
  let d := coneThin x
  exact ⟨{
    toFun := indiscrete (C := cat x 0) d (makeCone x)
    invFun := indiscrete (C := cones x) c (fun p =>
      ⟨false, le_of_eq (bottom p), fun _ => rfl, fun h k => (k h).elim⟩)
    unitIso := uniqueIso c _ _
    counitIso := uniqueIso d _ _ }⟩

def pathSimplex {n} (u : MonoMap n 1) : NerveSimplex (cat 1 2) n where
  vert i := arrow (bit u i)
  edge i j h := ⟨rising u i j h⟩
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := rfl

def post (b : Bool) := nerveMap (postcompFunctor M (1 : Fin 3)
  (A := (1 : Fin 3)) (B := (2 : Fin 3)) (arrow b))

def witness : HoEqSimplex (post false) (post true) 0 where
  base := point (C := cat 1 1) (M.id1 (1 : Fin 3)) 0
  path _ u := pathSimplex u
  path_nat _ _ _ := rfl
  path_zero _ := rfl
  path_one _ := rfl

lemma failure : ¬ IsInftyEqualizer M (A := (1 : Fin 3)) (B := (2 : Fin 3))
    (arrow false) (arrow true) (0 : Fin 3) := by
  intro h
  obtain ⟨e⟩ := h (1 : Fin 3)
  have k : (1 : Fin 3) ≤ 0 := ((e.invFun.app witness).vert 0).reach
  exact absurd k (by decide)

abbrev single := model (fun _ : Unit => true)

lemma noInitial (i : single.Obj) : ¬ IsBicatInitial single i := by
  intro h
  obtain ⟨e⟩ := h i
  exact impossible (line.comp (e.unitIso.inv.app lo) (e.unitIso.hom.app hi))

end OMA.Aux_mo_178998

open OMA.S_mo_178998 OMA.Aux_mo_178998

theorem OMA.solution : type_of% @OMA.S_mo_178998.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C I h X
    exact term (h X).some
  · intro C A B P a b h X
    obtain ⟨e, _⟩ := h X
    exact ⟨transfer (liftEq e) splitN joinN (fun _ => rfl) (fun _ => rfl)⟩
  · refine ⟨single, ?_, ⟨(), fun _ => contract⟩, noInitial⟩
    intro h
    obtain ⟨i⟩ := @h () () lo hi ⟨by decide⟩
    exact impossible i.inv
  · refine ⟨M, (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), arrow false, arrow true, ?_, pseudo, failure⟩
    intro h
    obtain ⟨i⟩ := @h (1 : Fin 3) (2 : Fin 3) (arrow false) (arrow true) ⟨by decide⟩
    have k : true ≤ false := i.inv.down
    contradiction
