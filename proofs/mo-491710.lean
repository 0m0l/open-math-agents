import OMAStatements.S_mo_491710
import Mathlib

-- Problem: mo-491710
-- Upstream: https://mathoverflow.net/questions/491710
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_491710
open OMA.S_mo_491710
variable {A B S : Cat} (E : LeftFib S)

abbrev Fib (s : S.Obj) := {e : E.E.Obj // E.proj.obj e = s}

def Above {s t : S.Obj} (u : S.Hom s t) (x : Fib E s) (y : Fib E t)
    (m : E.E.Hom x.val y.val) := castHom x.property y.property (E.proj.map m) = u

def act {s t : S.Obj} (u : S.Hom s t) (x : Fib E s) : Fib E t :=
  let L := E.lift x.val (castHom x.property.symm rfl u)
  ⟨L.tgt, L.tgt_eq⟩

lemma graph {s t : S.Obj} (u : S.Hom s t) (x : Fib E s) (y : Fib E t) :
    act E u x = y ↔ ∃ m, Above E u x y m := by
  rcases x with ⟨e,rfl⟩
  constructor
  · rintro rfl
    exact ⟨(E.lift e u).mor, (E.lift e u).mor_eq⟩
  · rintro ⟨m,h⟩
    exact congrArg (fun L : OpLift E.proj e u => (⟨L.tgt,L.tgt_eq⟩ : Fib E t))
      (E.lift_uniq e u ⟨y.val,y.property,m,h⟩).symm

lemma faithful {x y : E.E.Obj} {m n : E.E.Hom x y}
    (h : E.proj.map m = E.proj.map n) : m = n := by
  have q := (E.lift_uniq x (E.proj.map n) ⟨y,rfl,m,h⟩).trans
    (E.lift_uniq x (E.proj.map n) ⟨y,rfl,n,rfl⟩).symm
  have z := congrArg (fun L : OpLift E.proj x (E.proj.map n) =>
    (⟨L.tgt,L.mor⟩ : Σ t, E.E.Hom x t)) q
  exact eq_of_heq (Sigma.mk.inj z).2

lemma aboveId {s : S.Obj} (x : Fib E s) : Above E (S.id s) x x (E.E.id x.val) := by
  rcases x with ⟨e,rfl⟩
  exact E.proj.map_id e

lemma aboveComp {s t r : S.Obj} {u : S.Hom s t} {v : S.Hom t r}
    {x : Fib E s} {y : Fib E t} {z : Fib E r}
    {m : E.E.Hom x.val y.val} {n : E.E.Hom y.val z.val}
    (hn : Above E v y z n) (hm : Above E u x y m) :
    Above E (S.comp v u) x z (E.E.comp n m) := by
  rcases x with ⟨a,rfl⟩
  rcases y with ⟨b,rfl⟩
  rcases z with ⟨c,rfl⟩
  exact (E.proj.map_comp n m).trans (congrArg₂ S.comp hn hm)

lemma unique {s t : S.Obj} {u : S.Hom s t} {x : Fib E s} {y : Fib E t}
    {m n : E.E.Hom x.val y.val} (h : Above E u x y m) (k : Above E u x y n) : m = n := by
  rcases x with ⟨a,rfl⟩
  rcases y with ⟨b,rfl⟩
  exact faithful E (h.trans k.symm)

def st : Diagram S TypeCat where
  obj := Fib E
  map := act E
  map_id s := by
    funext x
    exact (graph E _ x x).mpr ⟨_,aboveId E x⟩
  map_comp v u := by
    funext x
    obtain ⟨m,hm⟩ := (graph E u x _).mp rfl
    obtain ⟨n,hn⟩ := (graph E v (act E u x) _).mp rfl
    exact (graph E _ x _).mpr ⟨_,aboveComp E hn hm⟩

variable (g : Functor B S)

def encode (l : LiftOver g E) : typeLimObj ((st E).precomp g) :=
  ⟨fun b => ⟨l.obj b,l.obj_eq b⟩, fun u =>
    (graph E (g.map u) _ _).mpr ⟨l.map u,l.map_proj u⟩⟩

lemma encBij : Function.Bijective (encode E g) := by
  constructor
  · intro l k h
    have q : l.obj = k.obj := funext fun b => congrArg
      (fun z : typeLimObj ((st E).precomp g) => (z.val b).val) h
    cases l with | mk a ha m mi mc mp =>
      cases k with | mk b hb n ni nc np =>
        change a = b at q
        subst b
        have eq : @m = @n := by
          funext i j u
          exact unique E (x := ⟨a i,ha i⟩) (y := ⟨a j,ha j⟩) (u := g.map u) (mp u) (np u)
        subst n
        rfl
  · intro z
    let x : ∀ b, Fib E (g.obj b) := z.val
    have ex : ∀ {i j : B.Obj} (u : B.Hom i j), ∃ m, Above E (g.map u) (x i) (x j) m :=
      fun u => (graph E _ _ _).mp (z.property u)
    choose m hm using @ex
    refine ⟨⟨fun b => (x b).val, fun b => (x b).property, fun {i j} => @m i j,
      ?_, ?_, fun {i j} => @hm i j⟩, rfl⟩
    · intro b
      apply unique E (@hm b b (B.id b))
      rw [g.map_id]
      exact aboveId E _
    · intro i j k v u
      apply unique E (@hm i k (B.comp v u))
      rw [g.map_comp]
      exact aboveComp E (@hm j k v) (@hm i j u)

variable (D : Diagram S TypeCat)

def total : Cat where
  Obj := Σ s : S.Obj, D.obj s
  Hom x y := {u : S.Hom x.1 y.1 // D.map u x.2 = y.2}
  id x := ⟨S.id x.1, by rw [D.map_id]; rfl⟩
  comp := fun {x y z} v u => ⟨S.comp v.val u.val, by
    rw [D.map_comp]
    change D.map v.val (D.map u.val x.2) = z.2
    rw [u.property,v.property]⟩
  id_comp u := Subtype.ext (S.id_comp u.val)
  comp_id u := Subtype.ext (S.comp_id u.val)
  assoc h v u := Subtype.ext (S.assoc h.val v.val u.val)

def proj : Functor (total D) S where
  obj x := x.1
  map u := u.val
  map_id _ := rfl
  map_comp _ _ := rfl

def elements : LeftFib S where
  E := total D
  proj := proj D
  lift := fun x {s} u => ⟨⟨s,D.map u x.2⟩,rfl,⟨u,rfl⟩,rfl⟩
  lift_uniq := by
    rintro x s u ⟨⟨t,y⟩,rfl,⟨v,h⟩,rfl⟩
    change S.Hom x.1 t at v
    change D.map v x.2 = y at h
    subst y
    rfl

def readFib {s : S.Obj} (x : Fib (elements D) s) : D.obj s :=
  Eq.rec (motive := fun i _ => (D.obj i : Type)) x.val.2 x.property

lemma readAct {s t : S.Obj} (u : S.Hom s t) (x : Fib (elements D) s) :
    D.map u (readFib D x) = readFib D (act (elements D) u x) := by
  rcases x with ⟨⟨i,a⟩,rfl⟩
  rfl

def readLim (z : typeLimObj ((st (elements D)).precomp g)) : typeLimObj (D.precomp g) :=
  ⟨fun i => readFib D (z.val i), fun {i _} u =>
    (readAct D (g.map u) (z.val i)).trans (congrArg (readFib D) (z.property u))⟩

lemma readBij : Function.Bijective (readLim g D) := by
  have inj : ∀ {s : S.Obj}, Function.Injective (@readFib S D s) := by
    rintro s ⟨⟨i,a⟩,rfl⟩ ⟨⟨j,b⟩,h⟩
    change j = i at h
    subst j
    intro q
    change a = b at q
    subst b
    rfl
  constructor
  · intro x y h
    exact Subtype.ext (funext fun i => inj (congrArg
      (fun z : typeLimObj (D.precomp g) => z.val i) h))
  · intro z
    refine ⟨⟨fun i => ⟨⟨g.obj i,z.val i⟩,rfl⟩,?_⟩,rfl⟩
    intro i j u
    apply inj
    exact (readAct D (g.map u) _).symm.trans (z.property u)

lemma bij {X Y : Type} {p : X → Y} : IsBijective p ↔ Function.Bijective p := by
  constructor
  · rintro ⟨q,h,k⟩
    exact ⟨Function.LeftInverse.injective h,Function.RightInverse.surjective k⟩
  · intro h
    let e := Equiv.ofBijective p h
    exact ⟨e.symm,e.left_inv,e.right_inv⟩

lemma transfer {X Y U V : Type} {p : X → Y} {q : U → V} {a : X → U} {b : Y → V}
    (ha : Function.Bijective a) (hb : Function.Bijective b)
    (comm : ∀ x, b (p x) = q (a x)) : Function.Bijective p ↔ Function.Bijective q := by
  constructor
  · intro hp
    have h := hb.comp hp
    rw [show b ∘ p = q ∘ a from funext comm] at h
    exact ⟨fun x y => by
      obtain ⟨i,rfl⟩ := ha.2 x
      obtain ⟨j,rfl⟩ := ha.2 y
      exact fun e => congrArg a (h.1 e), fun v => by
        obtain ⟨i,hi⟩ := h.2 v
        exact ⟨a i,hi⟩⟩
  · intro hq
    have h := hq.comp ha
    rw [show q ∘ a = b ∘ p from (funext comm).symm] at h
    exact ⟨fun _ _ e => h.1 (congrArg b e), fun y => by
      obtain ⟨i,hi⟩ := h.2 (b y)
      exact ⟨i,hb.1 hi⟩⟩

def Restr (f : Functor A B) (k : Functor B S) :=
  ∀ p : Diagram S TypeCat, Function.Bijective (typeLimRes f (p.precomp k))

variable (f : Functor A B)

lemma cov : CovariantEquiv f g ↔ Restr f g := by
  constructor
  · intro h p
    exact (transfer ((readBij g p).comp (encBij (elements p) g))
      ((readBij (g.comp f) p).comp (encBij (elements p) (g.comp f)))
      (p := fun l : LiftOver g (elements p) => l.precomp f)
      (q := typeLimRes f (p.precomp g)) (fun _ => rfl)).mp (bij.mp (h _))
  · intro h F
    exact bij.mpr ((transfer (encBij F g) (encBij F (g.comp f))
      (p := fun l : LiftOver g F => l.precomp f)
      (q := typeLimRes f ((st F).precomp g)) (fun _ => rfl)).mpr (h _))

def canonical : Cone D (typeLimObj D) where
  leg i x := x.val i
  comm u := funext fun x => x.property u

lemma universal : IsLimitCone (canonical D) := by
  intro W d
  refine ⟨fun w => ⟨fun i => d.leg i w, fun u => congrFun (d.comm u) w⟩,
    fun _ => rfl, ?_⟩
  intro v hv
  funext w
  exact Subtype.ext (funext fun i => congrFun (hv i) w)

lemma fromType (h : TypeLimitPreserved f g) : Restr f g := by
  intro p
  let d := p.precomp g
  have H := h p _ _ (universal d)
  obtain ⟨u,hu,_⟩ := H _ (canonical (d.precomp f))
  apply bij.mp
  refine ⟨u,?_,fun z => Subtype.ext (funext fun i => congrFun (hu i) z)⟩
  intro z
  obtain ⟨w,_,hw⟩ := H _ ((canonical d).whisker f)
  have he : (fun x => u (typeLimRes f d x)) = (fun x : typeLimObj d => x) :=
    (hw _ (fun i => funext fun x => congrFun (hu i) (typeLimRes f d x))).trans
      (hw (fun x => x) (fun _ => rfl)).symm
  exact congrFun he z

variable {C : LocSmallCat}

def homD (p : Diagram S C) (W : C.Obj) : Diagram S TypeCat where
  obj i := C.Hom W (p.obj i)
  map u x := C.comp (p.map u) x
  map_id i := by
    funext x
    rw [p.map_id]
    exact C.id_comp x
  map_comp v u := by
    funext x
    rw [p.map_comp]
    exact C.assoc _ _ _

lemma toAll (h : Restr f g) : AllCatLimitPreserved f g := by
  intro T p L c hc W d
  let q := (homD p W).precomp g
  let z : typeLimObj (q.precomp f) := ⟨d.leg,fun u => d.comm u⟩
  obtain ⟨x,hx⟩ := (h (homD p W)).2 z
  obtain ⟨u,hu,uniq⟩ := hc W ⟨x.val,fun v => x.property v⟩
  refine ⟨u,fun i => (hu (f.obj i)).trans
    (congrArg (fun y : typeLimObj (q.precomp f) => y.val i) hx),?_⟩
  intro v hv
  let y : typeLimObj q := ⟨fun i => T.comp (c.leg i) v, fun a =>
    (T.assoc _ _ _).symm.trans (congrArg (fun m => T.comp m v) (c.comm a))⟩
  have eq : y = x := (h (homD p W)).1
    ((show typeLimRes f q y = z from Subtype.ext (funext hv)).trans hx.symm)
  exact uniq v (fun i => congrArg (fun t : typeLimObj q => t.val i) eq)

def start (i : arrowCat.Obj) : arrowCat.Hom false i := PLift.up (Or.inl rfl)

lemma initial : CovariantEquiv arrowInit (Functor.id arrowCat) := by
  apply (cov _ _).mpr
  intro p
  apply bij.mp
  refine ⟨fun z => ⟨fun i => p.map (start i) (z.val ()),?_⟩,?_,?_⟩
  · intro i j u
    change p.map u (p.map (start i) (z.val ())) = p.map (start j) (z.val ())
    exact (congrFun (p.map_comp u (start i)) (z.val ())).symm
  · intro z
    exact Subtype.ext (funext fun i => z.property (start i))
  · intro z
    apply Subtype.ext
    funext i
    cases i
    exact z.property ()

def fromEnd : Diagram arrowCat TypeCat where
  obj i := arrowCat.Hom true i
  map u x := arrowCat.comp u x
  map_id _ := funext fun x => arrowCat.id_comp x
  map_comp v u := funext fun x => arrowCat.assoc v u x

lemma terminal : ¬ CovariantEquiv arrowTerm (Functor.id arrowCat) := by
  intro h
  have H := ((cov _ _).mp h fromEnd).2
  obtain ⟨z,_⟩ := H ⟨fun _ => arrowCat.id true,fun _ => rfl⟩
  have bad : true = false ∨ false = true := (z.val false).down
  simp at bad

end OMA.Aux_mo_491710

open OMA.S_mo_491710 OMA.Aux_mo_491710 in
theorem OMA.solution : type_of% @OMA.S_mo_491710.main := by
  refine ⟨?_,?_,initial,terminal⟩
  · intro A B S f g
    have a : AllCatLimitPreserved f g → TypeLimitPreserved f g := fun h => h TypeCat
    exact ⟨(cov g f).trans ⟨toAll g f,fun h => fromType g f (a h)⟩,
      a,fun h => toAll g f (fromType g f h)⟩
  · intro S E
    refine ⟨st E,?_⟩
    intro A B f g
    exact ⟨encode E g,encode E (g.comp f),bij.mpr (encBij E g),
      bij.mpr (encBij E (g.comp f)),fun _ => rfl⟩
