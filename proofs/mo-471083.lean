import OMAStatements.S_mo_471083
import Mathlib

-- Problem: mo-471083
-- Upstream: https://mathoverflow.net/questions/471083
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_471083
namespace OMA.Aux_mo_471083
variable {k : KField} {C : Site} {G : GroupSheaf C}

theorem uniqueInv (H : Grp) (a b : H.Carrier) (h : H.mul a b = H.one) :
    H.inv a = b := by
  calc
    _ = H.mul (H.inv a) (H.mul a b) := by erw [h, H.mul_one]
    _ = b := by erw [← H.mul_assoc, H.inv_mul, H.one_mul]

theorem ii (H : Grp) (a : H.Carrier) : H.inv (H.inv a) = a :=
  uniqueInv H _ _ (H.inv_mul a)
theorem io (H : Grp) : H.inv H.one = H.one := uniqueInv H _ _ (H.one_mul _)
theorem im (H : Grp) (a b : H.Carrier) :
    H.inv (H.mul a b) = H.mul (H.inv b) (H.inv a) := by
  apply uniqueInv
  erw [H.mul_assoc, ← H.mul_assoc b, H.mul_inv, H.one_mul, H.mul_inv]
theorem mi {U V} (f : C.Hom U V) (a : (G.obj V).Carrier) :
    (G.obj U).inv (G.map f a) = G.map f ((G.obj V).inv a) := by
  apply uniqueInv
  erw [← G.map_mul, (G.obj V).mul_inv, G.map_one]

def liftF (G : GroupSheaf C) {U V} (f : C.Hom U V) : (stackSite C G).Hom U V :=
  (f, (G.obj U).one)
def vert (G : GroupSheaf C) (U) (g : (G.obj U).Carrier) : (stackSite C G).Hom U U :=
  (C.id U, g)
theorem fact {U V} (f : C.Hom U V) (g : (G.obj U).Carrier) :
    (stackSite C G).comp (liftF G f) (vert G U g) = (f,g) := by
  simp only [stackSite, liftF, vert, C.comp_id, G.map_one, Grp.one_mul]

def restrictS (F : VectSheaf k (stackSite C G)) : VectSheaf k C where
  obj := F.obj
  map := fun f => F.map (liftF G f)
  map_id := F.map_id
  map_comp := by
    intro U V W g f x
    erw [← F.map_comp]
    simp only [liftF, stackSite, G.map_one, Grp.one_mul]
  map_add := fun f => F.map_add (liftF G f)
  map_smul := fun f => F.map_smul (liftF G f)
  sheaf := by
    intro U c s h
    apply F.sheaf U c s
    intro i j W p q he
    change C.Obj at W
    obtain ⟨f,a⟩ := p
    obtain ⟨g,b⟩ := q
    simp only [stackSite, Prod.mk.injEq] at he
    erw [G.map_one, G.map_one, Grp.one_mul, Grp.one_mul] at he
    obtain ⟨hh,rfl⟩ := he
    have d := congrArg (F.map (vert G W a)) (h i j W f g hh)
    erw [← F.map_comp, ← F.map_comp, fact, fact] at d
    exact d

def forward (F : VectSheaf k (stackSite C G)) : EquivSheaf k C G where
  base := restrictS F
  act := fun U g => F.map (vert G U ((G.obj U).inv g))
  act_one := by
    intro U x
    erw [io]
    exact F.map_id U x
  act_mul := by
    intro U g h x
    erw [← F.map_comp, im]
    simp only [stackSite, vert, C.id_comp, G.map_id]
    rfl
  act_add := fun U g => F.map_add (vert G U ((G.obj U).inv g))
  act_smul := fun U g => F.map_smul (vert G U ((G.obj U).inv g))
  act_nat := by
    intro U V f g x
    change F.map (liftF G f) _ = F.map _ (F.map (liftF G f) x)
    erw [← F.map_comp, ← F.map_comp, fact, mi]
    simp only [stackSite, vert, liftF, C.id_comp, Grp.mul_one]

def back (E : EquivSheaf k C G) : VectSheaf k (stackSite C G) where
  obj := E.base.obj
  map := fun {U _} p x => E.act U ((G.obj U).inv p.2) (E.base.map p.1 x)
  map_id := by simp only [stackSite, io, E.act_one, E.base.map_id, implies_true]
  map_comp := by
    intro U V W p q x
    erw [im, mi, E.act_mul, E.base.map_comp, E.act_nat]
  map_add := by intros; erw [E.base.map_add, E.act_add]
  map_smul := by intros; erw [E.base.map_smul, E.act_smul]
  sheaf := by
    intro U c s h
    simp only [stackSite, io, E.act_one]
    apply E.base.sheaf U c s
    intro i j W f g he
    have d := h i j W (liftF G f) (liftF G g) (by
      simp only [stackSite, liftF, he, G.map_one])
    simp only [liftF, io, E.act_one] at d
    exact d

theorem decomp (F : VectSheaf k (stackSite C G)) {U V} (f : C.Hom U V)
    (g : (G.obj U).Carrier) (x : (F.obj V).Carrier) :
    F.map (f,g) x = (forward F).act U ((G.obj U).inv g) ((restrictS F).map f x) := by
  change _ = F.map (vert G U _) (F.map (liftF G f) x)
  erw [ii, ← F.map_comp, fact]

def fh {A B : VectSheaf k (stackSite C G)} (p : VectSheafHom A B) :
    EquivSheafHom (forward A) (forward B) where
  toBase := ⟨p.app,p.app_add,p.app_smul,fun f => p.nat (liftF G f)⟩
  equiv := fun U g => p.nat (vert G U ((G.obj U).inv g))

def bh {A B : EquivSheaf k C G} (p : EquivSheafHom A B) :
    VectSheafHom (back A) (back B) where
  app := p.toBase.app
  app_add := p.toBase.app_add
  app_smul := p.toBase.app_smul
  nat := by
    intro U V f x
    erw [p.equiv, p.toBase.nat]
    rfl

theorem veq {S : Site} (A B : VectSheaf k S) (h : A.obj = B.obj) (d : HEq (@A.map) (@B.map)) : A = B := by
  cases A; cases B; cases h; cases d; rfl

theorem bf (F : VectSheaf k (stackSite C G)) : back (forward F) = F := by
  have h : @(back (forward F)).map = @F.map := by
    funext U V p x
    exact (decomp F p.1 p.2 x).symm
  exact veq _ _ rfl (heq_of_eq h)

theorem eeq (A B : EquivSheaf k C G) (h : A.base = B.base) (d : HEq A.act B.act) : A = B := by
  cases A; cases B; cases h; cases d; rfl

theorem fb (E : EquivSheaf k C G) : forward (back E) = E := by
  apply eeq
  · refine veq _ _ ?_ ?_
    · rfl
    apply heq_of_eq
    funext U V f x
    change E.act U ((G.obj U).inv (G.obj U).one) (E.base.map f x) = _
    rw [io, E.act_one]
  · apply heq_of_eq
    funext U g x
    change E.act U ((G.obj U).inv ((G.obj U).inv g)) (E.base.map (C.id U) x) = _
    erw [ii, E.base.map_id]

theorem fullF {A B : VectSheaf k (stackSite C G)} (p : EquivSheafHom (forward A) (forward B)) :
    ∃ q : VectSheafHom A B, fh q = p := by
  refine ⟨⟨p.toBase.app,p.toBase.app_add,p.toBase.app_smul,?_⟩,rfl⟩
  intro U V f x
  obtain ⟨a,b⟩ := f
  erw [decomp A, decomp B, p.equiv, p.toBase.nat]
  rfl

theorem faithfulF {A B : VectSheaf k (stackSite C G)} (p q : VectSheafHom A B)
    (h : fh p = fh q) : p = q := by
  have d : p.app = q.app := congrArg (fun z => z.toBase.app) h
  cases p; cases q; cases d; rfl

variable (R : KAlg k) {n m : Nat}

theorem az (x : R.Carrier) : R.add x R.zero = x := by rw [R.add_comm,R.zero_add]
theorem mz (x : R.Carrier) : R.mul x R.zero = R.zero := by
  let y := R.mul x R.zero
  have h : y = R.add y y := by unfold y; rw [← R.left_distrib, R.zero_add]
  calc
    _ = R.add y (R.add y (R.neg y)) := by rw [R.add_neg,az]
    _ = _ := by rw [← R.add_assoc, ← h, R.add_neg]

theorem sumMap (S : KAlg k) (f : R.Carrier → S.Carrier)
    (ha : ∀ a b, f (R.add a b) = S.add (f a) (f b)) (v : Fin n → R.Carrier) :
    f (finSum R v) = finSum S (fun i => f (v i)) := by
  induction n with
  | zero =>
    have h := ha R.zero R.zero
    rw [R.zero_add] at h
    let y := f R.zero
    change y = S.zero
    calc
      _ = S.add y (S.add y (S.neg y)) := by rw [S.add_neg,az]
      _ = _ := by rw [← S.add_assoc, ← h, S.add_neg]
  | succ n ih => rw [finSum,finSum,ha,ih]

theorem plusSum (v w : Fin n → R.Carrier) :
    finSum R (fun i => R.add (v i) (w i)) = R.add (finSum R v) (finSum R w) := by
  induction n with
  | zero => exact (R.zero_add _).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => v i.castSucc) (fun i => w i.castSucc), R.add_assoc,
      ← R.add_assoc _ (v _), R.add_comm _ (v _), R.add_assoc, R.add_assoc]

theorem zeroSum : finSum R (n := n) (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum,ih,R.zero_add]

theorem switchSum (f : Fin m → Fin n → R.Carrier) :
    finSum R (fun i => finSum R (f i)) = finSum R (fun j => finSum R (fun i => f i j)) := by
  induction m with
  | zero => exact (zeroSum R).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), plusSum]

theorem delta (v : Fin n → R.Carrier) (i : Fin n) :
    finSum R (fun j => R.mul (kron R i j) (v j)) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [finSum]
    induction i using Fin.lastCases with
    | last =>
      simp only [kron, show ∀ j : Fin n, Fin.last n ≠ j.castSucc from fun j => (Fin.castSucc_ne_last j).symm, ↓reduceIte, show (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)) = Fin.last n from rfl,
        R.one_mul, show ∀ x, R.mul R.zero x = R.zero from fun x => (R.mul_comm _ _).trans (mz R x),zeroSum,R.zero_add]
    | cast i =>
      have d := ih (fun j => v j.castSucc) i
      unfold kron at *
      simp only [Fin.castSucc_inj, show (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)) = Fin.last n from rfl,
        Fin.castSucc_ne_last, ↓reduceIte, d]
      rw [R.mul_comm R.zero,mz,az]

theorem assocMV (A B : Fin n → Fin n → R.Carrier) (v : Fin n → R.Carrier) (i : Fin n) :
    matVec R (matMul R A B) v i = matVec R A (matVec R B v) i := by
  unfold matVec matMul
  have right (x : R.Carrier) (u : Fin n → R.Carrier) :
      R.mul (finSum R u) x = finSum R (fun j => R.mul (u j) x) := by
    rw [R.mul_comm, sumMap R R _ (R.left_distrib x)]
    exact congrArg (finSum R) (funext fun j => R.mul_comm _ _)
  simp only [right, R.mul_assoc, sumMap R R _ (R.left_distrib _)]
  exact switchSum R (fun j r => R.mul (A i r) (R.mul (B r j) (v j)))

theorem scalarMV (A : Fin n → Fin n → R.Carrier) (r : R.Carrier)
    (v : Fin n → R.Carrier) (i : Fin n) :
    matVec R A (fun j => R.mul r (v j)) i = R.mul r (matVec R A v i) := by
  unfold matVec
  rw [sumMap R R _ (R.left_distrib r)]
  apply congrArg (finSum R)
  funext j
  rw [← R.mul_assoc, R.mul_comm _ r, R.mul_assoc]

variable {O : AlgSheaf k C}
def rep (ρ : AlgRep k C O G n) : EquivSheaf k C G where
  base := freeVectSheaf k C O n
  act := fun U g v => matVec (O.obj U) (ρ.mat U g) v
  act_one := by
    intro U x
    funext i
    unfold matVec
    simp only [ρ.mat_one]
    exact delta _ _ _
  act_mul := by
    intro U g h x
    rw [show ρ.mat U ((G.obj U).mul g h) = matMul (O.obj U) (ρ.mat U g) (ρ.mat U h) from
      funext fun i => funext fun j => ρ.mat_mul U g h i j]
    exact funext (assocMV _ _ _ _)
  act_add := by
    intro U g x y
    funext i
    simp only [freeVectSheaf, freeVect, matVec, KAlg.left_distrib]
    exact plusSum _ _ _
  act_smul := by
    intro U g a x
    funext i
    let S := O.obj U
    have d (b c : S.Carrier) : S.mul b (S.smul a c) = S.smul a (S.mul b c) := by
      rw [S.mul_comm, S.smul_mul_assoc, S.mul_comm c]
    unfold S at d
    simp only [freeVectSheaf, freeVect, matVec, d, sumMap _ _ _ ((O.obj U).smul_add a)]
  act_nat := by
    intro U V f g x
    funext i
    simp only [freeVectSheaf, matVec, sumMap _ _ _ (O.map_add f), O.map_mul, ρ.mat_nat]

theorem qcEq (ρ : AlgRep k C O G n) (E : EquivSheaf k C G)
    (h : IsQCohSheaf k C O G n ρ E) : E = rep ρ := by
  obtain ⟨hb,ha⟩ := h
  apply eeq _ _ hb
  exact HEq.trans (by clear ha; generalize freeVectSheaf k C O n = B at hb ⊢; cases hb; rfl :
    HEq E.act (Eq.rec (motive := fun b _ => ∀ U, (G.obj U).Carrier → (b.obj U).Carrier → (b.obj U).Carrier)
      E.act hb)) (heq_of_eq ha)

theorem addZero {A B : VectSpace k} (f : A.Carrier → B.Carrier)
    (h : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have d := h A.zero A.zero
  rw [A.zero_add] at d
  let y := f A.zero
  calc
    _ = B.add y (B.add y (B.neg y)) := by rw [B.add_neg,B.add_comm,B.zero_add]
    _ = _ := by rw [← B.add_assoc, ← d, B.add_neg]

theorem smz (A : VectSpace k) (a : k.Carrier) : A.smul a A.zero = A.zero :=
  addZero (A := A) (B := A) _ (A.smul_add a)

def zeroHom (A B : EquivSheaf k C G) : EquivSheafHom A B where
  toBase := {
    app := fun U _ => (B.base.obj U).zero
    app_add := fun U _ _ => ((B.base.obj U).zero_add _).symm
    app_smul := fun _ a _ => (smz _ a).symm
    nat := fun f _ => (addZero (A := B.base.obj _) (B := B.base.obj _) _ (B.base.map_add f)).symm }
  equiv := fun U g _ => (addZero (A := B.base.obj U) (B := B.base.obj U) _ (B.act_add U g)).symm

inductive Arr : Bool → Bool → Type
  | ident (b) : Arr b b
  | up : Arr false true

def compose : {a b c : Bool} → Arr b c → Arr a b → Arr a c
  | _, _, _, .ident _, f => f
  | _, _, _, .up, .ident _ => .up

def site : Site where
  Obj := Bool
  Hom := Arr
  id := Arr.ident
  comp := compose
  id_comp := by intros; rfl
  comp_id := by intro _ _ f; cases f <;> rfl
  comp_assoc := by intro _ _ _ _ h g f; cases h <;> cases g <;> cases f <;> rfl
  Cover := fun _ => Empty
  CoverIdx := fun c => nomatch c
  coverObj := fun c => nomatch c
  coverMap := fun c => nomatch c

def two : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_inv := by intro a; cases a <;> rfl
  inv_mul := by intro a; cases a <;> rfl

def groups : GroupSheaf site where
  obj := fun _ => two
  map := fun _ x => x
  map_id := by intros; rfl
  map_comp := by intros; rfl
  map_one := by intros; rfl
  map_mul := by intros; rfl
  sheaf := fun _ c => nomatch c

variable (k)
def pairAlg : KAlg k where
  Carrier := Bool → k.Carrier
  zero := fun _ => k.zero
  one := fun _ => k.one
  add := fun x y i => k.add (x i) (y i)
  neg := fun x i => k.neg (x i)
  mul := fun x y i => k.mul (x i) (y i)
  smul := fun a x i => k.mul a (x i)
  add_assoc := fun _ _ _ => funext fun _ => k.add_assoc _ _ _
  zero_add := fun _ => funext fun _ => k.zero_add _
  add_neg := fun _ => funext fun _ => k.add_neg _
  add_comm := fun _ _ => funext fun _ => k.add_comm _ _
  mul_assoc := fun _ _ _ => funext fun _ => k.mul_assoc _ _ _
  one_mul := fun _ => funext fun _ => k.one_mul _
  mul_comm := fun _ _ => funext fun _ => k.mul_comm _ _
  left_distrib := fun _ _ _ => funext fun _ => k.left_distrib _ _ _
  one_smul := fun _ => funext fun _ => k.one_mul _
  mul_smul := fun _ _ _ => funext fun _ => k.mul_assoc _ _ _
  smul_add := fun _ _ _ => funext fun _ => k.left_distrib _ _ _
  add_smul := fun _ _ _ => funext fun _ => (selfKAlg k).add_smul _ _ _
  smul_mul_assoc := fun _ _ _ => funext fun _ => k.mul_assoc _ _ _

def rings : Bool → KAlg k
  | true => selfKAlg k
  | false => pairAlg k

def res : {a b : Bool} → Arr a b → (rings k b).Carrier → (rings k a).Carrier
  | _, _, .ident _, x => x
  | _, _, .up, x => fun _ => x

def alg : AlgSheaf k site where
  obj := rings k
  map := res k
  map_id := by intros; rfl
  map_comp := by intro _ _ _ g f x; cases g <;> cases f <;> rfl
  map_one := by intro _ _ f; cases f <;> rfl
  map_add := by intro _ _ f; cases f <;> intros <;> rfl
  map_mul := by intro _ _ f; cases f <;> intros <;> rfl
  map_smul := by intro _ _ f; cases f <;> intros <;> rfl
  sheaf := fun _ c => nomatch c

def fibers (V : VectSpace k) : Bool → VectSpace k
  | true => V
  | false => algVect k (pairAlg k)

def restriction (V : VectSpace k) :
    {a b : Bool} → Arr a b → (fibers k V b).Carrier → (fibers k V a).Carrier
  | _, _, .ident _, x => x
  | _, _, .up, _ => (fibers k V false).zero

def baseEx (V : VectSpace k) : VectSheaf k site where
  obj := fibers k V
  map := restriction k V
  map_id := by intros; rfl
  map_comp := by intro _ _ _ g f x; cases g <;> cases f <;> rfl
  map_add := by
    intro _ _ f x y
    cases f with
    | ident => rfl
    | up => exact ((fibers k V false).zero_add _).symm
  map_smul := by
    intro _ _ f a x
    cases f with
    | ident => rfl
    | up => exact (smz (fibers k V false) a).symm
  sheaf := fun _ c => nomatch c

def action (V : VectSpace k) : (b : Bool) → Bool → (fibers k V b).Carrier → (fibers k V b).Carrier
  | true, _, x => x
  | false, g, x => fun i => x (xor g i)

def exampleE (V : VectSpace k) : EquivSheaf k site groups where
  base := baseEx k V
  act := action k V
  act_one := by
    intro U x
    change Bool at U
    cases U
    · funext i; cases i <;> rfl
    · rfl
  act_mul := by
    intro U g h x
    change Bool at U g h
    cases U
    · funext i; cases g <;> cases h <;> cases i <;> rfl
    · rfl
  act_add := by intro U; change Bool at U; cases U <;> intros <;> rfl
  act_smul := by intro U; change Bool at U; cases U <;> intros <;> rfl
  act_nat := by intro _ _ f; cases f <;> intros <;> rfl

theorem excluded (V : VectSpace k) (n : Nat) (ρ : AlgRep k site (alg k) groups n)
    (E : EquivSheaf k site groups) (h : IsQCohSheaf k site (alg k) groups n ρ E) :
    ¬ Nonempty (EquivSheafIso E (exampleE k V)) := by
  rw [qcEq ρ E h]
  rintro ⟨e⟩
  cases n with
  | zero =>
    let x : ((exampleE k V).base.obj false).Carrier := fun _ => k.one
    let y : ((exampleE k V).base.obj false).Carrier := fun _ => k.zero
    have d : e.invHom.toBase.app false x = e.invHom.toBase.app false y :=
      funext fun i => Fin.elim0 i
    have eq := congrArg (e.toHom.toBase.app false) d
    erw [e.right_inv,e.right_inv] at eq
    exact k.one_ne_zero (congrFun eq false)
  | succ n =>
    let x : ((rep ρ).base.obj true).Carrier := fun _ => k.one
    let y : ((rep ρ).base.obj true).Carrier := fun _ => k.zero
    have d : e.toHom.toBase.app false ((rep ρ).base.map Arr.up x) =
        e.toHom.toBase.app false ((rep ρ).base.map Arr.up y) := by
      erw [e.toHom.toBase.nat,e.toHom.toBase.nat]
      rfl
    have eq := congrArg (e.invHom.toBase.app false) d
    erw [e.left_inv,e.left_inv] at eq
    exact k.one_ne_zero (congrFun (congrFun eq ⟨0,Nat.zero_lt_succ n⟩) false)

end OMA.Aux_mo_471083
open OMA.Aux_mo_471083

theorem OMA.solution : type_of% @OMA.S_mo_471083.main := by
  refine ⟨?_,?_,?_⟩
  · intro k C G
    exact ⟨forward,back,@fh k C G,@bh k C G,bf,fb,fun _ => rfl,fun _ => rfl,
      fun _ _ => rfl,fun _ _ => rfl,faithfulF,fullF⟩
  · intro k C O G
    constructor
    · intro n ρ
      exact ⟨rep ρ,⟨rfl,rfl⟩,fun U g => scalarMV _ (ρ.mat U g)⟩
    · intro m n ρ σ A B _ _ _
      exact ⟨zeroHom A B⟩
  · intro k _
    let V := freeVect k (selfKAlg k) 0
    let W := algVect k (selfKAlg k)
    refine ⟨site,true,alg k,groups,exampleE k V,exampleE k W,?_,rfl,?_,?_,
      excluded k V,?_,fun _ _ => rfl,?_,excluded k W⟩
    · intro U
      change Bool at U
      cases U
      · exact ⟨Arr.up,fun g => by cases g; rfl⟩
      · exact ⟨Arr.ident true,fun g => by cases g; rfl⟩
    · exact fun _ => funext fun i => Fin.elim0 i
    · refine ⟨false,fun _ => k.one,fun h => k.one_ne_zero (congrFun h false)⟩
    · intro U
      change Bool at U
      cases U <;> rfl
    · refine ⟨false,rfl,true,(fun b => if b then k.one else k.zero),(fun _ => k.one),?_⟩
      intro h
      have d : k.mul k.one k.one = k.mul k.zero k.one := congrFun h false
      rw [k.one_mul,k.mul_comm,k.one_mul] at d
      exact k.one_ne_zero d
