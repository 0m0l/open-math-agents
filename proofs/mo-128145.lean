import OMAStatements.S_mo_128145
import Mathlib

open OMA.S_mo_128145
namespace Helper
variable {K : Type} [Field K] {A B : AInfCat K}

abbrev P (A : AInfCat K) := Path A.Obj A.Hom
abbrev T (A : AInfCat K) (x : A.Obj) := ∀ y t, P A x y t → K
abbrev L (A : AInfCat K) (x : A.Obj) := ∀ y t, P A x y t → T A y
variable {x y z : A.Obj} {d t : ℤ}

def shift {V : A.Obj → Type} (a : ∀ y t, P A x y t → V y) (f : A.Hom x y d) :
    ∀ z t, P A y z t → V z := fun _ _ p => a _ _ (.cons f p)

def join : ∀ {x : A.Obj}, L A x → T A x
  | _, a, _, _, .nil _ => a _ _ (.nil _) _ _ (.nil _)
  | _, a, _, _, .cons f p => a _ _ (.nil _) _ _ (.cons f p) + join (shift a f) _ _ p

def prod (a : T A x) (b : ∀ y, T A y) : T A x :=
  join fun y t p z s q => a y t p * b y z s q

lemma pc (a : T A x) (b : ∀ y, T A y) (f : A.Hom x y d) (p : P A y z t) :
    prod a b _ _ (.cons f p) =
    a _ _ (.nil x) * b x _ _ (.cons f p) + prod (shift a f) b _ _ p := by
  rw [prod, join]; rfl

lemma pn (a : T A x) (b : ∀ y, T A y) :
    prod a b _ _ (.nil x) = a _ _ (.nil x) * b x _ _ (.nil x) := by
  rw [prod, join]

lemma plin (b : ∀ y, T A y) (c : K) (a e : T A x) (p : P A x y t) :
    prod (fun i j r => a i j r + c * e i j r) b _ _ p =
    prod a b _ _ p + c * prod e b _ _ p := by
  induction p with
  | nil => simp only [pn]; ring
  | cons f p ih =>
    simp only [pc]
    have h := ih (shift a f) (shift e f)
    unfold shift at h ⊢
    rw [h]
    ring

lemma jp (a : L A x) (b : ∀ y, T A y) (p : P A x y t) :
    join (fun i j r => prod (a i j r) b) _ _ p = prod (join a) b _ _ p := by
  induction p with
  | nil => simp only [join, pn]
  | cons f p ih =>
    rw [join, pc, pc]
    have h := ih (shift a f)
    have e : shift (join a) f = fun i j r =>
        shift (a _ _ (.nil _)) f i j r + (1 : K) * join (shift a f) i j r := by
      funext i j r
      simp only [shift, join, one_mul]
    rw [e, plin, one_mul]
    rw [← h, add_assoc, join]; rfl

lemma lc {u : ℤ} (a : L A x) (h : t = u) (p : P A x y t) :
    a _ _ (p.cast h) = a _ _ p := by subst u; rfl

lemma cleanCast {u : ℤ} (a : T A x) (h : t = u) (p : P A x y t) :
    a _ _ (p.cast h) = a _ _ p := by subst u; rfl

def spl (a : L A x) (p : P A x y t) :=
  listSum ((nonemptySplits p).map fun s => a _ _ s.2.2.2.2.1 _ _ s.2.2.2.2.2.val)

lemma sc (a : L A x) (f : A.Hom x y d) (p : P A y z t) :
    spl a (.cons f p) = join (shift a f) _ _ p := by
  have aux {i j : A.Obj} {s : ℤ} (r : P A i j s) (b : L A i) :
      join b _ _ r = b _ _ (.nil _) _ _ r + spl b r := by
    induction r with
    | nil => simp [join, spl, nonemptySplits, listSum]
    | cons g r ih =>
      rw [join, ih]
      simp only [spl, nonemptySplits, List.map_cons, List.map_map, listSum]
      rw [lc b]; rfl
  rw [aux]
  simp only [spl, nonemptySplits, List.map_cons, List.map_map, listSum]
  rw [lc a]; rfl

lemma appSum (l r : List K) : listSum (l ++ r) = listSum l + listSum r := by
  induction l <;> simp_all [listSum, add_assoc]

lemma mulSum {I : Type} (l : List I) (a : I → K) (c : K) :
    listSum (l.map fun i => c * a i) = c * listSum (l.map a) := by
  induction l <;> simp_all [listSum, mul_add]

def D (a : T A x) : T A x := fun _ _ p =>
  listSum ((barDiff A.m p).map fun s => (s.1 : K) * a _ _ s.2)

def hd (a : T A x) : L A x := fun _ _ r => shift a (A.m r)

lemma dc (a : T A x) (f : A.Hom x y d) (p : P A y z t) :
    D a _ _ (.cons f p) = join (shift (hd a) f) _ _ p +
      (sign (d-1) : K) * D (shift a f) _ _ p := by
  rw [← sc]
  unfold D spl hd
  rw [barDiff]
  simp only [List.map_append, appSum, List.map_map, Function.comp_def,
    cleanCast, Int.cast_one, one_mul, Int.cast_mul, mul_assoc]
  rw [← mulSum]
  rfl

lemma dl (a e : T A x) (c : K) (p : P A x y t) :
    D (fun i j r => a i j r + c * e i j r) _ _ p =
    D a _ _ p + c * D e _ _ p := by
  unfold D
  induction barDiff A.m p with
  | nil => simp [listSum]
  | cons s l ih => simp only [List.map_cons, listSum, ih]; ring

lemma ps (a : T A x) (b : ∀ i, T A i) (f : A.Hom x y d) :
    shift (prod a b) f = fun i j r =>
      prod (shift a f) b i j r + a _ _ (.nil _) * shift (b x) f i j r := by
  funext i j r
  simp only [shift, pc, add_comm]

lemma jl (a e : L A x) (c : K) (p : P A x y t) :
    join (fun i j r k l s => a i j r k l s + c * e i j r k l s) _ _ p =
    join a _ _ p + c * join e _ _ p := by
  induction p with
  | nil => simp only [join]
  | cons f p ih =>
    simp only [join]
    have h := ih (shift a f) (shift e f)
    unfold shift at h ⊢
    rw [h]; ring

lemma dp (a : T A x) (b : ∀ i, T A i) (hb : ∀ i j k r, D (b i) j k r = 0)
    (p : P A x y t) :
    D (prod a b) _ _ p = prod (D a) b _ _ p := by
  induction p with
  | nil => rw [pn]; simp [D, barDiff, listSum]
  | @cons i j k n m f p ih =>
    have e : shift (D a) f = fun u v r => join (shift (hd a) f) u v r +
        (sign (n-1) : K) * D (shift a f) u v r := by
      funext u v r; exact dc a f r
    have h : shift (hd (prod a b)) f =
        fun u v r l o s => prod (shift (hd a) f u v r) b l o s +
          a _ _ (.nil _) * shift (hd (b i)) f u v r l o s := by
      funext u v r l o s
      exact congrFun (congrFun (congrFun (ps a b (A.m (.cons f r))) l) o) s
    rw [dc, h, jl (fun u v r => prod (shift (hd a) f u v r) b) (shift (hd (b i)) f),
      jp, ps, dl, ih, pc, e, plin]
    have hh := hb i _ _ (.cons f p)
    rw [dc] at hh
    have dn : D a _ _ (.nil i) = 0 := rfl
    rw [dn, ← add_zero (prod (join (shift (hd a) f)) b k m p)]
    linear_combination a _ _ (.nil i) * hh

variable (q : AInfFunctor A B)
def pull (a : T B (q.obj x)) : T A x := fun _ _ p =>
  listSum ((barMap q.obj q.map p).map (a _ _))

def step (a : T B (q.obj x)) : L A x := fun _ _ p => pull q (shift a (q.map p))

lemma flat {I J : Type} (l : List I) (g : I → List J) (a : J → K) :
    listSum ((l.flatMap g).map a) = listSum (l.map fun i => listSum ((g i).map a)) := by
  induction l <;> simp_all [listSum, appSum]

lemma pullc (a : T B (q.obj x)) (f : A.Hom x y d) (p : P A y z t) :
    pull q a _ _ (.cons f p) = spl (step q a) (.cons f p) := by
  unfold pull spl step
  rw [barMap, flat]
  apply congrArg listSum
  apply List.map_congr_left
  rintro ⟨_,_,_,⟨h⟩,r,⟨s,_⟩⟩ _
  simp only [List.map_map, Function.comp_def]
  apply congrArg listSum
  apply List.map_congr_left
  intro u _
  rw [cleanCast a]; rfl

lemma pulln (a : T B (q.obj x)) :
    pull q a _ _ (.nil x) = a _ _ (.nil _) := by simp [pull, barMap, listSum]

lemma pulll (a e : T B (q.obj x)) (c : K) (p : P A x y t) :
    pull q (fun i j r => a i j r + c * e i j r) _ _ p =
    pull q a _ _ p + c * pull q e _ _ p := by
  unfold pull
  induction barMap q.obj q.map p with
  | nil => simp [listSum]
  | cons s l ih => simp only [List.map_cons, listSum, ih]; ring

lemma pp (b : ∀ i, T B i) (a : T B (q.obj x)) (p : P A x y t) :
    pull q (prod a b) _ _ p =
      prod (pull q a) (fun i => pull q (b (q.obj i))) _ _ p := by
  let c : ∀ i, T A i := fun i => pull q (b (q.obj i))
  induction hn : p.length using Nat.strong_induction_on generalizing x y t with
  | h len ih =>
   cases p with
   | nil => rw [pulln, pn, pn, pulln, pulln]
   | @cons i j k n m f p =>
    let l : L A x := fun u v r => prod (step q a u v r) c
    let e := step q (x := x) (b (q.obj x))
    have h : spl (step q (prod a b)) (.cons f p) =
        spl (fun u v r w o s => l u v r w o s + a _ _ (.nil _) * e u v r w o s) (.cons f p) := by
      unfold spl
      apply congrArg listSum
      apply List.map_congr_left
      rintro ⟨u,v,w,⟨h⟩,r,⟨s,hs⟩⟩ _
      change pull q (shift (prod a b) (q.map r)) _ _ s = _
      have recH := ih _ (hs.trans_eq hn) (shift a (q.map r)) s rfl
      rw [ps, pulll, recH]
      rfl
    have hh : shift (pull q a) f = join (shift (step q a) f) := by
      funext u v r
      exact (pullc q a f r).trans (sc _ _ _)
    rw [pullc, h, sc, pc, pulln, pullc, sc, hh, ← jp]
    rw [add_comm (a _ _ (.nil _) * _)]
    exact jl (shift l f) (shift e f) _ _

def ML (a : T A x) : Prop :=
  ∀ {i j k : A.Obj} {u v w : ℤ} (p : P A x i u) (f g : A.Hom i j v) (c : K)
    (r : P A j k w),
    a _ _ (p.append (.cons (f + c • g) r)) =
      a _ _ (p.append (.cons f r)) + c * a _ _ (p.append (.cons g r))

lemma mlshift (a : T A x) (ha : ML a) (f : A.Hom x y d) : ML (shift a f) := by
  intro i j k u v w p g h c r
  have e := ha (.cons f p) g h c r
  simp only [Path.append, cleanCast] at e
  exact e

lemma mlprod (a : T A x) (b : ∀ i, T A i) (ha : ML a) (hb : ∀ i, ML (b i)) :
    ML (prod a b) := by
  intro i j k u v w p f g c r
  induction p with
  | @nil i =>
    have h : shift a (f + c • g) = fun l n s =>
        shift a f l n s + c * shift a g l n s := by
      funext l n s
      have e := ha (.nil _) f g c s
      simp only [Path.append, cleanCast] at e
      exact e
    have e := hb i (.nil _) f g c r
    simp only [Path.append, cleanCast] at e ⊢
    rw [pc, pc, pc, h, plin, e]
    ring
  | @cons l m n o s h p ih =>
    have e := hb l (.cons h p) f g c r
    simp only [Path.append, cleanCast] at e ⊢
    rw [pc, pc, pc, e, ih (shift a h) (mlshift a ha h)]
    ring

lemma zeros {I : Type} (l : List I) (a : I → K) (h : ∀ i, a i = 0) :
    listSum (l.map a) = 0 := by
  induction l <;> simp_all [listSum]

abbrev cat (K : Type) [Field K] (O : Type) : AInfCat K where
  Obj := O
  Hom _ _ _ := K
  instAddCommGroup _ _ _ := inferInstance
  instModule _ _ _ := inferInstance
  m _ := 0
  m_nil _ := rfl
  m_add := by intros; simp
  m_smul := by intros; simp
  stasheff := by intros; apply zeros; simp

abbrev C (K : Type) [Field K] := cat K Unit

def valF (u : AInfFunctor A (C K)) (x : A.Obj) : T A x := fun _ _ p => u.map p

lemma mlu (u : AInfFunctor A (C K)) : ML (valF u x) := by
  intro i j k l m n p f g c r
  unfold valF
  rw [u.map_add, u.map_smul]
  rfl

lemma transport {i j : (C K).Obj} {l n : ℤ} (h : l = n) (v : (C K).Hom i j l) :
    (h ▸ v : (C K).Hom i j n) = (v : K) := by cases h; rfl

lemma du (u : AInfFunctor A (C K)) (x y t) (p : P A x y t) : D (valF u x) _ _ p = 0 := by
  have e := u.functor_eq p
  refine Eq.trans ?_ (e.symm.trans (zeros (K := K) _ _ (fun _ => rfl)))
  unfold D
  apply congrArg listSum
  apply List.map_congr_left
  rintro ⟨i,r⟩ _
  dsimp only
  rw [transport (i := ()) (j := ())]
  change (i : K) * valF u x _ _ r = i • valF u x _ _ r
  rw [zsmul_eq_mul]

def make (a : ∀ i, T A i) (hn : ∀ i, a i _ _ (.nil i) = 0)
    (hm : ∀ i, ML (a i)) (hd' : ∀ i j k p, D (a i) j k p = 0) :
    AInfFunctor A (C K) where
  obj _ := ()
  map {x _ _} p := a x _ _ p
  map_nil := hn
  map_add := by
    intro x y z w l m n p f g r
    simpa only [one_smul, one_mul] using hm x p f g 1 r
  map_smul := by
    intro x y z w l m n p c f r
    have e := hm x p 0 f c r
    have h := hm x p 0 (0 : A.Hom y z m) 1 r
    simp only [one_smul, one_mul, zero_add] at h e
    have h := (add_left_cancel ((add_zero _).trans h)).symm
    rw [h, zero_add] at e
    exact e
  functor_eq := by
    intro x y t p
    refine Eq.trans (zeros (K := K) _ _ (fun _ => rfl)) ((hd' x y t p).symm.trans ?_)
    unfold D
    apply congrArg listSum
    apply List.map_congr_left
    rintro ⟨i,r⟩ _
    dsimp only
    rw [transport (i := ()) (j := ())]
    change (i : K) * a x _ _ r = i • a x _ _ r
    rw [zsmul_eq_mul]

lemma mlzero (a : T A x) (h : ML a) (p : P A y z t) :
    a _ _ (.cons (0 : A.Hom x y d) p) = 0 := by
  have e := h (.nil x) (0 : A.Hom x y d) 0 1 p
  simp only [Path.append, cleanCast, one_smul, one_mul, add_zero] at e
  exact (add_left_cancel (show _ + (0 : K) = _ from (add_zero _).trans e)).symm

lemma jzero (a : L A x) (h : ∀ i j r k l s, a i j r k l s = 0)
    (p : P A x y t) : join a _ _ p = 0 := by
  induction p with
  | nil => rw [join, h]
  | cons f p ih => rw [join, h, zero_add]; exact ih _ (fun _ _ _ _ _ _ => h _ _ _ _ _ _)

lemma dz (hz : ∀ i j k (p : P A i j k), A.m p = 0)
    (a : T A x) (h : ML a) (p : P A x y t) : D a _ _ p = 0 := by
  induction p with
  | nil => rfl
  | cons f p ih =>
    rw [dc, ih _ (mlshift _ h f), mul_zero, add_zero]
    apply jzero
    intro i j r k l s
    simp only [shift, hd, hz]
    exact mlzero _ h s

abbrev E (K : Type) [Field K] := cat K Bool

def arrow : ∀ i, T (E K) i
  | _, _, _, .nil _ => 0
  | i, j, _, .cons f p => if (i : Bool) = false ∧ (j : Bool) = true ∧ p.length = 0 then f else 0

lemma pos {i j k l m n} (p : P A i j l) (f : A.Hom j k m) {o} (r : P A k o n) :
    (p.append (.cons f r)).length ≠ 0 := by
  have hc {i j l n} (h : l = n) (p : P A i j l) : (p.cast h).length = p.length := by
    subst n; rfl
  cases p <;> simp [Path.append, hc, Path.length]

lemma am (i : (E K).Obj) : ML (arrow i) := by
  intro x y z l m n p f g c r
  induction p with
  | nil =>
    rw [Path.append, Path.append, Path.append, cleanCast (arrow _), cleanCast (arrow _), cleanCast (arrow _)]
    simp only [arrow]
    split <;> simp
  | cons h p ih =>
    rw [Path.append, Path.append, Path.append, cleanCast (arrow _), cleanCast (arrow _), cleanCast (arrow _)]
    simp only [arrow, pos (A := E K), and_false, if_false, mul_zero, add_zero]

def H (K : Type) [Field K] : AInfFunctor (E K) (C K) :=
  make arrow (fun _ => rfl) am (fun _ _ _ p => dz (fun _ _ _ _ => rfl) _ (am _) p)

def point (K : Type) [Field K] (i : Bool) : AInfFunctor (C K) (E K) where
  obj _ := i
  map _ := 0
  map_nil _ := rfl
  map_add := by intros; simp
  map_smul := by intros; simp
  functor_eq := by
    intro x y t p
    rw [zeros (K := K) _ _ (fun _ => rfl)]
    symm
    apply zeros (K := K)
    rintro ⟨i,r⟩
    dsimp only
    simp

lemma kill (u : AInfFunctor (E K) (C K)) (i : Bool) {x y t} (p : P (C K) x y t) :
    compMap u (point K i) p = (0 : K) := by
  change pull (point K i) (valF u _) _ _ p = 0
  cases p with
  | nil => rw [pulln]; exact u.map_nil _
  | cons f p =>
    rw [pullc]
    unfold spl
    apply zeros
    intro s
    unfold step pull
    apply zeros
    intro r
    exact mlzero _ (mlu u) r

lemma aa {x y t} (p : P (E K) x y t) :
    prod (arrow x) arrow _ _ p = 0 := by
  apply jzero
  intro i j r k l s
  cases r <;> cases s <;> simp [arrow]
  grind

def square (u : AInfFunctor A (C K)) : AInfFunctor A (C K) :=
  make (fun x => prod (valF u x) (valF u))
    (by intro i; rw [pn]; unfold valF; rw [u.map_nil]; simp)
    (fun _ => mlprod _ _ (mlu u) (fun _ => mlu u))
    (by
      intro i j k p
      rw [dp _ _ (du u)]
      apply jzero
      intro l m r n o s
      rw [du, zero_mul])

def zeroF (A : AInfCat K) : AInfFunctor A (C K) :=
  make (fun _ _ _ _ => 0) (fun _ => rfl) (by intros i; unfold ML; intros; simp)
    (by intros; apply zeros; simp)

lemma eqpoints (u : AInfFunctor (E K) (C K)) :
    CompEqComp u (point K false) (point K true) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro x y t p hx hy
  exact (kill u false p).trans (kill u true p).symm

lemma sqcomp (q : AInfFunctor (E K) A) (u : AInfFunctor A (C K))
    (hu : CompEq u q (H K)) : CompEq (square u) q (zeroF (E K)) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro x y t p hx hy
  have e : (fun i => pull q (x := i) (valF u (q.obj i))) = arrow := by
    funext i j k r
    exact hu.2 r rfl rfl
  change pull q (prod (valF u (q.obj x)) (valF u)) _ _ p = 0
  rw [pp, e, congrFun e x]
  exact aa p

lemma zcomp (q : AInfFunctor (E K) A) : CompEq (zeroF A) q (zeroF (E K)) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro x y t p hx hy
  change compMap (zeroF A) q p = (0 : K)
  apply zeros
  intro; rfl

lemma vanish (u : AInfFunctor A (C K)) (h : square u = zeroF A)
    (e : x = y) (f : A.Hom x y d) : valF u x _ _ (.cons f (.nil y)) = 0 := by
  subst y
  have hh := congrArg (fun v : AInfFunctor A (C K) =>
    valF v x _ _ (.cons f (.cons f (.nil x)))) h
  change prod (valF u x) (valF u) _ _ (.cons f (.cons f (.nil x))) = 0 at hh
  have hn : valF u x _ _ (.nil x) = 0 := u.map_nil _
  rw [pc, pc, pn, hn, zero_mul, mul_zero, zero_add, add_zero] at hh
  exact (mul_eq_zero.mp hh).elim id id

lemma single (a : T B (q.obj x)) (f : A.Hom x y d) :
    pull q a _ _ (.cons f (.nil y)) = a _ _ (.cons (q.map (.cons f (.nil y))) (.nil _)) := by
  rw [pullc, sc, join]
  exact pulln q (x := y) (shift a (q.map (.cons f (.nil y))))

end Helper

open Helper

theorem OMA.solution : type_of% @OMA.S_mo_128145.main := by
  intro K inst
  refine ⟨C K, E K, point K false, point K true, ?_⟩
  rintro ⟨R,q,hq,univ⟩
  obtain ⟨u,hu,_⟩ := univ (C K) (H K) (eqpoints _)
  have h := (univ (C K) (zeroF (E K)) (eqpoints _)).unique (sqcomp q u hu) (zcomp q)
  have e : q.obj false = q.obj true := hq.1 ()
  let f : (E K).Hom false true 1 := (1 : K)
  have a : pull q (valF u (q.obj false)) _ _ (.cons (x := false) (y := true)
      (d := 1) f (.nil true)) = (1 : K) := by
    exact hu.2 _ rfl rfl
  rw [single, vanish u h e] at a
  exact zero_ne_one a
