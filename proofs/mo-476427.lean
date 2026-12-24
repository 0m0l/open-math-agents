import OMAStatements.S_mo_476427
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Choose

open OMA.S_mo_476427

namespace CechProof

local instance (A : AbGroup) : Zero A.carrier := ⟨A.zero⟩
local instance (A : AbGroup) : Add A.carrier := ⟨A.add⟩
local instance (A : AbGroup) : Neg A.carrier := ⟨A.neg⟩
local instance group (A : AbGroup) : AddCommGroup A.carrier where
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add _)
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {A B C : AbGroup}

def hom (f : AbHom A B) : A.carrier →+ B.carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

def iso (e : AbIso A B) : A.carrier ≃+ B.carrier :=
  { toFun := e.toHom.toFun
    invFun := e.invHom.toFun
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.toHom.map_add }

def back (e : A.carrier ≃+ B.carrier) : AbIso A B :=
  ⟨⟨e, e.map_add⟩, ⟨e.symm, e.symm.map_add⟩, e.left_inv, e.right_inv⟩

lemma amap (f : AbHom A B) (m) (g : Fin m → A.carrier) :
    f.toFun (altSum A m g) = altSum B m (fun i => f.toFun (g i)) := by
  induction m with
  | zero => exact map_zero (hom f)
  | succ m ih =>
    rw [altSum, altSum, f.map_add, ih]
    congr 1
    unfold altSign
    split
    · rfl
    · exact map_neg (hom f) _

lemma asum (m) (f g : Fin m → A.carrier) :
    altSum A m (fun i => f i + g i) = altSum A m f + altSum A m g := by
  induction m with
  | zero => exact (zero_add (0 : A.carrier)).symm
  | succ m ih =>
    rw [altSum, altSum, altSum, ih]
    change _ + altSign A m _ = (_ + _) + (_ + _)
    rw [add_add_add_comm]
    congr 1
    unfold altSign
    split
    · rfl
    · exact neg_add _ _

lemma cancel (m : Nat) (f : Fin (m+1) → Fin m → A.carrier)
    (h : ∀ a b (ha : a < m) (hb : b < m), a ≤ b →
      f ⟨b+1, by omega⟩ ⟨a, ha⟩ = f ⟨a, by omega⟩ ⟨b, hb⟩) :
    altSum A (m+1) (fun i => altSum A m (f i)) = 0 := by
  induction m with
  | zero => exact zero_add (0 : A.carrier)
  | succ m ih =>
    let g : Fin (m+1) → Fin m → A.carrier := fun i j => f i.castSucc j.castSucc
    have H := ih g (fun a b ha hb => h a b (by omega) (by omega))
    let r := f (Fin.last (m+1))
    have E : (fun i : Fin (m+1) => altSum A (m+1) (f i.castSucc)) =
        fun i => altSum A m (g i) + altSign A m (r i) := by
      funext i
      rw [altSum]
      exact congrArg (fun x => A.add (altSum A m (g i)) (altSign A m x))
        (h i.val m i.isLt (by omega) (by omega)).symm
    rw [altSum]
    change altSum A (m+1) (fun i => altSum A (m+1) (f i.castSucc)) +
      altSign A (m+1) (altSum A (m+1) r) = 0
    rw [E, asum, H, zero_add]
    by_cases hm : m % 2 = 0
    · simp only [altSign, if_pos hm, if_neg (show ¬ (m+1)%2 = 0 by omega)]
      exact add_neg_cancel _
    · simp only [altSign, if_neg hm, if_pos (show (m+1)%2 = 0 by omega)]
      let u : AbHom A A := ⟨A.neg, fun x y => neg_add x y⟩
      rw [← amap u]
      exact neg_add_cancel _

variable {n p : Nat} {F I Q : CoverSheaf n}

abbrev Co (F : CoverSheaf n) (p : Nat) := (cechCochain F p).carrier
abbrev H (F : CoverSheaf n) (p : Nat) := (cechH F p).carrier

def d (F : CoverSheaf n) (p : Nat) : Co F p →+ Co F (p+1) :=
  AddMonoidHom.mk' (cechDiff F p) fun x y => by
    funext σ
    change altSum _ _ (fun k => (F.resFace k σ).toFun ((F.sec _).add (x _) (y _))) =
      (F.sec σ).add (cechDiff F p x σ) (cechDiff F p y σ)
    simp only [AbHom.map_add]
    exact asum _ (fun k => (F.resFace k σ).toFun (x _)) (fun k => (F.resFace k σ).toFun (y _))

lemma transport {α : Type} {β : α → Type} (x : ∀ i, β i) {i j : α} (e : i = j) :
    e ▸ x i = x j := by cases e; rfl

lemma dd (F : CoverSheaf n) (p) (x : Co F p) : d F (p+1) (d F p x) = 0 := by
  funext τ
  change cechDiff F (p+1) (cechDiff F p x) τ = (F.sec τ).zero
  simp only [cechDiff, amap]
  apply cancel
  intro a b ha hb hab
  refine (F.res_face_face τ a b ha hb hab (x _)).trans ?_
  congr 2
  exact transport (β := fun σ => (F.sec σ).carrier) x _

def mp (u : CoverSheafHom F I) (p : Nat) : Co F p →+ Co I p :=
  AddMonoidHom.mk' (fun x σ => (u.mapSec σ).toFun (x σ))
    fun _ _ => funext fun σ => (u.mapSec σ).map_add _ _

lemma comm (u : CoverSheafHom F I) (p) (x : Co F p) :
    d I p (mp u p x) = mp u (p+1) (d F p x) := by
  funext σ
  change cechDiff I p (mp u p x) σ = (u.mapSec σ).toFun (cechDiff F p x σ)
  simp only [cechDiff, amap]
  exact congrArg (altSum _ _) (funext fun k => u.commFace k σ _)

def res (F : CoverSheaf n) : F.secGlobal.carrier →+ Co F 0 :=
  AddMonoidHom.mk' (fun x σ => (F.resGlobal σ).toFun x)
    fun _ _ => funext fun σ => (F.resGlobal σ).map_add _ _

lemma cyc (x : Co F 0) : d F 0 x = 0 ↔ ∃ y, res F y = x := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := F.sheaf_glue x (fun σ => by
      have e := congrFun hx σ
      apply sub_eq_zero.mp
      rw [sub_eq_add_neg]
      exact (congrArg (fun t => (F.sec σ).add t ((F.sec σ).neg
        ((F.resFace ⟨1,by decide⟩ σ).toFun (x _)))) ((F.sec σ).zero_add _)).symm.trans e)
    exact ⟨y, funext hy⟩
  · rintro ⟨y,rfl⟩
    funext σ
    change (F.sec σ).add ((F.sec σ).add (F.sec σ).zero
      ((F.resFace ⟨0,by decide⟩ σ).toFun ((F.resGlobal _).toFun y)))
      ((F.sec σ).neg ((F.resFace ⟨1,by decide⟩ σ).toFun ((F.resGlobal _).toFun y))) = _
    rw [(F.sec σ).zero_add, F.res_global_compat]
    exact add_neg_cancel _

def cl (x : Co F p) (h : d F p x = 0) : H F p :=
  Quotient.mk (cechSetoid F p) ⟨x,h⟩

lemma rep (z : H F p) : ∃ x : Co F p, ∃ h : d F p x = 0, cl x h = z :=
  Quotient.inductionOn (s := cechSetoid F p) z fun x => ⟨x.val,x.property,rfl⟩

lemma cleq {x y : Co F p} (hx : d F p x = 0) (hy : d F p y = 0) :
    cl x hx = cl y hy ↔ IsCechCoboundary F p (x - y) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

lemma clzero {x : Co F (p+1)} (hx : d F (p+1) x = 0) :
    cl x hx = 0 ↔ ∃ y, d F p y = x := by
  change cl x hx = cl 0 (map_zero (d F _)) ↔ _
  rw [cleq, sub_zero]
  rfl

lemma relate (R : A.carrier → B.carrier → Prop)
    (l : ∀ x, ∃ y, R x y) (r : ∀ y, ∃ x, R x y)
    (s : ∀ {x y u v}, R x y → R u v → R (x-u) (y-v))
    (k : ∀ {x y}, R x y → (x = 0 ↔ y = 0)) : Nonempty (AbIso A B) := by
  choose f hf using l
  choose g hg using r
  have E {x y u v} (h : R x y) (j : R u v) : x = u ↔ y = v := by
    simpa only [sub_eq_zero] using k (s h j)
  refine ⟨⟨⟨f, fun x y => ?_⟩, ⟨g, fun x y => ?_⟩,
    fun x => (E (hg _) (hf x)).mpr rfl, fun y => (E (hf _) (hg y)).mp rfl⟩⟩
  · exact sub_eq_iff_eq_add.mp ((E (s (hf (x+y)) (hf y)) (hf x)).mp (add_sub_cancel_right _ _))
  · exact sub_eq_iff_eq_add.mp ((E (s (hg (x+y)) (hg y)) (hg x)).mpr (add_sub_cancel_right _ _))

lemma clsub {x y : Co F p} (hx : d F p x = 0) (hy : d F p y = 0) :
    cl (x-y) (by rw [map_sub,hx,hy,sub_self]) = cl x hx - cl y hy := rfl

lemma ri {x y : F.secGlobal.carrier} (h : res F x = res F y) : x = y :=
  F.sheaf_sep _ _ (congrFun h)

lemma base (F : CoverSheaf n) : Nonempty (AbIso (cechH F 0) F.secGlobal) := by
  have h (y) := (cyc (res F y)).mpr ⟨y,rfl⟩
  apply relate (fun x y => cl (res F y) (h y) = x)
  · intro x
    obtain ⟨c,hc,rfl⟩ := rep x
    obtain ⟨y,rfl⟩ := (cyc c).mp hc
    exact ⟨y,rfl⟩
  · exact fun y => ⟨_,rfl⟩
  · rintro _ y _ v rfl rfl
    exact (by simpa only [map_sub] using clsub (h y) (h v))
  · rintro _ y rfl
    change cl (res F y) (h y) = cl (0 : Co F 0) (map_zero _) ↔ _
    rw [cleq]
    change res F y - 0 = 0 ↔ _
    rw [sub_eq_zero, ← map_zero (res F)]
    exact ⟨ri, congrArg _⟩

variable (i : CoverSheafHom F I) (j : CoverSheafHom I Q)

structure ExactData : Prop where
  vanish : ∀ p (x : H I (p+1)), x = 0
  inj : ∀ p, Function.Injective (mp i p)
  ker : ∀ p y, mp j p y = 0 ↔ ∃ x, mp i p x = y
  sur : ∀ p, Function.Surjective (mp j p)

variable {i j}

lemma shift (e : ExactData i j) (L : Co Q p → B.carrier → Prop)
    (l : ∀ x, d Q p x = 0 → ∃ z, L x z)
    (r : ∀ z, ∃ x, d Q p x = 0 ∧ L x z)
    (s : ∀ {x z y w}, L x z → L y w → L (x-y) (z-w))
    (k : ∀ {x z}, L x z → (z = 0 ↔ ∃ y, d I p y = 0 ∧ mp j p y = x)) :
    Nonempty (AbIso (cechH F (p+1)) B) := by
  have ji (q) (a) := (e.ker q (mp i q a)).mpr ⟨a,rfl⟩
  apply relate (fun u z => ∃ a : Co F (p+1), ∃ ha : d F (p+1) a = 0,
    ∃ b : Co I p, cl a ha = u ∧ d I p b = mp i (p+1) a ∧ L (mp j p b) z)
  · intro u
    obtain ⟨a,ha,rfl⟩ := rep u
    have h : d I (p+1) (mp i (p+1) a) = 0 := by rw [comm,ha,map_zero]
    obtain ⟨b,hb⟩ := (clzero h).mp (e.vanish p _)
    obtain ⟨z,hz⟩ := l (mp j p b) (by rw [comm,hb,ji])
    exact ⟨z,a,ha,b,rfl,hb,hz⟩
  · intro z
    obtain ⟨x,hx,hz⟩ := r z
    obtain ⟨b,rfl⟩ := e.sur p x
    rw [comm] at hx
    obtain ⟨a,ha⟩ := (e.ker _ _).mp hx
    have h : d F (p+1) a = 0 := by
      apply e.inj (p+2)
      rw [← comm, ha, dd, map_zero]
    exact ⟨_,a,h,b,rfl,ha.symm,hz⟩
  · rintro _ z _ w ⟨a,ha,b,rfl,hb,hz⟩ ⟨c,hc,t,rfl,ht,hw⟩
    exact ⟨a-c,by rw [map_sub,ha,hc,sub_self],b-t,clsub ha hc,
      by rw [map_sub,hb,ht,map_sub],by rw [map_sub]; exact s hz hw⟩
  · rintro _ z ⟨a,ha,b,rfl,hb,hz⟩
    rw [clzero,k hz]
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨b - mp i p c, by rw [map_sub,hb,comm,sub_self],
        by rw [map_sub,ji,sub_zero]⟩
    · rintro ⟨t,ht,ht'⟩
      obtain ⟨c,hc⟩ := (e.ker p (b-t)).mp (by rw [map_sub,ht',sub_self])
      exact ⟨c,e.inj _ (by rw [← comm,hc,map_sub,hb,ht,sub_zero])⟩

lemma higher (e : ExactData i j) (q : Nat) :
    Nonempty (AbIso (cechH F (q+2)) (cechH Q (q+1))) := by
  apply shift e (fun x z => ∃ h : d Q (q+1) x = 0, cl x h = z)
  · exact fun x h => ⟨_,h,rfl⟩
  · intro z
    obtain ⟨x,h,rfl⟩ := rep z
    exact ⟨x,h,h,rfl⟩
  · rintro x _ y _ ⟨h,rfl⟩ ⟨g,rfl⟩
    exact ⟨by rw [map_sub,h,g,sub_self],clsub h g⟩
  · rintro x _ ⟨h,rfl⟩
    rw [clzero]
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := e.sur q a
      exact ⟨_,dd I q b,(comm j q b).symm⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨a,rfl⟩ := (clzero hb).mp (e.vanish q _)
      exact ⟨_,comm j q a⟩

lemma first (e : ExactData i j) (u : AbHom Q.secGlobal B)
    (ku : ∀ x, u.toFun x = B.zero ↔ ∃ y, j.mapGlobal.toFun y = x)
    (su : ∀ z, ∃ x, u.toFun x = z) :
    Nonempty (AbIso (cechH F 1) B) := by
  apply shift e (fun x z => ∃ a, res Q a = x ∧ hom u a = z)
  · intro x hx
    obtain ⟨a,rfl⟩ := (cyc x).mp hx
    exact ⟨_,a,rfl,rfl⟩
  · intro z
    obtain ⟨a,rfl⟩ := su z
    exact ⟨_,(cyc _).mpr ⟨a,rfl⟩,a,rfl,rfl⟩
  · rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    exact ⟨a-b,map_sub _ _ _,map_sub _ _ _⟩
  · rintro _ _ ⟨a,rfl,rfl⟩
    have E (b) : res Q (j.mapGlobal.toFun b) = mp j 0 (res I b) :=
      funext fun σ => j.commGlobal σ b
    refine (ku a).trans ⟨?_,?_⟩
    · rintro ⟨b,rfl⟩
      exact ⟨_,(cyc _).mpr ⟨b,rfl⟩,(E b).symm⟩
    · rintro ⟨x,hx,h⟩
      obtain ⟨b,rfl⟩ := (cyc x).mp hx
      exact ⟨b,ri ((E b).trans h)⟩

lemma compareH (T : CohomTheory n) (X : T.Obj) (hx : T.IsAcyclic X) (p : Nat) :
    Nonempty (AbIso (cechH (T.toSheaf X) p) (T.H p X)) := by
  induction p generalizing X with
  | zero =>
    obtain ⟨a⟩ := base (T.toSheaf X)
    exact ⟨back ((iso a).trans (iso (T.H0_iso X)).symm)⟩
  | succ p ih =>
    obtain ⟨Y,Z,i,j,hz,v,h,⟨u,ku,su⟩,t⟩ := T.efface X hx
    have e : ExactData i j := by
      refine ⟨v,fun q x y he => funext fun σ => (h σ).1 _ _ (congrFun he σ),?_,?_⟩
      · intro q y
        constructor
        · intro hy
          have a := fun σ : StrictMonoFin n q => ((h σ).2.1 (y σ)).mp (congrFun hy σ)
          exact ⟨fun σ => (a σ).choose,funext fun σ => (a σ).choose_spec⟩
        · rintro ⟨x,rfl⟩
          exact funext fun σ => ((h σ).2.1 _).mpr ⟨x σ,rfl⟩
      · intro q z
        have a := fun σ : StrictMonoFin n q => (h σ).2.2 (z σ)
        exact ⟨fun σ => (a σ).choose,funext fun σ => (a σ).choose_spec⟩
    cases p with
    | zero => exact first e u ku su
    | succ q =>
      obtain ⟨a⟩ := higher e q
      obtain ⟨b⟩ := ih Z hz
      obtain ⟨c⟩ := t q
      exact ⟨back (((iso a).trans (iso b)).trans (iso c))⟩

lemma vanish (hp : p > n) (x : H F p) : x = 0 := by
  obtain ⟨a,h,rfl⟩ := rep x
  have E : a = 0 := by
    funext σ
    have he (k : Nat) (hk : k ≤ p) : k ≤ (σ.val ⟨k,by omega⟩).val := by
      induction k with
      | zero => omega
      | succ k ih =>
        have t := σ.property ⟨k,by omega⟩ ⟨k+1,by omega⟩ (Nat.lt_succ_self k)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) t)
    have := he p le_rfl
    omega
  subst a
  rfl

abbrev RingData := OMA.S_mo_476427.CommRing
variable (R : RingData)

def ab : AbGroup :=
  ⟨R.carrier,R.zero,R.add,R.neg,R.add_assoc,R.zero_add,R.add_comm,R.add_left_neg⟩

lemma nz : R.neg R.zero = R.zero := neg_zero (G := (ab R).carrier)
lemma nn (x : R.carrier) : R.neg (R.neg x) = x := neg_neg (G := (ab R).carrier) x
lemma az (x : R.carrier) : R.add x R.zero = x := (R.add_comm _ _).trans (R.zero_add _)
lemma diff (x y : R.carrier) : R.add x (R.neg y) = R.zero ↔ x = y :=
  sub_eq_zero (a := (show (ab R).carrier from x)) (b := y)

lemma inject (d : Int) (hd : d < 0) (f g f' g')
    (h : cechDiffP1 R d f g = cechDiffP1 R d f' g') : f = f' ∧ g = g' := by
  have E (k : Int) : R.add (g.val.val (k-d)) (R.neg (f.val.val k)) =
      R.add (g'.val.val (k-d)) (R.neg (f'.val.val k)) := congrFun (congrArg Subtype.val h) k
  constructor <;> apply Subtype.ext <;> apply Subtype.ext <;> funext k
  · by_cases hk : k < 0
    · exact (f.property k hk).trans (f'.property k hk).symm
    have e := E k
    rw [g.property _ (by omega),g'.property _ (by omega),R.zero_add,R.zero_add] at e
    simpa only [nn] using congrArg R.neg e
  · by_cases hk : 0 < k
    · exact (g.property k hk).trans (g'.property k hk).symm
    have e := E (k+d)
    rw [show k+d-d = k by omega,f.property _ (by omega),f'.property _ (by omega),
      nz,az,az] at e
    exact e

lemma imageD (d : Int) (h : FinSuppInt R)
    (gap : ∀ k : Int, d < k → k < 0 → h.val k = R.zero) :
    ∃ f g, cechDiffP1 R d f g = h := by
  obtain ⟨N,hN⟩ := h.property
  let f : PolyNonneg R :=
    ⟨⟨fun k => if k < 0 then R.zero else R.neg (h.val k), N, by
      intro k hk
      simp only [hN k hk,nz,ite_self]⟩,fun k hk => if_pos hk⟩
  let g : PolyNonpos R :=
    ⟨⟨fun k => if k+d < 0 then h.val (k+d) else R.zero, N+d.natAbs, by
      intro k hk
      simp only [hN (k+d) (by omega),ite_self]⟩,by
        intro k hk
        dsimp only
        split
        · exact gap _ (by omega) (by omega)
        · rfl⟩
  refine ⟨f,g,Subtype.ext ?_⟩
  funext k
  dsimp only [cechDiffP1,f,g]
  rw [show k-d+d = k by omega]
  split
  · rw [nz,az]
  · rw [R.zero_add,nn]

def constP (a : R.carrier) : FinSuppInt R :=
  ⟨fun k => if k = 0 then a else R.zero,0,fun k hk => if_neg (by omega)⟩

abbrev Ker := {p : PolyNonneg R × PolyNonpos R //
  cechDiffP1 R 0 p.1 p.2 = ⟨fun _ => R.zero,0,fun _ _ => rfl⟩}

def embed (a : R.carrier) : Ker R :=
  ⟨(⟨constP R a,fun k hk => if_neg (by omega)⟩,
    ⟨constP R a,fun k hk => if_neg (by omega)⟩),by
      apply Subtype.ext
      funext k
      dsimp only [cechDiffP1]
      rw [Int.sub_zero]
      exact (diff R _ _).mpr rfl⟩

lemma recover (x : Ker R) : embed R (x.val.1.val.val 0) = x := by
  rcases x with ⟨⟨f,g⟩,h⟩
  have E (k : Int) : g.val.val k = f.val.val k := by
    have e : R.add (g.val.val (k-0)) (R.neg (f.val.val k)) = R.zero :=
      congrFun (congrArg Subtype.val h) k
    rw [Int.sub_zero] at e
    exact (diff R _ _).mp e
  have e : constP R (f.val.val 0) = f.val := by
    apply Subtype.ext
    funext k
    dsimp only [constP]
    split
    · subst k; rfl
    · by_cases hk : k < 0
      · exact (f.property k hk).symm
      · exact (g.property k (by omega)).symm.trans (E k)
  exact Subtype.ext (Prod.ext (Subtype.ext e)
    (Subtype.ext (e.trans (Subtype.ext (funext fun k => (E k).symm)))))

lemma above (T : CohomTheory n) (X : T.Obj) (hx : T.IsAcyclic X)
    (q : Nat) (hq : q > n) (z : (T.H q X).carrier) : z = (T.H q X).zero := by
  obtain ⟨a⟩ := compareH T X hx q
  exact (iso a).symm.injective ((vanish hq _).trans (map_zero (iso a).symm).symm)

end CechProof

open CechProof

theorem OMA.solution : type_of% @OMA.S_mo_476427.main := by
  refine ⟨fun _ F => ⟨dd F,base F⟩,
    fun _ T X hx => ⟨compareH T X hx,above T X hx⟩,?_,?_⟩
  · intro k n m V x hx
    obtain ⟨i,hi⟩ := x.proj_nonzero
    exact ⟨i,hx,hi⟩
  · intro R
    refine ⟨⟨inject R (-1) (by decide),fun h => imageD R (-1) h (by intros; omega)⟩,
      ⟨fun h => imageD R 0 h (by intros; omega),
        embed R,fun x => x.val.1.val.val 0,fun _ => rfl,recover R⟩,
      inject R (-2) (by decide),?_⟩
    intro h
    constructor
    · rintro ⟨f,g,rfl⟩
      dsimp only [cechDiffP1]
      rw [g.property _ (by decide),f.property _ (by decide),nz,R.zero_add]
    · intro he
      apply imageD
      intro k hk hk'
      rwa [show k = -1 by omega]
