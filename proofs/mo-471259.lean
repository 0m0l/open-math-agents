import OMAStatements.S_mo_471259
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Continuous

open OMA.S_mo_471259
noncomputable section
namespace Descent
universe u

variable {X Y Z : Type u} [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
  [tZ : TopologicalSpace Z]

lemma pair {f : X → Y} {g : X → Z} (hf : Continuous f) (hg : Continuous g) :
    @Continuous X (Y × Z) tX (prodTop tY tZ) (fun x => (f x, g x)) := by
  constructor
  intro U h
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨V,W,hV,hW,hxV,hxW,sub⟩ := h (f x,g x) hx
  exact ⟨f ⁻¹' V ∩ g ⁻¹' W, fun a ha => sub _ _ ha.1 ha.2,
    (hf.1 V hV).inter (hg.1 W hW), hxV,hxW⟩

lemma cf : @Continuous (X × Y) X (prodTop tX tY) tX Prod.fst :=
  ⟨fun U h _ hx => ⟨U,Set.univ,h,tY.isOpen_univ,hx,trivial,fun _ _ a _ => a⟩⟩

lemma cs : @Continuous (X × Y) Y (prodTop tX tY) tY Prod.snd :=
  ⟨fun U h _ hx => ⟨Set.univ,U,tX.isOpen_univ,h,trivial,hx,fun _ _ _ a => a⟩⟩

lemma comb {D E : Type u} [AddCommGroup E] (s : D → E → E)
    {r : ℕ} (a : Fin r → D) (b : Fin r → E) :
    modLinComb (· + ·) 0 s r a b = ∑ i, s (a i) (b i) := by
  suffices ∀ (k : ℕ) (hk : k ≤ r),
      Nat.rec (motive := fun _ => E) 0 (fun j v =>
        if h : j < r then v + s (a ⟨j,h⟩) (b ⟨j,h⟩) else v) k =
      ∑ i : Fin k, s (a (Fin.castLE hk i)) (b (Fin.castLE hk i)) from this r le_rfl
  intro k
  induction k with
  | zero => intro; simp
  | succ k ih =>
    intro hk
    rw [Fin.sum_univ_castSucc]
    simp only [dif_pos (show k < r from hk), ih (Nat.le_of_succ_le hk)]
    rfl

variable {G C : Type u} [Group G] [tG : TopologicalSpace G]
  [Field C] [tC : TopologicalSpace C] {A : GalField G C} {r : ℕ}
  {hG : IsTopGroup G} {hC : IsTopRing C} {S T : GSp G}


abbrev groupOf (a : X → X → X) (z : X) (n : X → X)
    (ass : ∀ x y w, a (a x y) w = a x (a y w))
    (comm : ∀ x y, a x y = a y x) (za : ∀ x, a z x = x)
    (nc : ∀ x, a (n x) x = z) : AddCommGroup X :=
  letI : Add X := ⟨a⟩
  letI : Zero X := ⟨z⟩
  letI : Neg X := ⟨n⟩
  { AddGroup.ofLeftAxioms ass za nc with add_comm := comm }

instance rg (V : ContSemilinRep A r) : AddCommGroup V.carrier :=
  groupOf V.add V.zero V.neg V.add_assoc V.add_comm V.zero_add V.neg_add_cancel
instance rm (V : ContSemilinRep A r) : Module C V.carrier :=
  letI : SMul C V.carrier := ⟨V.smul⟩
  Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul
instance eg (E : ProEtVecBundle hG hC A r) (S : GSp G) : AddCommGroup (E.sec S) :=
  groupOf E.add E.zero E.neg E.add_assoc E.add_comm E.zero_add E.neg_add_cancel

lemma oe {a b : OhatSec A S} (h : ∀ x, a.toFun x = b.toFun x) : a = b := by
  cases a; cases b; congr; exact funext h

lemma ge {a b : GHom S T} (h : ∀ x, a.toFun x = b.toFun x) : a = b := by
  cases a; cases b; congr; exact funext h

def orb (hG : IsTopGroup G) (S : GSp G) (s : S.carrier) : GHom (coverGSp G hG) S :=
  ⟨fun x => S.act x s, S.continuous_act.comp (pair continuous_id continuous_const),
    fun g x => S.mul_act g x s⟩

lemma scal (a : OhatSec A (coverGSp G hG)) :
    ohatOfScalar hG A (a.toFun (1:G)) = a := by
  apply oe
  intro x
  change G at x
  exact (a.map_act x (1:G)).symm.trans (congrArg a.toFun (mul_one (x : G)))

abbrev B (hG : IsTopGroup G) (S : GSp G) :=
  prodGSp (coverGSp G hG) (trivGSp G S)

def ins (hG : IsTopGroup G) (S : GSp G) (s : S.carrier) :
    GHom (coverGSp G hG) (B hG S) :=
  ⟨fun x => (x,s), pair continuous_id continuous_const, fun _ _ => rfl⟩

def spread (hG : IsTopGroup G) (S : GSp G) (A : GalField G C)
    (f : S.carrier → C) (hf : Continuous f) : OhatSec A (B hG S) :=
  ⟨fun p => A.smul p.1 (f p.2), A.continuous_smul.comp (pair cf (hf.comp cs)),
    fun g p => A.mul_smul g p.1 _⟩

lemma freeExt {a b : OhatSec A (B hG S)}
    (h : ∀ s : S.carrier, a.toFun ((1:G),s) = b.toFun ((1:G),s)) : a = b := by
  apply oe
  rintro ⟨x,s⟩
  change G at x
  have e := (a.map_act x ((1:G),s)).trans
    ((congrArg (A.smul x) (h s)).trans (b.map_act x ((1:G),s)).symm)
  change a.toFun ((x:G)*1,s) = b.toFun ((x:G)*1,s) at e
  erw [mul_one] at e
  exact e

def twist (hG : IsTopGroup G) (S : GSp G) :
    GHom (B hG S) (prodGSp (coverGSp G hG) S) :=
  ⟨fun p => (p.1,S.act p.1 p.2), pair cf S.continuous_act,
    fun g p => Prod.ext rfl (S.mul_act g p.1 p.2)⟩

def untwist (hG : IsTopGroup G) (S : GSp G) :
    GHom (prodGSp (coverGSp G hG) S) (B hG S) where
  toFun p := (p.1,S.act (show G from p.1)⁻¹ p.2)
  continuous_toFun := pair cf (S.continuous_act.comp (pair (hG.continuous_inv.comp cf) cs))
  map_act g p := by
    refine Prod.ext rfl ?_
    change S.act (g * (show G from p.1))⁻¹ (S.act g p.2) = S.act (show G from p.1)⁻¹ p.2
    rw [← S.mul_act, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

variable (E : ProEtVecBundle hG hC A r)
abbrev F (E : ProEtVecBundle hG hC A r) := E.sec (coverGSp G hG)
def scalar (c : C) (x : F E) := E.smul (ohatOfScalar hG A c) x
def val (x : E.sec S) (s : S.carrier) : F E := E.pull (orb hG S s) x
lemma natval (f : GHom S T) (x : E.sec T) (s : S.carrier) :
    val E (E.pull f x) s = val E x (f.toFun s) := by
  unfold val
  rw [← E.pull_comp, show gHomComp f (orb hG S s) = orb hG T (f.toFun s)
    from ge (fun a => f.map_act a s)]

lemma equiv (x : E.sec S) (g : G) (s : S.carrier) :
    val E x (S.act g s) = E.pull (deckR hG g) (val E x s) := by
  unfold val
  rw [← E.pull_comp, show gHomComp (orb hG S s) (deckR hG g) = orb hG S (S.act g s)
    from ge (fun a => S.mul_act a g s)]

lemma valOne (x : F E) : val E x (1:G) = x := by
  unfold val
  rw [show orb hG (coverGSp G hG) (1:G) = gHomId _ from ge (fun a => @mul_one G _ a), E.pull_id]

def linear (e : Fin r → F E) (c : Fin r → C) : F E := ∑ i, scalar E (c i) (e i)

def build (S : GSp G) (e : Fin r → F E) (a : Fin r → OhatSec A (B hG S)) :=
  ∑ i, E.smul (a i) (E.pull (fstGSp _ _) (e i))

def Free (e : Fin r → F E) := ∀ (S : GSp G) (x : E.sec (B hG S)),
  ∃! a, x = build E S e a

lemma free : ∃ e, Free E e := by
  obtain ⟨e,h⟩ := E.locally_free
  refine ⟨e,fun S x => ?_⟩
  have hh : ∃! a : Fin r → OhatSec A (B hG S),
      x = modLinComb (· + ·) 0 E.smul r a
        (fun i => E.pull (fstGSp _ _) (e i)) := h S x
  simp only [comb] at hh
  exact hh

def pullAdd (f : GHom S T) : E.sec T →+ E.sec S :=
  AddMonoidHom.mk' (E.pull f) (E.pull_add f)

lemma readBuild (e : Fin r → F E) (a : Fin r → OhatSec A (B hG S)) (s : S.carrier) :
    E.pull (ins hG S s) (build E S e a) =
      linear E e (fun i => (a i).toFun ((1:G),s)) := by
  change pullAdd E (ins hG S s) (build E S e a) = _
  unfold build linear
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change E.pull (ins hG S s) (E.smul _ _) = _
  rw [E.pull_smul, ← E.pull_comp]
  have hi : gHomComp (fstGSp (coverGSp G hG) (trivGSp G S)) (ins hG S s) =
      gHomId _ := rfl
  rw [hi, E.pull_id, ← scal (ohatPull (ins hG S s) (a i))]
  rfl

variable {E} {e : Fin r → F E}

lemma bij (he : Free E e) : Function.Bijective (linear E e) := by
  let P := ptGSp G
  let f := fstGSp (coverGSp G hG) (trivGSp G P)
  have exp (c : Fin r → C) : E.pull f (linear E e c) =
      build E P e (fun i => ohatPull f (ohatOfScalar hG A (c i))) := by
    change pullAdd E f (linear E e c) = _
    unfold linear build
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => E.pull_smul f _ _
  constructor
  · intro c d h
    have eq := (he P (E.pull f (linear E e c))).unique (exp c)
      ((congrArg (E.pull f) h).trans (exp d))
    funext i
    have q := congrArg (fun a : OhatSec A (B hG P) => a.toFun ((1:G),PUnit.unit))
      (congrFun eq i)
    change A.smul 1 (c i) = A.smul 1 (d i) at q
    simpa only [A.one_smul] using q
  · intro x
    obtain ⟨a,ha,_⟩ := he P (E.pull f x)
    refine ⟨_, (readBuild E e a PUnit.unit).symm.trans ?_⟩
    rw [← ha, ← E.pull_comp]
    exact E.pull_id x

lemma detect (he : Free E e) (x y : E.sec (B hG S))
    (h : ∀ s, E.pull (ins hG S s) x = E.pull (ins hG S s) y) : x = y := by
  obtain ⟨a,rfl,_⟩ := he S x
  obtain ⟨b,rfl,_⟩ := he S y
  apply congrArg (build E S e)
  funext i
  apply freeExt
  intro s
  specialize h s
  rw [readBuild,readBuild] at h
  exact congrFun ((bij he).1 h) i

lemma slice (x : E.sec (prodGSp (coverGSp G hG) S)) (s : S.carrier) :
    E.pull (ins hG S s) (E.pull (twist hG S) x) = val E x ((1:G),s) := by
  rw [← E.pull_comp]
  unfold val
  congr 1
  apply ge
  intro g
  change G at g
  exact Prod.ext (mul_one g).symm rfl

lemma pointwise (x y : E.sec S) (h : ∀ s, val E x s = val E y s) : x = y := by
  obtain ⟨b,hb⟩ := free E
  apply E.sheaf_inj S
  have eq := detect hb (E.pull (twist hG S) (E.pull (coverProj hG S) x))
    (E.pull (twist hG S) (E.pull (coverProj hG S) y)) (fun s => by
      erw [slice,slice,natval,natval]; apply h)
  have hi : gHomComp (twist hG S) (untwist hG S) = gHomId _ := by
    apply ge
    intro p
    refine Prod.ext rfl ?_
    change S.act p.1 (S.act (show G from p.1)⁻¹ p.2) = p.2
    erw [← S.mul_act, mul_inv_cancel, S.one_act]
  have q := congrArg (E.pull (untwist hG S)) eq
  simp only [← E.pull_comp (twist hG S) (untwist hG S), hi, E.pull_id] at q
  exact q

lemma family (he : Free E e) (x : E.sec S) :
    ∃ c : S.carrier → Fin r → C, (∀ i, Continuous fun s => c s i) ∧
      ∀ s, val E x s = linear E e (c s) := by
  obtain ⟨a,ha,_⟩ := he S (E.pull (gHomComp (coverProj hG S) (twist hG S)) x)
  refine ⟨fun s i => (a i).toFun ((1:G),s),
    fun i => (a i).continuous_toFun.comp (pair continuous_const continuous_id), fun s => ?_⟩
  rw [← readBuild, ← ha, ← E.pull_comp]
  rfl

def psi (E : ProEtVecBundle hG hC A r) : ContSemilinRep A r where
  carrier := F E
  add := E.add
  zero := E.zero
  neg := E.neg
  smul := scalar E
  add_assoc := E.add_assoc
  add_comm := E.add_comm
  zero_add := E.zero_add
  neg_add_cancel := E.neg_add_cancel
  one_smul x := by
    unfold scalar
    rw [show ohatOfScalar hG A 1 = ohatOne A _ from oe (fun g => A.map_one g), E.one_smul]
  mul_smul a b x := by
    unfold scalar
    rw [show ohatOfScalar hG A (a*b) = ohatMul hC (ohatOfScalar hG A a)
      (ohatOfScalar hG A b) from oe (fun g => A.map_mul g a b), E.mul_smul]
  add_smul a b x := by
    unfold scalar
    rw [show ohatOfScalar hG A (a+b) = ohatAdd hC (ohatOfScalar hG A a)
      (ohatOfScalar hG A b) from oe (fun g => A.map_add g a b), E.add_smul]
  smul_add a := E.smul_add _
  act g := E.pull (deckR hG g)
  one_act x := by
    rw [show deckR hG 1 = gHomId _ from ge (fun a => @mul_one G _ a), E.pull_id]
  mul_act g h x := by
    rw [← E.pull_comp, show gHomComp (deckR hG h) (deckR hG g) = deckR hG (g*h)
      from ge (fun a => mul_assoc (show G from a) g h)]
  act_add g := E.pull_add _
  act_smul g c x := by
    unfold scalar
    rw [E.pull_smul, show ohatPull (deckR hG g) (ohatOfScalar hG A c) =
      ohatOfScalar hG A (A.smul g c) from oe (fun x => A.mul_smul x g c)]
  has_cont_basis := by
    obtain ⟨b,hb⟩ := free E
    choose c hc he using fun j => family hb (b j)
    refine ⟨b,fun g i j => c j g i, ?_, ?_, fun i j => hc j i⟩
    · intro v
      obtain ⟨a,ha⟩ := (bij hb).2 v
      refine ⟨a,ha.symm.trans (comb (scalar E) a b).symm,fun d hd => (bij hb).1 ?_⟩
      exact (comb (scalar E) d b).symm.trans (hd.symm.trans ha.symm)
    · intro g j
      exact (he j g).trans (comb (scalar E) (c j g) b).symm

variable {V W U : ContSemilinRep A r}

abbrev Vec (C : Type u) (r : ℕ) := Fin r → C
def Good (V : ContSemilinRep A r) (f : X → V.carrier) :=
  ∀ l : V.carrier →ₗ[C] C, Continuous fun x => l (f x)

lemma csum (hC : IsTopRing C) {f : Fin r → X → C} (h : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i, f i x) := by
  induction r with
  | zero => simp; exact continuous_const
  | succ r ih =>
    simp only [Fin.sum_univ_castSucc]
    exact hC.continuous_add.comp (pair (ih (f := fun i => f i.castSucc)
      (fun i => h _)) (h _))

lemma goodSum (hC : IsTopRing C) {n : ℕ} (a : X → Fin n → C) (b : Fin n → V.carrier)
    (ha : ∀ i, Continuous (fun x => a x i)) :
    Good V (fun x => ∑ i, a x i • b i) := by
  intro l
  simp only [map_sum,map_smul,smul_eq_mul]
  exact csum hC (f := fun i x => a x i * l (b i))
    (fun i => hC.continuous_mul.comp (pair (ha i) continuous_const))

def lin (f : RepHom V W) : V.carrier →ₗ[C] W.carrier :=
  ⟨⟨f.toFun,f.map_add⟩,f.map_smul⟩

def actAdd (V : ContSemilinRep A r) (g : G) : V.carrier →+ V.carrier :=
  AddMonoidHom.mk' (V.act g) (V.act_add g)

lemma actSum (g : G) (a : Vec C r) (b : Fin r → V.carrier) :
    V.act g (∑ i, a i • b i) = ∑ i, A.smul g (a i) • V.act g (b i) := by
  change actAdd V g _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => V.act_smul _ _ _

def combo (V : ContSemilinRep A r) (b : Fin r → V.carrier) : Vec C r →ₗ[C] V.carrier where
  toFun a := ∑ i, a i • b i
  map_add' a d := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a d := by simp [Finset.smul_sum,mul_smul]

structure Frame (V : ContSemilinRep A r) where
  b : Fin r → V.carrier
  d : V.carrier ≃ₗ[C] Vec C r
  expand : ∀ x, x = ∑ i, d x i • b i
  read : ∀ a : Vec C r, d (∑ i, a i • b i) = a

def frame (V : ContSemilinRep A r) (b : Fin r → V.carrier)
    (h : Function.Bijective (combo V b)) : Frame V :=
  let L := LinearEquiv.ofBijective (combo V b) h
  ⟨b,L.symm,fun x => (L.apply_symm_apply x).symm,fun a => L.symm_apply_apply a⟩

lemma frames (hC : IsTopRing C) (V : ContSemilinRep A r) :
    ∃ D : Frame V, ∀ j, Good V (fun g => V.act g (D.b j)) := by
  obtain ⟨b,M,h,k,t⟩ := V.has_cont_basis
  have eq (a : Vec C r) : modLinComb V.add V.zero V.smul r a b = combo V b a :=
    comb V.smul a b
  simp only [eq] at h k
  have hb : Function.Bijective (combo V b) :=
    ⟨fun a d ha => (h _).unique rfl ha, fun x => (h x).exists.imp fun _ he => he.symm⟩
  refine ⟨frame V b hb, fun j => ?_⟩
  change Good V (fun g => V.act g (b j))
  simp only [k]
  exact goodSum hC (fun g i => M g i j) b (fun i => t i j)

def coord (D : Frame V) (i : Fin r) : V.carrier →ₗ[C] C :=
  (LinearMap.proj i).comp D.d.toLinearMap

lemma goodAct (hC : IsTopRing C) {f : X → V.carrier} (hf : Good V f)
    {g : X → G} (hg : Continuous g) : Good V (fun x => V.act (g x) (f x)) := by
  obtain ⟨D,h⟩ := frames hC V
  intro l
  have eq (x : X) : l (V.act (g x) (f x)) =
      ∑ i, A.smul (g x) (D.d (f x) i) * l (V.act (g x) (D.b i)) := by
    conv => lhs; rw [D.expand (f x), actSum, map_sum]
    simp only [map_smul,smul_eq_mul]
  simp only [eq]
  apply csum hC
  intro i
  exact hC.continuous_mul.comp (pair (A.continuous_smul.comp
    (pair hg (hf (coord D i)))) ((h i l).comp hg))

structure Sec (V : ContSemilinRep A r) (S : GSp G) where
  fn : S.carrier → V.carrier
  good : Good V fn
  eqv : ∀ g s, fn (S.act g s) = V.act g (fn s)

lemma se {x y : Sec V S} (h : ∀ s, x.fn s = y.fn s) : x = y := by
  cases x; cases y; congr; exact funext h

def plus (hC : IsTopRing C) (x y : Sec V S) : Sec V S where
  fn s := x.fn s + y.fn s
  good l := by
    simp only [map_add]
    exact hC.continuous_add.comp (pair (x.good l) (y.good l))
  eqv g s := by rw [x.eqv,y.eqv]; exact (V.act_add _ _ _).symm

def times (hC : IsTopRing C) (a : OhatSec A S) (x : Sec V S) : Sec V S where
  fn s := a.toFun s • x.fn s
  good l := by
    simp only [map_smul,smul_eq_mul]
    exact hC.continuous_mul.comp (pair a.continuous_toFun (x.good l))
  eqv g s := by rw [x.eqv,a.map_act]; exact (V.act_smul _ _ _).symm

def nilSec (V : ContSemilinRep A r) (S : GSp G) : Sec V S :=
  ⟨fun _ => 0, fun _ => continuous_const, fun g _ => (map_zero (actAdd V g)).symm⟩

def minus (hC : IsTopRing C) (x : Sec V S) : Sec V S where
  fn s := -x.fn s
  good l := by
    simp only [map_neg]
    exact hC.continuous_neg.comp (x.good l)
  eqv g s := by rw [x.eqv]; exact (map_neg (actAdd V g) _).symm

def restrict (f : GHom S T) (x : Sec V T) : Sec V S :=
  ⟨fun s => x.fn (f.toFun s), fun l => (x.good l).comp f.continuous_toFun,
    fun g s => by rw [f.map_act,x.eqv]⟩

def orbit (hG : IsTopGroup G) (hC : IsTopRing C) (V : ContSemilinRep A r)
    (x : V.carrier) : Sec V (coverGSp G hG) :=
  ⟨fun g => V.act g x, goodAct hC (f := fun _ : G => x)
    (fun _ => continuous_const) continuous_id, fun g a => V.mul_act g a x⟩

lemma secSum (hC : IsTopRing C) (a : Fin r → OhatSec A S) (b : Fin r → Sec V S) (s : S.carrier) :
    (modLinComb (plus hC) (nilSec V S) (times hC) r a b).fn s =
      ∑ i, (a i).toFun s • (b i).fn s := by
  let : AddCommGroup (Sec V S) := groupOf (plus hC) (nilSec V S) (minus hC)
    (fun _ _ _ => se fun _ => V.add_assoc _ _ _) (fun _ _ => se fun _ => V.add_comm _ _)
    (fun _ => se fun _ => V.zero_add _) (fun _ => se fun _ => V.neg_add_cancel _)
  let l : Sec V S →+ V.carrier := AddMonoidHom.mk' (fun x => x.fn s) (fun _ _ => rfl)
  exact (congrArg l (comb (times hC) a b)).trans (map_sum l _ _)

lemma localSec (hG : IsTopGroup G) (hC : IsTopRing C) (V : ContSemilinRep A r) :
    ∃ b : Fin r → Sec V (coverGSp G hG), ∀ (S : GSp G) (x : Sec V (B hG S)),
      ∃! a : Fin r → OhatSec A (B hG S), x =
        modLinComb (plus hC) (nilSec V _) (times hC) r a
          (fun i => restrict (fstGSp _ _) (b i)) := by
  obtain ⟨D,_⟩ := frames hC V
  refine ⟨fun i => orbit hG hC V (D.b i),fun S x => ?_⟩
  let b := fun i => restrict (fstGSp (coverGSp G hG) (trivGSp G S))
    (orbit hG hC V (D.b i))
  let v := fun s : S.carrier => x.fn ((1:G),s)
  let a := fun i => spread hG S A (fun s => D.d (v s) i)
    ((x.good (coord D i)).comp (pair continuous_const continuous_id))
  have read (c : Fin r → OhatSec A (B hG S)) (s : S.carrier) :
      (modLinComb (plus hC) (nilSec V _) (times hC) r c b).fn ((1:G),s) =
        ∑ i, (c i).toFun ((1:G),s) • D.b i := by
    erw [secSum]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => (c i).toFun ((1:G),s) • z)
      (V.one_act _)
  have ea (s : S.carrier) (i : Fin r) : (a i).toFun ((1:G),s) = D.d (v s) i :=
    A.one_smul _
  refine ⟨a,?_,?_⟩
  · let y := modLinComb (plus hC) (nilSec V _) (times hC) r a b
    have eq (s : S.carrier) : x.fn ((1:G),s) = y.fn ((1:G),s) := by
      unfold y
      erw [read]
      simp only [ea]
      exact D.expand _
    apply se
    rintro ⟨g,s⟩
    change G at g
    have q := (x.eqv g ((1:G),s)).trans ((congrArg (V.act g) (eq s)).trans
      (y.eqv g ((1:G),s)).symm)
    change x.fn (g*1,s) = y.fn (g*1,s) at q
    erw [mul_one] at q
    exact q
  · intro c hc
    funext i
    apply freeExt
    intro s
    have q := (congrArg (fun z : Sec V (B hG S) => z.fn ((1:G),s)) hc).trans (read c s)
    exact (congrFun ((congrArg D.d q).trans (D.read _)) i).symm.trans (ea s i).symm

def phi (hG : IsTopGroup G) (hC : IsTopRing C) (V : ContSemilinRep A r) :
    ProEtVecBundle hG hC A r where
  sec := Sec V
  add := plus hC
  zero := nilSec V _
  neg := minus hC
  smul := times hC
  add_assoc _ _ _ := se fun _ => V.add_assoc _ _ _
  add_comm _ _ := se fun _ => V.add_comm _ _
  zero_add _ := se fun _ => V.zero_add _
  neg_add_cancel _ := se fun _ => V.neg_add_cancel _
  one_smul _ := se fun _ => V.one_smul _
  mul_smul _ _ _ := se fun _ => V.mul_smul _ _ _
  smul_add _ _ _ := se fun _ => V.smul_add _ _ _
  add_smul _ _ _ := se fun _ => V.add_smul _ _ _
  pull := restrict
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  pull_add _ _ _ := rfl
  pull_smul _ _ _ := rfl
  sheaf_inj S x y h := se fun s => congrFun (congrArg Sec.fn h) ((1:G),s)
  sheaf_glue S x h := by
    have q (g k : G) (s : S.carrier) : x.fn (g,s) = x.fn (k,s) :=
      congrFun (congrArg Sec.fn h) ((g,k),s)
    refine ⟨⟨fun s => x.fn ((1:G),s),fun l => (x.good l).comp
      (pair continuous_const continuous_id), fun g s => ?_⟩, se fun p => q 1 p.1 p.2⟩
    exact (q 1 (g*1) _).trans (x.eqv g ((1:G),s))
  locally_free := localSec hG hC V

variable {D H : ProEtVecBundle hG hC A r}

def pm (hG : IsTopGroup G) (hC : IsTopRing C) (f : RepHom V W) :
    BundleHom (phi hG hC V) (phi hG hC W) where
  app S x := (⟨fun s => f.toFun (Sec.fn x s),fun l => Sec.good x (l.comp (lin f)),
    fun g s => (congrArg f.toFun (Sec.eqv x g s)).trans (f.map_act g _)⟩ : Sec W S)
  map_add _ _ _ := se fun _ => f.map_add _ _
  map_smul _ _ _ := se fun _ => f.map_smul _ _
  naturality _ _ := rfl

def qm (f : BundleHom E D) : RepHom (psi E) (psi D) :=
  ⟨f.app _, f.map_add _, fun c => f.map_smul _ (ohatOfScalar hG A c),
    fun g => f.naturality (deckR hG g)⟩

def eps (hG : IsTopGroup G) (hC : IsTopRing C) (V : ContSemilinRep A r) :
    RepHom (psi (phi hG hC V)) V where
  toFun x := (show Sec V (coverGSp G hG) from x).fn (1:G)
  map_add _ _ := rfl
  map_smul c x := congrArg (fun a => V.smul a (Sec.fn x (1:G))) (A.one_smul c)
  map_act g x := by
    change Sec.fn x (1*g) = V.act g (Sec.fn x (1:G))
    exact (congrArg (Sec.fn x) ((one_mul g).trans (mul_one g).symm)).trans
      (Sec.eqv x g (1:G))

lemma epsIso (hG : IsTopGroup G) (hC : IsTopRing C) (V : ContSemilinRep A r) :
    IsRepIso (eps hG hC V) := by
  refine ⟨⟨orbit hG hC V,fun x y => se fun g => V.act_add g x y,
    fun c x => se fun g => V.act_smul g c x, fun g x => se fun a => (V.mul_act a g x).symm⟩,
    fun x => se fun g => ?_, fun y => V.one_act y⟩
  change G at g
  exact (Sec.eqv x g (1:G)).symm.trans (congrArg (Sec.fn x) (mul_one g))

def eta (E : ProEtVecBundle hG hC A r) : BundleHom E (phi hG hC (psi E)) where
  app S x := (⟨val E x, by
    obtain ⟨b,hb⟩ := free E
    obtain ⟨c,hc,he⟩ := family hb x
    rw [funext he]
    exact goodSum (V := psi E) hC c b hc, equiv E x⟩ : Sec (psi E) S)
  map_add _ _ _ := se fun _ => E.pull_add _ _ _
  map_smul S a x := by
    apply se
    intro s
    have q : ohatPull (orb hG S s) a = ohatOfScalar hG A (a.toFun s) :=
      oe fun g => a.map_act g s
    exact (E.pull_smul (orb hG S s) a x).trans
      (congrArg (fun z => E.smul z (val E x s)) q)
  naturality f x := se (natval E f x)

lemma reconstruct (y : Sec (psi E) S) : ∃ x, (eta E).app S x = y := by
  obtain ⟨b,hb⟩ := free E
  let L : Frame (psi E) := frame (psi E) b (bij hb)
  let a := fun i => spread hG S A (fun s => L.d (y.fn s) i) (y.good (coord L i))
  let t := build E S b a
  let z := E.pull (untwist hG S) t
  have hz (s : S.carrier) : val E z ((1:G),s) = y.fn s := by
    rw [← slice]
    unfold z
    have q : gHomComp (untwist hG S) (twist hG S) = gHomId _ := by
      apply ge
      intro p
      refine Prod.ext rfl ?_
      change S.act (show G from p.1)⁻¹ (S.act p.1 p.2) = p.2
      erw [← S.mul_act, inv_mul_cancel, S.one_act]
    rw [← E.pull_comp (untwist hG S) (twist hG S), q, E.pull_id]
    unfold t
    rw [readBuild]
    have eq : (fun i => (a i).toFun ((1:G),s)) = L.d (y.fn s) :=
      funext fun _ => A.one_smul _
    rw [eq]
    exact (L.expand _).symm
  have allp (p : (prodGSp (coverGSp G hG) S).carrier) : val E z p = y.fn p.2 := by
    obtain ⟨g,s⟩ := p
    change G at g
    let u := S.act g⁻¹ s
    have q : (prodGSp (coverGSp G hG) S).act g ((1:G),u) = (g,s) := by
      refine Prod.ext (mul_one g) ?_
      change S.act g (S.act g⁻¹ s) = s
      rw [← S.mul_act,mul_inv_cancel,S.one_act]
    have he := equiv E z g ((1:G),u)
    erw [q,hz] at he
    exact he.trans ((y.eqv g u).symm.trans (congrArg y.fn (congrArg Prod.snd q)))
  obtain ⟨x,hx⟩ := E.sheaf_glue S z (pointwise _ _ fun p => by
    rw [natval E (coverProj1 hG S),natval E (coverProj2 hG S),allp,allp]; rfl)
  refine ⟨x,se fun s => ?_⟩
  exact (natval E (coverProj hG S) x ((1:G),s)).symm.trans
    ((congrArg (fun w => val E w ((1:G),s)) hx).trans (hz s))

lemma etaIso (E : ProEtVecBundle hG hC A r) : IsBundleIso (eta E) := by
  have inj (S : GSp G) : Function.Injective ((eta E).app S) :=
    fun x y h => pointwise x y (fun s => congrFun (congrArg Sec.fn h) s)
  choose f hf using fun S (y : (phi hG hC (psi E)).sec S) => reconstruct (E := E) (S := S) y
  refine ⟨⟨f,?_,?_,?_⟩,fun S x => inj S (hf S _),hf⟩
  · intro S x y
    apply inj
    rw [hf,(eta E).map_add,hf,hf]
  · intro S a x
    apply inj
    rw [hf,(eta E).map_smul,hf]
  · intro S T g x
    apply inj
    rw [hf,(eta E).naturality,hf]

def RI (V W : ContSemilinRep A r) := ∃ f : RepHom V W, IsRepIso f
def BI (E D : ProEtVecBundle hG hC A r) := ∃ f : BundleHom E D, IsBundleIso f

def rc (g : RepHom W U) (f : RepHom V W) : RepHom V U :=
  ⟨fun x => g.toFun (f.toFun x),fun x y => by rw [f.map_add,g.map_add],
    fun a x => by rw [f.map_smul,g.map_smul],fun a x => by rw [f.map_act,g.map_act]⟩

lemma RI.symm (h : RI V W) : RI W V := by
  obtain ⟨f,g,a,b⟩ := h
  exact ⟨g,f,b,a⟩

lemma RI.trans (h : RI V W) (k : RI W U) : RI V U := by
  obtain ⟨f,g,a,b⟩ := h
  obtain ⟨m,n,c,d⟩ := k
  exact ⟨rc m f,rc g n,fun x => (congrArg g.toFun (c _)).trans (a x),
    fun x => (congrArg m.toFun (b _)).trans (d x)⟩

lemma liftRI (hG : IsTopGroup G) (hC : IsTopRing C) (h : RI V W) :
    BI (phi hG hC V) (phi hG hC W) := by
  obtain ⟨f,g,a,b⟩ := h
  exact ⟨pm hG hC f,pm hG hC g,fun _ _ => se fun _ => a _,fun _ _ => se fun _ => b _⟩

lemma lowerBI (h : BI (phi hG hC V) (phi hG hC W)) : RI V W := by
  obtain ⟨f,g,a,b⟩ := h
  have t : RI (psi (phi hG hC V)) (psi (phi hG hC W)) :=
    ⟨qm f,qm g,a _,b _⟩
  exact RI.trans (RI.symm ⟨_,epsIso hG hC V⟩) (t.trans ⟨_,epsIso hG hC W⟩)

def bc (g : BundleHom D H) (f : BundleHom E D) : BundleHom E H :=
  ⟨fun S x => g.app S (f.app S x),fun S x y => by rw [f.map_add,g.map_add],
    fun S a x => by rw [f.map_smul,g.map_smul],fun a x => by rw [f.naturality,g.naturality]⟩

lemma BI.trans (h : BI E D) (k : BI D H) : BI E H := by
  obtain ⟨f,g,a,b⟩ := h
  obtain ⟨m,n,c,d⟩ := k
  exact ⟨bc m f,bc g n,fun S x => (congrArg (g.app S) (c S _)).trans (a S x),
    fun S x => (congrArg (m.app S) (b S _)).trans (d S x)⟩

section
omit tC
def unitV (C : Type u) [Field C] {r : ℕ} (j : Fin r) : Vec C r :=
  fun i => if i = j then 1 else 0

lemma std (x : Vec C r) : (∑ j, x j • unitV C j) = x := by
  funext i
  simp [Finset.sum_apply,unitV]

def mv (M : Mat C r) : Vec C r →ₗ[C] Vec C r where
  toFun x := ∑ j, x j • fun i => M i j
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

lemma entry (M : Mat C r) (x : Vec C r) (i : Fin r) :
    mv M x i = ∑ j, x j * M i j := by simp [mv,Finset.sum_apply]

lemma col (M : Mat C r) (j : Fin r) : mv M (unitV C j) = fun i => M i j := by
  funext i
  simp [entry,unitV]

lemma test {M N : Mat C r} (h : ∀ x, mv M x = mv N x) : M = N := by
  funext i j
  simpa only [col] using congrFun (h (unitV C j)) i

lemma sf (f : Fin r → C) : sumFin r f = ∑ j, f j := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih => rw [sumFin,Fin.sum_univ_castSucc,ih]

lemma prod (M N : Mat C r) (x : Vec C r) :
    mv (matMul M N) x = mv M (mv N x) := by
  change (∑ j, x j • fun i => matMul M N i j) =
    mv M (∑ j, x j • fun i => N i j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  congr 1
  funext i
  simp only [matMul,sf,entry,mul_comm]

lemma ident (x : Vec C r) : mv (matOne r) x = x := std x

end

def ga (A : GalField G C) (g : G) (x : Vec C r) : Vec C r := fun i => A.smul g (x i)
lemma ga1 (x : Vec C r) : ga A 1 x = x := funext fun _ => A.one_smul _
lemma ga2 (g h : G) (x : Vec C r) : ga A (g*h) x = ga A g (ga A h x) :=
  funext fun _ => A.mul_smul _ _ _
lemma onto (A : GalField G C) (g : G) : Function.Surjective (ga (r := r) A g) :=
  fun x => ⟨ga A g⁻¹ x,by rw [← ga2,mul_inv_cancel,ga1]⟩

lemma gaMat (A : GalField G C) (g : G) (M : Mat C r) (x : Vec C r) :
    ga A g (mv M x) = mv (matGalAct A g M) (ga A g x) := by
  let f : C →+ C := AddMonoidHom.mk' (A.smul g) (A.map_add g)
  funext i
  change f (mv M x i) = _
  rw [entry,entry,map_sum]
  exact Finset.sum_congr rfl fun j _ => A.map_mul _ _ _

variable (Z : ContCocycle A r)

def rho (g : G) (x : Vec C r) := mv (Z.toGL g).val (ga A g x)

lemma rho2 (g h : G) (x : Vec C r) :
    rho Z (g*h) x = rho Z g (rho Z h x) := by
  unfold rho
  rw [Z.cocycle_mul,prod,ga2,gaMat]

lemma cancel (P : GLMat C r) (x : Vec C r) : mv P.inv (mv P.val x) = x := by
  rw [← prod,P.inv_mul,ident]

lemma cancel' (P : GLMat C r) (x : Vec C r) : mv P.val (mv P.inv x) = x := by
  rw [← prod,P.mul_inv,ident]

def model (Z : ContCocycle A r) : ContSemilinRep A r where
  carrier := Vec C r
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  one_smul := one_smul C
  mul_smul := mul_smul
  smul_add := smul_add
  add_smul := add_smul
  act := rho Z
  one_act x := by
    have q := rho2 Z 1 1 x
    rw [one_mul] at q
    unfold rho at q ⊢
    rw [ga1,ga1] at q
    rw [ga1]
    exact ((show Function.Injective (mv (Z.toGL 1).val) from
      Function.LeftInverse.injective (cancel _)) q).symm
  mul_act := rho2 Z
  act_add g x y := by
    unfold rho
    rw [show ga A g (x+y) = ga A g x + ga A g y from funext fun i => A.map_add _ _ _,map_add]
  act_smul g c x := by
    unfold rho
    rw [show ga A g (c • x) = A.smul g c • ga A g x from
      funext fun i => A.map_mul _ _ _,map_smul]
  has_cont_basis := by
    refine ⟨unitV C,fun g => (Z.toGL g).val,?_,?_,Z.continuous_entries⟩
    · intro v
      simp only [comb,std]
      exact ⟨v,rfl,fun _ h => h.symm⟩
    · intro g j
      have q : ga A g (unitV C j) = unitV C j := by
        funext i
        simp only [ga,unitV]
        split
        · exact A.map_one _
        · exact A.map_zero _
      rw [comb,std,rho,q,col]

lemma repIso (f : RepHom V W) (h : Function.Bijective f.toFun) : RI V W := by
  let d := Equiv.ofBijective f.toFun h
  have inv (x : W.carrier) : f.toFun (d.symm x) = x := d.apply_symm_apply x
  refine ⟨f,⟨d.symm,?_,?_,?_⟩,d.symm_apply_apply,inv⟩
  · intro x y
    apply h.1
    rw [f.map_add,inv,inv,inv]
  · intro a x
    apply h.1
    rw [f.map_smul,inv,inv]
  · intro a x
    apply h.1
    rw [f.map_act,inv,inv]

lemma realize (hC : IsTopRing C) (V : ContSemilinRep A r) :
    ∃ Z : ContCocycle A r, RI V (model Z) := by
  obtain ⟨D,t⟩ := frames hC V
  let M := fun (g : G) (i j : Fin r) => D.d (V.act g (D.b j)) i
  have act (g : G) (x : V.carrier) :
      D.d (V.act g x) = mv (M g) (ga A g (D.d x)) := by
    conv => lhs; rw [D.expand x,actSum,map_sum]
    simp only [map_smul]
    rfl
  have law (g h : G) : M (g*h) = matMul (M g) (matGalAct A g (M h)) := by
    apply test
    intro x
    obtain ⟨y,rfl⟩ := onto A (g*h) x
    obtain ⟨v,rfl⟩ := D.d.surjective y
    rw [← act,V.mul_act,act,act,gaMat,prod,ga2]
  have first : M 1 = matOne r := by
    apply test
    intro x
    obtain ⟨v,rfl⟩ := D.d.surjective x
    have q := act 1 v
    rw [V.one_act,ga1] at q
    exact q.symm.trans (ident _).symm
  have right (g : G) : matMul (M g) (matGalAct A g (M g⁻¹)) = matOne r := by
    rw [← law,mul_inv_cancel,first]
  have left (g : G) : matMul (matGalAct A g (M g⁻¹)) (M g) = matOne r := by
    apply test
    intro x
    obtain ⟨y,rfl⟩ := onto A g x
    have q := congrArg (ga A g) (congrArg (fun N => mv N y) (right g⁻¹))
    simp only [inv_inv,prod,ident,gaMat] at q
    have z : matGalAct A g (matGalAct A g⁻¹ (M g)) = M g := by
      funext i j
      simp only [matGalAct,← A.mul_smul,mul_inv_cancel,A.one_smul]
    rw [z] at q
    rwa [prod,ident]
  let Z : ContCocycle A r :=
    ⟨fun g => ⟨M g,matGalAct A g (M g⁻¹),right g,left g⟩,
      fun i j => t j (coord D i),law⟩
  exact ⟨Z,repIso ⟨D.d,D.d.map_add,D.d.map_smul,act⟩ D.d.bijective⟩

def matrix (f : Vec C r →ₗ[C] Vec C r) : Mat C r := fun i j => f (unitV C j) i
lemma matrix_eq (f : Vec C r →ₗ[C] Vec C r) (x : Vec C r) : mv (matrix f) x = f x := by
  conv => rhs; rw [← std x,map_sum]
  simp only [map_smul]
  rfl

lemma classify (Z₁ Z₂ : ContCocycle A r) :
    RI (model Z₁) (model Z₂) ↔ IsCohomologous Z₁ Z₂ := by
  constructor
  · intro h
    obtain ⟨f,g,a,b⟩ := h
    let m : Vec C r →ₗ[C] Vec C r := ⟨⟨g.toFun,g.map_add⟩,g.map_smul⟩
    let n : Vec C r →ₗ[C] Vec C r := ⟨⟨f.toFun,f.map_add⟩,f.map_smul⟩
    have nm (x : Vec C r) : n (m x) = x := b x
    have mn (x : Vec C r) : m (n x) = x := a x
    refine ⟨⟨matrix m,matrix n,test fun x => ?_,test fun x => ?_⟩,?_⟩
    · rw [prod,matrix_eq,matrix_eq,mn,ident]
    · rw [prod,matrix_eq,matrix_eq,nm,ident]
    intro k
    apply test
    intro x
    obtain ⟨y,rfl⟩ := onto A k x
    change mv _ _ = mv (matMul (matMul (matrix n) _) (matGalAct A k (matrix m))) _
    rw [prod,prod,← gaMat,matrix_eq,matrix_eq]
    have q : n (rho Z₁ k (m y)) = rho Z₂ k (n (m y)) := f.map_act _ _
    rw [nm] at q
    exact q.symm
  · rintro ⟨P,hP⟩
    let d : Vec C r ≃ₗ[C] Vec C r := LinearEquiv.ofBijective (mv P.val)
      ⟨Function.LeftInverse.injective (cancel P),Function.RightInverse.surjective (cancel' P)⟩
    apply RI.symm
    refine repIso ⟨d,d.map_add,d.map_smul,?_⟩ d.bijective
    intro g x
    change mv P.val (rho Z₂ g x) = rho Z₁ g (mv P.val x)
    unfold rho
    erw [hP,prod,prod,cancel',gaMat]

lemma double (hG : IsTopGroup G) (A : GalField G C) (f : G → C) (hf : Continuous f) :
    ∃! a : OhatSec A (prodGSp (coverGSp G hG) (coverGSp G hG)),
      ∀ g : G, a.toFun ((1:G),g) = f g := by
  let L := coverGSp G hG
  let a := ohatPull (untwist hG L) (spread hG L A f hf)
  have ha (g : G) : a.toFun ((1:G),g) = f g := by
    change A.smul 1 (f (1⁻¹*g)) = f g
    rw [inv_one,one_mul,A.one_smul]
  refine ⟨a,ha,fun b hb => oe ?_⟩
  rintro ⟨x,y⟩
  change G at x y
  let p := ((1:G),x⁻¹*y)
  have q : (prodGSp L L).act x p = (x,y) :=
    Prod.ext (mul_one x) (mul_inv_cancel_left x y)
  exact (congrArg b.toFun q.symm).trans ((b.map_act x p).trans
    ((congrArg (A.smul x) ((hb _).trans (ha _).symm)).trans
      ((a.map_act x p).symm.trans (congrArg a.toFun q))))

end Descent
open Descent

theorem OMA.solution : type_of% @OMA.S_mo_471259.main := by
  intro G C _ tG hG _ tC hC A r
  refine ⟨⟨fun a g => (a.map_act g PUnit.unit).symm,?_,A.one_smul,scal,?_,
    double hG A⟩,?_,?_⟩
  · intro c h
    exact ⟨⟨fun _ => c,continuous_const,fun g _ => (h g).symm⟩,rfl,
      fun a ha => oe fun _ => ha⟩
  · intro g a
    exact (congrArg a.toFun ((one_mul g).trans (mul_one g).symm)).trans
      (a.map_act g (1:G))
  · refine ⟨phi hG hC,fun {_ _} => pm hG hC,psi,fun {_ _} => qm,
      ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩,?_,?_,?_,
      ⟨eps hG hC,epsIso hG hC,?_⟩,⟨eta,etaIso,?_⟩⟩
    · intro V
      refine ⟨fun x => (show Sec V (ptGSp G) from x).fn PUnit.unit,
        fun x g => (Sec.eqv x g PUnit.unit).symm,fun v hv => ?_⟩
      exact ⟨(⟨fun _ => v,fun _ => continuous_const,fun g _ => (hv g).symm⟩ :
        Sec V (ptGSp G)),rfl,fun _ h => se fun _ => h⟩
    · intros; rfl
    · intros; rfl
    · intros; rfl
    · intro E D f S x
      exact se fun s => f.naturality (orb hG S s) x
  · refine ⟨fun Z => phi hG hC (model Z),fun E => ?_,fun Z W => ?_⟩
    · obtain ⟨Z,h⟩ := realize hC (psi E)
      exact ⟨Z,BI.trans ⟨_,etaIso E⟩ (liftRI hG hC h)⟩
    · exact ⟨fun h => (classify Z W).mp (lowerBI h),
        fun h => liftRI hG hC ((classify Z W).mpr h)⟩
