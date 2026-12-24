import OMAStatements.S_mo_448473
import Mathlib

open OMA.S_mo_448473 Polynomial
namespace Blow
noncomputable section

instance cr (R : CommRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

variable {P B A : CommRingData} {r : ℕ}

def hom (p : RingHomData P B) : P.Carrier →+* B.Carrier :=
  ⟨⟨⟨p.toFun, p.map_one⟩, p.map_mul⟩, p.map_zero, p.map_add⟩

lemma fs (f : Fin r → P.Carrier) :
    finSumR P f r le_rfl = ∑ i, f i := by
  suffices ∀ k (h : k ≤ r), finSumR P f k h = ∑ i : Fin k, f (i.castLE h) from
    this r le_rfl
  intro k h
  induction k with
  | zero => simp [finSumR]; rfl
  | succ k ih => rw [finSumR, ih, Fin.sum_univ_castSucc]; rfl

lemma single (g : Fin 1 → P.Carrier) (x : P.Carrier) :
    InIdeal P g x ↔ ∃ c : P.Carrier, x = c * g 0 := by
  unfold InIdeal InIdealPrefix
  simp only [fs, Fin.sum_univ_one]
  exact ⟨fun ⟨c,h⟩ => ⟨c 0,h⟩, fun ⟨c,h⟩ => ⟨fun _ => c,h⟩⟩

def D {ι : RingHomData A P} (d : OMA.S_mo_448473.Derivation A P ι) :
    P.Carrier →+ P.Carrier where
  toFun := d.toFun
  map_zero' := (congrArg d.toFun ι.map_zero.symm).trans (d.map_base _)
  map_add' := d.map_add

def lin (g c : Fin r → P.Carrier) := ∑ i, c i * g i

lemma member (g c : Fin r → P.Carrier) : InIdeal P g (lin g c) :=
  ⟨c, (fs _).symm⟩

lemma rep (g : Fin r → P.Carrier) (x : P.Carrier) (h : InIdeal P g x) :
    ∃ c, x = lin g c := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.trans (fs _)⟩

lemma same (g : Fin r → P.Carrier) (p : P.Carrier →+* B.Carrier)
    (ker : ∀ x, p x = 0 ↔ InIdeal P g x)
    (c b : Fin r → P.Carrier) (h : ∀ i, p (c i) = p (b i)) :
    mkConormal P g _ (member g c) = mkConormal P g _ (member g b) := by
  apply Quot.sound
  have he (i) := rep g (c i - b i) ((ker _).mp (by rw [map_sub,h,sub_self]))
  choose u hu using he
  refine ⟨u,?_⟩
  change lin g c - lin g b = _
  simp only [fs, lin, ← Finset.sum_sub_distrib, ← sub_mul, hu, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_assoc _ _ _).trans (congrArg (u i j * ·) (mul_comm _ _))

lemma exactMod (B : CommRingData) (u x : B.Carrier) :
    mkModElem B u x = mkModElem B u B.zero ↔ ∃ a : B.Carrier, x = a * u := by
  let L : ModElem B u → Prop := Quot.lift (fun y : B.Carrier => ∃ a, y = a * u) (by
    intro a b h
    obtain ⟨q,hq⟩ := h
    change a - b = q * u at hq
    apply propext
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c-q,by rw [sub_mul,← hc,← hq]; ring⟩
    · rintro ⟨c,hc⟩
      exact ⟨c+q,by rw [add_mul,← hc,← hq]; ring⟩)
  constructor
  · intro h
    change L (mkModElem B u x)
    rw [h]
    exact ⟨0,(zero_mul u).symm⟩
  · rintro ⟨a,rfl⟩
    apply Quot.sound
    exact ⟨a,sub_zero _⟩

def pack {T : Type} [CommRing T] (f : ℕ → T) (h : ∃ n, ∀ i ≥ n, f i = 0) :
    Polynomial T :=
  .ofFinsupp (.ofCoeff (.ofSupportFinite f (by
    obtain ⟨n,hn⟩ := h
    exact (Set.finite_Iio n).subset fun i hi => lt_of_not_ge fun e => hi (hn i e))))

def polys (R : CommRingData) : PolyOver R ≃ Polynomial R.Carrier where
  toFun p := pack p.coeff p.bound
  invFun p := ⟨p.coeff, p.natDegree + 1, fun _ h => coeff_eq_zero_of_natDegree_lt h⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl

def ip (p : IntPoly) := pack p.coeff p.bound

lemma inj : Function.Injective ip := by
  intro p q h
  have e : p.coeff = q.coeff := congrArg Polynomial.coeff h
  cases p; cases q; congr

lemma iz : ip intPolyZero = 0 := by ext; exact (coeff_zero _).symm
lemma io : ip intPolyOne = 1 := by ext; rw [coeff_one]; rfl
lemma ix : ip intPolyX = X := by ext; simp only [coeff_X, @eq_comm ℕ 1]; rfl
lemma ia (a b) : ip (intPolyAdd a b) = ip a + ip b := by ext; rw [coeff_add]; rfl
lemma ine (a) : ip (intPolyNeg a) = -ip a := by ext; rw [coeff_neg]; rfl
lemma im (a b) : ip (intPolyMul a b) = ip a * ip b := by
  have s (f : ℕ → ℤ) (n) : intFinSum f n = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp [intFinSum]
    | succ n ih => rw [intFinSum, ih, Finset.sum_range_succ]
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact s (fun k => a.coeff k * b.coeff (n-k)) (n+1)
lemma ish (a) : ip (intPolyShift3 a) = ip a * X ^ 3 := by
  ext; rw [coeff_mul_X_pow']; rfl

lemma ce {a b : CuspRing} (h : ip a.p0 = ip b.p0) (k : ip a.p1 = ip b.p1) : a = b := by
  cases a; cases b; congr <;> apply inj <;> assumption

lemma ne' {a b : NodeRing} (h : ip a.px = ip b.px) (k : ip a.qy = ip b.qy) : a = b := by
  cases a; cases b; congr <;> apply inj <;> assumption

def RC : CommRingData := by
  refine ⟨CuspRing,cuspZero,cuspOne,cuspAdd,cuspNeg,cuspMul,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intros
    apply ce <;> simp only [cuspZero,cuspOne,cuspAdd,cuspNeg,cuspMul,ia,ine,im,ish,iz,io] <;> ring

def AN : CommRingData := by
  refine ⟨NodeRing,nodeZero,nodeOne,nodeAdd,nodeNeg,nodeMul,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intros
    apply ne' <;> simp only [nodeZero,nodeOne,nodeAdd,nodeNeg,nodeMul,ia,ine,im,iz,io] <;> ring

def BZ : CommRingData := by
  refine ⟨IntPoly,intPolyZero,intPolyOne,intPolyAdd,intPolyNeg,intPolyMul,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros; apply inj; simp only [ia,ine,im,iz,io] <;> ring

lemma cuspEq : cuspMul cuspU cuspU = cuspMul cuspV (cuspMul cuspV cuspV) := by
  apply ce <;> simp only [cuspMul,cuspU,cuspV,ia,im,ish,io,ix,iz] <;> ring

lemma singular (g : CuspRing)
    (hg : ∃ a b, g = cuspAdd (cuspMul a cuspU) (cuspMul b cuspV))
    (hu : ∃ q, cuspU = cuspMul q g) (hv : ∃ q, cuspV = cuspMul q g) : False := by
  obtain ⟨a,b,e⟩ := hg
  obtain ⟨q,h⟩ := hu
  obtain ⟨p,k⟩ := hv
  have z : g.p0.coeff 0 = 0 := by
    rw [e]; simp [cuspAdd,cuspMul,cuspU,cuspV,intPolyAdd,intPolyMul,intPolyShift3,
      intFinSum,intPolyOne,intPolyZero,intPolyX]
  have u := congrArg (fun x => x.p1.coeff 0) h
  have v := congrArg (fun x => x.p1.coeff 0) k
  have w := congrArg (fun x => x.p0.coeff 1) k
  simp [cuspMul,cuspU,cuspV,intPolyAdd,intPolyMul,intPolyShift3,intFinSum,
    intPolyOne,intPolyZero,intPolyX,z] at u v w
  grind

def proj : RingHomData AN BZ := ⟨fun a : NodeRing => a.px,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

def gy : Fin 1 → AN.Carrier := fun _ => nodeY

lemma nk (a : AN.Carrier) : proj.toFun a = BZ.zero ↔ InIdeal AN gy a := by
  rw [single]
  change (a : NodeRing).px = intPolyZero ↔ ∃ c : NodeRing, a = nodeMul c nodeY
  constructor
  · intro h
    have z : (ip (a : NodeRing).qy).coeff 0 = 0 := by
      change (a : NodeRing).qy.coeff 0 = 0
      rw [← (a : NodeRing).match0,h]; rfl
    obtain ⟨p,hp⟩ := X_dvd_iff.mpr z
    let b : IntPoly := ⟨p.coeff, p.natDegree + 1, fun _ l => coeff_eq_zero_of_natDegree_lt l⟩
    have hb : ip b = p := by ext; rfl
    refine ⟨⟨b,b,rfl⟩,ne' ?_ ?_⟩
    · simp [nodeMul,nodeY,h,im,iz]
    · simp [nodeMul,nodeY,hp,im,ix,hb,mul_comm]
  · rintro ⟨c,rfl⟩
    apply inj
    simp [nodeMul,nodeY,im,iz]

lemma sep (hy : InIdeal AN gy nodeY) (hz : InIdeal AN gy AN.zero) :
    mkConormal AN gy nodeY hy ≠ mkConormal AN gy AN.zero hz := by
  let L : Conormal AN gy → ℤ := Quot.lift
    (fun x : {x : AN.Carrier // InIdeal AN gy x} => (x.val : NodeRing).qy.coeff 1) (by
      intro x y h
      obtain ⟨u,hu⟩ := h
      simp only [fs, Fin.sum_univ_one] at hu
      change nodeAdd x.val (nodeNeg y.val) = nodeMul (u 0 0) (nodeMul nodeY nodeY) at hu
      have e := congrArg (fun a => a.qy.coeff 1) hu
      simp [nodeAdd,nodeNeg,nodeMul,nodeY,intPolyAdd,intPolyNeg,intPolyMul,
        intFinSum,intPolyX] at e
      omega)
  intro h
  have e := congrArg L h
  exact one_ne_zero (show (1 : ℤ) = 0 from e)

lemma bad : ¬ IsRegularSeq AN (fun i : Fin 2 => if i.val = 0 then nodeX else nodeY) := by
  intro h
  have eq : nodeMul nodeX nodeY = nodeZero := by
    apply ne' <;> simp [nodeMul,nodeX,nodeY,nodeZero,im,iz]
  obtain ⟨c,hc⟩ := h 0 nodeY ⟨fun _ => nodeZero,eq⟩
  change nodeY = nodeZero at hc
  exact one_ne_zero (show (1 : ℤ) = 0 from congrArg (fun a => a.qy.coeff 1) hc)

def PR (R : CommRingData) : CommRingData := by
  let e := polys R
  refine ⟨PolyOver R,e.symm 0,e.symm 1,fun a b => e.symm (e a + e b),
    fun a => e.symm (-e a),fun a b => e.symm (e a * e b),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros; apply e.injective; simp <;> ring

def pe (R : CommRingData) : (PR R).Carrier ≃+* Polynomial R.Carrier where
  toEquiv := polys R
  map_mul' a b := (polys R).apply_symm_apply _
  map_add' a b := (polys R).apply_symm_apply _

def inc (R : CommRingData) : RingHomData R (PR R) :=
  let f := (pe R).symm.toRingHom.comp C
  ⟨f,map_zero f,map_one f,map_add f,map_mul f⟩

def ev (R : CommRingData) : RingHomData (PR R) R :=
  let f := constantCoeff.comp (pe R).toRingHom
  ⟨f,map_zero f,map_one f,map_add f,map_mul f⟩

def der (R : CommRingData) : OMA.S_mo_448473.Derivation R (PR R) (inc R) where
  toFun x := (pe R).symm (derivative (pe R x))
  map_add x y := by exact (show (pe R).symm (derivative (pe R (x+y))) = (pe R).symm (derivative (pe R x)) + (pe R).symm (derivative (pe R y)) by simp)
  leibniz x y := by
    change (pe R).symm (derivative (pe R (x*y))) =
      x * (pe R).symm (derivative (pe R y)) + (pe R).symm (derivative (pe R x)) * y
    simp [derivative_mul, add_comm]
  map_base a := by
    change (pe R).symm (derivative (pe R ((pe R).symm (C a)))) = 0
    simp

lemma chart (R : CommRingData) :
    (∀ b : R.Carrier, ∃ x, (ev R).toFun x = b) ∧
    (∀ j k : Fin 1, (der R).toFun ((pe R).symm X) =
      if j = k then (PR R).one else (PR R).zero) ∧
    (let g : Fin 1 → (PR R).Carrier := fun _ =>
      rSub (PR R) ((PR R).mul ((inc R).toFun R.one) ((pe R).symm X)) ((inc R).toFun R.zero)
     (∀ x, (ev R).toFun x = R.zero ↔ InIdeal (PR R) g x) ∧
     IsRegularSeq (PR R) g ∧ IsNonZeroDivisor R ((ev R).toFun ((inc R).toFun R.one))) := by
  refine ⟨fun b => ⟨(pe R).symm (C b),?_⟩,?_,?_⟩
  · change constantCoeff (pe R ((pe R).symm (C b))) = b
    simp
  · intro j k
    rw [if_pos (Subsingleton.elim j k)]
    change (pe R).symm (derivative (pe R ((pe R).symm X))) = 1
    simp
  dsimp only
  rw [(inc R).map_one, (inc R).map_zero]
  have e (x : (PR R).Carrier) : rSub (PR R) ((PR R).mul (PR R).one x) (PR R).zero = x := by
    change 1 * x + -0 = x
    simp
  simp only [e]
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [single]
    change (pe R x).coeff 0 = 0 ↔ ∃ c, x = c * (pe R).symm X
    rw [← X_dvd_iff]
    constructor
    · rintro ⟨p,h⟩
      exact ⟨(pe R).symm p, (pe R).injective (by simp [h,mul_comm])⟩
    · rintro ⟨c,rfl⟩
      simp
  · intro k x h
    obtain ⟨c,hc⟩ := h
    have hk : k.val = 0 := by omega
    simp only [hk,finSumR] at hc
    change (pe R).symm X * x = 0 at hc
    have hh := congrArg (pe R) hc
    simp only [map_mul,RingEquiv.apply_symm_apply,map_zero] at hh
    have hx : x = 0 := by
      apply (pe R).injective
      rw [map_zero]
      ext n
      simpa using congrArg (fun p => Polynomial.coeff p (n+1)) hh
    exact ⟨c,by simp only [hk,finSumR]; exact hx⟩
  · rw [(ev R).map_one]
    exact fun a h => (one_mul a).symm.trans h

lemma diff {ι : RingHomData A P} (d : OMA.S_mo_448473.Derivation A P ι)
    (x y : P.Carrier) : D d (x*y) = x * D d y + D d x * y := d.leibniz _ _

def tangent (g : Fin r → P.Carrier) (p : P.Carrier →+* B.Carrier)
    (z : ∀ i, p (g i) = 0) {ι : RingHomData A P}
    (δ : Fin r → OMA.S_mo_448473.Derivation A P ι) :
    Conormal P g → Fin r → B.Carrier :=
  Quot.lift (fun x : {x // InIdeal P g x} => fun j => p (D (δ j) x.val)) (by
    intro x y h
    obtain ⟨u,h⟩ := h
    funext j
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    change x.val - y.val = finSumR P (fun i =>
      finSumR P (fun k => u i k * (g i * g k)) r le_rfl) r le_rfl at h
    rw [h]
    simp only [fs,map_sum,diff,map_add,map_mul,z,mul_zero,zero_mul,add_zero,Finset.sum_const_zero])

lemma diag (g : Fin r → P.Carrier) (p : P.Carrier →+* B.Carrier)
    (z : ∀ i, p (g i) = 0) {ι : RingHomData A P}
    (δ : Fin r → OMA.S_mo_448473.Derivation A P ι) (a : P.Carrier)
    (dg : ∀ i j, D (δ i) (g j) = if i = j then a else 0)
    (c : Fin r → P.Carrier) (j : Fin r) :
    tangent g p z δ (mkConormal P g _ (member g c)) j = p (c j) * p a := by
  change p (D (δ j) (lin g c)) = _
  simp [lin,map_sum,diff,z,dg,apply_ite p,mul_ite]

end
end Blow

open Blow
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_448473.main := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro A P B r ι π f0 f t δ sur dt g ker _ reg
    let p := hom π
    let a := ι.toFun f0
    have z (i) : p (g i) = 0 := by
      apply (ker _).mpr
      refine ⟨fun j => if i = j then 1 else 0,?_⟩
      change g i = finSumR P (fun j => (if i = j then 1 else 0) * g j) r le_rfl
      simp [fs,ite_mul]
    have dg (i j) : D (δ i) (g j) = if i = j then a else 0 := by
      have base (x) : D (δ i) (ι.toFun x) = 0 := (δ i).map_base _
      have e : D (δ i) (t j) = if i = j then 1 else 0 := dt i j
      change D (δ i) (ι.toFun f0 * t j - ι.toFun (f j)) = _
      simp [map_sub,diff,base,e,mul_ite,a]
    let d := tangent g p z δ
    choose s hs using sur
    let F := fun v : Fin r → B.Carrier => mkConormal P g _ (member g (fun i => s (v i)))
    have liftF (c : Fin r → P.Carrier) :
        F (fun i => p (c i)) = mkConormal P g _ (member g c) :=
      same g p ker _ _ (fun i => hs _)
    have onto (x : Conormal P g) : ∃ v, F v = x := by
      induction x using Quot.inductionOn with
      | _ x =>
        obtain ⟨x,hx⟩ := x
        obtain ⟨c,rfl⟩ := rep g x hx
        exact ⟨_,liftF c⟩
    have df (v : Fin r → B.Carrier) (j) : d (F v) j = v j * p a :=
      (diag g p z δ a dg (fun i => s (v i)) j).trans (congrArg (· * p a) (hs _))
    have cancel (v w : Fin r → B.Carrier) (h : d (F v) = d (F w)) : v = w := by
      funext i
      apply sub_eq_zero.mp
      apply reg
      change p a * (v i - w i) = 0
      rw [mul_comm,sub_mul,← df,← df,h,sub_self]
    have zero (x : Conormal P g) : coordQuot B (p a) r (d x) =
        fun _ => mkModElem B (p a) B.zero := by
      obtain ⟨v,rfl⟩ := onto x
      funext i
      exact (exactMod _ _ _).mpr ⟨_,df v i⟩
    refine ⟨⟨F,?_,fun v w h => cancel v w (congrArg d h),onto⟩,
      ⟨d,fun _ _ _ => rfl,?_,zero,?_,?_⟩⟩
    · intro c
      simp only [fs]
      exact liftF c
    · intro x y h
      obtain ⟨v,rfl⟩ := onto x
      obtain ⟨w,rfl⟩ := onto y
      exact congrArg F (cancel v w h)
    · intro w
      have e (i) : ∃ x, mkModElem B (p a) x = w i := Quot.exists_rep (w i)
      choose v hv using e
      exact ⟨v,funext hv⟩
    · intro v
      constructor
      · intro h
        have e (i) := (exactMod B (p a) (v i)).mp (congrFun h i)
        choose w hw using e
        exact ⟨F w,funext fun i => (df w i).trans (hw i).symm⟩
      · rintro ⟨x,rfl⟩
        exact zero x
  · refine ⟨RC,rfl,fun _ => ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,
      cuspEq,singular,?_⟩⟩
    let R := PR (PR RC)
    exact ⟨PR RC,R,PR R,R,inc R,ev R,R.one,fun _ => R.zero,fun _ => (pe R).symm X,
      fun _ => der R,rfl,rfl,rfl,rfl,chart R⟩
  · exact ⟨AN,BZ,proj,rfl,rfl,fun _ _ =>
      ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,
       rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,
       fun b => ⟨⟨b,b,rfl⟩,rfl⟩,bad,nk,
       (nk nodeY).mp rfl,(nk AN.zero).mp rfl,sep _ _⟩⟩
