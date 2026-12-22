import OMAStatements.S_mo_109225
import Mathlib

-- Problem: mo-109225
-- Upstream: https://mathoverflow.net/questions/109225
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_109225
namespace OMA.Aux_mo_109225
open AddMonoidAlgebra
noncomputable section
scoped instance (R : CRing) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

variable {R : CRing} {n : ℕ}
abbrev A (R : CRing) (n : ℕ) := AddMonoidAlgebra R.Carrier (Weight n)
def V : GroupRing n R → A R n
  | [] => 0
  | (w,c)::f => single w c + V f

lemma weq (w v : Weight n) : weightEq w v = true ↔ w = v := by
  have aux (k : ℕ) (h : k ≤ n) :
      weightEq.go w v k h = true ↔ ∀ j : Fin n, j.val < k → w j = v j := by
    induction k with
    | zero => simp [weightEq.go]
    | succ k ih =>
      rw [weightEq.go, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨a,b⟩ j hj
        by_cases e : j.val = k
        · exact (show j = ⟨k,h⟩ from Fin.ext e) ▸ a
        exact b j (by omega)
      · exact fun a => ⟨a ⟨k,h⟩ (by simp), fun j hj => a j (by omega)⟩
  unfold weightEq
  rw [aux]
  exact ⟨fun h => funext fun j => h j j.isLt, by rintro rfl; simp⟩

lemma eqv (f g : GroupRing n R) : EqGR f g ↔ V f = V g := by
  have cv (l : GroupRing n R) (w : Weight n) : OMA.S_mo_109225.coeff l w = (V l).coeff w := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨v,c⟩ := p
      simp only [OMA.S_mo_109225.coeff, weq, ih, V, coeff_add, Finsupp.add_apply,
        coeff_single,Finsupp.single_apply]
      split
      · rfl
      · rw [zero_add]
  simp only [EqGR, cv]
  exact ⟨fun h => AddMonoidAlgebra.ext (Finsupp.ext h), by rintro h; rw [h]; simp⟩

abbrev C (q : R.Carrier) : A R n := singleZeroRingHom q
def E (w : Weight n) : A R n := single w 1
lemma va (f g : GroupRing n R) : V (f ++ g) = V f + V g := by
  induction f with
  | nil => simp [V]
  | cons p f ih => obtain ⟨w,c⟩ := p; simp [V, ih, add_assoc]

lemma vs (q : R.Carrier) (f : GroupRing n R) : V (smulGR q f) = C q * V f := by
  change _ = single 0 q * V f
  induction f with
  | nil => simp [smulGR,V]
  | cons p f ih =>
    obtain ⟨w,c⟩ := p
    unfold smulGR at *
    simp only [List.map_cons,V,ih,mul_add,single_mul_single,zero_add]
    rfl

lemma vn (f : GroupRing n R) : V (negGR f) = -V f := by
  induction f with
  | nil => simp [negGR,V]
  | cons p f ih =>
    obtain ⟨w,c⟩ := p
    unfold negGR at *
    change V ((w,-c)::_) = _
    rw [V, ih, V, single_neg, neg_add]

lemma vm (f g : GroupRing n R) : V (mulGR f g) = V f * V g := by
  induction f with
  | nil => simp [mulGR,V]
  | cons p f ih =>
    obtain ⟨w,c⟩ := p
    unfold mulGR at *
    rw [List.flatMap_cons,va,ih,V,add_mul]
    congr 1
    clear ih
    induction g with
    | nil => simp [V]
    | cons p g hg =>
      obtain ⟨v,d⟩ := p
      simp only [List.map_cons,V,hg,mul_add,single_mul_single]
      rfl

variable (i : ℕ) (hi : i+1 < n)
def S : A R n →+* A R n :=
  mapDomainRingHom _ (show Weight n →+ Weight n from
    { toFun := simpleRefl i hi
      map_zero' := by funext k; simp [simpleRefl]
      map_add' := by intro a b; funext k; simp [simpleRefl]; split_ifs <;> rfl })

lemma ss (w : Weight n) (c : R.Carrier) :
    S i hi (single w c) = single (simpleRefl i hi w) c := by
  rw [S,mapDomainRingHom_apply,mapDomain_single]; rfl

lemma vr (f : GroupRing n R) : V (reflGR i hi f) = S i hi (V f) := by
  induction f with
  | nil => simp [reflGR,V]
  | cons p f ih =>
    obtain ⟨w,c⟩ := p
    unfold reflGR at *
    simp only [List.map_cons,V,ih,map_add,ss]


def e (n i : ℕ) : Weight n := fun k => if k.val = i then 1 else 0
abbrev X (R : CRing) (n i : ℕ) : A R n := E (e n i)
lemma geom (x y w d : Weight n) (c : R.Carrier) (m : ℕ) (h : x+d=y) :
    (E x - E y) * V (geomSum w d c m) =
      single (x+w) c - single (x+w+m • d) c := by
  induction m generalizing w with
  | zero => simp [geomSum,V]
  | succ m ih =>
    rw [geomSum,V,mul_add,ih,sub_mul,E,E,single_mul_single,single_mul_single,one_mul]
    change _ + (single (x+(w+d)) c - single (x+(w+d)+m • d) c) = _
    rw [show x+(w+d)=y+w by rw [← h]; abel,
      show x+w+(m+1) • d=y+w+m • d by rw [← h,add_smul,one_smul]; abel]
    abel

lemma db (w : Weight n) :
    (X R n i - X R n (i+1)) * V (demazureBasis i hi w) =
    X R n i * E w - X R n (i+1) * E (simpleRefl i hi w) := by
  let a := simpleRoot i hi
  let k := w ⟨i,by omega⟩ - w ⟨i+1,hi⟩
  have ha : e n (i+1)+a=e n i := by
    funext j; simp [a,e,simpleRoot]; split_ifs <;> omega
  have hb : e n i + -a = e n (i+1) := by rw [← ha]; abel
  have he : simpleRefl i hi w = w - k • a := by
    funext j
    simp only [simpleRefl,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,a,simpleRoot,k]
    split_ifs with h h'
    · rw [show j = ⟨i,by omega⟩ from Fin.ext h]; ring
    · rw [show j = ⟨i+1,hi⟩ from Fin.ext h']; ring
    · ring
  unfold X E
  rw [single_mul_single,single_mul_single,one_mul,he]
  unfold demazureBasis
  dsimp only
  split
  · change (E (e n i) - E (e n (i+1))) * V (geomSum w (-a) (1 : R.Carrier) (k.toNat+1)) = _
    rw [geom _ _ _ _ _ _ hb]
    have hk : 0 ≤ k := by assumption
    rw [show e n i + w + (k.toNat+1) • (-a) = e n (i+1)+(w-k • a) by
      rw [add_smul,one_smul,← natCast_zsmul,Int.toNat_of_nonneg hk,smul_neg,← ha]; abel]
  · split
    · have hk : k = -1 := by assumption
      rw [hk,neg_one_smul,sub_neg_eq_add,V,mul_zero,
        show e n (i+1)+(w+a)=e n i+w by rw [← ha]; abel,sub_self]
    · have hk : 0 ≤ -k-1 := by unfold k; omega
      change (E (e n i) - E (e n (i+1))) *
        V (geomSum (w+a) a (-(1 : R.Carrier)) (-k-1).toNat) = _
      rw [← neg_sub (E (e n (i+1))) (E (e n i)),neg_mul,geom _ _ _ _ _ _ ha,
        single_neg,single_neg,← natCast_zsmul,Int.toNat_of_nonneg hk,
        show e n (i+1)+(w+a)=e n i+w by rw [← ha]; abel,
        show e n i+w+(-k-1) • a=e n (i+1)+(w-k • a) by
          rw [sub_smul,neg_smul,one_smul,← ha]; abel]
      abel

lemma den (f : GroupRing n R) :
    (X R n i - X R n (i+1)) * V (demazure i hi f) =
    X R n i * V f - X R n (i+1) * S i hi (V f) := by
  induction f with
  | nil => simp [demazure,V]
  | cons p f ih =>
    obtain ⟨w,c⟩ := p
    have hc (v : Weight n) : single v c = (C c : A R n) * E v := by
      change _ = single 0 c * single v 1
      rw [single_mul_single,zero_add,mul_one]
    unfold demazure at *
    rw [List.flatMap_cons,va,vs,V,map_add,ss,hc w,hc (simpleRefl i hi w)]
    linear_combination ih + C c * db (R := R) i hi w


lemma cancelX {i j : ℕ} (hi : i < n) (hne : i ≠ j) {u v : A R n}
    (h : (X R n i-X R n j)*u=(X R n i-X R n j)*v) : u=v := by
  let z := u-v
  have he : X R n i*z=X R n j*z := by
    apply sub_eq_zero.mp
    rw [← sub_mul,show z=u-v from rfl,mul_sub,h,sub_self]
  apply sub_eq_zero.mp
  change z=0
  by_contra hn
  have hs : z.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (by simpa using hn)
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image z.coeff.support (fun w => w ⟨i,hi⟩) hs
  have hh := congrArg (fun t : A R n => t.coeff (e n i+w)) he
  simp only [X,E,coeff_single_mul_apply,neg_add_cancel_left,one_mul] at hh
  have hz := hm (-e n j+(e n i+w)) (Finsupp.mem_support_iff.mpr
    (hh ▸ Finsupp.mem_support_iff.mp hw))
  simp [e,hne] at hz

lemma sc (q : R.Carrier) : S i hi (C q) = (C q : A R n) := by
  change S i hi (single 0 q) = single 0 q
  rw [ss,show simpleRefl i hi 0=0 by funext k; simp [simpleRefl]]

lemma sx (j : ℕ) : S i hi (X R n j) =
    X R n (if j=i then i+1 else if j=i+1 then i else j) := by
  unfold X E
  rw [ss]
  congr 1
  funext k
  simp only [simpleRefl,e]
  split_ifs <;> first | rfl | omega

lemma inv (f : GroupRing n R) : S i hi (S i hi (V f)) = V f := by
  induction f with
  | nil => simp [V]
  | cons p f ih =>
    obtain ⟨w,c⟩ := p
    rw [V,map_add,map_add,ih,ss,ss]
    have h : simpleRefl i hi (simpleRefl i hi w)=w := by
      funext k
      simp only [simpleRefl]
      split_ifs <;> first | rfl | omega | congr 1; apply Fin.ext; simp_all
    rw [h]

lemma far (j : ℕ) (hj : j+1<n) (hf : i+2 ≤ j) (f : GroupRing n R) :
    S i hi (S j hj (V f)) = S j hj (S i hi (V f)) := by
  induction f with
  | nil => simp [V]
  | cons p f ih =>
    obtain ⟨w,c⟩ := p
    simp only [V,map_add,ss,ih]
    have h : simpleRefl i hi (simpleRefl j hj w)=simpleRefl j hj (simpleRefl i hi w) := by
      funext k
      simp only [simpleRefl,show i+1 ≠ j by omega,show i ≠ j by omega,
        show i+1 ≠ j+1 by omega,show i ≠ j+1 by omega,show j ≠ i by omega,
        show j+1 ≠ i by omega,show j ≠ i+1 by omega,show j+1 ≠ i+1 by omega,if_false]
      split_ifs <;> first | rfl | omega
    rw [h]

lemma braidS (h : i+2<n) (f : GroupRing n R) :
    S i hi (S (i+1) h (S i hi (V f))) = S (i+1) h (S i hi (S (i+1) h (V f))) := by
  induction f with
  | nil => simp [V]
  | cons p f ih =>
    obtain ⟨w,c⟩ := p
    simp only [V,map_add,ss,ih]
    have he : simpleRefl i hi (simpleRefl (i+1) h (simpleRefl i hi w)) =
        simpleRefl (i+1) h (simpleRefl i hi (simpleRefl (i+1) h w)) := by
      funext k
      simp [simpleRefl,show i ≠ i+2 by omega,
        show i+2 ≠ i by omega]
      split_ifs <;> first | rfl | omega
    rw [he]


section
variable {B : Type} [CommRing B]
def Step (q x y : B) (s : B →+* B) (f g : B) :=
  (x-y)*g = (1-q)*x*f + (q*x-y)*s f

def P (a x y z b c d f u v w : B) :=
  (x-z)*(a*y)*(a*x*f+b*u)+(x-y)*c*(a*x*v+d*w)
def Q (a x y z b c d f u v w : B) :=
  (x-z)*(a*x)*(a*y*f+c*v)+(y-z)*b*(a*x*u+d*w)

def H (a q x y z b c d f u v l r m : B) :=
  a*x*(a^2*x*y+q*(x-y)*(y-z))*f +
  a^2*x*y*b*u + a^2*x^2*c*v + b*d*a*y*l + a*x*c*d*r + b*c*d*m

lemma leftPoly (a q x y z b b' c d f u v l r m : B)
    (h : b*b'=a^2*x*y-q*(x-y)^2) :
    a*x*P a x y z b c d f u v r - b*P a y x z b' d c u f l m =
      (x-y)*H a q x y z b c d f u v l r m := by
  unfold P H
  linear_combination -(y-z)*a*x*f*h

lemma rightPoly (a q x y z b c c' d f u v l r m : B)
    (h : c*c'=a^2*y*z-q*(y-z)^2) :
    a*y*Q a x y z b c d f u v l - c*Q a x z y d c' b v r f m =
      (y-z)*H a q x y z b c d f u v l r m := by
  unfold Q H
  linear_combination -(x-y)*a*x*f*h

lemma pairB (q x y : B) : (q*x-y)*(q*y-x)=(1-q)^2*x*y-q*(x-y)^2 := by ring

variable {q x y z f g k p r u v : B} {s t : B →+* B}
lemma doubleP (tx : t x=x) (ty : t y=z) (tq : t q=q)
    (h : Step q x y s f g) (j : Step q y z t g k) :
    (x-y)*(x-z)*(y-z)*k =
      P (1-q) x y z (q*x-y) (q*y-z) (q*x-z) f (s f) (t f) (t (s f)) := by
  unfold Step at *
  have ht := congrArg t h
  simp only [map_mul,map_add,map_sub,map_one,tx,ty,tq] at ht
  unfold P
  linear_combination (x-y)*(x-z)*j + (x-z)*(1-q)*y*h + (x-y)*(q*y-z)*ht

lemma doubleQ (sy : s y=x) (sz : s z=z) (sq : s q=q)
    (h : Step q y z t f g) (j : Step q x y s g k) :
    (x-y)*(x-z)*(y-z)*k =
      Q (1-q) x y z (q*x-y) (q*y-z) (q*x-z) f (s f) (t f) (s (t f)) := by
  unfold Step at *
  have ht := congrArg s h
  simp only [map_mul,map_add,map_sub,map_one,sy,sz,sq] at ht
  unfold Q
  linear_combination (y-z)*(x-z)*j + (x-z)*(1-q)*x*h + (y-z)*(q*x-y)*ht

lemma tripleL (sx' : s x=y) (sy : s y=x) (sz : s z=z) (sq : s q=q)
    (tx : t x=x) (ty : t y=z) (tq : t q=q) (sf : s (s f)=f)
    (h : Step q x y s f g) (j : Step q y z t g k) (l : Step q x y s k p) :
    (x-y)*((x-y)*(x-z)*(y-z)*p) =
    (x-y)*H (1-q) q x y z (q*x-y) (q*y-z) (q*x-z) f (s f) (t f)
      (s (t f)) (t (s f)) (s (t (s f))) := by
  have a := doubleP tx ty tq h j
  have b := congrArg s a
  simp only [P,map_add,map_mul,map_sub,map_one,sx',sy,sz,sq,sf] at b
  rw [← leftPoly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pairB q x y),← a]
  unfold Step at l
  unfold P at *
  linear_combination (x-y)*(x-z)*(y-z)*l - (q*x-y)*b

lemma tripleR (sy : s y=x) (sz : s z=z) (sq : s q=q)
    (tx : t x=x) (ty : t y=z) (tz : t z=y) (tq : t q=q) (tf : t (t f)=f)
    (h : Step q y z t f g) (j : Step q x y s g k) (l : Step q y z t k p) :
    (y-z)*((x-y)*(x-z)*(y-z)*p) =
    (y-z)*H (1-q) q x y z (q*x-y) (q*y-z) (q*x-z) f (s f) (t f)
      (s (t f)) (t (s f)) (t (s (t f))) := by
  have a := doubleQ sy sz sq h j
  have b := congrArg t a
  simp only [Q,map_add,map_mul,map_sub,map_one,tx,ty,tz,tq,tf] at b
  rw [← rightPoly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pairB q y z),← a]
  unfold Step at l
  unfold Q at *
  linear_combination (x-y)*(x-z)*(y-z)*l - (q*y-z)*b
end


lemma commStep {B : Type} [CommRing B] {q x y z w f g k p r : B} {s t : B →+* B}
    (sz : s z=z) (sw : s w=w) (sq : s q=q)
    (tx : t x=x) (ty : t y=y) (tq : t q=q) (hf : s (t f)=t (s f))
    (h : Step q x y s f g) (j : Step q z w t g p)
    (l : Step q z w t f k) (m : Step q x y s k r) :
    (x-y)*((z-w)*p) = (x-y)*((z-w)*r) := by
  unfold Step at *
  have a := congrArg s l
  have b := congrArg t h
  simp only [map_mul,map_add,map_sub,map_one,sz,sw,sq,hf] at a
  simp only [map_mul,map_add,map_sub,map_one,tx,ty,tq] at b
  linear_combination (x-y)*j - (z-w)*m + (1-q)*z*h - (1-q)*x*l +
    (q*z-w)*b - (q*x-y)*a

lemma vq (q : R.Carrier) (f : GroupRing n R) :
    V (qDemazure q i hi f) = (1-C q)*V (demazure i hi f)+C q*S i hi (V f) := by
  unfold qDemazure addGR
  rw [va,vs,vs,vr]
  change singleZeroRingHom (1 + -q) * _ + _ = _
  rw [map_add,map_one,map_neg,← sub_eq_add_neg]

lemma stepQ (q : R.Carrier) (f : GroupRing n R) :
    Step (C q) (X R n i) (X R n (i+1)) (S i hi) (V f) (V (qDemazure q i hi f)) := by
  unfold Step
  rw [vq]
  linear_combination (1-C q)*den i hi f

lemma stepD (f : GroupRing n R) :
    Step (C R.zero) (X R n i) (X R n (i+1)) (S i hi) (V f) (V (demazure i hi f)) := by
  have h : (C R.zero : A R n)=0 := map_zero singleZeroRingHom
  simp [Step,h,sub_eq_add_neg]
  exact (by simpa [sub_eq_add_neg] using den i hi f)

lemma sx1 : S i hi (X R n i) = X R n (i+1) := by simp [sx]
lemma sx2 : S i hi (X R n (i+1)) = X R n i := by simp [sx]
lemma sx3 (j : ℕ) (h : j ≠ i) (h' : j ≠ i+1) :
    S i hi (X R n j) = X R n j := by simp [sx,h,h']

abbrev Op (R : CRing) (n : ℕ) := (i : ℕ) → i+1<n → GroupRing n R → GroupRing n R
def Law (q : R.Carrier) (F : Op R n) :=
  ∀ i hi f, Step (C q) (X R n i) (X R n (i+1)) (S i hi) (V f) (V (F i hi f))

lemma commute {q : R.Carrier} {F : Op R n} (law : Law q F)
    (j : ℕ) (hj : j+1<n) (hf : i+2 ≤ j) (f : GroupRing n R) :
    EqGR (F i hi (F j hj f)) (F j hj (F i hi f)) := by
  rw [eqv]
  symm
  apply cancelX (i:=j) (j:=j+1) (by omega) (by omega)
  apply cancelX (i:=i) (j:=i+1) (by omega) (by omega)
  exact commStep (sx3 i hi j (by omega) (by omega)) (sx3 i hi (j+1) (by omega) (by omega))
    (sc i hi q) (sx3 j hj i (by omega) (by omega)) (sx3 j hj (i+1) (by omega) (by omega))
    (sc j hj q) (far i hi j hj hf f) (law i hi f) (law j hj _) (law j hj f) (law i hi _)

lemma braid {q : R.Carrier} {F : Op R n} (law : Law q F)
    (h : i+2<n) (f : GroupRing n R) :
    EqGR (F i hi (F (i+1) h (F i hi f))) (F (i+1) h (F i hi (F (i+1) h f))) := by
  have sz := sx3 (R:=R) i hi (i+2) (by omega) (by omega)
  have tx := sx3 (R:=R) (i+1) h i (by omega) (by omega)
  have a := tripleL (sx1 i hi) (sx2 i hi) sz (sc i hi q) tx (sx1 (i+1) h)
    (sc (i+1) h q) (inv i hi f) (law i hi f) (law (i+1) h _) (law i hi _)
  have b := tripleR (sx2 i hi) sz (sc i hi q) tx (sx1 (i+1) h) (sx2 (i+1) h)
    (sc (i+1) h q) (inv (i+1) h f) (law (i+1) h f) (law i hi _) (law (i+1) h _)
  rw [braidS i hi h f] at a
  have c := (cancelX (by omega) (by omega) a).trans (cancelX (by omega) (by omega) b).symm
  simp only [mul_assoc] at c
  rw [eqv]
  exact cancelX (by omega) (by omega) (cancelX (by omega) (by omega)
    (cancelX (by omega) (by omega) c))


lemma invariant (f : GroupRing n R) :
    S i hi (V (demazure i hi f)) = V (demazure i hi f) := by
  have h := congrArg (S i hi) (den i hi f)
  simp only [map_mul,map_sub,sx1,sx2,inv] at h
  apply cancelX (i:=i) (j:=i+1) (by omega) (by omega)
  linear_combination -h - den i hi f

lemma fixed (f : GroupRing n R) (h : S i hi (V f)=V f) :
    V (demazure i hi f)=V f := by
  apply cancelX (i:=i) (j:=i+1) (by omega) (by omega)
  rw [den,h,sub_mul]

lemma quad (q : R.Carrier) (f : GroupRing n R) :
    V (qDemazure q i hi (qDemazure q i hi f)) =
      (1-C q)*V (qDemazure q i hi f)+C q*V f := by
  apply cancelX (i:=i) (j:=i+1) (by omega) (by omega)
  have h := stepQ i hi q (qDemazure q i hi f)
  unfold Step at h
  rw [h,vq,map_add,map_mul,map_sub,map_one,sc,invariant,map_mul,sc,inv]
  linear_combination (C q*(1-C q))*den i hi f

lemma num (q : R.Carrier) (f g : GroupRing n R)
    (h : Step (C q) (X R n i) (X R n (i+1)) (S i hi) (V f) (V g)) :
    (1-E (weightNeg (simpleRoot i hi))) * V g =
      (1-C q)*V f + (C q-E (weightNeg (simpleRoot i hi)))*S i hi (V f) := by
  have ha : e n i + weightNeg (simpleRoot i hi) = e n (i+1) := by
    funext j; simp [e,weightNeg,simpleRoot]; split_ifs <;> omega
  have hb : X R n i * E (weightNeg (simpleRoot i hi)) = X R n (i+1) := by
    unfold X E
    rw [single_mul_single,ha,one_mul]
  have hc : E (-e n i) * X R n i = 1 := by
    unfold X E
    rw [single_mul_single,neg_add_cancel,one_mul,one_def]
  apply_fun (fun u => X R n i * u) using
    Function.LeftInverse.injective (g := fun u => E (-e n i)*u)
      (by intro u; dsimp; rw [← mul_assoc,hc,one_mul])
  unfold Step at h
  rw [← hb] at h
  linear_combination h

lemma vb (w : Weight n) : V (basisExp (R:=R) w) = E w := by
  simp only [basisExp,monomial,V,add_zero]; rfl

lemma vo : V (oneMinusExpNegAlpha (R:=R) i hi) = 1-E (weightNeg (simpleRoot i hi)) := by
  unfold oneMinusExpNegAlpha addGR
  rw [va,vn,vb,vb,sub_eq_add_neg]
  rfl

lemma vminus (q : R.Carrier) : V (qMinusExpNegAlpha q i hi) =
    C q-E (weightNeg (simpleRoot i hi)) := by
  unfold qMinusExpNegAlpha addGR monomial
  rw [va,vn,vb,V,V,add_zero,sub_eq_add_neg]
  rfl

lemma vc (q : R.Carrier) : (C (R.add R.one (R.neg q)) : A R n) = 1-C q := by
  change singleZeroRingHom (1 + -q) = _
  rw [map_add,map_one,map_neg,← sub_eq_add_neg]


end
end OMA.Aux_mo_109225

open OMA.Aux_mo_109225

theorem OMA.solution : type_of% @OMA.S_mo_109225.main := by
  intro R q n
  have hd : Law R.zero (demazure (R:=R) (n:=n)) := fun i hi f => stepD i hi f
  have ht : Law q (qDemazure (n:=n) q) := fun i hi f => stepQ i hi q f
  have hz : (C R.zero : A R n)=0 := map_zero AddMonoidAlgebra.singleZeroRingHom
  have ho : (C R.one : A R n)=1 := map_one AddMonoidAlgebra.singleZeroRingHom
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi f
    rw [eqv,vm,vo,addGR,va,vn,vm,vb,vr,num i hi R.zero f _ (hd i hi f),hz]
    ring
  · intro i hi f
    rw [eqv,vm,vo,addGR,va,vs,vc,vm,vminus,vr]
    exact num i hi q f _ (ht i hi f)
  · intro i hi f
    simp [eqv,vq,vr,hz,ho]
  · intro i hi f
    refine ⟨?_,?_,?_,?_⟩
    · rw [eqv,vr,invariant]
    · rw [eqv]
      exact fixed i hi _ (invariant i hi f)
    · simp only [eqv,addGR,va,vn,vr]
      apply cancelX (i:=i) (j:=i+1) (by omega) (by omega)
      rw [den,vr,inv]
      linear_combination den i hi f
    · rw [eqv,vr]
      intro h
      rw [eqv,eqv,vq,fixed i hi f h,h]
      exact ⟨rfl,by ring⟩
  · intro i hi f
    rw [eqv,addGR,va,vs,vc,vs]
    exact quad i hi q f
  · intro i j hi hj hf f
    exact ⟨commute i hi hd j hj hf f,commute i hi ht j hj hf f⟩
  · intro i h f
    let hi := Nat.lt_of_succ_lt h
    have a := braid i hi hd h f
    refine ⟨a,braid i hi ht h f,?_,?_⟩
    · rw [eqv,vr,invariant]
    · rw [eqv,vr,(eqv _ _).mp a,invariant]

