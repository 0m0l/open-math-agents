import OMAStatements.S_mo_460812
import Mathlib.Tactic

open OMA.S_mo_460812
namespace CEProof


def r (x : Q) : ℚ := x.num / (x.den : ℚ)
lemma nz (x : Q) : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
lemma eqr (x y : Q) : qEq x y ↔ r x = r y := by
  unfold qEq r
  rw [div_eq_div_iff (nz x) (nz y)]
  norm_cast
lemma ra (x y : Q) : r (qAdd x y) = r x + r y := by
  simp [r, qAdd]
  rw [div_add_div _ _ (nz x) (nz y)]
  <;> ring
lemma rm (x y : Q) : r (qMul x y) = r x * r y := by
  simp [r, qMul, div_mul_div_comm]
lemma rn (x : Q) : r (qNeg x) = - r x := by simp [r, qNeg, neg_div]
lemma rz : r qZero = 0 := by norm_num [r,qZero,qInt]
lemma ro : r qOne = 1 := by norm_num [r,qOne,qInt]
lemma rh : r qHalf = 1/2 := by norm_num [r,qHalf]
def s (k : ℕ) : ℚ := (-1)^k
lemma rs (k : ℕ) : r (signQ k) = s k := by
  unfold signQ s
  conv_rhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul]
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h with h|h <;> norm_num [h,r,qOne,qInt]

variable {n : ℕ}
lemma rf (f : Fin n → Q) : r (finSum f) = ∑ i, r (f i) := by
  induction n with
  | zero => simp [finSum,rz]
  | succ n ih => rw [finSum,ra,ih,Fin.sum_univ_succ]

abbrev V (n : ℕ) := Mask n → ℚ
def v (x : Form n) : V n := fun i => r (x i)
lemma fe (x y : Form n) : formEq x y ↔ v x = v y := by
  simp only [formEq,eqr,funext_iff,v]
lemma va (x y : Form n) : v (formAdd x y) = v x + v y := funext fun _ => ra _ _
lemma vs (x y : Form n) : v (formSub x y) = v x - v y := by
  ext i; simp [v,formSub,qSub,ra,rn,sub_eq_add_neg]
lemma vn (x : Form n) : v (formNeg x) = - v x := funext fun _ => rn _
lemma vm (c : Q) (x : Form n) : v (formScale c x) = r c • v x := funext fun _ => rm _ _
lemma vz : v (formZero (n := n)) = 0 := funext fun _ => rz

abbrev E (n : ℕ) := V n →ₗ[ℚ] V n
def W (a : Fin n) : E n where
  toFun x K := if K a then s (maskCountBelow K a) * x (maskClear K a) else 0
  map_add' x y := by ext K; simp [mul_add]; split <;> simp
  map_smul' c x := by ext K; simp; split <;> ring
def T (a : Fin n) : E n where
  toFun x K := if K a then 0 else s (maskCountBelow K a) * x (maskSet K a)
  map_add' x y := by ext K; simp [mul_add]; split <;> simp
  map_smul' c x := by ext K; simp; split <;> ring
def B : E n where
  toFun x K := s (maskDeg K) * x K
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp; ring

def push (b : Bool) (I : Mask n) : Mask (n+1) := fun i => Fin.cases b I i
def cut (b : Bool) (x : V (n+1)) : V n := fun i => x (push b i)
lemma two {x y : V (n+1)} (h : cut false x = cut false y) (k : cut true x = cut true y) : x = y := by
  funext I
  have e : push (I 0) (fun i => I i.succ) = I := by
    funext j; cases j using Fin.cases <;> simp [push]
  rw [← e]
  cases I 0
  · exact congrFun h _
  · exact congrFun k _
@[simp] lemma ca (b : Bool) (x y : V (n+1)) : cut b (x+y) = cut b x + cut b y := rfl
@[simp] lemma cn (b : Bool) (x : V (n+1)) : cut b (-x) = -cut b x := rfl
@[simp] lemma cz (b : Bool) : cut (n:=n) b 0 = 0 := rfl
@[simp] lemma w0 (x : V (n+1)) : cut false (W 0 x) = 0 := rfl
@[simp] lemma t0 (x : V (n+1)) : cut true (T 0 x) = 0 := rfl
lemma below0 (I : Mask n) (b : Bool) : maskCountBelow (push b I) 0 = 0 := by
  have z (m : ℕ) : finCount (n:=m) (fun _ => false) = 0 := by
    induction m <;> simp_all [finCount]
  simp [maskCountBelow,z]
@[simp] lemma w1 (x : V (n+1)) : cut true (W 0 x) = cut false x := by
  ext I
  have e : maskClear (push true I) 0 = push false I := by
    funext j; cases j using Fin.cases <;> simp [push,maskClear]
  simp [cut,W,e,below0,s,show push true I 0 = true from rfl]
@[simp] lemma t1 (x : V (n+1)) : cut false (T 0 x) = cut true x := by
  ext I
  have e : maskSet (push false I) 0 = push true I := by
    funext j; cases j using Fin.cases <;> simp [push,maskSet]
  simp [cut,T,e,below0,s,show push false I 0 = false from rfl]
lemma below (I : Mask n) (b : Bool) (a : Fin n) :
    maskCountBelow (push b I) a.succ = (if b then 1 else 0) + maskCountBelow I a := by
  simp [maskCountBelow,finCount,push]
@[simp] lemma ws (x : V (n+1)) (b : Bool) (a : Fin n) :
    cut b (W a.succ x) = if b then - W a (cut b x) else W a (cut b x) := by
  ext I
  have e : maskClear (push b I) a.succ = push b (maskClear I a) := by
    funext j; cases j using Fin.cases <;> simp [push,maskClear,Ne.symm (Fin.succ_ne_zero a)]
  have f : push b I a.succ = I a := by simp [push]
  cases b <;> simp [cut,W,e,f,below,s,pow_add] <;> split <;> simp
@[simp] lemma ts (x : V (n+1)) (b : Bool) (a : Fin n) :
    cut b (T a.succ x) = if b then - T a (cut b x) else T a (cut b x) := by
  ext I
  have e : maskSet (push b I) a.succ = push b (maskSet I a) := by
    funext j; cases j using Fin.cases <;> simp [push,maskSet,Ne.symm (Fin.succ_ne_zero a)]
  have f : push b I a.succ = I a := by simp [push]
  cases b <;> simp [cut,T,e,f,below,s,pow_add] <;> split <;> simp
@[simp] lemma cb (x : V (n+1)) (b : Bool) :
    cut b (B x) = if b then - B (cut b x) else B (cut b x) := by
  ext I; cases b <;> simp [cut,B,s,maskDeg,finCount,push,pow_add]

lemma ww (a b : Fin n) (x : V n) : W a (W b x) = -W b (W a x) := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases <;> cases b using Fin.cases <;> apply two <;> simp
    all_goals rw [ih]
lemma tt (a b : Fin n) (x : V n) : T a (T b x) = -T b (T a x) := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases <;> cases b using Fin.cases <;> apply two <;> simp
    all_goals rw [ih]
lemma tw (a b : Fin n) (x : V n) :
    T a (W b x) + W b (T a x) = if a = b then x else 0 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases <;> cases b using Fin.cases <;> apply two <;> simp [ih,show ∀ i : Fin n, 0 ≠ i.succ from fun i => (Fin.succ_ne_zero i).symm] <;> split <;> simp_all

lemma bw (a : Fin n) (x : V n) : B (W a x) = - W a (B x) := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih => cases a using Fin.cases <;> apply two <;> simp [ih]
lemma bt (a : Fin n) (x : V n) : B (T a x) = - T a (B x) := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih => cases a using Fin.cases <;> apply two <;> simp [ih]
@[simp] lemma bb (x : V n) : B (B x) = x := by
  ext K; simp [B,s,← mul_assoc,← mul_pow]

def S (f : Mask n → ℚ) := ((allMasks n).map f).sum
lemma rS (f : Mask n → Q) : r (maskSum f) = S (fun i => r (f i)) := by
  unfold maskSum S
  induction allMasks n <;> simp_all [ra,rz]
lemma splitS (f : Mask (n+1) → ℚ) :
    S f = S (fun i => f (push false i)) + S (fun i => f (push true i)) := by
  simp [S,allMasks,Function.comp_def]; rfl
@[simp] lemma S0 : S (fun _ : Mask n => 0) = 0 := by simp [S]
def F (I J K : Mask n) (a b : ℚ) :=
  if maskDisjoint I J && maskEq (maskUnion I J) K then s (maskInvCount I J) * (a*b) else 0
def U (x y : V n) : V n := fun K => S fun I => S fun J => F I J K (x I) (y J)
lemma vu (x y : Form n) : v (wedge x y) = U (v x) (v y) := by
  ext K; simp [v,wedge,rS,U,F,apply_ite r,rm,rs,rz]
lemma inv (I J : Mask n) (a b : Bool) :
    maskInvCount (push a I) (push b J) = (if b then maskDeg I else 0) + maskInvCount I J := by
  simp [maskInvCount,finNatSum,push,finCount,maskDeg]
lemma fp (I J K : Mask n) (a b c : Bool) (x y : ℚ) :
    F (push a I) (push b J) (push c K) x y =
      if a && b then 0 else if (a || b) == c then
        F I J K (if b then s (maskDeg I) * x else x) y else 0 := by
  unfold F
  rw [inv]
  cases a <;> cases b <;> cases c <;>
    simp [maskDisjoint,maskEq,maskUnion,finAll,push,s,pow_add] <;>
    split <;> ring
@[simp] lemma u0 (x y : V (n+1)) :
    cut false (U x y) = U (cut false x) (cut false y) := by
  ext K; unfold cut U; rw [splitS]
  simp_rw [show ∀ I : Mask (n+1), S (fun J => F I J (push false K) (x I) (y J)) = _ from
    fun I => splitS (fun J => F I J (push false K) (x I) (y J))]
  simp [fp]
@[simp] lemma u1 (x y : V (n+1)) :
    cut true (U x y) = U (B (cut false x)) (cut true y) + U (cut true x) (cut false y) := by
  ext K; unfold cut U; rw [splitS]
  simp_rw [show ∀ I : Mask (n+1), S (fun J => F I J (push true K) (x I) (y J)) = _ from
    fun I => splitS (fun J => F I J (push true K) (x I) (y J))]
  simp [fp,B]

lemma Sadd (f g : Mask n → ℚ) : S (fun i => f i + g i) = S f + S g := by
  unfold S; induction allMasks n <;> simp_all <;> ring
lemma Sm (c : ℚ) (f : Mask n → ℚ) : S (fun i => c * f i) = c * S f := by
  unfold S; induction allMasks n <;> simp_all [mul_add]
def M : V n →ₗ[ℚ] V n →ₗ[ℚ] V n where
  toFun x := {
    toFun := U x
    map_add' := by
      intro y z; ext K
      have h (I J : Mask n) (a b c : ℚ) : F I J K a (b+c) = F I J K a b + F I J K a c := by
        unfold F; split <;> ring
      simp only [U,Pi.add_apply,h,Sadd]
    map_smul' := by
      intro c y; ext K
      have h (I J : Mask n) (a b : ℚ) : F I J K a (c*b) = c * F I J K a b := by
        unfold F; split <;> ring
      simp only [U,Pi.smul_apply,smul_eq_mul,h,Sm,RingHom.id_apply] }
  map_add' := by
    intro x y; ext z K
    have h (I J : Mask n) (a b c : ℚ) : F I J K (a+b) c = F I J K a c + F I J K b c := by
      unfold F; split <;> ring
    simp [U,h,Sadd]
  map_smul' := by
    intro c x; ext y K
    have h (I J : Mask n) (a b : ℚ) : F I J K (c*a) b = c * F I J K a b := by
      unfold F; split <;> ring
    simp [U,h,Sm]
@[simp] lemma m0 (x y : V (n+1)) :
    cut false (M x y) = M (cut false x) (cut false y) := u0 x y
@[simp] lemma m1 (x y : V (n+1)) :
    cut true (M x y) = M (B (cut false x)) (cut true y) + M (cut true x) (cut false y) := u1 x y
lemma vw (x y : Form n) : v (wedge x y) = M (v x) (v y) := vu x y
lemma wl (a : Fin n) (x y : V n) : W a (M x y) = M (W a x) y := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih => cases a using Fin.cases <;> apply two <;> simp [ih,bw] <;> abel
lemma wr (a : Fin n) (x y : V n) : W a (M (B x) y) = M x (W a y) := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases <;> apply two <;> simp [ih]
    all_goals
      have h (i : Fin n) (z t : V n) : W i (M z t) = M (B z) (W i t) := by
        simpa using ih i (B z) t
      rw [h]; abel
lemma tm (a : Fin n) (x y : V n) :
    T a (M x y) = M (T a x) y + M (B x) (T a y) := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases <;> apply two <;> simp [ih,bt] <;> abel

variable (L : FinDimLieAlg n)
def c (a b k : Fin n) := r (L.c a b k)
lemma skew (a b k : Fin n) : c L a b k = -c L b a k := by
  simpa [c,rn] using (eqr _ _).mp (L.anti_symm a b k)
lemma jac (a b d l : Fin n) :
    (∑ m, c L b m l * c L a d m) - (∑ m, c L b d m * c L a m l) =
    ∑ m, -(c L a b m * c L m d l) := by
  have h := (eqr _ _).mp (L.jacobi a b d l)
  simp only [rf,ra,rm,rz,← show ∀ a b k, c L a b k = r (L.c a b k) from fun _ _ _ => rfl,Finset.sum_add_distrib] at h
  simp_rw [skew L _ a l, skew L d a _, skew L _ b l, mul_neg,neg_mul,neg_neg,
    Finset.sum_neg_distrib] at h
  simp_rw [mul_comm (c L a d _) _] at h
  rw [Finset.sum_neg_distrib]
  linarith

def A (a : Fin n) : E n :=
  ∑ j, ∑ m, (-c L a j m) • (W j).comp (T m)
def D : E n := (1/2 : ℚ) • ∑ k, (W k).comp (A L k)
lemma av (a : Fin n) (x : V n) :
    A L a x = ∑ j, ∑ m, (-c L a j m) • W j (T m x) := by
  simp [A,LinearMap.sum_apply]
lemma dv (x : V n) : D L x = (1/2 : ℚ) • ∑ k, W k (A L k x) := by
  simp [D,LinearMap.sum_apply]
lemma vT (a : Fin n) (x : Form n) : v (iota a x) = T a (v x) := by
  ext K; simp [v,iota,T,apply_ite r,rm,rs,rz]
lemma vW (a : Fin n) (x : Form n) : v (wedgeGen a x) = W a (v x) := by
  ext K; simp [v,wedgeGen,W,apply_ite r,rm,rs,rz]
lemma vA (a : Fin n) (x : Form n) : v (lieDeriv L a x) = A L a (v x) := by
  rw [av]
  ext K
  simp only [Pi.smul_apply,Finset.sum_apply,← vT,← vW,smul_eq_mul,c]
  simp [v,lieDeriv,rf,rm,rn]
lemma vD (x : Form n) : v (dCE L x) = D L (v x) := by
  rw [dv]
  ext K
  simp only [Pi.smul_apply,Finset.sum_apply,← vA,← vW,smul_eq_mul]
  simp [v,dCE,rf,rm,rh]
lemma vi (x : Form n) : IsInvariant L x ↔ ∀ a, A L a (v x) = 0 := by
  simp only [IsInvariant,fe,vA,vz]

lemma am (a : Fin n) (x y : V n) :
    A L a (M x y) = M (A L a x) y + M x (A L a y) := by
  simp only [av,tm,map_add,wl,smul_add,Finset.sum_add_distrib,map_sum,
    LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
  have e (i : Fin n) (z : V n) : M (W i (B x)) z = M x (W i z) :=
    (wl i _ _).symm.trans (wr i x z)
  simp only [e]
lemma dm (x y : V n) :
    D L (M x y) = M (D L x) y + M (B x) (D L y) := by
  have h (a : Fin n) (z : V n) : W a (M x z) = M (B x) (W a z) := by
    simpa using wr a (B x) z
  simp only [dv,am,map_add,h,wl,smul_add,Finset.sum_add_distrib,map_sum,
    LinearMap.sum_apply,map_smul,LinearMap.smul_apply]

lemma aw (a b : Fin n) (x : V n) :
    A L a (W b x) - W b (A L a x) = ∑ j, (-c L a j b) • W j x := by
  have h (j m : Fin n) : W j (T m (W b x)) - W b (W j (T m x)) =
      if m = b then W j x else 0 := by
    rw [ww b, sub_neg_eq_add, ← map_add,tw]; split <;> simp
  simp only [av, map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub,h]
  simp [smul_ite]
lemma atc (a b : Fin n) (x : V n) :
    A L a (T b x) - T b (A L a x) = ∑ m, c L a b m • T m x := by
  have h (j m : Fin n) : W j (T m (T b x)) - T b (W j (T m x)) =
      -(if b = j then T m x else 0) := by
    rw [tt m,map_neg,← tw b j]; abel
  simp only [av, map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub,h]
  rw [Finset.sum_comm]
  simp [smul_ite]

lemma aa (a b : Fin n) (x : V n) :
    A L a (A L b x) - A L b (A L a x) = ∑ m, c L a b m • A L m x := by
  have h (j k : Fin n) :
      A L a (W j (T k x)) - W j (T k (A L a x)) =
      (∑ d, (-c L a d j) • W d (T k x)) + ∑ l, c L a k l • W j (T l x) := by
    rw [← aw, ← show W j (A L a (T k x) - T k (A L a x)) =
        ∑ l, c L a k l • W j (T l x) by rw [atc]; simp, map_sub]
    abel
  rw [av L b, av L b]
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub,h,smul_add,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul,neg_mul, mul_neg,neg_neg]
  simp only [av,Finset.smul_sum,smul_smul,mul_neg]
  rw [Finset.sum_comm (f := fun j k => ∑ d, (c L b j k * c L a d j) • W d (T k x))]
  simp_rw [Finset.sum_comm (f := fun j d => (c L b j _ * c L a d j) • W d (T _ x))]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun m d => ∑ l, -(c L a b m * c L m d l) • W d (T l x))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm (f := fun k l => -(c L b d k * c L a k l) • W d (T l x)),
    Finset.sum_comm (f := fun m l => -(c L a b m * c L m d l) • W d (T l x)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [← Finset.sum_smul,Finset.sum_neg_distrib,← add_smul,← sub_eq_add_neg]
  rw [jac,Finset.sum_neg_distrib]

lemma ad (a : Fin n) (x : V n) : A L a (D L x) = D L (A L a x) := by
  rw [dv,dv,map_smul,map_sum]
  congr 1
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have h (k : Fin n) :
      A L a (W k (A L k x)) - W k (A L k (A L a x)) =
      (∑ j, (-c L a j k) • W j (A L k x)) + ∑ j, c L a k j • W k (A L j x) := by
    rw [← aw, ← show W k (A L a (A L k x) - A L k (A L a x)) =
        ∑ j, c L a k j • W k (A L j x) by rw [aa]; simp, map_sub]
    abel
  simp only [h,Finset.sum_add_distrib,neg_smul,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]; abel

lemma cart (a : Fin n) (x : V n) :
    D L (T a x) + T a (D L x) = A L a x := by
  have h (k : Fin n) :
      W k (A L k (T a x)) + T a (W k (A L k x)) =
      (∑ j, (-c L a k j) • W k (T j x)) + (if a = k then A L k x else 0) := by
    have e : W k (A L k (T a x) - T a (A L k x)) =
        ∑ j, (-c L a k j) • W k (T j x) := by
      rw [atc]; simp only [map_sum,map_smul,skew L k a]
    rw [← e,map_sub,← tw]; abel
  rw [dv,dv,map_smul,map_sum,← smul_add,← Finset.sum_add_distrib]
  simp only [h,Finset.sum_add_distrib]
  rw [← av]
  simp
  <;> module

lemma separate (P : V n → Prop) (h : ∀ x, P x → x maskEmpty = 0)
    (t : ∀ i x, P x → P (T i x)) (x : V n) (hx : P x) : x = 0 := by
  induction n with
  | zero =>
    ext i
    have e : i = maskEmpty := funext fun a => Fin.elim0 a
    rw [e]; exact h x hx
  | succ n ih =>
    have e : push false (maskEmpty (n:=n)) = maskEmpty := by
      funext i; cases i using Fin.cases <;> simp [push,maskEmpty]
    have z (y : V (n+1)) (hy : P y) : cut false y = 0 := by
      apply ih (fun z => ∃ w, P w ∧ cut false w = z) _ _ _ ⟨y,hy,rfl⟩
      · rintro _ ⟨w,hw,rfl⟩
        unfold cut; rw [e,h w hw]
      · rintro i _ ⟨w,hw,rfl⟩
        exact ⟨_, t i.succ w hw, by simp⟩
    apply two
    · exact z x hx
    · simpa using z _ (t 0 x hx)
lemma dd (x : V n) : D L (D L x) = 0 := by
  apply separate (fun z => ∃ y, D L (D L y) = z) _ _ _ ⟨x,rfl⟩
  · rintro _ ⟨y,rfl⟩
    rw [dv]; simp [Finset.sum_apply,W,maskEmpty]
  · rintro a _ ⟨y,rfl⟩
    refine ⟨T a y, ?_⟩
    have h := congrArg (D L) (cart L a y)
    rw [map_add,← ad] at h
    exact add_right_cancel (h.trans ((cart L a (D L y)).symm.trans (add_comm _ _)))
lemma closed (x : V n) (h : ∀ a, A L a x = 0) : D L x = 0 := by
  simp [dv,h]
lemma fa (f : Fin n → Bool) : finAll f = true ↔ ∀ i, f i = true := by
  induction n with
  | zero => simp [finAll]
  | succ n ih => simp [finAll,ih,Fin.forall_fin_succ]
lemma me (I J : Mask n) : maskEq I J = true ↔ I = J := by
  simp [maskEq,fa,funext_iff]
lemma unit (a : Fin n) : A L a (v formOne) = 0 := by
  have h (m : Fin n) : T m (v formOne) = 0 := by
    ext K
    have e : maskEmpty ≠ maskSet K m := by
      intro he; simpa [maskEmpty,maskSet] using congrFun he m
    simp [T,v,formOne,formBasis,me,e,rz]
  simp [av,h]
lemma hom (p : ℕ) (x : Form n) (h : formHomog p x) : B (v x) = s p • v x := by
  ext I
  by_cases e : maskDeg I = p
  · simp [B,e]
  · have z := (eqr _ _).mp (h I e)
    simp [B,v,z,rz]

variable (g : Fin n → Fin n → Q)
def H : E n := ∑ a, ∑ b, r (g a b) • (T a).comp (A L b)
def C : E n := ∑ a, ∑ b, r (g a b) • (A L a).comp (A L b)
lemma vh (x : Form n) : v (casimirHomotopy L g x) = H L g (v x) := by
  simp only [H,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,← vA,← vT]
  ext K; simp [v,casimirHomotopy,rf,rm,Finset.sum_apply]
lemma vc (x : Form n) : v (casimirOp L g x) = C L g (v x) := by
  simp only [C,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,← vA]
  ext K; simp [v,casimirOp,rf,rm,Finset.sum_apply]
lemma dh (x : V n) : D L (H L g x) + H L g (D L x) = C L g x := by
  simp only [H,C,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    map_sum,map_smul,← Finset.sum_add_distrib,← smul_add,ad,cart]
lemma cd (x : V n) : C L g (D L x) = D L (C L g x) := by
  simp [C,LinearMap.sum_apply,ad]
variable {P G : Form n → Form n} (u : HasCasimirSplitting L g P G)
include u in
lemma gc (x y : Form n) (h : v x = v y) : v (G x) = v (G y) :=
  (fe _ _).mp (u.G_congr _ _ ((fe _ _).mpr h))
include u in
lemma gz (x : Form n) (h : v x = 0) : v (G x) = 0 := by
  have e := (fe _ _).mp (u.G_linear_add x x)
  rw [va,gc L g u _ x (by rw [va,h,zero_add])] at e
  exact (add_left_cancel (show v (G x) + v (G x) = v (G x) + 0 by rw [← e,add_zero]))
include u in
lemma gd (x : Form n) : D L (v (G x)) = v (G (dCE L x)) := by
  simpa only [vD] using (fe _ _).mp (u.G_comm_dCE x)
include u in
lemma gp (x : Form n) : v (G (casimirOp L g x)) = v x - v (P x) := by
  simpa only [vs] using (fe _ _).mp (u.G_casimir x)
include u in
lemma pc (x : Form n) : v (P (dCE L x)) = 0 := by
  have h := gp L g u (dCE L x)
  rw [gc L g u _ (dCE L (casimirOp L g x)) (by rw [vc,vD,cd,vD,vc]),← gd L g u,
    gp L g u,map_sub,closed L _ ((vi L _).mp (u.proj_inv x)),sub_zero,← vD] at h
  exact (sub_eq_self.mp h.symm)
include u in
lemma gh (x : Form n) :
    D L (v (G (casimirHomotopy L g x))) + v (G (casimirHomotopy L g (dCE L x))) =
      v x - v (P x) := by
  rw [gd L g u,← va,← (fe _ _).mp (u.G_linear_add _ _),← gp L g u]
  apply gc L g u
  rw [va,vD,vh,vh,vD,vc,dh]
include u in
lemma sdr : IsInvariantSDR L P (fun x => G (casimirHomotopy L g x)) := by
  refine ⟨u.proj_inv,u.proj_id_on_inv,?_,?_,fun _ => u.PG_zero _,?_⟩
  · intro x; rw [fe,vz,pc L g u]
  · intro x; rw [fe,va,vs,vD,gh L g u]
  · intro x hx; rw [fe,vz]
    apply gz L g u
    simp [vh,H,LinearMap.sum_apply,(vi L _).mp hx]
include u in
lemma cohom (x : Form n) (hx : formEq (dCE L x) formZero) :
    ∃ y, formEq (formSub x (P x)) (dCE L y) := by
  refine ⟨G (casimirHomotopy L g x),?_⟩
  rw [fe,vz] at hx
  rw [fe,vs,vD,← gh L g u,gz L g u (casimirHomotopy L g (dCE L x))
    (by rw [vh,hx,map_zero]),add_zero]
include u in
lemma uniqueInv (x : Form n) (hx : IsInvariant L x) (ex : ∃ y, formEq x (dCE L y)) :
    formEq x formZero := by
  obtain ⟨y,hy⟩ := ex
  rw [fe] at hy
  have e := gp L g u x
  rw [(fe _ _).mp (u.proj_id_on_inv x hx),sub_self,
    gc L g u _ (casimirOp L g (dCE L y)) (by rw [vc,hy,vc]),gp L g u,pc L g u,sub_zero] at e
  rw [fe,vz,hy,e]


def m (a b d : Bool) : Mask 3 := push a (push b (push d maskEmpty))
lemma enum3 (I : Mask 3) : ∃ a b d, I = m a b d := by
  refine ⟨I 0,I 1,I 2,?_⟩
  funext i; fin_cases i <;> rfl
@[simp] lemma clr0 (a b d : Bool) : maskClear (m a b d) 0 = m false b d := by
  funext i; fin_cases i <;> rfl
@[simp] lemma clr1 (a b d : Bool) : maskClear (m a b d) 1 = m a false d := by
  funext i; fin_cases i <;> rfl
@[simp] lemma clr2 (a b d : Bool) : maskClear (m a b d) 2 = m a b false := by
  funext i; fin_cases i <;> rfl
@[simp] lemma set0 (a b d : Bool) : maskSet (m a b d) 0 = m true b d := by
  funext i; fin_cases i <;> rfl
@[simp] lemma set1 (a b d : Bool) : maskSet (m a b d) 1 = m a true d := by
  funext i; fin_cases i <;> rfl
@[simp] lemma set2 (a b d : Bool) : maskSet (m a b d) 2 = m a b true := by
  funext i; fin_cases i <;> rfl
@[simp] lemma m0' (a b d : Bool) : m a b d 0 = a := rfl
@[simp] lemma m1' (a b d : Bool) : m a b d 1 = b := rfl
@[simp] lemma m2' (a b d : Bool) : m a b d 2 = d := rfl

lemma sl0 (x : V 3) : A sl2LieAlg 0 x =
    (-2 : ℚ) • W 1 (T 1 x) + (2 : ℚ) • W 2 (T 2 x) := by
  norm_num [av,Fin.sum_univ_succ,c,sl2LieAlg,sl2C,r,qInt,qZero,Fin.succ,sub_eq_add_neg]
  rfl

lemma sl1 (x : V 3) : A sl2LieAlg 1 x =
    (2 : ℚ) • W 0 (T 1 x) - W 2 (T 0 x) := by
  norm_num [av,Fin.sum_univ_succ,c,sl2LieAlg,sl2C,r,qInt,qZero,Fin.succ,sub_eq_add_neg]
  rfl

lemma sl2 (x : V 3) : A sl2LieAlg 2 x =
    (-2 : ℚ) • W 0 (T 2 x) + W 1 (T 0 x) := by
  norm_num [av,Fin.sum_univ_succ,c,sl2LieAlg,sl2C,r,qInt,qZero,Fin.succ,sub_eq_add_neg]
  rfl

lemma dv3 (l : FinDimLieAlg 3) (x : V 3) : D l x =
    (1/2 : ℚ) • (W 0 (A l 0 x) + (W 1 (A l 1 x) + W 2 (A l 2 x))) := by
  rw [dv,Fin.sum_univ_three,add_assoc]
def ds (x : V 3) (a b d : Bool) : ℚ :=
  match a,b,d with
  | false,true,true => -x (m true false false)
  | true,false,true => 2 * x (m false false true)
  | true,true,false => -2 * x (m false true false)
  | _,_,_ => 0
lemma dsl (x : V 3) (a b d : Bool) :
    D sl2LieAlg x (m a b d) = ds x a b d := by
  rw [dv3,sl0,sl1,sl2]
  cases a <;> cases b <;> cases d <;>
    norm_num [W,T,maskCountBelow,finCount,s,ds] <;> ring

def Z (x : V 3) : Prop :=
  x (m false false true) = 0 ∧ x (m false true false) = 0 ∧
  x (m false true true) = 0 ∧ x (m true false false) = 0 ∧
  x (m true false true) = 0 ∧ x (m true true false) = 0

lemma slInv (x : Form 3) : IsInvariant sl2LieAlg x ↔ Z (v x) := by
  rw [vi]
  constructor
  · intro h
    have e := closed _ _ h
    have p := congrFun e (m true false true)
    have q := congrFun e (m true true false)
    have t := congrFun e (m false true true)
    have u := congrFun (h 0) (m true false true)
    have w := congrFun (h 0) (m true true false)
    have z := congrFun (h 1) (m true false true)
    norm_num [dsl,ds,sl0,sl1,W,T,s,maskCountBelow,finCount] at p q t u w z
    unfold Z; grind
  · rintro ⟨p,q,t,u,w,z⟩ a
    ext I
    obtain ⟨i,j,k,rfl⟩ := enum3 I
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha with rfl|rfl|rfl <;> cases i <;> cases j <;> cases k <;>
      norm_num [sl0,sl1,sl2,W,T,s,maskCountBelow,finCount,p,q,t,u,w,z]
lemma slChar (x : Form 3) : IsInvariant sl2LieAlg x ↔
    ∀ I : Mask 3, I ≠ maskEmpty → I ≠ maskFull → qEq (x I) qZero := by
  rw [slInv]
  simp only [eqr,rz]
  change Z (v x) ↔ ∀ I, I ≠ maskEmpty → I ≠ maskFull → v x I = 0
  constructor
  · rintro ⟨p,q,t,u,w,z⟩ I h k
    obtain ⟨a,b,d,rfl⟩ := enum3 I
    cases a <;> cases b <;> cases d <;> first | assumption | exact (h (by decide)).elim | exact (k (by decide)).elim
  · intro h
    unfold Z
    repeat' first | constructor | apply h <;> decide

def proj (x : Form 3) : Form 3 := fun I =>
  if I 0 = I 1 ∧ I 1 = I 2 then x I else qZero
def homot (x : Form 3) : Form 3 := fun I =>
  match I 0,I 1,I 2 with
  | false,false,true => qMul qHalf (x (m true false true))
  | false,true,false => qNeg (qMul qHalf (x (m true true false)))
  | true,false,false => qNeg (x (m false true true))
  | _,_,_ => qZero
lemma sp (x : Form 3) : IsInvariant sl2LieAlg (proj x) := by
  simp [slInv,Z,v,proj,rz]
lemma sid (x : Form 3) (hx : IsInvariant sl2LieAlg x) : formEq (proj x) x := by
  obtain ⟨p,q,t,u,w,z⟩ := (slInv x).mp hx
  rw [fe]; ext I
  obtain ⟨a,b,d,rfl⟩ := enum3 I
  unfold v at *
  cases a <;> cases b <;> cases d <;> simp [proj,rz,p,q,t,u,w,z]
lemma sh (x : Form 3) (hx : IsInvariant sl2LieAlg x) : formEq (homot x) formZero := by
  obtain ⟨p,q,t,u,w,z⟩ := (slInv x).mp hx
  rw [fe,vz]; ext I
  obtain ⟨a,b,d,rfl⟩ := enum3 I
  unfold v at *
  cases a <;> cases b <;> cases d <;> simp [homot,rz,rn,rm,t,w,z]
lemma sd : IsInvariantSDR sl2LieAlg proj homot ∧
    ∀ x, formEq (homot (homot x)) formZero := by
  refine ⟨⟨sp,sid,?_,?_,?_,sh⟩,?_⟩
  all_goals
    intro x; simp only [fe,vz,va,vs,vD]
    ext I
    obtain ⟨a,b,d,rfl⟩ := enum3 I
    have de (i j k : Bool) : r (dCE sl2LieAlg x (m i j k)) = ds (v x) i j k :=
      (congrFun (vD sl2LieAlg x) _).trans (dsl _ _ _ _)
    cases a <;> cases b <;> cases d <;>
      norm_num [dsl,ds,v,proj,homot,rz,rn,rm,rh,de] <;> ring

lemma he0 (x : V 3) : A heisLieAlg 0 x = - W 1 (T 2 x) := by
  norm_num [av,Fin.sum_univ_succ,c,heisLieAlg,heisC,r,qInt,qZero,Fin.succ]
  rfl
lemma he1 (x : V 3) : A heisLieAlg 1 x = W 0 (T 2 x) := by
  norm_num [av,Fin.sum_univ_succ,c,heisLieAlg,heisC,r,qInt,qZero,Fin.succ]
  rfl
lemma he2 (x : V 3) : A heisLieAlg 2 x = 0 := by
  norm_num [av,Fin.sum_univ_succ,c,heisLieAlg,heisC,r,qInt,qZero,Fin.succ]
lemma dhe (x : V 3) (a b d : Bool) :
    D heisLieAlg x (m a b d) = if a && b && !d then -x (m false false true) else 0 := by
  rw [dv3,he0,he1,he2]
  cases a <;> cases b <;> cases d <;>
    norm_num [W,T,maskCountBelow,finCount,s] <;> ring

def xy : Form 3 := wedge (formGen 0) (formGen 1)
def xz : Form 3 := wedge (formGen 0) (formGen 2)
lemma xyval (a b d : Bool) : v xy (m a b d) = if a && b && !d then 1 else 0 := by
  have e : qEq (xy (m a b d)) (if a && b && !d then qOne else qZero) := by
    cases a <;> cases b <;> cases d <;> decide
  simpa [v,apply_ite r,ro,rz] using (eqr _ _).mp e
lemma xzval (a b d : Bool) : v xz (m a b d) = if a && !b && d then 1 else 0 := by
  have e : qEq (xz (m a b d)) (if a && !b && d then qOne else qZero) := by
    cases a <;> cases b <;> cases d <;> decide
  simpa [v,apply_ite r,ro,rz] using (eqr _ _).mp e

lemma gens : formEq (dCE heisLieAlg (formGen 0)) formZero ∧
    formEq (dCE heisLieAlg (formGen 1)) formZero ∧
    formEq (dCE heisLieAlg (formGen 2)) (formNeg xy) := by
  have p : v (formGen 0) (m false false true) = 0 := rz
  have q : v (formGen 1) (m false false true) = 0 := rz
  have t : v (formGen 2) (m false false true) = 1 := ro
  refine ⟨?_,?_,?_⟩
  all_goals
    simp only [fe,vD,vn,vz]
    ext I
    obtain ⟨a,b,d,rfl⟩ := enum3 I
    simp [dhe,p,q,t,xyval]
    <;> split <;> simp
lemma cyc : formEq (dCE heisLieAlg xz) formZero := by
  rw [fe,vD,vz]; ext I
  obtain ⟨a,b,d,rfl⟩ := enum3 I
  simp [dhe,xzval]
lemma nonex (y : Form 3) : ¬formEq (dCE heisLieAlg y) xz := by
  intro h
  rw [fe,vD] at h
  simpa [dhe,xzval] using congrFun h (m true false true)
lemma obst (x : Form 3) (hx : IsInvariant heisLieAlg x) (y : Form 3) :
    ¬formEq (formSub xz x) (dCE heisLieAlg y) := by
  intro h
  have e := congrFun ((vi _ _).mp hx 0) (m true true false)
  norm_num [he0,W,T,maskCountBelow,finCount,s] at e
  rw [fe,vs,vD] at h
  simpa [dhe,xzval,e] using congrFun h (m true false true)
lemma impossible : ¬ ∃ p h, IsInvariantSDR heisLieAlg p h := by
  rintro ⟨p,h,u⟩
  have e := u.homotopy_eq xz
  have z : IsInvariant heisLieAlg (dCE heisLieAlg xz) := by
    rw [vi,(fe _ _).mp cyc,vz]; simp
  rw [fe,va,(fe _ _).mp (u.side_Hi _ z),vz,add_zero] at e
  exact obst _ (u.proj_inv xz) _ ((fe _ _).mpr e.symm)

end CEProof

open CEProof

theorem OMA.solution : type_of% @OMA.S_mo_460812.main := by
  refine ⟨?_,?_,⟨⟨proj,homot,sd⟩,slChar⟩,gens,cyc,nonex,obst,impossible⟩
  · intro n L
    refine ⟨?_,?_,?_,?_,(vi _ _).mpr (unit L),?_⟩
    · intro x; rw [fe,vD,vD,dd,vz]
    · intro a x; rw [fe,va,vD,vT,vT,vD,vA,cart]
    · intro p x y h
      rw [fe,vD,vw,va,vm,rs,vw,vw,vD,vD,dm,hom p x h,map_smul,LinearMap.smul_apply]
    · intro x h; rw [fe,vD,vz,closed _ _ ((vi _ _).mp h)]
    · intro x y h k
      rw [vi,vw]
      intro a
      simp [am,(vi _ _).mp h,(vi _ _).mp k]
  · intro n L g P G
    constructor
    · intro x; rw [fe,va,vD,vh,vh,vD,vc,dh]
    · intro u
      exact ⟨sdr L g u,cohom L g u,uniqueInv L g u⟩
