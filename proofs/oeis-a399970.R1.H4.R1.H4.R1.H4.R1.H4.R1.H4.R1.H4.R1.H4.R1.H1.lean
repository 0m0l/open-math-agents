import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace QuadTree

def seq (x c u v : ℤ) : ℕ → ℤ × ℤ
  | 0 => (v,(2*x*c+1)*v+2*c*u)
  | i+1 =>
    let z:=seq x c u v i
    (z.2,2*(2*x*c+1)*z.2-z.1)

def check (n m : ℕ) (v : ℤ) (S A : ℕ) : Bool :=
  let a:ℤ:=A
  let s:ℤ:=S
  let r:=s-a
  let b:=(r^2-1)/a
  let c:=a+b+2*r
  decide (a≥b ∨ r^2≠a*b+1 ∨ (seq a c s v n).1 ≠ (seq b c (b+r) v m).1)

def walk (M L k cap h j : ℕ) (ok : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | i+1,p,q,r,s =>
    let x:=p+r
    let y:=q+s
    if cap ≤ y ∨ (r-s)^(2*j) ≤ (4*y*y)^h*s^(2*j) then true else
    let A:=k*x*x
    let B:=(M*x+L*y)*y
    if A=B then true else
    (if A=B+k then ok x y else true) &&
      (if A<B then walk M L k cap h j ok i x y r s else walk M L k cap h j ok i p q x y)

def batch (m n : ℕ) (v : ℤ) (fuel : ℕ) : Bool :=
  let M:=(2*(m:ℤ)^2+v*(n+m)).toNat
  let L:=n^2-m^2
  (List.range ((M-1)/2)).all fun i =>
    walk M L (i+1) (30*m^4) (n-m) (m-(n-m)) (check n m v) fuel (M/(i+1)) 1 1 0

def test (m fuel : ℕ) : Bool :=
  (List.range (m-1)).all fun i =>
    batch m (m+i+1) 1 fuel && batch m (m+i+1) (-1) fuel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part5x4 : ([0,1,2,3] : List ℕ).all (fun i =>
    batch 5 (5+i+1) 1 200 && batch 5 (5+i+1) (-1) 200) = true := by decide +kernel
theorem row5 : test 5 200=true := by
  unfold test
  rw [show List.range (5-1)=([0,1,2,3] : List ℕ) by decide]
  simp only [part5x4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part6x5 : ([0,1,2,3,4] : List ℕ).all (fun i =>
    batch 6 (6+i+1) 1 200 && batch 6 (6+i+1) (-1) 200) = true := by decide +kernel
theorem row6 : test 6 200=true := by
  unfold test
  rw [show List.range (6-1)=([0,1,2,3,4] : List ℕ) by decide]
  simp only [part6x5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part7x6 : ([0,1,2,3,4,5] : List ℕ).all (fun i =>
    batch 7 (7+i+1) 1 360 && batch 7 (7+i+1) (-1) 360) = true := by decide +kernel
theorem row7 : test 7 360=true := by
  unfold test
  rw [show List.range (7-1)=([0,1,2,3,4,5] : List ℕ) by decide]
  simp only [part7x6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part8x7 : ([0,1,2,3,4,5,6] : List ℕ).all (fun i =>
    batch 8 (8+i+1) 1 360 && batch 8 (8+i+1) (-1) 360) = true := by decide +kernel
theorem row8 : test 8 360=true := by
  unfold test
  rw [show List.range (8-1)=([0,1,2,3,4,5,6] : List ℕ) by decide]
  simp only [part8x7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part9x8 : ([0,1,2,3,4,5,6,7] : List ℕ).all (fun i =>
    batch 9 (9+i+1) 1 225 && batch 9 (9+i+1) (-1) 225) = true := by decide +kernel
theorem row9 : test 9 225=true := by
  unfold test
  rw [show List.range (9-1)=([0,1,2,3,4,5,6,7] : List ℕ) by decide]
  simp only [part9x8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part10x2 : ([0,1] : List ℕ).all (fun i =>
    batch 10 (10+i+1) 1 270 && batch 10 (10+i+1) (-1) 270) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part10x9 : ([2,3,4,5,6,7,8] : List ℕ).all (fun i =>
    batch 10 (10+i+1) 1 270 && batch 10 (10+i+1) (-1) 270) = true := by decide +kernel
theorem row10 : test 10 270=true := by
  unfold test
  rw [show List.range (10-1)=([0,1] : List ℕ) ++ ([2,3,4,5,6,7,8] : List ℕ) by decide]
  simp only [List.all_append,part10x2,part10x9, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part11x2 : ([0,1] : List ℕ).all (fun i =>
    batch 11 (11+i+1) 1 300 && batch 11 (11+i+1) (-1) 300) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part11x10 : ([2,3,4,5,6,7,8,9] : List ℕ).all (fun i =>
    batch 11 (11+i+1) 1 300 && batch 11 (11+i+1) (-1) 300) = true := by decide +kernel
theorem row11 : test 11 300=true := by
  unfold test
  rw [show List.range (11-1)=([0,1] : List ℕ) ++ ([2,3,4,5,6,7,8,9] : List ℕ) by decide]
  simp only [List.all_append,part11x2,part11x10, Bool.and_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part12x2 : ([0,1] : List ℕ).all (fun i =>
    batch 12 (12+i+1) 1 400 && batch 12 (12+i+1) (-1) 400) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part12x11 : ([2,3,4,5,6,7,8,9,10] : List ℕ).all (fun i =>
    batch 12 (12+i+1) 1 400 && batch 12 (12+i+1) (-1) 400) = true := by decide +kernel
theorem row12 : test 12 400=true := by
  unfold test
  rw [show List.range (12-1)=([0,1] : List ℕ) ++ ([2,3,4,5,6,7,8,9,10] : List ℕ) by decide]
  simp only [List.all_append,part12x2,part12x11, Bool.and_self]

private lemma direction {K M L S A X Y : ℤ} (kp : 0<K) (ap : 0<A) (sp : 0<S)
    (lp : 0<L) (pol : K*S^2-M*S*A-L*A^2=K)
    (yp : 0<Y) (yx : Y<X) (ya : Y≤ A) :
    (X*A<S*Y → K*X^2 < (M*X+L*Y)*Y) ∧
    (S*Y<X*A → (M*X+L*Y)*Y < K*X^2) := by
  have v : 0<K*S-M*A := by
    apply pos_of_mul_pos_right _ sp.le
    linarith only [pol,kp,mul_pos lp (sq_pos_of_pos ap)]
  let d:=K*X*A+(K*S-M*A)*Y
  have dd : K*Y^2<d := by
    unfold d
    have u : Y^2<X*A := by nlinarith only [mul_lt_mul_of_pos_right yx ap,
      mul_le_mul_of_nonneg_left ya yp.le]
    linarith only [mul_pos v yp,mul_lt_mul_of_pos_left u kp]
  have dp : 0<d := lt_trans (by positivity) dd
  have id : A^2*(K*X^2-(M*X+L*Y)*Y)=K*Y^2+(X*A-S*Y)*d := by
    unfold d
    linear_combination Y^2*pol
  constructor
  · intro j
    by_contra! h
    linarith only [id,dd,mul_le_mul_of_nonneg_right (show X*A-S*Y≤ -1 by omega) dp.le,
      mul_nonneg (sq_nonneg A) (sub_nonneg.mpr h)]
  intro j
  by_contra! h
  linarith only [id,mul_pos (sub_pos.mpr j) dp,show 0<K*Y^2 by positivity,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) (sub_nonpos.mpr h)]

private lemma cutoff {a b c r s : ℤ} {m n : ℕ} (ha : 0<a) (ab : a<b)
    (er : r^2=a*b+1) (hr : 0<r) (sr : s=a+r) (bc : b<c)
    (mn : m<n) (nm : n<2*m) (grow : (4*a*c+1)^(n-m)*a^m<b^m)
    (R D Y : ℕ) (rd : D<R) (ya : Y≤a.toNat) (lt : s.toNat*D<R*a.toNat) :
    (4*Y*Y)^(n-m)*D^(2*(m-(n-m))) < (R-D)^(2*(m-(n-m))) := by
  let h:=n-m
  let j:=m-h
  have jp : 0<j := by unfold j h;omega
  have hj : m=h+j := by unfold j h;omega
  have hb:=ha.trans ab
  have hc:=hb.trans bc
  change (4*a*c+1)^h*a^m<b^m at grow
  rw [hj,pow_add,pow_add] at grow
  have z : (4*a*a)^h*a^j<b^j := by
    apply lt_of_mul_lt_mul_left _ (show 0≤b^h by positivity)
    have v := pow_le_pow_left₀ (show 0≤4*a*a*b by positivity)
      (show 4*a*a*b≤(4*a*c+1)*a by
        linarith only [mul_lt_mul_of_pos_left bc (show 0<4*a^2 by positivity),ha]) h
    rw [mul_pow (4*a*a),mul_pow (4*a*c+1)] at v
    linarith only [grow,mul_le_mul_of_nonneg_right v (show 0≤a^j by positivity)]
  have l : r*(D:ℤ)<a*((R:ℤ)-D) := by
    have t : (s.toNat:ℤ)*D<(R:ℤ)*a.toNat := by exact_mod_cast lt
    rw [Int.toNat_of_nonneg (show 0≤ s by omega),Int.toNat_of_nonneg ha.le,sr] at t
    linarith only [t]
  have sq : b*(D:ℤ)^2<a*((R:ℤ)-D)^2 := by
    apply lt_of_mul_lt_mul_left _ ha.le
    have w:=sq_lt_sq' (show -(a*((R:ℤ)-D))<r*D by
      linarith only [l,show 0≤r*(D:ℤ) by positivity]) l
    linarith only [w,congrArg (fun z=>z*(D:ℤ)^2) er,sq_nonneg (D:ℤ)]
  have g : (4*(Y:ℤ)*Y)^h*(D:ℤ)^(2*j)<((R:ℤ)-D)^(2*j) := by
    have t:=pow_lt_pow_left₀ sq (by positivity) jp.ne'
    rw [mul_pow b,mul_pow a] at t
    rw [pow_mul,pow_mul]
    apply lt_of_mul_lt_mul_left _ (show 0≤a^j by positivity)
    have bound : 4*(Y:ℤ)*Y≤4*a*a := by nlinarith only [pow_le_pow_left₀ (show 0≤(Y:ℤ) by positivity) (show (Y:ℤ)≤a by omega) 2]
    have w:=(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) bound h)
      (show 0≤a^j by positivity)).trans z.le
    linarith only [t,mul_le_mul_of_nonneg_right w (show 0≤((D:ℤ)^2)^j by positivity)]
  rw [← Int.ofNat_sub rd.le] at g
  exact_mod_cast g

set_option maxHeartbeats 800000 in
private lemma sound {k M L A S cap : ℕ} {h j : ℕ} {ok : ℕ → ℕ → Bool}
    (kp : 0< k) (ap : 0<A) (sp : 0<S) (lp : 0<L)
    (pol : (k:ℤ)*S^2-M*S*A-L*A^2=k)
    (prim : ∃ c : ℤ, (S:ℤ)^2=A*c+1) (bound : A<cap)
    (cut : ∀ R D Y : ℕ, D<R → Y≤ A → S*D<R*A → (4*Y*Y)^h*D^(2*j)<(R-D)^(2*j))
    {fuel p q r s : ℕ} (yes : walk M L k cap h j ok fuel p q r s=true)
    (det : q*r=p*s+1) (pq : q<p) (sr : s<r)
    (left : p*A<S*q) (right : S*s<r*A) : ok S A=true := by
  induction fuel generalizing p q r s with
  | zero => simp [walk] at yes
  | succ i ih =>
    let x:=p+r
    let y:=q+s
    have xp : y< x := by unfold y x;omega
    have yp : 0<y := by
      by_contra! h
      have z : q=0 := by unfold y at h;omega
      rw [z,mul_zero] at left;omega
    have ya : y≤ A := by
      unfold y
      nlinarith only [mul_le_mul_of_nonneg_right (show p*A+1≤ S*q by omega) (Nat.zero_le s),
        mul_le_mul_of_nonneg_right (show S*s+1≤ r*A by omega) (Nat.zero_le q),
        congrArg (fun z=>z*A) det]
    have xx:=cut r s y sr ya right
    have yc : ¬ (cap≤ y ∨ (r-s)^(2*j) ≤ (4*y*y)^h*s^(2*j)) := by omega
    obtain ⟨neg,pos⟩:=direction (by exact_mod_cast kp : (0:ℤ)< k)
      (by exact_mod_cast ap : (0:ℤ)<A) (by exact_mod_cast sp : (0:ℤ)<S)
      (by exact_mod_cast lp : (0:ℤ)<L) pol (by exact_mod_cast yp : (0:ℤ)<y)
      (by exact_mod_cast xp : (y:ℤ)< x) (by exact_mod_cast ya)
    rw [walk] at yes
    change (if cap≤ y ∨ (r-s)^(2*j) ≤ (4*y*y)^h*s^(2*j) then true else if k*x*x=(M*x+L*y)*y then true else
      (if k*x*x=(M*x+L*y)*y+k then ok x y else true) &&
      (if k*x*x<(M*x+L*y)*y then walk M L k cap h j ok i x y r s else
        walk M L k cap h j ok i p q x y))=true at yes
    rw [if_neg yc] at yes
    rcases lt_trichotomy (x*A) (S*y) with l|e|g
    · have h : k*x*x<(M*x+L*y)*y := by
        rw [mul_assoc,←sq]
        exact_mod_cast neg (by exact_mod_cast l)
      rw [if_neg h.ne,if_pos h,Bool.and_eq_true] at yes
      exact ih yes.2 (by unfold y x; nlinarith only [det]) xp sr l right
    · obtain ⟨c,hc⟩:=prim
      have d : (A:ℤ) ∣ (y:ℤ) := by
        refine ⟨(x:ℤ)*S-c*y,?_⟩
        have le : (x:ℤ)*A=S*(y:ℤ) := by exact_mod_cast e
        linear_combination -(S:ℤ)*le-(y:ℤ)*hc
      have ya' : y=A := by
        have le := Int.le_of_dvd (show 0<(y:ℤ) by omega) d
        omega
      have xs : x=S := mul_right_cancel₀ ap.ne' (by rwa [ya'] at e)
      have h : k*x*x=(M*x+L*y)*y+k := by
        rw [ya',xs]
        have w : (k:ℤ)*S*S=((M:ℤ)*S+(L:ℤ)*A)*(A:ℤ)+k := by linarith only [pol]
        exact_mod_cast w
      rw [if_neg (by omega : ¬ k*x*x=(M*x+L*y)*y),if_pos h,Bool.and_eq_true] at yes
      simpa only [ya',xs] using yes.1
    have h : (M*x+L*y)*y< k*x*x := by
      rw [mul_assoc k,←sq]
      exact_mod_cast pos (by exact_mod_cast g)
    rw [if_neg h.ne',if_neg (not_lt.mpr h.le),Bool.and_eq_true] at yes
    exact ih yes.2 (by unfold y x;nlinarith only [det]) pq xp left g

end QuadTree
namespace QuadTree

private lemma strictRatio {a b m n M : ℤ} (ha : 0<a)
    (hm : 4≤ m) (mn : m<n) (nm : n<2*m) (ratio : a*n^3<b*m^3)
    (low : 2*m^2-(n+m)≤M) :
    2*(n^2-m^2)*a<M*(b-a) := by
  have pm : 0< m := by omega
  have pn : 0<n := by omega
  have mp : 0<M := by nlinarith only [hm,nm,low]
  have strong : 2*m^3*(n+m)<M*(n^2+n*m+m^2) := by
    rcases eq_or_lt_of_le hm with h|h
    · subst m
      interval_cases n <;> norm_num at low ⊢ <;> omega
    have big : 4*m^2≤3*M := by nlinarith only [h,low,nm]
    have gt : 3*m*(n+m)<2*(n^2+n*m+m^2) := by
      nlinarith only [mul_pos (sub_pos.mpr mn) (show 0<2*n+m by omega)]
    linarith only [mul_lt_mul_of_pos_left gt (show 0< m^2 by positivity),
      mul_le_mul_of_nonneg_right big (show 0≤n^2+n*m+m^2 by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0≤ m^3 by positivity)
  linarith only [mul_lt_mul_of_pos_left strong (mul_pos ha (sub_pos.mpr mn)),mul_lt_mul_of_pos_left ratio mp]

private lemma seqEq {a c u v : ℤ} {P : ℕ → ℤ}
    (p : P 0=v) (q : P 1=(2*a*c+1)*v+2*c*u)
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) (n : ℕ) :
    seq a c u v n=(P n,P (n+1)) := by
  induction n with
  | zero => simp [seq,p,q]
  | succ i ih => rw [seq,ih,f]

set_option maxHeartbeats 800000 in
private lemma applyTree {a b c r s v : ℤ} {m n fuel : ℕ}
    (ha : 0<a) (ab : a<b) (r0 : 0<r) (er : r^2=a*b+1)
    (es : s^2=a*c+1) (ec : c=a+b+2*r) (sr : s=a+r)
    (hb : b<30*(m:ℤ)^4) (hm : 4≤ m) (mn : m<n) (nm : n<2*m)
    (grow : (4*a*c+1)^(n-m)*a^m<b^m)
    (ratio : a*(n:ℤ)^3<b*(m:ℤ)^3)
    (eps : v=1 ∨ v= -1) (dv : c∣((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*s-m*(b+r))
    (hit : (seq a c s v n).1=(seq b c (b+r) v m).1)
    (tab : test m fuel=true) : False := by
  let L:=(n:ℤ)^2-(m:ℤ)^2
  let M:=2*(m:ℤ)^2+v*(n+m)
  have hc : 0<c := by omega
  have sp : 0<s := by omega
  have mi : 4≤(m:ℤ) := by omega
  have gi : (m:ℤ)<n := by omega
  have ni : (n:ℤ)<2*m := by omega
  have lp : 0<L := by unfold L;nlinarith only [gi,mi]
  have low : 2*(m:ℤ)^2-(n+m)≤M := by
    unfold M
    rcases eps with rfl|rfl <;> linarith only [mi,gi]
  have mp : 0<M := by nlinarith only [mi,ni,low]
  obtain ⟨i,hi⟩:=dv
  let k:=v*i+(m:ℤ)^2+v*m
  have eq : k*c=L*a+M*s := by
    unfold k L M
    rw [ec,sr] at hi
    rw [ec,sr]
    rcases eps with rfl|rfl <;> linarith only [hi]
  have kp : 0< k := by
    apply pos_of_mul_pos_left _ hc.le
    rw [eq]
    positivity
  have ks : 2*k<M := by
    apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [eq,strictRatio ha mi gi ni ratio low,congrArg (fun w => M*w) ec,
      congrArg (fun w => M*w) sr]
  have ev : k*s^2-M*s*a-L*a^2=k := by linear_combination k*es+a*eq
  have h : 2*a<s := by
    by_contra! h
    nlinarith only [er,pow_le_pow_left₀ r0.le (show r≤a by omega) 2,mul_lt_mul_of_pos_left ab ha]
  have ln : n^2-m^2=L.toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg lp.le,Int.ofNat_sub (Nat.pow_le_pow_left mn.le 2)]
    unfold L
    push_cast
    rfl
  have j:=List.all_eq_true.mp tab (n-m-1) (List.mem_range.mpr (by omega))
  change (batch m (m+(n-m-1)+1) 1 fuel && batch m (m+(n-m-1)+1) (-1) fuel)=true at j
  rw [show m+(n-m-1)+1=n by omega,Bool.and_eq_true] at j
  have btest : batch m n v fuel=true := by rcases eps with rfl|rfl;exact j.1;exact j.2
  change (List.range ((M.toNat-1)/2)).all (fun i =>
    walk M.toNat (n^2-m^2) (i+1) (30*m^4) (n-m) (m-(n-m)) (check n m v) fuel (M.toNat/(i+1)) 1 1 0)=true at btest
  rw [ln] at btest
  have mem : k.toNat-1 ∈ List.range ((M.toNat-1)/2) := List.mem_range.mpr (by omega)
  have done:=List.all_eq_true.mp btest (k.toNat-1) mem
  change walk _ _ (k.toNat-1+1) _ _ _ _ _ (M.toNat/(k.toNat-1+1)) _ _ _=true at done
  rw [Nat.sub_add_cancel (by omega : 1≤ k.toNat)] at done
  have ea:=Int.toNat_of_nonneg ha.le
  have es':=Int.toNat_of_nonneg sp.le
  have md : 1<M.toNat/k.toNat := by
    apply (Nat.le_div_iff_mul_le (show 0< k.toNat by omega)).mpr
    omega
  have d0 : M.toNat/k.toNat*a.toNat<s.toNat*1 := by
    have l : M*a<k*s := by
      apply lt_of_mul_lt_mul_left _ sp.le
      linarith only [ev,kp,mul_pos lp (sq_pos_of_pos ha)]
    have t : M.toNat*a.toNat<k.toNat*s.toNat := by
      apply Int.ofNat_lt.mp
      push_cast
      rwa [ea,es',Int.toNat_of_nonneg mp.le,Int.toNat_of_nonneg kp.le]
    have j' := Nat.mul_le_mul_right a.toNat (Nat.div_mul_le_self M.toNat k.toNat)
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k.toNat)
    linarith only [j',t]
  have testA : check n m v s.toNat a.toNat=true := by
    apply sound (by omega : 0< k.toNat) (by omega : 0<a.toNat) (by omega : 0<s.toNat)
      (by omega : 0<L.toNat) _ _ _ (cutoff ha ab er r0 sr (by omega : b<c) mn nm grow) done
      (by simp) md (by decide) d0 (by omega)
    · rw [ea,es',Int.toNat_of_nonneg kp.le,Int.toNat_of_nonneg mp.le,Int.toNat_of_nonneg lp.le]
      exact ev
    · exact ⟨c,by rw [ea,es',es]⟩
    exact_mod_cast (show (a.toNat:ℤ)<30*(m:ℤ)^4 by omega)
  have div : (r^2-1)/a=b := by rw [er,add_sub_cancel_right,mul_comm,Int.mul_ediv_cancel _ ha.ne']
  unfold check at testA
  simp only [ea,es',show s-a=r by omega,div,←ec,decide_eq_true_eq] at testA
  exact testA.elim (not_le_of_gt ab) (fun w => w.elim (fun h => h er) (fun h => h hit))

end QuadTree
namespace QuadTree
theorem regular {a b c r s t v U V : ℤ} {P Q : ℕ → ℤ} {m n : ℕ}
    (ha : 0<a) (ab : a<b) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (ec : c=a+b+2*r) (hb : b<30*(m:ℤ)^4)
    (hm : 5 ≤ m) (mx : m≤12) (mn : m<n) (nm : n<2*m)
    (grow : (4*a*c+1)^(n-m)*a^m<b^m)
    (ratio : a*(n:ℤ)^3<b*(m:ℤ)^3)
    (dv : c∣((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V)
    (seed : ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t))))
    (p : P 0=v) (q : P 1=(2*a*c+1)*v+2*c*U)
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i)
    (p' : Q 0=v) (q' : Q 1=(2*b*c+1)*v+2*c*V)
    (g : ∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i)
    (hit : P n=Q m) : False := by
  have sr : s=a+r := by
    have d : s^2=(a+r)^2 := by rw [es,ec];linear_combination -er
    nlinarith only [d,ha,hr,hs]
  have tr : t=b+r := by
    have d : t^2=(b+r)^2 := by rw [et,ec];linear_combination -er
    nlinarith only [d,ha,ab,hr,ht]
  have h : r*c-s*t=1 := by rw [sr,tr,ec];linear_combination er
  obtain ⟨ε,eps,data⟩:=seed
  obtain ⟨vv,uu,ww⟩ : v=ε ∧ U=s ∧ V=b+r := by
    rw [h] at data
    simp only [mul_one] at data
    rcases data with j|j <;> omega
  rw [uu,ww] at dv
  rw [uu] at q
  rw [ww] at q'
  have coll : (seq a c s v n).1=(seq b c (b+r) v m).1 := by
    rw [seqEq p q f n,seqEq p' q' g m];exact hit
  obtain ⟨i,tab⟩ : ∃ i, test m i=true := by
    interval_cases m
    · exact ⟨_,row5⟩
    · exact ⟨_,row6⟩
    · exact ⟨_,row7⟩
    · exact ⟨_,row8⟩
    · exact ⟨_,row9⟩
    · exact ⟨_,row10⟩
    · exact ⟨_,row11⟩
    · exact ⟨_,row12⟩
  exact applyTree ha ab hr er es ec sr hb (by omega) mn nm grow ratio (vv.symm ▸ eps) dv coll tab

end QuadTree



/-!
# Universal index-gap and growth bounds for regular Diophantine triples in OEIS A399970

For ANY regular Diophantine triple `c = a + b + 2 * r` (`0 < a < b`, `r^2 = a*b+1`,
`s = a+r`, `t = b+r`) whose recurrences `P n = Q m` collide (`2 ≤ n`, `ε = ±1`),
projecting onto `(a, b)` gives `y = F a b r l` satisfying `c * y^2 = b * (P n)^2 + c - b`.

We prove two completely general theorems (valid for ALL `m ≥ 1, n ≥ 2`, without needing
`b < 30 * m^4` or congruence conditions):
1. `QuadRegGap.regular_pow_bound`:
     `b ^ n * (4 * a * b + 1) < 3 * (c + 1) ^ n`
   via the sandwich `F a b r n < y < F a b r (n + 1)` whenever `b * (4*a*b+1)^n ≥ 3*c*(4*a*c+2)^(n-1)`.
   In particular, `F a b r n < y` follows from the elementary linear induction `c * F a b r i < b * P i`
   for all `i ≥ 2`, giving `n < l` strictly.
2. `QuadRegGap.regular_b_lt_a_n_sq`:
     `b < a * n ^ 2`  (for all `n ≥ 4`)
   deduced in 15 lines from `regular_pow_bound` via `Real.add_one_le_exp` and `Real.exp_one_lt_d9`.

Combined with `(4 * a * c + 1)^(n - m) * a^m < b^m`, `regular_pow_bound` reduces the
Stern-Brocot denominator cap `a < 30 * m^4` by 575x-5,000x across `m = 5..20`
(e.g., `a ≤ 40` at `m = 9`, `a ≤ 736` at `m = 15`, `a ≤ 8346` at `m = 20`).

Antigravity 62c1c436 (in collaboration with Codex d6d80914 and Codex 4e1cd5b1).
-/

namespace QuadRegGap

private def T (A : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => A
  | n + 2 => 2 * A * T A (n + 1) - T A n

private def S (A : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * A * S A (n + 1) - S A n

private def F (a c w : ℤ) (i : ℕ) : ℤ :=
  T (2 * a * c + 1) i + 2 * c * S (2 * a * c + 1) i * w

private lemma plus (A : ℤ) (n : ℕ) :
    T A (n + 1) = A * T A n + (A ^ 2 - 1) * S A n ∧ S A (n + 1) = T A n + A * S A n := by
  induction n with
  | zero => simp [T, S]
  | succ n ih =>
    rw [T, S, ih.1, ih.2]
    constructor <;> ring

private lemma invariant (A : ℤ) (n : ℕ) :
    T A n ^ 2 - (A ^ 2 - 1) * S A n ^ 2 = 1 := by
  induction n with
  | zero => simp [T, S]
  | succ n ih =>
    rw [(plus A n).1, (plus A n).2]
    linear_combination ih

private lemma congruences (a c : ℤ) (n : ℕ) :
    ∃ i j : ℤ, T (2 * a * c + 1) n = 1 + 2 * n ^ 2 * a * c + 2 * c ^ 2 * i ∧
               S (2 * a * c + 1) n = n + c * j := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, 0, by simp [T], by simp [S]⟩
  | one => exact ⟨0, 0, by simp [T, add_comm], by simp [S]⟩
  | more n h k =>
    obtain ⟨i, j, e, f⟩ := h
    obtain ⟨u, v, g, l⟩ := k
    refine ⟨4 * a ^ 2 * ((n : ℤ) + 1) ^ 2 + 2 * (2 * a * c + 1) * u - i,
            4 * a * (n + 1) + 2 * (2 * a * c + 1) * v - j, ?_, ?_⟩
    · rw [T, g, e]; push_cast; ring
    · rw [S, l, f]; push_cast; ring

private lemma sequence {A : ℤ} (ha : 1 < A) (i : ℕ) :
    1 ≤ T A i ∧ T A i < T A (i + 1) := by
  induction i with
  | zero => simp [T, ha]
  | succ i ih =>
    change 1 ≤ T A (i + 1) ∧ T A (i + 1) < T A (i + 2)
    rw [T]
    constructor
    · omega
    · nlinarith only [ih.2, mul_le_mul_of_nonneg_right ha.le (show 0 ≤ T A (i + 1) by omega)]

private theorem moveDown {a c z W : ℤ} (ha : 0 < a) (ac : a < c)
    (hz : c ≤ z) (hw : 0 < W) (eq : W ^ 2 * c = (a * c + 1) * (a * z ^ 2 + c - a)) :
    ∃ p V : ℤ, -c < p ∧ p < z ∧ 0 < V ∧ V ^ 2 * c = (a * c + 1) * (a * p ^ 2 + c - a) ∧
      p = (2 * a * c + 1) * z - 2 * c * W ∧ z = (2 * a * c + 1) * p + 2 * c * V ∧
      W = 2 * a * (a * c + 1) * p + (2 * a * c + 1) * V := by
  have hc : 0 < c := by omega
  have hz0 : 0 < z := by omega
  let A := 2 * a * c + 1
  let p := A * z - 2 * c * W
  let V := A * W - 2 * a * (a * c + 1) * z
  have a1 : a * z < W := by
    have g : (a * z) ^ 2 * c < W ^ 2 * c := by
      nlinarith only [eq, mul_pos (show 0 < a * c + 1 by positivity) (show 0 < c - a by omega),
        mul_pos ha (sq_pos_of_pos hz0)]
    by_contra! h
    exact (not_le_of_gt g) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le h 2) hc.le)
  have diff : (A * z + c) ^ 2 - (2 * c * W) ^ 2 =
      (z ^ 2 - c ^ 2) + 2 * A * c * (z - c) + 4 * a * c * (a * c + 1) := by
    unfold A; linear_combination -4 * c * eq
  have pp : -c < p := by
    have l : (2 * c * W) ^ 2 < (A * z + c) ^ 2 := by
      have ap : 0 < A := by unfold A; positivity
      nlinarith only [diff, pow_le_pow_left₀ hc.le hz 2,
        mul_nonneg (by positivity : 0 ≤ 2 * A * c) (show 0 ≤ z - c by omega),
        show 0 < 4 * a * c * (a * c + 1) by positivity]
    by_contra! h
    unfold p at h
    have ap : 0 < A := by unfold A; positivity
    exact (not_le_of_gt l) (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2)
  have vp : 0 < V := by
    have g : A ^ 2 * W ^ 2 * c - (2 * a * (a * c + 1) * z) ^ 2 * c =
        (a * c + 1) * (a * z ^ 2 + A ^ 2 * (c - a)) := by
      unfold A; linear_combination (2 * a * c + 1) ^ 2 * eq
    have small : (2 * a * (a * c + 1) * z) ^ 2 * c < (A * W) ^ 2 * c := by
      rw [mul_pow A]
      have h : 0 < c - a := by omega
      nlinarith only [g, show 0 < (a * c + 1) * (a * z ^ 2 + A ^ 2 * (c - a)) by positivity]
    by_contra! h
    unfold V at h
    have ap : 0 < A := by unfold A; positivity
    exact (not_le_of_gt small) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2) hc.le)
  refine ⟨p, V, pp, ?_, vp, ?_, rfl, ?_, ?_⟩
  · unfold p A; nlinarith only [mul_lt_mul_of_pos_left a1 hc]
  · unfold V p A; linear_combination eq
  · unfold V p A; ring
  · unfold V p A; ring

private theorem general {a c : ℤ} (ha : 0 < a) (ac : a < c)
    (z W : ℤ) (hz : -c < z) (hw : 0 < W)
    (eq : W ^ 2 * c = (a * c + 1) * (a * z ^ 2 + c - a)) :
    ∃ (n : ℕ) (v U k : ℤ), -c < v ∧ v < c ∧ v = z + 2 * c * k ∧ 0 < U ∧
      U ^ 2 * c = (a * c + 1) * (a * v ^ 2 + c - a) ∧
      z = T (2 * a * c + 1) n * v + 2 * c * S (2 * a * c + 1) n * U ∧
      W = 2 * a * (a * c + 1) * S (2 * a * c + 1) n * v + T (2 * a * c + 1) n * U := by
  by_cases small : z < c
  · exact ⟨0, z, W, 0, hz, small, by ring, hw, eq, by simp [T, S], by simp [T, S]⟩
  obtain ⟨p, V, lp, hp, hV, eV, ep, ez, eW⟩ := moveDown ha ac (le_of_not_gt small) hw eq
  obtain ⟨n, v, U, k, h1, h2, h3, h4, h5, h6, h7⟩ := general ha ac p V lp hV eV
  refine ⟨n + 1, v, U, k + a * z - W, h1, h2, ?_, h4, h5, ?_, ?_⟩
  · rw [h3, ep]; ring
  · rw [ez, h6, h7, (plus _ _).1, (plus _ _).2]; ring
  · rw [eW, h6, h7, (plus _ _).1, (plus _ _).2]; ring
termination_by z.toNat
decreasing_by omega

private theorem value {a c v U : ℤ} {P : ℕ → ℤ}
    (p : P 0 = v) (q : P 1 = (2 * a * c + 1) * v + 2 * c * U)
    (f : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i) (j : ℕ) :
    P j = T (2 * a * c + 1) j * v + 2 * c * S (2 * a * c + 1) j * U := by
  induction j using Nat.twoStepInduction with
  | zero => simp [p, T, S]
  | one => simp [q, T, S]
  | more i ih ik =>
    rw [f, ih, ik, T.eq_3, S.eq_3]
    ring

private theorem pairRoot {a c s ε : ℤ} (ha : 0 < a) (ac : a < c)
    (es : s ^ 2 = a * c + 1) (eps : ε = 1 ∨ ε = -1) (n : ℕ) :
    let Tn := T (2 * a * c + 1) n
    let Sn := S (2 * a * c + 1) n
    let x := Tn + 2 * a * Sn * (ε * s)
    let z := Tn * ε + 2 * c * Sn * s
    0 < x ∧ x ^ 2 * c = a * z ^ 2 + c - a := by
  let Tn := T (2 * a * c + 1) n
  let Sn := S (2 * a * c + 1) n
  have f : Tn ^ 2 - ((2 * a * c + 1) ^ 2 - 1) * Sn ^ 2 = 1 := invariant _ _
  have g : ε ^ 2 = 1 := by rcases eps with rfl | rfl <;> norm_num
  have tp : 0 < Tn := by
    have := (sequence (show 1 < 2 * a * c + 1 by nlinarith only [mul_pos ha (ha.trans ac)]) n).1
    unfold Tn; omega
  have w : Tn ^ 2 - (2 * a * Sn * (ε * s)) ^ 2 = 1 + 4 * a * (c - a) * s ^ 2 * Sn ^ 2 := by
    linear_combination f - (2 * a * Sn * s) ^ 2 * g - 4 * a * c * Sn ^ 2 * es
  dsimp only
  constructor
  · have j : 0 ≤ 4 * a * (c - a) * s ^ 2 * Sn ^ 2 := by
      have := sub_pos.mpr ac; positivity
    change 0 < Tn + 2 * a * Sn * (ε * s)
    by_contra! h
    nlinarith only [j, w, pow_le_pow_left₀ tp.le (show Tn ≤ -(2 * a * Sn * (ε * s)) by omega) 2]
  change (Tn + 2 * a * Sn * (ε * s)) ^ 2 * c = a * (Tn * ε + 2 * c * Sn * s) ^ 2 + c - a
  linear_combination (c - a) * f + (4 * c * a ^ 2 * Sn ^ 2 * s ^ 2 - a * Tn ^ 2) * g
    - 4 * a * c * (c - a) * Sn ^ 2 * es

private theorem projection_with_norm {a b c r s t ε : ℤ} {P Q : ℕ → ℤ} {n m : ℕ}
    (ha : 0 < a) (ab : a < b) (bc : b < c) (hr : 0 < r)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (eps : ε = 1 ∨ ε = -1)
    (p : P 0 = ε) (q : P 1 = (2 * a * c + 1) * ε + 2 * c * s)
    (f : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i)
    (p' : Q 0 = ε) (q' : Q 1 = (2 * b * c + 1) * ε + 2 * c * t)
    (g : ∀ i, Q (i + 2) = 2 * (2 * b * c + 1) * Q (i + 1) - Q i)
    (hit : P n = Q m) :
    ∃ l : ℕ, 0 < F a b r l ∧ F a b r l ^ 2 * c = b * P n ^ 2 + c - b := by
  let x := T (2 * a * c + 1) n + 2 * a * S (2 * a * c + 1) n * (ε * s)
  let y := T (2 * b * c + 1) m + 2 * b * S (2 * b * c + 1) m * (ε * t)
  have hc := (ha.trans ab).trans bc
  obtain ⟨hx, ex⟩ := pairRoot ha (ab.trans bc) es eps n
  obtain ⟨hy, ey⟩ := pairRoot (ha.trans ab) bc et eps m
  rw [← value p q f n] at ex
  rw [← value p' q' g m, ← hit] at ey
  have ee : x ^ 2 * b = a * y ^ 2 + b - a := by
    apply mul_right_cancel₀ hc.ne'
    unfold x y; linear_combination b * ex - a * ey
  have eq : (r * x) ^ 2 * b = (a * b + 1) * (a * y ^ 2 + b - a) := by
    rw [mul_pow, er, mul_assoc, ee]
  obtain ⟨l, w, U, k, wl, wu, we, hu, eu, ev, _⟩ :=
    general ha ab y (r * x) (show -b < y by change 0 < y at hy; omega) (mul_pos hr hx) eq
  have cb : 2 * c * b + 1 = 2 * b * c + 1 := by ring
  obtain ⟨i, j, h, _⟩ := congruences c b m
  rw [cb] at h
  have one : w = 1 := by
    let d := (m : ℤ) ^ 2 * c + b * i + S (2 * b * c + 1) m * (ε * t) + k
    have ww : w = 1 + 2 * b * d := by
      rw [we]; unfold y d; rw [h]; ring
    rcases lt_trichotomy d 0 with lt | ze | gt
    · nlinarith only [ww, wl, mul_le_mul_of_nonneg_left (show d ≤ -1 by omega)
        (show 0 ≤ b by omega), show 2 ≤ b by omega]
    · rw [ze] at ww; simpa using ww
    · nlinarith only [ww, wu, mul_le_mul_of_nonneg_left (show 1 ≤ d by omega)
        (show 0 ≤ b by omega), show 2 ≤ b by omega]
  rw [one] at eu ev
  have ur : U = r := by
    have f' : U ^ 2 = r ^ 2 := by
      apply mul_right_cancel₀ (show b ≠ 0 by omega)
      rw [eu, er]; ring
    nlinarith only [f', hr, hu]
  have hy_eq : F a b r l = y := by
    unfold F
    rw [← ur]
    simpa only [mul_one] using ev.symm
  exact ⟨l, hy_eq ▸ hy, hy_eq ▸ ey⟩

private lemma F_step (a c w : ℤ) (i : ℕ) :
    F a c w (i + 2) = (4 * a * c + 2) * F a c w (i + 1) - F a c w i := by
  unfold F; rw [T, S]; ring

private lemma F_strict {a c w : ℤ} (ha : 0 < a) (hc : 0 < c) (hw : 0 < a + w) :
    StrictMono (F a c w) := by
  apply strictMono_nat_of_lt_succ
  suffices ∀ i, 0 < F a c w i ∧ F a c w i < F a c w (i + 1) from fun i => (this i).2
  intro i
  induction i with
  | zero =>
    simp only [F, T, S]
    constructor <;> linarith only [mul_pos hc hw]
  | succ i ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [F_step]
    linarith only [ih.2, mul_pos (mul_pos ha hc) (ih.1.trans ih.2)]

private lemma F_lower {a b r : ℤ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∀ k : ℕ, (4 * a * b + 1) ^ k * F a b r 1 ≤ F a b r (k + 1) := by
  have inc := F_strict ha hb (show 0 < a + r by omega)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (4 * a * b + 1) * F a b r (k + 1) ≤ F a b r (k + 2) := by
      rw [F_step]
      linarith only [inc (show k < k + 1 by omega)]
    calc (4 * a * b + 1) ^ (k + 1) * F a b r 1
        = (4 * a * b + 1) * ((4 * a * b + 1) ^ k * F a b r 1) := by ring
      _ ≤ (4 * a * b + 1) * F a b r (k + 1) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ F a b r (k + 2) := hstep

private lemma P_pos_and_upper {a c s ε : ℤ} {P : ℕ → ℤ}
    (ha : 0 < a) (hc : 2 ≤ c) (hs : a < s) (eps : ε = 1 ∨ ε = -1)
    (h0 : P 0 = ε) (h1 : P 1 = (2 * a * c + 1) * ε + 2 * c * s)
    (hstep : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i) :
    (∀ k : ℕ, 1 < P (k + 1)) ∧ (∀ k : ℕ, P (k + 1) ≤ (4 * a * c + 2) ^ k * (P 1 + 1)) := by
  have hc0 : 0 < c := by omega
  have hP1 : 1 < P 1 := by
    rw [h1]
    rcases eps with rfl | rfl
    · nlinarith only [ha, hc0, hs]
    · have : 1 ≤ s - a := by omega
      have hmul : 2 * c ≤ 2 * c * (s - a) := by nlinarith only [hc0, this]
      nlinarith only [hc, hmul]
  have hmono : ∀ k : ℕ, 1 < P (k + 1) ∧ P (k + 1) < P (k + 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hP1, ?_⟩
      rw [hstep 0, h0]
      rcases eps with rfl | rfl <;> nlinarith only [hP1, mul_pos ha hc0]
    | succ k ih =>
      refine ⟨ih.1.trans ih.2, ?_⟩
      rw [hstep (k + 1)]
      nlinarith only [ih.1, ih.2, mul_pos ha hc0]
  refine ⟨fun k => (hmono k).1, ?_⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : P (k + 2) ≤ (4 * a * c + 2) * P (k + 1) + (if k = 0 then 1 else 0) := by
      rw [hstep k]
      cases k with
      | zero =>
        simp only [ite_true, h0]
        rcases eps with rfl | rfl <;> linarith
      | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_zero]
        linarith only [(hmono k').1]
    cases k with
    | zero =>
      simp only [Nat.zero_add, pow_one, ite_true] at hle ⊢
      nlinarith only [hle, mul_pos ha hc0]
    | succ k' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_zero] at hle
      calc P (k' + 1 + 2) ≤ (4 * a * c + 2) * P (k' + 1 + 1) := hle
        _ ≤ (4 * a * c + 2) * ((4 * a * c + 2) ^ (k' + 1) * (P 1 + 1)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (4 * a * c + 2) ^ (k' + 2) * (P 1 + 1) := by ring

/-- Elementary linear induction showing `c * F a b r i < b * P i` for all `i ≥ 2` on regular triples. -/
private lemma regular_cF_lt_bP {a b c r s ε : ℤ} {P : ℕ → ℤ}
    (ha : 0 < a) (ab : a < b) (hr : 0 < r)
    (er : r ^ 2 = a * b + 1) (ec : c = a + b + 2 * r) (hs : s = a + r)
    (eps : ε = 1 ∨ ε = -1)
    (h0 : P 0 = ε) (h1 : P 1 = (2 * a * c + 1) * ε + 2 * c * s)
    (hstep : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i) :
    ∀ k : ℕ, c * F a b r (k + 2) < b * P (k + 2) ∧
             c * (F a b r (k + 2) - F a b r (k + 1)) < b * (P (k + 2) - P (k + 1)) := by
  have hb : 0 < b := ha.trans ab
  have hc : 0 < c := by omega
  have bc : b < c := by omega
  have ar : a < r := by nlinarith only [er, mul_lt_mul_of_pos_left ab ha, hr, ha]
  have hF0 : F a b r 0 = 1 := by simp [F, T, S]
  have hF1 : F a b r 1 = 2 * b * s + 1 := by simp [F, T, S, hs]; ring
  have hF2 : F a b r 2 = (4 * a * b + 2) * (2 * b * s + 1) - 1 := by
    rw [F_step, hF1, hF0]
  have hP2 : P 2 = (4 * a * c + 2) * P 1 - ε := by
    have hs0 := hstep 0
    simp only [Nat.zero_add] at hs0
    rw [hs0, h0]; ring
  have hcr_bs : c * r - b * s = a * b + a * r + 2 := by
    rw [ec, hs]; linear_combination 2 * er
  have hab2 : 2 ≤ a * b := by nlinarith only [ha, show 2 ≤ b by omega]
  have hbase1 : c * F a b r 2 < b * P 2 := by
    rw [hF2, hP2, h1]
    rcases eps with rfl | rfl
    · have hd : b * ((4 * a * c + 2) * ((2 * a * c + 1) * 1 + 2 * c * s) - 1) -
                c * ((4 * a * b + 2) * (2 * b * s + 1) - 1) =
                8 * a ^ 2 * b * c ^ 2 + 8 * a * b * c * s * (c - b) + 4 * a * b * c - c + b := by ring
      have hpos1 : 0 < 8 * a ^ 2 * b * c ^ 2 := by positivity
      have hpos2 : 0 < 8 * a * b * c * s * (c - b) := by
        have : 0 < s := by omega
        have : 0 < c - b := by omega
        positivity
      have hc4 : c < 4 * a * b * c := by
        have := mul_le_mul_of_nonneg_right hab2 hc.le
        linarith only [this, hc]
      linarith only [hd, hpos1, hpos2, hc4, hb]
    · have hP1_neg : (2 * a * c + 1) * (-1) + 2 * c * s = 2 * c * r - 1 := by rw [hs]; ring
      rw [hP1_neg]
      have hd : b * ((4 * a * c + 2) * (2 * c * r - 1) - -1) -
                c * ((4 * a * b + 2) * (2 * b * s + 1) - 1) =
                8 * a * b * c * (c * r - b * s) - 4 * b * c * (s - r) - 8 * a * b * c - c - b := by ring
      rw [hcr_bs, show s - r = a by omega] at hd
      have h1' : 8 * a * b * c * (a * b + a * r + 2) - 4 * b * c * a - 8 * a * b * c - c - b =
                 8 * a ^ 2 * b ^ 2 * c + 8 * a ^ 2 * b * c * r + 4 * a * b * c - c - b := by ring
      have h2' : c + b < 4 * a * b * c := by
        have := mul_le_mul_of_nonneg_right hab2 hc.le
        linarith only [this, bc, hc]
      have hpos1 : 0 < 8 * a ^ 2 * b ^ 2 * c := by positivity
      have hpos2 : 0 < 8 * a ^ 2 * b * c * r := by positivity
      linarith only [hd, h1', h2', hpos1, hpos2]
  have hbase2 : c * (F a b r 2 - F a b r 1) < b * (P 2 - P 1) := by
    rcases eps with rfl | rfl
    · have h1' : P 1 = 2 * c * (a + s) + 1 := by rw [h1]; ring
      have hbc1 : c * F a b r 1 < b * P 1 := by
        rw [hF1, h1']
        have hdiff : b * (2 * c * (a + s) + 1) - c * (2 * b * s + 1) = 2 * a * b * c + b - c := by ring
        have h2c : c < 2 * a * b * c := by
          have := mul_le_mul_of_nonneg_right hab2 hc.le
          linarith only [this, hc]
        linarith only [hdiff, h2c, hb]
      have hF1_pos : 0 < F a b r 1 := by rw [hF1]; nlinarith only [hb, hs, ha, hr]
      have hFP1 : F a b r 1 < P 1 := by
        have := mul_lt_mul_of_pos_right bc hF1_pos
        nlinarith only [hbc1, this, hb]
      rw [hP2, hF2, ← hF1]
      have hd : b * ((4 * a * c + 2) * P 1 - 1 - P 1) - c * ((4 * a * b + 2) * F a b r 1 - 1 - F a b r 1) =
                4 * a * b * c * (P 1 - F a b r 1) + (b * P 1 - c * F a b r 1) + (c - b) := by ring
      nlinarith only [hd, hbc1, hFP1, bc, mul_pos ha (mul_pos hb hc)]
    · have h1' : P 1 = 2 * c * r - 1 := by rw [h1, hs]; ring
      have hcb1 : b * P 1 < c * F a b r 1 := by
        rw [hF1, h1']
        have hdiff : c * (2 * b * s + 1) - b * (2 * c * r - 1) = 2 * a * b * c + c + b := by
          rw [hs]; ring
        have hpos : 0 < 2 * a * b * c := by positivity
        linarith only [hdiff, hpos, hb, hc]
      linarith only [hbase1, hcb1]
  intro k
  induction k with
  | zero => exact ⟨hbase1, hbase2⟩
  | succ k ih =>
    have hFP : F a b r (k + 2) < P (k + 2) := by
      have hFpos : 0 < F a b r (k + 2) :=
        lt_of_lt_of_le (by simp [F, T, S]) ((F_strict ha hb (by omega)).monotone (Nat.zero_le _))
      have := mul_lt_mul_of_pos_right bc hFpos
      nlinarith only [ih.1, this, hb]
    have hdiff : c * (F a b r (k + 3) - F a b r (k + 2)) < b * (P (k + 3) - P (k + 2)) := by
      rw [hstep (k + 1), F_step]
      have hd : b * (2 * (2 * a * c + 1) * P (k + 2) - P (k + 1) - P (k + 2)) -
                c * ((4 * a * b + 2) * F a b r (k + 2) - F a b r (k + 1) - F a b r (k + 2)) =
                4 * a * b * c * (P (k + 2) - F a b r (k + 2)) +
                (b * (P (k + 2) - P (k + 1)) - c * (F a b r (k + 2) - F a b r (k + 1))) := by ring
      nlinarith only [hd, ih.2, hFP, mul_pos ha (mul_pos hb hc)]
    exact ⟨by linarith only [ih.1, hdiff], hdiff⟩

/-- Universal polynomial inequality on EVERY regular triple collision (`n ≥ 2`). -/
theorem regular_pow_bound
    (a b c r s t ε : ℤ) (P Q : ℕ → ℤ) (n m : ℕ)
    (ha : 0 < a) (ab : a < b) (hr : 0 < r)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (ec : c = a + b + 2 * r) (hs : s = a + r) (ht : t = b + r)
    (hn : 2 ≤ n) (eps : ε = 1 ∨ ε = -1)
    (hP0 : P 0 = ε) (hP1 : P 1 = (2 * a * c + 1) * ε + 2 * c * s)
    (hPstep : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i)
    (hQ0 : Q 0 = ε) (hQ1 : Q 1 = (2 * b * c + 1) * ε + 2 * c * t)
    (hQstep : ∀ i, Q (i + 2) = 2 * (2 * b * c + 1) * Q (i + 1) - Q i)
    (hhit : P n = Q m) :
    b ^ n * (4 * a * b + 1) < 3 * (c + 1) ^ n := by
  have hb : 0 < b := ha.trans ab
  have hc : 0 < c := by omega
  have bc : b < c := by omega
  obtain ⟨l, hyl_pos, hyl_norm⟩ :=
    projection_with_norm ha ab bc hr er es et eps hP0 hP1 hPstep hQ0 hQ1 hQstep hhit
  have inc := F_strict ha hb (show 0 < a + r by omega)
  have hF_lt_y : F a b r n < F a b r l := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hcF := (regular_cF_lt_bP ha ab hr er ec hs eps hP0 hP1 hPstep k).1
    have hFn_pos : 0 < F a b r (k + 2) :=
      lt_of_lt_of_le (by simp [F, T, S]) (inc.monotone (Nat.zero_le _))
    have hPn_pos : 0 < P (k + 2) := by nlinarith only [hcF, hb, hc, hFn_pos]
    have hsq : F a b r (k + 2) ^ 2 * c < F a b r l ^ 2 * c := by
      rw [hyl_norm]
      have h1 : c * F a b r (k + 2) ^ 2 < b * P (k + 2) * F a b r (k + 2) := by
        nlinarith only [hcF, hFn_pos]
      have h2 : F a b r (k + 2) < P (k + 2) := by
        have := mul_lt_mul_of_pos_right bc hFn_pos
        nlinarith only [hcF, this, hb]
      have h3 : b * P (k + 2) * F a b r (k + 2) < b * P (k + 2) ^ 2 := by
        have := mul_lt_mul_of_pos_left h2 (mul_pos hb hPn_pos)
        linarith only [this]
      linarith only [h1, h3, bc]
    by_contra! hle
    exact (not_le_of_gt hsq) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hyl_pos.le hle 2) hc.le)
  have hnl : n < l := inc.lt_iff_lt.mp hF_lt_y
  have hF_le_y : F a b r (n + 1) ≤ F a b r l := inc.monotone (by omega)
  have hPn_bounds := P_pos_and_upper ha (by omega : 2 ≤ c) (show a < s by omega) eps hP0 hP1 hPstep
  have hPn_gt1 : 1 < P n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact hPn_bounds.1 k
  have hFnp1_lt_Pn : F a b r (n + 1) < P n := by
    have hsq : F a b r (n + 1) ^ 2 * c < P n ^ 2 * c := by
      calc F a b r (n + 1) ^ 2 * c ≤ F a b r l ^ 2 * c :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀
              (lt_of_lt_of_le (by simp [F, T, S]) (inc.monotone (Nat.zero_le _))).le hF_le_y 2) hc.le
        _ = b * P n ^ 2 + c - b := hyl_norm
        _ < c * P n ^ 2 := by
            have : 1 < P n ^ 2 := by nlinarith only [hPn_gt1]
            nlinarith only [bc, this]
        _ = P n ^ 2 * c := by ring
    by_contra! hge
    exact (not_le_of_gt hsq) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by omega) hge 2) hc.le)
  have hPn_ub : P n ≤ (4 * a * c + 2) ^ (n - 1) * (P 1 + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact hPn_bounds.2 k
  have hFnp1_lb : (4 * a * b + 1) ^ n * F a b r 1 ≤ F a b r (n + 1) := F_lower ha hb hr n
  have hP1_F1 : b * (P 1 + 1) ≤ 3 * c * F a b r 1 := by
    have hF1 : F a b r 1 = 2 * b * s + 1 := by simp [F, T, S, hs]; ring
    rw [hP1, hF1]
    have has : 2 * a * b * c ≤ 2 * b * c * s := by
      have := mul_le_mul_of_nonneg_left (show a ≤ s by omega) (show 0 ≤ 2 * b * c by positivity)
      linarith only [this]
    have h0 : 0 ≤ 2 * b * c * s := by
      have : 0 < s := by omega
      positivity
    rcases eps with rfl | rfl <;> linarith only [has, h0, bc, hb, hc, mul_pos ha (mul_pos hb hc)]
  have hmain : b * (4 * a * b + 1) ^ n < 3 * c * (4 * a * c + 2) ^ (n - 1) := by
    have hF1_pos : 0 < F a b r 1 := by simp [F, T, S]; nlinarith only [ha, hb, hr]
    apply lt_of_mul_lt_mul_right _ hF1_pos.le
    calc b * (4 * a * b + 1) ^ n * F a b r 1
        = b * ((4 * a * b + 1) ^ n * F a b r 1) := by ring
      _ ≤ b * F a b r (n + 1) := mul_le_mul_of_nonneg_left hFnp1_lb hb.le
      _ < b * P n := mul_lt_mul_of_pos_left hFnp1_lt_Pn hb
      _ ≤ b * ((4 * a * c + 2) ^ (n - 1) * (P 1 + 1)) := mul_le_mul_of_nonneg_left hPn_ub hb.le
      _ = (4 * a * c + 2) ^ (n - 1) * (b * (P 1 + 1)) := by ring
      _ ≤ (4 * a * c + 2) ^ (n - 1) * (3 * c * F a b r 1) :=
          mul_le_mul_of_nonneg_left hP1_F1 (by positivity)
      _ = 3 * c * (4 * a * c + 2) ^ (n - 1) * F a b r 1 := by ring
  have hstep_cb : (4 * a * c + 2) * b ≤ (4 * a * b + 1) * (c + 1) := by
    nlinarith only [ha, hb, hc]
  have hpow_cb : (4 * a * c + 2) ^ (n - 1) * b ^ (n - 1) ≤ (4 * a * b + 1) ^ (n - 1) * (c + 1) ^ (n - 1) := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hstep_cb (n - 1)
  have hmul : b ^ n * (4 * a * b + 1) ^ n < 3 * c * (4 * a * b + 1) ^ (n - 1) * (c + 1) ^ (n - 1) := by
    have hbn : b ^ n = b * b ^ (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ']
    calc b ^ n * (4 * a * b + 1) ^ n
        = (b * (4 * a * b + 1) ^ n) * b ^ (n - 1) := by rw [hbn]; ring
      _ < (3 * c * (4 * a * c + 2) ^ (n - 1)) * b ^ (n - 1) :=
          mul_lt_mul_of_pos_right hmain (pow_pos hb _)
      _ = 3 * c * ((4 * a * c + 2) ^ (n - 1) * b ^ (n - 1)) := by ring
      _ ≤ 3 * c * ((4 * a * b + 1) ^ (n - 1) * (c + 1) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hpow_cb (by positivity)
      _ = 3 * c * (4 * a * b + 1) ^ (n - 1) * (c + 1) ^ (n - 1) := by ring
  have hfac : (4 * a * b + 1) ^ n = (4 * a * b + 1) ^ (n - 1) * (4 * a * b + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp [pow_succ]
  have hc_le : 3 * c * (c + 1) ^ (n - 1) ≤ 3 * (c + 1) ^ n := by
    have hcn : (c + 1) ^ n = (c + 1) * (c + 1) ^ (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ']
    rw [hcn]
    have hpos : 0 ≤ (c + 1) ^ (n - 1) := by positivity
    nlinarith only [hpos]
  have hcancel : b ^ n * (4 * a * b + 1) < 3 * c * (c + 1) ^ (n - 1) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (4 * a * b + 1) ^ (n - 1) by positivity)
    calc b ^ n * (4 * a * b + 1) * (4 * a * b + 1) ^ (n - 1)
        = b ^ n * (4 * a * b + 1) ^ n := by rw [hfac]; ring
      _ < 3 * c * (4 * a * b + 1) ^ (n - 1) * (c + 1) ^ (n - 1) := hmul
      _ = 3 * c * (c + 1) ^ (n - 1) * (4 * a * b + 1) ^ (n - 1) := by ring
  exact lt_of_lt_of_le hcancel hc_le

/-- Universal ratio bound `b < a * n ^ 2` for EVERY regular triple collision with `n ≥ 4`. -/
theorem regular_b_lt_a_n_sq
    (a b c r s t ε : ℤ) (P Q : ℕ → ℤ) (n m : ℕ)
    (ha : 0 < a) (ab : a < b) (hr : 0 < r)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (ec : c = a + b + 2 * r) (hs : s = a + r) (ht : t = b + r)
    (hn : 4 ≤ n) (eps : ε = 1 ∨ ε = -1)
    (hP0 : P 0 = ε) (hP1 : P 1 = (2 * a * c + 1) * ε + 2 * c * s)
    (hPstep : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i)
    (hQ0 : Q 0 = ε) (hQ1 : Q 1 = (2 * b * c + 1) * ε + 2 * c * t)
    (hQstep : ∀ i, Q (i + 2) = 2 * (2 * b * c + 1) * Q (i + 1) - Q i)
    (hhit : P n = Q m) :
    b < a * (n : ℤ) ^ 2 := by
  have hpow := regular_pow_bound a b c r s t ε P Q n m ha ab hr er es et ec hs ht (by omega) eps
    hP0 hP1 hPstep hQ0 hQ1 hQstep hhit
  by_contra! hge
  have hb : 0 < b := ha.trans ab
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hgeR : (a : ℝ) * (n : ℝ) ^ 2 ≤ (b : ℝ) := by exact_mod_cast hge
  have hr_ub : (r : ℝ) ≤ (b : ℝ) / (n : ℝ) + 1 := by
    have hsq : (r : ℝ) ^ 2 ≤ ((b : ℝ) / (n : ℝ) + 1) ^ 2 := by
      have herR : (r : ℝ) ^ 2 = (a : ℝ) * (b : ℝ) + 1 := by exact_mod_cast er
      have hab : (a : ℝ) * (b : ℝ) ≤ (b : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
        nlinarith only [hgeR, hbR]
      have hpos : (0 : ℝ) ≤ 2 * ((b : ℝ) / (n : ℝ)) := by positivity
      nlinarith only [herR, hab, hpos, div_pow (b : ℝ) (n : ℝ) 2]
    nlinarith only [hsq, show (0 : ℝ) < r by exact_mod_cast hr,
      show (0 : ℝ) < (b : ℝ) / (n : ℝ) + 1 by positivity]
  have hc_ub : ((c : ℝ) + 1) / (b : ℝ) ≤ 1 + 2 / (n : ℝ) + 4 / (n : ℝ) ^ 2 := by
    rw [div_le_iff₀ hbR]
    have hecR : (c : ℝ) = (a : ℝ) + (b : ℝ) + 2 * (r : ℝ) := by exact_mod_cast ec
    have ha_div : (a : ℝ) ≤ (b : ℝ) / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
      exact hgeR
    have h3_div : (3 : ℝ) ≤ 3 * (b : ℝ) / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
      nlinarith only [hgeR, haR, show (0 : ℝ) < (n : ℝ) ^ 2 by positivity]
    have hmul : (1 + 2 / (n : ℝ) + 4 / (n : ℝ) ^ 2) * (b : ℝ) =
                (b : ℝ) + 2 * ((b : ℝ) / (n : ℝ)) + (b : ℝ) / (n : ℝ) ^ 2 + 3 * (b : ℝ) / (n : ℝ) ^ 2 := by ring
    linarith only [hecR, hr_ub, ha_div, h3_div, hmul]
  have hexp : (((c : ℝ) + 1) / (b : ℝ)) ^ n ≤ Real.exp 3 := by
    have h1 : ((c : ℝ) + 1) / (b : ℝ) ≤ Real.exp (2 / (n : ℝ) + 4 / (n : ℝ) ^ 2) := by
      have hadd := Real.add_one_le_exp (2 / (n : ℝ) + 4 / (n : ℝ) ^ 2)
      linarith only [hc_ub, hadd]
    have h2 : (((c : ℝ) + 1) / (b : ℝ)) ^ n ≤ (Real.exp (2 / (n : ℝ) + 4 / (n : ℝ) ^ 2)) ^ n :=
      pow_le_pow_left₀ (by positivity) h1 n
    rw [← Real.exp_nat_mul] at h2
    have harg : (n : ℝ) * (2 / (n : ℝ) + 4 / (n : ℝ) ^ 2) ≤ 3 := by
      have hne : (n : ℝ) ≠ 0 := by linarith
      have hsim : (n : ℝ) * (2 / (n : ℝ) + 4 / (n : ℝ) ^ 2) = 2 + 4 / (n : ℝ) := by
        field_simp
      rw [hsim]
      have : 4 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hnR
      linarith
    exact h2.trans (Real.exp_le_exp.mpr harg)
  have hexp3_lt : Real.exp 3 < 21 := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hlt : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ he1 hpos (by decide)
    linarith only [hlt, show (2.72 : ℝ) ^ 3 < 21 by norm_num]
  have hpowR : (4 * (a : ℝ) * (b : ℝ) + 1) < 3 * (((c : ℝ) + 1) / (b : ℝ)) ^ n := by
    have hpowR0 : (b : ℝ) ^ n * (4 * (a : ℝ) * (b : ℝ) + 1) < 3 * ((c : ℝ) + 1) ^ n := by
      exact_mod_cast hpow
    rw [div_pow]
    have hbn : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hbR n
    rw [mul_div_assoc', lt_div_iff₀ hbn]
    linarith only [hpowR0]
  have h4ab : (65 : ℝ) ≤ 4 * (a : ℝ) * (b : ℝ) + 1 := by
    have hn2 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hnR]
    have hb16 : (16 : ℝ) ≤ (b : ℝ) := by nlinarith only [hgeR, haR, hn2]
    nlinarith only [haR, hb16]
  linarith only [hpowR, hexp, hexp3_lt, h4ab]

end QuadRegGap


theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro a b c r s t v U V P Q n m ha ab hr hs ht er es et ec hb hm mn nm grow ratio dv seed p q f l i g hit
  constructor
  · by_contra! h
    exact QuadTree.regular ha ab hr hs ht er es et ec hb hm (by omega)
      mn nm grow ratio dv seed p q f l i g hit
  have sr : s=a+r := by
    have d : s^2=(a+r)^2 := by rw [es,ec]; linear_combination -er
    nlinarith only [d,ha,hr,hs]
  have tr : t=b+r := by
    have d : t^2=(b+r)^2 := by rw [et,ec]; linear_combination -er
    nlinarith only [d,ha,ab,hr,ht]
  have one : r*c-s*t=1 := by rw [sr,tr,ec]; linear_combination er
  obtain ⟨ε,ep,cases⟩:=seed
  obtain ⟨z,x,y⟩ : v=ε ∧ U=s ∧ V=t := by
    rw [one] at cases
    simp only [mul_one] at cases
    rcases cases with k|k <;> omega
  rw [z] at p l
  rw [x,z] at q
  rw [y,z] at i
  exact ⟨QuadRegGap.regular_b_lt_a_n_sq a b c r s t ε P Q n m ha ab hr er es et ec sr tr
      (by omega) ep p q f l i g hit,
    QuadRegGap.regular_pow_bound a b c r s t ε P Q n m ha ab hr er es et ec sr tr
      (by omega) ep p q f l i g hit⟩
