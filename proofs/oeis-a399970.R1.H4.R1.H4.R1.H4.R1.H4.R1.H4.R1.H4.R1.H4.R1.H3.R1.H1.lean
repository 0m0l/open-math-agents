import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private theorem part13x2 : ([0,1] : List ℕ).all (fun i =>
    batch 13 (13+i+1) 1 410 && batch 13 (13+i+1) (-1) 410) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part13x12 : ([2,3,4,5,6,7,8,9,10,11] : List ℕ).all (fun i =>
    batch 13 (13+i+1) 1 410 && batch 13 (13+i+1) (-1) 410) = true := by decide +kernel
theorem row13 : test 13 410=true := by
  unfold test
  rw [show List.range (13-1)=([0,1] : List ℕ) ++ ([2,3,4,5,6,7,8,9,10,11] : List ℕ) by decide]
  simp only [List.all_append,part13x2,part13x12, Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part14x2 : ([0,1] : List ℕ).all (fun i =>
    batch 14 (14+i+1) 1 490 && batch 14 (14+i+1) (-1) 490) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part14x13 : ([2,3,4,5,6,7,8,9,10,11,12] : List ℕ).all (fun i =>
    batch 14 (14+i+1) 1 490 && batch 14 (14+i+1) (-1) 490) = true := by decide +kernel
theorem row14 : test 14 490=true := by
  unfold test
  rw [show List.range (14-1)=([0,1] : List ℕ) ++ ([2,3,4,5,6,7,8,9,10,11,12] : List ℕ) by decide]
  simp only [List.all_append,part14x2,part14x13, Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part15x1 : ([0] : List ℕ).all (fun i =>
    batch 15 (15+i+1) 1 550 && batch 15 (15+i+1) (-1) 550) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part15x3 : ([1,2] : List ℕ).all (fun i =>
    batch 15 (15+i+1) 1 550 && batch 15 (15+i+1) (-1) 550) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part15x7 : ([3,4,5,6] : List ℕ).all (fun i =>
    batch 15 (15+i+1) 1 550 && batch 15 (15+i+1) (-1) 550) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part15x14 : ([7,8,9,10,11,12,13] : List ℕ).all (fun i =>
    batch 15 (15+i+1) 1 550 && batch 15 (15+i+1) (-1) 550) = true := by decide +kernel
theorem row15 : test 15 550=true := by
  unfold test
  rw [show List.range (15-1)=([0] : List ℕ) ++ ([1,2] : List ℕ) ++ ([3,4,5,6] : List ℕ) ++ ([7,8,9,10,11,12,13] : List ℕ) by decide]
  simp only [List.all_append,part15x1,part15x3,part15x7,part15x14, Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part16x1 : ([0] : List ℕ).all (fun i =>
    batch 16 (16+i+1) 1 600 && batch 16 (16+i+1) (-1) 600) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part16x3 : ([1,2] : List ℕ).all (fun i =>
    batch 16 (16+i+1) 1 600 && batch 16 (16+i+1) (-1) 600) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part16x7 : ([3,4,5,6] : List ℕ).all (fun i =>
    batch 16 (16+i+1) 1 600 && batch 16 (16+i+1) (-1) 600) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem part16x15 : ([7,8,9,10,11,12,13,14] : List ℕ).all (fun i =>
    batch 16 (16+i+1) 1 600 && batch 16 (16+i+1) (-1) 600) = true := by decide +kernel
theorem row16 : test 16 600=true := by
  unfold test
  rw [show List.range (16-1)=([0] : List ℕ) ++ ([1,2] : List ℕ) ++ ([3,4,5,6] : List ℕ) ++ ([7,8,9,10,11,12,13,14] : List ℕ) by decide]
  simp only [List.all_append,part16x1,part16x3,part16x7,part16x15, Bool.and_self]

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
    (hm : 13 ≤ m) (mx : m≤16) (mn : m<n) (nm : n<2*m)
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
    · exact ⟨_,row13⟩
    · exact ⟨_,row14⟩
    · exact ⟨_,row15⟩
    · exact ⟨_,row16⟩
  exact applyTree ha ab hr er es ec sr hb (by omega) mn nm grow ratio (vv.symm ▸ eps) dv coll tab

end QuadTree

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro a b c r s t v U V P Q n m ha ab hr hs ht er es et ec hb hm mx mn nm grow ratio dv seed p q f l i g hit
  exact QuadTree.regular ha ab hr hs ht er es et ec hb hm mx mn nm grow ratio dv seed p q f l i g hit
