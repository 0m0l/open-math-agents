import OMAStatements.S_mo_95105

namespace OMA.PerfectInvariant

open OMA.S_mo_95105 Filter Topology Finset
variable {R : Type} [NormedCommRing R] [NormMulClass R] [NormOneClass R] [IsUltrametricDist R]

private theorem addBound {u v : R} {D : ℝ} (hu : ‖u‖≤D) (hv : ‖v‖≤D) : ‖u+v‖≤D :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)

private theorem subBound {u v : R} {D : ℝ} (hu : ‖u‖≤D) (hv : ‖v‖≤D) : ‖u-v‖≤D := by
  simpa [sub_eq_add_neg] using addBound hu (show ‖-v‖≤D by simpa using hv)

private theorem powLip {u v : R} (hu : ‖u‖≤1) (hv : ‖v‖≤1) (n : ℕ) : ‖u^n-v^n‖≤‖u-v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u^(n+1)-v^(n+1)=(u^n-v^n)*u+v^n*(u-v) by ring]
    apply addBound
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hu |>.trans ih
    · rw [norm_mul,norm_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)

private structure Data (R : Type) [NormedCommRing R] where
  m : ℕ
  b : ℕ → R
  add : ∀ u v : R, (u+v)^(m+2)=u^(m+2)+v^(m+2)
  root : ∀ i, b (i+1)^(m+2)=b i
  small : ∀ i, ‖b i‖<1

namespace Data

variable (P : Data R)
private def r := ‖P.b 0‖^(P.m+1)
private noncomputable def c := max (Real.sqrt P.r) ‖P.b 1‖
private theorem r0 : 0≤P.r := pow_nonneg (norm_nonneg _) _
private theorem rb : P.r ≤ ‖P.b 0‖ := by
  unfold r; rw [pow_succ]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (P.small 0).le)
private theorem r1 : P.r<1 := P.rb.trans_lt (P.small 0)
private theorem c0 : 0≤P.c := (Real.sqrt_nonneg _).trans (le_max_left _ _)
private theorem c1 : P.c<1 :=
  max_lt ((Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by simpa using P.r1)) (P.small 1)
private theorem rc2 : P.r≤P.c*P.c := by
  have h := mul_self_le_mul_self (Real.sqrt_nonneg P.r) (show Real.sqrt P.r≤P.c from le_max_left _ _)
  simpa [Real.mul_self_sqrt P.r0] using h
private theorem rc : P.r≤P.c := P.rc2.trans (mul_le_of_le_one_right P.c0 P.c1.le)

private def Ball (d : ℕ → R) := ∀ i, ‖d i‖≤P.r
private def Near (D : ℝ) (d e : ℕ → R) := (∀ i, ‖d i-e i‖≤D) ∧ ‖d 0-e 0‖≤P.c*D

private theorem powSub (a b : R) : (a-b)^(P.m+2)=a^(P.m+2)-b^(P.m+2) := by
  have h := P.add (a-b) b
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

private theorem total {d} (hd : P.Ball d) (i : ℕ) : ‖P.b i+d i‖≤1 :=
  addBound (P.small i).le ((hd i).trans P.r1.le)
private theorem totalZero {d} (hd : P.Ball d) : ‖P.b 0+d 0‖≤‖P.b 0‖ :=
  addBound le_rfl ((hd 0).trans P.rb)
private theorem totalOne {d} (hd : P.Ball d) : ‖P.b 1+d 1‖≤P.c :=
  addBound (le_max_right _ _) ((hd 1).trans P.rc)
private theorem coef {d} (hd : P.Ball d) : ‖(P.b 0+d 0)^(P.m+1)‖≤P.r := by
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (P.totalZero hd) _

private theorem ballStep {d} (hd : P.Ball d) : P.Ball (update P.m P.b d) := by
  intro i; apply subBound
  · rw [norm_pow,pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ((hd _).trans P.r1.le))).trans (hd _)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (P.total hd _)).trans (P.coef hd)

private theorem nearStep {d e} (hd : P.Ball d) (he : P.Ball e) {D : ℝ} (D0 : 0≤D) (hn : P.Near D d e) :
    P.Near (P.c*D) (update P.m P.b d) (update P.m P.b e) := by
  let A := (P.b 0+d 0)^(P.m+1)
  let B := (P.b 0+e 0)^(P.m+1)
  have diff : ‖A-B‖≤P.c*D := by
    have h := powLip (P.total hd 0) (P.total he 0) (P.m+1)
    rw [add_sub_add_left_eq_sub] at h
    exact h.trans hn.2
  have factors (j : ℕ) : ‖d j^(P.m+2)-e j^(P.m+2)‖≤P.r*D := by
    rw [←P.powSub,norm_pow,pow_succ]
    have u := subBound (hd j) (he j)
    apply mul_le_mul _ (hn.1 j) (norm_nonneg _) P.r0
    rw [pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (u.trans P.r1.le))).trans u
  have bound (i : ℕ) : ‖update P.m P.b d i-update P.m P.b e i‖ ≤
      max (P.r*D) ((P.c*D)*‖P.b (i+1)+e (i+1)‖) := by
    have id : update P.m P.b d i-update P.m P.b e i =
        (d (i+1)^(P.m+2)-e (i+1)^(P.m+2)-A*(d (i+1)-e (i+1))) -
        (A-B)*(P.b (i+1)+e (i+1)) := by unfold update; dsimp only [A,B]; ring
    rw [id]; apply subBound
    · apply le_trans _ (le_max_left _ _); apply subBound (factors _)
      rw [norm_mul]; exact mul_le_mul (P.coef hd) (hn.1 _) (norm_nonneg _) P.r0
    · apply le_trans _ (le_max_right _ _); rw [norm_mul]; gcongr
  constructor
  · intro i; apply (bound i).trans; apply max_le
    · gcongr; exact P.rc
    · exact mul_le_of_le_one_right (mul_nonneg P.c0 D0) (P.total he _)
  · apply (bound 0).trans; apply max_le
    · calc P.r*D ≤ (P.c*P.c)*D := mul_le_mul_of_nonneg_right P.rc2 D0
           _ = _ := by ring
    · calc (P.c*D)*‖P.b (0+1)+e (0+1)‖ ≤ (P.c*D)*P.c :=
             mul_le_mul_of_nonneg_left (P.totalOne he) (mul_nonneg P.c0 D0)
           _ = _ := by ring

private theorem nearBall {d e} (hd : P.Ball d) (he : P.Ball e) : P.Near 1 d e := by
  constructor
  · intro i; exact (subBound (hd i) (he i)).trans P.r1.le
  · rw [mul_one]; exact (subBound (hd 0) (he 0)).trans P.rc

private theorem uniq {d e} (hd : P.Ball d) (he : P.Ball e)
    (fd : update P.m P.b d=d) (fe : update P.m P.b e=e) : d=e := by
  have close (n : ℕ) : P.Near (P.c^n) d e := by
    induction n with
    | zero => simpa using P.nearBall hd he
    | succ n ih =>
      have h:=P.nearStep hd he (pow_nonneg P.c0 n) ih
      rwa [fd,fe,←pow_succ'] at h
  funext i
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one P.c0 P.c1) (Eventually.of_forall (fun n => (close n).1 i))))

private theorem build [CompleteSpace R] :
    ∃ d, P.Ball d ∧ update P.m P.b d=d ∧
      ∀ i, Tendsto (fun n => correction P.m P.b n i) atTop (𝓝 (d i)) := by
  let d := correction P.m P.b
  have hb (n : ℕ) : P.Ball (d n) := by
    induction n with
    | zero => intro i; simpa [d,correction] using P.r0
    | succ n ih => exact P.ballStep ih
  have hn (n : ℕ) : P.Near (P.c^n) (d n) (d (n+1)) := by
    induction n with
    | zero => simpa using P.nearBall (hb 0) (hb 1)
    | succ n ih =>
      change P.Near (P.c^(n+1)) (update P.m P.b (d n)) (update P.m P.b (d (n+1)))
      rw [pow_succ']; exact P.nearStep (hb n) (hb (n+1)) (pow_nonneg P.c0 n) ih
  have cv (i : ℕ) : CauchySeq (fun n => d n i) :=
    cauchySeq_of_le_geometric P.c 1 P.c1 (fun n => by simpa only [dist_eq_norm,one_mul] using (hn n).1 i)
  choose v hv using fun i => cauchySeq_tendsto_of_complete (cv i)
  refine ⟨v,fun i => le_of_tendsto (hv i).norm (Eventually.of_forall (fun n => hb n i)),?_,hv⟩
  funext i; apply tendsto_nhds_unique (f:=fun n => d (n+1) i) _ ((hv i).comp (tendsto_add_atTop_nat 1))
  exact ((hv (i+1)).pow _).sub (((tendsto_const_nhds.add (hv 0)).pow _).mul (tendsto_const_nhds.add (hv (i+1))))

private theorem zeroNorm {d} (hd : P.Ball d) (fd : update P.m P.b d=d) (hb : 0<‖P.b 0‖) :
    ‖P.b 0+d 0‖=‖P.b 0‖ := by
  have hr : 0<P.r := pow_pos hb _
  have rsmall : ‖d 0‖ ≤ P.r*P.c := by
    rw [←congrFun fd 0]; apply subBound
    · rw [norm_pow,pow_succ]
      apply mul_le_mul _ ((hd 1).trans P.rc) (norm_nonneg _) P.r0
      rw [pow_succ]; exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        ((hd 1).trans P.r1.le))).trans (hd 1)
    · rw [norm_mul]; exact mul_le_mul (P.coef hd) (P.totalOne hd) (norm_nonneg _) P.r0
  have h : ‖d 0‖<‖P.b 0‖ :=
    ((rsmall.trans_lt (mul_lt_of_lt_one_right hr P.c1))).trans_le P.rb
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne',max_eq_left h.le]

private def tower (d : ℕ → R) (i : ℕ) := P.b i+d i
private def param (v : ℕ → R) := -(v 0)^(P.m+1)
private def Compat (v : ℕ → R) := ∀ i, v i=v (i+1)^(P.m+2)+P.param v*v (i+1)

private theorem towerOK {d} (fd : update P.m P.b d=d) : P.Compat (P.tower d) := by
  intro i
  have h:=congrFun fd i
  dsimp only [update] at h
  unfold tower param
  rw [P.add,P.root]; linear_combination -h

private theorem towerUnique {v t} (hv : P.Compat v) (ht : P.Compat t)
    (bv : ∀ i, ‖v i-P.b i‖≤P.r) (bt : ∀ i, ‖t i-P.b i‖≤P.r) : v=t := by
  have fix {z} (hz : P.Compat z) : update P.m P.b (fun i => z i-P.b i) = (fun i => z i-P.b i) := by
    funext i
    simp only [update,add_sub_cancel,P.powSub,P.root]
    have h:=hz i; unfold param at h; linear_combination -h
  have h:=P.uniq bv bt (fix hv) (fix ht)
  funext i; exact sub_left_inj.mp (congrFun h i)

private theorem rootPow (i k : ℕ) : (P.b (i+k))^((P.m+2)^k)=P.b i := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_mul,←Nat.add_assoc,P.root]; exact ih


private def twist (a v : ℕ → R) (i : ℕ) := ∑ k ∈ range (i+1), a k*v (i-k)

private def LT (y : R) : R →+ R where
  toFun t := t^(P.m+2)+y*t
  map_zero' := by simp
  map_add' s t := by rw [P.add,mul_add]; abel

private theorem twisted {v : ℕ → R} (hv : P.Compat v) (a : ℕ → R)
    (ha : ∀ k, (a k)^(P.m+2)=a k) (unit : (a 0)^(P.m+1)=1) :
    P.param (twist a v)=P.param v ∧ P.Compat (twist a v) := by
  have py : P.param (twist a v)=P.param v := by simp [param,twist,mul_pow,unit]
  refine ⟨py,fun i => ?_⟩
  rw [py]; change twist a v i=P.LT (P.param v) (twist a v (i+1))
  have lin (k : ℕ) (t : R) : P.LT (P.param v) (a k*t)=a k*(P.LT (P.param v) t) := by
    change (a k*t)^(P.m+2)+_ = _
    simp only [LT,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_pow,ha]; ring
  have vanish : P.LT (P.param v) (v 0)=0 := by
    change (v 0)^(P.m+2)+(-(v 0)^(P.m+1))*(v 0)=0; ring
  unfold twist
  rw [map_sum]
  conv_rhs => rw [sum_range_succ]
  simp only [Nat.sub_self,lin,vanish,mul_zero,add_zero]
  apply sum_congr rfl; intro k hk
  have e : i+1-k=i-k+1 := by have := mem_range.mp hk; omega
  rw [e]; exact congrArg (fun z => a k*z) (hv (i-k))

private theorem rootHead (i k : ℕ) (h : k ≤ i) : P.b i^((P.m+2)^k)=P.b (i-k) := by
  simpa only [Nat.sub_add_cancel h] using P.rootPow (i-k) k

private theorem rootTail (i k : ℕ) (h : i<k) : ‖P.b i^((P.m+2)^k)‖≤P.r := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show i+1≤k from h)
  have first : ‖(P.b 0)^(P.m+2)‖≤P.r := by
    rw [norm_pow,pow_succ]; exact mul_le_of_le_one_right P.r0 (P.small 0).le
  rw [hl,pow_add,pow_mul,pow_succ,pow_mul,P.rootHead i i (le_refl _),Nat.sub_self,norm_pow]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero l (by omega : P.m+2≠0))
  rw [hj,pow_succ]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (first.trans P.r1.le))).trans first

private theorem twistBound {v : ℕ → R} (hv : ∀ i, ‖v i-P.b i‖≤P.r) (a : ℕ → R)
    (ha : ∀ k, ‖a k‖≤1) (i : ℕ) {z : R}
    (hs : HasSum (fun k => a k*P.b i^((P.m+2)^k)) z) : ‖twist a v i-z‖≤P.r := by
  classical
  let f (k : ℕ) := if k ≤ i then a k*v (i-k) else 0
  have hf : HasSum f (twist a v i) := by
    have t : HasSum f (∑ k ∈ range (i+1), f k) := hasSum_sum_of_ne_finset_zero (s:=range (i+1)) (f:=f) (fun k hk => by
      have h : ¬k ≤ i := by simp only [mem_range] at hk; omega
      simp [f,h])
    convert t using 1
    apply sum_congr rfl; intro k hk
    have h : k ≤ i := by have := mem_range.mp hk; omega
    simp [f,h]
  have d (k : ℕ) : ‖f k-a k*P.b i^((P.m+2)^k)‖≤P.r := by
    by_cases h : k ≤ i
    · simp only [f,if_pos h,P.rootHead i k h,←mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha k)).trans (hv _)
    · simp only [f,if_neg h,zero_sub,norm_neg,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha k)).trans (P.rootTail i k (lt_of_not_ge h))
  apply le_of_tendsto (hf.sub hs).tendsto_sum_nat.norm
  exact Eventually.of_forall (fun _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg P.r0 (fun k _ => d k))


end Data
end OMA.PerfectInvariant

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_95105.main := by
  intro R _ _ _ _ _ m b add root bpos small
  let P : OMA.PerfectInvariant.Data R := ⟨m,b,add,root,small⟩
  obtain ⟨d,bd,fd,lim⟩ := P.build
  let v := P.tower d
  let y := P.param v
  have hv : P.Compat v := P.towerOK fd
  have bv (i : ℕ) : ‖v i-b i‖≤P.r := by simpa [v,OMA.PerfectInvariant.Data.tower,P] using bd i
  refine ⟨y,?_,?_,?_,?_⟩
  · exact ((tendsto_const_nhds.add (lim 0)).pow (m+1)).neg
  · change ‖-(b 0+d 0)^(m+1)‖=_
    rw [norm_neg,norm_pow,P.zeroNorm bd fd bpos]
  · intro s iso a fixed unit coeff series
    let Q : OMA.PerfectInvariant.Data R := ⟨m,fun i => s (b i),add,
      fun i => by rw [←map_pow,root], fun i => by simpa only [iso] using small i⟩
    let sv := fun i => s (v i)
    have sy : Q.param sv = s y := by simp [Q,sv,y,OMA.PerfectInvariant.Data.param,P]
    have sc : Q.Compat sv := by
      intro i; rw [sy]; exact (congrArg s (hv i)).trans (by simp [sv,Q,y,P])
    have sb (i : ℕ) : ‖sv i-Q.b i‖≤Q.r := by
      change ‖s (v i)-s (b i)‖≤‖s (b 0)‖^(m+1)
      rw [←map_sub,iso,iso]; exact bv i
    have tw := P.twisted hv a fixed unit
    have eq := Q.towerUnique sc (t:=OMA.PerfectInvariant.Data.twist a v) tw.2 sb
      (fun i => by change _≤‖s (b 0)‖^(m+1); rw [iso]; exact P.twistBound bv a coeff i (series i))
    exact sy.symm.trans ((congrArg Q.param eq).trans tw.1)
  · intro t z hz ht bt
    have eq := P.towerUnique (v:=t) (t:=v) (by intro i; simpa only [hz,P,OMA.PerfectInvariant.Data.param] using ht i) hv bt bv
    subst t; exact hz
