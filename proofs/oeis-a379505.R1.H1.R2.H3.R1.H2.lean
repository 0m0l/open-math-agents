import OMAReductions.R_oeis_a379505_R1_H1_R2_H3_R1
import Mathlib

-- Step oeis-a379505.R1.H1.R2.H3.R1.H2: two odd prime factors, k = 1 or 2
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A379505
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352428

/-!
# Nine infinite families of divisor partitions

For A = 2^k write the divisors of A p^x q^y as a rectangle indexed by
the exponents of p and q. At a grid point (i,j) we have the multiples
of p^i q^j by the divisors of A. We build two different divisor subsets
with sum (σ(n)+1)/2, both avoiding 1. Even after forgetting the order of
the parts they differ, since their complements contain both ones.

The lemma grow extends a rectangle by four rows or columns. It scales one
half-sum subset from a four-wide strip, with no extra one in the strip,
and appends the same set to both old choices. The old and new divisors
are separated by divisibility by a power of p or q. This preserves their
difference and handles arbitrarily large exponents. The certificates are
lists of ordinary divisors, checked for membership and sums as finite sets.
In each two-choice certificate the final number distinguishes the sets.

The smallest rectangle for (A,p,q) = (4,13,19) has σ(n)+1 < 2n. Here the
count is zero. For this triple we start two induction chains one step later.
-/

namespace A379505.Bands

open Finset OMA.S_oeis_a379505

/-- For t = 1 require two distinct choices avoiding the two ones.
For t = 0 a single ordinary half-sum suffices. -/
private def Tile (n t : ℕ) : Prop :=
  ∃ U V : Finset ℕ, U ⊆ n.divisors ∧ V ⊆ n.divisors ∧
    2*U.sum id=n.divisors.sum id+t ∧ 2*V.sum id=n.divisors.sum id+t ∧
    (t=1 → 1 ∉ U ∧ 1 ∉ V ∧ U≠V)

private theorem enough_two {n : ℕ} (hn : 1 < n) (h : Tile n 1) : a n ≠ 1 := by
  intro ha
  obtain ⟨U,V,su,sv,x,y,h⟩ := h
  obtain ⟨nu,nv,ne⟩ := h rfl
  obtain ⟨q,S,_,_,_,_,f⟩ := OMA.R_oeis_a379505_R1_H1_R2.rigid hn ha
  have u := f 0 U (by decide) (subset_erase.mpr ⟨su,nu⟩) (by simpa using x)
  have v := f 0 V (by decide) (subset_erase.mpr ⟨sv,nv⟩) (by simpa using y)
  rcases u with ⟨p,e⟩|⟨p,e⟩ <;> rcases v with ⟨r,d⟩|⟨r,d⟩
  · exact ne (e.trans d.symm)
  · omega
  · omega
  · exact ne (e.trans d.symm)

/-- A new strip of width four contributes half the sum of its own
divisors. It is scaled far enough in the p direction to be disjoint. -/
private theorem grow {p z i t : ℕ} (pr : p.Prime) (co : p.Coprime z) (hz : 0 < z)
    (seed : Tile (z*p^i) t) (strip : Tile (z*p^3) 0) :
    Tile (z*p^(i+4)) t := by
  obtain ⟨U,V,su,sv,eu,ev,hs⟩ := seed
  obtain ⟨W,_,sw,_,ew,_⟩ := strip
  let a := p^(i+1)
  let T := W.image (a*·)
  have pp := pr.pos
  have pa : 0 < a := by positivity
  have big : 1 < a := one_lt_pow₀ pr.one_lt (by omega)
  have pw : z*p^3*a=z*p^(i+4) := by
    unfold a
    rw [mul_assoc,←pow_add,show 3+(i+1)=i+4 by omega]
  have sT : T ⊆ (z*p^(i+4)).divisors := by
    intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm a]
    exact Nat.mem_divisors.mpr
      ⟨(mul_dvd_mul_right (Nat.dvd_of_mem_divisors (sw hr)) a).trans (dvd_of_eq pw),by positivity⟩
  have ds : Disjoint (z*p^i).divisors T := by
    rw [disjoint_left]
    intro d hd ht
    obtain ⟨r,_,rfl⟩ := mem_image.mp ht
    have dvd := (dvd_mul_right a r).trans (Nat.dvd_of_mem_divisors hd)
    have h : a ∣ p^i := (co.pow_left _).dvd_of_dvd_mul_left dvd
    have le := Nat.le_of_dvd (by positivity) h
    unfold a at le
    rw [pow_succ] at le
    exact (lt_mul_of_one_lt_right (by positivity) pr.one_lt).not_ge le
  have one : 1 ∉ T := by
    intro h
    obtain ⟨r,_,e⟩ := mem_image.mp h
    exact (ne_of_gt big) (Nat.eq_one_of_dvd_one ⟨r,e.symm⟩)
  have inj : Function.Injective (fun x => a*x) := fun _ _ e => Nat.eq_of_mul_eq_mul_left pa e
  have sumT : T.sum id=a*W.sum id := by
    unfold T
    rw [sum_image inj.injOn,mul_sum]
    rfl
  have sig (e : ℕ) : (z*p^e).divisors.sum id=z.divisors.sum id*(p^e).divisors.sum id :=
    (co.symm.pow_right e).sum_divisors_mul
  have split : (z*p^(i+4)).divisors.sum id =
      (z*p^i).divisors.sum id+a*(z*p^3).divisors.sum id := by
    rw [sig,sig,sig,Nat.sum_divisors_prime_pow pr,Nat.sum_divisors_prime_pow pr,
      Nat.sum_divisors_prime_pow pr,show i+4+1=(i+1)+(3+1) by omega,sum_range_add]
    dsimp only [id]
    simp_rw [pow_add p (i+1)]
    rw [←mul_sum]
    unfold a
    ring
  have sub : (z*p^i).divisors ⊆ (z*p^(i+4)).divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans
      (mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))),by positivity⟩
  have fresh : U ∪ T=V ∪ T → U=V := by
    intro e
    ext x
    by_cases h : x ∈ T
    · have n : x ∉ (z*p^i).divisors := fun d => disjoint_left.mp ds d h
      simp [show x∉U from fun k => n (su k),show x∉V from fun k => n (sv k)]
    have m : x ∈ U ∪ T ↔ x ∈ V ∪ T := by rw [e]
    simpa [h] using m
  refine ⟨U ∪ T,V ∪ T,union_subset (su.trans sub) sT,union_subset (sv.trans sub) sT,?_,?_,?_⟩
  · rw [sum_union (ds.mono_left su),sumT,split]
    linarith only [eu,Nat.mul_le_mul_left a ew.ge,Nat.mul_le_mul_left a ew.le]
  · rw [sum_union (ds.mono_left sv),sumT,split]
    linarith only [ev,Nat.mul_le_mul_left a ew.ge,Nat.mul_le_mul_left a ew.le]
  intro h
  obtain ⟨h1,h2,h3⟩ := hs h
  exact ⟨by simp [h1,one],by simp [h2,one],fun e => h3 (fresh e)⟩

private def total (p e : ℕ) := ∑ i ∈ range (e+1), p^i

private theorem formula {A p q : ℕ} (x y : ℕ) (hp : p.Prime) (hq : q.Prime)
    (ap : A.Coprime p) (aq : A.Coprime q) (pq : p.Coprime q) :
    (A*(p^x*q^y)).divisors.sum id=A.divisors.sum id*total p x*total q y := by
  have l : A.Coprime (p^x*q^y) := (ap.pow_right _).mul_right (aq.pow_right _)
  have r := (pq.pow_left x).pow_right y
  have a : (A*(p^x*q^y)).divisors.sum id=A.divisors.sum id*(p^x*q^y).divisors.sum id :=
    l.sum_divisors_mul
  have b : (p^x*q^y).divisors.sum id=(p^x).divisors.sum id*(q^y).divisors.sum id :=
    r.sum_divisors_mul
  rw [a,b,Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hq,mul_assoc]
  rfl

private abbrev Good (A p q : ℕ) : Prop :=
  1 < A ∧ p.Prime ∧ q.Prime ∧ A.Coprime p ∧ A.Coprime q ∧ p.Coprime q

private abbrev Ok (n m : ℕ) (xs : List ℕ) : Prop :=
  (∀ d ∈ xs, d ∣ n) ∧ 2*xs.toFinset.sum id=m

private theorem ok_sub {n m : ℕ} {L : List ℕ} (hn : n≠0) (h : Ok n m L) :
    L.toFinset ⊆ n.divisors := by
  intro d hd
  exact Nat.mem_divisors.mpr ⟨h.1 d (List.mem_toFinset.mp hd),hn⟩

private theorem half {A p q x y : ℕ} (g : Good A p q) (L : List ℕ)
    (h : Ok (A*(p^x*q^y)) (A.divisors.sum id*total p x*total q y) L) :
    Tile (A*(p^x*q^y)) 0 := by
  obtain ⟨aa,hp,hq,ap,aq,pq⟩ := g
  have := hp.pos
  have := hq.pos
  have sub := ok_sub (by positivity) h
  have e := h.2
  rw [←formula _ _ hp hq ap aq pq] at e
  exact ⟨_,_,sub,sub,e,e,by simp⟩

private theorem two_choices {A p q x y : ℕ} (g : Good A p q) (X Y : List ℕ) (w : ℕ)
    (h : Ok (A*(p^x*q^y)) (A.divisors.sum id*total p x*total q y+1) X ∧
      Ok (A*(p^x*q^y)) (A.divisors.sum id*total p x*total q y+1) Y ∧
      1 ∉ X ∧ 1 ∉ Y ∧ w ∈ X ∧ w ∉ Y) : Tile (A*(p^x*q^y)) 1 := by
  obtain ⟨aa,hp,hq,ap,aq,pq⟩ := g
  have := hp.pos
  have := hq.pos
  obtain ⟨x,y,a,b,c,d⟩ := h
  refine ⟨_,_,ok_sub (by positivity) x,ok_sub (by positivity) y,?_,?_,fun _ => ?_⟩
  · rw [formula _ _ hp hq ap aq pq];exact x.2
  · rw [formula _ _ hp hq ap aq pq];exact y.2
  refine ⟨by simpa using a,by simpa using b,fun e => d (List.mem_toFinset.mp ?_)⟩
  rw [←e]
  exact List.mem_toFinset.mpr c

private theorem ladder {P : ℕ → Prop} {a : ℕ} (first : P a) (second : P (a+2))
    (step : ∀ i, P i → P (i+4)) : ∀ i, P (i+i+a) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i=0
    · rw [e,zero_add,zero_add];exact first
    by_cases h : i=1
    · rw [show i+i+a=a+2 by omega];exact second
    rw [show i+i+a=(i-2)+(i-2)+a+4 by omega]
    exact step _ (ih _ (by omega))

private abbrev Grid (A p q x y t : ℕ) := Tile (A*(p^x*q^y)) t

private theorem grow_x {A p q t y : ℕ} (g : Good A p q)
    (base : Grid A p q 3 y 0) (x : ℕ) (seed : Grid A p q x y t) :
    Grid A p q (x+4) y t := by
  obtain ⟨a,hp,hq,ap,_,pq⟩ := g
  have co : p.Coprime (A*q^y) := ap.symm.mul_right (pq.pow_right y)
  have := hq.pos
  unfold Grid at *
  rw [mul_comm (p^x),←mul_assoc] at seed
  rw [mul_comm (p^3),←mul_assoc] at base
  rw [mul_comm (p^(x+4)),←mul_assoc]
  exact grow hp co (by positivity) seed base

private theorem grow_y {A p q t x : ℕ} (g : Good A p q)
    (base : Grid A p q x 3 0) (y : ℕ) (seed : Grid A p q x y t) :
    Grid A p q x (y+4) t := by
  obtain ⟨a,hp,hq,_,aq,pq⟩ := g
  have co : q.Coprime (A*p^x) := aq.symm.mul_right (pq.symm.pow_right x)
  have := hp.pos
  unfold Grid at *
  rw [←mul_assoc] at seed base ⊢
  exact grow hq co (by positivity) seed base

private theorem shortfall {A p q x y : ℕ} (g : Good A p q)
    (h : A.divisors.sum id*total p x*total q y+1 < 2*(A*(p^x*q^y))) :
    a (A*(p^x*q^y)) ≠ 1 := by
  obtain ⟨aa,hp,hq,ap,aq,pq⟩ := g
  rw [←formula _ _ hp hq ap aq pq] at h
  intro ha
  let n := A*(p^x*q^y)
  have := hp.pos
  have := hq.pos
  have hn : 1 < n := one_lt_mul_of_lt_of_le aa (show 0 < p^x*q^y by positivity)
  obtain ⟨b,S,_,_,top,bal,_⟩ := OMA.R_oeis_a379505_R1_H1_R2.rigid hn ha
  have hle : ({n}:Finset ℕ).sum id ≤ S.sum id :=
    sum_le_sum_of_subset (singleton_subset_iff.mpr top)
  rw [sum_singleton,id] at hle
  change n.divisors.sum id+1 < 2*n at h
  omega

private def Plan (A p q : ℕ) : Prop :=
  Good A p q ∧
  Grid A p q 3 3 0 ∧ Grid A p q 3 2 0 ∧ Grid A p q 3 4 0 ∧
  Grid A p q 2 3 0 ∧ Grid A p q 4 3 0 ∧
  Grid A p q 2 4 1 ∧ Grid A p q 4 2 1 ∧ Grid A p q 4 4 1 ∧
  (Grid A p q 2 2 1 ∨
    (Grid A p q 2 6 1 ∧ Grid A p q 6 2 1 ∧ a (A*(p^2*q^2)) ≠ 1))

set_option maxHeartbeats 1000000 in
private theorem fill {A p q : ℕ} (plan : Plan A p q) (i l : ℕ) :
    a (A*(p^(i+i+2)*q^(l+l+2))) ≠ 1 := by
  obtain ⟨g,c33,c32,c34,c23,c43,c24,c42,c44,base⟩ := plan
  have enough {x y} (h : Grid A p q x y 1) : a (A*(p^x*q^y)) ≠ 1 := by
    have := g.2.1.pos
    have := g.2.2.1.pos
    exact enough_two (one_lt_mul_of_lt_of_le g.1 (show 0 < p^x*q^y by positivity)) h
  have stripY (j) : Grid A p q (j+j+2) 3 0 :=
    ladder (P:=fun x => Grid A p q x 3 0) (a:=2) c23 c43 (grow_x g c33) j
  have row (j) : Grid A p q (j+j+2) 4 1 :=
    ladder (P:=fun x => Grid A p q x 4 1) (a:=2) c24 c44 (grow_x g c34) j
  rcases base with c22 | ⟨c26,c62,tiny⟩
  · have c : Grid A p q (i+i+2) 2 1 :=
      ladder (P:=fun x => Grid A p q x 2 1) (a:=2) c22 c42 (grow_x g c32) i
    exact enough (ladder (P:=fun y => Grid A p q (i+i+2) y 1)
      (a:=2) c (row i) (grow_y g (stripY i)) l)
  cases i with
  | zero =>
    cases l with
    | zero => exact tiny
    | succ l =>
      rw [show l.succ+l.succ+2=l+l+4 by omega]
      exact enough (ladder (P:=fun y => Grid A p q 2 y 1)
        (a:=4) c24 c26 (grow_y g c23) l)
  | succ i =>
    have c : Grid A p q (i.succ+i.succ+2) 2 1 := by
      rw [show i.succ+i.succ+2=i+i+4 by omega]
      exact ladder (P:=fun x => Grid A p q x 2 1) (a:=4) c42 c62 (grow_x g c32) i
    exact enough (ladder (P:=fun y => Grid A p q (i.succ+i.succ+2) y 1)
      (a:=2) c (row i.succ) (grow_y g (stripY i.succ)) l)

set_option maxHeartbeats 1800000 in
private theorem plan2_5_7 : Plan 2 5 7 :=
  ⟨by decide,
  half (A:=2) (p:=5) (q:=7) (x:=3) (y:=3) (by decide +kernel) [5,14,35,49,70,98,175,245,250,343,350,686,875,3430,6125,8575,12250,17150,42875] (by decide +kernel),
  half (A:=2) (p:=5) (q:=7) (x:=3) (y:=2) (by decide +kernel) [25,50,98,250,490,875,1225,1750,2450,6125] (by decide +kernel),
  half (A:=2) (p:=5) (q:=7) (x:=3) (y:=4) (by decide +kernel) [5,14,35,70,175,250,350,875,3430,8575,12005,12250,17150,600250] (by decide +kernel),
  half (A:=2) (p:=5) (q:=7) (x:=2) (y:=3) (by decide +kernel) [7,14,50,98,350,686,1225,1715,2450,3430,8575] (by decide +kernel),
  half (A:=2) (p:=5) (q:=7) (x:=4) (y:=3) (by decide +kernel) [1,5,10,14,35,49,70,98,125,245,250,343,490,1715,4375,8750,17150,30625,42875,61250,85750,214375] (by decide +kernel),
  two_choices (A:=2) (p:=5) (q:=7) (x:=2) (y:=4) (by decide +kernel) [5,7,10,25,49,98,350,686,2450,4802,8575,12005,17150,24010,60025] [5,7,10,25,49,98,350,686,1715,2450,4802,120050] 8575 (by decide +kernel),
  two_choices (A:=2) (p:=5) (q:=7) (x:=4) (y:=2) (by decide +kernel) [5,7,25,49,125,250,490,1250,2450,4375,6125,8750,12250,30625] [5,7,25,49,125,490,625,875,2450,4375,6125,8750,12250,30625] 250 (by decide +kernel),
  two_choices (A:=2) (p:=5) (q:=7) (x:=4) (y:=4) (by decide +kernel) [2,5,10,14,35,50,70,125,175,245,250,343,350,625,875,1750,2401,3430,4375,4802,8575,12005,17150,24010,42875,60025,61250,85750,120050,300125,428750,600250,1500625] [2,5,10,14,35,50,70,125,175,245,250,343,350,625,686,875,1715,1750,3430,4375,4802,8575,12005,17150,24010,42875,60025,61250,85750,120050,300125,428750,600250,1500625] 2401 (by decide +kernel),
  Or.inl (two_choices (A:=2) (p:=5) (q:=7) (x:=2) (y:=2) (by decide +kernel) [5,7,10,25,35,49,70,2450] [5,7,10,25,49,70,175,245,350,490,1225] 35 (by decide +kernel))⟩

set_option maxHeartbeats 1800000 in
private theorem plan2_5_11 : Plan 2 5 11 :=
  ⟨by decide,
  half (A:=2) (p:=5) (q:=11) (x:=3) (y:=3) (by decide +kernel) [1,5,110,250,275,550,1210,1375,6050,332750] (by decide +kernel),
  half (A:=2) (p:=5) (q:=11) (x:=3) (y:=2) (by decide +kernel) [5,10,25,50,55,125,242,250,275,550,1210,1375,2750,3025,6050,15125] (by decide +kernel),
  half (A:=2) (p:=5) (q:=11) (x:=3) (y:=4) (by decide +kernel) [1,5,110,121,242,250,275,550,605,1331,1375,2662,6655,14641,29282,30250,33275,73205,146410,166375,332750,366025,732050,1830125] (by decide +kernel),
  half (A:=2) (p:=5) (q:=11) (x:=2) (y:=3) (by decide +kernel) [1,5,10,11,25,110,121,275,1210,1331,2662,3025,6050,6655,13310,33275] (by decide +kernel),
  half (A:=2) (p:=5) (q:=11) (x:=4) (y:=3) (by decide +kernel) [22,25,50,121,242,250,275,625,1250,1331,1375,2750,3025,6875,13310,13750,15125,30250,66550,75625,151250,166375,332750,831875] (by decide +kernel),
  two_choices (A:=2) (p:=5) (q:=11) (x:=2) (y:=4) (by decide +kernel) [11,22,25,55,110,121,275,1210,1331,3025,13310,14641,29282,33275,66550,73205,146410,366025] [11,22,25,55,110,121,242,275,605,2662,6050,6655,732050] 1210 (by decide +kernel),
  two_choices (A:=2) (p:=5) (q:=11) (x:=4) (y:=2) (by decide +kernel) [2,5,22,50,121,125,1210,3025,151250] [2,5,22,121,125,250,625,1210,2750,3025,6050,6875,13750,15125,30250,75625] 50 (by decide +kernel),
  two_choices (A:=2) (p:=5) (q:=11) (x:=4) (y:=4) (by decide +kernel) [10,22,55,110,275,550,605,1210,1250,1331,1375,2750,3025,6050,6655,6875,13310,15125,30250,66550,75625,332750,18301250] [10,22,55,110,275,550,605,1210,1250,1375,2750,3025,6050,6655,6875,14641,15125,30250,66550,75625,332750,18301250] 1331 (by decide +kernel),
  Or.inl (two_choices (A:=2) (p:=5) (q:=11) (x:=2) (y:=2) (by decide +kernel) [25,110,6050] [22,25,110,121,242,275,550,605,1210,3025] 6050 (by decide +kernel))⟩

set_option maxHeartbeats 1800000 in
private theorem plan2_5_13 : Plan 2 5 13 :=
  ⟨by decide,
  half (A:=2) (p:=5) (q:=13) (x:=3) (y:=3) (by decide +kernel) [10,13,26,65,250,845,1690,2197,3250,4394,8450,10985,21125,21970,42250,54925,109850,274625] (by decide +kernel),
  half (A:=2) (p:=5) (q:=13) (x:=3) (y:=2) (by decide +kernel) [1,10,13,25,250,325,338,650,845,1625,1690,3250,4225,8450,21125] (by decide +kernel),
  half (A:=2) (p:=5) (q:=13) (x:=3) (y:=4) (by decide +kernel) [10,13,26,65,169,250,338,845,3250,10985,21970,28561,42250,57122,109850,142805,274625,285610,549250,714025,1428050,3570125] (by decide +kernel),
  half (A:=2) (p:=5) (q:=13) (x:=2) (y:=3) (by decide +kernel) [5,10,25,130,169,650,845,1690,2197,4225,4394,8450,10985,21970,54925] (by decide +kernel),
  half (A:=2) (p:=5) (q:=13) (x:=4) (y:=3) (by decide +kernel) [1,5,25,625,1250,1625,4394,16250,21125,21970,42250,54925,105625,109850,211250,274625,549250,1373125] (by decide +kernel),
  two_choices (A:=2) (p:=5) (q:=13) (x:=2) (y:=4) (by decide +kernel) [10,26,50,169,338,650,845,4225,4394,1428050] [10,26,50,169,338,650,845,2197,4225,4394,10985,21970,28561,54925,57122,109850,142805,285610,714025] 1428050 (by decide +kernel),
  two_choices (A:=2) (p:=5) (q:=13) (x:=4) (y:=2) (by decide +kernel) [2,10,13,25,26,65,130,169,250,325,625,650,845,211250] [2,10,13,25,26,50,65,130,169,250,625,845,1250,1625,3250,4225,8125,8450,16250,21125,42250,105625] 325 (by decide +kernel),
  two_choices (A:=2) (p:=5) (q:=13) (x:=4) (y:=4) (by decide +kernel) [169,845,1250,16250,21970,28561,57122,109850,142805,211250,285610,549250,714025,1373125,1428050,2746250,3570125,7140250,17850625] [169,845,1250,2197,16250,21970,28561,54925,109850,142805,211250,285610,549250,714025,1373125,1428050,2746250,3570125,7140250,17850625] 57122 (by decide +kernel),
  Or.inl (two_choices (A:=2) (p:=5) (q:=13) (x:=2) (y:=2) (by decide +kernel) [10,13,50,65,130,169,325,338,650,845,1690,4225] [10,50,8450] 13 (by decide +kernel))⟩

set_option maxHeartbeats 1800000 in
private theorem plan4_11_13 : Plan 4 11 13 :=
  ⟨by decide,
  half (A:=4) (p:=11) (q:=13) (x:=3) (y:=3) (by decide +kernel) [1,11,13,22,26,52,143,286,338,572,676,1573,1859,2197,3146,5324,6292,7436,17303,20449,34606,40898,48334,81796,224939,11696828] (by decide +kernel),
  half (A:=4) (p:=11) (q:=13) (x:=3) (y:=2) (by decide +kernel) [1,2,22,44,143,242,286,484,572,676,1859,3146,3718,6292,20449,899756] (by decide +kernel),
  half (A:=4) (p:=11) (q:=13) (x:=3) (y:=4) (by decide +kernel) [1,11,13,22,26,52,143,286,572,1573,1859,3146,3718,5324,6292,7436,17303,20449,24167,34606,40898,48334,81796,96668,224939,265837,449878,531674,628342,1063348,2924207,152058764] (by decide +kernel),
  half (A:=4) (p:=11) (q:=13) (x:=2) (y:=3) (by decide +kernel) [1,26,52,484,676,2197,6292,8788,24167,40898,48334,81796,96668,265837,531674] (by decide +kernel),
  half (A:=4) (p:=11) (q:=13) (x:=4) (y:=3) (by decide +kernel) [1,2,13,22,26,52,169,338,676,1331,2197,3146,4394,6292,14641,17303,20449,40898,58564,69212,81796,96668,265837,449878,531674,899756,2924207,128665108] (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=13) (x:=2) (y:=4) (by decide +kernel) [11,13,22,26,44,121,242,338,676,6292,8788,28561,81796,114244,314171,531674,628342,1063348,1256684,3455881,6911762] [11,13,22,26,44,121,242,338,676,4394,6292,8788,24167,81796,114244,314171,531674,628342,1063348,1256684,3455881,6911762] 28561 (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=13) (x:=4) (y:=2) (by decide +kernel) [11,13,22,121,169,242,338,484,1573,2662,3146,5324,6292,7436,20449,34606,40898,69212,224939,9897316] [11,13,22,121,169,242,338,484,1331,1573,2662,3146,5324,6292,7436,14641,17303,20449,29282,40898,58564,190333,380666,449878,761332,899756,2474329,4948658] 34606 (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=13) (x:=4) (y:=4) (by decide +kernel) [22,26,44,4394,8788,24167,28561,48334,57122,58564,114244,314171,628342,761332,1256684,3455881,9897316,13823524,38014691,64332554,76029382,128665108,152058764,418161601,836323202] [22,26,44,2197,24167,48334,58564,96668,114244,314171,628342,761332,1256684,3455881,9897316,13823524,38014691,64332554,76029382,128665108,152058764,418161601,836323202] 4394 (by decide +kernel),
  Or.inl (two_choices (A:=4) (p:=11) (q:=13) (x:=2) (y:=2) (by decide +kernel) [11,13,22,26,44,121,143,242,286,338,572,1573,81796] [11,13,22,44,121,169,242,286,338,572,1573,81796] 26 (by decide +kernel))⟩

set_option maxHeartbeats 1800000 in
private theorem plan4_11_17 : Plan 4 11 17 :=
  ⟨by decide,
  half (A:=4) (p:=11) (q:=17) (x:=3) (y:=3) (by decide +kernel) [1,2,11,17,22,44,68,121,187,242,484,1156,1331,2662,3179,9826,12716,19652,54043,90508,108086,139876,216172,594473,769318,1188946,1538636,2377892,6539203,13078406] (by decide +kernel),
  half (A:=4) (p:=11) (q:=17) (x:=3) (y:=2) (by decide +kernel) [1,44,187,374,748,1156,2057,2662,3179,4114,5324,6358,8228,1538636] (by decide +kernel),
  half (A:=4) (p:=11) (q:=17) (x:=3) (y:=4) (by decide +kernel) [1,2,11,17,22,44,68,121,187,242,484,578,1331,2662,4913,6358,9826,12716,34969,69938,83521,90508,108086,139876,384659,594473,769318,1188946,6539203,444665804] (by decide +kernel),
  half (A:=4) (p:=11) (q:=17) (x:=2) (y:=3) (by decide +kernel) [11,22,44,121,242,289,578,1156,6358,8228,34969,2377892] (by decide +kernel),
  half (A:=4) (p:=11) (q:=17) (x:=4) (y:=3) (by decide +kernel) [1,2,11,17,22,34,68,121,187,242,289,578,1156,1331,2057,2662,4913,5324,9826,14641,22627,29282,45254,90508,216172,384659,769318,995588,1538636,2377892,287724932] (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=17) (x:=2) (y:=4) (by decide +kernel) [11,22,68,289,484,578,1156,3179,6358,8228,12716,34969,54043,69938,83521,167042,216172,334084,918731,1188946,1837462,2377892,3674924,10106041,20212082] [11,22,68,289,484,578,1156,3179,4913,6358,8228,9826,12716,34969,54043,69938,83521,594473,40424164] 167042 (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=17) (x:=4) (y:=2) (by decide +kernel) [2,11,17,68,289,578,1331,2662,5324,12716,22627,45254,58564,90508,139876,16924996] [2,11,17,68,289,578,2662,5324,12716,14641,139876,248897,384659,497794,769318,995588,1538636,4231249,8462498] 1331 (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=17) (x:=4) (y:=4) (by decide +kernel) [4,11,17,22,121,242,484,1331,2662,3179,4913,5324,14641,19652,29282,54043,83521,108086,167042,334084,594473,918731,995588,1188946,1837462,3674924,10106041,16924996,20212082,26156812,40424164,111166451,143862466,222332902,287724932,444665804,1222830961,2445661922] [4,11,17,22,121,242,484,1331,2662,3179,5324,14641,29282,54043,167042,216172,334084,594473,918731,995588,1188946,1837462,3674924,10106041,16924996,20212082,26156812,40424164,111166451,143862466,222332902,287724932,444665804,1222830961,2445661922] 4913 (by decide +kernel),
  Or.inl (two_choices (A:=4) (p:=11) (q:=17) (x:=2) (y:=2) (by decide +kernel) [11,17,22,34,68,289,484,578,748,1156,3179,4114,6358,8228,12716,34969,69938] [11,17,22,68,374,484,2057,139876] 34 (by decide +kernel))⟩

set_option maxHeartbeats 1800000 in
private theorem plan4_11_19 : Plan 4 11 19 :=
  ⟨by decide,
  half (A:=4) (p:=11) (q:=19) (x:=3) (y:=3) (by decide +kernel) [1,11,38,44,121,242,484,1331,1444,2662,3971,6859,7942,13718,15884,27436,43681,75449,87362,101156,150898,174724,301796,829939,960982,1659878,1921964,3319756,9129329,18258658] (by decide +kernel),
  half (A:=4) (p:=11) (q:=19) (x:=3) (y:=2) (by decide +kernel) [2,11,19,22,38,44,76,209,361,418,484,722,836,1331,3971,4598,7942,9196,1921964] (by decide +kernel),
  half (A:=4) (p:=11) (q:=19) (x:=3) (y:=4) (by decide +kernel) [1,11,38,44,121,242,361,484,722,1331,1444,2662,3971,6859,7942,13718,15884,43681,87362,101156,174724,480491,960982,9129329,693829004] (by decide +kernel),
  half (A:=4) (p:=11) (q:=19) (x:=2) (y:=3) (by decide +kernel) [11,19,38,44,121,242,361,722,1444,6859,9196,27436,43681,75449,87362,150898,174724,301796,829939,1659878] (by decide +kernel),
  half (A:=4) (p:=11) (q:=19) (x:=4) (y:=3) (by decide +kernel) [2,19,22,38,44,76,209,361,418,484,722,836,1444,2662,3971,6859,7942,13718,14641,15884,25289,29282,50578,58564,75449,150898,480491,556358,1112716,3319756,5285401,9129329,10570802,18258658,21141604,36517316,100422619,200845238] (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=19) (x:=2) (y:=4) (by decide +kernel) [2,44,121,209,242,418,722,836,2299,4598,6859,13718,27436,130321,174724,521284,829939,1433531,1659878,2867062,3319756,5734124,15768841,31537682] [2,44,121,209,242,418,722,836,2299,4598,27436,150898,174724,521284,829939,1433531,1659878,2867062,3319756,5734124,15768841,31537682] 6859 (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=19) (x:=4) (y:=2) (by decide +kernel) [11,22,209,242,418,484,836,1444,2299,3971,4598,5324,7942,9196,14641,43681,50578,87362,101156,21141604] [11,22,209,242,418,484,836,1331,1444,2299,3971,4598,7942,9196,14641,25289,29282,43681,87362,101156,21141604] 5324 (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=19) (x:=4) (y:=4) (by decide +kernel) [11,22,44,121,242,484,1331,1444,2662,3971,5324,6859,7942,13718,14641,15884,27436,29282,43681,75449,87362,130321,150898,174724,301796,480491,960982,1112716,1921964,5285401,10570802,100422619,7632119044] [11,22,44,121,242,484,1331,1444,2662,3971,5324,7942,13718,14641,15884,29282,43681,87362,130321,174724,260642,301796,480491,960982,1112716,1921964,5285401,10570802,100422619,7632119044] 6859 (by decide +kernel),
  Or.inl (two_choices (A:=4) (p:=11) (q:=19) (x:=2) (y:=2) (by decide +kernel) [2,38,44,121,209,242,418,722,836,174724] [2,44,121,209,242,361,1444,2299,3971,4598,7942,9196,15884,43681,87362] 38 (by decide +kernel))⟩

set_option maxHeartbeats 1800000 in
private theorem plan4_11_23 : Plan 4 11 23 :=
  ⟨by decide,
  half (A:=4) (p:=11) (q:=23) (x:=3) (y:=3) (by decide +kernel) [11,22,23,44,92,121,242,253,484,1058,1331,2662,5819,11638,12167,24334,48668,64009,122452,128018,133837,267674,535348,704099,1408198,1472207,2816396,2944414,5888828,16194277,32388554] (by decide +kernel),
  half (A:=4) (p:=11) (q:=23) (x:=3) (y:=2) (by decide +kernel) [1,242,2116,2662,2783,5324,5566,5819,11132,23276,30613,61226,64009,122452,128018,256036,704099,1408198] (by decide +kernel),
  half (A:=4) (p:=11) (q:=23) (x:=3) (y:=4) (by decide +kernel) [11,22,23,44,92,121,242,253,484,1058,1331,2662,11638,12167,23276,48668,64009,122452,128018,256036,535348,704099,1408198,5888828,1489873484] (by decide +kernel),
  half (A:=4) (p:=11) (q:=23) (x:=2) (y:=3) (by decide +kernel) [2,22,44,92,121,242,253,506,529,1012,2783,5566,12167,23276,24334,48668,64009,128018,133837,256036,267674,535348,1472207,2944414] (by decide +kernel),
  half (A:=4) (p:=11) (q:=23) (x:=4) (y:=3) (by decide +kernel) [11,22,44,92,121,242,253,506,529,1012,1058,2116,2662,5819,11638,12167,23276,24334,29282,58564,122452,133837,267674,673486,704099,1346972,1408198,1472207,2816396,5888828,7745089,15490178,16194277,30980356,32388554,64777108,178137047,356274094] (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=23) (x:=2) (y:=4) (by decide +kernel) [2,11,44,92,121,242,506,1012,2116,2783,5566,5819,11638,12167,23276,64009,128018,279841,535348,559682,1119364,1472207,2944414,3078251,5888828,6156502,12313004,33860761,67721522] [2,11,44,92,121,242,506,1012,2116,2783,5566,5819,11638,12167,23276,24334,48668,64009,128018,133837,279841,135443044] 535348 (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=23) (x:=4) (y:=2) (by decide +kernel) [2,11,22,46,92,242,253,506,529,1012,1058,1331,5324,5819,11638,29282,30613,58564,61226,64009,122452,256036,336743,673486,704099,1346972,1408198,2816396,7745089,15490178] [2,11,22,46,92,121,253,506,529,1012,1058,1331,2662,2783,5819,11638,29282,30613,58564,61226,64009,122452,256036,336743,673486,704099,1346972,1408198,2816396,7745089,15490178] 242 (by decide +kernel),
  two_choices (A:=4) (p:=11) (q:=23) (x:=4) (y:=4) (by decide +kernel) [2,4,23,44,92,121,242,484,529,1058,1331,2116,2662,5324,11638,14641,23276,29282,64009,128018,133837,256036,704099,1346972,1408198,1472207,2816396,5888828,7745089,15490178,64777108,16388608324] [2,4,23,44,92,121,242,484,529,1058,1331,2116,2662,5324,11638,12167,14641,23276,24334,29282,48668,64009,128018,133837,256036,267674,704099,1119364,1346972,1408198,2816396,5888828,7745089,15490178,64777108,16388608324] 1472207 (by decide +kernel),
  Or.inl (two_choices (A:=4) (p:=11) (q:=23) (x:=2) (y:=2) (by decide +kernel) [2,11,44,46,121,242,529,1012,1058,2116,2783,5566,5819,11132,11638,23276,64009,128018] [2,11,23,44,46,121,242,506,1012,1058,2116,2783,5566,5819,11132,11638,23276,64009,128018] 529 (by decide +kernel))⟩

set_option maxHeartbeats 1800000 in
private theorem plan4_13_17 : Plan 4 13 17 :=
  ⟨by decide,
  half (A:=4) (p:=13) (q:=17) (x:=3) (y:=3) (by decide +kernel) [1,17,68,221,884,1156,2873,5746,7514,8788,9826,11492,37349,48841,74698,97682,43175444] (by decide +kernel),
  half (A:=4) (p:=13) (q:=17) (x:=3) (y:=2) (by decide +kernel) [1,2,13,26,338,1156,2197,4394,5746,8788,11492,15028,37349,48841,74698,97682,149396,195364,634933,1269866] (by decide +kernel),
  half (A:=4) (p:=13) (q:=17) (x:=3) (y:=4) (by decide +kernel) [1,17,68,221,578,884,2873,4913,5746,7514,8788,9826,11492,37349,63869,74698,83521,255476,334084,1085773,2171546,2539732,3321188,4343092,10793861,14115049,21587722,28230098,43175444,56460196,183495637,366991274] (by decide +kernel),
  half (A:=4) (p:=13) (q:=17) (x:=2) (y:=3) (by decide +kernel) [13,17,26,52,169,289,338,578,1156,4913,9826,11492,15028,19652,48841,63869,97682,127738,195364,255476,830297,1660594] (by decide +kernel),
  half (A:=4) (p:=13) (q:=17) (x:=4) (y:=3) (by decide +kernel) [2,34,68,289,338,578,1156,4394,4913,8788,9826,28561,37349,114244,255476,485537,971074,1269866,1942148,2539732,3321188,8254129,10793861,16508258,21587722,33016516,43175444,140320193,280640386] (by decide +kernel),
  two_choices (A:=4) (p:=13) (q:=17) (x:=2) (y:=4) (by decide +kernel) [2,4,26,34,68,169,221,289,338,442,884,2873,4913,5746,9826,19652,83521,167042,195364,255476,334084,830297,1085773,1660594,2171546,3321188,4343092,14115049,28230098] [2,4,26,34,68,169,221,289,338,442,884,2873,4913,5746,19652,63869,83521,195364,56460196] 9826 (by decide +kernel),
  two_choices (A:=4) (p:=13) (q:=17) (x:=4) (y:=2) (by decide +kernel) [2,13,26,34,68,289,338,442,578,676,884,2197,2873,3757,5746,7514,8788,11492,37349,48841,97682,33016516] [2,13,26,34,68,169,289,442,578,676,884,2197,3757,4394,7514,28561,57122,74698,114244,149396,195364,485537,634933,971074,1269866,1942148,2539732,8254129,16508258] 338 (by decide +kernel),
  two_choices (A:=4) (p:=13) (q:=17) (x:=4) (y:=4) (by decide +kernel) [34,68,221,442,578,884,1156,2873,4913,5746,9826,11492,37349,63869,74698,83521,114244,149396,167042,255476,334084,485537,971074,1085773,1660594,2171546,4343092,14115049,28230098,33016516,43175444,56460196,140320193,183495637,280640386,366991274,561280772,733982548,2385443281,4770886562] [34,68,221,442,578,884,1156,2873,4913,5746,9826,11492,19652,37349,74698,114244,127738,149396,167042,255476,334084,485537,971074,1085773,1660594,2171546,4343092,14115049,28230098,33016516,43175444,56460196,140320193,183495637,280640386,366991274,561280772,733982548,2385443281,4770886562] 63869 (by decide +kernel),
  Or.inl (two_choices (A:=4) (p:=13) (q:=17) (x:=2) (y:=2) (by decide +kernel) [2,4,26,68,169,221,338,442,195364] [2,4,26,34,169,221,289,338,578,884,1156,2873,3757,5746,7514,11492,15028,48841,97682] 68 (by decide +kernel))⟩

set_option maxHeartbeats 1800000 in
private theorem plan4_13_19 : Plan 4 13 19 :=
  ⟨by decide,
  half (A:=4) (p:=13) (q:=19) (x:=3) (y:=3) (by decide +kernel) [1,2,19,26,38,52,76,169,338,361,494,676,988,2197,3211,4394,6422,12844,60276892] (by decide +kernel),
  half (A:=4) (p:=13) (q:=19) (x:=3) (y:=2) (by decide +kernel) [52,169,247,338,494,676,988,1444,2197,3211,4394,4693,6422,8788,9386,12844,18772,41743,61009,83486,122018,166972,244036,793117,1586234] (by decide +kernel),
  half (A:=4) (p:=13) (q:=19) (x:=3) (y:=4) (by decide +kernel) [1,2,26,52,76,169,338,676,722,2197,4394,4693,13718,27436,89167,130321,166972,178334,260642,356668,521284,793117,1159171,1586234,1694173,2318342,3172468,3388346,4636684,6776692,15069223,22024249,30138446,44048498,60276892,88096996,286315237,572630474] (by decide +kernel),
  half (A:=4) (p:=13) (q:=19) (x:=2) (y:=3) (by decide +kernel) [1,2,26,169,338,4636684] (by decide +kernel),
  half (A:=4) (p:=13) (q:=19) (x:=4) (y:=3) (by decide +kernel) [1,2,38,52,76,169,247,361,494,722,988,1444,2197,4693,6422,6859,8788,9386,12844,13718,18772,28561,61009,89167,178334,783599596] (by decide +kernel),
  two_choices (A:=4) (p:=13) (q:=19) (x:=2) (y:=4) (by decide +kernel) [2,4,19,38,52,76,169,338,494,3211,6422,88096996] [2,4,19,52,169,247,338,361,3211,6422,88096996] 38 (by decide +kernel),
  two_choices (A:=4) (p:=13) (q:=19) (x:=4) (y:=2) (by decide +kernel) [19,26,52,76,247,361,494,676,722,988,4693,9386,41242084] [19,26,52,76,169,247,338,361,722,2197,3211,4394,6422,8788,12844,18772,28561,41743,57122,61009,83486,114244,122018,166972,244036,542659,793117,1085318,1586234,2170636,3172468,10310521,20621042] 494 (by decide +kernel),
  two_choices (A:=4) (p:=13) (q:=19) (x:=4) (y:=4) (by decide +kernel) [2,4,13,19,26,38,76,169,338,361,494,676,988,1444,2197,3211,4394,6422,8788,9386,12844,18772,27436,28561,41743,57122,61009,83486,122018,130321,166972,244036,356668,542659,793117,1085318,1586234,3172468,14888392324] [2,4,13,19,26,38,76,169,338,361,494,676,988,1444,2197,3211,4394,6422,6859,8788,9386,12844,18772,27436,28561,41743,57122,61009,83486,89167,122018,130321,166972,244036,260642,542659,793117,1085318,1586234,3172468,14888392324] 356668 (by decide +kernel),
  Or.inr ⟨two_choices (A:=4) (p:=13) (q:=19) (x:=2) (y:=6) (by decide +kernel) [2,4,19,38,52,169,247,338,12844,13718,89167,130321,244036,260642,356668,521284,1694173,2476099,3388346,4636684,4952198,6776692,9904396,22024249,32189287,44048498,47045881,64378574,88096996,94091762,128757148,188183524,418460731,611596453,836921462,1223192906,1673842924,2446385812,7950753889,15901507778] [2,4,19,38,52,169,247,338,6859,12844,178334,244036,1159171,2318342,31803015556] 13718 (by decide +kernel),
    two_choices (A:=4) (p:=13) (q:=19) (x:=6) (y:=2) (by decide +kernel) [19,26,52,76,169,247,338,361,494,722,988,2197,4693,8788,9386,28561,57122,244036,371293,542659,742586,1085318,1485172,2170636,3172468,4826809,7054567,9653618,10310521,14109134,19307236,20621042,28218268,41242084,91709371,134036773,183418742,268073546,366837484,536147092,1742478049,3484956098] [19,26,52,76,169,247,338,361,494,722,988,2197,4693,8788,9386,83486,114244,166972,244036,793117,1586234,6969912196] 28561 (by decide +kernel),
    shortfall (A:=4) (p:=13) (q:=19) (x:=2) (y:=2) (by decide) (by decide +kernel)⟩⟩

private theorem plans {k p q : ℕ} (hk : 0 < k) (le : k ≤ 2) (hp : p.Prime)
    (hq : q.Prime) (low : 2*2^k < p) (pq : p < q) (high : p < 2*2^k*2)
    (upper : (p-2*2^k)*q < 2*2^k*(p-1)) : Plan (2^k) p q := by
  interval_cases k
  · have h : p=5 ∨ p=7 := by interval_cases p <;> revert hp <;> decide
    rcases h with rfl|rfl
    · have up : q < 16 := by norm_num at upper;omega
      have e : q=7 ∨ q=11 ∨ q=13 := by interval_cases q <;> revert hq <;> decide
      rcases e with rfl|rfl|rfl
      · exact plan2_5_7
      · exact plan2_5_11
      · exact plan2_5_13
    · norm_num at upper
      omega
  · have h : p=11 ∨ p=13 := by interval_cases p <;> revert hp <;> decide
    rcases h with rfl|rfl
    · have up : q ≤ 26 := by norm_num at upper;omega
      have e : q=13 ∨ q=17 ∨ q=19 ∨ q=23 := by interval_cases q <;> revert hq <;> decide
      rcases e with rfl|rfl|rfl|rfl
      · exact plan4_11_13
      · exact plan4_11_17
      · exact plan4_11_19
      · exact plan4_11_23
    · have up : q ≤ 19 := by norm_num at upper;omega
      have e : q=17 ∨ q=19 := by interval_cases q <;> revert hq <;> decide
      rcases e with rfl|rfl
      · exact plan4_13_17
      · exact plan4_13_19

theorem nine_families : ∀ k p q i l : ℕ, 0 < k → k ≤ 2 → p.Prime → q.Prime →
    2*2^k < p → p < q → p < 2*2^k*2 → (p-2*2^k)*q < 2*2^k*(p-1) →
    a (2^k*(p^(i+i+2)*q^(l+l+2))) ≠ 1 := by
  intro k p q i l hk le hp hq low pq high upper
  exact fill (plans hk le hp hq low pq high upper) i l

end A379505.Bands

theorem OMA.solution : OMA.R_oeis_a379505_R1_H1_R2_H3_R1.H2 := A379505.Bands.nine_families
