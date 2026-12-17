import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Max

/-! Remove binary prime factors by descending size, then separate the two remaining uniform bounds. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1 (below_min unique_supply)

private theorem prod_two_mod_three (xs : List ℕ) (phase : xs.prod % 3 = 2) :
    ∃ p ∈ xs, p % 3 = 2 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hx : x % 3 = 2
    · exact ⟨x, List.mem_cons_self, hx⟩
    have tail : xs.prod % 3 = 2 := by
      rw [List.prod_cons, Nat.mul_mod] at phase
      by_contra h
      have hx' : x % 3 = 0 ∨ x % 3 = 1 := by omega
      have ht : xs.prod % 3 = 0 ∨ xs.prod % 3 = 1 := by omega
      rcases hx' with h1 | h1 <;> rcases ht with h2 | h2 <;> simp [h1, h2] at phase
    obtain ⟨p, mem, hp⟩ := ih tail
    exact ⟨p, List.mem_cons_of_mem _ mem, hp⟩

private theorem prime_two_mod_three {c : ℕ} (phase : c % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ c ∧ p % 3 = 2 := by
  have nonzero : c ≠ 0 := by omega
  obtain ⟨p, mem, residue⟩ := prod_two_mod_three c.primeFactorsList
    (by rwa [Nat.prod_primeFactorsList nonzero])
  exact ⟨p, Nat.prime_of_mem_primeFactorsList mem, Nat.dvd_of_mem_primeFactorsList mem, residue⟩

private theorem half_order {p x e : ℕ} (pp : p.Prime) (big : 2<p) (hit : p∣x^e+1) :
    ∃ b m, 0<b ∧ Odd m ∧ e=b*m ∧ 2*b∣p-1 ∧ p∣x^b+1 ∧ b=orderOf ((x:ZMod p)^2) := by
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : Fact (2<p) := ⟨big⟩
  let y : ZMod p := x
  let b := orderOf (y^2)
  have eqz := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at eqz
  have neg : y^e= -1 := eq_neg_of_add_eq_zero_left eqz
  have en : e≠0 := by intro hz; rw [hz,pow_zero] at neg; exact ZMod.neg_one_ne_one neg.symm
  have yn : y≠0 := by intro hz; rw [hz,zero_pow en] at neg; simp at neg
  have be : b∣e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [←pow_mul,Nat.mul_comm,pow_mul,neg]; norm_num
  have bp : 0<b := Nat.pos_of_dvd_of_pos be (Nat.pos_of_ne_zero en)
  obtain ⟨m,em⟩ := be
  have square : (y^b)^2=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_orderOf_eq_one _
  have minus : y^b= -1 := by
    rcases sq_eq_one_iff.mp square with pos|minus
    · have one : y^e=1 := by rw [em,pow_mul,pos,one_pow]
      exact (ZMod.neg_one_ne_one (neg.symm.trans one)).elim
    · exact minus
  have om : Odd m := by
    by_contra no
    have even := Nat.not_odd_iff_even.mp no
    rw [em,pow_mul,minus,even.neg_one_pow] at neg
    exact ZMod.neg_one_ne_one neg.symm
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have double : 2*((p-1)/2)=p-1 := by omega
  have short : b∣(p-1)/2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [←pow_mul,double]
    exact ZMod.pow_card_sub_one_eq_one yn
  have div : p∣x^b+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change y^b+1=0
    rw [minus]; ring
  exact ⟨b,m,bp,om,em,double ▸ Nat.mul_dvd_mul_left 2 short,div,rfl⟩

private theorem odd_quotient {Y z : ℕ} (oy : Odd Y) (oz : Odd z) :
    ∃ H, Odd H ∧ Y^z+1=(Y+1)*H := by
  obtain ⟨v,rfl⟩ := oz
  obtain ⟨b,hb⟩ := oy
  induction v with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ v ih =>
    obtain ⟨H,⟨w,hw⟩,eq⟩ := ih
    refine ⟨H+Y^(2*v+1)*(2*b),⟨w+Y^(2*v+1)*b,by rw [hw]; ring⟩,?_⟩
    rw [show 2*(v+1)+1=(2*v+1)+2 by omega,pow_add]
    calc
      Y^(2*v+1)*Y^2+1 = (Y^(2*v+1)+1)+(Y+1)*(Y^(2*v+1)*(2*b)) := by rw [hb]; ring
      _ = _ := by rw [eq]; ring

private theorem factor_lte {p Y z H : ℕ} (pp : p.Prime) (op : Odd p) (oz : Odd z)
    (hit : p∣Y+1) (eq : Y^z+1=(Y+1)*H) : H.factorization p=z.factorization p := by
  let _ : Fact p.Prime := ⟨pp⟩
  have pos : H≠0 := by rintro rfl; simp at eq
  have cop : ¬p∣Y := fun dv => pp.not_dvd_one ((Nat.dvd_add_iff_right dv).mpr hit)
  have lte := padicValNat.pow_add_pow (x:=Y) (y:=1) op hit cop oz
  simp only [one_pow,←Nat.factorization_def _ pp] at lte
  rw [eq,Nat.factorization_mul (Nat.succ_ne_zero _) pos,Finsupp.add_apply] at lte
  exact Nat.add_left_cancel lte

private theorem layer_prime_any {Y z : ℕ} (zp : z.Prime) (oz : Odd z) (yz : z∣Y+1)
    (yt : Y%3=1) (zt : z%3=2) :
    ∃ p, p.Prime ∧ p%3=2 ∧ 2*z<p ∧ p∣Y^z+1 ∧ ¬p∣Y+1 ∧ orderOf ((Y:ZMod p)^2)=z := by
  have quotient : ∃ H, Odd H ∧ Y^z+1=(Y+1)*H := by
    by_cases oy : Odd Y
    · exact odd_quotient oy oz
    obtain ⟨H,eq⟩ := (show Y+1∣Y^z+1 by simpa only [one_pow] using oz.nat_add_dvd_pow_add_pow Y 1)
    have ey := Nat.not_odd_iff_even.mp oy
    have en := ey.pow_of_ne_zero zp.ne_zero
    have odd : Odd (Y^z+1) := by simpa using en.add_odd (by decide : Odd (1:ℕ))
    exact ⟨H,odd.of_dvd_nat (eq ▸ dvd_mul_left H (Y+1)),eq⟩
  obtain ⟨H,oh,eq⟩ := quotient
  have mult := factor_lte zp oz oz yz eq
  rw [zp.factorization_self] at mult
  have hz : H≠0 := (Odd.pos oh).ne'
  have zd : z∣H := by
    have this : z^1∣H := (zp.pow_dvd_iff_le_factorization hz).mpr (by omega)
    simpa using this
  obtain ⟨V,ve⟩ := zd
  have vn : V≠0 := by rintro rfl; simp_all
  have nv : ¬z∣V := by
    intro div
    have pos := zp.factorization_pos_of_dvd vn div
    rw [ve,Nat.factorization_mul zp.ne_zero vn,Finsupp.add_apply,zp.factorization_self] at mult
    omega
  have phase : V%3=2 := by
    have A : Y^z%3=1 := by rw [Nat.pow_mod,yt,one_pow]; decide
    have h := congrArg (fun a : ℕ => a%3) eq
    change (Y^z+1)%3=((Y+1)*H)%3 at h
    rw [Nat.add_mod,A,Nat.mul_mod,Nat.add_mod Y,yt,ve,Nat.mul_mod z,zt] at h
    have cases : V%3=0 ∨ V%3=1 ∨ V%3=2 := by omega
    rcases cases with zero|one|two
    · norm_num [zero] at h
    · norm_num [one] at h
    · exact two
  obtain ⟨p,pp,dv,pt⟩ := prime_two_mod_three phase
  have ph : p∣H := ve ▸ dvd_mul_of_dvd_right dv z
  have big : 2<p := by
    have := pp.two_le
    by_contra! no
    exact (Nat.not_even_iff_odd.mpr oh) (even_iff_two_dvd.mpr ((show p=2 by omega) ▸ ph))
  have hit : p∣Y^z+1 := eq ▸ dvd_mul_of_dvd_right ph (Y+1)
  have notbase : ¬p∣Y+1 := by
    intro atY
    have pm := factor_lte pp (pp.odd_of_ne_two (by omega)) oz atY eq
    have hp := pp.factorization_pos_of_dvd hz ph
    have pz : p∣z := by
      by_contra no
      rw [Nat.factorization_eq_zero_of_not_dvd no] at pm
      omega
    exact nv (((Nat.prime_dvd_prime_iff_eq pp zp).mp pz) ▸ dv)
  obtain ⟨b,m,_,_,em,per,seed,ord⟩ := half_order pp big hit
  rcases (Nat.dvd_prime zp).mp (show b∣z from ⟨m,em⟩) with one|all
  · rw [one,pow_one] at seed
    exact (notbase seed).elim
  · rw [all] at per
    have lb := Nat.le_of_dvd (show 0<p-1 by omega) per
    exact ⟨p,pp,pt,by omega,hit,notbase,ord.symm.trans all⟩

private theorem layer_order {X z p i : ℕ} (zp : z.Prime) (oz : Odd z) (pp : p.Prime) (big : 2<p)
    (hit : p∣X^(z^(i+1))+1) (prev : ¬p∣X^(z^i)+1) :
    orderOf ((X:ZMod p)^2)=z^(i+1) ∧ 2*z^(i+1)∣p-1 := by
  obtain ⟨b,m,_,_,em,per,seed,ord⟩ := half_order pp big hit
  obtain ⟨k,le,ek⟩ := (Nat.dvd_prime_pow zp).mp (show b∣z^(i+1) from ⟨m,em⟩)
  have top : k=i+1 := by
    by_contra no
    obtain ⟨j,ij⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
    apply prev
    rw [ij,pow_add,pow_mul,←ek]
    exact seed.trans (by simpa only [one_pow] using (oz.pow (n:=j)).nat_add_dvd_pow_add_pow (X^b) 1)
  rw [top] at ek
  exact ⟨ord.symm.trans ek,ek ▸ per⟩

private theorem lift_dvd (X : ℕ) {p i j : ℕ} (op : Odd p) (ij : i≤j) :
    X^(p^i)+1∣X^(p^j)+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
  rw [pow_add,pow_mul]
  simpa only [one_pow] using (op.pow (n:=k)).nat_add_dvd_pow_add_pow (X^(p^i)) 1

private theorem binary_lift_orders {a p : ℕ} (even : Even a) (pp : p.Prime)
    (big : 2<p) (pt : p%3=2) (hit : p∣2^a+1) :
    ∃ f : Fin (a.factorization p) → ℕ, Function.Injective f ∧
      ∀ i, (f i).Prime ∧ f i%3=2 ∧ 2*p^(i.val+1)∣f i-1 ∧ 2*p<f i ∧ f i∣2^a+1 ∧ p^(i.val+1)∣orderOf (4:ZMod (f i)) := by
  let e := a.factorization p
  let b := ordCompl[p] a
  let X := 2^b
  let _ : Fact p.Prime := ⟨pp⟩
  have op := pp.odd_of_ne_two (by omega)
  have eq : p^e*b=a := Nat.ordProj_mul_ordCompl_eq_self _ _
  have ex : a=b*p^e := by rw [Nat.mul_comm]; exact eq.symm
  have be : Even b := by
    have dv := even_iff_two_dvd.mp even
    rw [ex] at dv
    exact even_iff_two_dvd.mpr ((Nat.prime_two.dvd_mul.mp dv).resolve_right
      (fun v => (Nat.not_even_iff_odd.mpr (op.pow (n:=e))) (even_iff_two_dvd.mpr v)))
  have xt : X%3=1 := by
    obtain ⟨j,ej⟩ := be
    change 2^b%3=1
    rw [ej,←two_mul,pow_mul,Nat.pow_mod]
    norm_num
  have base : p∣X+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    rw [ex,pow_mul] at zero
    push_cast at zero ⊢
    simpa only [ZMod.pow_card_pow,X,Nat.cast_pow,Nat.cast_ofNat] using zero
  have live (i : Fin e) : ∃ q, q.Prime ∧ q%3=2 ∧ 2*p^(i.val+1)∣q-1 ∧ 2*p<q ∧
      q∣X^(p^(i.val+1))+1 ∧ ¬q∣X^(p^i.val)+1 := by
    let Y := X^(p^i.val)
    have yc : X+1∣Y+1 := by simpa only [Y,pow_zero,pow_one] using lift_dvd X op (Nat.zero_le i.val)
    have phase : Y%3=1 := by change X^(p^i.val)%3=1; rw [Nat.pow_mod,xt,one_pow]; decide
    obtain ⟨q,qp,qt,sz,dv,prev,_⟩ := layer_prime_any pp op (base.trans yc) phase pt
    have top : q∣X^(p^(i.val+1))+1 := by simpa only [pow_succ p i.val,pow_mul,Y] using dv
    exact ⟨q,qp,qt,(layer_order pp op qp (by omega) top prev).2,sz,top,prev⟩
  choose f qp qt per sz above below using live
  refine ⟨f,?_,fun i => ⟨qp i,qt i,per i,sz i,?_⟩⟩
  · intro i j same
    have sep {x y : Fin e} (lt : x.val<y.val) (val : f x=f y) : False :=
      below y (val ▸ (above x).trans (lift_dvd X op (by omega)))
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|eqv|gt
    · exact (sep lt same).elim
    · exact eqv
    · exact (sep gt same.symm).elim
  · constructor
    · have dv := (above i).trans (lift_dvd X op (show i.val+1≤e from i.isLt))
      simpa only [X,←pow_mul,←ex] using dv
    · have ord := (layer_order pp op (qp i) (by have := sz i; omega) (above i) (below i)).1
      have powers : ((X : ZMod (f i))^2)=(4 : ZMod (f i))^b := by
        dsimp only [X]
        push_cast
        rw [←pow_mul,Nat.mul_comm b 2,pow_mul]
        norm_num
      rw [powers] at ord
      rw [←ord]
      exact orderOf_pow_dvd b

private theorem binary_lift_primes {a p : ℕ} (even : Even a) (pp : p.Prime)
    (big : 2<p) (pt : p%3=2) (hit : p∣2^a+1) :
    ∃ f : Fin (a.factorization p) → ℕ, Function.Injective f ∧
      ∀ i, (f i).Prime ∧ f i%3=2 ∧ 2*p^(i.val+1)∣f i-1 ∧ 2*p<f i ∧ f i∣2^a+1 := by
  obtain ⟨f,inj,h⟩ := binary_lift_orders even pp big pt hit
  exact ⟨f,inj,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1,(h i).2.2.2.1,(h i).2.2.2.2.1⟩⟩

private theorem bin_divides {n r : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (large : 2 < r) (source : r ∣ 2^(padicValNat 2 n)+1) : 2^(padicValNat 2 n)+1 ∣ n := by
  have nz : padicValNat 2 n ≠ 0 := by
    intro zero; rw [zero] at source
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) large) source
  have two : 2 ∣ n := by by_contra h; exact nz (padicValNat.eq_zero_of_not_dvd h)
  have d := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p^n.factorization p)
    (Nat.prime_two.mem_primeFactors two good.2.ne')
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul good,Nat.factorization_def _ Nat.prime_two,add_comm 1] at d
  have odd : Odd (2^(padicValNat 2 n)+1) :=
    (even_iff_two_dvd.mpr (dvd_pow_self 2 nz)).add_one
  exact odd.coprime_two_right.dvd_of_dvd_mul_left d

private theorem even_at_two_mod_three {n z t : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (least : ∀ p ∈ S, z ≤ p)
    (zl : 2622≤z) (seedsIn : ∀ c ∈ ([3,5,7,19,31,223,991,1783] : List ℕ), c∣n) (mt : t∈n.primeFactors) (big : 5<t) (rem : t%3=2) :
    Even (n.factorization t) := by
  by_contra odd
  have ot := Nat.not_even_iff_odd.mp odd
  have s3 : Nat.Prime 3 := by norm_num
  have s5 : Nat.Prime 5 := by norm_num
  have m3 := s3.mem_primeFactors (seedsIn 3 (by decide)) good.2.ne'
  have m5 := s5.mem_primeFactors (seedsIn 5 (by decide)) good.2.ne'
  have simple := below_min good hs least
  have used := unique_supply good s3 (by decide) (simple 3 m3 (by decide) (by omega)) m5 mt (by omega)
    (by rw [simple 5 m5 (by decide) (by omega)]; decide)
  apply used
  exact (show 3∣t+1 by omega).trans (by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow t 1)

private theorem repeat_two_mod {n z p : ℕ} {S : Finset ℕ}
    (good : Erdos1052.IsUnitaryPerfect n) (hs : ∀ t,t∈S ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (least : ∀ t∈S,z≤t) (zl : 2622≤z) (seedsIn : ∀ c∈([3,5,7,19,31,223,991,1783] : List ℕ),c∣n)
    (pp : p.Prime) (big : 5<p) (rem : p%3=2) (div : p∣n) : p∈S := by
  have even := even_at_two_mod_three good hs least zl seedsIn (pp.mem_primeFactors div good.2.ne') big rem
  have pos := pp.factorization_pos_of_dvd good.2.ne' div
  obtain ⟨v,eq⟩ := even
  exact (hs p).mpr ⟨pp,by omega,(pp.pow_dvd_iff_le_factorization good.2.ne').mpr (by omega)⟩

private theorem binary_lift_count {n z p : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ c,c∈S ↔ c.Prime ∧ c≠2 ∧ c^2∣n) (least : ∀ c∈S,z≤c)
    (zl : 2622≤z) (seedsIn : ∀ c∈([3,5,7,19,31,223,991,1783] : List ℕ),c∣n) 
    (even : Even (padicValNat 2 n)) (pp : p.Prime) (big : 2<p) (pt : p%3=2)
    (hit : p∣2^(padicValNat 2 n)+1) :
    (padicValNat 2 n).factorization p ≤
      (S.filter (fun q => q%3=2 ∧ 2*p<q ∧ q∣2^(padicValNat 2 n)+1)).card := by
  classical
  obtain ⟨f,inj,props⟩ := binary_lift_primes even pp big pt hit
  let W := S.filter (fun q => q%3=2 ∧ 2*p<q ∧ q∣2^(padicValNat 2 n)+1)
  have block := bin_divides good big hit
  have mem (i) : f i∈W := by
    obtain ⟨fq,ft,_,sz,dv⟩ := props i
    exact Finset.mem_filter.mpr ⟨repeat_two_mod good hs least zl seedsIn fq (by omega) ft (dv.trans block),ft,sz,dv⟩
  let g : Fin ((padicValNat 2 n).factorization p) → W := fun i => ⟨f i,mem i⟩
  have ig : Function.Injective g := fun _ _ same => inj (congrArg Subtype.val same)
  simpa [W] using Fintype.card_le_of_injective g ig

private theorem remove_large_factor {p q x t : ℕ} (pp : p.Prime) (qp : q.Prime) (big : 2<q)
    (le : q≤p) (hit : q∣2^(x*p^t)+1) : q∣2^x+1 := by
  let _ : Fact q.Prime := ⟨qp⟩
  have op := pp.odd_of_ne_two (by omega)
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at zero
  have neg := eq_neg_of_add_eq_zero_left zero
  rw [pow_mul] at neg
  let y:= -((2:ZMod q)^x)
  have one : y^(p^t)=1 := by dsimp [y]; rw [(op.pow (n:=t)).neg_pow,neg,neg_neg]
  have nz : (2:ZMod q)≠0 := by
    intro z
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) big) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z))
  have yn : y≠0 := neg_ne_zero.mpr (pow_ne_zero _ nz)
  have a := orderOf_dvd_of_pow_eq_one one
  have b := ZMod.orderOf_dvd_card_sub_one yn
  have cop := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0<q-1) (by omega : q-1<p))).pow_left t
  have id := Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd a b)
  have yy := orderOf_eq_one_iff.mp id
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change -((2:ZMod q)^x)=1 at yy
  linear_combination -yy

private theorem reconstruct {h e : ℕ} (B : Finset ℕ) (v : ℕ → ℕ)
    (data : ∀ p∈B,p.Prime ∧ 2<p ∧ v p≤e ∧ p∣2^(h*(∏ q∈B,q^(v q)))+1) :
    h*(∏ q∈B,q^(v q)) ≤ (fun x : ℕ => x*(2^x+1)^e)^[B.card] h := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert p B max ih =>
    have pm : p∉B := fun m => (max p m).false
    let x:=h*(∏ q∈B,q^(v q))
    have eq : h*(∏ q∈insert p B,q^(v q))=x*p^(v p) := by rw [Finset.prod_insert pm]; dsimp [x]; ring
    obtain ⟨pp,pb,ve,ph⟩ := data p (Finset.mem_insert_self _ _)
    rw [eq] at ph ⊢
    have keep (q : ℕ) (m : q∈B) : q.Prime ∧ 2<q ∧ v q≤e ∧ q∣2^x+1 := by
      obtain ⟨qp,qb,qe,qh⟩ := data q (Finset.mem_insert_of_mem m)
      exact ⟨qp,qb,qe,remove_large_factor pp qp qb (max q m).le (eq ▸ qh)⟩
    have lower : x≤(fun x : ℕ => x*(2^x+1)^e)^[B.card] h := ih keep
    have psize := Nat.le_of_dvd (Nat.succ_pos _) (remove_large_factor pp pp pb le_rfl ph)
    have pl : p≤2^((fun x : ℕ => x*(2^x+1)^e)^[B.card] h)+1 := psize.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) lower) 1)
    rw [Finset.card_insert_of_notMem pm,Function.iterate_succ_apply']
    exact Nat.mul_le_mul lower ((Nat.pow_le_pow_left pl _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ve))

private theorem outside_product {a L : ℕ} (T : Finset ℕ) (sub : T⊆a.primeFactors)
    (bounded : ∀ q∈T,q^(a.factorization q)≤L) : (∏ q∈T,q^(a.factorization q))≤(L+1)^(L+1) := by
  have rangeSub : T⊆Finset.range (L+1) := by
    intro q mq
    have prime := Nat.prime_of_mem_primeFactors (sub mq)
    have v := prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp (sub mq)).2.2 (Nat.dvd_of_mem_primeFactors (sub mq))
    have le := (Nat.le_self_pow v.ne' q).trans (bounded q mq)
    exact Finset.mem_range.mpr (by omega)
  have count := Finset.card_le_card rangeSub
  rw [Finset.card_range] at count
  calc
    _ ≤ ∏ _q∈T,(L+1) := Finset.prod_le_prod' (fun q m => (bounded q m).trans (by omega))
    _ = (L+1)^T.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) count

private theorem reconstruction_limit (E J H : ℕ) :
    ∃ U,∀ (A : Finset ℕ) (v : ℕ → ℕ) (h : ℕ), A.card≤J → h≤H →
      (∀ p∈A,p.Prime ∧ 2<p ∧ v p≤E ∧ p∣2^(h*(∏ q∈A,q^(v q)))+1) →
      h*(∏ q∈A,q^(v q))≤U := by
  let f (x : ℕ):=x*(2^x+1)^E
  have mono : Monotone f := fun _ _ le => Nat.mul_le_mul le (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) le) 1) _)
  have dep : Monotone (fun i => f^[i] H) := monotone_nat_of_le_succ (fun i => by
    rw [Function.iterate_succ_apply']; exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  refine ⟨f^[J] H,?_⟩
  intro A v h card hh data
  exact (reconstruct A v data).trans (((mono.iterate A.card) hh).trans (dep card))

/-- Bound the power of two in the binary exponent for each fixed least repeated prime. -/
def H1 : Prop := ∀ z : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    ∀u : ℕ, Odd u → n.factorization z=2*u →
    let P:=(z^2+1)/2
    P.Prime → P∣n → P∈S → 3≤S.card →
    (z^(n.factorization z)+1).factorization P=1+u.factorization P →
    1+u.factorization P≤n.factorization P → (¬ P ∣ 2^a + 1) → a.factorization 2≤A

/-- With that power fixed, bound each odd prime power outside the repeated binary primes congruent to two modulo three. -/
def H2 : Prop := ∀ z k : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    ∀u : ℕ, Odd u → n.factorization z=2*u →
    let P:=(z^2+1)/2
    P.Prime → P∣n → P∈S → 3≤S.card →
    (z^(n.factorization z)+1).factorization P=1+u.factorization P →
    1+u.factorization P≤n.factorization P → (¬ P ∣ 2^a + 1) → a.factorization 2=k →
    ∀ q∈a.primeFactors, q≠2 → q∉S.filter (fun p => p%3=2 ∧ p∣2^a+1) →
      q^(a.factorization q)≤A

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  classical
  intro binaryDepth oddPowers z
  obtain ⟨K,depth⟩ := binaryDepth z
  choose lim control using oddPowers z
  let L:=∑ k∈Finset.range (K+1),lim k
  let H:=2^K*(L+1)^(L+1)
  obtain ⟨U,restore⟩ := reconstruction_limit 20 20 H
  refine ⟨U,?_⟩
  intro n S a hz zl zh good hs zm least card lower upper mass dy allN small seeds u ou expo P pp pn pm three val supply nb
  by_cases zero : a=0
  · rw [zero]; exact Nat.zero_le _
  have pos : 0<a := Nat.pos_of_ne_zero zero
  let k:=a.factorization 2
  have boundK : k≤K := depth n S hz zl zh good hs zm least card lower upper mass dy allN small seeds
    u ou expo pp pn pm three val supply nb
  have boundQ := control k n S hz zl zh good hs zm least card lower upper mass dy allN small seeds
    u ou expo pp pn pm three val supply nb rfl
  have limK : lim k≤L := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  let B:=S.filter (fun p => p%3=2 ∧ p∣2^a+1)
  let A:=a.primeFactors∩B
  let T:=(a.primeFactors \ B).erase 2
  let h:=∏ q∈a.primeFactors \ B,q^(a.factorization q)
  have outsider (q : ℕ) (m : q∈T) : q^(a.factorization q)≤L := by
    obtain ⟨two,m'⟩ := Finset.mem_erase.mp m
    obtain ⟨mp,out⟩ := Finset.mem_sdiff.mp m'
    exact (boundQ q mp two out).trans limK
  have upperOdd := outside_product T (fun q m => (Finset.mem_sdiff.mp (Finset.mem_erase.mp m).2).1) outsider
  have d2 : 2∣a := (by decide : 2∣128).trans dy
  have two : 2∈a.primeFactors \ B := by
    refine Finset.mem_sdiff.mpr ⟨Nat.prime_two.mem_primeFactors d2 zero,?_⟩
    intro m
    exact ((hs 2).mp (Finset.mem_filter.mp m).1).2.1 rfl
  have split := Finset.prod_erase_mul (a.primeFactors \ B) (fun q => q^(a.factorization q)) two
  have smallH : h≤H := by
    change (∏ q∈T,q^(a.factorization q))*2^k=h at split
    rw [←split,Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) boundK) upperOdd
  have subA : A⊆a.primeFactors := Finset.inter_subset_left
  have rest : a.primeFactors \ A=a.primeFactors \ B := by ext q; simp [A]
  have product := Finset.prod_sdiff (f:=fun q => q^(a.factorization q)) subA
  rw [rest] at product
  have all : h*(∏ q∈A,q^(a.factorization q))=a := product.trans (Nat.prod_factorization_pow_eq_self zero)
  have even := even_iff_two_dvd.mpr d2
  have bS : B⊆S := Finset.filter_subset _ _
  have aS : A⊆S := Finset.inter_subset_right.trans bS
  have size : A.card≤20 := (Finset.card_le_card aS).trans card
  have bound := restore A (fun q => a.factorization q) h size smallH (by
    intro p m
    obtain ⟨ms,pt,hit⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp m).2
    have pz := least p ms
    have pri := ((hs p).mp ms).1
    have layers := binary_lift_count good hs least zl seeds even pri (by omega) pt hit
    have cap := (Finset.card_le_card (Finset.filter_subset (fun q => q%3=2 ∧ 2*p<q ∧ q∣2^a+1) S)).trans card
    exact ⟨pri,by omega,layers.trans cap,all.symm ▸ hit⟩)
  exact all ▸ bound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
