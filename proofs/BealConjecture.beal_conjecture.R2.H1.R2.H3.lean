import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R2
import Mathlib

namespace BealLayers.CommonOrders
open Finset

def chordFactor (a b:ℤ) (p:ℕ) := ∑ i ∈ range p, a^i*b^(p-1-i)

theorem chord_factorization (a b:ℤ) (p:ℕ) :
    chordFactor a b p*(a-b)=a^p-b^p := geom_sum₂_mul a b p

private theorem prime_chord_factor {a b:ℤ} {p:ℕ} (pP:p.Prime) (po:Odd p)
    (co:IsCoprime a b) (big:p<(chordFactor a b p).natAbs) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣chordFactor a b p ∧ ¬(q:ℤ)∣a-b := by
  let F := chordFactor a b p
  have unitA {q:ℕ} (qq:q.Prime) (d:(q:ℤ)∣a-b) : ¬(q:ℤ)∣a := by
    intro da
    have db : (q:ℤ)∣b := (dvd_sub_right da).mp d
    exact (Nat.prime_iff_prime_int.mp qq).not_unit (co.isRelPrime da db)
  have only {q:ℕ} (qq:q.Prime) (d:(q:ℤ)∣a-b) (f:(q:ℤ)∣F) : q=p := by
    by_contra ne
    have np : ¬(q:ℤ)∣(p:ℤ) := by exact_mod_cast (fun (h:q∣p) => ne ((Nat.prime_dvd_prime_iff_eq qq pP).mp h))
    exact not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp qq) d (unitA qq d) np f
  by_contra! fail
  have linear {q:ℕ} (qq:q.Prime) (d:q∣F.natAbs) : (q:ℤ)∣a-b :=
    fail q qq (Int.natAbs_dvd_natAbs.mp (by simpa using d))
  obtain ⟨q,qq,dq⟩ := Nat.exists_prime_and_dvd (show F.natAbs≠1 by have := pP.one_lt; change p<F.natAbs at big; omega)
  have dqp := only qq (linear qq dq) (Int.natAbs_dvd_natAbs.mp (by simpa using dq))
  subst q
  have dib := linear qq dq
  obtain ⟨k,ek⟩ := dq
  have loop : k≠1 := by intro one; rw [one,mul_one] at ek; exact (Nat.ne_of_lt big) ek.symm
  obtain ⟨r,rr,dr⟩ := Nat.exists_prime_and_dvd loop
  have rad : r∣F.natAbs := ek ▸ dvd_mul_of_dvd_right dr _
  have rs := only rr (linear rr rad) (Int.natAbs_dvd_natAbs.mp (by simpa using rad))
  subst r
  have f2 : (p:ℤ)^2∣F := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_pow,Int.natAbs_natCast,ek,pow_two]
    exact Nat.mul_dvd_mul_left p dr)
  obtain ⟨l,el⟩ := dib
  have ab : a=b+p*l := by linarith
  have e := odd_sq_dvd_geom_sum₂_sub b l po
  rw [←ab] at e
  have fp : (p:ℤ)^2∣(p:ℤ)*b^(p-1) := (dvd_sub_right f2).mp e
  rw [sq] at fp
  have pb := (Nat.prime_iff_prime_int.mp pP).dvd_of_dvd_pow
    ((mul_dvd_mul_iff_left (by exact_mod_cast pP.ne_zero : (p:ℤ)≠0)).mp fp)
  exact unitA pP ⟨l,el⟩ (ab ▸ dvd_add pb (dvd_mul_right ..))

theorem primitive_order_from_factor {x y:ℤ} {p k:ℕ} (pP:p.Prime) (po:Odd p)
    (co:IsCoprime x y) (big:p<(chordFactor (x^(p^k)) (y^(p^k)) p).natAbs) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣x^(p^(k+1))-y^(p^(k+1)) ∧
      ¬(q:ℤ)∣y ∧ orderOf ((x:ZMod q)*(y:ZMod q)⁻¹)=p^(k+1) ∧ 2*p^(k+1)∣q-1 := by
  let a:=x^(p^k)
  let b:=y^(p^k)
  obtain ⟨q,qq,f,nz⟩ := prime_chord_factor pP po ((co.pow_left (m:=p^k)).pow_right (n:=p^k)) big
  letI : Fact q.Prime := ⟨qq⟩
  letI : Fact p.Prime := ⟨pP⟩
  have e : (q:ℤ)∣a^p-b^p := (chord_factorization a b p) ▸ dvd_mul_of_dvd_left f _
  have eq : (q:ℤ)∣x^(p^(k+1))-y^(p^(k+1)) := by simpa [a,b,pow_succ p k,pow_mul] using e
  have red := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr eq
  push_cast at red
  have no : ¬(q:ℤ)∣y := by
    intro d
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    rw [zz,zero_pow (pow_ne_zero _ pP.ne_zero),sub_zero] at red
    have xd : (q:ℤ)∣x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero red)
    exact (Nat.prime_iff_prime_int.mp qq).not_unit (co.isRelPrime xd d)
  have ny : (y:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp no
  let r := (x:ZMod q)/(y:ZMod q)
  have fin : r^(p^(k+1))=1 := (div_pow ..).trans ((div_eq_one_iff_eq (pow_ne_zero _ ny)).mpr (sub_eq_zero.mp red))
  have non : r^(p^k)≠1 := by
    intro h
    have same := (div_eq_one_iff_eq (pow_ne_zero _ ny)).mp ((div_pow ..).symm.trans h)
    apply nz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr same
  have order := orderOf_eq_prime_pow non fin
  have rn : r≠0 := by intro z; rw [z,zero_pow (pow_ne_zero _ pP.ne_zero)] at fin; exact zero_ne_one fin
  have dv : p^(k+1)∣q-1 := order ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one rn)
  have q2 : q≠2 := by rintro rfl; have h := Nat.dvd_one.mp dv; simp [pP.ne_one,Nat.succ_ne_zero] at h
  have tq : 2∣q-1 := by obtain ⟨j,hj⟩ := qq.odd_of_ne_two q2; exact ⟨j,by omega⟩
  exact ⟨q,qq,eq,no,by simpa only [r,div_eq_mul_inv] using order,
    ((Nat.prime_two.coprime_iff_not_dvd.mpr po.not_two_dvd_nat).pow_right _).mul_dvd_of_dvd_of_dvd tq dv⟩

private theorem large_index {a p:ℕ} (ha:2≤a) (p5:5≤p) : 2*p<a^(p-1) := by
  have bound (k:ℕ) : 2*(k+5)<2^(k+4) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+4=(k+4)+1 by omega,pow_succ]
      omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p5
  have h := bound k
  rw [show 5+k-1=k+4 by omega]
  exact (by simpa [add_comm] using h : 2*(5+k)<2^(k+4)).trans_le (Nat.pow_le_pow_left ha _)

theorem large_signed_factors {a b p:ℕ} (bpos:0<b) (ab:b<a) (p5:5≤p) (po:Odd p) :
    p<(chordFactor a b p).natAbs ∧ p<(chordFactor a (-(b:ℤ)) p).natAbs := by
  have a2 : 2≤a := by omega
  have ib := large_index a2 p5
  have bp : b^(p-1)≤a^(p-1) := Nat.pow_le_pow_left ab.le _
  have step : p=p-1+1 := by omega
  have ep : a^p=a^(p-1)*a := by conv_lhs => rw [step,pow_succ]
  have eb : b^p=b^(p-1)*b := by conv_lhs => rw [step,pow_succ]
  have bp' : (b:ℤ)^p≤(a:ℤ)^(p-1)*b := by exact_mod_cast (show b^p≤a^(p-1)*b by rw [eb]; gcongr)
  have ep' : (a:ℤ)^p=(a:ℤ)^(p-1)*a := by exact_mod_cast ep
  have ib' : 2*(p:ℤ)<(a:ℤ)^(p-1) := by exact_mod_cast ib
  have ab' : (b:ℤ)<a := by exact_mod_cast ab
  have nonneg : 0≤(b:ℤ)^p := by positivity
  have ap : 0<(a:ℤ) := by omega
  constructor
  · have id := chord_factorization (a:ℤ) (b:ℤ) p
    have gt : (p:ℤ)<chordFactor a b p := by
      apply lt_of_mul_lt_mul_right (a:=(a:ℤ)-b) _ (by positivity)
      rw [id,ep']
      nlinarith only [bp',mul_pos (show (p:ℤ)<(a:ℤ)^(p-1) by omega |> sub_pos.mpr) (sub_pos.mpr ab')]
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact gt.trans_le (le_abs_self _)
  · have id := chord_factorization (a:ℤ) (-(b:ℤ)) p
    rw [po.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at id
    have gt : (p:ℤ)<chordFactor a (-(b:ℤ)) p := by
      apply lt_of_mul_lt_mul_right (a:=(a:ℤ)+b) _ (by positivity)
      rw [id,ep']
      nlinarith only [nonneg,mul_pos (sub_pos.mpr ib') ap,mul_nonneg (show 0≤(p:ℤ) by positivity) (sub_nonneg.mpr ab'.le)]
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact gt.trans_le (le_abs_self _)

def signedEndpoint (plus : Bool) (b : ℕ) : ℤ := if plus then -(b:ℤ) else b

/-- The same rational ratio modulo each prime records the full prime-power
index, for a sum with odd index and for a difference with arbitrary index. -/
theorem signed_common_order {x y n p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (plus:Bool) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣(x:ℤ)^n-(signedEndpoint plus y)^n ∧
      ¬(q:ℤ)∣signedEndpoint plus y ∧
      orderOf ((x:ZMod q)*((signedEndpoint plus y:ℤ):ZMod q)⁻¹)=p^(k+1) ∧ 2*p^(k+1)∣q-1 := by
  have po := pp.odd_of_ne_two (by omega)
  let j:=p^k
  have bj : 0<y^j := pow_pos yp _
  have lj : y^j<x^j := Nat.pow_lt_pow_left yx (pow_ne_zero _ pp.ne_zero)
  have marks := large_signed_factors bj lj p5 po
  have big : p<(chordFactor ((x:ℤ)^j) ((signedEndpoint plus y)^j) p).natAbs := by
    cases plus
    · exact_mod_cast marks.1
    · let oj : Odd j := po.pow
      change p<(chordFactor ((x:ℤ)^j) ((-(y:ℤ))^j) p).natAbs
      rw [oj.neg_pow]
      exact_mod_cast marks.2
  have c : IsCoprime (x:ℤ) (signedEndpoint plus y) := by
    cases plus
    · exact xy.cast (R:=ℤ)
    · exact (xy.cast (R:=ℤ)).neg_right
  obtain ⟨q,qq,dq,ny,order,last⟩ := primitive_order_from_factor pp po c big
  refine ⟨q,qq,?_,ny,by simpa only [Int.cast_natCast] using order,last⟩
  obtain ⟨m,hm⟩ := dv
  rw [hm,pow_mul,pow_mul]
  exact dq.trans (sub_dvd_pow_sub_pow ..)

theorem plus_prime_marks {x y z n m p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (odd:Odd n)
    (eq:x^n+y^n=z^m) :
    ∃ r q:ℕ, r.Prime ∧ r∣z ∧ r∣x+y ∧ q.Prime ∧ q∣z ∧ 2*p^(k+1)∣q-1 ∧ r≠q := by
  obtain ⟨q,qq,d,ny,order,last⟩ := signed_common_order yp yx xy pp p5 dv true
  simp only [signedEndpoint,if_true,odd.neg_pow,sub_neg_eq_add] at d
  have qz := qq.dvd_of_dvd_pow (show q∣z^m by rw [←eq]; exact_mod_cast d)
  obtain ⟨r,rr,rd⟩ := Nat.exists_prime_and_dvd (show x+y≠1 by omega)
  have rz := rr.dvd_of_dvd_pow (show r∣z^m by rw [←eq]; exact rd.trans (odd.nat_add_dvd_pow_add_pow x y))
  refine ⟨r,q,rr,rz,rd,qq,qz,last,?_⟩
  rintro rfl
  letI : Fact r.Prime := ⟨rr⟩
  have mod := (ZMod.natCast_eq_zero_iff _ _).mpr rd
  push_cast at mod
  have nz : (-(y:ZMod r))≠0 := by
    intro h
    exact ny ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [signedEndpoint] using h))
  have rat : (x:ZMod r)*((signedEndpoint true y:ℤ):ZMod r)⁻¹=1 := by
    simp only [signedEndpoint,if_true,Int.cast_neg,Int.cast_natCast]
    rw [show (x:ZMod r)= -y by linear_combination mod]
    exact mul_inv_cancel₀ nz
  have impossible : p^(k+1)=1 := order.symm.trans (by rw [rat,orderOf_one])
  simpa [pp.ne_one] using impossible

theorem gap_prime_marks {x y z n m p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (eq:y^n+z^m=x^n) :
    ∃ q:ℕ, q.Prime ∧ q∣z ∧ 2*p^(k+1)∣q-1 ∧ ¬q∣x-y := by
  obtain ⟨q,qq,d,ny,order,last⟩ := signed_common_order yp yx xy pp p5 dv false
  have eqZ : (x:ℤ)^n-(y:ℤ)^n=(z:ℤ)^m := by
    have ht : (y:ℤ)^n+(z:ℤ)^m=(x:ℤ)^n := by exact_mod_cast eq
    linear_combination -ht
  change (q:ℤ)∣(x:ℤ)^n-(y:ℤ)^n at d
  rw [eqZ] at d
  have qz := qq.dvd_of_dvd_pow (show q∣z^m by exact_mod_cast d)
  refine ⟨q,qq,qz,last,?_⟩
  intro diff
  letI : Fact q.Prime := ⟨qq⟩
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr diff
  rw [Nat.cast_sub yx.le] at e
  have ny' : (y:ZMod q)≠0 := fun h => ny ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [signedEndpoint] using h))
  have rat : (x:ZMod q)*((signedEndpoint false y:ℤ):ZMod q)⁻¹=1 := by
    simp only [signedEndpoint,Bool.false_eq_true,if_false,Int.cast_natCast,sub_eq_zero.mp e,mul_inv_cancel₀ ny']
  have impossible : 1=p^(k+1) := by simpa only [rat,orderOf_one] using order
  simpa [pp.ne_one] using impossible.symm

end BealLayers.CommonOrders

namespace BealLayers.ChordSupport

open BealLayers.CommonOrders

/-- At each odd prime step the chord acquires a prime outside its old support. -/
theorem fresh_chord_prime {z x p : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (hp : p.Prime) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ z^p - x^p ∧ ¬ q ∣ z-x ∧ 2*p ∣ q-1 := by
  have hz : 0 < z := by omega
  have hg := Finset.sum_lt_sum (s := Finset.range p) (f := fun _ => (1:ℕ))
    (g := fun i => z^i * x^(p-1-i))
    (fun i _ => Nat.mul_pos (Nat.pow_pos hz) (Nat.pow_pos hx))
    (show ∃ i ∈ Finset.range p, 1 < z^i*x^(p-1-i) from by
      refine ⟨1, Finset.mem_range.mpr hp.one_lt, ?_⟩
      have h : 0 < x^(p-1-1) := by positivity
      rw [pow_one]
      nlinarith)
  have hg' : p < ∑ i ∈ Finset.range p, z^i * x^(p-1-i) := by simpa using hg
  have habs : (chordFactor (z:ℤ) (x:ℤ) p).natAbs =
      ∑ i ∈ Finset.range p, z^i * x^(p-1-i) := by
    unfold chordFactor
    norm_cast
  have big : p < (chordFactor ((z:ℤ)^(p^0)) ((x:ℤ)^(p^0)) p).natAbs := by
    simpa only [pow_zero,pow_one,habs] using hg'
  obtain ⟨q,qq,div,unit,order,cong⟩ := primitive_order_from_factor hp ho (hc.cast (R:=ℤ)) big
  simp only [Nat.zero_add,pow_one,Int.cast_natCast] at div unit order cong
  have le := Nat.pow_le_pow_left hlt.le p
  have qdiv : q ∣ z^p-x^p := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_sub le]
    exact_mod_cast div
  refine ⟨q,qq,qdiv,?_,cong⟩
  intro old
  let : Fact q.Prime := ⟨qq⟩
  have equal := (ZMod.natCast_eq_zero_iff (z-x) q).mpr old
  rw [Nat.cast_sub hlt.le,sub_eq_zero] at equal
  have nx : (x:ZMod q) ≠ 0 := by
    intro zero
    have qx := (ZMod.natCast_eq_zero_iff x q).mp zero
    exact unit (by exact_mod_cast qx)
  rw [equal,mul_inv_cancel₀ nx,orderOf_one] at order
  exact hp.ne_one order.symm

/-- The count includes multiplicities in the exponent, and distinct primes in the chord. -/
theorem odd_chord_support_bound {z x d : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (ho : Odd d) :
    (z-x).primeFactors.card + ArithmeticFunction.cardFactors d ≤
      (z^d-x^d).primeFactors.card := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d = 1
    · simp [one]
    have dp := ho.pos
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime one
    obtain ⟨k,hk⟩ := Nat.minFac_dvd d
    change d = p*k at hk
    have pk := hp.one_lt
    have kp : 0 < k := by by_contra! h; simp [Nat.le_zero.mp h] at hk; omega
    have klt : k < d := by nlinarith
    have od : Odd (p*k) := hk ▸ ho
    obtain ⟨po,ko⟩ := Nat.odd_mul.mp od
    have prior := ih k klt ko
    have hlt' := Nat.pow_lt_pow_left hlt kp.ne'
    have hr := fresh_chord_prime (Nat.pow_pos hx) hlt' ((hc.pow_left k).pow_right k) hp po
    obtain ⟨q,qq,dq,old,_⟩ := hr
    have h0 := (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt' hp.ne_zero)).ne'
    have mul := geom_sum₂_mul_of_ge hlt'.le p
    have incl := Nat.primeFactors_mono (show z^k-x^k ∣ (z^k)^p-(x^k)^p from
      mul ▸ dvd_mul_left _ _) h0
    have strict := Finset.ssubset_iff_subset_ne.mpr ⟨incl,by
      intro eq
      have mem := (Nat.mem_primeFactors.mpr ⟨qq,dq,h0⟩)
      rw [←eq] at mem
      exact old (Nat.mem_primeFactors.mp mem).2.1⟩
    have bound := Finset.card_lt_card strict
    rw [hk,Nat.mul_comm p k,pow_mul,pow_mul,ArithmeticFunction.cardFactors_mul kp.ne' hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp]
    omega

/-- A common odd mark on opposite sides of the equation is paid for by
distinct prime factors of the remaining base. -/
theorem odd_chord_power_support {z x b d r : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (ho : Odd d) (hr : 0 < r) (he : x^d+b^r=z^d) :
    (z-x).primeFactors.card + ArithmeticFunction.cardFactors d ≤ b.primeFactors.card := by
  have bound := odd_chord_support_bound hx hlt hc ho
  rw [show z^d-x^d=b^r by omega,Nat.primeFactors_pow b hr.ne'] at bound
  exact bound

end BealLayers.ChordSupport

/- Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

/-- The candidate root obtained by dividing every prime exponent by the target exponent. -/
def rootCandidate (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / r)

theorem candidate_pow {N r : ℕ} (hN : 0 < N)
    (marks : ∀ p ∈ N.primeFactors, r ∣ N.factorization p) :
    N = (rootCandidate N r)^r := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏ p ∈ N.primeFactors, (p ^ (N.factorization p / r))^r := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (marks p hp)]
    _ = _ := Finset.prod_pow .. 

theorem power_iff_factorization {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · exact fun marks => ⟨_, candidate_pow hN marks⟩

theorem multiplicity_of_local_root {N r p : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (eq : (N : ℤ_[p]) = z^r) : N.factorization p = r * z.valuation := by
  rw [Nat.factorization_def N hp.out]
  have ord : ((N : ℤ_[p])).valuation = padicValNat p N := by
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  rw [← ord, eq, PadicInt.valuation_pow]

theorem power_iff_support_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r := by
  constructor
  · rintro ⟨c, rfl⟩ p _ _
    exact ⟨c, Nat.cast_pow ..⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨z, hz⟩ := roots p hp inferInstance
    exact ⟨z.valuation, multiplicity_of_local_root hz⟩

theorem unique_root_on_support {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r) :
    ∃! c : ℕ, N = c^r := by
  obtain ⟨c, hc⟩ := (power_iff_support_roots hN).2 roots
  exact ⟨c, hc, fun d hd => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hr.ne').mp (hd.symm.trans hc)⟩

theorem power_sum_iff_support_roots {A B i j r : ℕ} (hA : 0 < A) :
    (∃ C : ℕ, A^i+B^j = C^r) ↔ ∀ p ∈ (A^i+B^j).primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (A : ℤ_[p])^i + (B : ℤ_[p])^j = z^r := by
  simpa only [Nat.cast_add, Nat.cast_pow] using
    (power_iff_support_roots (r := r) (show 0 < A^i+B^j by positivity))

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- One digit beyond the order of the output determines the exact order of any
integer representative of a local power root. -/
theorem multiplicity_of_root_congruence {N p r x : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hx : x^r ≡ N [MOD p^(N.factorization p + 1)]) :
    N.factorization p = r * x.factorization p := by
  let e := N.factorization p
  have cut : ¬ p^(e+1) ∣ x^r := fun dv => Nat.pow_succ_factorization_not_dvd hN.ne' hp ((hx.dvd_iff dvd_rfl).mp dv)
  have xnz : x^r ≠ 0 := fun hz => cut (hz ▸ dvd_zero _)
  have low : e ≤ (x^r).factorization p :=
    (hp.pow_dvd_iff_le_factorization xnz).mp ((hx.dvd_iff (pow_dvd_pow p (Nat.le_succ e))).mpr
      ((hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl))
  have high : ¬ e+1 ≤ (x^r).factorization p :=
    fun h => cut ((hp.pow_dvd_iff_le_factorization xnz).mpr h)
  have eq : e = (x^r).factorization p := by omega
  simpa only [e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using eq

theorem power_iff_precision_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors,
       ∃ x : ℕ, x^r ≡ N [MOD p^(N.factorization p + 1)] := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    exact ⟨c, Nat.ModEq.refl _⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    obtain ⟨x,hx⟩ := roots p hp
    exact ⟨x.factorization p, multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩

/-- At every lower precision the zero residue passes, even at a prime whose
order rules out an integer root. -/
theorem zero_root_below_output_order {N p r k : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hr : 0 < r) (hk : k ≤ N.factorization p) : 0^r ≡ N [MOD p^k] := by
  rw [zero_pow hr.ne']
  exact ((hp.pow_dvd_iff_le_factorization hN.ne').mpr hk).zero_modEq_nat

theorem nonpower_has_precision_witness {N r : ℕ} (hN : 0 < N) (no : ¬∃ c : ℕ, N = c^r) :
    ∃ p ∈ N.primeFactors, ¬ r ∣ N.factorization p ∧
      ∀ x : ℕ, ¬ x^r ≡ N [MOD p^(N.factorization p+1)] := by
  have hm := mt (power_iff_factorization hN).2 no
  push_neg at hm
  obtain ⟨p,hp,mark⟩ := hm
  exact ⟨p,hp,mark,fun x hx => mark ⟨x.factorization p,
    multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem power_gap_height {C D r : ℕ} (dp : 0 < D) (dc : D < C) (rg : 2 ≤ r) :
    r*(C-D) < C^r-D^r := by
  have cp : 0 < C := by omega
  have gain := Finset.sum_lt_sum (s := Finset.range r) (f := fun _ => (1:ℕ))
    (g := fun j => C^j*D^(r-1-j))
    (fun j _ => Nat.mul_pos (pow_pos cp _) (pow_pos dp _))
    (show ∃ j ∈ Finset.range r, 1 < C^j*D^(r-1-j) from by
      refine ⟨1,Finset.mem_range.mpr (by omega),?_⟩
      rw [pow_one]
      have := pow_pos dp (r-1-1)
      nlinarith)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul,mul_one] at gain
  rw [←geom_sum₂_mul_of_ge dc.le r]
  exact Nat.mul_lt_mul_of_pos_right gain (by omega)

/-- The product of the required local contact moduli already separates
every positive ordinary root of the other input from C. -/
theorem mixed_contact_no_integer_residue {A B C i j r : ℕ} (ap : 0 < A)
    (rg : 2 ≤ r) (eq : A^i+B^j=C^r) :
    ¬ ∃ D : ℕ, 0 < D ∧ D^r=B^j ∧ ∀ q ∈ A.primeFactors,
      D ≡ C [MOD q^(i*A.factorization q-r.factorization q)] := by
  rintro ⟨D,dp,root,res⟩
  have ai := pow_pos ap i
  have small : D^r < C^r := by omega
  have dc : D < C := lt_of_not_ge fun h => small.not_ge (Nat.pow_le_pow_left h r)
  have diff : C^r-D^r=A^i := by omega
  have rp : 0 < r := by omega
  have gap := Nat.sub_pos_of_lt dc
  have div : A^i ∣ r*(C-D) := (Nat.factorization_le_iff_dvd ai.ne' (Nat.mul_pos rp gap).ne').mp (by
    intro q
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases hit : q ∈ A.primeFactors
    · have qq := Nat.prime_of_mem_primeFactors hit
      have h := (qq.pow_dvd_iff_le_factorization gap.ne').mp
        ((Nat.modEq_iff_dvd' dc.le).mp (res q hit))
      rw [Nat.factorization_mul rp.ne' gap.ne',Finsupp.add_apply]
      omega
    · have zero : A.factorization q=0 := Finsupp.notMem_support_iff.mp (by simpa using hit)
      simp [zero])
  have upper := power_gap_height dp dc rg
  rw [diff] at upper
  exact upper.not_ge (Nat.le_of_dvd (Nat.mul_pos rp gap) div)

/-- For odd prime output degree, if the other summand has an ordinary
root, one input prime already separates that root from C modulo q. -/
theorem mixed_integer_root_fresh_chord {A B C D i j r : ℕ} (ap : 0 < A)
    (dp : 0 < D) (rr : r.Prime) (od : Odd r) (ac : A.Coprime C)
    (eq : A^i+B^j=C^r) (root : D^r=B^j) :
    ∃ q ∈ A.primeFactors, 2*r ∣ q-1 ∧ ¬ D ≡ C [MOD q] := by
  have ai := pow_pos ap i
  have small : D^r < C^r := by omega
  have dc : D < C := lt_of_not_ge fun h => small.not_ge (Nat.pow_le_pow_left h r)
  have diff : C^r-D^r=A^i := by omega
  have cd : C.Coprime D := by
    by_contra h
    obtain ⟨q,qq,qc,qd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have qa : q ∣ A^i := diff ▸ Nat.dvd_sub (qc.trans (dvd_pow_self C rr.ne_zero))
      (qd.trans (dvd_pow_self D rr.ne_zero))
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow qa) qc) ac
  obtain ⟨q,qq,hit,old,per⟩ := BealLayers.ChordSupport.fresh_chord_prime dp dc cd rr od
  rw [diff] at hit
  exact ⟨q,qq.mem_primeFactors (qq.dvd_of_dvd_pow hit) ap.ne',per,
    fun h => old ((Nat.modEq_iff_dvd' dc.le).mp h)⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- If the other summand has an ordinary root, a prime-power first base
forces the output root and the other root to be consecutive. -/
theorem mixed_prime_power_integer_root_gap {A B C D i j r p a : ℕ} (pp : p.Prime)
    (shape : A=p^a) (dp : 0<D) (rr : r.Prime) (od : Odd r) (ac : A.Coprime C)
    (eq : A^i+B^j=C^r) (root : D^r=B^j) : C=D+1 := by
  have ap : 0<A := shape ▸ pow_pos pp.pos _
  obtain ⟨q,hit,_,fresh⟩ := mixed_integer_root_fresh_chord ap dp rr od ac eq root
  have qq := Nat.prime_of_mem_primeFactors hit
  have qA := Nat.dvd_of_mem_primeFactors hit
  obtain rfl := (Nat.prime_dvd_prime_iff_eq qq pp).mp (qq.dvd_of_dvd_pow (shape ▸ qA : q∣p^a))
  have ai := pow_pos ap i
  have high : D^r<C^r := by omega
  have dc : D<C := lt_of_not_ge (fun h => high.not_ge (Nat.pow_le_pow_left h r))
  have diff : C^r-D^r=A^i := by omega
  have gap : C-D∣A^i := by
    rw [←diff,←geom_sum₂_mul_of_ge dc.le r]
    exact dvd_mul_left _ _
  have unit : C-D=1 := by
    by_contra bad
    obtain ⟨s,ss,sd⟩ := Nat.exists_prime_and_dvd bad
    have sa := ss.dvd_of_dvd_pow (sd.trans gap)
    have same := (Nat.prime_dvd_prime_iff_eq ss qq).mp (ss.dvd_of_dvd_pow (shape ▸ sa : s∣q^a))
    exact fresh ((Nat.modEq_iff_dvd' dc.le).mpr (same ▸ sd))
  omega

/-- Two positive summand roots cannot both lie one below the output
root of an odd-prime-degree equation on prime-power bases. -/
theorem mixed_prime_power_root_pair_impossible {A B C X Y i j r : ℕ}
    (pa : IsPrimePow A) (pb : IsPrimePow B) (ac : A.Coprime C) (bc : B.Coprime C)
    (xp : 0<X) (yp : 0<Y) (rr : r.Prime) (od : Odd r)
    (rx : X^r=A^i) (ry : Y^r=B^j) : A^i+B^j≠C^r := by
  intro eq
  obtain ⟨p,a,pp,_,pA⟩ := (isPrimePow_nat_iff A).mp pa
  obtain ⟨q,b,qq,_,qB⟩ := (isPrimePow_nat_iff B).mp pb
  have cy := mixed_prime_power_integer_root_gap pp pA.symm yp rr od ac eq ry
  have cx := mixed_prime_power_integer_root_gap qq qB.symm xp rr od bc ((Nat.add_comm _ _).trans eq) rx
  have equalRoots : Y=X := by omega
  have twice : X^r+X^r=C^r := by simpa only [←rx,←ry,equalRoots] using eq
  have cop : X.Coprime C := by rw [cx,Nat.coprime_self_add_right]; simp
  have xd : X∣C^r := twice ▸ dvd_add (dvd_pow_self _ rr.ne_zero) (dvd_pow_self _ rr.ne_zero)
  have one := Nat.eq_one_of_dvd_coprimes (cop.pow_right r) dvd_rfl xd
  rw [one,one_pow,show C=2 by omega] at twice
  have large := Nat.pow_le_pow_right (by decide : 0<2) rr.two_le
  omega

/-- Pairwise coprimality with the output follows from primitive positive
input powers, so the two-root obstruction only needs primitive inputs. -/
theorem mixed_prime_power_base_roots_impossible {A B C X Y i j r : ℕ}
    (pa : IsPrimePow A) (pb : IsPrimePow B) (ix : 0 < i) (jy : 0 < j) (ab : A.Coprime B)
    (xp : 0<X) (yp : 0<Y) (rr : r.Prime) (od : Odd r)
    (rx : X^r=A^i) (ry : Y^r=B^j) : A^i+B^j≠C^r := by
  intro eq
  have cop {a b c m n : ℕ} (co : a.Coprime b) (mp : 0 < m) (power : a^m+b^n=c^r) : a.Coprime c := by
    by_contra bad
    obtain ⟨q,qq,da,dc⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have left := da.trans (dvd_pow_self a mp.ne')
    have both : q∣a^m+b^n := power ▸ dc.trans (dvd_pow_self c rr.ne_zero)
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt da (qq.dvd_of_dvd_pow ((Nat.dvd_add_right left).mp both))) co
  exact mixed_prime_power_root_pair_impossible pa pb (cop ab ix eq)
    (cop ab.symm jy ((Nat.add_comm _ _).trans eq)) xp yp rr od rx ry eq

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- A prime-power residue class cannot become an r-th power by raising
to any exponent prime to the prime r. -/
private theorem nonresidue_forces_exponent {K : Type*} [Field K] {a c : K} {m r : ℕ}
    (rr : r.Prime) (bad : ¬∃ x : K, x^r=a) (eq : a^m=c^r) : r∣m := by
  by_contra no
  have co := (rr.coprime_iff_not_dvd.mpr no).symm
  obtain ⟨x,h,_⟩ := (pow_eq_pow_iff_of_coprime co).mp eq
  exact bad ⟨x,h.symm⟩

/-- Reducing a two-prime sum on its opposite supports simultaneously
forces both exponents to contain the output prime exponent. -/
theorem two_prime_power_nonresidues_force_exponents {p q m n C r : ℕ}
    (pp : p.Prime) (qq : q.Prime) (rr : r.Prime) (mp : 0 < m) (np : 0 < n)
    (qnr : ¬∃ x : ZMod p, x^r=(q:ZMod p)) (pnr : ¬∃ x : ZMod q, x^r=(p:ZMod q))
    (eq : p^m+q^n=C^r) : r∣m ∧ r∣n := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact q.Prime := ⟨qq⟩
  constructor
  · apply nonresidue_forces_exponent rr pnr (c:=(C:ZMod q))
    simpa only [Nat.cast_add,Nat.cast_pow,ZMod.natCast_self,zero_pow np.ne',add_zero] using
      congrArg (fun x:ℕ => (x:ZMod q)) eq
  · apply nonresidue_forces_exponent rr qnr (c:=(C:ZMod p))
    simpa only [Nat.cast_add,Nat.cast_pow,ZMod.natCast_self,zero_pow mp.ne',zero_add] using
      congrArg (fun x:ℕ => (x:ZMod p)) eq

private theorem fermat_nonresidue {q r d : ℕ} [Fact q.Prime] (a : ZMod q)
    (an : a≠0) (index : r*d=q-1) (character : a^d≠1) : ¬∃ x : ZMod q, x^r=a := by
  rintro ⟨x,root⟩
  have xn : x≠0 := by
    intro zero
    by_cases rr : r=0
    · rw [rr,pow_zero] at root
      exact character (by rw [←root,one_pow])
    · exact an (by rw [←root,zero,zero_pow rr])
  exact character (by rw [←root,←pow_mul,index,ZMod.pow_card_sub_one_eq_one xn])

/-- Multiplicative-character certificates for the two complementary
prime inputs. Their values are 4 modulo 23 and 59 modulo 67. -/
theorem mutual_nonresidues_23_67_eleven :
    (¬∃ x : ZMod 23, x^11=67) ∧ (¬∃ x : ZMod 67, x^11=23) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Fact (Nat.Prime 67) := ⟨by decide⟩
  have char23 : (67:ZMod 23)^2=4 := by decide
  have char67 : (23:ZMod 67)^6=59 := by decide
  exact ⟨fermat_nonresidue (67:ZMod 23) (by decide) (d:=2) (by decide)
       (by rw [char23]; decide),
    fermat_nonresidue (23:ZMod 67) (by decide) (d:=6) (by decide)
       (by rw [char67]; decide)⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- If the two prime bases are mutual power nonresidues, no positive
input exponents can make their sum a power of the specified odd prime degree. -/
theorem mutual_nonresidue_prime_powers_excluded {p q m n C r : ℕ}
    (pp : p.Prime) (qq : q.Prime) (rr : r.Prime) (od : Odd r)
    (mp : 0 < m) (np : 0 < n) (qnr : ¬ ∃ x : ZMod p, x^r=(q:ZMod p))
    (pnr : ¬ ∃ x : ZMod q, x^r=(p:ZMod q)) : p^m+q^n ≠ C^r := by
  intro eq
  obtain ⟨⟨a,ma⟩,⟨b,nb⟩⟩ := two_prime_power_nonresidues_force_exponents pp qq rr mp np qnr pnr eq
  have ne : p ≠ q := by
    rintro rfl
    exact qnr ⟨0,by simp [rr.ne_zero]⟩
  have isp {s : ℕ} (sp : s.Prime) : IsPrimePow s :=
    (isPrimePow_nat_iff s).mpr ⟨s,1,sp,by decide,pow_one s⟩
  exact mixed_prime_power_base_roots_impossible (isp pp) (isp qq) mp np
    (pp.coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq pp qq).mp h)))
    (pow_pos pp.pos a) (pow_pos qq.pos b) rr od
    (by rw [←pow_mul,ma,Nat.mul_comm a r]) (by rw [←pow_mul,nb,Nat.mul_comm b r]) eq

/-- This exclusion also applies to any output degree divisible by the
specified odd prime. -/
theorem mutual_nonresidue_prime_powers_exclude_multiple {p q m n C r e : ℕ}
    (pp : p.Prime) (qq : q.Prime) (rr : r.Prime) (od : Odd r)
    (mp : 0 < m) (np : 0 < n) (qnr : ¬ ∃ x : ZMod p, x^r=(q:ZMod p))
    (pnr : ¬ ∃ x : ZMod q, x^r=(p:ZMod q)) (re : r ∣ e) : p^m+q^n ≠ C^e := by
  obtain ⟨k,rfl⟩ := re
  rw [Nat.mul_comm r k,pow_mul]
  exact mutual_nonresidue_prime_powers_excluded pp qq rr od mp np qnr pnr

/-- No sum from these two prime supports is an eleventh power, for
any pair of strictly positive input exponents. -/
theorem powers_of_23_and_67_ne_eleventh {m n C : ℕ} (mp : 0 < m) (np : 0 < n) :
    23^m + 67^n ≠ C^11 := by
  obtain ⟨a,b⟩ := mutual_nonresidues_23_67_eleven
  exact mutual_nonresidue_prime_powers_excluded (by decide) (by decide)
    (by decide) (by decide) mp np a b

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R2.H3 := by
  intro p q m n C r e pp qq rr odd mp np qnr pnr re
  exact BealLayers.LocalGlobal.mutual_nonresidue_prime_powers_exclude_multiple pp qq rr odd mp np qnr pnr re
