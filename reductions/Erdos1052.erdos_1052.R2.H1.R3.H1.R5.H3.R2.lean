import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5
import Mathlib

/-! Reduce the rough-exponent count to two cases. Each case compares with the whole source exponent `e`.
In `H1`, every full-order recipient prime `r` of the source satisfies `e^a < r`.
In `H2`, one full-order recipient prime `r` divides `p^e+1` with multiplicity above `e^b`, and `r^(e^b) < p`.
The proof counts the other sources. Each has a full-order recipient `r ≤ e^a` and all multiplicities at most `e^b`.
At most `4a(4ab+1)J^2` such sources have a large exponent. The source primes and the exponents are otherwise free.
The count uses products of powers of many distinct primes in the cyclic units modulo an odd prime power. -/

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R5.H3.R2
-- Credit: @jaredsaintaubin
-- uses note #228570
-- uses note #228571
-- uses note #228573
-- uses note #468700
-- uses note #475742

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5 (cyclo_order double_cyclo_dvd)

/-- A rough-exponent source whose full-order recipient primes all exceed a chosen power
of the whole source exponent. -/
def H1 : Prop :=
  ∀ J : ℕ, ∃ a M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      (∃ l ∈ (n.factorization p).primeFactors, M + 2 < l) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → (n.factorization p) ^ a < r) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → r ∈ E)) → P.card ≤ C

/-- A single full-order recipient divides the successor with multiplicity larger than a power
of the whole source exponent. A corresponding power of that recipient lies below the source prime. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ b M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      (∃ l ∈ (n.factorization p).primeFactors, M + 2 < l ∧
        (∃ r : ℕ, r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
          orderOf (p : ZMod r) = 2 * n.factorization p ∧ (n.factorization p) ^ b < (p ^ n.factorization p + 1).factorization r ∧
            r ^ ((n.factorization p) ^ b) < p)) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → r ∈ E)) → P.card ≤ C

-- The next two lemmas are from @futurum-dev in the merged sibling reduction R4.
theorem other_index_prime {z N p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r≠p)
    (hN : N≠0) (hpz : ¬p∣z) (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) (hrN : r∣N) :
    r<p := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=p) hrN
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
  rw [← cyclo_order hp hN hd] at hv
  have hpm : orderOf (z : ZMod p) ∣ p-1 := ZMod.orderOf_dvd_card_sub_one
    (mt (CharP.cast_eq_zero_iff _ _ _).1 hpz)
  have le := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) (hv.trans hpm)
  omega

theorem exceptional_once {z N p : ℕ} (hz : 1<z) (hN : 0<N)
    (hp : p.Prime) (ho : Odd p) (hpN : p∣N)
    (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) :
    ((eval (z:ℤ) (cyclotomic N ℤ)).natAbs).factorization p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let k := N/p
  have keq : k*p=N := Nat.div_mul_cancel hpN
  have hk : 0<k := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  have hklt : k<N := by rw [←keq]; exact lt_mul_of_one_lt_right hk hp.one_lt
  have hkdiv : k∣N := keq ▸ dvd_mul_right k p
  let x := z^k
  have hx : 1<x := one_lt_pow₀ hz hk.ne'
  have horder : orderOf (z:ZMod p) ∣ k := by
    rw [cyclo_order hp hN.ne' hd,← Nat.ordCompl_div_of_dvd hp hpN]
    exact Nat.ordCompl_dvd _ _
  have hxg : (x:ZMod p)=1 := by simpa [x] using (orderOf_dvd_iff_pow_eq_one.mp horder)
  have hsub : p∣x-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hx.le,Nat.cast_one,hxg,sub_self])
  have hxn : ¬ p∣x := fun h => by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact one_ne_zero (hxg ▸ this)
  have val := padicValNat.pow_sub_pow ho hx hsub hxn (n:=p) hp.ne_zero
  rw [one_pow,padicValNat_self] at val
  have D := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hkdiv,hklt⟩)
  have E := map_dvd (evalRingHom (z:ℤ)) D
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at E
  have ex1 : (z:ℤ)^k-1=((x-1:ℕ):ℤ) := by rw [Nat.cast_sub hx.le]; push_cast; rfl
  have ex2 : (z:ℤ)^N-1=((x^p-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (one_le_pow₀ hx.le),Nat.cast_one,←keq,pow_mul]
    push_cast
    rfl
  rw [ex1,ex2] at E
  have dd := Int.natAbs_dvd_natAbs.mpr E
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at dd
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have vpos : V≠0 := by
    have le := sub_one_lt_natAbs_cyclotomic_eval (n:=N) (q:=z) (by omega : 1<N) (by omega)
    change z-1<V at le; omega
  have xn : x^p-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hp.ne_zero)
  have g := (Nat.factorization_le_iff_dvd (mul_ne_zero (Nat.sub_ne_zero_of_lt hx) vpos) xn).mpr dd p
  rw [Nat.factorization_mul (Nat.sub_ne_zero_of_lt hx) vpos,Finsupp.add_apply] at g
  rw [Nat.factorization_def _ hp,Nat.factorization_def (x^p-1) hp,val] at g
  change V.factorization p ≤ 1
  omega

theorem oddCapacity {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (qp : q.Prime) (q2 : q≠2) :
    (∑p∈n.primeFactors,(p^n.factorization p+1).factorization q)=n.factorization q := by
  let a (p : ℕ):=p^n.factorization p+1
  obtain ⟨nz,prod⟩:=sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod nz.ne'] at prod
  have eq : (∏p∈n.primeFactors,a p)=2*n := by simpa only [a,Nat.add_comm 1] using prod
  have notdvd : ¬q∣2 := fun h=>q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)
  change (∑p∈n.primeFactors,(a p).factorization q)=_
  rw [←Nat.factorization_prod_apply (fun p (_ : p∈n.primeFactors)=>by dsimp [a]; omega),eq,
    Nat.factorization_mul (by decide) nz.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd notdvd,zero_add]

theorem valueDvd {p e : ℕ} (pp : 1<p) (ep : 0<e) : (eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs∣p^e+1 :=
  double_cyclo_dvd ep pp

theorem valuePos {p e : ℕ} (pp : 1<p) (ep : 0<e) : 0<(eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs :=
  Nat.pos_of_dvd_of_pos (valueDvd pp ep) (Nat.succ_pos _)

theorem imprimitiveOnce {p e r : ℕ} (pp:p.Prime) (p2:p≠2) (e2:2≤e) (rp:r.Prime)
    (ix:r∣2*e) : ((eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs).factorization r≤1 := by
  by_cases dv:r∣(eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs
  · by_cases r2:r=2
    · subst r
      have even : Even e := by
        by_contra neg
        have od := Nat.not_even_iff_odd.mp neg
        obtain ⟨l,lp,ld⟩:=Nat.exists_prime_and_dvd (by omega : e≠1)
        have l2 : l≠2 := fun h=>od.not_two_dvd_nat (h ▸ ld)
        have bad:=other_index_prime Nat.prime_two lp l2 (by positivity : 2*e≠0)
          (pp.odd_of_ne_two p2).not_two_dvd_nat dv (ld.trans (dvd_mul_left e 2))
        exact (Nat.not_lt.mpr lp.two_le) bad
      obtain ⟨k,hk⟩:=even
      have not4 : ¬4∣p^e+1 := by
        intro h
        have z:((p^e+1:ℕ):ZMod 4)=0 := (ZMod.natCast_eq_zero_iff ..).mpr h
        rw [hk,pow_add] at z
        push_cast at z
        have sq : ∀u : ZMod 4,u*u+1≠0 := by decide
        exact sq _ z
      have no : ¬2^2∣(eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs := fun h=>not4 (h.trans (valueDvd pp.one_lt (by omega)))
      have h:=mt (Nat.prime_two.pow_dvd_iff_le_factorization (valuePos pp.one_lt (by omega)).ne').mpr no
      omega
    · exact exceptional_once pp.one_lt (by positivity : 0<2*e) rp (rp.odd_of_ne_two r2) ix dv
  · rw [Nat.factorization_eq_zero_of_not_dvd dv]
    exact Nat.zero_le _

theorem largestMem {N : ℕ} (non : N.primeFactors.Nonempty) : (N.primeFactors.sup id)∈N.primeFactors := by
  obtain ⟨l,lm,m⟩:=N.primeFactors.exists_max_image id non
  have eq : (N.primeFactors.sup id)=l := le_antisymm (Finset.sup_le (fun q hq=>m q hq)) (Finset.le_sup (f:=id) lm)
  exact eq ▸ lm

theorem maxImprimitive {p e r : ℕ} (pp:p.Prime) (e2:2≤e) (rp:r.Prime)
    (ix:r∣2*e) (dv:r∣(eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs) : r=((2 * e).primeFactors.sup id) := by
  have nz : 2*e≠0 := by positivity
  have sup := dv.trans (valueDvd pp.one_lt (by omega))
  have no:¬r∣p := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self _ (by omega : e≠0)))).mp sup)
  apply le_antisymm (Finset.le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨rp,ix,nz⟩))
  apply Finset.sup_le
  intro q hq
  by_cases eq:q=r
  · exact eq.le
  · exact (other_index_prime rp (Nat.prime_of_mem_primeFactors hq) eq nz no dv (Nat.dvd_of_mem_primeFactors hq)).le

theorem primitiveMaxBudget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P E : Finset ℕ)
    (ps:P⊆(n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1))) (closed : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → r∈E) :
    (∏p∈P,(eval (p : ℤ) (cyclotomic (2 * n.factorization p) ℤ)).natAbs) ∣
      (∏p∈P,((2 * n.factorization p).primeFactors.sup id))*(∏r∈E∩(n.primeFactors.erase 2),r^(n.factorization r)) := by
  classical
  let T:=E∩(n.primeFactors.erase 2)
  let f (p : ℕ):=(eval (p : ℤ) (cyclotomic (2 * n.factorization p) ℤ)).natAbs
  let W:=∏p∈P,f p
  let I:=∏p∈P,((2 * n.factorization p).primeFactors.sup id)
  let Z:=∏r∈T,r^(n.factorization r)
  have data' (p : ℕ) (hp:p∈P) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ 2≤n.factorization p := by
    obtain ⟨mem,p2,er⟩:=Finset.mem_filter.mp (ps hp)
    have pp:=Nat.prime_of_mem_primeFactors mem
    have ep:=pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    exact ⟨mem,pp,p2,by omega⟩
  have fp (p : ℕ) (hp:p∈P) : 0<f p := valuePos (data' p hp).2.1.one_lt (by have:=(data' p hp).2.2.2; omega)
  have ip (p : ℕ) (hp:p∈P) : 0< ((2 * n.factorization p).primeFactors.sup id) := by
    have h:=(data' p hp).2.2.2
    have hm : 2∈(2*n.factorization p).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,by positivity⟩
    exact lt_of_lt_of_le (by decide : 0<2) (Finset.le_sup (f:=id) hm)
  have wp : 0<W := Finset.prod_pos fp
  have iz : 0<I := Finset.prod_pos ip
  have zp : 0<Z := Finset.prod_pos (fun r hr=>pow_pos (Nat.prime_of_mem_primeFactors
    (Finset.mem_erase.mp (Finset.mem_inter.mp hr).2).2).pos _)
  change W∣I*Z
  rw [←Nat.factorization_le_iff_dvd wp.ne' (Nat.mul_pos iz zp).ne']
  intro r
  rw [Nat.factorization_mul iz.ne' zp.ne',Finsupp.add_apply]
  by_cases rp:r.Prime
  · by_cases rt:r∈T
    · obtain ⟨_,r2,rn⟩:=show r∈E ∧ r≠2 ∧ r∈n.primeFactors from
        ⟨(Finset.mem_inter.mp rt).1,Finset.mem_erase.mp (Finset.mem_inter.mp rt).2⟩
      have y : W.factorization r ≤ n.factorization r := by
        dsimp only [W]
        rw [Nat.factorization_prod_apply (fun p hp=>(fp p hp).ne'),←oddCapacity hn rp r2]
        apply (Finset.sum_le_sum (g:=fun p=>(p^n.factorization p+1).factorization r) (fun p hp=>?_)).trans
          (Finset.sum_le_sum_of_subset (show P⊆n.primeFactors from fun p hp=>(data' p hp).1))
        have d:=(data' p hp)
        exact (Nat.factorization_le_iff_dvd (fp p hp).ne' (Nat.succ_ne_zero _)).mpr (valueDvd d.2.1.one_lt (by omega)) r
      have hz : r^(n.factorization r)∣Z := Finset.dvd_prod_of_mem (fun x=>x^(n.factorization x)) rt
      have b:=(rp.pow_dvd_iff_le_factorization zp.ne').mp hz
      omega
    · have point (p : ℕ) (hp:p∈P) : (f p).factorization r≤(((2 * n.factorization p).primeFactors.sup id)).factorization r := by
        by_cases dv:r∣f p
        · obtain ⟨pm,pp,p2,pe⟩:=data' p hp
          have ix : r∣2*n.factorization p := by
            by_contra nd
            have r2 : r≠2 := fun h=>nd (h ▸ dvd_mul_right ..)
            have suc:=dv.trans (valueDvd pp.one_lt (by omega : 0<n.factorization p))
            have cc:=oddCapacity hn rp r2
            have pos : 0<(p^n.factorization p+1).factorization r := rp.factorization_pos_of_dvd (Nat.succ_ne_zero _) suc
            have w:=(Finset.single_le_sum (f:=fun a : ℕ=>(a^n.factorization a+1).factorization r) (fun _ _=>Nat.zero_le _) pm)
            rw [cc] at w
            have rn : r∈n.primeFactors := by
              rw [←Nat.support_factorization,Finsupp.mem_support_iff]
              exact (pos.trans_le w).ne'
            have ord:=cyclo_order rp (by omega : 2*n.factorization p≠0) dv
            rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ rp).mpr (Or.inr nd)] at ord
            exact rt (Finset.mem_inter.mpr ⟨closed p hp r ⟨rn,r2,suc,ord⟩,Finset.mem_erase.mpr ⟨r2,rn⟩⟩)
          have m:=maxImprimitive pp pe rp ix dv
          rw [←m,rp.factorization_self]
          exact imprimitiveOnce pp p2 pe rp ix
        · rw [Nat.factorization_eq_zero_of_not_dvd dv]
          exact Nat.zero_le _
      have y : W.factorization r≤I.factorization r := by
        dsimp only [W,I]
        rw [Nat.factorization_prod_apply (fun p hp=>(fp p hp).ne'),Nat.factorization_prod_apply (fun p hp=>(ip p hp).ne')]
        exact Finset.sum_le_sum point
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ rp]
    exact Nat.zero_le _

theorem sqLeFourTwo (r : ℕ) : r^2≤4*2^(r-1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    by_cases low:r≤2
    · interval_cases r <;> decide
    · have h : (r+1)^2≤2*r^2 := by nlinarith only [show 3≤r by omega,Nat.zero_le ((r-3)*(r-3)),Nat.mul_le_mul_left r (show 3≤r by omega)]
      have eq : r-1+1=r := by omega
      calc
        (r+1)^2 ≤ 2*r^2 := h
        _ ≤ 2*(4*2^(r-1)) := Nat.mul_le_mul_left _ ih
        _ = 4*2^((r+1)-1) := by simp only [Nat.add_sub_cancel]; nth_rw 2 [←eq]; rw [pow_succ]; ring

theorem indexCost {p e : ℕ} (p3 : 3≤p) (ep : 0<e) :
    (((2 * e).primeFactors.sup id))^2≤4*(p-1)^(2*e).totient := by
  let N:=2*e
  have nz : N≠0 := by dsimp [N]; positivity
  have two : 2∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,nz⟩
  have mem:=largestMem ⟨2,two⟩
  have pr:=Nat.prime_of_mem_primeFactors mem
  have dv:=Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors mem)
  rw [Nat.totient_prime pr] at dv
  have low:=Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero nz)) dv
  have powers : 2^((N.primeFactors.sup id)-1)≤(p-1)^N.totient :=
    (Nat.pow_le_pow_right (by decide : 0<2) low).trans (Nat.pow_le_pow_left (by omega) _)
  exact (sqLeFourTwo ((N.primeFactors.sup id))).trans (Nat.mul_le_mul_left 4 powers)

theorem heavyRecipient {n p G J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mem : p∈(n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1)))
    (E : Finset ℕ) (cap : E.card ≤ J) (closed : ∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → r∈E)
    (density : n.factorization p ≤ G*(2*n.factorization p).totient) :
    ∃r∈E, r.Prime ∧ r≠2 ∧ ∃k : ℕ, 0<k ∧ r^k∣p^(n.factorization p)+1 ∧
      p^(n.factorization p)≤(r^k)^(8*G*J) := by
  classical
  let e := n.factorization p
  let I := ((2 * e).primeFactors.sup id)
  let V := (eval (p : ℤ) (cyclotomic (2 * e) ℤ)).natAbs
  let T := E∩n.primeFactors.erase 2
  let Z := ∏r∈T,r^(n.factorization r)
  let W := V.gcd Z
  let t := (2*e).totient
  let basePower := (p-1)^t
  obtain ⟨pn,p2,er⟩ := Finset.mem_filter.mp mem
  have pp := Nat.prime_of_mem_primeFactors pn
  have ep : 0<e := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)
  have e2 : 2≤e := by change e≠1 at er; omega
  have p3 : 3≤p := by have := pp.two_le; omega
  have nz : 0<2*e := by omega
  have tp : 0<t := Nat.totient_pos.mpr nz
  have t2 : 2≤t := by
    obtain ⟨i,hi⟩ := Nat.totient_even (by omega : 2 < 2*e)
    change t=i+i at hi
    omega
  have x4 : 4≤basePower := (Nat.pow_le_pow_left (by omega : 2≤p-1) 2).trans (Nat.pow_le_pow_right (by omega) t2)
  have cost : I^2≤4*basePower := indexCost p3 ep
  have growth : basePower<V := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=p) (by omega : 1<2*e) (by omega)
  have zp : 0<Z := Finset.prod_pos fun r hr=>pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_inter.mp hr).2).2).pos _
  have vp : 0<V := (Nat.zero_le _).trans_lt growth
  have wp : 0<W := Nat.gcd_pos_of_pos_left _ vp
  have loc := primitiveMaxBudget hn {p} E (Finset.singleton_subset_iff.mpr mem) (by simpa using closed)
  simp only [Finset.prod_singleton] at loc
  have bounded : V∣I*W := dvd_mul_gcd_of_dvd_mul loc
  have ip : 0<I := by
    have two : 2∈(2*e).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,nz.ne'⟩
    exact lt_of_lt_of_le (by decide : 0<2) (Finset.le_sup (f:=id) two)
  have le := Nat.le_of_dvd (Nat.mul_pos ip wp) bounded
  have xlt : basePower<4*W^2 := by
    have sq := Nat.pow_lt_pow_left (growth.trans_le le) (by decide : 2≠0)
    rw [mul_pow] at sq
    have c := Nat.mul_le_mul_right (W^2) cost
    by_contra! bad
    have d := Nat.mul_le_mul_left basePower bad
    nlinarith only [sq,c,d]
  have wlarge : 1<W := by
    by_contra! tiny
    have eq : W=1 := by omega
    rw [eq] at xlt
    omega
  have xpow : basePower≤W^4 := by
    apply xlt.le.trans
    rw [show W^4=W^2*W^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2≤W) 2)
  have support : W.primeFactors ⊆ T := by
    intro r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have dz : r∣Z := (Nat.dvd_of_mem_primeFactors hr).trans (Nat.gcd_dvd_right V Z)
    obtain ⟨s,hs,sd⟩ := (Prime.dvd_finsetProd_iff rp.prime _).mp dz
    have sp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_inter.mp hs).2).2
    exact (show r=s from (Nat.prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow sd)) ▸ hs
  have sz : W.primeFactors.card ≤ J := (Finset.card_le_card (support.trans Finset.inter_subset_left)).trans cap
  have minmem : W.minFac∈W.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,wp.ne'⟩
  obtain ⟨r,hr,top⟩ := W.primeFactors.exists_max_image (fun r=>r^W.factorization r) ⟨_,minmem⟩
  let k := W.factorization r
  have rp := Nat.prime_of_mem_primeFactors hr
  have kp : 0<k := rp.factorization_pos_of_dvd wp.ne' (Nat.dvd_of_mem_primeFactors hr)
  have wtop : W≤(r^k)^J := calc
    W = ∏s∈W.primeFactors,s^W.factorization s := Nat.prod_primeFactors_pow_factorization wp.ne'
    _ ≤ ∏_s∈W.primeFactors,r^k := Finset.prod_le_prod' top
    _ ≤ _ := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right (pow_pos rp.pos _) sz
  have sd := (rp.pow_dvd_iff_le_factorization wp.ne').mpr (le_refl k)
  refine ⟨r,(Finset.mem_inter.mp (support hr)).1,rp,(Finset.mem_erase.mp (Finset.mem_inter.mp (support hr)).2).1,
    k,kp,(sd.trans (Nat.gcd_dvd_left V Z)).trans (valueDvd pp.one_lt ep),?_⟩
  have pb : p≤(p-1)^2 := by
    have eq : p=p-1+1 := by omega
    nlinarith [Nat.mul_le_mul (by omega : 2≤p-1) (show p-1≤p-1 from le_rfl)]
  change p^e≤_
  calc
    p^e ≤ ((p-1)^2)^(G*t) := (Nat.pow_le_pow_left pb e).trans (Nat.pow_le_pow_right (pow_pos (by omega : 0<p-1) 2) density)
    _ = basePower^(2*G) := by dsimp [basePower]; rw [←pow_mul,←pow_mul]; congr 1; ring
    _ ≤ (W^4)^(2*G) := Nat.pow_le_pow_left xpow _
    _ ≤ (((r^k)^J)^4)^(2*G) := Nat.pow_le_pow_left (Nat.pow_le_pow_left wtop _) _
    _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring

private theorem products (S : Finset ℕ) (two : ∀p∈S,2≤p) :
    (∏p∈S,p) ≤ (S.card+1)*(∏p∈S,(p-1)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S gt ih =>
    have ps := two p (Finset.mem_insert_self ..)
    have no : p∉S := fun hp=>(lt_irrefl p) (gt p hp)
    have base := ih (fun x hx=>two x (Finset.mem_insert_of_mem hx))
    have sub : S⊆Finset.Ico 2 p := fun x hx=>
      Finset.mem_Ico.mpr ⟨two x (Finset.mem_insert_of_mem hx),gt x hx⟩
    have count := Finset.card_le_card sub
    rw [Nat.card_Ico] at count
    have e : p-1+1=p := by omega
    have step : p*(S.card+1) ≤ (S.card+1+1)*(p-1) := by
      rw [←e] at count ⊢
      simp only [Nat.add_sub_cancel] at count ⊢
      nlinarith only [show S.card+1≤p-1 by omega]
    rw [Finset.card_insert_of_notMem no,Finset.prod_insert no,Finset.prod_insert no]
    exact (Nat.mul_le_mul_left p base).trans (by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (∏x∈S,(x-1)) step)

theorem totientLoss {m : ℕ} (mp : 0 < m) : m≤(Nat.log 2 m+1)*m.totient := by
  let S := m.primeFactors
  have prime (q : ℕ) (hq : q∈S) := Nat.prime_of_mem_primeFactors hq
  have rad := Nat.le_of_dvd mp (Nat.prod_primeFactors_dvd m)
  have a := Finset.prod_le_prod' (s:=S) (f:=fun _=>2) (g:=id) (fun q hq=>(prime q hq).two_le)
  rw [Finset.prod_const] at a
  have low : 2^S.card ≤ m := a.trans rad
  have count := Nat.le_log_of_pow_le (by decide : 1<2) low
  have fact := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  rw [Nat.totient_eq_div_primeFactors_mul]
  calc
    m = (m/(∏q∈S,q))*(∏q∈S,q) := fact.symm
    _ ≤ (m/(∏q∈S,q))*((S.card+1)*(∏q∈S,(q-1))) :=
      Nat.mul_le_mul_left _ (products S (fun q hq=>(prime q hq).two_le))
    _ ≤ _ := by
      change _ ≤ (Nat.log 2 m+1)*((m/(∏q∈S,q))*(∏q∈S,(q-1)))
      rw [Nat.mul_left_comm (Nat.log 2 m+1)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right count 1))

private theorem orderDvdPred {n p r : ℕ} (edge : (r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p)) :
    2*n.factorization p ∣ r-1 := by
  have rp := Nat.prime_of_mem_primeFactors edge.1
  let : Fact r.Prime := ⟨rp⟩
  have ep : n.factorization p≠0 := by
    intro z
    have dv := edge.2.2.1
    rw [z,pow_zero] at dv
    exact edge.2.1 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  have nr : ¬r∣p := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self p ep))).mp edge.2.2.1)
  rw [←edge.2.2.2]
  exact ZMod.orderOf_dvd_card_sub_one (fun z=>nr ((ZMod.natCast_eq_zero_iff ..).mp z))

/-- A valuation larger than the square of the source exponent bound forces
the source prime above a high power of its recipient. -/
theorem sourceAboveRecipient {p r e t : ℕ} (rp : r.Prime) (rOdd : r ≠ 2) (bounded : e ≤ t)
    (deep : t^2 < (p^e+1).factorization r) : r^t < p := by
  by_contra! small
  have dv := (rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (p^e))).mpr
    (show t^2+1 ≤ (p^e+1).factorization r by omega)
  have lower := Nat.le_of_dvd (Nat.succ_pos _) dv
  have upper : p^e ≤ r^(t^2) := by
    apply (Nat.pow_le_pow_left small e).trans
    rw [←pow_mul, pow_two]
    exact Nat.pow_le_pow_right rp.pos (Nat.mul_le_mul_left _ bounded)
  rw [pow_succ] at lower
  have three : 3 ≤ r := by have := rp.two_le; omega
  have mult := Nat.mul_le_mul_left (r^(t^2)) three
  have one : 0 < r^(t^2) := pow_pos rp.pos _
  omega

/-- If every source has multiplicative order dividing L modulo r^k, too many
small products force their largest product to reach the modulus. -/
theorem multiBox {r k L A : ℕ} (U : Finset ℕ) (e : ℕ → ℕ)
    (prime : ∀ p ∈ U, p.Prime) (rp : r.Prime) (rOdd : r≠2) (kp : 0<k) (lp : 0<L)
    (positive : ∀ p ∈ U, 0 < e p) (dv : ∀ p ∈ U, r^k ∣ p^(e p)+1)
    (common : ∀ p ∈ U, 2*e p ∣ L) (room : L < (A+1)^U.card) :
    r^k ≤ ∏ p ∈ U, p^A := by
  classical
  by_contra! small
  let M := r^k
  let : NeZero M := ⟨(pow_pos rp.pos k).ne'⟩
  let : IsCyclic (ZMod M)ˣ := ZMod.isCyclic_units_of_prime_pow r rp rOdd k
  have cop (p : U) : p.val.Coprime M := by
    have no : ¬ r ∣ p.val := by
      intro h
      have bad := (dvd_pow_self r kp.ne').trans (dv p p.property)
      exact rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self _ (positive p p.property).ne'))).mp bad)
    exact (rp.coprime_iff_not_dvd.mpr no).symm.pow_right _
  let u (p : U) := ZMod.unitOfCoprime p.val (cop p)
  have root (p : U) : (u p)^L = 1 := by
    have hd := (ZMod.natCast_eq_zero_iff ..).mpr (dv p p.property)
    change (((p.val)^(e p)+1:ℕ):ZMod M) = 0 at hd
    push_cast at hd
    have neg : (p.val:ZMod M)^(e p) = -1 := eq_neg_of_add_eq_zero_left hd
    have eqn : (u p)^(2 * e p) = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_one]
      rw [mul_comm, pow_mul, neg]
      norm_num
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one eqn).trans (common p p.property))
  let I := U → Fin (A+1)
  let z (x : I) := ∏p : U, (u p)^(x p).val
  let v (x : I) := ∏p : U, p.val^(x p).val
  have bound (x : I) : v x < M := by
    apply lt_of_le_of_lt _ small
    calc
      _ ≤ ∏p : U, p.val^A := Finset.prod_le_prod' (fun p _ => Nat.pow_le_pow_right (prime p p.property).pos (by have := (x p).isLt; omega))
      _ = _ := Finset.prod_attach U (fun p => p^A)
  have evaluate (x : I) : ((z x).val : ZMod M) = (v x : ℕ) := by
    simp [z,v,u]
  have read (x : I) (p : U) : (v x).factorization p.val = (x p).val := by
    dsimp [v]
    rw [Nat.factorization_prod_apply (fun (i : U) _ => (pow_pos (prime i i.property).pos _).ne')]
    have term (i : U) : (i.val^(x i).val).factorization p.val =
        if i=p then (x p).val else 0 := by
      split_ifs with h
      · subst i
        exact Nat.factorization_pow_self (prime p p.property)
      · have ne : i.val ≠ p.val := fun eq => h (Subtype.ext eq)
        simp [(prime i i.property).factorization_pow, ne]
    simp_rw [term]
    simp
  let T := Finset.univ.filter (fun w : (ZMod M)ˣ => w^L=1)
  have maps : Set.MapsTo z (Finset.univ : Finset I) T := by
    intro x _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [z]
    rw [←Finset.prod_pow]
    exact Finset.prod_eq_one (fun p _ => by rw [←pow_mul,mul_comm,pow_mul,root,one_pow])
  have inj : Set.InjOn z (Finset.univ : Finset I) := by
    intro x _ y _ equal
    have he := congrArg Units.val equal
    rw [evaluate,evaluate] at he
    have mo := (ZMod.natCast_eq_natCast_iff ..).mp he
    change v x % M = v y % M at mo
    rw [Nat.mod_eq_of_lt (bound x),Nat.mod_eq_of_lt (bound y)] at mo
    funext p
    exact Fin.ext ((read x p).symm.trans ((congrArg (fun t : ℕ=>t.factorization p.val) mo).trans (read y p)))
  have card := Finset.card_le_card_of_injOn z maps inj
  have top : T.card ≤ L := IsCyclic.card_pow_eq_one_le lp
  exact (Nat.not_le_of_lt room) (by simpa [I] using card.trans top)

/-- If each source power is at most the H-th power of the modulus, a box whose side is
a fixed fraction of every source exponent has at most L points. -/
theorem rankVolume {r k L A H : ℕ} (U : Finset ℕ) (e : ℕ → ℕ)
    (prime : ∀ p ∈ U, p.Prime) (rp : r.Prime) (rOdd : r≠2) (kp : 0<k) (lp : 0<L)
    (positive : ∀ p ∈ U, 0 < e p) (dv : ∀ p ∈ U, r^k ∣ p^(e p)+1)
    (common : ∀ p ∈ U, 2*e p ∣ L) (hp : 0<H)
    (power : ∀ p ∈ U, p^(e p) ≤ (r^k)^H)
    (side : ∀ p ∈ U, A*((U.card+1)*H) ≤ e p) :
    (A+1)^U.card ≤ L := by
  by_contra! room
  have lower := multiBox U e prime rp rOdd kp lp positive dv common room
  let C := (U.card+1)*H
  have pm : 1 < r^k := Nat.one_lt_pow kp.ne' rp.one_lt
  have cap : H*U.card < C := by
    dsimp [C]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm U.card H]
    omega
  have upper : (∏p∈U,p^A)^C ≤ (r^k)^(H*U.card) := calc
    _ = ∏p∈U,p^(A*C) := by simp only [Finset.prod_pow, pow_mul]
    _ ≤ ∏_p∈U,(r^k)^H := Finset.prod_le_prod' (fun p h =>
      (Nat.pow_le_pow_right (prime p h).pos (side p h)).trans (power p h))
    _ = _ := by rw [Finset.prod_const,pow_mul]
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left lower C)) (upper.trans_lt (Nat.pow_lt_pow_right pm cap))

private theorem margin (t : ℕ) (lt : 16≤t) : 80*t*(2*t+1)^2 ≤ 4^t := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lt
  clear lt
  induction z with
  | zero => decide
  | succ z ih =>
    rw [show 16+(z+1)=(16+z)+1 by omega,pow_succ (4:ℕ)]
    apply le_trans _ (Nat.mul_le_mul_right 4 ih)
    nlinarith only [Nat.zero_le (z^2),Nat.zero_le (z^3),Nat.zero_le z]

/-- A class of sources with one common heavy recipient `s`, multiplicities `k` that differ
by a factor of at most `D`, and a common order bound `L` cannot fill a box of side `A`. -/
theorem classRoom {s L D H A : ℕ} (U : Finset ℕ) (e k : ℕ → ℕ)
    (prime : ∀p∈U,p.Prime) (sp : s.Prime) (sOdd : s≠2) (lp : 0<L) (non : U.Nonempty)
    (positive : ∀p∈U,0<e p) (kp : ∀p∈U,0<k p)
    (dv : ∀p∈U,s^(k p)∣p^(e p)+1) (common : ∀p∈U,2*e p∣L)
    (dpos : 0<D) (hpos : 0<H)
    (power : ∀p∈U,p^(e p)≤(s^(k p))^H)
    (comparable : ∀p∈U,∀q∈U,k p≤D*k q)
    (side : ∀p∈U,A*((U.card+1)*(D*H))≤e p) :
    (A+1)^U.card ≤ L := by
  obtain ⟨p₀,h₀,least⟩ := U.exists_min_image k non
  apply rankVolume (r:=s) (k:=k p₀) (H:=D*H) U e prime sp sOdd (kp p₀ h₀) lp
    positive (fun p hp=>(pow_dvd_pow s (least p hp)).trans (dv p hp)) common (Nat.mul_pos dpos hpos) _ side
  intro p hp
  apply (power p hp).trans
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right sp.pos
  calc
    k p*H ≤ (D*k p₀)*H := Nat.mul_le_mul_right H (comparable p hp p₀ h₀)
    _ = k p₀*(D*H) := by ring

/-- The box of side `d/((4a+1)DH)` and dimension `4a` has at least `d^a` points. -/
private theorem roomArith {a J d : ℕ} (ap : 0<a) (jp : 0<J) (large : 16^(max 16 (a*J)) ≤ d) :
    d^a ≤ (d/((4*a+1)*(2^(Nat.log 16 d+1)*(8*(a*(4*Nat.log 16 d+4)+1)*J)))+1)^(4*a) := by
  let t := Nat.log 16 d
  let D := 2^(t+1)
  let H := 8*(a*(4*t+4)+1)*J
  let c := (4*a+1)*H
  let S := (4*a+1)*(D*H)
  change d^a ≤ (d/S+1)^(4*a)
  have lo : max 16 (a*J)≤t := Nat.le_log_of_pow_le (by decide) large
  have t16 : 16≤t := (le_max_left ..).trans lo
  have ajt : a*J≤t := (le_max_right ..).trans lo
  have at' : a≤t := (Nat.le_mul_of_pos_right a jp).trans ajt
  have dp : 0<d := lt_of_lt_of_le (pow_pos (by decide : 0<16) _) large
  have base : 16^t ≤ d := Nat.pow_log_le_self 16 dp.ne'
  have D4 : D^4 = 16*16^t := by
    dsimp only [D]
    rw [←pow_mul,show (t+1)*4=4*t+4 by ring,pow_add,pow_mul]
    norm_num
    ring
  have dpos : 0<D := pow_pos (by decide) _
  have hpos : 0<H := by dsimp only [H]; positivity
  have xpos : 0<S := by dsimp only [S]; positivity
  have twoC : 2*c ≤ 4^t := by
    apply le_trans _ (margin t t16)
    have one : (4*a+1)*J ≤ 5*t := by nlinarith only [ajt,Nat.le_mul_of_pos_left J ap]
    have two : a*(4*t+4)+1 ≤ (2*t+1)^2 := by nlinarith only [Nat.mul_le_mul_right (4*t+4) at']
    calc
      2*c = 16*((4*a+1)*J)*(a*(4*t+4)+1) := by dsimp only [c,H]; ring
      _ ≤ 16*(5*t)*(2*t+1)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left 16 one) two
      _ = _ := by ring
  have fourC : 4*c^2 ≤ d := calc
    4*c^2 = (2*c)^2 := by ring
    _ ≤ (4^t)^2 := Nat.pow_le_pow_left twoC 2
    _ = 16^t := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    _ ≤ d := base
  have x4 : S^4 ≤ d^3 := calc
    S^4 = c^4*D^4 := by dsimp only [S,c]; ring
    _ = (4*c^2)^2*16^t := by rw [D4]; ring
    _ ≤ d^2*d := Nat.mul_le_mul (Nat.pow_le_pow_left fourC 2) base
    _ = d^3 := by ring
  have step : d < (d/S+1)*S := (Nat.div_lt_iff_lt_mul xpos).mp (Nat.lt_succ_self _)
  have all : d^a*d^(3*a) ≤ (d/S+1)^(4*a)*d^(3*a) := calc
    d^a*d^(3*a) = d^(4*a) := by rw [←pow_add]; congr 1; ring
    _ ≤ ((d/S+1)*S)^(4*a) := Nat.pow_le_pow_left step.le _
    _ = (d/S+1)^(4*a)*(S^4)^a := by rw [mul_pow,←pow_mul]
    _ ≤ (d/S+1)^(4*a)*(d^3)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x4 a)
    _ = _ := by rw [←pow_mul]
  exact Nat.le_of_mul_le_mul_right all (pow_pos dp _)

/-- Sources that share one small full-order recipient `r`. The count is uniform in `r`. -/
theorem groupCount {n J a b r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ap : 0<a)
    (W E : Finset ℕ) (mem : W⊆(n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1))) (cap : E.card≤J)
    (closed : ∀p∈W,∀s,(s ∈ n.primeFactors ∧ s ≠ 2 ∧ s ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod s) = 2 * n.factorization p) → s∈E)
    (large : ∀p∈W,(16^(max 16 (a*J)))^a ≤ n.factorization p)
    (small : ∀p∈W,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) ∧ r≤(n.factorization p)^a)
    (depth : ∀p∈W,∀s,(s ∈ n.primeFactors ∧ s ≠ 2 ∧ s ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod s) = 2 * n.factorization p) →
      (p^n.factorization p+1).factorization s ≤ (n.factorization p)^b) :
    W.card ≤ 4*a*(J*(4*(a*b)+1)) := by
  classical
  by_cases non : W.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]
  obtain ⟨p₀,hp₀⟩ := non
  have rp := Nat.prime_of_mem_primeFactors (small p₀ hp₀).1.1
  have jp : 0<J := lt_of_lt_of_le (Finset.card_pos.mpr ⟨r,closed p₀ hp₀ r (small p₀ hp₀).1⟩) cap
  have existsRoot : ∃d : ℕ,r≤d^a := ⟨r,by simpa using Nat.pow_le_pow_right rp.pos ap⟩
  let d := Nat.find existsRoot
  have upper : r≤d^a := Nat.find_spec existsRoot
  let e := fun p=>n.factorization p
  have rpos : 0<r-1 := by have := rp.two_le; omega
  have dvdOrder (p : ℕ) (hp : p∈W) : 2*e p∣r-1 := orderDvdPred (small p hp).1
  have eLt (p : ℕ) (hp : p∈W) : e p<d^a := by
    have := Nat.le_of_dvd rpos (dvdOrder p hp)
    omega
  have dLe (p : ℕ) (hp : p∈W) : d≤e p := Nat.find_min' existsRoot (small p hp).2
  have dLarge : 16^(max 16 (a*J)) ≤ d :=
    ((Nat.pow_lt_pow_iff_left ap.ne').mp ((large p₀ hp₀).trans_lt (eLt p₀ hp₀))).le
  let t := Nat.log 16 d
  let D := 2^(t+1)
  let G := a*(4*t+4)+1
  let H := 8*G*J
  let B := 4*(a*b)+1
  let A := d/((4*a+1)*(D*H))
  have room : d^a ≤ (A+1)^(4*a) := roomArith ap jp dLarge
  have dHi : d<16^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1<16) d
  have D4 : D^4=16^(t+1) := by
    dsimp only [D]
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have db : 1<D := Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)
  have hpos : 0<H := by dsimp only [H,G]; positivity
  have prime (x : ℕ) (hx : x∈W) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1
  have pos (x : ℕ) (hx : x∈W) : 0<e x := (prime x hx).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1)
  have density (p : ℕ) (hp : p∈W) : e p ≤ G*(2*e p).totient := by
    have pos2 : 0<2*e p := by have := pos p hp; omega
    have h1 : e p<(16^(t+1))^a := (eLt p hp).trans (Nat.pow_lt_pow_left dHi ap.ne')
    have h2 : (16^(t+1))^a=2^(a*(4*t+4)) := by
      rw [show (16:ℕ)=2^4 by norm_num,←pow_mul,←pow_mul]
      congr 1
      ring
    rw [h2] at h1
    have lim : 2*e p<2^(a*(4*t+4)+1) := by rw [pow_succ]; omega
    have logBound := Nat.log_lt_of_lt_pow pos2.ne' lim
    exact (show e p≤2*e p by omega).trans ((totientLoss pos2).trans
      (Nat.mul_le_mul_right _ (by dsimp only [G]; omega)))
  have pick (p : ℕ) (hp : p∈W) : ∃s k : ℕ,s∈E ∧ s.Prime ∧ s≠2 ∧
      0<k ∧ s^k∣p^(e p)+1 ∧ p^(e p)≤(s^k)^H ∧ k<D^B := by
    let targets := E.filter (fun s=>(s ∈ n.primeFactors ∧ s ≠ 2 ∧ s ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod s) = 2 * n.factorization p))
    have covers (s : ℕ) (hs : (s ∈ n.primeFactors ∧ s ≠ 2 ∧ s ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod s) = 2 * n.factorization p)) : s∈targets :=
      Finset.mem_filter.mpr ⟨closed p hp s hs,hs⟩
    have cardTargets : targets.card≤J := (Finset.card_filter_le ..).trans cap
    obtain ⟨s,hs,sp,nt,k,kp,dv,sz⟩ :=
      heavyRecipient hn (mem hp) targets cardTargets covers (density p hp)
    obtain ⟨inE,edge⟩ := Finset.mem_filter.mp hs
    have count := (sp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp dv
    refine ⟨s,k,inE,sp,nt,kp,dv,sz,?_⟩
    calc
      k ≤ (e p)^b := count.trans (depth p hp s edge)
      _ ≤ (d^a)^b := Nat.pow_le_pow_left (eLt p hp).le b
      _ = d^(a*b) := (pow_mul ..).symm
      _ ≤ (D^4)^(a*b) := Nat.pow_le_pow_left (D4 ▸ dHi.le) _
      _ = D^(4*(a*b)) := (pow_mul ..).symm
      _ < D^(4*(a*b)+1) := Nat.pow_lt_pow_right db (Nat.lt_succ_self _)
  choose! s k spec using pick
  let tag := fun p=>(s p,Nat.log D (k p))
  have maps : W.image tag ⊆ E ×ˢ Finset.range B := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨(spec p hp).1,Finset.mem_range.mpr
      (Nat.log_lt_of_lt_pow (spec p hp).2.2.2.1.ne' (spec p hp).2.2.2.2.2.2)⟩
  have comparable {i j : ℕ} (jp : 0<j) (same : Nat.log D i=Nat.log D j) : i≤D*j := by
    have hi := Nat.lt_pow_succ_log_self db i
    rw [pow_succ',same] at hi
    exact hi.le.trans (Nat.mul_le_mul_left D (Nat.pow_log_le_self D jp.ne'))
  have fiber : ∀c∈W.image tag,(W.filter (fun p=>tag p=c)).card ≤ 4*a := by
    intro c _
    by_contra! big
    obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq big.le
    have inW (p : ℕ) (hp : p∈U) : p∈W := (Finset.mem_filter.mp (sub hp)).1
    have sEq (p : ℕ) (hp : p∈U) : s p=c.1 := congrArg Prod.fst (Finset.mem_filter.mp (sub hp)).2
    have bin (p : ℕ) (hp : p∈U) : Nat.log D (k p)=c.2 := congrArg Prod.snd (Finset.mem_filter.mp (sub hp)).2
    have non : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₁,h₁⟩ := non
    have fill := classRoom (s:=c.1) (L:=r-1) (D:=D) (H:=H) (A:=A) U e k
      (fun p hp=>prime p (inW p hp)) (sEq p₁ h₁ ▸ (spec p₁ (inW p₁ h₁)).2.1)
      (sEq p₁ h₁ ▸ (spec p₁ (inW p₁ h₁)).2.2.1) rpos ⟨p₁,h₁⟩
      (fun p hp=>pos p (inW p hp)) (fun p hp=>(spec p (inW p hp)).2.2.2.1)
      (fun p hp=>sEq p hp ▸ (spec p (inW p hp)).2.2.2.2.1)
      (fun p hp=>dvdOrder p (inW p hp)) (by omega) hpos
      (fun p hp=>sEq p hp ▸ (spec p (inW p hp)).2.2.2.2.2.1)
      (fun p hp q hq=>comparable (spec q (inW q hq)).2.2.2.1 ((bin p hp).trans (bin q hq).symm))
      (fun p hp=>by
        rw [card]
        exact (Nat.div_mul_le_self ..).trans (dLe p (inW p hp)))
    rw [card] at fill
    have := upper.trans (room.trans fill)
    omega
  have total := Finset.card_le_mul_card_image (f:=tag) W (4*a) fiber
  have img : (W.image tag).card ≤ J*B := calc
    _ ≤ (E ×ˢ Finset.range B).card := Finset.card_le_card maps
    _ = E.card*B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ cap
  exact total.trans (Nat.mul_le_mul_left _ img)

/-- Each source has one full-order recipient at most `e^a`, where `e` is its exponent.
All full-order recipients lie in a set of at most `J` primes. Each divides the source
successor with multiplicity at most `e^b`. Then at most `4a(4ab+1)J^2` sources have an
exponent above the stated threshold. -/
theorem polynomialBoxCount {n J a b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ap : 0<a)
    (P E : Finset ℕ) (mem : P⊆(n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1))) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → r∈E)
    (large : ∀p∈P,(16^(max 16 (a*J)))^a ≤ n.factorization p)
    (small : ∀p∈P,∃r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) ∧ r≤(n.factorization p)^a)
    (depth : ∀p∈P,∀r,(r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) →
      (p^n.factorization p+1).factorization r ≤ (n.factorization p)^b) :
    P.card ≤ 4*a*(4*(a*b)+1)*J^2 := by
  classical
  choose! recipient spec using small
  have assigned (p : ℕ) (hp : p∈P) : recipient p∈E := closed p hp _ (spec p hp).1
  have fiber (r : ℕ) (_ : r∈E) : (P.filter (fun p=>recipient p=r)).card ≤ 4*a*(J*(4*(a*b)+1)) := by
    have sub : P.filter (fun p=>recipient p=r) ⊆ P := Finset.filter_subset ..
    exact groupCount hn ap _ E (sub.trans mem) cap (fun p hp=>closed p (sub hp))
      (fun p hp=>large p (sub hp))
      (fun p hp=>(Finset.mem_filter.mp hp).2 ▸ spec p (sub hp))
      (fun p hp=>depth p (sub hp))
  have counted := Finset.sum_le_sum fiber
  have partition := Finset.sum_fiberwise_of_maps_to (s:=P) (t:=E) (g:=recipient) assigned (fun _ : ℕ=>1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at partition counted
  rw [partition] at counted
  apply counted.trans ((Nat.mul_le_mul_right _ cap).trans_eq ?_)
  ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H3 := by
  classical
  intro largePrimes largePowers J
  obtain ⟨a₁, M₁, C₁, h₁⟩ := largePrimes J
  obtain ⟨b₂, M₂, C₂, h₂⟩ := largePowers J
  let a := max 1 a₁
  let c := max 1 b₂
  let M := max (max M₁ M₂) ((16^(max 16 (a*J)))^a)
  have aPos : 0 < a := lt_of_lt_of_le Nat.one_pos (le_max_left 1 a₁)
  have cPos : 0 < c := lt_of_lt_of_le Nat.one_pos (le_max_left 1 b₂)
  have m₁ : M₁ ≤ M := (le_max_left ..).trans (le_max_left ..)
  have m₂ : M₂ ≤ M := (le_max_right ..).trans (le_max_left ..)
  have m₃ : (16^(max 16 (a*J)))^a ≤ M := le_max_right ..
  refine ⟨M, C₁ + C₂ + 4*a*(4*(a*(2*c))+1)*J^2, ?_⟩
  intro n hn hs E P cap source
  let A := P.filter (fun p => ∀ r, (r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) → (n.factorization p)^a < r)
  let B := (P \ A).filter (fun p => ∃ r, (r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
        orderOf (p : ZMod r) = 2 * n.factorization p) ∧
    (n.factorization p)^(2*c) < (p ^ n.factorization p + 1).factorization r)
  let Q := (P \ A) \ B
  have aSub : A ⊆ P := Finset.filter_subset ..
  have bSub : B ⊆ P \ A := Finset.filter_subset ..
  have qSub : Q ⊆ P \ A := Finset.sdiff_subset
  have ePos (p : ℕ) (hp : p ∈ P) : 0 < n.factorization p := by
    obtain ⟨l, hl, _⟩ := (source p hp).2.2.2.1
    exact Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hl).2.2
  have labelLe (p : ℕ) (hp : p ∈ P) : M + 2 < n.factorization p := by
    obtain ⟨l, hl, big⟩ := (source p hp).2.2.2.1
    exact big.trans_le (Nat.le_of_dvd (ePos p hp) (Nat.dvd_of_mem_primeFactors hl))
  have aCount : A.card ≤ C₁ := by
    apply h₁ n hn hs E A cap
    intro p hp
    have hpP := aSub hp
    rcases source p hpP with ⟨pn, oddp, rep, ⟨l, hl, big⟩, closed⟩
    refine ⟨pn, oddp, rep, ⟨l, hl, by omega⟩, ?_, closed⟩
    intro r hr oddr dvd ord
    exact (Nat.pow_le_pow_right (ePos p hpP) (le_max_right 1 a₁)).trans_lt
      ((Finset.mem_filter.mp hp).2 r ⟨hr, oddr, dvd, ord⟩)
  have bCount : B.card ≤ C₂ := by
    apply h₂ n hn hs E B cap
    intro p hp
    have hpP := (Finset.mem_sdiff.mp (bSub hp)).1
    rcases source p hpP with ⟨pn, oddp, rep, ⟨l, hl, big⟩, closed⟩
    obtain ⟨r, edge, deep⟩ := (Finset.mem_filter.mp hp).2
    have rp := Nat.prime_of_mem_primeFactors edge.1
    have eLe : n.factorization p ≤ (n.factorization p)^c := Nat.le_self_pow cPos.ne' _
    have sq : ((n.factorization p)^c)^2 = (n.factorization p)^(2*c) := by
      rw [←pow_mul, Nat.mul_comm]
    have rise := sourceAboveRecipient rp edge.2.1 eLe (by rw [sq]; exact deep)
    have low : (n.factorization p)^b₂ ≤ (n.factorization p)^c :=
      Nat.pow_le_pow_right (ePos p hpP) (le_max_right 1 b₂)
    have mid : (n.factorization p)^c ≤ (n.factorization p)^(2*c) :=
      Nat.pow_le_pow_right (ePos p hpP) (by omega)
    exact ⟨pn, oddp, rep, ⟨l, hl, by omega, r, edge.1, edge.2.1, edge.2.2.1, edge.2.2.2,
      (low.trans mid).trans_lt deep, (Nat.pow_le_pow_right rp.pos low).trans_lt rise⟩, closed⟩
  have qCount : Q.card ≤ 4*a*(4*(a*(2*c))+1)*J^2 := by
    refine polynomialBoxCount hn aPos Q E ?_ cap ?_ ?_ ?_ ?_
    · intro p hp
      rcases source p (Finset.mem_sdiff.mp (qSub hp)).1 with ⟨pn, oddp, rep, _⟩
      exact Finset.mem_filter.mpr ⟨pn, oddp, rep⟩
    · intro p hp r edge
      exact (source p (Finset.mem_sdiff.mp (qSub hp)).1).2.2.2.2 r edge.1 edge.2.1 edge.2.2.1 edge.2.2.2
    · intro p hp
      have := labelLe p (Finset.mem_sdiff.mp (qSub hp)).1
      omega
    · intro p hp
      by_contra! none
      exact (Finset.mem_sdiff.mp (qSub hp)).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (qSub hp)).1, fun r edge => none r edge⟩)
    · intro p hp r edge
      by_contra! big
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨qSub hp, r, edge, big⟩)
  have ca := Finset.card_sdiff_add_card_eq_card aSub
  have cb := Finset.card_sdiff_add_card_eq_card bSub
  change Q.card + B.card = (P \ A).card at cb
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2
