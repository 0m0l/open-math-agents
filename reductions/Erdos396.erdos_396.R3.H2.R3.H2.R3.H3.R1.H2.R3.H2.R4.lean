import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3

/-!
# Exact local tests on shorter base-p blocks

Splitting n = p^t u + r separates the valuation of the central binomial
coefficient at u and r. If doubling r crosses the boundary p^t, the
additional correction is the valuation of 2u+1. For a prime larger
than the window length k, only one offset can contribute. Writing that
offset as n-i=p^e u with p coprime to u, the necessary and sufficient
condition is e <= v_p(centralBinom u) + [p <= 2i].

At small primes use a power between k+1 and p(k+1). The demand from the
low digits is fixed except for a single possible row of cost t+v_p(u).
The child retains only the simultaneous existence of these local tests.
Both implications are proved. The reverse direction enlarges the
requested window so the quotients for small primes are positive.
-/

namespace WindowBlocks
open Nat

theorem factorial_digit (p q r : ℕ) [Fact p.Prime] (hr : r<p) :
    padicValNat p (p*q+r).factorial=padicValNat p q.factorial+q := by
  rw [padicValNat_factorial_mul_add q hr,padicValNat_factorial_mul]

theorem factorial_block (p t u r : ℕ) [pr : Fact p.Prime] (hr : r<p^t) :
    padicValNat p (p^t*u+r).factorial=
    (∑ j∈Finset.range t,p^j)*u+padicValNat p u.factorial+padicValNat p r.factorial := by
  induction t generalizing r with
  | zero =>
    have z : r=0 := by simpa using hr
    simp [z]
  | succ t ih =>
    have high : r/p<p^t := (Nat.div_lt_iff_lt_mul pr.out.pos).mpr (by simpa [pow_succ] using hr)
    have repr : p^(t+1)*u+r=p*(p^t*u+r/p)+r%p := by
      have d:=Nat.div_add_mod r p
      rw [pow_succ]
      nlinarith only [d]
    have rd : padicValNat p r.factorial=padicValNat p (r/p).factorial+r/p := by
      convert factorial_digit p (r/p) (r%p) (Nat.mod_lt _ pr.out.pos) using 2
      rw [Nat.div_add_mod]
    rw [repr,factorial_digit p _ _ (Nat.mod_lt _ pr.out.pos),ih _ high,rd,Finset.sum_range_succ,Nat.add_mul]
    omega

theorem binomial_balance (p n : ℕ) [Fact p.Prime] :
    padicValNat p (centralBinom n)+2*padicValNat p n.factorial=padicValNat p (2*n).factorial := by
  have h := choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega,←centralBinom_eq_two_mul_choose] at h
  have z:=congrArg (padicValNat p) h
  rw [padicValNat.mul (mul_ne_zero (centralBinom_ne_zero n) (factorial_ne_zero n)) (factorial_ne_zero n),
    padicValNat.mul (centralBinom_ne_zero n) (factorial_ne_zero n)] at z
  omega

theorem no_boundary {p t u r : ℕ} [pr : Fact p.Prime] (hr : 2*r<p^t) :
    padicValNat p (centralBinom (p^t*u+r)) =
    padicValNat p (centralBinom u)+padicValNat p (centralBinom r) := by
  have a:=binomial_balance p (p^t*u+r)
  have b:=binomial_balance p u
  have c:=binomial_balance p r
  rw [show 2*(p^t*u+r)=p^t*(2*u)+2*r by ring,
      factorial_block p t (2*u) (2*r) hr,
      factorial_block p t u r (by omega), show (∑ j∈Finset.range t,p^j)*(2*u)=2*((∑ j∈Finset.range t,p^j)*u) by ring] at a
  omega

theorem boundary {p t u r : ℕ} [pr : Fact p.Prime] (hr : r<p^t) (carry : p^t≤2*r) :
    padicValNat p (centralBinom (p^t*u+r)) =
    padicValNat p (centralBinom u)+padicValNat p (centralBinom r)+padicValNat p (2*u+1) := by
  let s:=2*r-p^t
  have low : s<p^t := by dsimp [s];omega
  have d : 2*r=p^t+s := by dsimp [s];omega
  have split : 2*(p^t*u+r)=p^t*(2*u+1)+s := by
    nlinarith only [d]
  have a:=binomial_balance p (p^t*u+r)
  have b:=binomial_balance p u
  have c:=binomial_balance p r
  have h := factorial_block p t 1 s low
  simp only [mul_one,factorial_one,padicValNat_one_right,add_zero] at h
  rw [d,h] at c
  rw [split,factorial_block p t (2*u+1) s low,factorial_block p t u r hr,
      show (∑ j∈Finset.range t,p^j)*(2*u+1)=2*((∑ j∈Finset.range t,p^j)*u)+(∑ j∈Finset.range t,p^j) by ring,
      Nat.factorial_succ,padicValNat.mul (by omega) (factorial_ne_zero _)] at a
  omega

end WindowBlocks

namespace WindowDemand
open Nat Finset

theorem equal_from_powers {p t x y : ℕ} (pr : p.Prime) (xn : x≠0) (yn : y≠0) (small : y<p^t)
    (same : ∀ j≤t,p^j∣x ↔ p^j∣y) : padicValNat p x=padicValNat p y := by
  rw [←Nat.factorization_def x pr,←Nat.factorization_def y pr]
  have out : ¬p^t∣y := fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero yn) h).not_gt small
  have yy : y.factorization p<t := by
    by_contra! h
    exact out ((pr.pow_dvd_iff_le_factorization yn).mpr h)
  have xx : x.factorization p<t := by
    by_contra! h
    exact out ((same t le_rfl).mp ((pr.pow_dvd_iff_le_factorization xn).mpr h))
  apply le_antisymm
  · exact (pr.pow_dvd_iff_le_factorization yn).mp ((same _ xx.le).mp ((pr.pow_dvd_iff_le_factorization xn).mpr le_rfl))
  · exact (pr.pow_dvd_iff_le_factorization xn).mp ((same _ yy.le).mpr ((pr.pow_dvd_iff_le_factorization yn).mpr le_rfl))

theorem offset {p t u r i : ℕ} (pr : p.Prime) (upos : 0<u) (hr : r<p^t) (hi : i<p^t) (diff : i≠r) :
    padicValNat p (p^t*u+r-i)=padicValNat p (r-i+(i-r)) := by
  let P:=p^t
  have lower : P≤P*u := by simpa using Nat.mul_le_mul_left P upos
  have xn : P*u+r-i≠0 := by change i<P at hi;omega
  have yn : r-i+(i-r)≠0 := by omega
  apply equal_from_powers (t:=t) pr xn yn (by omega)
  intro j jt
  have base : p^j∣P*u := (pow_dvd_pow p jt).trans (dvd_mul_right P u)
  change p^j ∣ P*u+r-i ↔ _
  by_cases ir : i<r
  · have eqn : P*u+r-i=P*u+(r-i) := by omega
    rw [eqn,show i-r=0 by omega,add_zero]
    exact (Nat.dvd_add_iff_right base).symm
  · have eqn : (P*u+r-i)+(i-r)=P*u := by change i<P at hi;omega
    have add : p^j∣(P*u+r-i)+(i-r) := eqn.symm ▸ base
    rw [show r-i=0 by omega,zero_add]
    constructor
    · intro h;exact (Nat.dvd_add_iff_right h).mpr add
    · intro h;rw [Nat.add_comm] at add;exact (Nat.dvd_add_iff_right h).mpr add


theorem row {p t u r i : ℕ} (pr : p.Prime) (upos : 0<u) (hr : r<p^t) (hi : i<p^t) :
    padicValNat p (p^t*u+r-i)=(if i=r then t+padicValNat p u else padicValNat p (r-i+(i-r))) := by
  let : Fact p.Prime := ⟨pr⟩
  by_cases eqn : i=r
  · subst i
    simp only [if_true,Nat.add_sub_cancel]
    rw [padicValNat.mul (pow_pos pr.pos _).ne' upos.ne',padicValNat.pow,padicValNat.self,mul_one]
    exact pr.one_lt
  · simpa [eqn] using offset pr upos hr hi eqn

theorem demand (n k p : ℕ) (pr : p.Prime) (kn : k<n) :
    (n.descFactorial (k+1)).factorization p =
    ∑ i∈range (k+1),padicValNat p (n-i) := by
  induction k with
  | zero => simp [Nat.descFactorial_succ,Nat.factorization_def n pr]
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega)
      (Nat.descFactorial_pos.mpr (by omega)).ne',Finsupp.add_apply,
      ih (by omega),sum_range_succ (n:=k+1),Nat.factorization_def _ pr,add_comm]

theorem local_demand {p t u r k : ℕ} (pr : p.Prime) (upos : 0<u) (hr : r<p^t) (hk : k<p^t) :
    ((p^t*u+r).descFactorial (k+1)).factorization p=∑ i∈range (k+1),(if i=r then t+padicValNat p u else padicValNat p (r-i+(i-r))) := by
  have lower : p^t≤p^t*u := by simpa using Nat.mul_le_mul_left (p^t) upos
  rw [demand _ _ p pr (by omega)]
  exact sum_congr rfl (fun i hi => row pr upos hr (by have := mem_range.mp hi;omega))

end WindowDemand

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R4
open Nat Finset

/-- The local price on the cofactor at every prime greater than k includes
one unit when the offset is in the upper half of its lowest base-p digit. -/
def H1 : Prop :=
  ∀ p k i e u : ℕ,p.Prime → k<p → i≤k → 0<e → 0<u → ¬p∣u →
    (((p^e*u+i).descFactorial (k+1)).factorization p ≤ (centralBinom (p^e*u+i)).factorization p ↔
     e ≤ padicValNat p (centralBinom u)+(if p≤2*i then 1 else 0))

/-- Simultaneous cofactor and low-block tests at one endpoint. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k<n ∧
    (∀ p : ℕ,p.Prime → p≤k → ∃ t u r : ℕ,0<u ∧ k<p^t ∧ p^t≤p*(k+1) ∧ r<p^t ∧ n=p^t*u+r ∧
      (∑ i∈range (k+1),(if i=r then t+padicValNat p u else padicValNat p (r-i+(i-r)))) ≤
        padicValNat p (centralBinom u)+padicValNat p (centralBinom r)+
        (if p^t≤2*r then padicValNat p (2*u+1) else 0)) ∧
    (∀ p : ℕ,p.Prime → k<p → ∀ i e u : ℕ,i≤k → 0<e → 0<u → ¬p∣u → n=p^e*u+i →
      e ≤ padicValNat p (centralBinom u)+(if p≤2*i then 1 else 0))

/-- Conversely, the full window conjecture supplies these smaller local tests.
Enlarge the requested window first so every small prime has a positive quotient. -/
theorem reverse (single : H1) (original : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3.H2) : H2 := by
  intro k
  let K:=(k+1)*(k+1)
  have kK : k≤K := by dsimp [K];nlinarith
  obtain ⟨n,Kn,originalGood⟩ := original K
  have kn : k<n := lt_of_le_of_lt kK Kn
  have good (p : ℕ) (pp : p.Prime) :
      (n.descFactorial (k+1)).factorization p ≤ n.centralBinom.factorization p := by
    apply le_trans _ (originalGood p pp)
    rw [WindowDemand.demand _ _ p pp kn,WindowDemand.demand _ _ p pp Kn]
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intros;exact Nat.zero_le _
  refine ⟨n,kn,?_,?_⟩
  · intro p pp pk
    let : Fact p.Prime := ⟨pp⟩
    let t:=Nat.log p k+1
    let P:=p^t
    have kp : k<P := Nat.lt_pow_succ_log_self pp.one_lt k
    have cap : P≤p*(k+1) := by
      change p^(Nat.log p k+1)≤p*(k+1)
      rw [pow_succ,Nat.mul_comm]
      apply Nat.mul_le_mul_left
      have pos:=pp.pos
      exact (Nat.pow_log_le_self p (by omega : k≠0)).trans (by omega)
    have pK : p*(k+1)≤K := Nat.mul_le_mul_right _ (by omega)
    have up : 0<n/P := Nat.div_pos (by omega) (pow_pos pp.pos _)
    have hr : n%P<P := Nat.mod_lt _ (pow_pos pp.pos _)
    have eqn := (Nat.div_add_mod n P).symm
    refine ⟨t,n/P,n%P,up,kp,cap,hr,eqn,?_⟩
    have h:=good p pp
    conv at h =>
      lhs
      rw [eqn]
    rw [WindowDemand.local_demand pp up hr kp] at h
    have supply : padicValNat p (centralBinom n)=
        padicValNat p (centralBinom (n/P))+padicValNat p (centralBinom (n%P))+
        (if p^t≤2*(n%P) then padicValNat p (2*(n/P)+1) else 0) := by
      calc
        _ = padicValNat p (centralBinom (P*(n/P)+n%P)) := congrArg (fun v => padicValNat p (centralBinom v)) eqn
        _ = _ := by
          by_cases c : P≤2*(n%P)
          · rw [if_pos c,WindowBlocks.boundary hr c]
          · rw [if_neg c,add_zero,WindowBlocks.no_boundary (Nat.lt_of_not_ge c)]
    rwa [Nat.factorization_def _ pp,supply] at h
  · intro p pp pk i e u ik ep up cop eqn
    have h:=good p pp
    rw [eqn] at h
    exact (single p k i e u pp pk ik ep up cop).mp h

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3.H2 := by
  intro single core k
  obtain ⟨n,kn,small,large⟩ := core k
  refine ⟨n,kn,?_⟩
  intro p pp
  let : Fact p.Prime := ⟨pp⟩
  by_cases sm : p≤k
  · obtain ⟨t,u,r,up,hk,_,hr,eqn,test⟩ := small p pp sm
    rw [eqn,WindowDemand.local_demand pp up hr hk,Nat.factorization_def _ pp]
    by_cases c : p^t≤2*r
    · simpa only [if_pos c,WindowBlocks.boundary hr c] using test
    · simpa only [if_neg c,add_zero,WindowBlocks.no_boundary (Nat.lt_of_not_ge c)] using test
  by_cases pay : p∣n.descFactorial (k+1)
  · rw [Nat.descFactorial_eq_prod_range] at pay
    obtain ⟨i,im,dv⟩ := (pp.prime.dvd_finsetProd_iff _).mp pay
    have ik : i≤k := by have := mem_range.mp im;omega
    let e := (n-i).factorization p
    let u := ordCompl[p] (n-i)
    have nz : n-i≠0 := by omega
    have up : 0<u := Nat.ordCompl_pos _ nz
    have cop : ¬p∣u := Nat.not_dvd_ordCompl pp nz
    have ep : 0<e := (pp.pow_dvd_iff_le_factorization nz).mp (by simpa using dv : p^1∣n-i)
    have part := Nat.ordProj_mul_ordCompl_eq_self (n-i) p
    change p^e*u=n-i at part
    have eqn : n=p^e*u+i := by omega
    have good := large p pp (by omega) i e u ik ep up cop eqn
    rw [eqn]
    exact (single p k i e u pp (by omega) ik ep up cop).mpr good
  · rw [Nat.factorization_eq_zero_of_not_dvd pay]
    omega

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R4
