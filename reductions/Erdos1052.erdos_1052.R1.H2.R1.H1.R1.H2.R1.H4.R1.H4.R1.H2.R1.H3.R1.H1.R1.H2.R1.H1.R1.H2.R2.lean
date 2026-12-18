import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# The first successor of a full-order binary prime

At a binary exponent a, take the least prime divisor q of the integer
|Φ_(2a)(2)|. Its multiplicative order is exactly 2a, and 12a divides q−1.
Write q+1 = 2 · 257^v · c. The exceptional multiplicity v is even.
The ordinary part c is squarefree and is 1 modulo 48. Its prime divisors
are ordinary primes supplied by q and none divides the binary successor.

The first estimate concerns only the multiplicity of 257 in q+1. At each
fixed multiplicity the second concerns only the sizes of the ordinary primes
immediately supplied by q. If these sizes are at most B, then
6a+1 ≤ 257^v · primorial B. Neither estimate bounds the total size or
cardinality of the remaining support.

The branch hypotheses come from @sobrien032 (#62219). The proof reuses the
unitary balance and unique supplier results of @adammcarter and @aroth01.
The binary valuation and the cyclotomic argument are in desk notes #342013,
#343616 and #389735.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R2
open Finset Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Bound the exceptional multiplicity at the least full-order cyclotomic prime. -/
def H1 : Prop :=
  ∃ V : ℕ, ∀ a e : ℕ, ∀ P : Finset ℕ,
    let K := insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)
    let q := ((cyclotomic (2*a) ℤ).eval 2).natAbs.minFac
    (∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257) → K⊆P → e%32=0 → a%16=8 → 24≤a →
    607∉P → (∀ t∈({3,7,29,31,37,43,53,67,103,113}:Finset ℕ), ¬t∣a) →
    (∀ p∈P, p∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 8191≤p) →
    (∃ s∈({8221,16381,16447,19531,32887,37657,131071,156217}:Finset ℕ), s∈P ∧ s∉K ∧ ∀ p∈P, p∉K → s≤p) →
    5155*2^(a/8).primeFactors.card≤2*(e+30930) →
    (2^a+1)*(1+257^e)*(∏ p∈P,(p+1))=2^(a+1)*257^e*(∏ p∈P,p) →
    q.Prime → q∈P → q∣2^a+1 → orderOf (2 : ZMod q)=2*a → 12*a∣q-1 →
    Even ((q+1).factorization 257) → 257∣q+1 → (q+1).factorization 257≤V

/-- Bound the large ordinary prime divisors of the first successor at a fixed even multiplicity. -/
def H2 : Prop :=
  ∀ v : ℕ, Even v → ∃ B : ℕ, ∀ a e : ℕ, ∀ P : Finset ℕ,
    let K := insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)
    let q := ((cyclotomic (2*a) ℤ).eval 2).natAbs.minFac
    (∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257) → K⊆P → e%32=0 → a%16=8 → 24≤a →
    607∉P → (∀ t∈({3,7,29,31,37,43,53,67,103,113}:Finset ℕ), ¬t∣a) →
    (∀ p∈P, p∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 8191≤p) →
    (∃ s∈({8221,16381,16447,19531,32887,37657,131071,156217}:Finset ℕ), s∈P ∧ s∉K ∧ ∀ p∈P, p∉K → s≤p) →
    5155*2^(a/8).primeFactors.card≤2*(e+30930) →
    (2^a+1)*(1+257^e)*(∏ p∈P,(p+1))=2^(a+1)*257^e*(∏ p∈P,p) →
    q.Prime → q∈P → q∣2^a+1 → orderOf (2 : ZMod q)=2*a → 12*a∣q-1 →
    (q+1).factorization 257=v → ∀ c : ℕ,
    q+1=2*257^v*c → Squarefree c → c%48=1 → ∀ p∈P,
    8191<p → p∣c → p%3=1 → ¬p∣2^a+1 → p≤B

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  let Row (P : Finset ℕ) (a e : ℕ) : Prop :=
    (∀ p∈P,p.Prime ∧ p≠2) ∧ 257∉P ∧ a%16=8 ∧
    ({3,5,7,19,31,223,991,1783,4111,8191}:Finset ℕ)⊆P ∧
    (2^a+1)*(1+257^e)*(∏ p∈P,(p+1))=2^(a+1)*257^e*(∏ p∈P,p)
  let phiAbs (t : ℕ) := ((cyclotomic t ℤ).eval 2).natAbs
  let : Fact (Nat.Prime 257) := ⟨by decide⟩
  have of_actual {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
      (single : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n%16=8)
      (members : ({3,5,7,19,31,223,991,1783,4111,8191}:Finset ℕ)⊆
        (n.primeFactors.erase 2).filter (fun q=>q∉({257}:Finset ℕ))) :
      Row ((n.primeFactors.erase 2).filter (fun q=>q∉({257}:Finset ℕ))) (padicValNat 2 n) (n.factorization 257) := by
    obtain ⟨dn,hs⟩:=simple_of_unique_repeated good.2.ne' single
    obtain ⟨pr,bal⟩:=kernel_balance_one good (Nat.mem_primeFactors.mpr ⟨by decide,dn,good.2.ne'⟩) (by decide) hs
    rw [Nat.factorization_def n Nat.prime_two] at bal
    exact ⟨pr,by simp,ha,members,bal⟩
  have badFactor (n : ℕ) (res : n%3=2) : ∃p : ℕ, p.Prime ∧ p∣n ∧ p%3=2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases pn : n.Prime
      · exact ⟨n,pn,dvd_refl _,res⟩
      have lt : 2≤n := by omega
      obtain ⟨x,dx,xp0,xl⟩:= Nat.exists_dvd_of_not_prime2 lt pn
      obtain ⟨y,hy⟩:=dx
      have xp : 1<x:=xp0
      have yp : 1<y := by
        by_contra! h
        interval_cases y <;> simp_all
      have yl : y<n := by rw [hy]; nlinarith
      have choice : x%3=2 ∨ y%3=2 := by
        rw [hy,Nat.mul_mod] at res
        have hx:=Nat.mod_lt x (by decide : 0<3)
        have hy:=Nat.mod_lt y (by decide : 0<3)
        interval_cases x%3 <;> interval_cases y%3 <;> omega
      rcases choice with h|h
      · obtain ⟨p,pp,pd,pr⟩:=ih x xl h
        exact ⟨p,pp,hy ▸ pd.mul_right _,pr⟩
      · obtain ⟨p,pp,pd,pr⟩:=ih y yl h
        exact ⟨p,pp,hy ▸ pd.mul_left _,pr⟩
  have binary_factor {P : Finset ℕ} {a e : ℕ} (r : Row P a e) {q : ℕ}
      (qp : q.Prime) (dv : q∣2^a+1) (q2 : q≠2) (q257 : q≠257) : q%3≠2 := by
    have h:=facts r.1 (prime_dvd_prime_pow (show Nat.Prime 257 by decide)) r.2.2.2.2
    have five : 5∈P:=r.2.2.2.1 (by decide)
    have mq:=h.2.1 q qp q2 (by simpa using q257) dv
    intro res
    have d3 : 3∣q+1 := by omega
    have eq:=h.2.2.1 3 (by decide) (by decide) (by decide) q mq 5 five d3 (by decide)
    subst q
    obtain ⟨k,hk⟩ : 4∣a := by have :=r.2.2.1; omega
    have h4 : (2^a+1)%5=2 := by
      rw [hk,pow_mul,Nat.add_mod,Nat.pow_mod]
      norm_num
    omega
  have no257_index {P : Finset ℕ} {a e : ℕ} (r : Row P a e) : ¬257∣a/8 := by
    intro divides
    obtain ⟨k,hk⟩:=divides
    have ha:=r.2.2.1
    have odd : Odd k := ⟨k/2,by omega⟩
    have ax : a=2056*k := by omega
    let block : ℕ := (2^2056+1)/66049
    have fits : block∣2^2056+1 := ⟨66049,by decide +kernel⟩
    have layer : 2^2056+1∣2^a+1 := by
      rw [ax,pow_mul]
      simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^2056) 1
    obtain ⟨p,pr,pd,m⟩:=badFactor block (by decide +kernel)
    have not2 : p≠2 := fun z=> (show ¬2∣block by decide +kernel) (z ▸ pd)
    have not257 : p≠257 := fun z=> (show ¬257∣block by decide +kernel) (z ▸ pd)
    exact binary_factor r pr (pd.trans (fits.trans layer)) not2 not257 m
  have binary_valuation {P : Finset ℕ} {a e : ℕ} (r : Row P a e) :
      padicValNat 257 (2^a+1)=1 := by
    have odd : Odd (a/8) := ⟨(a/8)/2,by have :=r.2.2.1; omega⟩
    have val := padicValNat.pow_add_pow (p:=257) (show Odd (257:ℕ) by decide)
      (show 257∣256+1 by decide) (show ¬257∣256 by decide) odd
    have ax : a=8*(a/8) := by have :=r.2.2.1; omega
    rw [ax,pow_mul]
    simpa [padicValNat.eq_zero_of_not_dvd (no257_index r),padicValNat_self] using val
  have binary_blocks {a : ℕ} (ap : 0<a) : (∏i∈(2*a).divisors\a.divisors,phiAbs i)=2^a+1 := by
    let T:=(2*a).divisors\a.divisors
    have pos : (0:ℤ)<2^a-1 := by
      have :=one_lt_pow₀ (show (1:ℤ)<2 by decide) ap.ne'
      omega
    have e:=congrArg (Polynomial.eval (2:ℤ)) (X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
      (dvd_mul_left a 2) (show 2*a≠0 by omega))
    simp only [eval_prod,eval_sub,eval_mul,eval_pow,eval_X,eval_one] at e
    change ((2:ℤ)^a-1)*(∏i∈T,(cyclotomic i ℤ).eval 2)=2^(2*a)-1 at e
    have g : (∏i∈T,(cyclotomic i ℤ).eval 2)=(2:ℤ)^a+1 := by
      apply mul_left_cancel₀ pos.ne'
      rw [e,two_mul,pow_add];ring
    have z:=congrArg Int.natAbsHom g
    rw [map_prod] at z
    change (∏i∈T,phiAbs i)=_ at z
    rw [z];exact_mod_cast Int.natAbs_natCast (2^a+1)
  have binary_squarefree {P : Finset ℕ} {a e : ℕ} (r : Row P a e) : Squarefree (2^a+1) := by
    have f:=facts r.1 (prime_dvd_prime_pow (show Nat.Prime 257 by decide)) r.2.2.2.2
    have ap : 0<a := by have :=r.2.2.1;omega
    have even : 2∣2^a:= dvd_pow_self 2 ap.ne'
    have n2 : ¬2∣2^a+1 := by omega
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pr
    by_cases eq : p=2
    · subst p; exact fun dv=>n2 ((dvd_mul_right 2 2).trans dv)
    by_cases q : p=257
    · subst p
      intro d
      have le:=(show Nat.Prime 257 by decide).pow_dvd_iff_le_factorization (by positivity : 2^a+1≠0) |>.mp (show 257^2∣2^a+1 by simpa [pow_two] using d)
      rw [Nat.factorization_def _ (by decide : Nat.Prime 257),binary_valuation r] at le
      omega
    exact f.2.2.2.2.1 p pr eq (by simpa using q)
  have seed_not_dvd_index {a q : ℕ} (sq : Squarefree (2^a+1)) (pr : q.Prime)
      (q2 : q≠2) (seed : q∣2^a+1) : ¬q∣a := by
    rintro ⟨k,rfl⟩
    let : Fact q.Prime := ⟨pr⟩
    have h := (ZMod.natCast_eq_zero_iff _ q).2 seed
    push_cast at h
    rw [Nat.mul_comm q k,pow_mul,ZMod.pow_card] at h
    have base : q∣2^k+1 := (ZMod.natCast_eq_zero_iff _ q).1 (by push_cast; exact h)
    have unit : ¬q∣2^k := fun dv => q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))
    have val := padicValNat.pow_add_pow (p:=q) (pr.odd_of_ne_two q2) base unit (pr.odd_of_ne_two q2)
    rw [one_pow,padicValNat_self] at val
    have ge := one_le_padicValNat_of_dvd (by positivity : 2^k+1≠0) base
    have d : q^2∣(2^k)^q+1 := (padicValNat_dvd_iff_le (by positivity)).2 (by omega)
    apply Nat.squarefree_iff_prime_squarefree.mp sq q pr
    simpa only [←pow_mul,mul_comm k q,pow_two] using d
  have block_dvd {a d : ℕ} (ha : a%16=8) (divides : d∣a/8) : phiAbs (16*d)∣2^a+1 := by
    have ap : 0<a := by omega
    rw [←binary_blocks ap]
    apply dvd_prod_of_mem
    apply mem_sdiff.mpr
    constructor
    · apply Nat.mem_divisors.mpr
      refine ⟨?_,by omega⟩
      have h := Nat.mul_dvd_mul_left 16 divides
      rwa [show 16*(a/8)=2*a by omega] at h
    · intro m
      obtain ⟨k,h⟩ := Nat.dvd_of_mem_divisors m
      rw [Nat.mul_assoc] at h
      omega
  have block_order {P : Finset ℕ} {a e d q : ℕ} (r : Row P a e) (divides : d∣a/8)
      (pr : q.Prime) (factor : q∣phiAbs (16*d)) : orderOf (2 : ZMod q)=16*d := by
    let : Fact q.Prime := ⟨pr⟩
    have seed := factor.trans (block_dvd r.2.2.1 divides)
    have ap : 0<a := by have := r.2.2.1; omega
    have q2 : q≠2 := by
      intro eq
      have even := dvd_pow_self 2 ap.ne'
      subst q
      omega
    have noidx := seed_not_dvd_index (binary_squarefree r) pr q2 seed
    have nochar : ¬q∣16*d := by
      intro bad
      have h := Nat.mul_dvd_mul_left 16 divides
      rw [show 16*(a/8)=2*a by have :=r.2.2.1; omega] at h
      exact (pr.dvd_mul.mp (bad.trans h)).elim (fun dv=>q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv)) noidx
    let : NeZero ((16*d : ℕ) : ZMod q) := ⟨fun eq=>nochar ((ZMod.natCast_eq_zero_iff _ q).mp eq)⟩
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 (Int.natCast_dvd.2 factor)
    have eq := cyclotomic.eval_apply (2:ℤ) (16*d) (Int.castRingHom (ZMod q))
    have root : (cyclotomic (16*d) (ZMod q)).IsRoot 2 := by
      simpa [IsRoot.def] using eq.trans zero
    exact (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm
  have pow16_mod257 : (2 : ZMod 257)^16=1 := by decide
  have primitive_seed {P : Finset ℕ} {a e d : ℕ} (r : Row P a e)
      (n3 : ¬3∣a) (divides : d∣a/8) (large : 1<d) :
      ∃q∈P, q.Prime ∧ q∣2^a+1 ∧ orderOf (2 : ZMod q)=16*d ∧ 96*d∣q-1 ∧ q=(phiAbs (16*d)).minFac := by
    classical
    have gt : 1<phiAbs (16*d) := sub_one_lt_natAbs_cyclotomic_eval (q:=2) (by omega) (by decide)
    generalize hq : (phiAbs (16*d)).minFac = q
    have pr : q.Prime := hq ▸ Nat.minFac_prime (by omega)
    have factor : q∣phiAbs (16*d) := hq ▸ Nat.minFac_dvd _
    let : Fact q.Prime := ⟨pr⟩
    have seed := factor.trans (block_dvd r.2.2.1 divides)
    have ord := block_order r divides pr factor
    have q2 : q≠2 := by
      intro eq
      have ap : 0<a := by have :=r.2.2.1; omega
      have even := dvd_pow_self 2 ap.ne'
      rw [eq] at seed
      omega
    have q257 : q≠257 := by
      intro eq
      rw [eq] at ord
      have dv := orderOf_dvd_of_pow_eq_one pow16_mod257
      rw [ord] at dv
      have := Nat.le_of_dvd (by decide : 0<16) dv
      omega
    have h := facts r.1 (prime_dvd_prime_pow (show Nat.Prime 257 by decide)) r.2.2.2.2
    have mem := h.2.1 q pr q2 (by simpa using q257) seed
    have nz : (2 : ZMod q)≠0 := by
      intro z
      apply q2
      exact (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z))
    have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
    rw [ord] at dv
    have qpos := pr.pos
    obtain ⟨m,hm⟩ := dv
    rw [Nat.mul_assoc] at hm
    have mod8 : q%8=1 := by omega
    obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff q2).2 (Or.inl mod8)
    have xn : x≠0 := by intro z; rw [z,mul_zero] at hx; exact nz hx
    have half : (2 : ZMod q)^((q-1)/2)=1 := by
      rw [hx,←pow_two,←pow_mul,show 2*((q-1)/2)=q-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one xn
    have halfdvd := orderOf_dvd_of_pow_eq_one half
    rw [ord] at halfdvd
    obtain ⟨k,hk⟩ := halfdvd
    have full : 32*d∣q-1 := ⟨k,by rw [Nat.mul_assoc] at hk ⊢; omega⟩
    have three : 3∣q-1 := by
      have residue := binary_factor r pr seed q2 q257
      have hmod := Nat.mod_lt q (by decide : 0<3)
      by_contra nope
      have : 3∣q := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp this
      omega
    have nd : ¬3∣d := fun hd => n3 (hd.trans (divides.trans (by exact ⟨8,by have :=r.2.2.1; omega⟩)))
    have cop : Nat.Coprime 3 (32*d) := Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
      (Nat.prime_three.dvd_mul.mp h).elim (by decide) nd
    have final := cop.mul_dvd_of_dvd_of_dvd three full
    exact ⟨q,mem,pr,seed,ord,by simpa [←Nat.mul_assoc] using final,rfl⟩
  have successor_factors {P : Finset ℕ} {a e q : ℕ} (r : Row P a e)
      (mq : q∈P) (res : q%96=1) :
      let v := (q+1).factorization 257
      ∃ c : ℕ, q+1=2*257^v*c ∧ Even v ∧ c%48=1 ∧ Squarefree c ∧
        ∀p : ℕ, p.Prime → p∣c → p∈P ∧ ¬p∣2^a+1 ∧ p%3=1 ∧ p∣q+1 := by
    classical
    let t := (q+1)/2
    let c := ordCompl[257] t
    have mt : q+1=2*t := by dsimp [t]; omega
    have rt : t%48=1 := by dsimp [t]; omega
    have tp : 0<t := by omega
    have rc := Nat.ordProj_mul_ordCompl_eq_self t 257
    change 257^t.factorization 257*c=t at rc
    have dc : c∣t := Nat.ordCompl_dvd t 257
    have tq : t∣q+1 := ⟨2,mt.trans (Nat.mul_comm ..)⟩
    have exc : ¬257∣c := Nat.not_dvd_ordCompl (by decide) tp.ne'
    have qP := mq
    have h := facts r.1 (prime_dvd_prime_pow (show Nat.Prime 257 by decide)) r.2.2.2.2
    have child (p : ℕ) (pr : p.Prime) (pc : p∣c) :
        p∈P ∧ ¬p∣2^a+1 ∧ p%3=1 ∧ p∣q+1 := by
      have pt := pc.trans dc
      have pq := pt.trans tq
      have p2 : p≠2 := by rintro rfl; omega
      have ne : p∉({257}:Finset ℕ) := by simpa using (fun eq=>exc (eq ▸ pc) : p≠257)
      have pm := h.1 p pr p2 ne q qP pq
      refine ⟨pm,fun s=>h.2.2.2.1 p pr p2 ne s q qP pq,?_,pq⟩
      have p3 : ¬3∣p := by intro bad; have := bad.trans pt; omega
      have p5 : p≠5 := by
        rintro rfl
        have := h.2.2.1 5 (by decide) (by decide) (by decide) q qP 19 (r.2.2.2.1 (by decide)) pq (by decide)
        omega
      have rem : p%3≠2 := by
        intro two
        exact p5 (h.2.2.1 3 (by decide) (by decide) (by decide) p pm 5 (r.2.2.2.1 (by decide)) (by omega) (by decide))
      omega
    have mod3 : c%3=1 := by
      have not0 : ¬3∣c := by intro bad; have := bad.trans dc; omega
      have not2 : c%3≠2 := by
        intro two
        obtain ⟨p,pr,pc,hp⟩ := badFactor c two
        have := (child p pr pc).2.2.1
        omega
      omega
    have even : Even (t.factorization 257) := by
      have cc : (c : ZMod 3)=1 := by simpa using (ZMod.natCast_eq_natCast_iff' c 1 3).2 mod3
      have tc : (t : ZMod 3)=1 := by
        simpa using (ZMod.natCast_eq_natCast_iff' t 1 3).2 (by omega)
      have eq := congrArg (fun n : ℕ=>(n : ZMod 3)) rc
      push_cast at eq
      rw [cc,tc,mul_one,show (257 : ZMod 3) = -1 by decide] at eq
      exact (neg_one_pow_eq_one_iff_even (by decide : (-1 : ZMod 3)≠1)).mp eq
    have mod48 : c%48=1 := by
      obtain ⟨k,hk⟩ := even
      have congr := congrArg (fun n : ℕ=>(n : ZMod 48)) rc
      push_cast at congr
      rw [hk,←two_mul,pow_mul,show (257 : ZMod 48)^2=1 by decide,one_pow,one_mul] at congr
      exact (ZMod.natCast_eq_natCast_iff' c 1 48).mp (congr.trans ((ZMod.natCast_eq_natCast_iff' t 1 48).2 rt))
    have sq : Squarefree c := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p pr square
      have pc := (dvd_mul_right p p).trans square
      have pm := (child p pr pc).1
      exact h.2.2.2.2.2.1 p pr (r.1 p pm).2 (by simpa using (fun eq=>exc (eq ▸ pc) : p≠257)) q qP
        (square.trans (dc.trans tq))
    have val : (q+1).factorization 257=t.factorization 257 := by
      rw [mt,Nat.factorization_mul (by decide) tp.ne',Finsupp.add_apply]
      simp [Nat.prime_two.factorization]
    refine ⟨c,?_,val ▸ even,mod48,sq,child⟩
    rw [val,mt,Nat.mul_assoc,rc]
  rintro ⟨V, capVal⟩ capChild
  let b (v : ℕ) := if hv : Even v then Classical.choose (capChild v hv) else 0
  let B := max 8191 ((range (V+1)).sup b)
  refine ⟨(257^V*primorial B-1)/6,?_⟩
  intro n
  dsimp only
  intro good single e32 a16 a24 no607 core exclusions gap s choices ms outside least _ rank
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun p=>p∉({257}:Finset ℕ))
  have members : ({3,5,7,19,31,223,991,1783,4111,8191} : Finset ℕ)⊆P :=
    (show ({3,5,7,19,31,223,991,1783,4111,8191} : Finset ℕ)⊆insert 8191 ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) by decide).trans core
  have r : Row P a e := of_actual good single a16 members
  have primes (p : ℕ) (mp : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(r.1 p mp).1,(r.1 p mp).2,fun eq=>r.2.1 (eq ▸ mp)⟩
  have miss : 607∉P := fun m=>no607 (Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_filter.mp m).1).2)
  have ares : a%16=8 := a16
  have amin : 24≤a := a24
  have nd3 : ¬3∣a := exclusions 3 (by decide)
  obtain ⟨q,mq,pr,seed,ord,divides,canonical⟩ := primitive_seed r nd3 (dvd_refl (a/8)) (by omega)
  have idx : 16*(a/8)=2*a := by omega
  change q=((cyclotomic (16*(a/8)) ℤ).eval 2).natAbs.minFac at canonical
  rw [idx] at canonical ord
  rw [show 96*(a/8)=12*a by omega] at divides
  have qr := pr.two_le
  have qres : q%96=1 := by
    have d96 : 96∣q-1 := (dvd_mul_right 96 (a/8)).trans (by simpa only [show 96*(a/8)=12*a by omega] using divides)
    omega
  let v := (q+1).factorization 257
  obtain ⟨c,prod,even,rem,sq,children⟩ := successor_factors r mq qres
  change q+1=2*257^v*c at prod
  change Even v at even
  have hv : v≤V := by
    by_cases hd : 257∣q+1
    · have estimate := capVal a e P primes core e32 a16 a24 miss exclusions gap ⟨s,choices,ms,outside,least⟩ rank r.2.2.2.2
      rw [←canonical] at estimate
      exact estimate pr mq seed ord divides even hd
    · simp [v,Nat.factorization_eq_zero_of_not_dvd hd]
  have all := Classical.choose_spec (capChild v even) a e P primes core e32 a16 a24 miss exclusions gap ⟨s,choices,ms,outside,least⟩ rank r.2.2.2.2
  rw [←canonical] at all
  have small := all pr mq seed ord divides rfl c prod sq rem
  have sub : c.primeFactors ⊆ (range (B+1)).filter Nat.Prime := by
    intro p mp
    have prime := Nat.prime_of_mem_primeFactors mp
    have pc := Nat.dvd_of_mem_primeFactors mp
    obtain ⟨mem,nb,res,_⟩ := children p prime pc
    have bound : p≤B := by
      by_cases lit : p≤8191
      · exact lit.trans (Nat.le_max_left ..)
      have lim := small p mem (by omega) pc res nb
      have localBound : p≤b v := by simpa [b,even] using lim
      exact localBound.trans ((le_sup (f:=b) (mem_range.mpr (by omega : v<V+1))).trans (Nat.le_max_right ..))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),prime⟩
  have cm : c≤primorial B := by
    rw [←Nat.prod_primeFactors_of_squarefree sq,primorial]
    exact prod_le_prod_of_subset_of_one_le' sub (fun p m _=>(mem_filter.mp m).2.one_lt.le)
  have bound := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<257) hv) cm
  have size := Nat.le_of_dvd (by omega : 0<q-1) divides
  rw [Nat.mul_assoc] at prod
  change a≤(257^V*primorial B-1)/6
  omega
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R2
