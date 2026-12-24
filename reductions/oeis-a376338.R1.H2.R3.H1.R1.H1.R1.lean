import OMAReductions.R_oeis_a376338_R1_H2_R3_H1_R1
import Mathlib

-- Reduction oeis-a376338.R1.H2.R3.H1.R1.H1.R1 of step oeis-a376338.R1.H2.R3.H1.R1.H1
-- Credit: @minimumnz

namespace OMA.R_oeis_a376338_R1_H2_R3_H1_R1_H1_R1

/-!
For p^(2h) put m = (p^(2h)+1)/2. The term equation is
2 φ(m) + p^(2h-1) + 3 = 2m. Use scale_totient from the parent
tree to show that every prime factor of m is at least p-2.

If h is odd then (p²+1)/2 divides m. For p>7 the factor bound
forces this divisor to be prime, which is incompatible with
divisibility of its totient into φ(m). If h is even, all prime
factors exceed p and are 1 modulo 8. A repeated factor would
divide 3p-1. We get a squarefree product of k≥3 primes.

To bound h in terms of k, start with a product B of the smallest
factors and A the corresponding product of predecessors. The
difference pA-(p-1)B stays positive until the very last factor.
The next prime is at most kpB. This bounds the entire product
by (kp)^(2^k-1). Also 3 and 2^(3k+1) divide p+1. When k=3 the
only possible exponent is 4.

For p below one million the kernel checks a finite sieve. It
either exhibits a divisor too small or rules out every candidate
for the smallest prime factor by testing the two divisibilities.
-/

open Nat Finset OMA.S_oeis_a376338 OMA.R_oeis_a376338_R1_H2_R3

lemma factor_bound {m q : ℕ} (prime : q.Prime) (dvd : q ∣ m) :
    m + q*m.totient ≤ q*m := by
  obtain ⟨d,rfl⟩ := dvd
  have le := scale_totient q d
  rw [totient_prime prime,mul_comm d q] at le
  have eq := Nat.sub_add_cancel prime.one_lt.le
  nlinarith only [Nat.mul_le_mul_left q le,congrArg (fun x => q*d*x) eq]

lemma core {p h : ℕ} (hp : p.Prime) (hp4 : p%4=3) (hh : 0<h)
    (term : IsTerm (p^(2*h))) :
    ∃ m u : ℕ, 2*m = p^(2*h)+1 ∧ 2*m=p*u+1 ∧ Odd m ∧ 1 < m ∧
      u=p^(2*h-1) ∧ p ≤ u ∧ 2*m.totient+u+3=2*m := by
  have a : p^2 ≡ 1 [MOD 4] := by
    rw [Nat.ModEq,Nat.pow_mod,hp4]
  have b := a.pow h
  rw [one_pow,←pow_mul] at b
  change p^(2*h)%4=1 at b
  have c : p ≤ p^(2*h-1) := by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ 2*h-1 by omega)
  have e : p^(2*h)=p*p^(2*h-1) := by
    nth_rw 1 [←Nat.sub_add_cancel (show 1 ≤ 2*h by omega)]
    rw [_root_.pow_succ']
  let m := (p^(2*h)+1)/2
  have me : 2*m=p^(2*h)+1 := by unfold m;omega
  have mo : Odd m := by rw [odd_iff];omega
  have gt : 1 < m := by
    have w := Nat.le_mul_of_pos_right p (hp.pos.trans_le c)
    omega
  refine ⟨m,_,me,by rw [me,e],mo,gt,rfl,c,?_⟩
  have eq := term_equation term
  rw [←me,totient_mul (Nat.coprime_two_left.mpr mo),show totient 2 =1 by decide,one_mul] at eq
  have pe : (p^(2*h)).totient=p^(2*h-1)*(p-1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2*h)] using totient_prime_pow_succ hp (2*h-1)
  rw [pe] at eq
  nlinarith only [eq,me,e,congrArg (fun x => p^(2*h-1)*x) (Nat.sub_add_cancel hp.one_lt.le)]

lemma small_factor {p m u q : ℕ} (form : 2*m=p*u+1)
    (eq : 2*m.totient+u+3=2*m) (prime : q.Prime) (dvd : q ∣ m) :
    p*u+1 ≤ q*(u+3) := by
  nlinarith only [factor_bound prime dvd,form,congrArg (fun x => q*x) eq]


open Nat Finset OMA.S_oeis_a376338 OMA.R_oeis_a376338_R1_H2_R3

lemma two_part {p u m : ℕ} (hp4 : p%4=3) (form : 2*m=p*u+1)
    (eq : 2*m.totient+u+3=2*m) (dvd : p+1 ∣ u+1)
    (k : ℕ) (dv : 2^k ∣ 2*m.totient) : 2^k ∣ p+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at dv ⊢
    have f := (ih ((dvd_mul_right _ _).trans dv)).trans dvd
    have key : 2*m.totient+(p+1)=(u+1)*(p-1) := by
      nlinarith only [form,eq,congrArg (fun x => (u+1)*x) (Nat.sub_add_cancel (show 1 ≤ p by omega))]
    exact (Nat.dvd_add_right dv).mp (key.symm ▸ (Nat.mul_dvd_mul f (by omega : 2 ∣ p-1)))

lemma large {p u m q : ℕ} (form : 2*m=p*u+1)
    (eq : 2*m.totient+u+3=2*m) (pu : p ≤ u) (prime : q.Prime) (dvd : q ∣ m) :
    p ≤ q+2 := by
  have bound := small_factor form eq prime dvd
  by_contra! h
  nlinarith only [bound,pu,h,Nat.mul_le_mul_right u (show q+3 ≤ p by omega)]

lemma odd_height {p u m h : ℕ} (hp : p.Prime) (hp8 : 8 ∣ p+1)
    (form : 2*m=p*u+1) (eq : 2*m.totient+u+3=2*m)
    (pu : p ≤ u) (hu : u=p^(2*h-1)) (hh : Odd h)
    (me : 2*m=p^(2*h)+1) : p^(2*h)=49 := by
  have d : p^2+1 ∣ 2*m := by
    rw [me,pow_mul]
    simpa using hh.nat_add_dvd_pow_add_pow (p^2) 1
  by_cases e : p=7
  · subst p
    have b := small_factor form eq (by decide : Nat.Prime 5)
      (Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by omega)
        (dvd_trans (by decide : 2*5 ∣ 7^2+1) d))
    omega
  have pl : 15 ≤ p := by omega
  have half : ∃ n : ℕ, p^2+1=2*n := by
    have w : p^2 ≡ 1 [MOD 2] := by
      rw [Nat.ModEq,Nat.pow_mod,show p%2=1 by omega]
    change p^2%2=1 at w
    exact ⟨(p^2+1)/2,by omega⟩
  obtain ⟨n,en⟩ := half
  rw [en] at d
  have dv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) d
  have nl : 1 < n := by nlinarith
  have np : n.Prime := by
    by_contra no
    have b := large form eq pu (Nat.minFac_prime (show n ≠ 1 by omega))
      (dvd_trans (minFac_dvd _) dv)
    have t := Nat.minFac_sq_le_self (by omega : 0 < n) no
    nlinarith [Nat.pow_le_pow_left b 2]
  have r := Nat.totient_dvd_of_dvd dv
  rw [Nat.totient_prime np] at r
  have t : p-1 ∣ n-1 := by
    refine ⟨(p+1)/2,?_⟩
    have a : 2*((p+1)/2)=p+1 := by omega
    nlinarith only [en,congrArg (fun x => x*(p-1)) a,Nat.sub_add_cancel nl.le,
      congrArg (fun x => x*(p+1)) (Nat.sub_add_cancel (show 1 ≤ p by omega))]
  have z : 2*m.totient+2=u*(p-1) := by
    nlinarith only [form,eq,congrArg (fun x => u*x) (Nat.sub_add_cancel hp.one_lt.le)]
  have two : p-1 ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right (t.trans r) 2)).mp
    (z.symm ▸ dvd_mul_left _ _)
  have := Nat.le_of_dvd (by decide : 0 < 2) two
  omega


open Nat Finset OMA.S_oeis_a376338 OMA.R_oeis_a376338_R1_H2_R3

lemma strong_factor {p u m q : ℕ} (hp : 7 ≤ p) (form : 2*m=p*u+1)
    (eq : 2*m.totient+u+3=2*m) (pu : p^3 ≤ u) (prime : q.Prime)
    (dvd : q ∣ m) (c : q%4=1) (hp4 : p%4=3) : p+2 ≤ q := by
  by_contra! h
  have bound := small_factor form eq prime dvd
  have le : q+2 ≤ p := by omega
  have up : 3*p ≤ u := by nlinarith [Nat.mul_le_mul_left p (show 3 ≤ p^2 by nlinarith)]
  nlinarith only [Nat.mul_le_mul_right u le,bound,le,up]

lemma no_squares {p u m : ℕ} (hp : 7 ≤ p) (hp4 : p%4=3)
    (form : 2*m=p*u+1) (eq : 2*m.totient+u+3=2*m)
    (big : ∀ q ∈ m.primeFactors, p+2 ≤ q) : Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q pq dvd
  have dm := (dvd_mul_right q q).trans dvd
  have b := big q (Nat.mem_primeFactors.mpr ⟨pq,dm,by omega⟩)
  have v := Nat.totient_dvd_of_dvd dvd
  rw [←sq,Nat.totient_prime_pow_succ pq 1,pow_one] at v
  have dq := (dvd_mul_right _ _).trans v
  have a : q ∣ u+3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right dq 2)).mp
    (by rw [show 2*m.totient+(u+3) = 2*m by omega];exact dvd_mul_of_dvd_right dm _)
  have sub : q ∣ 3*p-1 := by
    have e : p*(u+3)=2*m+(3*p-1) := by nlinarith [Nat.sub_add_cancel (show 1 ≤ 3*p by omega)]
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right dm 2)).mp
      (by rw [←e];exact dvd_mul_of_dvd_right a _)
  have cop : q.Coprime 4 := pq.coprime_iff_not_dvd.mpr
    (fun k => by have := Nat.le_of_dvd (by decide : 0<4) k;omega)
  have t := Nat.le_of_dvd (by omega : 0 < 3*p-1) (cop.mul_dvd_of_dvd_of_dvd sub (by omega))
  omega

lemma order_eight {p q t : ℕ} (pq : q.Prime) (big : 2 < q) (dv : q ∣ p^(4*t)+1) :
    8 ∣ q-1 := by
  have : Fact q.Prime := ⟨pq⟩
  let x := (p:ZMod q)^t
  have h : x^4+1 = 0 := by
    rw [Nat.mul_comm, pow_mul] at dv
    simpa [x] using (ZMod.natCast_eq_zero_iff _ q).mpr dv
  have n : x^4 ≠ 1 := by
    intro e
    rw [e] at h
    have d : q ∣ 2 := (ZMod.natCast_eq_zero_iff _ q).mp (by push_cast;linear_combination h)
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  have nz : x ≠ 0 := by intro e; simp [e] at h
  have o : orderOf x = 2^(2+1) := orderOf_eq_prime_pow (p:=2) (n:=2) n
    (by change x^8=1;linear_combination (x^4-1)*h)
  have k := ZMod.orderOf_dvd_card_sub_one nz
  rw [o] at k
  exact k


open Nat Finset OMA.S_oeis_a376338 OMA.R_oeis_a376338_R1_H2_R3

lemma many {p u m : ℕ} (hp : 7 ≤ p) (hm : 1 < m)
    (form : 2*m=p*u+1) (eq : 2*m.totient+u+3=2*m)
    (pu : p^3 ≤ u) (sfree : Squarefree m)
    (big : ∀ q ∈ m.primeFactors, p+2 ≤ q) : 3 ≤ m.primeFactors.card := by
  have prod := Nat.prod_primeFactors_of_squarefree sfree
  have tm : m.totient=∏ q ∈ m.primeFactors, (q-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,prod,Nat.div_self (by omega),one_mul]
  have hu : 3*p^2 ≤ u := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
  have hh : 0 < m.primeFactors.card := Finset.card_pos.mpr
    ⟨m.minFac,Nat.mem_primeFactors.mpr ⟨minFac_prime (by omega),minFac_dvd _,by omega⟩⟩
  by_contra! h
  rcases (show m.primeFactors.card=1 ∨ m.primeFactors.card=2 by omega) with one|two
  · obtain ⟨q,t⟩ := Finset.card_eq_one.mp one
    rw [t,prod_singleton] at prod tm
    omega
  · obtain ⟨q,r,ne,t⟩ := Finset.card_eq_two.mp two
    have bq := big q (by simp [t])
    have br := big r (by simp [t])
    rw [t,prod_pair ne] at prod tm
    have de : m.totient+q+r=m+1 := by
      nlinarith only [tm,prod,congrArg (fun a => a*(r-1)) (Nat.sub_add_cancel (show 1 ≤ q by omega)),
        congrArg (fun a => q*a) (Nat.sub_add_cancel (show 1 ≤ r by omega)),
        Nat.sub_add_cancel (show 1 ≤ r by omega)]
    have qr : 2*(q+r)=u+5 := by omega
    have b : (p+1)*(q+r) ≤ m+(p+1)^2 := by
      nlinarith only [prod,show p+1 ≤ q by omega,show p+1 ≤ r by omega]
    nlinarith only [b,congrArg (fun a => (p+1)*a) qr,form,hu,show 0 ≤ p by omega]

lemma three_part {p u m : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (form : 2*m=p*u+1) (eq : 2*m.totient+u+3=2*m) (sfree : Squarefree m)
    (me : m%3=1) : 3 ∣ p+1 := by
  have n3 : ¬ 3 ∣ p := by
    intro d
    rcases (Nat.dvd_prime hp).mp d with h|h <;> omega
  by_contra no
  have p3 : p ≡ 1 [MOD 3] := by change p%3=1;omega
  have e := p3.mul_right u
  rw [one_mul,show p*u = 2*m-1 by omega] at e
  have a := (Nat.modEq_iff_dvd' (show u ≤ 2*m-1 by omega)).mp e.symm
  have bad : m.totient%3=2 := by omega
  have prod := Nat.prod_primeFactors_of_squarefree sfree
  have tm : m.totient=∏ q ∈ m.primeFactors, (q-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,prod,Nat.div_self (by omega),one_mul]
  have g (q : ℕ) (hq : q ∈ m.primeFactors) : (q-1)%3=1 := by
    have d := Nat.dvd_of_mem_primeFactors hq
    have v := Nat.totient_dvd_of_dvd d
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)] at v
    have x : ¬ 3 ∣ q := fun h => by have := h.trans d;omega
    have y : ¬ 3 ∣ q-1 := fun h => by have := h.trans v;omega
    omega
  have induction_step (S : Finset ℕ) (sub : S ⊆ m.primeFactors) :
      (∏ q ∈ S, (q-1))%3=1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S n ih =>
      rw [prod_insert n,Nat.mul_mod,g a (sub (mem_insert_self _ _)),
        ih (fun _ hk => sub (mem_insert_of_mem hk))]
  rw [tm,induction_step _ (Finset.Subset.refl _)] at bad
  omega


open Nat Finset OMA.S_oeis_a376338 OMA.R_oeis_a376338_R1_H2_R3

lemma lose (S : Finset ℕ) (r : ℕ) (low : ∀ q ∈ S, r ≤ q) :
    r * (∏ q ∈ S, q) ≤ r * (∏ q ∈ S, (q-1)) + S.card * (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S n ih =>
    have qr := low q (mem_insert_self _ _)
    have h := ih (fun _ hk => low _ (mem_insert_of_mem hk))
    have d : ∏ a ∈ S, (a-1) ≤ ∏ a ∈ S, a :=
      Finset.prod_le_prod' (fun i _ => Nat.sub_le i 1)
    rw [prod_insert n,prod_insert n,card_insert_of_notMem n]
    have z := Nat.mul_le_mul qr d
    have v := Nat.mul_le_mul_right (r * ∏ a ∈ S, (a-1)) (show q ≤ q-1+1 by omega)
    linarith only [Nat.mul_le_mul_left q h,z,v]

lemma pred_le (S : Finset ℕ) : ∏ a ∈ S, (a-1) ≤ ∏ a ∈ S, a :=
  Finset.prod_le_prod' (fun i _ => Nat.sub_le i 1)

lemma next_bound {S T : Finset ℕ} {p r : ℕ} (hp : 7 ≤ p)
    (all : ∀ q ∈ S, p+2 ≤ q) (sub : T ⊆ S)
    (rr : r ∈ S \ T) (low : ∀ q ∈ S \ T, r ≤ q)
    (eq : 2*p*(∏ q ∈ S, (q-1))+3*p=2*(p-1)*(∏ q ∈ S, q)+1) :
    r ≤ S.card * p * (∏ q ∈ T, q) := by
  let U := S \ T
  let A := ∏ q ∈ T, (q-1)
  let B := ∏ q ∈ T, q
  let C := ∏ q ∈ U, (q-1)
  let D := ∏ q ∈ U, q
  have eq' : 2*p*A*C+3*p=2*(p-1)*B*D+1 := by
    rw [←prod_sdiff sub,←prod_sdiff sub (f:=fun i => i)] at eq
    unfold A B C D U
    linarith only [eq]
  have lt : C < D := by
    refine Finset.prod_lt_prod (fun q h => by have := all q (mem_sdiff.mp h).1;omega) (fun q _ => Nat.sub_le q 1) ⟨r,rr,?_⟩
    have w := all r (mem_sdiff.mp rr).1
    omega
  have ap : p ≤ A ∨ T=∅ := by
    rcases T.eq_empty_or_nonempty with e|⟨a,ha⟩
    · exact Or.inr e
    left
    have a1 : p ≤ a-1 := by have := all a (sub ha);omega
    exact a1.trans (Finset.single_le_prod' (f:=fun i : ℕ => i-1) (fun q h => by have := all q (sub h); omega) ha)
  have pos : (p-1)*B < p*A := by
    rcases ap with ha|ht
    · by_contra! h
      linarith only [Nat.mul_le_mul_right D h,Nat.mul_le_mul_left (p*A) (show C+1 ≤ D by omega),
        Nat.mul_le_mul_left p ha,eq',show p*p ≥ 7*p by nlinarith]
    · simp [A,B,ht];omega
  have h : D + p*A*C < p*A*D := by
    linarith only [eq',hp,Nat.mul_le_mul_right D (show (p-1)*B+1 ≤ p*A by omega)]
  have rh : r*D ≤ r*C+U.card*D := lose U r low
  have dpos : 0 < D := by omega
  apply Nat.le_of_mul_le_mul_right _ dpos
  have ab : A ≤ B := pred_le T
  have cp : U.card ≤ S.card := card_le_card sdiff_subset
  change r*D ≤ S.card*p*B*D
  linarith only [Nat.mul_le_mul_left r h.le,Nat.mul_le_mul_left (p*A) rh,
    Nat.mul_le_mul_right D (Nat.mul_le_mul (Nat.mul_le_mul_right p cp) ab)]


open Nat Finset OMA.S_oeis_a376338 OMA.R_oeis_a376338_R1_H2_R3

lemma product_limit {S : Finset ℕ} {p : ℕ} (hp : 7 ≤ p)
    (all : ∀ q ∈ S, p+2 ≤ q)
    (eq : 2*p*(∏ q ∈ S, (q-1))+3*p=2*(p-1)*(∏ q ∈ S, q)+1) :
    ∏ q ∈ S, q ≤ (S.card*p)^(2^S.card-1) := by
  let K := S.card*p
  suffices aux : ∀ T : Finset ℕ, T ⊆ S → (∀ a ∈ T, ∀ b ∈ S \ T, a ≤ b) →
      ∏ q ∈ T, q ≤ K^(2^T.card-1) from aux S (Subset.refl _) (by simp)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro sub first
    rcases T.eq_empty_or_nonempty with e|ne
    · simp [e]
    let r := T.max' ne
    have hr : r ∈ T := T.max'_mem ne
    have top (a) (ha : a ∈ T) : a ≤ r := T.le_max' a ha
    have low (b) (hb : b ∈ S \ T.erase r) : r ≤ b := by
      obtain ⟨bs,bn⟩ := mem_sdiff.mp hb
      by_cases e : b=r
      · exact e.ge
      · exact first r hr b (mem_sdiff.mpr ⟨bs,fun t => bn (mem_erase.mpr ⟨e,t⟩)⟩)
    have sub' := (erase_subset r T).trans sub
    have br : r ≤ K * (∏ q ∈ T.erase r, q) := next_bound hp all sub'
      (mem_sdiff.mpr ⟨sub hr,notMem_erase _ _⟩) low eq
    have small := ih (T.erase r) (erase_ssubset hr) sub'
      (fun a ha b hb => (top a (mem_erase.mp ha).2).trans (low b hb))
    have exponent : 2^T.card-1=(2^(T.erase r).card-1)+(1+(2^(T.erase r).card-1)) := by
      have card : T.card = (T.erase r).card+1 := by
        rw [card_erase_of_mem hr];have := card_pos.mpr ne;omega
      nth_rw 1 [card]
      rw [pow_succ]
      have := pow_pos (by decide : 0 < 2) (T.erase r).card
      omega
    rw [←prod_erase_mul T _ hr,exponent,pow_add,pow_add K 1,pow_one]
    exact Nat.mul_le_mul small (br.trans (Nat.mul_le_mul_left K small))

lemma min_base {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) (d : 2^(3*k+1) ∣ p+1)
    (d3 : 3 ∣ p+1) : 6143 ≤ p := by
  have v : 1024 ∣ p+1 := dvd_trans (pow_dvd_pow 2 (by omega : 10 ≤ 3*k+1)) d
  by_contra! t
  have := hp.two_le
  have e : p = 3071 := by omega
  have dt : 37 ∣ p := e.symm ▸ (by decide : 37 ∣ 3071)
  rcases (Nat.dvd_prime hp).mp dt with w|w <;> omega

lemma four_exp {p t : ℕ} (hp : 6143 ≤ p) (ht : 0 < t)
    (b : p^(4*t)+1 ≤ 2*(3*p)^(2^3-1)) : t=1 := by
  by_contra! no
  have a : p^8 ≤ p^(4*t) := Nat.pow_le_pow_right (by omega) (by omega)
  change p^(4*t)+1 ≤ 2*(3*p)^7 at b
  linarith only [a,b,Nat.mul_le_mul_right (p^7) (show 4374 ≤ p by omega)]


open Nat Finset OMA.S_oeis_a376338 OMA.R_oeis_a376338_R1_H2_R3

lemma candidates {p h : ℕ} (hp : p.Prime) (hp4 : p%4=3) (hh : 0<h)
    (cond : ∀ d ∈ (p^(2*h)+1).primeFactors, d=2 ∨ d%4=1)
    (term : IsTerm (p^(2*h))) (ne : p^(2*h) ≠ 49) :
    ∃ (t : ℕ) (S : Finset ℕ), h=2*t ∧ 0<t ∧
      3 ≤ S.card ∧ S.card < 4*t ∧ 6143 ≤ p ∧ 3 ∣ p+1 ∧ 2^(3*S.card+1) ∣ p+1 ∧
      (∀ q ∈ S, q.Prime ∧ p+2 ≤ q ∧ 8 ∣ q-1) ∧
      2*(∏ q ∈ S, q)=p^(4*t)+1 ∧
      2*p*(∏ q ∈ S, (q-1))+3*p=2*(p-1)*(∏ q ∈ S, q)+1 ∧
      p^(4*t)+1 ≤ 2*(S.card*p)^(2^S.card-1) ∧
      (∀ a : ℕ, 9 ≤ a → a%8=1 → a ∣ p^(4*t)+1 → p < a) ∧
      ∃ q ∈ S, q ≤ S.card*p := by
  obtain ⟨m,u,me,form,mo,ml,hu,pu,eq⟩ := core hp hp4 hh term
  have dud : p+1 ∣ u+1 := by
    rw [hu]
    have o : Odd (2*h-1) := by rw [odd_iff];omega
    simpa using o.nat_add_dvd_pow_add_pow p 1
  have cc (q) (qmem : q ∈ m.primeFactors) : q%4=1 := by
    have dv := dvd_of_mem_primeFactors qmem
    have q2 : q ≠ 2 := by intro e; exact mo.not_two_dvd_nat (e ▸ dv)
    exact (cond q (Nat.mem_primeFactors.mpr ⟨prime_of_mem_primeFactors qmem,by
      rw [←me];exact dvd_mul_of_dvd_right dv _,by omega⟩)).resolve_left q2
  have d4 : 4 ∣ m.totient := by
    have z := Nat.totient_dvd_of_dvd (minFac_dvd m)
    have pr := minFac_prime (show m ≠ 1 by omega)
    rw [totient_prime pr] at z
    have w := cc m.minFac (Nat.mem_primeFactors.mpr ⟨pr,minFac_dvd _,by omega⟩)
    exact dvd_trans (by omega : 4 ∣ m.minFac-1) z
  have p8 : 8 ∣ p+1 := two_part hp4 form eq dud 3 (Nat.mul_dvd_mul_left 2 d4)
  have p7 : 7 ≤ p := by omega
  obtain ⟨t,rfl⟩ : 2 ∣ h := by
    by_contra no
    exact ne (odd_height hp p8 form eq pu hu (by rw [odd_iff];omega) me)
  have ht : 0<t := by omega
  rw [show 2*(2*t)=4*t by omega] at me hu
  have up : p^3 ≤ u := by rw [hu];exact Nat.pow_le_pow_right hp.pos (by omega)
  let S := m.primeFactors
  have big (q) (mem : q ∈ S) : p+2 ≤ q :=
    strong_factor p7 form eq up (prime_of_mem_primeFactors mem)
      (dvd_of_mem_primeFactors mem) (cc q mem) hp4
  have free := no_squares p7 hp4 form eq big
  have k : 3 ≤ S.card := many p7 ml form eq up free big
  have facts (q) (mem : q ∈ S) : q.Prime ∧ p+2 ≤ q ∧ 8 ∣ q-1 := by
    have ql := big q mem
    refine ⟨prime_of_mem_primeFactors mem,ql,order_eight (p:=p) (t:=t)
      (prime_of_mem_primeFactors mem) (by omega) ?_⟩
    rw [←me]
    exact dvd_mul_of_dvd_right (dvd_of_mem_primeFactors mem) _
  have prod : ∏ q ∈ S, q = m := Nat.prod_primeFactors_of_squarefree free
  have tm : m.totient=∏ q ∈ S, (q-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree free,
      Nat.div_self (by omega),one_mul]
  have d := prod_dvd_prod_of_dvd (s:=S) (fun _ : ℕ => 8) (fun q => q-1)
    (fun q hq => (facts q hq).2.2)
  rw [prod_const,←tm] at d
  have p2 : 2^(3*S.card+1) ∣ p+1 := by
    apply two_part hp4 form eq dud
    rw [pow_succ, mul_comm _ 2, pow_mul]
    exact Nat.mul_dvd_mul_left 2 d
  have d3 : 3 ∣ p+1 := by
    have nd : ¬3 ∣ p := fun v => by rcases (Nat.dvd_prime hp).mp v with g|g <;> omega
    have g : p^2 ≡ 1 [MOD 3] := by
      rw [Nat.ModEq,Nat.pow_mod]
      rcases (show p%3=1 ∨ p%3=2 by omega) with l|l <;> rw [l]
    have l := g.pow (2*t)
    rw [←pow_mul,show 2*(2*t)=4*t by omega,one_pow] at l
    change p^(4*t)%3 = 1 at l
    exact three_part hp p7 form eq free (by omega)
  have ep : 2*p*(∏ q ∈ S, (q-1))+3*p=2*(p-1)*(∏ q ∈ S, q)+1 := by
    rw [←tm,prod]
    linarith only [congrArg (fun a => a*p) eq,form,
      congrArg (fun a => 2*m*a) (Nat.sub_add_cancel hp.one_lt.le)]
  have sp : 2*(∏ q ∈ S, q)=p^(4*t)+1 := by rw [prod,me]
  have ce : S.card < 4*t := by
    have b : (∏ _q ∈ S, p) ≤ (∏ q ∈ S, q) := Finset.prod_le_prod' (fun q hq => by have := big q hq;omega)
    rw [prod_const,prod] at b
    by_contra! h
    have a := (Nat.pow_le_pow_right hp.pos h).trans b
    omega
  have small (a : ℕ) (la : 9 ≤ a) (mod : a%8=1) (da : a ∣ p^(4*t)+1) : p < a := by
    rw [←me] at da
    have co : a.Coprime 2 := Nat.coprime_two_right.mpr (by rw [odd_iff]; omega)
    have am := co.dvd_of_dvd_mul_left da
    have pr := minFac_prime (show a ≠ 1 by omega)
    have dm := (minFac_dvd a).trans am
    have v := big a.minFac (Nat.mem_primeFactors.mpr ⟨pr,dm,by omega⟩)
    have := Nat.minFac_le (by omega : 0 < a)
    omega
  refine ⟨t,S,rfl,ht,k,ce,min_base hp k p2 d3,d3,p2,facts,sp,ep,?_,small,?_⟩
  · rw [←sp]
    exact Nat.mul_le_mul_left _ (product_limit p7 big ep)
  · have nonempty := Finset.card_pos.mp (show 0 < S.card by omega)
    let q := S.min' nonempty
    have hq : q ∈ S := S.min'_mem nonempty
    refine ⟨q,hq,?_⟩
    simpa using next_bound (T:=∅) (r:=q) p7 big (empty_subset S)
      (by simpa using hq) (fun r hr => S.min'_le r (mem_sdiff.mp hr).1) ep


open Nat Finset

lemma index_bound {p k t : ℕ} (hp : 6143 ≤ p) (lt : p < 1000000)
    (k3 : 3 ≤ k) (kt : k < 4*t)
    (d : 2^(3*k+1) ∣ p+1) (d3 : 3 ∣ p+1)
    (b : p^(4*t)+1 ≤ 2*(k*p)^(2^k-1)) :
    ∃ i, 0 < i ∧ p+1=3*2^(3*k+1)*i ∧
      ((k=3 ∧ i≤325 ∧ t=1) ∨ (k=4 ∧ i≤40 ∧ 2≤t ∧ t≤4) ∨
       (k=5 ∧ i≤5 ∧ 2≤t ∧ t≤10)) := by
  obtain ⟨i,hi⟩ := ((show Coprime 3 2 by decide).pow_right (3*k+1)).mul_dvd_of_dvd_of_dvd d3 d
  refine ⟨i,by by_contra! e;rw [show i=0 by omega,mul_zero] at hi;omega,hi,?_⟩
  have k6 : k<6 := by
    by_contra! no
    have dvd : 2^19 ∣ p+1 := dvd_trans (pow_dvd_pow _ (by omega : 19 ≤ 3*k+1)) d
    omega
  rcases (show k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,by omega,four_exp hp (by omega) b⟩
  · refine Or.inr (Or.inl ⟨rfl,by omega,by omega,?_⟩)
    by_contra! no
    have a : p^20 ≤ p^(4*t) := Nat.pow_le_pow_right (by omega) (by omega)
    have c : 2*4^15 ≤ p^5 := le_trans (by decide) (Nat.pow_le_pow_left hp _)
    change p^(4*t)+1 ≤ 2*(4*p)^15 at b
    linarith only [a,b,Nat.mul_le_mul_right (p^15) c]
  · refine Or.inr (Or.inr ⟨rfl,by omega,by omega,?_⟩)
    by_contra! no
    have a : p^44 ≤ p^(4*t) := Nat.pow_le_pow_right (by omega) (by omega)
    have c : 2*5^31 ≤ p^13 := le_trans (by decide) (Nat.pow_le_pow_left hp _)
    change p^(4*t)+1 ≤ 2*(5*p)^31 at b
    linarith only [a,b,Nat.mul_le_mul_right (p^31) c]


open Nat
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma tested {p k t : ℕ} (hp : p.Prime) (pl : 6143 ≤ p)
    (lt : p < 1000000) (k3 : 3 ≤ k) (kt : k < 4*t)
    (d : 2^(3*k+1) ∣ p+1) (d3 : 3 ∣ p+1)
    (b : p^(4*t)+1 ≤ 2*(k*p)^(2^k-1))
    (small : ∀ a : ℕ, 9 ≤ a → a%8=1 → a ∣ p^(4*t)+1 → p < a)
    {q : ℕ} (hq : q%8=1) (lq : 9 ≤ q) (uq : q ≤ k*p)
    (dn : q ∣ p^(4*t)+1) (df : q-1 ∣ p^(4*t)*(p-1)-2*p) : False := by

  let block (n f p : ℕ) : ℕ → ℕ → Bool → Bool :=
    Nat.rec (motive:=fun _ => ℕ → Bool → Bool)
      (fun _ b => b)
      (fun _ prev r b =>
        if Nat.beq (Nat.mod n r) 0 then
          if Nat.ble r p then true
          else if Nat.beq (Nat.mod f (Nat.sub r 1)) 0 then false
          else prev (Nat.add r 8) b
        else prev (Nat.add r 8) b)

  let walk (n f p : ℕ) : ℕ → ℕ → Bool :=
    Nat.rec (motive:=fun _ => ℕ → Bool)
      (fun _ => true)
      (fun _ prev r => block n f p 256 r (prev (Nat.add r 2048)))

  let trial (p k t : ℕ) :=
    let w := p^(4*t)
    walk (w+1) (w*(p-1)-2*p) p (k*p/2048+1) 9

  let good (i k : ℕ) :=
    let p := 3*2^(3*k+1)*i-1
    Bool.not (Nat.beq (Nat.gcd p (1000!)) 1) ||
      if k=3 then trial p k 1 else
      (List.range' 2 (if k=4 then 3 else 9)).all (trial p k)

  have block_false {n f p q : ℕ} (dn : q ∣ n) (df : q-1 ∣ f)
      (small : ∀ d : ℕ, 9 ≤ d → d%8=1 → d ∣ n → p < d)
      (hq : q%8=1) (b : Bool) (m r : ℕ) (lr : 9 ≤ r) (ar : r%8=1)
      (l : r ≤ q) (u : q < r+8*m ∨ b=false) : block n f p m r b = false := by
    induction m generalizing r with
    | zero =>
      change b=false
      exact u.resolve_left (by omega)
    | succ m ih =>
      change (if Nat.beq (n%r) 0 then
          if Nat.ble r p then true
          else if Nat.beq (f%(r-1)) 0 then false else block n f p m (r+8) b
        else block n f p m (r+8) b) = false
      simp only [Nat.beq_eq,Nat.ble_eq,←Nat.dvd_iff_mod_eq_zero]
      rcases eq_or_lt_of_le l with e|lt
      · subst r
        rw [if_pos dn,if_neg (not_le.mpr (small q lr ar dn)),if_pos df]
      · have tail := ih (r+8) (by omega) (by omega) (by omega)
          (u.imp_left (by omega))
        rw [tail]
        split
        · rename_i d
          rw [if_neg (not_le.mpr (small r lr ar d))]
          simp
        · rfl

  have walk_false {n f p q : ℕ} (dn : q ∣ n) (df : q-1 ∣ f)
      (small : ∀ d : ℕ, 9 ≤ d → d%8=1 → d ∣ n → p < d)
      (hq : q%8=1) (m r : ℕ) (lr : 9 ≤ r) (ar : r%8=1)
      (l : r ≤ q) (u : q < r+2048*m) : walk n f p m r = false := by
    induction m generalizing r with
    | zero => omega
    | succ m ih =>
      change block n f p 256 r (walk n f p m (r+2048)) = false
      refine block_false dn df small hq (walk n f p m (r+2048)) 256 r lr ar l ?_
      by_cases t : q < r+2048
      · exact Or.inl t
      · exact Or.inr (ih _ (by omega) (by omega) (by omega) (by omega))

  have join (k a b c : ℕ) (ha : (List.range' a b).all (fun i => good i k) = true)
      (hb : (List.range' (a+b) c).all (fun i => good i k) = true) :
      (List.range' a (b+c)).all (fun i => good i k) = true := by
    rw [← List.range'_append_1,List.all_append,ha,hb]
    rfl
  have cert : (List.range' 1 325).all (fun i => good i 3) = true ∧
        (List.range' 1 40).all (fun i => good i 4) = true ∧
        (List.range' 1 5).all (fun i => good i 5) = true := by
    refine ⟨?_,?_,?_⟩
    · refine join 3 1 44 281 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 45 12 269 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 57 14 255 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 71 11 244 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 82 14 230 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 96 20 210 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 116 1 209 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 117 55 154 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 172 1 153 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 173 49 104 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 222 1 103 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 223 17 86 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 240 1 85 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 241 1 84 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 242 1 83 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 243 13 70 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 256 1 69 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 257 19 50 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 276 1 49 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 277 4 45 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 281 1 44 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 282 35 9 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 3 317 1 8 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      unfold good trial walk block
      as_aux_lemma => decide +kernel
    · refine join 4 1 11 29 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      refine join 4 12 1 28 ?_ ?_
      · unfold good trial walk block
        as_aux_lemma => decide +kernel
      unfold good trial walk block
      as_aux_lemma => decide +kernel
    · unfold good trial walk block
      as_aux_lemma => decide +kernel
  obtain ⟨i,il,ip,sel⟩ := index_bound pl lt k3 kt d d3 b
  have g : good i k = true := by
    rcases sel with ⟨rfl,_,_⟩|⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩
    · exact List.all_eq_true.mp cert.1 i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)
    · exact List.all_eq_true.mp cert.2.1 i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)
    · exact List.all_eq_true.mp cert.2.2 i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)
  have co : p.gcd (1000!) = 1 :=
    (hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h;omega)).gcd_eq_one
  simp only [good,←ip,Nat.add_sub_cancel,co,Nat.beq_refl,Bool.not_true,Bool.false_or] at g
  have tr : trial p k t = true := by
    rcases sel with ⟨rfl,_,rfl⟩|⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩
    · exact g
    · exact List.all_eq_true.mp (show (List.range' 2 3).all (trial p 4) = true from g)
        t (List.mem_range'.mpr ⟨t-2,by omega,by omega⟩)
    · exact List.all_eq_true.mp (show (List.range' 2 9).all (trial p 5) = true from g)
        t (List.mem_range'.mpr ⟨t-2,by omega,by omega⟩)
  have no := walk_false dn df small hq (k*p/2048+1) 9 (by decide) rfl lq (by omega)
  exact Bool.false_ne_true (no.symm.trans tr)

open Nat Finset OMA.S_oeis_a376338

/-- Three odd prime factors force a fourth power. The two equations give
the product and sum of the last two primes once q is chosen. -/
def H1 : Prop := ∀ p q r s : ℕ, p.Prime → 1000000 ≤ p → 3072 ∣ p+1 →
    q.Prime → r.Prime → s.Prime → p+2 ≤ q → q ≤ 3*p → p+2 ≤ r → p+2 ≤ s →
    8 ∣ q-1 → 8 ∣ r-1 → 8 ∣ s-1 → q ≠ r → q ≠ s → r ≠ s →
    2*q*r*s=p^4+1 → 2*(q-1)*(r-1)*(s-1)+p^3+3 ≠ p^4+1

/-- Larger squarefree odd parts, with an upper bound on the exponent
for each fixed factor count. -/
def H2 : Prop := ∀ (p t : ℕ) (S : Finset ℕ), p.Prime → 1000000 ≤ p → 2 ≤ t →
    4 ≤ S.card → S.card < 4*t → 3 ∣ p+1 → 2^(3*S.card+1) ∣ p+1 →
    (∀ q ∈ S, q.Prime ∧ p+2 ≤ q ∧ 8 ∣ q-1) →
    (∃ q ∈ S, q ≤ S.card*p) →
    p^(4*t)+1 ≤ 2*(S.card*p)^(2^S.card-1) →
    2*(∏ q ∈ S, q)=p^(4*t)+1 →
    2*p*(∏ q ∈ S, (q-1))+3*p ≠ 2*(p-1)*(∏ q ∈ S, q)+1

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R3_H1_R1.H1 := by
  intro three more p h hp hp4 hh cond term
  by_contra ne
  obtain ⟨t,S,_,ht,k3,kt,pl,d3,d,facts,sp,ep,b,small,q,hq,uq⟩ :=
    candidates hp hp4 hh cond term ne
  obtain ⟨pq,ql,q8⟩ := facts q hq
  have calcF : p^(4*t)*(p-1)=2*p*(∏ q ∈ S, (q-1))+2*p := by
    linarith only [ep,congrArg (fun a => a*(p-1)) sp,Nat.sub_add_cancel hp.one_lt.le]
  have lo : 1000000 ≤ p := by
    by_contra! lt
    have qn : q ∣ p^(4*t)+1 := by
      rw [←sp]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => i) hq) _
    have qf : q-1 ∣ p^(4*t)*(p-1)-2*p := by
      rw [calcF,Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => i-1) hq) _
    exact tested hp pl lt k3 kt d d3 b small (by omega : q%8=1) (by omega) uq qn qf
  by_cases eq : S.card=3
  · rw [eq] at b uq d
    obtain rfl := four_exp pl ht b
    have n : (S.erase q).card = 2 := by rw [card_erase_of_mem hq,eq]
    obtain ⟨r,s,rs,pair⟩ := Finset.card_eq_two.mp n
    have mr := Finset.mem_erase.mp (show r ∈ S.erase q by simp [pair])
    have ms := Finset.mem_erase.mp (show s ∈ S.erase q by simp [pair])
    obtain ⟨pr,rl,r8⟩ := facts r mr.2
    obtain ⟨ps,sl,s8⟩ := facts s ms.2
    have d0 : 3072 ∣ p+1 := (show Coprime 3 1024 by decide).mul_dvd_of_dvd_of_dvd d3 d
    apply three p q r s hp lo d0 pq pr ps ql uq rl sl q8 r8 s8 mr.1.symm ms.1.symm rs
    · rw [←prod_erase_mul S _ hq,pair,prod_pair rs] at sp
      change 2*(r*s*q) = p^4+1 at sp
      linarith only [sp]
    · rw [←prod_erase_mul S _ hq,pair,prod_pair rs] at calcF
      change p^4*(p-1)=2*p*((r-1)*(s-1)*(q-1))+2*p at calcF
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      linarith only [calcF,congrArg (fun a => p^4*a) (Nat.sub_add_cancel hp.one_lt.le)]
  · exact more p t S hp lo (by omega) (by omega) kt d3 d facts ⟨q,hq,uq⟩ b sp ep

end OMA.R_oeis_a376338_R1_H2_R3_H1_R1_H1_R1
