import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-! Removing the largest prime reconstructs both its value and the exponent from one divisor. A certified cardinality cutoff and the Mersenne obstruction exclude two families before the terminal split. Credit: @smrivero. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R3


theorem support_iff {a M N : ℕ} (ha : 0 < a) (hm : 0 < M) (hn : ¬2 ∣ N) :
    ((2^a+1)*131072*M = 2^(a+1)*73359*N) ↔
    (a = M.factorization 2 + 16 ∧
      73359*N = 65536*M+(ordCompl[2] M)) := by
  have twopow : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
  have seedOdd : ¬2 ∣ 2^a+1 := by omega
  have npos : N ≠ 0 := fun e => hn (e ▸ dvd_zero 2)
  have split : 2^M.factorization 2 * (ordCompl[2] M) = M :=
    Nat.ordProj_mul_ordCompl_eq_self M 2
  constructor
  · intro eqn
    have val := congrArg (fun x : ℕ => x.factorization 2) eqn
    change (((2^a+1)*2^17)*M).factorization 2 = ((2^(a+1)*73359)*N).factorization 2 at val
    simp only [Nat.factorization_mul (by positivity : (2^a+1)*2^17 ≠ 0) hm.ne',
      Nat.factorization_mul (by positivity : 2^(a+1)*73359 ≠ 0) npos,
      Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) (by decide : (2:ℕ)^17 ≠ 0),
      Nat.factorization_mul (by positivity : (2:ℕ)^(a+1) ≠ 0) (by decide : (73359:ℕ) ≠ 0),
      Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd seedOdd,Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 73359)] at val
    have av : a=M.factorization 2+16 := by omega
    refine ⟨av,?_⟩
    have fix (x : ℕ) (h : ¬2 ∣ x) : (ordCompl[2] x) = x :=
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd x Nat.prime_two).mpr (Or.inr h)
    have odd := congrArg (fun x : ℕ => ordCompl[2] x) eqn
    change (ordCompl[2] ((2^a+1)*2^17*M)) = (ordCompl[2] (2^(a+1)*73359*N)) at odd
    simp only [Nat.ordCompl_mul,Nat.ordCompl_self_pow Nat.prime_two,fix _ seedOdd,
      fix 73359 (by decide),fix N hn,one_mul,mul_one] at odd
    rw [←odd,av,pow_add,add_mul,one_mul]
    calc
      (2^M.factorization 2*2^16)*(ordCompl[2] M)+(ordCompl[2] M) =
          65536*(2^M.factorization 2*(ordCompl[2] M))+(ordCompl[2] M) := by ring
      _ = _ := by rw [split]
  · rintro ⟨av,odd⟩
    have exp : 2^a = 2^M.factorization 2*65536 := by rw [av,pow_add]; rfl
    rw [mul_assoc (2^(a+1)) 73359 N,odd,pow_succ,exp]
    linear_combination (131072 : ℕ) * split.symm

/-- Recover the largest prime and the exponent from the remaining support and
one divisor of its odd quotient. The divisor is also the complementary factor
of the binary seed. -/
theorem terminal_data {a p M N : ℕ} (ha : 0 < a) (hm : 0 < M) (nn : ¬2 ∣ N)
    (pp : p.Prime) (pne : p ≠ 2) (npm : ¬p ∣ M)
    (E : (2^a+1)*131072*((p+1)*M) = 2^(a+1)*73359*(p*N)) :
    let K := 73359*N/(ordCompl[2] M)
    let B := 2^(M.factorization 2+16)
    ∃ w : ℕ, (ordCompl[2] M) ∣ 73359*N ∧ 0 < w ∧ w ∣ K ∧ B < K ∧
      (ordCompl[2] (w+1)) = K-B ∧
      p+1 = 2^((w+1).factorization 2)*(K/w) ∧
      a = M.factorization 2+16+(w+1).factorization 2 ∧ p*w=2^a+1 := by
  intro K B
  let h := (p+1).factorization 2
  let u := ordCompl[2] (p+1)
  let A := ordCompl[2] M
  have up : 0 < u := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
  have ap : 0 < A := Nat.ordCompl_pos 2 hm.ne'
  have mpos : 0 < (p+1)*M := Nat.mul_pos (Nat.succ_pos p) hm
  have np : ¬2 ∣ p := fun d => pne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp d).symm
  have npn : ¬2 ∣ p*N := fun d => (Nat.prime_two.dvd_mul.mp d).elim np nn
  have ep : a=M.factorization 2+16+h := by
    have aval := ((support_iff ha mpos npn).mp E).1
    rw [Nat.factorization_mul (Nat.succ_ne_zero p) hm.ne',Finsupp.add_apply] at aval
    calc
      a = (p+1).factorization 2 + M.factorization 2 + 16 := aval
      _ = M.factorization 2 + 16 + h := by unfold h; ac_rfl
  have seedOdd : ¬2 ∣ 2^a+1 := by have := dvd_pow_self 2 ha.ne'; omega
  have fix (x : ℕ) (odd : ¬2 ∣ x) : (ordCompl[2] x) = x :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd x Nat.prime_two).mpr (Or.inr odd)
  have e := congrArg (fun x : ℕ => ordCompl[2] x) E
  change (ordCompl[2] ((2^a+1)*2^17*((p+1)*M))) =
    (ordCompl[2] (2^(a+1)*73359*(p*N))) at e
  have oddE : (2^a+1)*(u*A) = (73359*N)*p := by
    simpa only [Nat.ordCompl_mul,Nat.ordCompl_self_pow Nat.prime_two,fix _ seedOdd,
      fix 73359 (by decide),fix p np,fix N nn,one_mul,mul_one,Nat.mul_assoc,
      Nat.mul_comm,Nat.mul_left_comm] using e
  have noSelf : ¬p ∣ p+1 := by
    intro d
    have r : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp d
    exact pp.not_dvd_one r
  have no : ¬p ∣ u*A := fun d => (pp.dvd_mul.mp d).elim
    (fun du => noSelf (du.trans (Nat.ordCompl_dvd _ _)))
    (fun da => npm (da.trans (Nat.ordCompl_dvd _ _)))
  have dv : u*A ∣ 73359*N :=
    (pp.coprime_iff_not_dvd.mpr no).symm.dvd_of_dvd_mul_right
      (oddE ▸ dvd_mul_left (u*A) (2^a+1))
  obtain ⟨w,hw⟩ := dv
  have seed : p*w = 2^a+1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos up ap)
    rw [hw] at oddE
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using oddE.symm
  have wp : 0 < w := by by_contra! z; have zw : w=0 := Nat.eq_zero_of_le_zero z; rw [zw,Nat.mul_zero] at seed; omega
  have k : K = u*w := by
    change 73359*N/A=u*w
    rw [hw,show u*A*w=u*w*A by ring,Nat.mul_div_cancel _ ap]
  have pshape : p+1=2^h*u := (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm
  have powa : 2^a=2^h*B := by
    rw [ep,pow_add,Nat.mul_comm]
  have floor : 2^h*K = 2^h*B+(w+1) := by
    calc
      2^h*K = (p+1)*w := by rw [k,pshape]; ring
      _ = p*w+w := by ring
      _ = _ := by rw [seed,powa]; omega
  have kb : B < K := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < 2^h)).mp
    omega
  have last : w+1=2^h*(K-B) := by rw [Nat.mul_sub]; omega
  have kOdd : ¬2 ∣ K := by
    intro h2
    have dk : K ∣ 73359*N := ⟨A,by rw [hw,k]; ring⟩
    exact (Nat.prime_two.dvd_mul.mp (h2.trans dk)).elim (by decide : ¬2 ∣ 73359) nn
  have bEven : 2 ∣ B := dvd_pow_self 2 (by omega)
  have gapOdd : ¬2 ∣ K-B := by omega
  have hg : K-B ≠ 0 := by omega
  have vh : (w+1).factorization 2=h := by
    rw [last,Nat.factorization_mul (pow_ne_zero _ (by decide)) hg,Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd gapOdd,Nat.add_zero]
  have oh : (ordCompl[2] (w+1))=K-B := by
    rw [last,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,fix _ gapOdd]
  refine ⟨w,⟨u*w,by rw [hw]; ring⟩,wp,k ▸ dvd_mul_left w u,kb,oh,?_,?_,seed⟩
  · rw [vh,k,Nat.mul_div_cancel _ wp,pshape]
  · rwa [vh]

/-- The only Mersenne prime which can divide a binary seed 2^a+1 is 3.
An odd exponent h would force p to divide both 2^(a*h)-1 and 2^(a*h)+1. -/
theorem seed_not_mersenne {p a h : ℕ} (hp : p.Prime) (pn : p ≠ 2) (p3 : p ≠ 3)
    (seed : p ∣ 2^a+1) : p+1 ≠ 2^h := by
  intro eq
  have h1 : h ≠ 1 := by
    intro h1
    rw [h1,pow_one] at eq
    have := hp.two_le
    omega
  have hpw : (2^h-1).Prime := by simpa only [←eq,Nat.add_sub_cancel] using hp
  have hprime := (Nat.prime_of_pow_sub_one_prime h1 hpw).2
  have h2 : h ≠ 2 := by
    intro h2; subst h; norm_num at eq; omega
  have oh := hprime.odd_of_ne_two h2
  have minus : p ∣ 2^(a*h)-1 := by
    have small : p ∣ 2^h-1 := by rw [←eq,Nat.add_sub_cancel]
    exact small.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left h a))
  have plus : p ∣ 2^(a*h)+1 := by
    rw [pow_mul]
    exact seed.trans (by simpa using oh.nat_add_dvd_pow_add_pow (2^a) 1)
  have positive : 0 < 2^(a*h) := by positivity
  have sum : 2^(a*h)-1+2=2^(a*h)+1 := by omega
  have both : p ∣ 2 := (Nat.dvd_add_right minus).mp (sum ▸ plus)
  exact pn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp both)

open Finset

/-- Telescoping one factor of a product estimated from below. -/
private theorem add_shift {p n d X Y : ℕ} (hpd : p ≤ d+1)
    (h : p*X ≤ n*X+p*Y) :
    p*((d+1)*X) ≤ (n+1)*((d+1)*X)+p*(d*Y) := by
  calc
    p*((d+1)*X) = d*(p*X)+p*X := by ring
    _ ≤ d*(n*X+p*Y)+(d+1)*X :=
      Nat.add_le_add (Nat.mul_le_mul_left d h) (Nat.mul_le_mul_right X hpd)
    _ ≤ (d*(n*X+p*Y)+(d+1)*X)+n*X := Nat.le_add_right _ _
    _ = _ := by ring

private theorem product_shift {p : ℕ} (S : Finset ℕ) (floor : ∀q∈S,p≤q+1) :
    p*(∏ q ∈ S, (q+1)) ≤ S.card*(∏ q ∈ S, (q+1))+p*(∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert d S hd ih =>
    rw [Finset.prod_insert hd,Finset.prod_insert hd,Finset.card_insert_of_notMem hd]
    exact add_shift (floor d (Finset.mem_insert_self ..)) (ih (fun q h => floor q (Finset.mem_insert_of_mem h)))

/-- A prospective smallest prime p is bounded by the remaining cardinality
times the reciprocal of the current relative deficit. The seed is one extra
factor in the elementary union bound. -/
theorem next_cutoff {a p K B : ℕ} (S : Finset ℕ)
    (floor : ∀ q ∈ S, p ≤ q+1) (seed : p ≤ 2^a+1)
    (bal : (2^a+1)*B*(∏ q ∈ S, (q+1)) = 2^a*K*(∏ q ∈ S, q)) :
    p*(K-B) ≤ (S.card+1)*K := by
  let X := (2^a+1)*(∏ q ∈ S, (q+1))
  let Y := 2^a*(∏ q ∈ S, q)
  have ex : K*Y=B*X := by simpa only [X,Y,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bal.symm
  have pos : 0 < X := Nat.mul_pos (Nat.succ_pos _) (Finset.prod_pos (fun q _ => Nat.succ_pos q))
  have shift : p*X ≤ (S.card+1)*X+p*Y := add_shift seed (product_shift S floor)
  have drawn : p*K ≤ (S.card+1)*K+p*B := by
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc
      (p*K)*X = K*(p*X) := by ring
      _ ≤ K*((S.card+1)*X+p*Y) := Nat.mul_le_mul_left _ shift
      _ = ((S.card+1)*K)*X+p*(K*Y) := by ring
      _ = _ := by rw [ex]; ring
  rw [Nat.mul_sub]; omega

private theorem positive_deficit {a K B : ℕ} (S : Finset ℕ) (bp : 0 < B)
    (qp : ∀ q ∈ S, 0 < q)
    (bal : (2^a+1)*B*(∏ q ∈ S, (q+1)) = 2^a*K*(∏ q ∈ S, q)) : B < K := by
  let M := ∏ q ∈ S, (q+1)
  let N := ∏ q ∈ S, q
  have np : 0 < N := Finset.prod_pos qp
  have nm : N ≤ M := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have less : (2^a*N)*B < ((2^a+1)*M)*B := by
    apply Nat.mul_lt_mul_of_pos_right _ bp
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) np).trans_le (Nat.mul_le_mul_left _ nm)
  apply (Nat.mul_lt_mul_left (Nat.mul_pos (by positivity : 0 < (2:ℕ)^a) np)).mp
  calc
    (2^a*N)*B < ((2^a+1)*M)*B := less
    _ = (2^a*N)*K := by simpa only [M,N,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bal

/-- For distinct odd primes the largest has no supplier among shifted primes
and therefore divides the binary seed. -/
theorem support_le_seed {a e K : ℕ} {S : Finset ℕ} (qp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (bal : (2^a+1)*2^e*(∏ q ∈ S, (q+1)) = 2^a*K*(∏ q ∈ S, q)) :
    ∀ q ∈ S, q ≤ 2^a+1 := by
  intro q hq
  have ne : S.Nonempty := ⟨q,hq⟩
  let p := S.max' ne
  have hp : p ∈ S := S.max'_mem ne
  have prime := (qp p hp).1
  have top (r : ℕ) (hr : r ∈ S) : r ≤ p := S.le_max' r hr
  have nod2 : ¬p ∣ 2 := fun z => (qp p hp).2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp z)
  have nd (r : ℕ) (hr : r ∈ S) : ¬p ∣ r+1 := by
    intro dv
    have lo := Nat.le_of_dvd (Nat.succ_pos r) dv
    have hi := top r hr
    rcases (show r=p ∨ r+1=p by omega) with same|same
    · rw [same] at dv
      exact prime.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp dv)
    · obtain ⟨u,hu⟩ := prime.odd_of_ne_two (qp p hp).2
      obtain ⟨v,hv⟩ := (qp r hr).1.odd_of_ne_two (qp r hr).2
      omega
  have ndM : ¬p ∣ ∏ r ∈ S, (r+1) := by
    intro h
    obtain ⟨r,hr,d⟩ := (prime.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp h
    exact nd r hr d
  have d : p ∣ (2^a+1)*2^e*(∏ r ∈ S, (r+1)) := by
    rw [bal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r : ℕ => r) hp) _
  rcases prime.dvd_mul.mp ((prime.dvd_mul.mp d).resolve_right ndM) with seed|pow
  · exact (top q hq).trans (Nat.le_of_dvd (Nat.succ_pos _) seed)
  · exact (nod2 (prime.dvd_of_dvd_pow pow)).elim

/-- An effective bound when the number of remaining primes is known. Each
step removes the smallest denominator; no compactness argument is needed. -/
theorem cardinal_power_bound {a : ℕ} (n : ℕ) {S : Finset ℕ} {K B : ℕ}
    (hs : S.card ≤ n) (bp : 0 < B)
    (qp : ∀ q ∈ S, 0 < q ∧ q ≤ 2^a+1)
    (bal : (2^a+1)*B*(∏ q ∈ S, (q+1)) = 2^a*K*(∏ q ∈ S, q)) :
    2^a < ((n+1)*K)^(2^n) := by
  classical
  induction n generalizing S K B with
  | zero =>
    have empty : S=∅ := Finset.card_eq_zero.mp (by omega)
    rw [empty] at bal
    simp only [Finset.prod_empty,Nat.mul_one] at bal
    have gap : 2^a*(K-B)=B := by
      have e : 2^a*K=2^a*B+B := by rw [←bal]; ring
      rw [Nat.mul_sub,e,Nat.add_sub_cancel_left]
    have pos : 0<K-B := by
      by_contra! bad
      rw [show K-B=0 by omega,Nat.mul_zero] at gap
      omega
    have le : 2^a ≤ B := by
      rw [←gap]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^a) pos
    simp only [zero_add,one_mul,pow_zero,pow_one]
    omega
  | succ n ih =>
    by_cases nonempty : S.Nonempty
    · let p := S.min' nonempty
      have mem : p∈S := S.min'_mem _
      have low (q : ℕ) (hq : q ∈ S) : p ≤ q := S.min'_le q hq
      have deficit := positive_deficit S bp (fun q h => (qp q h).1) bal
      have cutoff := next_cutoff S (fun q h => (low q h).trans (Nat.le_succ _)) (qp p mem).2 bal
      have pp : p ≤ (n+2)*K := by
        have pos : 1 ≤ K-B := by omega
        have init : p ≤ p*(K-B) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p pos
        exact (init.trans cutoff).trans (Nat.mul_le_mul_right K (by omega))
      let T := S.erase p
      have parts (f : ℕ → ℕ) : (∏ q ∈ S, f q)=f p*∏ q ∈ T, f q :=
        (Finset.mul_prod_erase S f mem).symm
      have step : (2^a+1)*(B*(p+1))*(∏ q ∈ T, (q+1)) = 2^a*(K*p)*(∏ q ∈ T, q) := by
        rw [parts (fun q => q+1),parts (fun q => q)] at bal
        simpa only [Nat.mul_assoc] using bal
      have card : T.card ≤ n := by
        have diff := Finset.card_erase_of_mem mem
        have sz := Finset.card_pos.mpr nonempty
        change (S.erase p).card ≤ n
        omega
      have child := ih card (Nat.mul_pos bp (Nat.succ_pos p))
        (fun q h => qp q (Finset.mem_of_mem_erase h)) step
      have factor : (n+1)*(K*p) ≤ ((n+2)*K)^2 := by
        calc
          (n+1)*(K*p) ≤ (n+2)*(K*((n+2)*K)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left K pp)
          _ = _ := by ring
      refine child.trans_le ?_
      calc
        ((n+1)*(K*p))^(2^n) ≤ (((n+2)*K)^2)^(2^n) := Nat.pow_le_pow_left factor _
        _ = ((n+1+1)*K)^(2^(n+1)) := by rw [←pow_mul,pow_succ (2:ℕ) n,Nat.mul_comm 2 (2^n)]
    · have empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
      -- The zero case can be reused through the induction hypothesis with empty support.
      have prev := ih (S := S) (K := K) (B := B) (by simp [empty]) bp qp bal
      refine prev.trans_le ?_
      have kp := positive_deficit S bp (fun q h => (qp q h).1) bal
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right K (by omega : n+1 ≤ n+2)) _).trans
        (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (bp.trans kp))
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))

/-- At the smallest remaining prime, the odd part of p+1 must be supplied
by K; larger primes and the binary power are coprime to it. -/
theorem peel_ascending {a K B p : ℕ} {T : Finset ℕ} (pp : p.Prime) (pn : p ≠ 2)
    (large : ∀ q ∈ T, q.Prime ∧ p<q)
    (bal : (2^a+1)*B*((p+1)*∏ q ∈ T, (q+1)) = 2^a*K*(p*∏ q ∈ T, q)) :
    let u := ordCompl[2] (p+1)
    let v := (p+1).factorization 2
    u ∣ K ∧ (2^a+1)*(B*2^v)*(∏ q ∈ T, (q+1)) = 2^a*(p*(K/u))*(∏ q ∈ T, q) := by
  intro u v
  have up : 0<u := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
  have odd := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p)
  have eq : 2^v*u=p+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  obtain ⟨j,hj⟩ := pp.odd_of_ne_two pn
  have evenp : 2 ∣ p+1 := by omega
  have vp : 1 ≤ v := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp evenp
  have limit : u<p := by
    have f : 2 ≤ 2^v := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) vp)
    have l := Nat.mul_le_mul_right u f
    rw [eq] at l
    have := pp.two_le
    omega
  have cop (q : ℕ) (prime : q.Prime) (hq : p≤q) : u.Coprime q :=
    (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt up (limit.trans_le hq))).symm
  have tail : u.Coprime (∏ q ∈ T, q) :=
    Nat.Coprime.prod_right fun q h => cop q (large q h).1 (large q h).2.le
  have cp : u.Coprime (2^a*(p*∏ q ∈ T, q)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm.pow_right _).mul_right
      ((cop p pp le_rfl).mul_right tail)
  have dv : u ∣ K := by
    apply cp.dvd_of_dvd_mul_right
    rw [show K*(2^a*(p*∏ q ∈ T, q))=(2^a+1)*B*((p+1)*∏ q ∈ T, (q+1)) by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bal.symm]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.ordCompl_dvd _ _) _) _
  refine ⟨dv,?_⟩
  apply Nat.eq_of_mul_eq_mul_left up
  calc
    u*((2^a+1)*(B*2^v)*(∏ q ∈ T, (q+1))) = (2^a+1)*B*((2^v*u)*∏ q ∈ T, (q+1)) := by ring
    _ = 2^a*K*(p*∏ q ∈ T, q) := by rw [eq]; exact bal
    _ = u*(2^a*(p*(K/u))*(∏ q ∈ T, q)) := by
      conv_lhs => rw [←Nat.mul_div_cancel' dv]
      ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
/-- The integer cutoff excludes all supports of size at most six. Each
recursive step cancels the gcd of the two changing integer factors. -/
theorem at_least_seven {a : ℕ} {Q : Finset ℕ} (ha : 262 ≤ a)
    (conditions : ∀ q ∈ Q, q.Prime ∧ q ∉ ({2,3,5,7,11,13,19,23,137,547} : Finset ℕ) ∧
      ¬5 ∣ q+1 ∧ ¬7 ∣ q+1)
    (eqn : (2^a+1)*65536*(∏ q ∈ Q,(q+1)) = 2^a*73359*(∏ q ∈ Q,q)) :
    7 ≤ Q.card := by
  classical
  let screen : ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
    (fun _ K _ => decide (2^262 < K))
    (fun n rec lo K B =>
      decide (2^262 < ((n+2)*K)^(2^(n+1))) &&
      (decide (2^262 < K) || (List.range ((n+2)*K/(K-B)+1)).any (fun p =>
        let g := Nat.gcd K (p+1)
        decide (lo < p ∧ p.Prime ∧ p ∉ ({2,3,5,7,11,13,19,23,137,547} : Finset ℕ) ∧
          ¬5 ∣ p+1 ∧ ¬7 ∣ p+1) &&
        rec p (p*(K/g)) (B*((p+1)/g)))))
  have sound (n lo K B : ℕ) (S : Finset ℕ) (card : S.card ≤ n) (bp : 0 < B)
      (sl : ∀ q ∈ S, lo < q ∧ q ≤ 2^a+1) (sub : S ⊆ Q)
      (bal : (2^a+1)*B*(∏ q ∈ S,(q+1)) = 2^a*K*(∏ q ∈ S,q)) :
      screen n lo K B = true := by
    induction n generalizing lo K B S with
    | zero =>
      have properties (q : ℕ) (h : q ∈ S) := And.intro (conditions q (sub h)).1.pos (sl q h).2
      have expcut := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha).trans_lt
        (cardinal_power_bound 0 card bp properties bal)
      change decide (2^262<K) = true
      exact decide_eq_true (by simpa only [zero_add,one_mul,pow_zero,pow_one] using expcut)
    | succ n ih =>
      have good (q : ℕ) (h : q ∈ S) := conditions q (sub h)
      have properties (q : ℕ) (h : q ∈ S) := And.intro (good q h).1.pos (sl q h).2
      have expcut := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha).trans_lt
        (cardinal_power_bound (n+1) card bp properties bal)
      change (_ && (_ || _)) = true
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true expcut,?_⟩
      apply Bool.or_eq_true_iff.mpr
      by_cases present : S.Nonempty
      · right
        let p := S.min' present
        have hp : p ∈ S := S.min'_mem _
        have low (q : ℕ) (hq : q∈S) : p ≤ q := S.min'_le q hq
        have deficit := positive_deficit S bp (fun q h => (good q h).1.pos) bal
        have cutoff := next_cutoff S (fun q h => (low q h).trans (Nat.le_succ q)) (sl p hp).2 bal
        have bound : p ≤ (n+2)*K/(K-B) := (Nat.le_div_iff_mul_le (by omega)).mpr
          (cutoff.trans (Nat.mul_le_mul_right K (by omega)))
        let T := S.erase p
        have top (q : ℕ) (hq : q ∈ T) : q.Prime ∧ p<q := by
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
          exact ⟨(good q mem).1,lt_of_le_of_ne (low q mem) (Ne.symm ne)⟩
        have parts (f : ℕ → ℕ) : (∏ q ∈ S, f q)=f p*∏ q ∈ T, f q :=
          (Finset.mul_prod_erase S f hp).symm
        have expanded := bal
        rw [parts (fun q => q+1),parts (fun q => q)] at expanded
        let g := Nat.gcd K (p+1)
        have gp : 0 < g := Nat.gcd_pos_of_pos_right K (Nat.succ_pos p)
        have gk : g*(K/g)=K := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have gr : g*((p+1)/g)=p+1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have rp : 0 < (p+1)/g :=
          Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos p) (Nat.gcd_dvd_right K (p+1))) gp
        have newBal : (2^a+1)*(B*((p+1)/g))*(∏ q ∈ T,(q+1)) =
            2^a*(p*(K/g))*(∏ q ∈ T,q) := by
          apply Nat.eq_of_mul_eq_mul_left gp
          calc
            g*((2^a+1)*(B*((p+1)/g))*(∏ q ∈ T,(q+1))) =
                (2^a+1)*B*((g*((p+1)/g))*∏ q ∈ T,(q+1)) := by ring
            _ = 2^a*K*(p*∏ q ∈ T,q) := by rw [gr]; exact expanded
            _ = g*(2^a*(p*(K/g))*(∏ q ∈ T,q)) := by
              calc
                _ = 2^a*(g*(K/g))*(p*∏ q ∈ T,q) := by rw [gk]
                _ = _ := by ring
        refine List.any_eq_true.mpr ⟨p,List.mem_range.mpr (Nat.lt_succ_of_le bound),?_⟩
        apply Bool.and_eq_true_iff.mpr
        refine ⟨decide_eq_true ⟨(sl p hp).1,(good p hp).1,(good p hp).2.1,
          (good p hp).2.2.1,(good p hp).2.2.2⟩,?_⟩
        have cardT : T.card ≤ n := by
          have diff := Finset.card_erase_of_mem hp
          have sz := Finset.card_pos.mpr present
          change (S.erase p).card ≤ n
          omega
        exact ih p (p*(K/g)) (B*((p+1)/g)) T cardT
          (Nat.mul_pos bp rp) (fun q h => ⟨(top q h).2,(sl q (Finset.mem_of_mem_erase h)).2⟩)
          (fun _ h => sub (Finset.mem_of_mem_erase h)) newBal
      · left
        have empty := Finset.not_nonempty_iff_eq_empty.mp present
        have base := cardinal_power_bound 0 (S := S) (by simp [empty]) bp properties bal
        exact decide_eq_true (by simpa using (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha).trans_lt base)
  have primeInfo (q : ℕ) (h : q ∈ Q) : q.Prime ∧ q≠2 :=
    ⟨(conditions q h).1,fun e => (conditions q h).2.1 (by simp [e])⟩
  have seeded := support_le_seed (e := 16) primeInfo eqn
  by_contra! small
  have hit := sound 6 1 73359 65536 Q (by omega) (by decide)
    (fun q h => ⟨(primeInfo q h).1.one_lt,seeded q h⟩) (fun _ h => h) eqn
  have certificate : screen 6 1 73359 65536 = false := by
    decide +kernel
  rw [certificate] at hit
  contradiction

private theorem sieve_five {a : ℕ} (off : ¬5 ∣ 2^a+1) : a%4≠2 := by
  intro bad
  let n := a/4
  have split : a=4*n+2 := by dsimp [n]; omega
  have m : Nat.ModEq 5 ((2^4)^n) 1 := by
    simpa using (show Nat.ModEq 5 (2^4) 1 by decide).pow n
  have h : Nat.ModEq 5 (2^a+1) 5 := by
    rw [split,pow_add,pow_mul]
    exact (m.mul_right 4).add_right 1
  exact off (Nat.dvd_of_mod_eq_zero h)

/-- If the largest prime is the whole binary seed, deletion leaves a smaller
support with K exactly one above its binary part. All parameters of the last
prime are determined by that support. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ (R : Finset ℕ) (p a : ℕ),
    let M := ∏ q ∈ R, (q+1)
    let N := ∏ q ∈ R, q
    let b := M.factorization 2+16
    let A := ordCompl[2] M
    let K := 73359*N/A
    6 ≤ R.card → A ∣ 73359*N → K=2^b+1 → p+1=2*K → a=b+1 →
    (∀ q ∈ R, q < p) →
    (∀ q ∈ insert p R, q.Prime ∧ q ∉ ({2,3,5,7,11,13,19,23,137,547} : Finset ℕ) ∧
        ¬5 ∣ q+1 ∧ ¬7 ∣ q+1) →
    262 ≤ a → a%4 ≠ 2 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a%(2*d) ≠ d) →
    (∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a%(2*d) ≠ d) →
    (a%2=1 → (a.primeFactors.filter (fun q => q%3=2)).card ≤ 4) → a ≤ L

/-- For a composite seed the cofactor of the largest prime is a proper
nontrivial divisor of K. Testing its shifted odd part reconstructs both the
largest prime and the exponent. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (R : Finset ℕ) (w p a : ℕ),
    let M := ∏ q ∈ R, (q+1)
    let N := ∏ q ∈ R, q
    let b := M.factorization 2+16
    let A := ordCompl[2] M
    let K := 73359*N/A
    let h := (w+1).factorization 2
    6 ≤ R.card → A ∣ 73359*N → 2^b < K → 1<w → w<K → w ∣ K →
    (ordCompl[2] (w+1))=K-2^b → p+1=2^h*(K/w) → a=b+h →
    (∀ q ∈ R, q<p) →
    (∀ q ∈ insert p R, q.Prime ∧ q ∉ ({2,3,5,7,11,13,19,23,137,547} : Finset ℕ) ∧
        ¬5 ∣ q+1 ∧ ¬7 ∣ q+1) →
    262 ≤ a → a%4 ≠ 2 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a%(2*d) ≠ d) →
    (∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a%(2*d) ≠ d) →
    (a%2=1 → (a.primeFactors.filter (fun q => q%3=2)).card ≤ 4) → a ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  rintro ⟨L₁,one⟩ ⟨L₂,several⟩
  refine ⟨max L₁ L₂,?_⟩
  intro a ha noFive small powers cap Q good bal
  have half : (2^a+1)*65536*(∏ q ∈ Q,(q+1)) = 2^a*73359*(∏ q ∈ Q,q) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:ℕ))
    calc
      _ = (2^a+1)*131072*(∏ q ∈ Q,(q+1)) := by ring
      _ = 2^(a+1)*73359*(∏ q ∈ Q,q) := bal
      _ = _ := by rw [pow_succ]; ring
  have qcard := at_least_seven ha good half
  have nonempty : Q.Nonempty := Finset.card_pos.mp (by omega)
  let p := Q.max' nonempty
  let R := Q.erase p
  let M := ∏ q ∈ R, (q+1)
  let N := ∏ q ∈ R, q
  let A := ordCompl[2] M
  let K := 73359*N/A
  let b := M.factorization 2+16
  have hp : p ∈ Q := Q.max'_mem nonempty
  have pp := (good p hp).1
  have pn : p ≠ 2 := fun z => (good p hp).2.1 (by simp [z])
  have p3 : p ≠ 3 := fun z => (good p hp).2.1 (by simp [z])
  have below (q : ℕ) (hq : q∈R) : q<p := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    exact lt_of_le_of_ne (Q.le_max' q mem) ne
  have mpos : 0 < M := Finset.prod_pos (fun q _ => Nat.succ_pos q)
  have oddN : ¬2 ∣ N := by
    intro z
    obtain ⟨q,hq,dv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp z
    have g := good q (Finset.mem_of_mem_erase hq)
    have primeEq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two g.1).mp dv
    exact g.2.1 (by simp [←primeEq])
  have npm : ¬p ∣ M := by
    intro z
    obtain ⟨q,hq,dv⟩ := (pp.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp z
    have low := Nat.le_of_dvd (Nat.succ_pos q) dv
    have high := below q hq
    have g := good q (Finset.mem_of_mem_erase hq)
    have n2 : q ≠ 2 := fun e => g.2.1 (by simp [e])
    obtain ⟨i,hi⟩ := g.1.odd_of_ne_two n2
    obtain ⟨j,hj⟩ := pp.odd_of_ne_two pn
    omega
  have parts (f : ℕ → ℕ) : (∏ q ∈ Q,f q) = f p*(∏ q ∈ R,f q) :=
    (Finset.mul_prod_erase Q f hp).symm
  rw [parts (fun q => q+1),parts (fun q => q)] at bal
  obtain ⟨w,adiv,wp,wK,gap,oddPart,last,exp,seed⟩ :=
    terminal_data (by omega : 0<a) mpos oddN pp pn npm bal
  change w ∣ K at wK
  change 2^b < K at gap
  change (ordCompl[2] (w+1))=K-2^b at oddPart
  change p+1=2^((w+1).factorization 2)*(K/w) at last
  change a=b+(w+1).factorization 2 at exp
  have proper : w < K := by
    have kpos : 0<K := (Nat.zero_le (2^b)).trans_lt gap
    have le := Nat.le_of_dvd kpos wK
    apply lt_of_le_of_ne le
    intro eq
    rw [eq,Nat.div_self kpos,Nat.mul_one] at last
    exact seed_not_mersenne pp pn p3 (seed ▸ dvd_mul_right p w) last
  have size : 6 ≤ R.card := by
    change 6 ≤ (Q.erase p).card
    rw [Finset.card_erase_of_mem hp]; omega
  have restore : insert p R = Q := Finset.insert_erase hp
  have good' := restore.symm ▸ good
  by_cases unit : w=1
  · have val : ((1:ℕ)+1).factorization 2=1 := Nat.prime_two.factorization_self
    have odd2 : (ordCompl[2] ((1:ℕ)+1))=1 := by
      simpa only [pow_one] using (Nat.ordCompl_self_pow (k := 1) Nat.prime_two)
    rw [unit,val,pow_one,Nat.div_one] at last
    rw [unit,odd2] at oddPart
    rw [unit,val] at exp
    exact (one R p a size adiv (by change K=2^b+1; omega) last exp below good' ha
      (sieve_five noFive) small powers cap).trans (le_max_left ..)
  · exact (several R w p a size adiv gap (by omega) proper wK oddPart last exp below good' ha
      (sieve_five noFive) small powers cap).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R3
