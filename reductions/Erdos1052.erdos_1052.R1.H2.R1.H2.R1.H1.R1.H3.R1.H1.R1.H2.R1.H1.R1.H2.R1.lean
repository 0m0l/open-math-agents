import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
# Sources of 7933 in the nine-prime branch of Erdős 1052

The unitary divisor balance supplies 7933 exactly once. If the repeated
seed supplies it, a finite Fermat-divisor certificate forces the seed past
2^32. Otherwise its unique source is a simple prime. A short multiplier
sieve leaves two possibilities below 35285983. Both subproblems retain
the certified exponent divisors for all nine exceptional primes.

Thanks to The HOMIES BOARD: Kevin, Neon, Fable, KimiK and Codex.
This builds on the upstream Erdős formalization, proxical's reductions,
and Neon's nine-prime reduction in PR #81044. The seed certificates use
the crew's Fermat-order and small-prime observations.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/- Valuation certificates for the nine candidates in the mixed child of
reduction 81044. The original seven rows are due to The HOMIES BOARD.
Here the 2224 cutoff also handles 16519 and 21031. -/
namespace NineValuations

open Finset OMA.R_Erdos1052_erdos_1052_R1

theorem cast_minus_one {p e q : ℕ} :
    q ∣ 1+p^e ↔ (p : ZMod q)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

private def mpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, b, e =>
    let t := mpow m k (b*b%m) (e/2)
    if e%2=0 then t else b*t%m

theorem mpow_cast {m : ℕ} (k b e : ℕ) (bound : e<2^k) :
    ((mpow m k b e : ℕ) : ZMod m)=(b : ZMod m)^e := by
  induction k generalizing b e with
  | zero => simp_all [mpow]
  | succ k ih =>
    rw [pow_succ] at bound
    simp only [mpow]
    split_ifs with even
    · rw [ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      congr 1
      omega
    · rw [ZMod.natCast_mod,Nat.cast_mul,ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      rw [←pow_succ']
      congr 1
      omega

theorem component {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r∈n.primeFactors) : (1+r^n.factorization r)∣2*n :=
  (prod_eq_two_mul hn) ▸ Finset.dvd_prod_of_mem (fun i : ℕ => 1+i^n.factorization i) hr

theorem distinct_source {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (q2 : q≠2) (eq1 : n.factorization q=1) (ne : p≠r)
    (hp : p∈n.primeFactors) (hr : r∈n.primeFactors)
    (pays : q∣1+r^n.factorization r) : ¬q∣1+p^n.factorization p := by
  intro div
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1+i^n.factorization i) sub
  rw [Finset.prod_pair ne,prod_eq_two_mul hn] at both
  have square : q^2∣2*n := (pow_two q ▸ Nat.mul_dvd_mul div pays).trans both
  have paid := (((Nat.coprime_primes hq Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left square
  have := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp paid
  omega


theorem seed_divisor_128 {p a : ℕ} (hp : p.Prime) (p2 : p≠2) (ha : 64∣a)
    (seed : p∣2^a+1) : 128∣p-1 := by
  obtain ⟨j,rfl⟩ := ha
  let : Fact p.Prime := ⟨hp⟩
  let x := (2 : ZMod p)^j
  have half : x^64 = -1 := by
    have eq := cast_minus_one.mp (show p∣1+2^(64*j) by simpa [Nat.add_comm] using seed)
    simpa [x,←pow_mul,Nat.mul_comm] using eq
  have nz : (2 : ZMod p) ≠ 0 := fun eq => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp eq))
  have top : x^128=1 := by rw [show 128=64*2 by decide,pow_mul,half]; ring
  have ord := orderOf_eq_of_pow_and_pow_div_prime (by decide : 0<128) top (by
    intro r hr dr
    have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow (show r∣2^7 from dr))
    subst r
    change x^64 ≠ 1
    rw [half]
    intro h
    exact nz (by linear_combination -h))
  rw [←ord]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ nz)



private def primeTable : List (ℕ × ℕ × List ℕ) :=
  [(2,0,[]), (3,0,[]), (5,0,[]),
   (7,0,[]), (11,0,[]), (13,0,[]),
   (17,0,[]), (19,0,[]), (23,0,[]),
   (29,0,[]), (31,0,[]), (37,0,[]),
   (41,0,[]), (43,0,[]), (53,0,[]),
   (59,0,[]), (67,0,[]), (73,0,[]),
   (79,0,[]), (83,0,[]), (89,0,[]),
   (97,0,[]), (103,5,[2,3,17]), (107,2,[2,53]),
   (113,3,[2,2,2,2,7]), (137,3,[2,2,2,17]), (139,2,[2,3,23]),
   (149,2,[2,2,37]), (163,2,[2,3,3,3,3]), (179,2,[2,89]),
   (191,19,[2,5,19]), (193,5,[2,2,2,2,2,2,3]), (199,3,[2,3,3,11]),
   (223,3,[2,3,37]), (241,7,[2,2,2,2,3,5]), (257,3,[2,2,2,2,2,2,2,2]),
   (269,2,[2,2,67]), (271,6,[2,3,3,3,5]), (281,3,[2,2,2,5,7]),
   (331,3,[2,3,5,11]), (337,10,[2,2,2,2,3,7]), (359,7,[2,179]),
   (383,5,[2,191]), (443,2,[2,13,17]), (593,3,[2,2,2,2,37]),
   (599,7,[2,13,23]), (631,3,[2,3,3,5,7]), (653,2,[2,2,163]),
   (709,2,[2,2,3,59]), (719,11,[2,359]), (769,11,[2,2,2,2,2,2,2,2,3]),
   (797,2,[2,2,199]), (821,2,[2,2,5,41]), (881,3,[2,2,2,2,5,11]),
   (997,7,[2,2,3,83]), (1327,3,[2,3,13,17]), (1373,2,[2,2,7,7,7]),
   (2293,2,[2,2,3,191]), (2687,5,[2,17,79]), (2689,19,[2,2,2,2,2,2,2,3,7]),
   (2753,3,[2,2,2,2,2,2,43]), (3137,3,[2,2,2,2,2,2,7,7]), (3329,3,[2,2,2,2,2,2,2,2,13]),
   (5297,3,[2,2,2,2,331]), (5309,2,[2,2,1327]), (5791,6,[2,3,5,193]),
   (7229,2,[2,2,13,139]), (7297,5,[2,2,2,2,2,2,2,3,19]), (7573,2,[2,2,3,631]),
   (9857,5,[2,2,2,2,2,2,2,7,11]), (13681,22,[2,2,2,2,3,3,5,19]), (14593,5,[2,2,2,2,2,2,2,2,3,19]),
   (19777,11,[2,2,2,2,2,2,3,103]), (24107,2,[2,17,709]), (34747,2,[2,3,5791]),
   (40591,13,[2,3,3,5,11,41]), (45569,3,[2,2,2,2,2,2,2,2,2,89]), (93281,3,[2,2,2,2,2,5,11,53]),
   (121169,3,[2,2,2,2,7573]), (136811,2,[2,5,13681]), (859841,3,[2,2,2,2,2,2,5,2687]),
   (938881,7,[2,2,2,2,2,2,2,3,3,5,163]), (2108929,17,[2,2,2,2,2,2,2,2,2,3,1373]), (4886593,5,[2,2,2,2,2,2,3,31,821]),
   (9188353,5,[2,2,2,2,2,2,2,2,2,2,3,3,997]), (12312991,3,[2,3,3,5,136811]), (68219341,2,[2,2,3,5,7,59,2753]),
   (136438681,26,[2,2,2,3,5,7,59,2753]), (147593647,6,[2,3,3,79,271,383]), (763405441,11,[2,2,2,2,2,2,2,3,5,7,79,719]),
   (1526810881,11,[2,2,2,2,2,2,2,2,3,5,7,79,719]), (3053621761,19,[2,2,2,2,2,2,2,2,2,3,5,7,79,719]), (122207539717,2,[2,2,3,3,23,147593647]),
   (10194426321539,2,[2,29,599,7229,40591]), (90955385312569,11,[2,2,2,3,7,107,223,653,34747]), (2283551496024737,3,[2,2,2,2,2,7,10194426321539]),
   (2962780356874321,37,[2,2,2,2,3,3,3,5,41,53,269,443,5297]), (5821144660004417,3,[2,2,2,2,2,2,90955385312569]), (547054927227072258531947,2,[2,19,24107,4886593,122207539717]),
   (2788142024302585555724262358081,14,[2,2,2,2,2,2,3,5,5309,547054927227072258531947])]

private abbrev PrimeEntry := ℕ × ℕ × List ℕ
private def recordedPrimes := primeTable.map Prod.fst

private def primeEntryOK (row : PrimeEntry) : Prop :=
  let p := row.1
  let g := row.2.1
  let fs := row.2.2
  if p≤100 then p.Prime else
    p-1<2^102 ∧ fs.prod=p-1 ∧ mpow p 102 g (p-1)=1 ∧
    ∀ f ∈ fs, f<p ∧ f∈recordedPrimes ∧ mpow p 102 g ((p-1)/f)%p ≠ 1%p

private instance (row : PrimeEntry) : Decidable (primeEntryOK row) := by
  unfold primeEntryOK; dsimp only; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
private theorem primes_checked : ∀ t ∈ primeTable, primeEntryOK t := by decide +kernel

theorem prime_from_table (p : ℕ) (mem : p∈recordedPrimes) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨⟨x,g,fs⟩,row,eq⟩ := List.mem_map.mp mem
    change x=p at eq
    subst x
    have valid := primes_checked _ row
    unfold primeEntryOK at valid
    dsimp only at valid
    split_ifs at valid with small
    · exact valid
    obtain ⟨lim,fac,one,less⟩ := valid
    apply lucas_primality p (g : ZMod p)
    · have calc₁ := mpow_cast (m:=p) 102 g (p-1) lim
      rw [one] at calc₁
      simpa using calc₁.symm
    · intro f hf hd eq
      rw [←fac] at hd
      obtain ⟨v,hv,fv⟩ := hf.prime.dvd_prod_iff.mp hd
      obtain ⟨lt,member,ne⟩ := less v hv
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hf (ih v lt member)).mp fv
      have le := Nat.div_le_self (p-1) f
      have val := mpow_cast (m:=p) 102 g ((p-1)/f) (by omega)
      rw [eq] at val
      apply ne
      simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val val

private def terminal (x q : ℕ) : Prop :=
  (q<2224 ∧ q∉([2,3,5,7,19,31,223,607] : List ℕ)) ∨ q=433 ∨
    (q=3 ∧ x≠5) ∨ (q=5 ∧ x≠19) ∨ (q=7 ∧ x≠223) ∨ (q=19 ∧ x≠607)

private def outside (w q : ℕ) : Prop :=
  q≠3967 ∧ q≠w ∧ (q%3≠2 ∨ q%128≠1 ∨ q≤1500000)

private instance (x q : ℕ) : Decidable (terminal x q) := by unfold terminal; infer_instance
private instance (w q : ℕ) : Decidable (outside w q) := by unfold outside; infer_instance

private def pathOK (w x q : ℕ) : List ℕ → Bool
  | [] => decide (terminal x q)
  | y::ys => decide (outside w q ∧ y∈recordedPrimes ∧ 2<y ∧ y∣1+q) && pathOK w q y ys

theorem chain_contradiction {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ q, q.Prime → q∣n → outside w q → 2<q → n.factorization q=1)
    (endcase : ∀ x q, x∈n.primeFactors → q.Prime → 2<q → q∣n →
      terminal x q → ¬q∣1+x^n.factorization x)
    {x q : ℕ} (xp : x∈n.primeFactors) (hq : q.Prime) (q2 : 2<q)
    (div : q∣1+x^n.factorization x) (pa : List ℕ) (ok : pathOK w x q pa=true) : False := by
  have qn : q∣n := ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
    (div.trans (component hn xp))
  induction pa generalizing x q with
  | nil =>
    have flag : terminal x q := of_decide_eq_true ok
    exact endcase x q xp hq q2 qn flag div
  | cons r rs ih =>
    simp only [pathOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨out,mem,r2,rd⟩,tailOK⟩ := ok
    have hr := prime_from_table r mem
    have qmem := Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩
    have pays : r∣1+q^n.factorization q := by rw [simple q hq qn out q2,pow_one]; exact rd
    have rn : r∣n := ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
      (pays.trans (component hn qmem))
    exact ih qmem hr r2 pays tailOK rn



private def evidence : List ((ℕ × ℕ) × List ℕ) :=
  [((15391,1),[13]), ((15391,2),[149]), ((15391,4),[337]),
   ((15391,8),[17]), ((15391,16),[93281,3]), ((15391,32),[5821144660004417,3]),
   ((15391,64),[257]), ((15391,128),[14593,7297,41]), ((15619,1),[5]),
   ((15619,2),[17]), ((15619,4),[593]), ((15619,8),[2962780356874321,29]),
   ((15619,16),[193]), ((15619,32),[19777,11]), ((15619,64),[257]),
   ((15619,128),[769]), ((16519,1),[5]), ((16519,2),[136438681,68219341,37]),
   ((16519,4),[281]), ((16519,8),[17]), ((16519,16),[9857,3]),
   ((16651,1),[23]), ((16651,2),[2293,37]), ((16651,4),[17]),
   ((16651,8),[113]), ((16651,16),[2283551496024737,3]), ((16651,32),[3137,3]),
   ((16651,64),[938881,7]), ((16651,128),[257]), ((16651,256),[3053621761,1526810881,763405441,12312991,67]),
   ((17029,1),[5]), ((17029,2),[269]), ((17029,4),[41]),
   ((17029,8),[17]), ((17029,16),[45569,3]), ((17029,32),[257]),
   ((17839,1),[5]), ((17839,2),[73]), ((17839,4),[881]),
   ((17839,8),[17]), ((17839,16),[2788142024302585555724262358081,7]), ((18121,1),[13]),
   ((18121,2),[137]), ((18121,4),[121169,3]), ((18121,8),[97]),
   ((18121,16),[2108929,5]), ((18121,32),[3329,3]), ((18121,64),[2689,5]),
   ((18121,128),[257]), ((18121,256),[9188353,7]), ((21031,1),[11]),
   ((21031,2),[241]), ((21031,4),[17]), ((21031,8),[97]),
   ((22531,1),[43]), ((22531,2),[797]), ((22531,4),[113]),
   ((22531,8),[17]), ((22531,16),[859841,3])]

private def excluded : List (ℕ × ℕ) := evidence.map Prod.fst

private def valid (w d : ℕ) (path : List ℕ) : Prop :=
  match path with
  | [] => False
  | q::rest => q∈recordedPrimes ∧ 2<q ∧ d<4096 ∧ mpow q 12 w d=q-1 ∧ pathOK w w q rest=true

private instance (w d : ℕ) (path : List ℕ) : Decidable (valid w d path) := by
  cases path <;> unfold valid <;> infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem evidence_valid : ∀ t ∈ evidence, valid t.1.1 t.1.2 t.2 := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- Each listed d excludes every valuation of the form d times an odd number. -/
theorem valuation_exclusions {n a z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (zlo : 1500000<z) (z3 : z%3=2) (ha : 64∣a) (seed : z∣2^a+1)
    (wlo : 15292≤w) (three : 3∣n) (five : 5∣n) (seven : 7∣n) (nineteen : 19∣n)
    (d223 : 223∣n) (d607 : 607∣n) (no433 : ¬433∣n)
    (low : ∀ q : ℕ, q.Prime → q∣n → q<2224 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) :
    ∀ d, (w,d)∈excluded → ∀ t, n.factorization w ≠ d*(2*t+1) := by
  obtain ⟨hz,z2,_⟩ := (supp z).mp (by simp)
  obtain ⟨hw,_,wsq⟩ := (supp w).mp (by simp)
  have wm := Nat.mem_primeFactors.mpr ⟨hw,(dvd_pow_self w (by decide : 2≠0)).trans wsq,hn.2.ne'⟩
  have z128 := seed_divisor_128 hz z2 ha seed
  have zmod : z%128=1 := by
    obtain ⟨u,hu⟩ := z128
    have ez : z=1+128*u := by clear * - hu zlo; omega
    rw [ez,Nat.add_mul_mod_self_left]
  have simpFact {r : ℕ} (hr : r.Prime) (r2 : r≠2) (rd : r∣n) (ne : r≠3967 ∧ r≠z ∧ r≠w) :
      n.factorization r = 1 := by
    have pos := hr.factorization_pos_of_dvd hn.2.ne' rd
    by_contra h
    have inside := (supp r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - pos h; omega)⟩
    simp [ne.1,ne.2.1,ne.2.2] at inside
  have simple (q : ℕ) (hq : q.Prime) (qn : q∣n) (out : outside w q) (q2 : 2<q) :
      n.factorization q=1 := by
    obtain ⟨base,ne,res⟩ := out
    apply simpFact hq (Ne.symm (ne_of_lt q2)) qn
    refine ⟨base,?_,ne⟩
    rintro rfl
    exact res.elim (fun h => h z3) (fun h => h.elim (fun a => a zmod) (Nat.not_le_of_gt zlo))
  have small {q : ℕ} (hq : q.Prime) (q2 : q≠2) (qn : q∣n) (bound : q<3967) :
      n.factorization q=1 := simpFact hq q2 qn (by clear * - bound wlo zlo; omega)
  have uniquePay {x q parent : ℕ} (xp : x∈n.primeFactors)
      (hq : q.Prime) (q2 : q≠2) (qn : q∣n) (ql : q<3967)
      (hp : parent.Prime) (p2 : parent≠2) (pn : parent∣n) (pl : parent<3967)
      (unlike : x≠parent) (pays : q∣1+parent) : ¬q∣1+x^n.factorization x := by
    apply distinct_source hn hq q2 (small hq q2 qn ql) unlike xp
      (Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩)
    simpa [small hp p2 pn pl] using pays
  have endcase (x q : ℕ) (xp : x∈n.primeFactors) (hq : q.Prime) (q2 : 2<q) (qn : q∣n)
      (terminalCase : terminal x q) : ¬q∣1+x^n.factorization x := by
    rcases terminalCase with ⟨lt,out⟩|rfl|⟨rfl,ne⟩|⟨rfl,ne⟩|⟨rfl,ne⟩|⟨rfl,ne⟩
    · rcases low q hq qn lt with h|h|h|h|h|h|h|h <;> simp [h] at out
    · exact (no433 qn).elim
    · exact uniquePay xp hq (by decide) three (by decide) (by norm_num) (by decide) five (by decide) ne (by decide)
    · exact uniquePay xp hq (by decide) five (by decide) (by norm_num) (by decide) nineteen (by decide) ne (by decide)
    · exact uniquePay xp hq (by decide) seven (by decide) (by norm_num) (by decide) d223 (by decide) ne (by decide)
    · exact uniquePay xp hq (by decide) nineteen (by decide) (by norm_num) (by decide) d607 (by decide) ne (by decide)
  intro d hrow t exp
  obtain ⟨⟨key,pa⟩,row,eq⟩ := List.mem_map.mp hrow
  change key=(w,d) at eq
  subst key
  have good := evidence_valid _ row
  cases pa with
  | nil => exact good
  | cons q rest =>
    obtain ⟨mem,q2,bound,mval,path⟩ := good
    have hq := prime_from_table q mem
    have modval := mpow_cast (m:=q) 12 w d bound
    rw [mval,Nat.cast_sub (Nat.le_of_lt hq.one_lt),ZMod.natCast_self,Nat.cast_one,zero_sub] at modval
    have pay : q∣1+w^n.factorization w := by
      apply cast_minus_one.mpr
      rw [exp,pow_mul,←modval]
      exact (show Odd (2*t+1) from ⟨t,by omega⟩).neg_one_pow
    exact chain_contradiction hn simple endcase wm hq q2 pay rest path

private theorem double_dvd {e d : ℕ} (div : d∣e) (forbidden : ∀ t, e≠d*(2*t+1)) : 2*d∣e := by
  obtain ⟨k,rfl⟩ := div
  have even : k%2=0 := by
    by_contra h
    exact forbidden (k/2) (congrArg (fun i => d*i) (by omega))
  refine ⟨k/2,?_⟩
  calc
    d*k = d*(2*(k/2)) := congrArg (fun i => d*i) (by omega)
    _ = (2*d)*(k/2) := by ring

private theorem power_dvd {w e : ℕ} (reject : ∀ d, (w,d)∈excluded → ∀ t, e≠d*(2*t+1))
    (k : ℕ) (covered : ∀ j<k, (w,2^j)∈excluded) : 2^k∣e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm]
    exact double_dvd (ih (fun j hj => covered j (by omega))) (reject _ (covered k (by omega)))

/-- Pairs of w and the guaranteed minimum exponent of 2 in its valuation. -/
private def bounds : List (ℕ × ℕ) :=
  [(15391,8), (15619,8), (16519,5),
   (16651,9), (17029,6), (17839,5),
   (18121,9), (21031,4), (22531,5)]

private theorem coverage : ∀ row ∈ bounds, ∀ j : Fin row.2, (row.1,2^j.val)∈excluded := by
  decide +kernel

/-- Apply this to valuation_exclusions for the original support at n. -/
theorem valuation_bound {w e k : ℕ} (row : (w,k)∈bounds)
    (reject : ∀ d, (w,d)∈excluded → ∀ t, e≠d*(2*t+1)) : 2^k∣e :=
  power_dvd reject k (fun j hj => coverage (w,k) row ⟨j,hj⟩)



end NineValuations

/- # The mixed Fermat seed exceeds four billion in Erdős #1052

Neon's Fermat-factor observation forces the unique mixed seed into a Fermat
number. Eight explicit prime factors exclude indices 6 through 13. Mathlib's
congruence for Fermat divisors and repeated squaring check the small primes
at higher indices. The two remaining small primes violate the supplier
conditions. This standalone calculation builds on proxical's reduction,
KimiK's order observation and the Homie Board collaboration.
-/


namespace MixedSevenFermat

private def residue (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | s+1 => let t := residue q s; t*t%q

private theorem residue_cast (q s : ℕ) : (residue q s : ZMod q)=(2 : ZMod q)^(2^s) := by
  induction s with
  | zero => simp [residue]
  | succ s ih => rw [residue,ZMod.natCast_mod,Nat.cast_mul,ih,pow_succ (2 : ℕ),pow_mul,pow_two]

private def step (s : ℕ) := 2^(s+2)
private def first (s : ℕ) := if s%2=0 then 1 else 2
private def candidate (s i : ℕ) := (3*i+first s)*step s+1
private def blocks (s : ℕ) := 4294967296/(384*step s)+1
private def possible (q : ℕ) : Prop := q=13631489 ∨ q=167772161
private instance (q : ℕ) : Decidable (possible q) := by unfold possible; infer_instance
private def test (s i : ℕ) : Bool :=
  let q := candidate s i
  decide (4294967296<q ∨ residue q s ≠ q-1 ∨ possible q)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row14 : ∀ b : Fin (blocks 14), ∀ i : Fin 128, test 14 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row15 : ∀ b : Fin (blocks 15), ∀ i : Fin 128, test 15 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row16 : ∀ b : Fin (blocks 16), ∀ i : Fin 128, test 16 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row17 : ∀ b : Fin (blocks 17), ∀ i : Fin 128, test 17 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row18 : ∀ b : Fin (blocks 18), ∀ i : Fin 128, test 18 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row19 : ∀ b : Fin (blocks 19), ∀ i : Fin 128, test 19 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row20 : ∀ b : Fin (blocks 20), ∀ i : Fin 128, test 20 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row21 : ∀ b : Fin (blocks 21), ∀ i : Fin 128, test 21 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row22 : ∀ b : Fin (blocks 22), ∀ i : Fin 128, test 22 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row23 : ∀ b : Fin (blocks 23), ∀ i : Fin 128, test 23 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row24 : ∀ b : Fin (blocks 24), ∀ i : Fin 128, test 24 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row25 : ∀ b : Fin (blocks 25), ∀ i : Fin 128, test 25 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row26 : ∀ b : Fin (blocks 26), ∀ i : Fin 128, test 26 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row27 : ∀ b : Fin (blocks 27), ∀ i : Fin 128, test 27 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row28 : ∀ b : Fin (blocks 28), ∀ i : Fin 128, test 28 (128*b.val+i.val)=true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 7000000 in
private theorem row29 : ∀ b : Fin (blocks 29), ∀ i : Fin 128, test 29 (128*b.val+i.val)=true := by
  decide +kernel

private theorem row_checked {s : ℕ} (lo : 14 ≤ s) (hi : s < 30) :
    ∀ b : Fin (blocks s), ∀ i : Fin 128, test s (128*b.val+i.val)=true := by
  interval_cases s
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29

private theorem locate {s z k : ℕ} (lo : 14 ≤ s) (hi : s < 30) (bound : z≤4294967296)
    (mod3 : z%3=2) (eq : z=k*2^(s+2)+1) :
    z=candidate s (k/3) ∧ (k/3)/128<blocks s := by
  have tab : first s=step s%3 := by interval_cases s <;> decide
  have small (a b : Fin 3) : (a.val*b.val+1)%3=2 → a.val=b.val := by
    revert a b
    decide
  have f : (k%3*(step s%3)+1)%3=2 := by
    change z=k*step s+1 at eq
    calc
      _ = ((k*step s)%3+1)%3 := by rw [Nat.mul_mod k (step s) 3,Nat.mod_add_mod]
      _ = (k*step s+1)%3 := by simp [Nat.add_mod]
      _ = 2 := eq ▸ mod3
  have kr := small ⟨k%3,Nat.mod_lt _ (by decide)⟩ ⟨step s%3,Nat.mod_lt _ (by decide)⟩ f
  constructor
  · change z=(3*(k/3)+first s)*step s+1
    rw [tab,←show k%3=step s%3 from kr,Nat.add_comm (3*(k/3)),Nat.mod_add_div]
    exact eq
  · unfold blocks
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by unfold step; positivity)).mpr
    have lim := (Nat.mul_le_mul_right 3 (Nat.div_mul_le_self (k/3) 128)).trans (Nat.div_mul_le_self k 3)
    have maxk : k*step s≤4294967296 := by change z=k*step s+1 at eq; omega
    calc
      _ = ((k/3/128*128)*3)*step s := by ring
      _ ≤ k*step s := Nat.mul_le_mul_right _ lim
      _ ≤ _ := maxk

/-- A prime congruent to 2 modulo 3 that divides F_s for s ≥ 14 either
exceeds 2^32 or is one of two explicit exceptions. -/
theorem divisor_fork {s z : ℕ} (lo : 14 ≤ s) (pr : z.Prime) (mod3 : z%3=2)
    (div : z∣Nat.fermatNumber s) : 4294967296<z ∨ z=13631489 ∨ z=167772161 := by
  by_cases bound : 4294967296<z
  · exact Or.inl bound
  have small := Nat.le_of_not_gt bound
  obtain ⟨k,eq⟩ := Nat.fermat_primeFactors_one_lt s z (by omega) pr div
  have kpos : 0<k := by
    by_contra! h
    have t : k=0 := by omega
    simp [t] at eq
    exact pr.ne_one eq
  have hi : s < 30 := by
    by_contra! big
    have hstep : 2^32 ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have prod := Nat.le_mul_of_pos_left (2^(s+2)) kpos
    omega
  obtain ⟨form,boundI⟩ := locate lo hi small mod3 eq
  have flag := row_checked lo hi ⟨(k/3)/128,boundI⟩ ⟨(k/3)%128,Nat.mod_lt _ (by decide)⟩
  change test s (128*((k/3)/128)+(k/3)%128)=true at flag
  rw [Nat.add_comm, Nat.mod_add_div] at flag
  unfold test at flag
  rw [←form,decide_eq_true_eq] at flag
  apply Or.inr
  rcases flag with high|ne|result
  · omega
  · exfalso
    apply ne
    have odd := pr.two_le
    have cast : ((2 : ZMod z)^(2^s)) = -1 := by
      have h := (ZMod.natCast_eq_zero_iff _ z).mpr div
      unfold Nat.fermatNumber at h
      push_cast at h
      linear_combination h
    have nc := (residue_cast z s).trans cast
    have neg : (((z-1 : ℕ) : ZMod z)) = -1 := by
      rw [Nat.cast_sub pr.one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub]
    have vv := congrArg ZMod.val (nc.trans neg.symm)
    have less : residue z s<z := by cases s <;> exact Nat.mod_lt _ pr.pos
    have sub : z-1<z := Nat.sub_lt pr.pos (by decide)
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt less,Nat.mod_eq_of_lt sub] using vv
  · exact result

end MixedSevenFermat

namespace MixedSevenFermat

open NineValuations (mpow mpow_cast cast_minus_one component distinct_source)

private theorem mod_factor (xs : List ℕ) (h : xs.prod%3=2) : ∃ q∈xs, q%3=2 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x%3=2
    · exact ⟨x,List.mem_cons_self,hx⟩
    have small (i j : Fin 3) (eq : (i.val*j.val)%3=2) (ne : i.val≠2) : j.val=2 := by
      revert i j
      decide
    rw [List.prod_cons,Nat.mul_mod] at h
    obtain ⟨q,hq,hres⟩ := ih (small ⟨x%3,Nat.mod_lt _ (by decide)⟩
      ⟨xs.prod%3,Nat.mod_lt _ (by decide)⟩ h hx)
    exact ⟨q,List.mem_cons_of_mem _ hq,hres⟩

private theorem fermat_factor_two {s : ℕ} (large : 6 ≤ s) :
    ∃ q, q.Prime ∧ q ∣ Nat.fermatNumber s ∧ q%3=2 := by
  have exp : 2^s=2*2^(s-1) := by
    rw [←pow_succ']; congr 1; omega
  have cyc : (2^2 : ℕ) ≡ 1 [MOD 3] := by decide
  have mod : Nat.fermatNumber s%3=2 := by
    have t := cyc.pow (2^(s-1))
    change (2^2)^(2^(s-1))%3=1^(2^(s-1))%3 at t
    rw [Nat.fermatNumber,exp,pow_mul,Nat.add_mod,t,one_pow]
    decide
  have nz : Nat.fermatNumber s≠0 := by exact Nat.succ_ne_zero _
  have eq := Nat.prod_primeFactorsList nz
  obtain ⟨q,h,hmod⟩ := mod_factor (Nat.fermatNumber s).primeFactorsList (by rwa [eq])
  exact ⟨q,Nat.prime_of_mem_primeFactorsList h,Nat.dvd_of_mem_primeFactorsList h,hmod⟩

/-- For a positive multiple a of 64, write a as 2^s times an odd integer. The
2-mod-3 seed z is the only possible 2-mod-3 prime divisor of F_s. -/
theorem fermat_support {n a z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (base2 : a=n.factorization 2) (pos : 0<a) (ha : 64∣a) (w3 : w%3=1)
    (zlo : 5<z) (wlo : 15292≤w) (three : 3∣n) (five : 5∣n) :
    ∃ s, 6 ≤ s ∧ 2^s∣a ∧ z∣Nat.fermatNumber s ∧
      ∀ q, q.Prime → q∣Nat.fermatNumber s → q%3=2 → q=z := by
  obtain ⟨b,hb⟩ := ha
  have bn : b≠0 := by omega
  obtain ⟨u,m,odd,hm⟩ := Nat.exists_eq_two_pow_mul_odd bn
  let s := u+6
  have large : 6 ≤ s := by dsimp [s]; omega
  have exp : a=2^s*m := by rw [hb,hm]; dsimp [s]; rw [pow_add]; ring
  have div : Nat.fermatNumber s ∣ 1+2^a := by
    simpa only [Nat.fermatNumber,exp,pow_mul,one_pow,Nat.add_comm 1] using
      odd.nat_add_dvd_pow_add_pow (2^(2^s)) 1
  have pos2 : 0<n.factorization 2 := base2 ▸ pos
  have td : 2^1∣n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr pos2
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by simpa using td,hn.2.ne'⟩
  have fd : Nat.fermatNumber s∣2*n := div.trans (by simpa only [base2] using component hn two)
  have simple {r : ℕ} (hr : r.Prime) (rd : r∣n) (r2 : r≠2)
      (out : r∉({3967,z,w} : Finset ℕ)) : n.factorization r=1 := by
    have posr := hr.factorization_pos_of_dvd hn.2.ne' rd
    by_contra h
    exact out ((supp r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - h posr; omega)⟩)
  have v3 := simple (r:=3) (by norm_num) three (by decide)
    (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - wlo zlo; omega)
  have v5 := simple (r:=5) (by norm_num) five (by decide)
    (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - wlo zlo; omega)
  have unique (q : ℕ) (hq : q.Prime) (qd : q∣Nat.fermatNumber s) (q3 : q%3=2) : q=z := by
    obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt s q (by omega) hq qd
    have kp : 0<k := by
      by_contra! h
      have hzero : k=0 := by omega
      simp [hzero] at hk
      exact hq.ne_one hk
    have minpow : 2^8 ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have kbound := Nat.le_mul_of_pos_left (2^(s+2)) kp
    have qlarge : 256<q := by clear * - hk minpow kbound; omega
    have qn := ((Nat.coprime_primes hq Nat.prime_two).mpr (by clear * - qlarge; omega)).dvd_of_dvd_mul_left (qd.trans fd)
    by_contra ne
    have vq := simple hq qn (by clear * - qlarge; omega)
      (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - q3 w3 ne; omega)
    apply distinct_source hn (by norm_num) (by decide) v3 (by clear * - qlarge; omega : q≠5)
      (Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩) (Nat.mem_primeFactors.mpr ⟨by norm_num,five,hn.2.ne'⟩)
      (by rw [v5,pow_one]; decide)
    rw [vq,pow_one]
    clear * - q3
    omega
  obtain ⟨q,hq,qd,q3⟩ := fermat_factor_two large
  exact ⟨s,large,⟨m,exp⟩,unique q hq qd q3 ▸ qd,unique⟩

end MixedSevenFermat

namespace MixedSevenFermat.Low

open NineValuations (mpow mpow_cast cast_minus_one component distinct_source)

private def primeTable : List (ℕ × ℕ × List ℕ) :=
  [(2,0,[]),
   (3,0,[]),
   (5,0,[]),
   (7,0,[]),
   (11,0,[]),
   (13,0,[]),
   (17,0,[]),
   (19,0,[]),
   (31,0,[]),
   (37,0,[]),
   (43,0,[]),
   (47,0,[]),
   (53,0,[]),
   (89,0,[]),
   (103,5,[2,3,17]),
   (137,3,[2,2,2,17]),
   (157,5,[2,2,3,13]),
   (173,2,[2,2,43]),
   (179,2,[2,89]),
   (181,2,[2,2,3,3,5]),
   (347,2,[2,173]),
   (359,7,[2,179]),
   (373,2,[2,2,3,31]),
   (449,3,[2,2,2,2,2,2,7]),
   (719,11,[2,359]),
   (823,3,[2,3,137]),
   (1217,3,[2,2,2,2,2,2,19]),
   (2791,6,[2,3,3,5,31]),
   (11131,2,[2,3,5,7,53]),
   (16657,5,[2,2,2,2,3,347]),
   (16747,2,[2,3,2791]),
   (52673,3,[2,2,2,2,2,2,823]),
   (114689,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,7]),
   (166571,2,[2,5,16657]),
   (752107,2,[2,3,103,1217]),
   (974849,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,7,17]),
   (1896229,2,[2,2,3,3,52673]),
   (2424833,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,37]),
   (2998279,3,[2,3,3,166571]),
   (45592577,3,[2,2,2,2,2,2,2,2,2,2,2,2,11131]),
   (3853149761,6,[2,2,2,2,2,2,5,719,16747]),
   (18533742247,6,[2,3,3,3,181,1896229]),
   (2710954639361,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,11,752107]),
   (67280421310721,3,[2,2,2,2,2,2,2,2,5,47,373,2998279]),
   (116503103764643,2,[2,7,449,18533742247]),
   (1238926361552897,3,[2,2,2,2,2,2,2,2,2,2,2,157,3853149761]),
   (59649589127497217,3,[2,2,2,2,2,2,2,2,2,116503103764643])]
private abbrev PrimeEntry := ℕ × ℕ × List ℕ
private def recordedPrimes := primeTable.map Prod.fst

private def primeEntryOK (row : PrimeEntry) : Prop :=
  let p := row.1
  let g := row.2.1
  let fs := row.2.2
  if p≤100 then p.Prime else
    p-1<2^56 ∧ fs.prod=p-1 ∧ mpow p 56 g (p-1)=1 ∧
    ∀ f ∈ fs, f<p ∧ f∈recordedPrimes ∧ mpow p 56 g ((p-1)/f)%p ≠ 1%p

private instance (row : PrimeEntry) : Decidable (primeEntryOK row) := by
  unfold primeEntryOK; dsimp only; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem primes_checked : ∀ t ∈ primeTable, primeEntryOK t := by decide +kernel

theorem prime_from_table (p : ℕ) (mem : p∈recordedPrimes) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨⟨x,g,fs⟩,row,eq⟩ := List.mem_map.mp mem
    change x=p at eq
    subst x
    have valid := primes_checked _ row
    unfold primeEntryOK at valid
    dsimp only at valid
    split_ifs at valid with small
    · exact valid
    obtain ⟨lim,fac,one,less⟩ := valid
    apply lucas_primality p (g : ZMod p)
    · have calc₁ := mpow_cast (m:=p) 56 g (p-1) lim
      rw [one] at calc₁
      simpa using calc₁.symm
    · intro f hf hd eq
      rw [←fac] at hd
      obtain ⟨v,hv,fv⟩ := hf.prime.dvd_prod_iff.mp hd
      obtain ⟨lt,member,ne⟩ := less v hv
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hf (ih v lt member)).mp fv
      have le := Nat.div_le_self (p-1) f
      have val := mpow_cast (m:=p) 56 g ((p-1)/f) (by omega)
      rw [eq] at val
      apply ne
      simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val val

private def witnesses : List (ℕ × ℕ) := [(6,67280421310721), (7,59649589127497217), (8,1238926361552897), (9,2424833), (10,45592577), (11,974849), (12,114689), (13,2710954639361)]
private theorem checked : ∀ row∈witnesses, row.2∈recordedPrimes ∧ row.2%3=2 ∧
    3967<row.2 ∧ 2^row.1<16384 ∧ mpow row.2 14 2 (2^row.1)=row.2-1 ∧
    (mpow 7933 12 row.2 3966=1 ∨ row.2%5=2 ∨ row.2%5=3) := by decide +kernel

private theorem at_index {s : ℕ} (lo : 6 ≤ s) (hi : s < 14) : ∃ q, (s,q)∈witnesses := by
  interval_cases s <;> first
  | exact ⟨67280421310721, by decide⟩
  | exact ⟨59649589127497217, by decide⟩
  | exact ⟨1238926361552897, by decide⟩
  | exact ⟨2424833, by decide⟩
  | exact ⟨45592577, by decide⟩
  | exact ⟨974849, by decide⟩
  | exact ⟨114689, by decide⟩
  | exact ⟨2710954639361, by decide⟩


theorem index_ge_14 {n z w s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ p, p∈({3967,z,w} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wlo : 15292≤w) (even : Even (n.factorization z)) (not4 : ¬4∣n.factorization z)
    (supply : 7933∣1+z^n.factorization z) (s5 : 5∣n) (s19 : 19∣n)
    (lo : 6 ≤ s) (forced : ∀ q, q.Prime → q∣Nat.fermatNumber s → q%3=2 → q=z) :
    14 ≤ s := by
  by_contra! hi
  obtain ⟨q,r⟩ := at_index lo hi
  obtain ⟨mem,q3,large,lim,val,blocked⟩ := checked (s,q) r
  have pq := prime_from_table q mem
  have res := mpow_cast (m:=q) 14 2 (2^s) lim
  rw [val,Nat.cast_sub pq.one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub] at res
  have qf : q∣Nat.fermatNumber s := by
    rw [Nat.fermatNumber,Nat.add_comm]
    exact cast_minus_one.mpr res.symm
  obtain rfl := forced q pq qf q3
  rcases blocked with h|h
  · have c := mpow_cast (m:=7933) 12 q 3966 (by decide)
    rw [h] at c
    have cyc : (q : ZMod 7933)^3966=1 := by simpa using c.symm
    obtain ⟨j,hj⟩ := even
    have x : (q : ZMod 7933)^(n.factorization q*1983)=1 := by
      rw [show n.factorization q*1983=3966*j by clear * - hj; omega,pow_mul,cyc,one_pow]
    rw [pow_mul,cast_minus_one.mp supply,show (-1 : ZMod 7933)^1983=-1 by norm_num] at x
    exact (by decide : (-1 : ZMod 7933)≠1) x
  · have sq : (q : ZMod 5)^2=-1 := by
      rw [←ZMod.natCast_mod q 5]
      rcases h with h|h <;> rw [h] <;> decide
    have ef : n.factorization q=2*(2*(n.factorization q/4)+1) := by
      obtain ⟨j,hj⟩ := even
      clear * - hj not4
      omega
    have pay : 5∣1+q^n.factorization q := by
      apply cast_minus_one.mpr
      rw [ef,pow_mul,sq]
      exact (show Odd (2*(n.factorization q/4)+1) from ⟨_,rfl⟩).neg_one_pow
    obtain ⟨_,_,qs⟩ := (supp q).mp (by simp)
    have qm := Nat.mem_primeFactors.mpr ⟨pq,(dvd_pow_self _ (by decide : 2≠0)).trans qs,hn.2.ne'⟩
    have simple {p : ℕ} (pr : p.Prime) (d : p∣n) (p2 : p≠2) (sm : p<3967) : n.factorization p=1 := by
      have pos := pr.factorization_pos_of_dvd hn.2.ne' d
      by_contra h
      have ins := (supp p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - h pos; omega)⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at ins
      clear * - sm large wlo ins
      omega
    have f5 := simple (p:=5) (by norm_num) s5 (by decide) (by decide)
    have f19 := simple (p:=19) (by norm_num) s19 (by decide) (by decide)
    exact distinct_source hn (by norm_num) (by decide) f5 (by clear * - large; omega : q≠19) qm
      (Nat.mem_primeFactors.mpr ⟨by norm_num,s19,hn.2.ne'⟩) (by rw [f19,pow_one]; decide) pay

end MixedSevenFermat.Low

namespace MixedSevenFermat

open NineValuations (mpow mpow_cast cast_minus_one component distinct_source)

private theorem prime6924641 : Nat.Prime 6924641 := by norm_num

set_option maxHeartbeats 1200000 in
theorem exceptions_excluded {n z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (wlo : 15292≤w) (whi : w≤31237) (even : Even (n.factorization z)) (not4 : ¬4∣n.factorization z)
    (supply : 7933∣1+z^n.factorization z) (three : 3∣n) (five : 5∣n) :
    ¬(z=13631489 ∨ z=167772161) := by
  rintro (rfl|rfl)
  · obtain ⟨pr,_,sq⟩ := (supp 13631489).mp (by simp)
    have zm := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self _ (by decide : 2≠0)).trans sq,hn.2.ne'⟩
    have eform : n.factorization 13631489 = 2*(2*(n.factorization 13631489/4)+1) := by
      obtain ⟨j,hj⟩ := even
      clear * - hj not4
      omega
    have pays : 6924641∣1+13631489^n.factorization 13631489 := by
      apply cast_minus_one.mpr
      rw [eform,pow_mul,show (((13631489 : ℕ) : ZMod 6924641)^2) = -1 by decide]
      exact (show Odd (2*(n.factorization 13631489/4)+1) from ⟨_,rfl⟩).neg_one_pow
    have qr : Nat.Prime 6924641 := by exact prime6924641
    have qn := ((Nat.coprime_primes qr Nat.prime_two).mpr (by decide)).dvd_of_dvd_mul_left (pays.trans (component hn zm))
    have simple {r : ℕ} (hr : r.Prime) (rd : r∣n) (r2 : r≠2) (out : r∉({3967,13631489,w} : Finset ℕ)) :
        n.factorization r=1 := by
      have pos := hr.factorization_pos_of_dvd hn.2.ne' rd
      by_contra h
      exact out ((supp r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - h pos; omega)⟩)
    have f3 := simple (r:=3) (by norm_num) three (by decide) (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - wlo whi; omega)
    have f5 := simple (r:=5) (by norm_num) five (by decide) (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - wlo whi; omega)
    have fq := simple qr qn (by decide) (by simp only [Finset.mem_insert,Finset.mem_singleton]; clear * - wlo whi; omega)
    apply distinct_source hn (by norm_num) (by decide) f3 (by decide : 6924641≠5)
      (Nat.mem_primeFactors.mpr ⟨qr,qn,hn.2.ne'⟩) (Nat.mem_primeFactors.mpr ⟨by norm_num,five,hn.2.ne'⟩)
      (by rw [f5,pow_one]; decide)
    rw [fq,pow_one]
    decide
  · have c := mpow_cast (m:=7933) 12 167772161 3966 (by decide)
    rw [show mpow 7933 12 167772161 3966=1 by decide +kernel] at c
    have cyc : ((167772161 : ℕ) : ZMod 7933)^3966=1 := by simpa using c.symm
    obtain ⟨j,hj⟩ := even
    have x : ((167772161 : ℕ) : ZMod 7933)^(n.factorization 167772161*1983)=1 := by
      rw [show n.factorization 167772161*1983=3966*j by clear * - hj; omega,pow_mul,cyc,one_pow]
    rw [pow_mul,cast_minus_one.mp supply,show (-1 : ZMod 7933)^1983=-1 by norm_num] at x
    exact (by decide : (-1 : ZMod 7933)≠1) x
end MixedSevenFermat

namespace MixedSevenFermat
/-- The seed supplying 7933 exceeds 2^32 and the exponent of 2 is
divisible by 2^14. The exact seven-prime list is unnecessary here. -/
theorem seed_bound {n a z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (a2 : a=n.factorization 2) (apos : 0<a) (a64 : 64∣a) (zlo : 5<z)
    (w3 : w%3=1) (wlo : 15292≤w) (whi : w≤31237)
    (even : Even (n.factorization z)) (not4 : ¬4∣n.factorization z)
    (supply : 7933∣1+z^n.factorization z) (s3 : 3∣n) (s5 : 5∣n) (s19 : 19∣n) :
    16384∣a ∧ 4294967296<z := by
  obtain ⟨s,large,sd,fd,unique⟩ := fermat_support hn supp a2 apos a64 w3 zlo wlo s3 s5
  have hi := Low.index_ge_14 hn supp wlo even not4 supply s5 s19 large unique
  obtain ⟨pr,_,sq⟩ := (supp z).mp (by simp)
  have z3 : z%3=2 := by
    obtain ⟨q,pq,qf,res⟩ := fermat_factor_two large
    exact unique q pq qf res ▸ res
  have fork := divisor_fork hi pr z3 fd
  have gone := exceptions_excluded hn supp wlo whi even not4 supply s3 s5
  exact ⟨(pow_dvd_pow 2 hi).trans sd,fork.resolve_right gone⟩
end MixedSevenFermat

/- The unique source of the simple prime 7933 in the nine-prime branch. -/
namespace NineSource
open NineValuations OMA.R_Erdos1052_erdos_1052_R1

private theorem prime7933 : Nat.Prime 7933 := by norm_num

theorem no_four {x e : ℕ} (four : 4∣e) : ¬7933∣1+x^e := by
  let : Fact (Nat.Prime 7933) := ⟨prime7933⟩
  rintro pay
  obtain ⟨k,rfl⟩ := four
  have paid := cast_minus_one.mp pay
  by_cases nz : (x : ZMod 7933)=0
  · by_cases kz : k=0
    · subst k
      simp only [mul_zero,pow_zero] at paid
      exact (by decide : (1 : ZMod 7933) ≠ -1) paid
    · rw [nz,zero_pow (Nat.mul_ne_zero (by decide) kz)] at paid
      exact (by decide : (0 : ZMod 7933) ≠ -1) paid
  have per : (x : ZMod 7933)^7932=1 := ZMod.pow_card_sub_one_eq_one nz
  have neg : (x : ZMod 7933)^(4*k*1983) = -1 := by
    rw [pow_mul,paid]; exact (show Odd 1983 from ⟨991,rfl⟩).neg_one_pow
  rw [show 4*k*1983=7932*k by omega,pow_mul,per,one_pow] at neg
  exact (by decide : (1 : ZMod 7933)≠-1) neg

private theorem no_3967 {e : ℕ} (odd : Odd e) : ¬7933∣1+3967^e := by
  intro pay
  have cc : ((3967:ℕ) : ZMod 7933)^3966 = -1 := by
    have h := mpow_cast (m:=7933) 12 3967 3966 (by decide)
    rw [show mpow 7933 12 3967 3966=7932 by decide +kernel] at h
    exact h.symm.trans (by decide)
  have p := cast_minus_one.mp pay
  have h : (-1 : ZMod 7933)=1 := calc
    _ = (-1)^e := odd.neg_one_pow.symm
    _ = (((3967:ℕ) : ZMod 7933)^3966)^e := by rw [cc]
    _ = (((3967:ℕ) : ZMod 7933)^e)^3966 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 3966 e]
    _ = 1 := by rw [p]; exact (show Even 3966 from ⟨1983,rfl⟩).neg_one_pow
  exact (by decide : (-1 : ZMod 7933) ≠ 1) h

/-- If the seed does not pay 7933, a simple prime does. -/
theorem simple_source {n z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (n7933 : 7933∣n) (four2 : 4∣n.factorization 2) (fourw : 4∣n.factorization w)
    (odd : Odd (n.factorization 3967)) (off : ¬7933∣1+z^n.factorization z) :
    ∃ p∈n.primeFactors, n.factorization p=1 ∧ 7933∣p+1 := by
  have div : 7933∣∏ r∈n.primeFactors,(1+r^n.factorization r) := by
    rw [prod_eq_two_mul hn]; exact n7933.trans (dvd_mul_left _ _)
  obtain ⟨p,pm,paid⟩ := (prime7933.prime.dvd_finsetProd_iff (fun r : ℕ => 1+r^n.factorization r)).mp div
  have pr := Nat.prime_of_mem_primeFactors pm
  have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have simple : n.factorization p=1 := by
    by_contra ns
    by_cases two : p=2
    · subst p; exact no_four four2 paid
    have inside := (support p).mpr ⟨pr,two,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - pos ns; omega)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at inside
    rcases inside with rfl|rfl|rfl
    · exact no_3967 odd paid
    · exact off paid
    · exact no_four fourw paid
  exact ⟨p,pm,simple,by simpa only [simple,pow_one,Nat.add_comm 1] using paid⟩

private def residual (k : ℕ) := k / k.gcd (2^13*223^2)
private theorem table : ∀ i : Fin 742,
    let k:=6*i.val+2; let p:=7933*k-1; let n:=residual k; let r:=n.minFac
    k=8 ∨ k=128 ∨ p%5=0 ∨ p%7=0 ∨ p%11=0 ∨ p%991=0 ∨
      (n≠1 ∧ r∣k ∧ r≠2 ∧ r≠223 ∧ r<2224) := by
  set_option maxRecDepth 10000 in decide +kernel

set_option maxHeartbeats 3000000 in
private theorem short_range {p : ℕ} (pp : p.Prime) (p3 : p%3=1) (div : 7933∣p+1)
    (small : ∀ r, r.Prime → r∣p+1 → r<2224 → r=2 ∨ r=223) :
    p=63463 ∨ p=1015423 ∨ 35285983≤p := by
  by_cases big : 35285983≤p
  · exact Or.inr (Or.inr big)
  obtain ⟨k,eq⟩ := div
  have lo : 7932≤p := by
    have h := Nat.le_of_dvd (Nat.succ_pos p) (show 7933∣p+1 from ⟨k,eq⟩)
    clear * - h; omega
  have m2 := pp.eq_two_or_odd.resolve_left (by clear * - lo; omega)
  have k2 : k%2=0 := by
    have h := congrArg (fun x => x%2) eq
    simpa only [Nat.add_mod p 1 2,Nat.mul_mod 7933 k 2,m2,show 7933%2=1 by decide,one_mul,Nat.mod_mod] using h.symm
  have k3 : k%3=2 := by
    have h := congrArg (fun x => x%3) eq
    simpa only [Nat.add_mod p 1 3,Nat.mul_mod 7933 k 3,p3,show 7933%3=1 by decide,one_mul,Nat.mod_mod] using h.symm
  let i : Fin 742 := ⟨k/6,by clear * - eq big; omega⟩
  have h6 : k%6=2 := by
    have t : ∀ j : Fin 6, j.val%2=0 → j.val%3=2 → j.val=2 := by decide
    apply t ⟨k%6,Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 2∣6)] using k2
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 3∣6)] using k3
  have form : 6*i.val+2=k := by dsimp [i]; clear * - h6; omega
  have sub : 7933*k-1=p := by clear * - eq; omega
  have row := table i
  dsimp only at row
  rw [form,sub] at row
  have proper (q) (large : 1<q) (bound : q<p) (zero : p%q=0) : False := by
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero zero) with h|h <;> clear * - large bound h <;> omega
  rcases row with e|e|d|d|d|d|⟨nr,rk,r2,r223,rl⟩
  · clear * - eq e; omega
  · clear * - eq e; omega
  · exact (proper 5 (by decide) (by clear * - lo; omega) d).elim
  · exact (proper 7 (by decide) (by clear * - lo; omega) d).elim
  · exact (proper 11 (by decide) (by clear * - lo; omega) d).elim
  · exact (proper 991 (by decide) (by clear * - lo; omega) d).elim
  · have rd : (residual k).minFac∣p+1 := eq ▸ rk.trans (dvd_mul_left _ _)
    rcases small _ (Nat.minFac_prime nr) rd rl with h|h <;> contradiction

set_option maxHeartbeats 4000000 in
/-- All other simple suppliers of 7933 are at least 35285983. -/
theorem supplier_range {n z w p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (zlo : 3967<z) (wlo : 3967<w) (odd : Odd (n.factorization 3967))
    (low : ∀ q : ℕ, q.Prime → q∣n → q<2224 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (bad3 : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q∈({3967,z,w} : Finset ℕ))
    (nineteen : 19∣n) (d223 : 223∣n) (d607 : 607∣n)
    (d19423 : 19423∣n) (v19423 : n.factorization 19423=1)
    (pm : p∈n.primeFactors) (one : n.factorization p=1) (paid : 7933∣p+1) :
    p=63463 ∨ p=1015423 ∨ 35285983≤p := by
  have pp := Nat.prime_of_mem_primeFactors pm
  have bound := Nat.le_of_dvd (Nat.succ_pos p) paid
  have p3 : p%3=1 := by
    have tri : p%3=0 ∨ p%3=1 ∨ p%3=2 := by clear * - p; omega
    rcases tri with h|h|h
    · rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero h) with he|he <;> clear * - he bound <;> omega
    · exact h
    · have mem := bad3 p pp (by clear * - bound; omega) (by clear * - bound; omega) h (Nat.dvd_of_mem_primeFactors pm)
      have sq := ((support p).mp mem).2.2
      have high := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp sq
      clear * - high one; omega
  apply short_range pp p3 paid
  intro r rp rd rl
  by_cases two : r=2
  · exact Or.inl two
  have rn := ((Nat.coprime_primes rp Nat.prime_two).mpr two).dvd_of_dvd_mul_left
    ((show r∣1+p^n.factorization p by simpa only [one,pow_one,Nat.add_comm 1] using rd).trans (component hn pm))
  have simple (x : ℕ) (xp : x.Prime) (x2 : x≠2) (xn : x∣n) (xl : x<3967) : n.factorization x=1 := by
    have pos := xp.factorization_pos_of_dvd hn.2.ne' xn
    by_contra ne
    have mem := (support x).mpr ⟨xp,x2,(xp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - pos ne; omega)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    clear * - mem xl zlo wlo
    omega
  have block (x : ℕ) (xp : x.Prime) (xn : x∣n) (ne : p≠x) (d : r∣1+x^n.factorization x) : False := by
    exact distinct_source hn rp two (simple r rp two rn (by clear * - rl; omega)) ne pm
      (Nat.mem_primeFactors.mpr ⟨xp,xn,hn.2.ne'⟩) d (by simpa only [one,pow_one,Nat.add_comm 1] using rd)
  rcases low r rp rn rl with h|h|h|h|h|h|h|h
  · exact Or.inl h
  · subst r; clear * - p3 rd; omega
  · subst r
    exact (block 19 (by norm_num) nineteen (by clear * - bound; omega) (by rw [simple 19 (by norm_num) (by decide) nineteen (by decide),pow_one]; decide)).elim
  · subst r
    exact (block 223 (by norm_num) d223 (by clear * - bound; omega) (by rw [simple 223 (by norm_num) (by decide) d223 (by decide),pow_one]; decide)).elim
  · subst r
    exact (block 607 (by norm_num) d607 (by clear * - bound; omega) (by rw [simple 607 (by norm_num) (by decide) d607 (by decide),pow_one]; decide)).elim
  · subst r
    obtain ⟨pr,_,sq⟩ := (support 3967).mp (by simp)
    have nd := (dvd_pow_self 3967 (by decide : 2≠0)).trans sq
    have d : 31∣1+3967^n.factorization 3967 := by
      simpa only [one_pow] using (show 31∣1+3967 by decide).trans (odd.nat_add_dvd_pow_add_pow 1 3967)
    exact (block 3967 pr nd (by clear * - bound; omega) d).elim
  · exact Or.inr h
  · subst r
    have ne : p≠19423 := by rintro rfl; exact (by decide : ¬7933∣19423+1) paid
    exact (block 19423 (by norm_num) d19423 ne (by rw [v19423,pow_one]; decide)).elim

end NineSource

/- The simple prime 7933 receives exactly one copy from a paying seed. -/
namespace NineSeedExact
theorem residue_of_period {w d z e : ℕ} (wp : w.Prime) (hd : Odd d)
    (period : w-1 ∣ 8*d) (ev : e%4=2) (pay : w∣1+z^e) :
    (z : ZMod w)^(2*d) = -1 := by
  let : Fact w.Prime := ⟨wp⟩
  let x : ZMod w := z
  have p : x^e = -1 := NineValuations.cast_minus_one.mp pay
  have xe : x≠0 := by
    intro h
    rw [h,zero_pow (by omega : e≠0)] at p
    exact (neg_ne_zero.mpr one_ne_zero) p.symm
  obtain ⟨j,hj⟩ := period
  have period8 : x^(8*d)=1 := by rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one xe,one_pow]
  let y := x^(2*d)
  have four : y^4=1 := by
    change (x^(2*d))^4=1
    rw [←pow_mul,show (2*d)*4=8*d by omega,period8]
  let t := e/4
  have form : e=2*(2*t+1) := by dsimp [t]; omega
  have oddPay : y^(2*t+1) = -1 := by
    change (x^(2*d))^(2*t+1) = -1
    rw [←pow_mul,show 2*d*(2*t+1)=e*d by rw [form]; ring,pow_mul,p,hd.neg_one_pow]
  have sq : y^2=1 := by
    have h : y^((2*t+1)*2)=1 := by rw [pow_mul,oddPay]; norm_num
    rwa [show (2*t+1)*2=4*t+2 by omega,pow_add,pow_mul,four,one_pow,one_mul] at h
  rwa [pow_succ,pow_mul,sq,one_pow,one_mul] at oddPay

private theorem odd_lift {w x j : ℕ} (wp : w.Prime) (wo : Odd w)
    (paid : w∣1+x) (jo : Odd j) :
    (1+x^j).factorization w=(1+x).factorization w+j.factorization w := by
  let : Fact w.Prime := ⟨wp⟩
  simp only [Nat.factorization_def _ wp]
  simpa only [one_pow] using
    (padicValNat.pow_add_pow (p:=w) (x:=1) (y:=x) wo paid wp.not_dvd_one jo)

private theorem equal_valuations {w z e d L : ℕ} (wp : w.Prime) (wo : Odd w)
    (wd : ¬w∣d) (do' : Odd d) (level : L=2*d) (ev : e%4=2)
    (paid : w∣1+z^e) (base : w∣1+z^L) :
    (1+z^e).factorization w=(1+z^L).factorization w+e.factorization w := by
  let s := e/2
  have es : e=2*s := by dsimp [s]; omega
  have so : Odd s := ⟨e/4,by dsimp [s]; omega⟩
  have s0 := so.pos.ne'
  have v2 : (2:ℕ).factorization w=0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with one|two
    · exact wp.ne_one one
    · rw [two] at wo
      exact (by decide : ¬Odd (2:ℕ)) wo)
  have vs : e.factorization w=s.factorization w := by
    rw [es,Nat.factorization_mul (by decide : (2:ℕ)≠0) s0,Finsupp.add_apply,v2,zero_add]
  have left := odd_lift wp wo paid do'
  have right := odd_lift wp wo base so
  rw [Nat.factorization_eq_zero_of_not_dvd wd,add_zero,←pow_mul] at left
  rw [←pow_mul,show L*s=e*d by rw [level,es]; ring] at right
  exact left.symm.trans (right.trans (by rw [vs]))

/-- A simple 7933 paid by the seed excludes the square congruence and
prevents 7933 from dividing the exponent of the seed. -/
theorem valuation_at_7933 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (zm : z∈n.primeFactors) (simple : n.factorization 7933=1)
    (ev : n.factorization z%4=2) (pay : 7933∣1+z^n.factorization z) :
    (1+z^3966).factorization 7933=1 ∧ ¬7933∣n.factorization z := by
  have prime : Nat.Prime 7933 := by norm_num
  have base : 7933∣1+z^3966 := NineValuations.cast_minus_one.mpr
    (residue_of_period (w:=7933) (d:=1983) prime ⟨991,rfl⟩ ⟨2,rfl⟩ ev pay)
  have id := equal_valuations (z:=z) (e:=n.factorization z) (L:=3966) prime (show Odd 7933 from ⟨3966,rfl⟩)
    (by decide : ¬7933∣1983) (show Odd 1983 from ⟨991,rfl⟩) (by decide) ev pay base
  have shift : (1+z^n.factorization z)∣2*n :=
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn) ▸
      Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) zm
  have vp : 0<(1+z^3966).factorization 7933 :=
    prime.factorization_pos_of_dvd (by omega) base
  have cap : (1+z^n.factorization z).factorization 7933≤1 := by
    by_contra! many
    have square := (prime.pow_dvd_iff_le_factorization (by omega : 1+z^n.factorization z≠0)).mpr
      (show 2≤(1+z^n.factorization z).factorization 7933 by omega)
    have h := (prime.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : (2:ℕ)≠0) hn.2.ne')).mp (square.trans shift)
    rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬7933∣2),simple] at h
    omega
  refine ⟨by omega,?_⟩
  intro div
  have := prime.factorization_pos_of_dvd (by omega : n.factorization z≠0) div
  omega


end NineSeedExact

/- Simple-prime payments for all seven candidates equal to 3 modulo 4. -/
namespace NinePayments
open NineValuations OMA.R_Erdos1052_erdos_1052_R1
private theorem pow_mod_six {R : Type*} [Monoid R] (x : R) (six : x^6=1) (e : ℕ) :
    x^e=x^(e%6) := by
  conv_lhs => rw [← Nat.mod_add_div e 6, pow_add, pow_mul, six, one_pow, mul_one]

private theorem base_shift_seven {w e : ℕ}
    (five : w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17839 ∨ w=22531 ∨ w=16519 ∨ w=21031)
    (pays : w∣1+3967^e) : 7∣1+3967^e := by
  have row : ∃ k r : ℕ, Odd k ∧ ((3967 : ℕ) : ZMod w)^k=(r : ZMod w) ∧ (r : ZMod w)^6=1 ∧
      ∀ i : Fin 6, (r : ZMod w)^i.val=-1 → i.val=3 := by
    rcases five with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨855,2965,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=15391) 14 3967 855 (by decide)
      rw [show mpow 15391 14 3967 855=2965 by decide +kernel] at h
      exact h.symm
    · refine ⟨2603,11274,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=15619) 14 3967 2603 (by decide)
      rw [show mpow 15619 14 3967 2603=11274 by decide +kernel] at h
      exact h.symm
    · refine ⟨8325,1,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=16651) 14 3967 8325 (by decide)
      rw [show mpow 16651 14 3967 8325=1 by decide +kernel] at h
      exact h.symm
    · refine ⟨8919,1,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=17839) 14 3967 8919 (by decide)
      rw [show mpow 17839 14 3967 8919=1 by decide +kernel] at h
      exact h.symm
    · refine ⟨3755,1,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=22531) 14 3967 3755 (by decide)
      rw [show mpow 22531 14 3967 3755=1 by decide +kernel] at h
      exact h.symm
    · refine ⟨2753,1,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=16519) 14 3967 2753 (by decide)
      rw [show mpow 16519 14 3967 2753=1 by decide +kernel] at h
      exact h.symm
    · refine ⟨701,1,by decide,?_,by decide +kernel⟩
      have h := mpow_cast (m:=21031) 14 3967 701 (by decide)
      rw [show mpow 21031 14 3967 701=1 by decide +kernel] at h
      exact h.symm
  obtain ⟨k,r,odd,eq,six,only⟩ := row
  have neg : (r : ZMod w)^e=-1 := by
    rw [←eq,pow_right_comm,cast_minus_one.mp pays,odd.neg_one_pow]
  have rem := only ⟨e%6,Nat.mod_lt _ (by decide)⟩ ((pow_mod_six _ six e).symm.trans neg)
  apply cast_minus_one.mpr
  rw [pow_mod_six ((3967 : ℕ) : ZMod 7) (by decide) e,show e%6=3 from rem]
  decide

private theorem even_no_shift {w x e : ℕ} (pw : w.Prime) (res : w%4=3) (even : Even e) :
    ¬w∣1+x^e := by
  let : Fact w.Prime := ⟨pw⟩
  obtain ⟨k,rfl⟩ := even
  intro h
  have eq := cast_minus_one.mp h
  rw [pow_add] at eq
  exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨(x : ZMod w)^k,eq.symm⟩ res

/-- For the five primes congruent to 3 modulo 4, the entire repeated-prime
power divides the product of simple-prime shifts that supply w. -/
theorem power_from_simple_shifts {n z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (five : w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17839 ∨ w=22531 ∨ w=16519 ∨ w=21031)
    (zlo : 1500000<z) (even2 : Even (n.factorization 2)) (evenz : Even (n.factorization z))
    (s7 : 7∣n) (s223 : 223∣n) :
    w^n.factorization w ∣ ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1), (p+1) := by
  classical
  obtain ⟨pw,w2,wsq⟩ := (supp w).mp (by simp)
  have data : 15292≤w ∧ w%4=3 := by rcases five with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have small (p : ℕ) (pr : p.Prime) (p2 : p≠2) (pd : p∣n) (lo : p<3967) :
      n.factorization p=1 := by
    have pos := pr.factorization_pos_of_dvd hn.2.ne' pd
    by_contra h
    have mem := (supp p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have h7 := small 7 (by norm_num) (by decide) s7 (by decide)
  have h223 := small 223 (by norm_num) (by decide) s223 (by decide)
  have no7 (p : ℕ) (hp : p∈n.primeFactors) (ne : p≠223) : ¬7∣1+p^n.factorization p := by
    apply distinct_source hn (by norm_num) (by decide) h7 ne hp
      (Nat.mem_primeFactors.mpr ⟨by norm_num,s223,hn.2.ne'⟩)
    rw [h223,pow_one]
    decide
  let select (p : ℕ) := n.factorization p=1 ∧ w∣p+1
  have notPay (p : ℕ) (hp : p∈n.primeFactors) (off : ¬select p) : ¬w∣1+p^n.factorization p := by
    intro pays
    by_cases h1 : n.factorization p=1
    · apply off
      exact ⟨h1,by simpa [h1,Nat.add_comm] using pays⟩
    by_cases h2 : p=2
    · subst p
      exact even_no_shift pw data.2 even2 pays
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have mem := (supp p).mpr ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl
    · exact no7 3967 hp (by decide) (base_shift_seven five pays)
    · exact even_no_shift pw data.2 evenz pays
    · have powD := dvd_pow_self p pos.ne'
      have one : p∣1 := (Nat.dvd_add_left powD).mp pays
      exact pw.not_dvd_one one
  let shift := fun p => 1+p^n.factorization p
  have cop : Nat.Coprime (w^n.factorization w) (∏ p ∈ n.primeFactors.filter (fun p => ¬select p), shift p) := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨mem,off⟩ := Finset.mem_filter.mp hp
    exact pw.coprime_iff_not_dvd.mpr (notPay p mem off)
  have div : w^n.factorization w ∣ ∏ p ∈ n.primeFactors, shift p := by
    rw [show (∏ p ∈ n.primeFactors, shift p) = 2*n from prod_eq_two_mul hn]
    exact ((pw.pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl).trans (dvd_mul_left _ _)
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors select shift] at div
  have take := cop.dvd_of_dvd_mul_right div
  convert take using 1
  apply Finset.prod_congr rfl
  intro p h
  obtain ⟨_,hpp⟩ := Finset.mem_filter.mp h
  simp only [shift,hpp.1,pow_one,Nat.add_comm]


end NinePayments


/-- The certified power of two dividing the exponent of each exceptional prime. -/
private def valuationFloor (w : ℕ) : ℕ :=
  if w=15391 ∨ w=15619 then 256 else if w=16651 ∨ w=18121 then 512
  else if w=17029 then 64 else if w=21031 then 16 else 32

private def simplePayment (n w : ℕ) : Prop :=
  w^n.factorization w ∣ ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1), (p+1)

private def soleSupplier (n q p : ℕ) : Prop :=
  ∀ r∈n.primeFactors, q∣1+r^n.factorization r → r=p

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let v := n.factorization;
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card ≤ 4 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (v q) ∧ 7756 ≤ q) →
    (64 ∣ a ∨
      (a % 32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    (a % 32 = 16 → ¬ 3 ∣ a ∧ ¬ 7 ∣ a ∧ ¬ 17 ∣ a) →
    (a % 128 = 64 → ¬ 3 ∣ a ∧ ¬ 13 ∣ a) →
    v 3967 % 2 = 1 → 7 ≤ v 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29} : Finset ℕ), ¬ d ∣ v 3967) →
    64 ∣ a → a % 4096 ≠ 2048 → a % 8192 ≠ 4096 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    v 7933 = 1 → v 8191 = 1 → v 16381 = 1 →
    v 19423 = 1 →
    (∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ a + 1 ∧
      Even (v z0) ∧ 2097153 ≤ z0 ∧
      w ∈ ({15391, 15619, 16519, 16651, 17029, 17839, 18121, 21031, 22531} : Finset ℕ) ∧
      (if w=15391 ∨ w=15619 then 256 else if w=16651 ∨ w=18121 then 512
       else if w=17029 then 64 else if w=21031 then 16 else 32) ∣ v w ∧
      (w%4=3 → w^v w ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p=1 ∧ w∣p+1), (p+1)) ∧
      7933∣1+z0^v z0 ∧ v z0%4=2 ∧
      16384∣a ∧ 4294967296<z0 ∧ (1+z0^3966).factorization 7933=1 ∧ ¬7933∣v z0) →
    a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let v := n.factorization;
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card ≤ 4 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (v q) ∧ 7756 ≤ q) →
    (64 ∣ a ∨
      (a % 32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    (a % 32 = 16 → ¬ 3 ∣ a ∧ ¬ 7 ∣ a ∧ ¬ 17 ∣ a) →
    (a % 128 = 64 → ¬ 3 ∣ a ∧ ¬ 13 ∣ a) →
    v 3967 % 2 = 1 → 7 ≤ v 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29} : Finset ℕ), ¬ d ∣ v 3967) →
    64 ∣ a → a % 4096 ≠ 2048 → a % 8192 ≠ 4096 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    v 7933 = 1 → v 8191 = 1 → v 16381 = 1 →
    v 19423 = 1 →
    (∃ z0 w : ℕ, S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ a + 1 ∧
      Even (v z0) ∧ 2097153 ≤ z0 ∧
      w ∈ ({15391, 15619, 16519, 16651, 17029, 17839, 18121, 21031, 22531} : Finset ℕ) ∧
      (if w=15391 ∨ w=15619 then 256 else if w=16651 ∨ w=18121 then 512
       else if w=17029 then 64 else if w=21031 then 16 else 32) ∣ v w ∧
      (w%4=3 → w^v w ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p=1 ∧ w∣p+1), (p+1)) ∧
      ¬7933∣1+z0^v z0 ∧
      ∃ p∈n.primeFactors, v p=1 ∧ 7933∣p+1 ∧
        (p=63463 ∨ p=1015423 ∨ 35285983≤p) ∧ (∀ r∈n.primeFactors, 7933∣1+r^v r → r=p)) →
    a ≤ A

section
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A,left⟩ ⟨B,right⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hmin hprod h3 h5 h7 h19 h31 h223 h607 h3967 hcard low bad3 afork a16 a128 odd3967 lo3967 excl3967 a64 a4096 a8192 card n7933 n8191 n16381 n19423 e7933 e8191 e16381 e19423 witness
  obtain ⟨z,w,shape,hz3,hseed,ze,hzlo,wm⟩ := witness
  have support : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n := by
    rw [←shape]; exact hS
  have a2 : padicValNat 2 n=n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  by_cases az : padicValNat 2 n=0
  · rw [az]; exact Nat.zero_le _
  have apos := Nat.pos_of_ne_zero az
  have four2 : 4∣n.factorization 2 := a2 ▸ dvd_trans (by decide : 4∣64) a64
  have even2 := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣4) four2)
  have zlo : 1500000<z := by clear * - hzlo; omega
  have table : ∀ x∈({15391,15619,16519,16651,17029,17839,18121,21031,22531} : Finset ℕ),
      let k := if x=15391 ∨ x=15619 then 8 else if x=16651 ∨ x=18121 then 9
               else if x=17029 then 6 else if x=21031 then 4 else 5
      15292≤x ∧ x≤31237 ∧ x%3=1 ∧ (x,k)∈NineValuations.bounds ∧ valuationFloor x=2^k ∧
        4∣valuationFloor x ∧ (x%4=3 → x=15391 ∨ x=15619 ∨ x=16651 ∨ x=17839 ∨ x=22531 ∨ x=16519 ∨ x=21031) := by
    decide +kernel
  obtain ⟨wlo,whi,w3,row,power,fdiv,seven⟩ := table w wm
  have no433 : ¬433∣n := by
    intro d
    have poss := low 433 (by norm_num) d (by decide)
    clear * - poss
    omega
  have values := NineValuations.valuation_exclusions hn support zlo hz3 a64 hseed wlo h3 h5 h7 h19 h223 h607 no433 low
  have floorDiv : valuationFloor w∣n.factorization w := by
    rw [power]; exact NineValuations.valuation_bound row values
  have shifts (h : w%4=3) : simplePayment n w :=
    NinePayments.power_from_simple_shifts hn support (seven h) zlo even2 ze h7 h223
  have odd : Odd (n.factorization 3967) := Nat.odd_iff.mpr odd3967
  by_cases paid : 7933∣1+z^n.factorization z
  · have not4 (d : 4∣n.factorization z) : False := NineSource.no_four d paid
    have ev : n.factorization z%4=2 := by
      have rem2 : n.factorization z%2=0 := Nat.mod_eq_zero_of_dvd ze.two_dvd
      have rem4 : n.factorization z%4≠0 := fun h => not4 (Nat.dvd_of_mod_eq_zero h)
      have classify : ∀ j : Fin 4, j.val%2=0 → j.val≠0 → j.val=2 := by decide
      apply classify ⟨n.factorization z%4,Nat.mod_lt _ (by decide)⟩ _ rem4
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 2∣4)] using rem2
    obtain ⟨high,large⟩ := MixedSevenFermat.seed_bound hn support a2 apos a64 (by clear * - hzlo; omega) w3 wlo whi ze not4 paid h3 h5 h19
    obtain ⟨zp,_,sq⟩ := (support z).mp (by simp)
    have zm := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans sq,hn.2.ne'⟩
    obtain ⟨once,off⟩ := NineSeedExact.valuation_at_7933 hn zm e7933 ev paid
    exact le_trans (left n hn hns S hS hmin hprod h3 h5 h7 h19 h31 h223 h607 h3967 hcard low bad3 afork a16 a128 odd3967 lo3967 excl3967 a64 a4096 a8192 card n7933 n8191 n16381 n19423 e7933 e8191 e16381 e19423 ⟨z,w,shape,hz3,hseed,ze,hzlo,wm,floorDiv,shifts,paid,ev,high,large,once,off⟩) (le_max_left A B)
  · obtain ⟨p,pm,one,ps⟩ := NineSource.simple_source hn support n7933 four2 (dvd_trans fdiv floorDiv) odd paid
    have bad (q : ℕ) (pr : q.Prime) (q2 : q≠2) (q5 : q≠5) (q3 : q%3=2) (qn : q∣n) :
        q∈({3967,z,w} : Finset ℕ) := by
      rw [←shape]; exact (bad3 q pr q2 q5 q3 qn).1
    have lim := NineSource.supplier_range hn support (by clear * - hzlo; omega) (by clear * - wlo; omega) odd low bad
      h19 h223 h607 n19423 e19423 pm one ps
    have only : soleSupplier n 7933 p := by
      intro r rm src
      by_contra ne
      exact NineValuations.distinct_source hn (by norm_num : Nat.Prime 7933) (by decide) e7933 ne rm pm
        (by simpa only [one,pow_one,Nat.add_comm 1] using ps) src
    exact le_trans (right n hn hns S hS hmin hprod h3 h5 h7 h19 h31 h223 h607 h3967 hcard low bad3 afork a16 a128 odd3967 lo3967 excl3967 a64 a4096 a8192 card n7933 n8191 n16381 n19423 e7933 e8191 e16381 e19423 ⟨z,w,shape,hz3,hseed,ze,hzlo,wm,floorDiv,shifts,paid,p,pm,one,ps,lim,only⟩) (le_max_right A B)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
