import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
This file treats the small-prime part in [3440151, 144247125) of the shared odd term.
The divisor-chain enumeration and the elementary stripping lemmas below are
adapted from @Mik-pe’s merged companion proof for the case with 3 not dividing
that term (#199290, proofs/oeis-a340230.R1.H2.R1.H3.R1.H3.R1.H1.lean).
-/
section

namespace A340230

/-- The factorization tree indexed by its exact divisor count. Its prime factors increase. -/
inductive DivisorChain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : DivisorChain lo 1 1
  | step {lo p e t u : ℕ} (prime : p.Prime) (lower : lo ≤ p) (positive : 0 < e)
      (tail : DivisorChain (p+1) t u) :
      DivisorChain lo ((e+1)*t) (p^e*u)

/-- Peeling the entire power of the least prime gives every integer an entry in the tree. -/
theorem divisorChain_of_pos (n lo : ℕ) (hn : n ≠ 0)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : DivisorChain lo n.divisors.card n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      simpa using DivisorChain.one lo
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p^e*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have ht : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [←hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hlt : u < n := by
      rw [←hm]
      have big : 1 < p^e := hp.one_lt.trans_le (Nat.le_self_pow he.ne' p)
      simpa using Nat.mul_lt_mul_of_pos_right big hu
    have htail (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : p+1 ≤ q := by
      have le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hd.trans (Nat.ordCompl_dvd n p))
      have ne : q ≠ p := by rintro rfl; exact hnot hd
      omega
    have c := DivisorChain.step hp (rough p hp hpn) he (ih u hlt (p+1) hu.ne' htail)
    rwa [←ht,hm] at c

/-- A single bound serves arbitrary multiplicative partitions, including 3 times a power of 2. -/
theorem DivisorChain.exponent_bound {lo t n : ℕ} (c : DivisorChain lo t n) :
    ∃ s : ℕ, t ≤ 2^s ∧ lo^s ≤ n := by
  induction c with
  | one => exact ⟨0,by simp,by simp⟩
  | @step lo p e t u hp hlo he tail ih =>
    obtain ⟨s,hd,hs⟩ := ih
    refine ⟨e+s,?_,?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self hd
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hlo _)
        ((Nat.pow_le_pow_left (by omega : lo ≤ p+1) _).trans hs)

/-- To demand h prime factors it suffices that h-1 factors could not supply t divisors. -/
theorem DivisorChain.rough_power {lo t n h : ℕ} (c : DivisorChain lo t n) (positive : 0 < lo)
    (needed : h = 0 ∨ 2^(h-1) < t) : lo^h ≤ n := by
  obtain ⟨s,ht,hn⟩ := c.exponent_bound
  have hle : h ≤ s := by
    rcases needed with h0 | hneed
    · omega
    · by_contra! hbad
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ h-1 by omega)
      omega
  exact (Nat.pow_le_pow_right positive hle).trans hn

/-- A prime divisor of the divisor count forces a prime power in the integer. -/
theorem DivisorChain.forced_power {ℓ lo t n : ℕ} (hℓ : ℓ.Prime) (chain : DivisorChain lo t n)
    (hd : ℓ ∣ t) : ∃ p, p.Prime ∧ p^(ℓ-1) ∣ n := by
  induction chain with
  | one => exact False.elim (hℓ.not_dvd_one hd)
  | @step lo p e t r hp hlo he tail ih =>
    rcases hℓ.dvd_mul.mp hd with h | h
    · have lb := Nat.le_of_dvd (by omega : 0 < e+1) h
      exact ⟨p, hp, dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : ℓ-1 ≤ e)) r⟩
    · obtain ⟨p, hp, hw⟩ := ih h
      exact ⟨p, hp, dvd_mul_of_dvd_right hw _⟩

end A340230

end

/-- Walk an arithmetic progression, stopping as soon as its power exceeds the cap. -/
def scan (visit : ℕ → Bool) (cap exp step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, start =>
    if start^exp ≤ cap then visit start && scan visit cap exp step fuel (start+step) else true

theorem scan_mem (visit : ℕ → Bool) (cap exp step fuel start j : ℕ)
    (hh : scan visit cap exp step fuel start = true) (hj : j < fuel)
    (hu : (start+j*step)^exp ≤ cap) : visit (start+j*step) = true := by
  induction fuel generalizing start j with
  | zero => omega
  | succ fuel ih =>
    have hs : start^exp ≤ cap := (Nat.pow_le_pow_left (Nat.le_add_right _ _) _).trans hu
    simp only [scan, if_pos hs, Bool.and_eq_true] at hh
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have eq : start+(j+1)*step = (start+step)+j*step := by ring
      rw [eq] at hu ⊢
      exact ih _ j hh.2 (by omega) hu


namespace A340230.ExactEnumeration



/-- Possible factors e+1 consumed from the divisor count when peeling p^e. -/
def divisorChoices (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0

theorem mem_divisorChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ divisorChoices (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]

/-- Number of prime factors forced by a divisor count t. -/
def needed (t : ℕ) : ℕ := if t ≤ 1 then 0 else (t-1).log2 + 1

theorem needed_bound (t : ℕ) : needed t=0 ∨ 2^(needed t-1)<t := by
  by_cases h : t ≤ 1
  · simp [needed,h]
  · right
    simp only [needed,if_neg h,Nat.add_sub_cancel]
    have := Nat.log2_self_le (show t-1 ≠ 0 by omega)
    omega

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hlo he tail ih => exact Nat.mul_pos (by omega) ih

private theorem one_tail {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have h := Nat.mul_le_mul_left (e+1) (count_pos tail)
    have : e+1 ≤ (e+1)*t := by simpa using h
    omega

/-- The caller can supply an over-approximation of divisor choices and terminal
prime residue classes. Their completeness is a hypothesis of the soundness theorem. -/
def inspect (bound modulus : ℕ) (primes reject : ℕ → Bool)
    (residues : ℕ → ℕ → List ℕ) (recur : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let rest := t/d
  if rest=1 then
    (residues base e).all fun r =>
      scan (fun p => decide (p<lo) || !primes p || reject (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    scan (fun p => !primes p || recur rest (p+1) (base*p^e))
      (bound/base) (e+needed rest) 1 (bound+1) lo

def verify (bound modulus : ℕ) (primes reject : ℕ → Bool) (choices : ℕ → List ℕ)
    (residues : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t=1) && reject base
  | depth+1, t, lo, base =>
    if t=1 then reject base else (choices t).all fun d =>
      inspect bound modulus primes reject residues
        (verify bound modulus primes reject choices residues depth) t lo base d

theorem verify_sound (bound modulus minPrime : ℕ) (primes reject : ℕ → Bool)
    (choices : ℕ → List ℕ) (residues : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (choice_ok : ∀ d u : ℕ, 2≤d → 0<u → d ∈ choices (d*u))
    (residue_ok : ∀ base p e : ℕ, minPrime≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ residues base e)
    (depth lo t n base : ℕ) (hb : 0<base) (hlo : minPrime≤lo)
    (prime_ok : ∀ p : ℕ, p.Prime → p ∣ n → primes p=true)
    (c : DivisorChain lo t n) (hbound : base*n≤bound) (hallow : allowed (base*n))
    (checked : verify bound modulus primes reject choices residues depth t lo base=true) :
    reject (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [one_tail c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have pok := prime_ok p hp pd
      have qok (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : primes q=true :=
        prime_ok q hq (dvd_mul_of_dvd_right hd _)
      have hpos := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) hpos
        simp only [Nat.mul_one] at h
        omega
      simp only [verify,if_neg hne,List.all_eq_true] at checked
      have choice := checked (e+1) (choice_ok (e+1) t (by omega) hpos)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have pover : p^(needed t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ pover)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := one_tail tail ht
        subst u
        simp only [Nat.mul_one] at hallow hbound ⊢
        simp only [inspect,rest,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have hrow := choice (p%modulus) (residue_ok base p e (hlo.trans hlp) hp he hallow)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have jbound : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have hpbound : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := scan_mem _ _ _ _ _ s j hrow jbound (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,pok] using hh
      · simp only [inspect,rest,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [pok,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          qok tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using hallow) hh
        simpa [Nat.mul_assoc] using next

end A340230.ExactEnumeration

namespace A340230.StripCounts

/-- Divide out a small prime one copy at a time. The fallback makes the
operation exact even on inputs larger than the finite certification range. -/
def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => p.maxPowDvdDiv n
  | k+1, n =>
    if n % p = 0 then
      let er := stripPow p k (n/p)
      (er.1+1, er.2)
    else (0,n)

theorem stripPow_eq (p k n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    stripPow p k n = p.maxPowDvdDiv n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hd : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero hd
      have eq := Nat.mul_div_cancel' d
      have nz : n/p ≠ 0 := fun h => hn (by simpa [h] using eq.symm)
      rw [stripPow,if_pos hd,ih _ nz]
      exact (eq ▸ Nat.maxPowDvdDiv_base_mul hp nz).symm
    · rw [stripPow,if_neg hd,Nat.maxPowDvdDiv_of_not_dvd (fun dv => hd (Nat.mod_eq_zero_of_dvd dv))]


end A340230.StripCounts

namespace FirstBin
open Finset OMA.S_oeis_a340230
open A340230 A340230.ExactEnumeration

private def smallPrimes : List ℕ := [3,5,7,11,13,17,19,23]
private def smallSet : Finset ℕ := smallPrimes.toFinset

/-- The factor containing all prime powers with prime below 29, except two. -/
private def smallPart (n : ℕ) : ℕ := ∏ p ∈ smallSet, p^n.factorization p

private theorem smallPart_list (n : ℕ) : smallPart n =
    (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p^n.factorization p).prod := by
  unfold smallPart smallSet
  exact List.prod_toFinset _ (by decide : smallPrimes.Nodup)

private theorem small_prime {p : ℕ} (h : p ∈ smallSet) : p.Prime := by
  have table : ∀ p ∈ smallPrimes, Nat.Prime p := by decide
  exact table p (List.mem_toFinset.mp h)

private theorem smallPart_pos (n : ℕ) : 0 < smallPart n := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (small_prime hp).pos _

private theorem smallPart_factor (n p : ℕ) : (smallPart n).factorization p =
    if p ∈ smallSet then n.factorization p else 0 := by
  unfold smallPart
  rw [Nat.factorization_prod_apply (fun x hx => pow_ne_zero _ (small_prime hx).ne_zero)]
  by_cases hp : p ∈ smallSet
  · rw [if_pos hp,Finset.sum_eq_single p]
    · rw [(small_prime hp).factorization_pow,Finsupp.single_eq_same]
    · intro a ha hap
      rw [(small_prime ha).factorization_pow,Finsupp.single_eq_of_ne hap.symm]
    · exact fun h => (h hp).elim
  · rw [if_neg hp,Finset.sum_eq_zero]
    intro a ha
    rw [(small_prime ha).factorization_pow,Finsupp.single_eq_of_ne]
    exact fun h => hp (h ▸ ha)

private theorem part_dvd {n : ℕ} (hn : 0 < n) : smallPart n ∣ n := by
  apply (Nat.factorization_le_iff_dvd (smallPart_pos n).ne' hn.ne').mp
  intro p
  rw [smallPart_factor]
  split <;> omega

private theorem part_idempotent (n : ℕ) : smallPart (smallPart n) = smallPart n := by
  apply Nat.eq_of_factorization_eq (smallPart_pos _).ne' (smallPart_pos _).ne'
  intro p
  by_cases hp : p∈smallSet <;> simp [smallPart_factor,hp]

private theorem reconstruct {q : ℕ} (hq : 0 < q) (hodd : q%2=1) (h3 : 3 ∣ q)
    (ht : q.divisors.card=384) :
    let d := smallPart q
    ∃ r : ℕ, 0<r ∧ d*r=q ∧ 3∣d ∧ d.divisors.card*r.divisors.card=384 ∧
      (∀ p : ℕ, p.Prime → p∣r → 29≤p) := by
  intro d
  let r := q/d
  have hdpos : 0<d := smallPart_pos q
  have hdq : d∣q := part_dvd hq
  have hmul : d*r=q := Nat.mul_div_cancel' hdq
  have hr : 0<r := Nat.pos_of_ne_zero (fun h => hq.ne' (by rw [h,mul_zero] at hmul; exact hmul.symm))
  have hfact {p : ℕ} : r.factorization p = q.factorization p-d.factorization p := by
    dsimp [r]
    rw [Nat.factorization_div hdq]
    rfl
  have hsmall {p : ℕ} (hp : p.Prime) (hs : p ∈ smallSet) : ¬ p∣r := by
    intro h
    have hpos := hp.factorization_pos_of_dvd hr.ne' h
    rw [hfact,show d.factorization p=q.factorization p by simp [d,smallPart_factor,hs],Nat.sub_self] at hpos
    omega
  have hc : d.Coprime r := by
    by_contra nh
    obtain ⟨p,hp,hd,hr'⟩ := Nat.Prime.not_coprime_iff_dvd.mp nh
    by_cases h : p∈smallSet
    · exact hsmall hp h hr'
    · have hp0 := hp.factorization_pos_of_dvd hdpos.ne' hd
      simp [d,smallPart_factor,h] at hp0
  have htau : d.divisors.card*r.divisors.card=384 := by
    rw [← hc.card_divisors_mul,hmul,ht]
  refine ⟨r,hr,hmul,?_,htau,?_⟩
  · apply Nat.prime_three.dvd_iff_one_le_factorization hdpos.ne' |>.mpr
    have hh := Nat.prime_three.factorization_pos_of_dvd hq.ne' h3
    simpa [d,smallPart_factor,smallSet,smallPrimes] using (Nat.succ_le_of_lt hh)
  · intro p hp hpr
    by_contra! hlo
    have table : ∀ p : Fin 29, p.val.Prime → p.val=2 ∨ p.val∈smallSet := by decide
    rcases table ⟨p,hlo⟩ hp with he|hs
    · change p=2 at he
      subst p
      have dp : 2∣q := hmul ▸ dvd_mul_of_dvd_right hpr d
      omega
    · exact hsmall hp hs hpr

/-- The compact divisor counter is used only for the small part. -/
private def smallTau (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)

private theorem smallTau_eq {d : ℕ} (hd : d ≠ 0) : smallTau d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [smallTau,Nat.primeFactorsList_count_eq,Nat.primeFactors]

private theorem odd_chain_square {lo t n : ℕ} (c : DivisorChain lo t n) (ho : Odd t) :
    ∃ x : ℕ, x^2=n := by
  induction c with
  | one => exact ⟨1,by decide⟩
  | @step lo p e t u hp hlo he tail ih =>
      obtain ⟨oddE,oddT⟩ := Nat.odd_mul.mp ho
      obtain ⟨k,hk⟩ := oddE
      obtain ⟨s,hs⟩ := ih oddT
      refine ⟨p^k*s,?_⟩
      rw [mul_pow,hs,← pow_mul,show k*2=e by omega]

private def checkPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]

/-- Divisor-count capacity and parity for an integer all of whose prime
factors are at least `lo`. -/
private def prune (lo n t : ℕ) : Bool :=
  decide (n<lo^needed t) || (t%2 == 1 && n.sqrt^2 != n)

private theorem prune_false {lo n t : ℕ} (hlo : 0<lo) (hn : 0<n) (ht : n.divisors.card=t)
    (rough : ∀ p : ℕ, p.Prime → p∣n → lo≤p) : prune lo n t=false := by
  have c := divisorChain_of_pos n lo hn.ne' rough
  have hh := c.rough_power hlo (needed_bound _)
  rw [ht] at hh
  by_cases hodd : Odd t
  · have hodd' : Odd n.divisors.card := ht.symm ▸ hodd
    have sq := (Nat.exists_mul_self' n).mp (odd_chain_square c hodd')
    simp [prune,not_lt.mpr hh,sq]
  · have hm : t%2≠1 := fun e => hodd (Nat.odd_iff.mpr e)
    simp [prune,not_lt.mpr hh,hm]

/-- Product of all primes below 97. The GCD lets us skip primes which
cannot affect the divisor count of the current term. -/
private def stripMask : ℕ := 23768741896345550770650537601358310

private def rejectGcd : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, g, n, t =>
    if t=1 then n != 1 else
    if g=1 then prune 97 n t else
    let p := g.minFac
    prune (min 97 p) n t ||
    let er := StripCounts.stripPow p 48 n
    if t%(er.1+1)=0 then rejectGcd fuel (g/p) er.2 (t/(er.1+1)) else true

private theorem rejectGcd_false {fuel g n t : ℕ} (hg : 0<g) (hn : 0<n) (ht : n.divisors.card=t)
    (available : ∀ p : ℕ, p.Prime → p∣n → p<97 → p∣g) : rejectGcd fuel g n t=false := by
  induction fuel generalizing g n t with
  | zero => rfl
  | succ fuel ih =>
    by_cases ht1 : t=1
    · have eq := (Nat.divisors_card_eq_one_iff n).mp (ht.trans ht1)
      simp [rejectGcd,ht1,eq]
    by_cases hg1 : g=1
    · have rough (p : ℕ) (hp : p.Prime) (hd : p∣n) : 97≤p := by
        by_contra! h
        exact hp.not_dvd_one (hg1 ▸ available p hp hd h)
      simpa [rejectGcd,ht1,hg1] using prune_false (by decide : 0<97) hn ht rough
    let p := g.minFac
    have hp : p.Prime := Nat.minFac_prime hg1
    have rough (q : ℕ) (hq : q.Prime) (hd : q∣n) : min 97 p≤q := by
      by_cases hq97 : q<97
      · exact (min_le_right 97 p).trans (Nat.minFac_le_of_dvd hq.two_le (available q hq hd hq97))
      · exact (min_le_left 97 p).trans (by omega)
    have hp97 : 0 < min 97 p := lt_min (by decide) hp.pos
    let e := padicValNat p n
    let u := n.divMaxPow p
    have hprod : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u∣n := hprod ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn.ne' (by simpa [h] using hprod.symm)
    have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hn.ne'
    have hfactor : (e+1)*u.divisors.card=t := by
      rw [←ht,←hprod,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have hmod : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,hfactor.symm⟩
    have hcard : u.divisors.card=t/(e+1) := by
      rw [←hfactor,Nat.mul_div_cancel_left _ (by omega)]
    have eqg : p*(g/p)=g := Nat.mul_div_cancel' (Nat.minFac_dvd g)
    have gp : 0<g/p := Nat.pos_of_ne_zero (fun h => hg.ne' (by rw [h,mul_zero] at eqg; exact eqg.symm))
    have av (q : ℕ) (hq : q.Prime) (hd : q∣u) (hlo : q<97) : q∣g/p := by
      have qg : q∣p*(g/p) := eqg.symm ▸ available q hq (hd.trans ud) hlo
      rcases hq.dvd_mul.mp qg with hl|hr
      · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hl
        exact (pu (heq ▸ hd)).elim
      · exact hr
    have hstrip := StripCounts.stripPow_eq p 48 n hp.one_lt hn.ne'
    simp only [rejectGcd,if_neg ht1,if_neg hg1,← show p=g.minFac by rfl,
      prune_false hp97 hn ht rough,Bool.false_or,hstrip]
    change (if t%(e+1)=0 then rejectGcd fuel (g/p) u (t/(e+1)) else true)=false
    rw [if_pos hmod]
    exact ih gp (Nat.pos_of_ne_zero un) hcard av

private def rejectCount (n t : ℕ) : Bool :=
  if n=0 then true else rejectGcd 25 (n.gcd stripMask) n t

private theorem rejectCount_false {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) :
    rejectCount n t=false := by
  simp only [rejectCount,if_neg hn]
  apply rejectGcd_false (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)) (Nat.pos_of_ne_zero hn) ht
  intro p hp hd hlo
  have allPrimes : ∀ p : Fin 97, p.val.Prime → p.val∣stripMask := by decide
  exact Nat.dvd_gcd hd (allPrimes ⟨p,hlo⟩ hp)


private def qBound : ℕ := 213536830506

private def smallPrimeMask : ℕ := 629257845491037082732865708

private def smallPrimeBit (g : ℕ) : Bool :=
  if g≤89 then smallPrimeMask.testBit g else false

private theorem smallPrimeBit_prime {g : ℕ} (h : smallPrimeBit g=true) : g.Prime := by
  by_cases hg : g≤89
  · have table : ∀ p : Fin 90, smallPrimeMask.testBit p.val=true → p.val.Prime := by decide
    exact table ⟨g,by omega⟩ (by simpa only [smallPrimeBit,if_pos hg] using h)
  · simp [smallPrimeBit,hg] at h

/-- At most one small odd prime other than three cannot supply 96 divisors
within the range. The GCD test avoids factoring almost all rejected terms. -/
private def sparse96 (n : ℕ) : Bool :=
  let g := n.gcd stripMask
  (g==1) || smallPrimeBit g

private theorem sparse96_false {n : ℕ} (hn : 0<n) (hb : n≤qBound)
    (hodd : n%2=1) (h3 : n%3≠0) (ht : n.divisors.card=96) :
    sparse96 n=false := by
  let g := n.gcd stripMask
  have dividesSmall (p : ℕ) (hp : p.Prime) (hd : p∣n) (hlt : p<97) : p∣g := by
    have table : ∀ p : Fin 97, p.val.Prime → p.val∣stripMask := by decide
    exact Nat.dvd_gcd hd (table ⟨p,hlt⟩ hp)
  by_contra h
  have htFast : sparse96 n=true := Bool.eq_true_of_not_eq_false h
  have hcase : g=1 ∨ smallPrimeBit g=true := by
    simpa [sparse96,g,Bool.or_eq_true] using htFast
  rcases hcase with hg|hgp
  · have rough (p : ℕ) (hp : p.Prime) (hd : p∣n) : 97≤p := by
      by_contra! hlt
      exact hp.not_dvd_one (hg ▸ dividesSmall p hp hd hlt)
    have chain := divisorChain_of_pos n 97 hn.ne' rough
    have lower := chain.rough_power (by decide : 0<97)
      (Or.inr (by rw [ht]; decide) : 7=0 ∨ 2^(7-1)<n.divisors.card)
    exact (by decide : ¬97^7≤qBound) (lower.trans hb)
  · have hp := smallPrimeBit_prime hgp
    have hd : g∣n := Nat.gcd_dvd_left _ _
    have hp5 : 5≤g := by
      by_contra! hlt
      have low : ∀ p : Fin 5, p.val.Prime → p.val=2 ∨ p.val=3 := by decide
      rcases low ⟨g,hlt⟩ hp with h2|hthree
      · change g=2 at h2
        rw [h2] at hd
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      · change g=3 at hthree
        rw [hthree] at hd
        exact h3 (Nat.mod_eq_zero_of_dvd hd)
    let e := n.factorization g
    let r := n/g^e
    have ep : 0<e := hp.factorization_pos_of_dvd hn.ne' hd
    have rp : 0<r := Nat.ordCompl_pos g hn.ne'
    have hmul : g^e*r=n := Nat.ordProj_mul_ordCompl_eq_self n g
    have hgc : ¬g∣r := Nat.not_dvd_ordCompl hp hn.ne'
    have rough (p : ℕ) (hq : p.Prime) (hqr : p∣r) : 97≤p := by
      by_contra! hlt
      have hqn : p∣n := hqr.trans (Nat.ordCompl_dvd n g)
      have hdg := dividesSmall p hq hqn hlt
      have heq : p=g := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdg
      exact hgc (heq ▸ hqr)
    have htprod : (e+1)*r.divisors.card=96 := by
      rw [←ht,←hmul,((Nat.coprime_ordCompl hp hn.ne').pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp [r,e]
    have hdiv : 96%(e+1)=0 := Nat.mod_eq_zero_of_dvd ⟨_,htprod.symm⟩
    have htau : r.divisors.card=96/(e+1) := by
      rw [←htprod,Nat.mul_div_cancel_left _ (by omega)]
    have expLt : e<17 := by
      by_contra! he
      have hlow : 5^17≤g^e :=
        (Nat.pow_le_pow_right (by decide : 0<5) he).trans (Nat.pow_le_pow_left hp5 _)
      have hcap : g^e≤n := hmul ▸ Nat.le_mul_of_pos_right _ rp
      exact (by decide : ¬5^17≤qBound) (hlow.trans (hcap.trans hb))
    have chain := divisorChain_of_pos r 97 rp.ne' rough
    have lower := chain.rough_power (by decide : 0<97) (needed_bound r.divisors.card)
    rw [htau] at lower
    have table : ∀ j : Fin 17, 0<j.val → 96%(j.val+1)=0 →
        qBound < 5^j.val*97^needed (96/(j.val+1)) := by decide +kernel
    have hnum := table ⟨e,expLt⟩ ep hdiv
    have hsmall : 5^e*97^needed (96/(e+1))≤n :=
      hmul ▸ Nat.mul_le_mul (Nat.pow_le_pow_left hp5 _) lower
    exact (not_lt_of_ge (hsmall.trans hb)) hnum

private theorem exceptional_q_2_count : (143754662623 : ℕ).divisors.card=24 := by
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p4463 : Nat.Prime 4463 := by norm_num
  have p20477 : Nat.Prime 20477 := by norm_num
  have cop11 : Nat.Coprime (11^2) (13*(4463*20477)) := by decide
  have cop13 : Nat.Coprime 13 (4463*20477) := by decide
  have cop4463 : Nat.Coprime 4463 20477 := by decide
  rw [show (143754662623 : ℕ) = 11^2*(13*(4463*20477)) by decide,
    cop11.card_divisors_mul, cop13.card_divisors_mul, cop4463.card_divisors_mul,
    Nat.divisors_prime_pow p11]
  have cardP {p : ℕ} (h : p.Prime) : p.divisors.card=2 := by
    simpa using (show (p^1).divisors.card=2 by rw [Nat.divisors_prime_pow h,Finset.card_map,Finset.card_range])
  rw [cardP p13, cardP p4463, cardP p20477,Finset.card_map,Finset.card_range]

/-- Test the most selective shared offsets before testing the endpoints. -/
private def reject (q : ℕ) : Bool :=
  let m := q-6
  (q==143754662625) || sparse96 (q-2) || rejectCount (m+1) 12 ||
    (rejectCount m 6 && rejectCount (q+1) 768) ||
    [5,4,3,2].any fun i => rejectCount (m+i) (2^i*6)

private theorem run_reject_false {m q : ℕ} (hm : 0 < m) (good : Good 7 m)
    (kind : (m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5))
    (hq3 : 3∣q) (hbound : q≤qBound) : reject q=false := by
  have hqgt : 2<q := by rcases kind with ⟨_,_,h⟩|⟨_,_,h⟩ <;> omega
  have hqodd : q%2=1 := by rcases kind with ⟨h,_,eq⟩|⟨h,_,eq⟩ <;> omega
  have hqmod := Nat.mod_eq_zero_of_dvd hq3
  have first : sparse96 (q-2)=false := by
    apply sparse96_false (by omega) ((Nat.sub_le _ _).trans hbound) (by omega) (by omega)
    rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
    · have h := good 4 (by decide)
      simpa [Good,hK,show m+6-2=m+4 by omega] using h
    · have h := good 3 (by decide)
      simpa [Good,hK,show m+5-2=m+3 by omega] using h
  have exceptional : (q==143754662625)=false := by
    apply beq_false_of_ne
    intro eq
    have count96 : (q-2).divisors.card=96 := by
      rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
      · simpa [Good,hK,show m+6-2=m+4 by omega] using (good 4 (by decide))
      · simpa [Good,hK,show m+5-2=m+3 by omega] using (good 3 (by decide))
    rw [eq,show (143754662625 : ℕ)-2=143754662623 by decide,exceptional_q_2_count] at count96
    omega
  rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
  · have hr (i : ℕ) (hi : i<7) : (m+i).divisors.card=2^i*6 := (good i hi).trans (by rw [hK])
    have hfirst : rejectCount (m+1) 12 = false :=
      rejectCount_false (Nat.succ_ne_zero _) (by simpa using hr 1 (by decide))
    simp only [reject,exceptional,first,Nat.add_sub_cancel,hfirst,rejectCount_false hm.ne' hK,
      Bool.false_and,Bool.false_or,List.any_eq_false]
    intro i hi
    have h7 : i<7 := by simp at hi; omega
    simp [rejectCount_false (by omega : m+i≠0) (hr i h7)]
  · have hr (i : ℕ) (hi : i<7) : (m+i).divisors.card=2^i*12 := (good i hi).trans (by rw [hK])
    have he : (m+5+1).divisors.card=768 := by simpa using hr 6 (by decide)
    have hstart : m+5-6+1=m := by omega
    simp only [reject,exceptional,first,hstart,rejectCount_false hm.ne' hK,rejectCount_false (by omega : m+5+1≠0) he,
      Bool.and_false,Bool.false_or,List.any_eq_false]
    intro i hi
    have hb : 1 ≤ i ∧ i < 7 := by simp at hi; omega
    have hh := hr (i-1) (by omega)
    rw [show m+(i-1)=m+5-6+i by omega] at hh
    have hpow : 2^(i-1)*12=2^i*6 := by
      rw [show 12=2*6 by decide, ← mul_assoc,← pow_succ, show i-1+1=i by omega]
    rw [hpow] at hh
    intro ht
    rw [rejectCount_false (by omega : m+5-6+i≠0) hh] at ht
    cases ht

end FirstBin

namespace FirstBin
open A340230 A340230.ExactEnumeration

private def trialPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137}

private def trialProduct : ℕ := 72047817630210000485677936198920432067383702541010310

private def trialBitMask : ℕ := 177116983191074163033564870914354916763820

private theorem trialProduct_eq : trialProduct = ∏ q ∈ trialPrimes, q := by decide

/-- Coprimality with the first primes is a fast necessary test for larger primes. -/
private def primeOK (p : ℕ) : Bool :=
  if p≤137 then trialBitMask.testBit p else p.gcd trialProduct == 1

set_option maxRecDepth 8192 in
private theorem primeOK_true {p : ℕ} (h : p.Prime) : primeOK p=true := by
  by_cases hp : p≤137
  · have table : ∀ q : Fin 138, q.val.Prime → trialBitMask.testBit q.val=true := by decide
    simp [primeOK,hp,table ⟨p,by omega⟩ h]
  · have hn : ¬ p∣trialProduct := by
      rw [trialProduct_eq]
      intro hd
      obtain ⟨q,hq,hdvd⟩ := (Nat.prime_iff.mp h).dvd_finsetProd_iff (fun q => q) |>.mp hd
      have bounds : ∀ q∈trialPrimes, 0<q ∧ q≤137 := by decide
      have hle := Nat.le_of_dvd (bounds q hq).1 hdvd
      have : q≤137 := (bounds q hq).2
      omega
    have hc : p.Coprime trialProduct := h.coprime_iff_not_dvd.mpr hn
    simp [primeOK,hp,Nat.Coprime] at hc ⊢
    exact hc

private def residues (_ _ : ℕ) : List ℕ := [1,7,11,13,17,19,23,29]

private theorem residues_complete (base p e : ℕ) (lower : 29≤p) (hp : p.Prime) :
    p % 30 ∈ residues base e := by
  have units (q : ℕ) (hq : q.Prime) (small : q<29) : p%q≠0 := by
    intro eq
    have div : q∣p := Nat.dvd_of_mod_eq_zero eq
    have same := (Nat.prime_dvd_prime_iff_eq hq hp).mp div
    omega
  have two := units 2 (by decide) (by decide)
  have three := units 3 (by decide) (by decide)
  have five := units 5 (by decide) (by decide)
  have t2 : p % 30 % 2 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 2∣30)]
  have t3 : p % 30 % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 3∣30)]
  have t5 : p % 30 % 5 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 5∣30)]
  have table : ∀ x : Fin 30, x.val%2≠0 → x.val%3≠0 → x.val%5≠0 →
      x.val ∈ ([1,7,11,13,17,19,23,29] : List ℕ) := by decide
  exact table ⟨p%30,Nat.mod_lt _ (by decide)⟩ t2 t3 t5

private def checkState (d t : ℕ) : Bool :=
  verify qBound 30 primeOK reject divisorChoices residues 12 t 29 d

private def verifyStart (d : ℕ) : Bool :=
  if d=0 ∨ d%3≠0 ∨ smallPart d ≠ d then true else
  let t := smallTau d
  if 384%t≠0 then true else checkState d (384/t)

end FirstBin

namespace FirstBin
open Finset A340230 A340230.ExactEnumeration

private theorem smallPart_count (q : ℕ) : (smallPart q).divisors.card =
    (smallPrimes.map fun p => q.factorization p+1).prod := by
  have sub : (smallPart q).primeFactors ⊆ smallSet := by
    intro p hp
    obtain ⟨hp0, hpd, hd0⟩ := Nat.mem_primeFactors.mp hp
    by_contra hn
    have hpos := hp0.factorization_pos_of_dvd hd0 hpd
    rw [smallPart_factor,if_neg hn] at hpos
    omega
  rw [Nat.card_divisors (smallPart_pos q).ne']
  calc
    _ = ∏ p ∈ smallSet, ((smallPart q).factorization p+1) := by
      apply Finset.prod_subset sub
      intro p hp hn
      have hd : ¬ p∣smallPart q := fun h => hn (Nat.mem_primeFactors.mpr ⟨small_prime hp,h,(smallPart_pos q).ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hd,zero_add]
    _ = ∏ p ∈ smallSet, (q.factorization p+1) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [smallPart_factor,hp]
    _ = _ := List.prod_toFinset _ (by decide : smallPrimes.Nodup)

/-- Test admissible exponents without iterating through nonsmooth integers. -/
private def powers (p b cap : ℕ) (visit : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, e => if b*p^e ≤ cap then visit e && powers p b cap visit fuel (e+1) else true

private theorem powers_mem (p b cap : ℕ) (visit : ℕ → Bool) {fuel e x : ℕ} (p2 : 2≤p)
    (hle : e≤x) (hxf : x-e<fuel) (hx : b*p^x≤cap) (hc : powers p b cap visit fuel e=true) :
    visit x=true := by
  induction fuel generalizing e with
  | zero => omega
  | succ fuel ih =>
    have he : b*p^e≤cap := (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) hle)).trans hx
    simp only [powers,if_pos he,Bool.and_eq_true] at hc
    by_cases h : e=x
    · simpa only [h] using hc.1
    · exact ih (by omega) (by omega) hc.2

/-- The state consists of the product of the selected prime powers and its
exact divisor count, which must divide 384. -/
private def verifySmooth (lo hi : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], d, t =>
    if lo≤d ∧ d<hi ∧ d%3=0 then checkState d (384/t) else true
  | p::ps, d, t =>
    powers p d (min qBound (hi-1)) (fun e =>
      let c := t*(e+1)
      if 384%c=0 then verifySmooth lo hi ps (d*p^e) c else true) 40 0

private theorem verifySmooth_sound {lo hi : ℕ} (ps : List ℕ) (E : ℕ → ℕ)
    (primes : ∀ p∈ps, 2≤p) (d t : ℕ) (hd : 0<d)
    (hlo : lo≤d*(ps.map fun p => p^E p).prod)
    (hhi : d*(ps.map fun p => p^E p).prod<hi)
    (hB : d*(ps.map fun p => p^E p).prod≤qBound)
    (h3 : (d*(ps.map fun p => p^E p).prod)%3=0)
    (ht : t*(ps.map fun p => E p+1).prod∣384)
    (checked : verifySmooth lo hi ps d t=true) :
    checkState (d*(ps.map fun p => p^E p).prod) (384/(t*(ps.map fun p => E p+1).prod))=true := by
  induction ps generalizing d t with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one] at hlo hhi h3 ⊢
    simpa only [verifySmooth,if_pos (show lo ≤ d ∧ d < hi ∧ d%3=0 from ⟨hlo,hhi,h3⟩)] using checked
  | cons p ps ih =>
    have h2 := primes p (by simp)
    have tailPrimes : ∀ p∈ps, 2≤p := fun p hp => primes p (by simp [hp])
    have tailPos : 0 < (ps.map fun p => p ^ E p).prod := by
      apply List.prod_pos
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact pow_pos (by have := tailPrimes q hq; omega) _
    simp only [List.map_cons,List.prod_cons,← mul_assoc] at hlo hhi hB h3 ht ⊢
    have hpow : d*p^E p ≤ qBound := (Nat.le_mul_of_pos_right _ tailPos).trans hB
    have hsmall : d*p^E p ≤ hi-1 := by
      have := (Nat.le_mul_of_pos_right (d*p^E p) tailPos).trans_lt hhi
      omega
    have expLt : E p<40 := by
      by_contra! hge
      have hp1 : 0<p := by omega
      have a : 2^40 ≤ p^E p := (Nat.pow_le_pow_left h2 40).trans (Nat.pow_le_pow_right hp1 hge)
      have b : p^E p ≤ d*p^E p := Nat.le_mul_of_pos_left _ hd
      have c : 2^40 ≤ qBound := a.trans (b.trans hpow)
      exact (by decide : ¬ 2^40≤qBound) c
    have st := powers_mem p d (min qBound (hi-1)) _ h2 (Nat.zero_le (E p)) (by omega : E p-0<40)
        (le_min hpow hsmall) checked
    have hdiv : t*(E p+1)∣384 := dvd_trans (dvd_mul_right _ _) ht
    simp only [Nat.mod_eq_zero_of_dvd hdiv,if_true] at st
    exact ih tailPrimes (d*p^E p) (t*(E p+1)) (Nat.mul_pos hd (pow_pos (by omega) _)) hlo hhi hB h3 ht st

end FirstBin

namespace FirstBin
open A340230 A340230.ExactEnumeration

private theorem checked_smooth_q {lo hi q : ℕ} (hq : 0 < q) (hb : q ≤ qBound)
    (hodd : q%2=1) (h3 : 3∣q) (ht : q.divisors.card=384)
    (hlo : lo ≤ smallPart q) (hhi : smallPart q < hi)
    (cert : verifySmooth lo hi smallPrimes 1 1=true) : reject q=true := by
  let d := smallPart q
  obtain ⟨r,hr,hmul,hd3,hprod,hrough⟩ := reconstruct hq hodd h3 ht
  change d*r=q at hmul
  change 3∣d at hd3
  change d.divisors.card*r.divisors.card=384 at hprod
  have hdpos : 0<d := smallPart_pos q
  have hdiv : d.divisors.card ∣ 384 := ⟨_,hprod.symm⟩
  have htpos : 0 < d.divisors.card := by
    by_contra! h
    have hz : d.divisors.card=0 := by omega
    simp [hz] at hprod
  have he : 384/d.divisors.card=r.divisors.card := by
    rw [← hprod,Nat.mul_div_cancel_left _ htpos]
  have eqd : (smallPrimes.map fun p => p^q.factorization p).prod=d := by
    exact (smallPart_list q).symm
  have eqt : (smallPrimes.map fun p => q.factorization p+1).prod=d.divisors.card :=
    (smallPart_count q).symm
  have cert0 := verifySmooth_sound smallPrimes q.factorization (by decide) 1 1 (by decide)
    (by simpa only [one_mul,eqd] using hlo) (by simpa only [one_mul,eqd] using hhi)
    (by simpa only [one_mul,eqd] using (Nat.le_of_dvd hq (part_dvd hq)).trans hb)
    (by simpa only [one_mul,eqd] using Nat.mod_eq_zero_of_dvd hd3)
    (by simpa only [one_mul,eqt] using hdiv) cert
  rw [one_mul,one_mul,eqd,eqt,he] at cert0
  unfold checkState at cert0
  have chain := divisorChain_of_pos r 29 hr.ne' hrough
  have pass := verify_sound qBound 30 29 primeOK reject divisorChoices residues (fun _ => True)
    mem_divisorChoices (by
      intro base p e lower hp _ _
      exact residues_complete base p e lower hp)
    12 29 r.divisors.card r d hdpos le_rfl (fun _ hp _ => primeOK_true hp)
    chain (hmul.symm ▸ hb) trivial cert0
  simpa only [hmul] using pass

end FirstBin

namespace FirstBin

private theorem powers_complete (p b cap : ℕ) (visit : ℕ → Bool) (start fuel : ℕ)
    (ok : ∀ e : ℕ, start ≤ e → e < start+fuel → b*p^e ≤ cap → visit e=true) :
    powers p b cap visit fuel start=true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hc : b*p^start ≤ cap
    · simp only [powers,if_pos hc,Bool.and_eq_true]
      refine ⟨ok start le_rfl (by omega) hc,?_⟩
      apply ih
      intro e hlo hhi he
      exact ok e (by omega) (by omega) he
    · simp [powers,hc]

private def firstVisit (lo hi e : ℕ) : Bool :=
  let c := 1*(e+1)
  if 384%c=0 then verifySmooth lo hi [5,7,11,13,17,19,23] (1*3^e) c else true

private def firstCheck (lo hi e : ℕ) : Bool :=
  if 3^e ≤ min qBound (hi-1) then firstVisit lo hi e else true

private def CheckedExponents (lo hi start stop : ℕ) : Prop :=
  ∀ e : ℕ, start ≤ e → e < stop → firstCheck lo hi e=true

private theorem exponent_block (lo hi start count : ℕ)
    (h : (List.range' start count).all (firstCheck lo hi)=true) :
    CheckedExponents lo hi start (start+count) := by
  intro e hlo hhi
  exact List.all_eq_true.mp h e (List.mem_range'_1.mpr ⟨hlo,hhi⟩)

private theorem join_exponents {lo hi start mid stop : ℕ}
    (left : CheckedExponents lo hi start mid) (right : CheckedExponents lo hi mid stop) :
    CheckedExponents lo hi start stop := by
  intro e hlo hhi
  by_cases hm : e < mid
  · exact left e hlo hm
  · exact right e (by omega) hhi

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem certified (lo hi : ℕ) (all_exponents : CheckedExponents lo hi 0 40) :
    verifySmooth lo hi smallPrimes 1 1=true := by
  change powers 3 1 (min qBound (hi-1)) (firstVisit lo hi) 40 0=true
  apply powers_complete
  intro e hlo hhi hcap
  have h := all_exponents e hlo hhi
  rwa [firstCheck,if_pos (by simpa only [one_mul] using hcap)] at h

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e0_part1 : CheckedExponents 3440151 5014576 0 1 :=
  exponent_block 3440151 5014576 0 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e1_part1 : CheckedExponents 3440151 5014576 1 2 :=
  exponent_block 3440151 5014576 1 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e2_part1 : CheckedExponents 3440151 5014576 2 3 :=
  exponent_block 3440151 5014576 2 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e3_part1 : CheckedExponents 3440151 5014576 3 4 :=
  exponent_block 3440151 5014576 3 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e4_part1 : CheckedExponents 3440151 5014576 4 6 :=
  exponent_block 3440151 5014576 4 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e6_part1 : CheckedExponents 3440151 5014576 6 8 :=
  exponent_block 3440151 5014576 6 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e8_part1 : CheckedExponents 3440151 5014576 8 40 :=
  exponent_block 3440151 5014576 8 32 (by decide +kernel)

private theorem all_exponents_part1 : CheckedExponents 3440151 5014576 0 40 :=
  join_exponents (join_exponents (join_exponents check_e0_part1 check_e1_part1) (join_exponents check_e2_part1 check_e3_part1))
    (join_exponents (join_exponents check_e4_part1 check_e6_part1) check_e8_part1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e0_part2 : CheckedExponents 5014576 8357626 0 1 :=
  exponent_block 5014576 8357626 0 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e1_part2 : CheckedExponents 5014576 8357626 1 2 :=
  exponent_block 5014576 8357626 1 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e2_part2 : CheckedExponents 5014576 8357626 2 3 :=
  exponent_block 5014576 8357626 2 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e3_part2 : CheckedExponents 5014576 8357626 3 4 :=
  exponent_block 5014576 8357626 3 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e4_part2 : CheckedExponents 5014576 8357626 4 6 :=
  exponent_block 5014576 8357626 4 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e6_part2 : CheckedExponents 5014576 8357626 6 8 :=
  exponent_block 5014576 8357626 6 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e8_part2 : CheckedExponents 5014576 8357626 8 40 :=
  exponent_block 5014576 8357626 8 32 (by decide +kernel)

private theorem all_exponents_part2 : CheckedExponents 5014576 8357626 0 40 :=
  join_exponents (join_exponents (join_exponents check_e0_part2 check_e1_part2) (join_exponents check_e2_part2 check_e3_part2))
    (join_exponents (join_exponents check_e4_part2 check_e6_part2) check_e8_part2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e0_part3 : CheckedExponents 8357626 21396376 0 1 :=
  exponent_block 8357626 21396376 0 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e1_part3 : CheckedExponents 8357626 21396376 1 2 :=
  exponent_block 8357626 21396376 1 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e2_part3 : CheckedExponents 8357626 21396376 2 3 :=
  exponent_block 8357626 21396376 2 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e3_part3 : CheckedExponents 8357626 21396376 3 4 :=
  exponent_block 8357626 21396376 3 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e4_part3 : CheckedExponents 8357626 21396376 4 6 :=
  exponent_block 8357626 21396376 4 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e6_part3 : CheckedExponents 8357626 21396376 6 8 :=
  exponent_block 8357626 21396376 6 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e8_part3 : CheckedExponents 8357626 21396376 8 40 :=
  exponent_block 8357626 21396376 8 32 (by decide +kernel)

private theorem all_exponents_part3 : CheckedExponents 8357626 21396376 0 40 :=
  join_exponents (join_exponents (join_exponents check_e0_part3 check_e1_part3) (join_exponents check_e2_part3 check_e3_part3))
    (join_exponents (join_exponents check_e4_part3 check_e6_part3) check_e8_part3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e0_part4 : CheckedExponents 21396376 144247125 0 1 :=
  exponent_block 21396376 144247125 0 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e1_part4 : CheckedExponents 21396376 144247125 1 2 :=
  exponent_block 21396376 144247125 1 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e2_part4 : CheckedExponents 21396376 144247125 2 3 :=
  exponent_block 21396376 144247125 2 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e3_part4 : CheckedExponents 21396376 144247125 3 4 :=
  exponent_block 21396376 144247125 3 1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e4_part4 : CheckedExponents 21396376 144247125 4 6 :=
  exponent_block 21396376 144247125 4 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e6_part4 : CheckedExponents 21396376 144247125 6 8 :=
  exponent_block 21396376 144247125 6 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check_e8_part4 : CheckedExponents 21396376 144247125 8 40 :=
  exponent_block 21396376 144247125 8 32 (by decide +kernel)

private theorem all_exponents_part4 : CheckedExponents 21396376 144247125 0 40 :=
  join_exponents (join_exponents (join_exponents check_e0_part4 check_e1_part4) (join_exponents check_e2_part4 check_e3_part4))
    (join_exponents (join_exponents check_e4_part4 check_e6_part4) check_e8_part4)

end FirstBin

open OMA.S_oeis_a340230 in
theorem OMA.solution :
    OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro q m hm kind h3 hlow hhigh good
  by_contra! hmBound
  have hq : 0 < q := by rcases kind with ⟨_,_,he⟩|⟨_,_,he⟩ <;> omega
  have hb : q ≤ FirstBin.qBound := by unfold FirstBin.qBound; rcases kind with ⟨_,_,he⟩|⟨_,_,he⟩ <;> omega
  have ho : q%2=1 := by rcases kind with ⟨hp,_,he⟩|⟨hp,_,he⟩ <;> omega
  have ht : q.divisors.card=384 := by
    rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
    · have h := good 6 (by decide)
      simpa [hK,Good] using h
    · have h := good 5 (by decide)
      simpa [hK,Good] using h
  have hlo : 3440151 ≤ FirstBin.smallPart q := by rwa [FirstBin.smallPart_list]
  have hhi : FirstBin.smallPart q < 144247125 := by rwa [FirstBin.smallPart_list]
  have sg : FirstBin.reject q=true := by
    by_cases h1 : FirstBin.smallPart q < 5014576
    · exact FirstBin.checked_smooth_q hq hb ho h3 ht hlo h1
        (FirstBin.certified 3440151 5014576 FirstBin.all_exponents_part1)
    by_cases h2 : FirstBin.smallPart q < 8357626
    · exact FirstBin.checked_smooth_q hq hb ho h3 ht (by omega) h2
        (FirstBin.certified 5014576 8357626 FirstBin.all_exponents_part2)
    by_cases h3' : FirstBin.smallPart q < 21396376
    · exact FirstBin.checked_smooth_q hq hb ho h3 ht (by omega) h3'
        (FirstBin.certified 8357626 21396376 FirstBin.all_exponents_part3)
    · exact FirstBin.checked_smooth_q hq hb ho h3 ht (by omega) hhi
        (FirstBin.certified 21396376 144247125 FirstBin.all_exponents_part4)
  have notRejected := FirstBin.run_reject_false hm good kind h3 hb
  simp only [notRejected,Bool.false_eq_true] at sg
