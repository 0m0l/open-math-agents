import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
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
section

namespace A340230.PrimePower

/-- The successive distinct prime powers of an integer with 2^k divisors. -/
inductive Chain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : Chain lo 0 1
  | step {lo p k v u : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hv : 0 < v)
      (tail : Chain (p+1) k u) :
      Chain lo (v+k) (p ^ (2^v-1) * u)

private theorem eq_one_of_card_one {n : ℕ} (hn : n ≠ 0) (h : n.divisors.card = 1) : n = 1 := by
  by_contra hh
  have hs : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisors, hn]
  have bound := Finset.card_le_card hs
  simp [Ne.symm hh, h] at bound

/-- Every integer in the specified divisor-count class is represented. -/
theorem chain_of_tau (k n lo : ℕ) (hn : n ≠ 0) (ht : n.divisors.card = 2^k)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : Chain lo k n := by
  induction k using Nat.strong_induction_on generalizing n lo with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have h1 := eq_one_of_card_one hn (by simpa using ht)
      subst n
      exact .one lo
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at ht
      exact hk (Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using ht.symm : 2^k = 2^0))
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p ^ e * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have htau : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [← hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hd : e+1 ∣ 2^k := ⟨u.divisors.card, ht.symm.trans htau⟩
    obtain ⟨v,hvk,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hvpos : 0 < v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this] at hv
      omega
    have hchild : u.divisors.card = 2^(k-v) := by
      rw [← Nat.pow_div hvk (by decide : 0 < 2), ← ht, htau, hv,
        Nat.mul_div_cancel_left _ (by positivity)]
    have hrough (q : ℕ) (hq : q.Prime) (hqu : q ∣ u) : p+1 ≤ q := by
      have hl : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqu.trans (Nat.ordCompl_dvd n p))
      have hne : q ≠ p := by rintro rfl; exact hnot hqu
      omega
    have tail := ih (k-v) (by omega) u (p+1) hu.ne' hchild hrough
    have chain := Chain.step hp (rough p hp hpn) hvpos tail
    have hk' : v + (k-v) = k := by omega
    have he' : 2^v-1 = e := by omega
    rwa [hk', he', hm] at chain

/-- The exponent sum gives a cheap safe stop in every prime loop. -/
theorem Chain.pow_le {lo k n : ℕ} (c : Chain lo k n) : lo^k ≤ n := by
  induction c with
  | one => simp
  | @step lo p k v u hp hlo hv tail ih =>
    have he : v ≤ 2^v-1 := by have := Nat.lt_two_pow_self (n:=v); omega
    calc
      lo^(v+k) = lo^v * lo^k := by rw [pow_add]
      _ ≤ p^(2^v-1) * (p+1)^k := Nat.mul_le_mul
        ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right hp.pos he))
        (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_left _ ih

theorem Chain.zero {lo n : ℕ} (c : Chain lo 0 n) : n = 1 := by
  generalize hk : 0 = k at c
  cases c with
  | one => rfl
  | step hp hlo hv tail => omega

private theorem odd_power_unit {p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v) :
    p^(2^v-1) ≡ p [MOD 24] := by
  have hh (q : ℕ) (hq : 2 ≤ q) (hq' : q < p) : p % q ≠ 0 := by
    intro h
    have := (Nat.dvd_prime_two_le hp hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have tab : ∀ s : Fin 24, s.val%2 ≠ 0 → s.val%3 ≠ 0 → s.val^2 % 24 = 1 := by decide +kernel
  have a := tab ⟨p%24, Nat.mod_lt p (by decide)⟩
  have h2 : (p%24)%2 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24)]; exact hh 2 (by decide) (by omega)
  have h3 : (p%24)%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]; exact hh 3 (by decide) (by omega)
  have hs : p^2 ≡ 1 [MOD 24] := by
    change p^2 % 24 = 1
    rw [Nat.pow_mod]
    exact a h2 h3
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have hpos : 0 < 2^v := by positivity
  have e : 2^(v+1)-1 = 2*(2^v-1)+1 := by rw [pow_succ]; omega
  rw [e, pow_succ, pow_mul]
  simpa using (hs.pow (2^v-1)).mul (Nat.ModEq.refl p)

/-- With an odd-prime terminal power, the target residue determines its prime residue. -/
theorem terminal_residue {base p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v)
    (hm : (base*p^(2^v-1)) % 24 = 19) : p % 24 = (19*(base%24))%24 := by
  have he := (Nat.ModEq.refl base).mul (odd_power_unit hp hlo hv)
  have h : (base*p)%24 = 19 := Eq.trans (show (base*p)%24 = _ from he.symm) hm
  have tab : ∀ a r : Fin 24, (a.val*r.val)%24 = 19 → r.val = (19*a.val)%24 := by decide +kernel
  apply tab ⟨base%24,Nat.mod_lt _ (by decide)⟩ ⟨p%24,Nat.mod_lt _ (by decide)⟩
  simpa only [← Nat.mul_mod] using h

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

/-- Check one possible contribution v to the binary logarithm of the divisor count. -/
def inspect (bound : ℕ) (primeOK reject : ℕ → Bool) (recur : ℕ → ℕ → ℕ → Bool)
    (k lo base v : ℕ) : Bool :=
  let ex := 2^v-1
  let remaining := k-v
  let cap := bound/base
  if remaining = 0 then
    let strt := (lo/24)*24 + (19*(base%24))%24
    scan (fun p => decide (p < lo) || !primeOK p || reject (base*p^ex)) cap ex 24 (bound+1) strt
  else
    scan (fun p => !primeOK p || recur remaining (p+1) (base*p^ex))
      cap (ex+remaining) 1 (bound+1) lo

/-- The initial depth is k. Each recursive factor consumes at least one unit. -/
def verify (bound : ℕ) (primeOK reject : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, base => reject base
  | depth+1, k, lo, base =>
    if k = 0 then reject base
    else (List.range k).all fun j => inspect bound primeOK reject
      (verify bound primeOK reject depth) k lo base (j+1)

theorem verify_sound (bound : ℕ) (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true) (depth k lo base n : ℕ)
    (hd : k ≤ depth) (hlo : 7 ≤ lo) (hb : 0 < base) (c : Chain lo k n)
    (hbound : base*n ≤ bound) (hmod : (base*n)%24 = 19)
    (checked : verify bound primeOK reject depth k lo base = true) : reject (base*n) = true := by
  induction depth generalizing k lo base n with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simpa [c.zero,verify] using checked
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p k v u hp hlp hv tail =>
      have ht : v+k ≠ 0 := by omega
      simp only [verify,if_neg ht,List.all_eq_true,List.mem_range] at checked
      have jlt : v-1 < v+k := by omega
      have hi := checked (v-1) jlt
      rw [show v-1+1 = v by omega] at hi
      let e := 2^v-1
      have he : 0 < e := by
        change 0 < 2^v-1
        have := Nat.lt_two_pow_self (n:=v)
        omega
      have hlower : p^k ≤ u :=
        (Nat.pow_le_pow_left (by omega : p ≤ p+1) k).trans tail.pow_le
      have hcap : p^(e+k) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add, Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ hlower)).trans hbound
      have pbound : p ≤ bound := (Nat.le_self_pow (by omega : e+k ≠ 0) p).trans
        (hcap.trans (Nat.div_le_self _ _))
      have hrem : v+k-v = k := by omega
      by_cases hk : k=0
      · subst k
        have hu := tail.zero
        subst u
        simp only [Nat.mul_one] at hmod hbound ⊢
        have hr := terminal_residue hp (hlo.trans hlp) hv hmod
        let start := lo/24*24+(19*(base%24))%24
        let j := p/24-lo/24
        have hidx : start+j*24 = p := by
          dsimp [start,j]
          omega
        have hj : j < bound+1 := by dsimp [j]; omega
        simp only [inspect,hrem,ite_true] at hi
        have hh := scan_mem _ _ _ _ _ start j hi hj
          (by simpa only [hidx,Nat.add_zero] using hcap)
        rw [hidx] at hh
        simpa [not_lt.mpr hlp,prime_ok p hp,e] using hh
      · simp only [inspect,hrem,if_neg hk] at hi
        have hidx : lo+(p-lo)*1=p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) hi (by omega)
          (by simpa only [hidx] using hcap)
        rw [hidx] at hh
        simp only [prime_ok p hp,Bool.not_true,Bool.false_or] at hh
        have hnext :=  ih k (p+1) (base*p^e) u (by omega) (by omega) (Nat.mul_pos hb (pow_pos hp.pos _)) tail
          (by simpa only [Nat.mul_assoc] using hbound) (by simpa only [Nat.mul_assoc] using hmod) hh
        simpa only [Nat.mul_assoc] using hnext

/-- Reduce the prime-start branch to one reflected enumeration and a rejection rule. -/
theorem prime_start_bound (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true)
    (checked : verify 213536830506 primeOK reject 7 7 7 1 = true)
    (reject_sound : ∀ m : ℕ, m < 213536830501 → m.Prime → m % 24 = 13 → ((m+1)/2).Prime →
      (m+6).Coprime 30 → (∀ i : ℕ, i < 7 →
        (m+i).divisors.card = 2^i*m.divisors.card) → reject (m+6) = false)
    (m : ℕ) (hp : m.Prime) (hres : m%24=13) (hh : ((m+1)/2).Prime)
    (hc : (m+6).Coprime 30)
    (hrun : ∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*m.divisors.card) :
    213536830501 ≤ m := by
  by_contra! small
  have ht : m.divisors.card = 2 := by simp [hp.divisors, ne_of_lt hp.one_lt]
  have htq : (m+6).divisors.card = 2^7 := by
    simpa [ht] using hrun 6 (by decide)
  have rough (p : ℕ) (hprime : p.Prime) (hd : p ∣ m+6) : 7 ≤ p := by
    by_contra! h
    have hh30 : p ∣ 30 := by
      interval_cases p <;> first | decide | norm_num at hprime
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hd,hh30⟩) hc
  have rep := chain_of_tau 7 (m+6) 7 (by omega) htq rough
  have yes := verify_sound 213536830506 primeOK reject prime_ok 7 7 7 1 (m+6)
    (by decide) (by decide) (by decide) rep (by omega) (by omega) checked
  simp [reject_sound m small hp hres hh hc hrun] at yes

end A340230.PrimePower
end
section

namespace A340230.ExactEnumeration

open PrimePower (scan scan_mem)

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
end
section

namespace A340230

/-- A run of seven divisor counts, starting at `m`. -/
def Run (m : ℕ) : Prop :=
  ∀ i : ℕ, i < 7 → (m + i).divisors.card = 2 ^ i * m.divisors.card

theorem tau_le_two_pow_length {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have hf := ArithmeticFunction.cardFactors_eq_sum_factorization (n := n)
  simp only [ArithmeticFunction.cardFactors_apply, Finsupp.sum, Nat.support_factorization] at hf
  rw [Nat.card_divisors hn, hf]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
      Finset.prod_le_prod' fun _ _ => Nat.lt_two_pow_self
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

def Covers (b mask : ℕ) : Prop :=
  ∀ p : Fin b, p.val.Prime → p.val ∣ mask

instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))

theorem rough_tau {q b mask h : ℕ} (hq : q ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (hg : q.Coprime mask) (hu : q < b ^ (h + 1)) : q.divisors.card ≤ 2 ^ h := by
  have hmin (p : ℕ) (hp : p ∈ q.primeFactorsList) : b ≤ p := by
    by_contra! hh
    have hd := hc ⟨p, hh⟩ (Nat.prime_of_mem_primeFactorsList hp)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hd⟩) hg
  have hprod := q.primeFactorsList.pow_card_le_prod b hmin
  rw [Nat.prod_primeFactorsList hq] at hprod
  have hlength : q.primeFactorsList.length ≤ h := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.pow_le_pow_right hb hh).trans hprod)) hu
  exact (tau_le_two_pow_length hq).trans (Nat.pow_le_pow_right (by decide) hlength)

/-- Counts divisors from the list of prime factors. Used only for small smooth parts. -/
def smallTau (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)

theorem smallTau_eq {d : ℕ} (hd : d ≠ 0) : smallTau d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [smallTau, Nat.primeFactorsList_count_eq, Nat.primeFactors]

/-- A rule selects one offset and bounds the divisor count there. -/
structure Rule where
  offset : ℕ
  smooth : ℕ
  cap : ℕ
  mask : ℕ
  offset_lt : offset < 7
  excludes : ∀ q : ℕ, q ≠ 0 → q.Coprime mask → q < cap →
    (smooth * q).divisors.card < 3 * 2 ^ offset

def mkRule (i d b mask h td : ℕ)
    (hi : i < 7) (hd : d ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (ht : smallTau d = td) (hu : td * 2 ^ h < 3 * 2 ^ i) : Rule where
  offset := i
  smooth := d
  cap := b ^ (h + 1)
  mask := d * mask
  offset_lt := hi
  excludes := by
    intro q hq hg hcap
    obtain ⟨hqd, hqm⟩ := Nat.coprime_mul_iff_right.mp hg
    rw [hqd.symm.card_divisors_mul, ← smallTau_eq hd, ht]
    exact (Nat.mul_le_mul_left td (rough_tau hq hb hc hqm hcap)).trans_lt hu

theorem square_three_divisors {r : ℕ} (hr : 2 ≤ r) : 3 ≤ (r*r).divisors.card := by
  have h1 : 1 < r := by omega
  have hr2 : r < r*r := by nlinarith
  have hn : r*r ≠ 0 := by positivity
  have hs : ({1,r,r*r} : Finset ℕ) ⊆ (r*r).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h <;> subst d <;> simp [Nat.mem_divisors, hn]
  have hz := Finset.card_le_card hs
  simpa [ne_of_lt h1, ne_of_lt hr2, ne_of_lt (h1.trans hr2)] using hz

def Rule.accepts (w : Rule) (r : ℕ) : Bool :=
  let n := r*r + w.offset
  let q := n / w.smooth
  w.smooth * q == n && q < w.cap && q.gcd w.mask == 1

theorem Rule.sound (w : Rule) {r : ℕ} (hr : 2 ≤ r) (hw : w.accepts r = true) :
    ¬Run (r*r) := by
  let q := (r*r + w.offset) / w.smooth
  change (w.smooth*q == r*r+w.offset && q < w.cap && q.gcd w.mask == 1) = true at hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨heq,hcap⟩,hg⟩ := hw
  have hq : q ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at heq
    have : 0 < r*r := by positivity
    omega
  have ht := w.excludes q hq hg hcap
  rw [heq] at ht
  intro hrun
  rw [hrun w.offset w.offset_lt] at ht
  have hs := Nat.mul_le_mul_left (2 ^ w.offset) (square_three_divisors hr)
  omega

/-- The interval is half-open so adjacent checked blocks compose directly. -/
def NoSquares (start stop : ℕ) : Prop :=
  ∀ r : ℕ, start ≤ r → r < stop → ¬Run (r*r)

theorem NoSquares.join {a b c : ℕ} (hl : NoSquares a b) (hr : NoSquares b c) :
    NoSquares a c := by
  intro r ha hc
  by_cases h : r < b
  · exact hl r ha h
  · exact hr r (by omega) hc

structure Cutoff where
  base : ℕ
  mask : ℕ
  pos : 0 < base
  cover : Covers base mask

structure Family where
  offset : ℕ
  smooth : ℕ
  height : ℕ
  count : ℕ
  offset_lt : offset < 7
  smooth_ne : smooth ≠ 0
  count_eq : smallTau smooth = count
  limit : count * 2 ^ height < 3 * 2 ^ offset

def Family.rule (f : Family) (c : Cutoff) : Rule :=
  mkRule f.offset f.smooth c.base c.mask f.height f.count
    f.offset_lt f.smooth_ne c.pos c.cover f.count_eq f.limit

/-- Read a unary index from the low bits. The fuel bounds work even on invalid data. -/
def popChoice : ℕ → ℕ → ℕ × ℕ
  | 0, bits => (0, bits)
  | fuel+1, bits =>
    if bits % 2 = 0 then (0, bits / 2)
    else
      match popChoice fuel (bits/2) with
      | (n, rest) => (n+1, rest)

def pickRule (families : ℕ → ℕ → Family) (cut : ℕ → ℕ → Cutoff)
    (r bits : ℕ) : Rule × ℕ :=
  match popChoice 64 bits with
  | (n, rest) =>
    let f := families (r % 210) n
    let q := (r*r + f.offset) / f.smooth
    (f.rule (cut f.height q), rest)

def checkEncoded (choose : ℕ → ℕ → Rule × ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, r, bits =>
    match choose r bits with
    | (w, rest) => w.accepts r && checkEncoded choose len (r+1) rest

theorem checkEncoded_sound (choose : ℕ → ℕ → Rule × ℕ) (len start bits : ℕ)
    (hstart : 2 ≤ start) (hc : checkEncoded choose len start bits = true) :
    NoSquares start (start + len) := by
  induction len generalizing start bits with
  | zero => intro r h₁ h₂; omega
  | succ len ih =>
    obtain ⟨w,z,hchoose⟩ : ∃ w z, choose start bits = (w,z) := ⟨_,_,rfl⟩
    simp only [checkEncoded, hchoose, Bool.and_eq_true] at hc
    obtain ⟨hw,hrest⟩ := hc
    intro r hlo hhi
    by_cases heq : r = start
    · subst r
      exact w.sound hstart hw
    · exact ih (start+1) z (by omega) hrest r (by omega) (by omega)

end A340230
end
section

namespace A340230.RoughSquareBound

open ExactEnumeration (needed needed_bound)

/-- A factor of three in the divisor count forces a square prime factor, with
room left for all other prime factors required by that divisor count. -/
theorem exists_prime_square {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q)
    (three : 3 ∣ n.divisors.card) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ n ∧ p^2 * r^(needed n.divisors.card - 2) ≤ n := by
  have chain := divisorChain_of_pos n 0 hn (fun _ _ _ => Nat.zero_le _)
  obtain ⟨p, hp, ps⟩ := DivisorChain.forced_power Nat.prime_three chain three
  change p^2 ∣ n at ps
  refine ⟨p, hp, ps, ?_⟩
  obtain ⟨u, hu⟩ := ps
  have un : u ≠ 0 := fun h => hn (by simp [hu,h])
  have ud : u ∣ n := hu ▸ dvd_mul_left u _
  have lower (q : ℕ) (hq : q ∈ u.primeFactorsList) : r ≤ q :=
    rough q (Nat.prime_of_mem_primeFactorsList hq) ((Nat.dvd_of_mem_primeFactorsList hq).trans ud)
  have prod := u.primeFactorsList.pow_card_le_prod r lower
  rw [Nat.prod_primeFactorsList un] at prod
  have len : n.primeFactorsList.length = 2 + u.primeFactorsList.length := by
    change ArithmeticFunction.cardFactors n = 2 + ArithmeticFunction.cardFactors u
    rw [hu, ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hp.ne_zero) un,
      ArithmeticFunction.cardFactors_apply_prime_pow hp]
  have enough : needed n.divisors.card ≤ n.primeFactorsList.length := by
    rcases needed_bound n.divisors.card with zero | low
    · omega
    · by_contra! bad
      have upper := tau_le_two_pow_length hn
      have lowerpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show n.primeFactorsList.length ≤ needed n.divisors.card - 1 by omega)
      omega
  exact (Nat.mul_le_mul_left (p^2)
    ((Nat.pow_le_pow_right hr (show needed n.divisors.card-2 ≤ u.primeFactorsList.length by omega)).trans prod)).trans_eq hu.symm

/-- A squarefree mask covers every candidate for the forced square when the
numerical bound is small. Divisibility of the gcd by the mask remainder then
rules out a factor of three in the divisor count. -/
theorem mask_excludes_three {n r cut mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (covered : ∀ q : ℕ, q.Prime → q ≤ cut → q ∣ mask)
    (small : n < (cut+1)^2 * r^(needed n.divisors.card - 2))
    (hit : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := exists_prime_square hn hr rough three
  have ple : p ≤ cut := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(needed n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : cut+1≤p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (covered p hp ple)
  have p2n : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd p2n ((Nat.dvd_mod_iff p2n).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff p2n).mp (pg.trans hit))

end A340230.RoughSquareBound
end
section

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

/-- At each prime, the divisor-count factor must divide the advertised count. -/
def stripList : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], n, t => some (n,t)
  | p::ps, n, t =>
    let er := stripPow p 48 n
    if t % (er.1+1) = 0 then stripList ps er.2 (t/(er.1+1)) else none

def strip (n t : ℕ) : Option (ℕ × ℕ) := stripList [2,3,5,7] n t

theorem stripList_sound (ps : List ℕ) (n t : ℕ)
    (primes : ∀ p ∈ ps, Nat.Prime p) (hn : n ≠ 0) (ht : n.divisors.card=t) :
    ∃ r t', stripList ps n t = some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      r∣n ∧ ∀ p∈ps, ¬p∣r := by
  induction ps generalizing n t with
  | nil => exact ⟨n,t,rfl,Nat.pos_of_ne_zero hn,ht,dvd_rfl,by simp⟩
  | cons p ps ih =>
    have hp := primes p (by simp)
    let e := padicValNat p n
    let u := n.divMaxPow p
    have hprod : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u∣n := hprod ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn (by simpa [h] using hprod.symm)
    have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hn
    have hfactor : (e+1)*u.divisors.card=t := by
      rw [←ht,←hprod,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have hmod : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,hfactor.symm⟩
    have hcard : u.divisors.card=t/(e+1) := by
      rw [←hfactor,Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨r,t',ok,rpos,rt,ru,exclude⟩ := ih u (t/(e+1)) (fun q h => primes q (by simp [h])) un hcard
    refine ⟨r,t',?_,rpos,rt,ru.trans ud,?_⟩
    · simp only [stripList,stripPow_eq p 48 n hp.one_lt hn]
      change (if t%(e+1)=0 then stripList ps u (t/(e+1)) else none)=_
      rwa [if_pos hmod]
    · intro q hq hd
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact pu (hd.trans ru)
      · exact exclude q hmem hd

/-- An exact initial divisor count always survives peeling, and the remaining
integer has no prime divisor below eleven. -/
theorem strip_sound {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) :
    ∃ r t', strip n t=some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      (∀ p : ℕ, p.Prime → p∣r → 11≤p) := by
  have primes : ∀ p∈([2,3,5,7] : List ℕ), Nat.Prime p := by decide
  obtain ⟨r,t',h,hr,hc,_,excluded⟩ := stripList_sound _ n t primes hn ht
  refine ⟨r,t',h,hr,hc,?_⟩
  intro p hp hd
  by_contra! small
  have cases : ∀ q : Fin 11, q.val.Prime → q.val ∈ ([2,3,5,7] : List ℕ) := by decide
  exact excluded p (cases ⟨p,small⟩ hp) hd

end A340230.StripCounts
end
section



namespace A340230.SmallSquarefreeMasks

/-- Inclusive cutoffs for the six squarefree masks. -/
def cut (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 53
  | 1 => 251
  | 2 => 997
  | 3 => 4093
  | 4 => 16381
  | _ => 65521

/-- Products of all primes up to the corresponding inclusive cutoff. -/
def value (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0x1c443f2f861d29c3a
  | 1 => 0x75876a8b2c6d3039b0cd06a3aab1d037bd5fdf2eab001d7b6d95221389e29429d5b3ca94ca545d023e06
  | 2 => 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
  | 3 => 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
  | 4 => 0x8c8adb36af6569a95372224afa6da5e9f7501a21daf44994283fd93c9928ff0472b37b16bd0f2938b4c7a7074b686bb867da86dc734fd61429733b6502c3789c29a37c433893c067b34c9cebb7cbf10e1d522c8c6743ab6b89b086d703cd88b3ae7627078e12a50f457af020bf21024dc42651e6116efcd649c122ec536dbbaff3289118d8c5a30d4e689a12e829b711ec7571e4702a79d15e52ea9cabe7cb7ad77f016d16db34bb559c53a1a6fe088c18a0d2b252a40f70a1a891f54e9c078d4447cf31b1aec3e49b95db90047e3b6ddd1d5b8f672e72c6cdbca823b35267959a71c0ee8774347c2892d6b4052f05ad3d4f7ccb469f114e4182da9eff9e61a9ebec0cf963430ebdd89296e941a547eda6ef7b814d202d4f5cf61d4d1c0f4b67cb9d13b53148151848762f3b5ca0a067c3e93a5a5b33b3808b19c61e81d571b79deeaa6245ac6fb91299b7b73705cfa16580b4ee9dc6fe1a158b662e6679050a5fb25752872516aff93f840e95d2f1a68b8d499ecef4521d7069b6a2ef0c45fa8f2cfbeaf2beec4a0b0787ea11b529adfdc3828124aac248571edd2f337b6918bfd2bdd3ed24897bcd1970b13ae244d644bdb9a06c7f800cef01aed1393aa63b93477593f54226e80a824104dc5ac72440be06ea0e2bb67fdca846f83410d2ec825f660d813e733c1cc68ea0d0865d4cad4e38c99897f54ed628e6f801624549ec72b171eabf9af5b9b227a2dcc73bfdabbf48147bfaed86fdcceb94a5c8abd392fc04dca04dc799bd5276616c36e3626abfa8ced9a685dc65dd231eab0e57f5a60ee2fc46bb0a3cd2b5ff170de6c80e91854cf8e1a2c79f2395965c33a1e23996d9a91fb8dc5f838f099e8c0327d45f08670c28b9e520b32c15a81dc62a245ded473078720a6a9a595c76a40ab87ca792a09f2c4f564267708bfde96fa7acc97744010619736afd70a44158cbac991ad0364ebb3887d5a72a2b0e3c0fa2df5d4f0249dff1379a482a66899ff8c73cc33d195a2b2916f1941df16cb2d5d57cc4a27646012656b6b5c1e096d919118df5a0adca81b6c08d570da1f8c23a110c4e12765b8b037ee785347452636cbb93ebcf5c650e551a559615b40a791040aeec4a695117dc1c4e2b426e60d1be5494aba0f9bcaeaa1a324891f07b2d23bf64dcacb23d329e2f3c5166ef502d4289284b2f4b13afd7eb97849d26250adaf96e6b850c315bf9a7df0fb8765ccc8a05d198a6e510c47fd515d1b2e98a52cd40b1ea231cd9e34218f3bc3b4c2d8cdcf3ae60c2cbebb8a50d7f41c2fe5f9269ca4b967d38aba99f7972948d3d8bf801af18224dd4d6af8645eea822523ed4e50126e62048cbd4f029ed89a058d0a937e761cb9d9d8633a35f6a87fc85653ddaf880a6a29a4ca100f2891b5162c5c7fd45fef2393997fb9a3c2d3f1d46f599a376a6a3676af79387ef4a6d8cd7d6171785eb8d42291531afcc0942899fdaa9ca8b70fb960c7967fc7537a3cffb2b426e0f3fc9b0eb4694a5ff6365a481c6133c0acb3c20e262cfcd3e0707b0407f5266d09bb2626190c28db2ccffa0254f6a21c16d9efae081bf0d9b9e70a4b78fc226e8f6805db9466ac4fb8747d4eaabbeb1a4dfd9b2f8d8fc4b733807bbd4054fbdff024780a7a1de8b476dd165250286a22d2563f6d786957489807f5200a4e4493f239555bf93ca515d5f183ff08c5c12eda23f9887a655a312bed9d3ad969add6fdb8e34e4bed5d1567b44f45a0057307021aabbef3929cf8996576f0029785dda3718cb7481e897f348fa4efc445de15533c3502104eda177c96da11748422ba332502f7d5dffcb944f53be3623c87e8d6131d8922161220d4af7dcb59236ad663e7a85d6dd49390f7b702233f9be052f7e659d9fae62dc1041744681d2fd4671abb7666b03641cd8367f9c514c58eaefd5410198d89a31773f8b45a710f99008a7c595195b518cec9ff3ee02e91e493069c6e91c8f73ca350e3ef3a4f7f4bc854b370b0c6293ba0c8777e6b4c55afb46c82ef1bf0174bc99b16a8e91fb663f8feb31209ea35a2f3c36ab972ed4e11c4fd3a3a43333a86f4f4bb10576d1f14ff81f4d3d22063e4c4313893f487d404518e04fe771ba18f10597ee160e1a4dc8ad0ea329ab5cfa3d2ba1a06b413c6de8fcdc182b2452e3ac895afef18c62d3e4b4d2c134500515990def467cf31d6a47d86e22dd9aed7a6ab778618cf70a9673e159442002933d0cfb0d77b8105a7a24ac83db9cfc5dc2826bd7c4c22395180c289d65badb31a6d690ade53bae43de95b6ed9302e7cc0382d145dbdc764d3beadb48a31b9040f5a53629bad66ec5b116f3277c95f667ccc8ac8b49373cdffdec8256d62fa392f39cd863aa39582f9ef082054f8b7115c5fa772f4322e371b1d82c4f086ed1b1d879c56762bf361cbfb2cf30fcad2f6a1b3825011d7019cd3e238706f50e5fe77103c5e7175e5d99736e26cf63bf7e29740d9089ef78c90cb60f882fb9a1e417a16de56f3a5d2395e83bd658708a4d0299814070a2961bbade9138a1fc4936f74adad188dc24cb28e57e6009149987301bd4bb49b9ceeb633891e93a17a8b185f454ac197c38cb12429c5a38d2280fae3bf39d80353247d94046a1fcb64873843d7a57dcdac1caae98ba0c5123dac69c942792b73b85472822680a51aaeac2b9542ef0a51f5e93c8ec4a0e967f32c8a0c5e350446b127ce528d6538f567a689d6cb8a14a528c21af79ccc0aa0b7606dfb768f46ddfe5f9581b578b4a26ea15008e633175ae2bfb98ace643a9d60064b808949861482b147a3adc400fb3acbe59d65314e8b0391f747c70a3d220cb046ce4ca60c41f4e9f0a63d5bea3181ef83cbab20b74f1a7cfe7dce0e57f2e930a53c2599cf10686711aa29c59cfb8dcf3c2bfbc7c2809a6e5ca277902bcc1d1defff69875199411e42e808e8cb3563791022962ae7dc0ba55f7d9a025b1fb6f4833129c2356ac954edb3b8b161b514b79af81a4867e2ae25c7fff1bae251b41c1386f1506e9902c30e938b7578444726f20998c01dcdf64c4d61bb4046a51522e82a283298da25f010f36b162750ea6ff241c8bc4fd49dc8aefe21f556cd4c8e20c57ba044135e4e2599c2aea0306161962f07eb1fec12819940c4cddb6b4a56cf891c75198f94a2392d2cd04edb49280c32a25ff21b70401f93bed118e9107b7acdf4a3e51d78cb5deb321d14aaef369232b4c92b917c1a39f1a31b8d6abe215bb793cfdb2dd5c696290b6dde0332cf5fcdf5a28570481329c77fa35047393544d290dc16ed5f6132aaef70b4e6035b7966aa0456897ca756d421c9776d08ed3b296fcf98b711aa4790ec9ce5d412217386f09cb27819ba4f45864b0857d3c0bbd4e022a65ccff7d0777a619a082375f1d243b831d13c433f6ffff4448728ecc81b0951e9d966edc4dd6bb0c546dba09258b3558cc25147ae8270ed39a365845174afe674acb687be74f28478ce1a956f34f0acc02a43be894f98287b782fe5e3a0203cd9b9523b9a29cffbbd9c5317543cba6333543f9315765b78f3f9c4914d46795b2d6bf9e523d70cc4036fef44d7cd82668b8b2b3bf1a93eeb7d866745f95767fe38f14e8fdcaad7657cfbf40718e6946f2384b8b3fb89f02cc5247e4604dc01a0694366605af6f493ef83d1841590908a3168c8a359732f4e8c3ca7dbc07344a234f93888c13781516853bc26859bde283e7ba8a0bdab01a8f75329a6fb43331a26cb127c54db43d22dfad4e0c5a2872e625e8ceefe4069422964194a4e11c339763abb1718f4571682ff140624686978f61b4620dac0ce274069bd2d8d05cd88fa455166cf4183ca988f8bbb1f76fc45e296d95ab4184ee17df540ec720f8e6d95cdacfadeddd1a8a284a2a5a3498332839f9058da07f9a481c1a920398b06d76ce432d760af696a4a1b07b70dca2e31cad5a3ffd83ab5b6db2766927617df5c8ffb90f6e145256e85e76a3f62d06e2c862f9678084a6afbd061519f77267a7367abc67c3392aca512497e68a307844faf07879902f95e10984c64aa741561742aa4620d99676380a1f5dc7a0386af6a2bdc767b8085762da40a334c35e4ecfb78b7d931159ddae4462e44d293f2
  | _ => 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2

end A340230.SmallSquarefreeMasks

/-! Squarefree masks for the bounded divisor-chain search. A periodic binary word
marks all proper multiples of each eligible divisor. The word is proved correct for
the entire search interval. Numerical checks multiply disjoint slices of this word
in a balanced tree and identify each of the six constants with its primorial. -/


namespace A340230.SmallSquarefreeMasks.PeriodicBits

/-- A finite periodic mask, evaluated by a single geometric quotient. -/
def repeatBits (d k : ℕ) : ℕ := (2 ^ (d * k) - 1) / (2 ^ d - 1)

private def bitSum (d k : ℕ) : ℕ := ∑ i ∈ Finset.range k, 2 ^ (d * i)

private theorem bitSum_succ (d k : ℕ) :
    bitSum d (k + 1) = bitSum d k + 2 ^ (d * k) := by
  simp [bitSum, Finset.sum_range_succ]

private theorem bitSum_lt {d : ℕ} (hd : 0 < d) (k : ℕ) :
    bitSum d k < 2 ^ (d * k) := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    have hexp : d * k + 1 ≤ d * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [bitSum_succ]
    calc
      bitSum d k + 2 ^ (d * k) < 2 ^ (d * k) + 2 ^ (d * k) := by omega
      _ = 2 ^ (d * k + 1) := by rw [pow_succ, Nat.mul_two]
      _ ≤ 2 ^ (d * (k + 1)) := Nat.pow_le_pow_right (by decide) hexp

/-- The fast quotient is exactly the sum of separated one-bits. -/
theorem repeatBits_eq_sum {d : ℕ} (hd : 0 < d) (k : ℕ) :
    repeatBits d k = ∑ i ∈ Finset.range k, 2 ^ (d * i) := by
  have hpow : 2 ≤ 2 ^ d := by
    have h := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
    omega
  simpa only [repeatBits, ← pow_mul] using (Nat.geomSum_eq (m := 2 ^ d) hpow k).symm

private theorem bitSum_testBit {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (bitSum d k).testBit n = true ↔ ∃ j < k, d * j = n := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    rw [bitSum_succ, ← Nat.or_two_pow_eq_add_of_lt (bitSum_lt hd k), Nat.testBit_or]
    simp only [Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, he⟩ | he)
      · exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · exact ⟨k, Nat.lt_succ_self k, he⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j < k
      · exact Or.inl ⟨j, h, he⟩
      · have heq : j = k := by omega
        exact Or.inr (heq ▸ he)

/-- Bit n of the finite periodic mask is set exactly at the first k multiples
of d, including zero. No assertion is made for the degenerate period d=0. -/
theorem testBit_repeatBits {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (repeatBits d k).testBit n = true ↔ n < k * d ∧ d ∣ n := by
  rw [repeatBits_eq_sum hd]
  change (bitSum d k).testBit n = true ↔ _
  rw [bitSum_testBit hd]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hj hd, ⟨j, rfl⟩⟩
  · rintro ⟨hn, ⟨j, rfl⟩⟩
    refine ⟨j, (Nat.mul_lt_mul_left hd).mp ?_, rfl⟩
    simpa [Nat.mul_comm] using hn

end A340230.SmallSquarefreeMasks.PeriodicBits

namespace A340230.SmallSquarefreeMasks

/-- The inclusive primorial after adjoining one more possible prime. -/
private theorem primorial_step (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  classical
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [*, mul_comm]

/-- Product of the next n integers whose corresponding bitmap bit is zero. -/
def intervalProduct : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, a, flags =>
    (if flags.testBit 0 then 1 else a+1) * intervalProduct k (a+1) (flags >>> 1)

theorem intervalProduct_correct (n a flags : ℕ)
    (h : ∀ j < n, flags.testBit j = false ↔ (a + (j + 1)).Prime) :
    primorial (a+n) = primorial a * intervalProduct n a flags := by
  induction n generalizing a flags with
  | zero => simp [intervalProduct]
  | succ k ih =>
    have hs (j : ℕ) (hj : j < k) :
        (flags >>> 1).testBit j = false ↔ (a+1+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using h (1+j) (by omega)
    have h0 := h 0 (by omega)
    simp only [Nat.zero_add] at h0
    rw [show a+(k+1)=a+1+k by omega, ih (a+1) (flags >>> 1) hs, primorial_step a, intervalProduct]
    cases hb : flags.testBit 0 <;> simp_all [mul_assoc]

end A340230.SmallSquarefreeMasks

namespace A340230.SmallSquarefreeMasks

/-- Setting every second and later multiple of d leaves the divisor itself unmarked. -/
def multiples (d : ℕ) : ℕ :=
  A340230.SmallSquarefreeMasks.PeriodicBits.repeatBits d (65521 / d + 1) <<< (2*d)

private theorem multiples_spec {d n : ℕ} (hd : 0 < d) (hn : n ≤ 65521) :
    (multiples d).testBit n = true ↔ 2*d ≤ n ∧ d ∣ n := by
  rw [multiples, Nat.testBit_shiftLeft]
  by_cases hdn : 2*d ≤ n
  · simp only [hdn, decide_true, Bool.true_and, true_and]
    rw [A340230.SmallSquarefreeMasks.PeriodicBits.testBit_repeatBits hd]
    have lower : 65521 < (65521 / d + 1)*d := by simpa only [Nat.mul_comm d] using Nat.lt_mul_div_succ 65521 hd
    have hdiv : d ∣ 2*d := by simp
    simpa only [show n-2*d < (65521/d+1)*d by omega, true_and] using
      (Nat.dvd_sub_iff_left hdn hdiv)
  · simp [hdn]

/-- The wheel visits all primes as well as some harmless composite divisors. -/
def qualified (d : ℕ) : Bool := (2 ≤ d) && (d == 2 || d % 2 != 0) &&
    (d == 3 || d % 3 != 0) && (d == 5 || d % 5 != 0) && (d == 7 || d % 7 != 0)

private theorem qualified_two_le {d : ℕ} (h : qualified d = true) : 2 ≤ d := by
  simp only [qualified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

private theorem qualified_prime {d : ℕ} (hd : d.Prime) : qualified d = true := by
  have keep (q : ℕ) (hq : 2 ≤ q) : (d == q || d % q != 0) = true := by
    by_cases h : d % q = 0
    · rcases (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero h) with hq' | rfl
      · omega
      · simp
    · simp [h]
  simp only [qualified, hd.two_le, decide_true, keep 2 (by decide), keep 3 (by decide),
    keep 5 (by decide), keep 7 (by decide), Bool.and_self]

/-- The bitmap begins with the two nonprimes 0 and 1. -/
def flags : ℕ → ℕ
  | 0 => 3
  | k+1 => if qualified (k+1) then flags k ||| multiples (k+1) else flags k

private theorem flags_spec {n : ℕ} (hn : n ≤ 65521) (k : ℕ) :
    (flags k).testBit n = true ↔ n < 2 ∨
        ∃ d : ℕ, qualified d = true ∧ d ≤ k ∧ 2*d ≤ n ∧ d ∣ n := by
  induction k with
  | zero =>
    have tiny : (3:ℕ).testBit n = true ↔ n < 2 := by
      change ((2:ℕ)^2-1).testBit n = true ↔ _
      rw [Nat.testBit_two_pow_sub_one]
      simp
    simpa [flags,qualified] using tiny
  | succ k ih =>
    rw [flags]
    by_cases p : qualified (k+1) = true
    · simp only [p, if_true, Nat.testBit_or, Bool.or_eq_true, ih, multiples_spec (by have := qualified_two_le p; omega : 0 < k+1) hn]
      constructor
      · rintro ((h|⟨d,hd,hdk,hs,hv⟩)|⟨hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
        · exact Or.inr ⟨k+1,p,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_eq_of_le hdk with h|rfl
          · exact Or.inl (Or.inr ⟨d,hd,by omega,hs,hv⟩)
          · exact Or.inr ⟨hs,hv⟩
    · rw [if_neg p, ih]
      constructor
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · have hne : d ≠ k+1 := by rintro rfl; exact p hd
          exact Or.inr ⟨d,hd,by omega,hs,hv⟩

theorem flags_prime {n : ℕ} (hn : n ≤ 65521) :
    (flags 255).testBit n = false ↔ n.Prime := by
  rw [Bool.eq_false_iff]
  change (¬ (flags 255).testBit n = true) ↔ _
  rw [flags_spec hn]
  constructor
  · intro h
    by_contra nh
    have hn2 : 2 ≤ n := by by_contra! small; exact h (Or.inl small)
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd := hp.two_le
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) nh
    have bound : n.minFac ≤ 255 := by
      by_contra! hx
      have := Nat.pow_le_pow_left (by omega : 256 ≤ n.minFac) 2
      omega
    exact h (Or.inr ⟨n.minFac,qualified_prime hp,bound,(Nat.mul_le_mul_right _ hd).trans
      (by simpa [pow_two] using hsq),Nat.minFac_dvd _⟩)
  · rintro hp (h|⟨d,hd,_,hs,hv⟩)
    · have := hp.two_le; omega
    · exact (Nat.prime_def_lt'.mp hp).2 d (qualified_two_le hd) (by have := qualified_two_le hd; omega) hv

end A340230.SmallSquarefreeMasks

namespace A340230.SmallSquarefreeMasks

/-- Split the bitmap before multiplying so both the extracted words and the product
    tree stay bounded by the size of their own interval. -/
def balancedProduct : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, n, bits => intervalProduct n a bits
  | h+1, a, n, bits =>
    let k := n / 2
    balancedProduct h a k (bits % 2^k) *
      balancedProduct h (a+k) (n-k) (bits >>> k)

theorem balancedProduct_correct (h a n bits : ℕ)
    (good : ∀ j < n, bits.testBit j = false ↔ (a+(j+1)).Prime) :
    primorial (a+n) = primorial a * balancedProduct h a n bits := by
  induction h generalizing a n bits with
  | zero => exact intervalProduct_correct n a bits good
  | succ h ih =>
    let k := n / 2
    have hk : k ≤ n := Nat.div_le_self _ _
    have left (j : ℕ) (hj : j < k) :
        (bits % 2^k).testBit j = false ↔ (a+(j+1)).Prime := by
      simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using good j (by omega)
    have right (j : ℕ) (hj : j < n-k) :
        (bits >>> k).testBit j = false ↔ (a+k+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.add_assoc] using good (k+j) (by omega)
    rw [show a+n = a+k+(n-k) by omega, ih (a+k) (n-k) _ right, ih a k _ left]
    exact Nat.mul_assoc _ _ _

/-- Evaluate a checked slice of a given global nonprime bitmap. -/
def piece (bits depth start len : ℕ) : ℕ :=
  balancedProduct depth start len ((bits >>> (start+1)) % 2^len)

theorem primorial_piece (bits depth start len : ℕ)
    (hb : ∀ n ≤ 65521, bits.testBit n = false ↔ n.Prime)
    (hr : start+len ≤ 65521) :
    primorial (start+len) = primorial start * piece bits depth start len := by
  apply balancedProduct_correct
  intro j hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [hj, decide_true, Bool.true_and]
  have := hb (start+1+j) (by omega)
  simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this

end A340230.SmallSquarefreeMasks


namespace A340230.SmallSquarefreeMasks


private def window (a len : ℕ) := piece (flags 255) 9 a len

private theorem window_correct (a len : ℕ) (hr : a + len ≤ 65521) :
    primorial (a + len) = primorial a * window a len :=
  primorial_piece _ _ _ _ (fun _ hn => flags_prime hn) hr

private theorem advance (a len x y : ℕ) (hr : a + len ≤ 65521)
    (prior : primorial a = x) (step : x * window a len = y) :
    primorial (a + len) = y := by
  rw [window_correct a len hr, prior, step]

private theorem tier0 : primorial 53 = value 0 :=
  advance 0 53 1 (value 0) (by decide) primorial_zero (by decide +kernel)

private theorem tier1 : primorial 251 = value 1 :=
  advance 53 198 (value 0) (value 1) (by decide) tier0 (by decide +kernel)

private theorem tier2 : primorial 997 = value 2 :=
  advance 251 746 (value 1) (value 2) (by decide) tier1 (by decide +kernel)

private theorem tier3 : primorial 4093 = value 3 :=
  advance 997 3096 (value 2) (value 3) (by decide) tier2 (by decide +kernel)

private theorem tier4 : primorial 16381 = value 4 :=
  advance 4093 12288 (value 3) (value 4) (by decide) tier3 (by decide +kernel)

private theorem tier5 : primorial 65521 = value 5 :=
  advance 16381 49140 (value 4) (value 5) (by decide) tier4 (by decide +kernel)


theorem value_eq_primorial (i : Fin 6) : value i = primorial (cut i) := by
  fin_cases i
  · exact tier0.symm
  · exact tier1.symm
  · exact tier2.symm
  · exact tier3.symm
  · exact tier4.symm
  · exact tier5.symm

theorem value_squarefree (i : Fin 6) : Squarefree (value i) := by
  rw [value_eq_primorial]
  exact squarefree_primorial _

theorem prime_dvd (i : Fin 6) {p : ℕ} (hp : p.Prime) (h : p ≤ cut i) :
    p ∣ value i := by
  rw [value_eq_primorial]
  exact hp.dvd_primorial_iff.mpr h

end A340230.SmallSquarefreeMasks
end
section

namespace A340230.SquarefulExceptions

/-- Starting value, initial divisor count, failing offset, and a factor that
contains complete prime powers of that neighbor. -/
private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := []

def knownBad (m K : ℕ) : Bool := witnesses.any (fun w => w.1 == m && w.2.1 == K)

private def valid (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let j := w.2.2.1
  let d := w.2.2.2
  let n := w.1+j
  let u := n/d
  let t := smallTau d
  let target := 2^j*w.2.1
  decide (j<7 ∧ d≠0 ∧ d*u=n ∧ d.gcd u=1 ∧
    ((u=1 ∧ t≠target) ∨ (1<u ∧ (target%t≠0 ∨ target<2*t))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : witnesses.all valid = true := by decide +kernel

private theorem two_le_tau {u : ℕ} (h : 1<u) : 2 ≤ u.divisors.card := by
  have subs : ({1,u} : Finset ℕ) ⊆ u.divisors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz|hz <;> rw [hz] <;> apply Nat.mem_divisors.mpr
    · exact ⟨one_dvd _,by omega⟩
    · exact ⟨dvd_rfl,by omega⟩
  have c := Finset.card_le_card subs
  simpa [ne_of_lt h] using c

theorem knownBad_sound (m K : ℕ) (hk : knownBad m K = true) :
    ¬ (∀ i : ℕ, i<7 → (m+i).divisors.card=2^i*K) := by
  intro run
  obtain ⟨⟨a,k,j,d⟩,mem,h⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  let u := (a+j)/d
  have hv := List.all_eq_true.mp checked (a,k,j,d) mem
  change decide (j<7 ∧ d≠0 ∧ d*u=a+j ∧ d.gcd u=1 ∧
    ((u=1 ∧ smallTau d≠2^j*k) ∨ (1<u ∧ (2^j*k%smallTau d≠0 ∨ 2^j*k<2*smallTau d)))) = true at hv
  obtain ⟨hj,hd,hm,co,bad⟩ := of_decide_eq_true hv
  have cop : d.Coprime u := co
  rw [smallTau_eq hd] at bad
  have val : d.divisors.card*u.divisors.card=2^j*k :=
    (cop.card_divisors_mul.symm.trans (congrArg (fun x : ℕ => x.divisors.card) hm)).trans (run j hj)
  rcases bad with ⟨hu,wrong⟩|⟨hu,rem|below⟩
  · exact wrong (by simpa [hu] using val)
  · exact rem (Nat.mod_eq_zero_of_dvd ⟨_,val.symm⟩)
  · have greater := Nat.mul_le_mul_left d.divisors.card (two_le_tau hu)
    rw [val] at greater
    omega

end A340230.SquarefulExceptions
end
section

namespace A340230.ReducedCheck
open ExactEnumeration

/-- The largest selected cutoff is 65,521. -/
def rows : List (ℕ×ℕ) := [0,1,2,3,4,5].map fun i : Fin 6 => (SmallSquarefreeMasks.cut i, SmallSquarefreeMasks.value i)

private def Valid (z : ℕ×ℕ) := Squarefree z.2 ∧ ∀ p, Nat.Prime p → p≤z.1 → p∣z.2

private theorem rows_valid (z : ℕ×ℕ) (h : z∈rows) : Valid z := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨SmallSquarefreeMasks.value_squarefree i, fun _ hp h => SmallSquarefreeMasks.prime_dvd i hp h⟩

/-- Once the size inequality holds, exactly one gcd tests all squares up to the cutoff. -/
def testMask (n weight : ℕ) : List (ℕ×ℕ) → Bool
  | [] => false
  | (c,p)::rest => if n < (c+1)^2 * weight then
      let a := p%n
      a % (n.gcd ((a*a)%n)) == 0
    else testMask n weight rest

private theorem testMask_false {n : ℕ} (hn : n≠0)
    (hr : ∀ p : ℕ, p.Prime → p∣n → 11≤p) (h3 : 3∣n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    testMask n (11^(needed n.divisors.card-2)) xs=false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [testMask]
    split
    · rename_i hsmall
      have hrow := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n)∣p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact RoughSquareBound.mask_excludes_three hn (by decide : 0<11) hr hrow.1 hrow.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])

def term (n t : ℕ) : Bool := match StripCounts.strip n t with
  | none => true
  | some (u,v) => if v==1 then u != 1 else
      decide (u<11^needed v) || ((v%3 == 0) && testMask u (11^(needed v-2)) rows)

theorem term_false {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) : term n t=false := by
  obtain ⟨u,v,hs,hu,hv,rough⟩ := StripCounts.strip_sound hn ht
  simp only [term,hs]
  by_cases one : v=1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := divisorChain_of_pos u 11 (by omega) rough
    have low := c.rough_power (by decide : 0<11) (needed_bound _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3∣u.divisors.card
    · rw [←hv,testMask_false (by omega) rough div rows rows_valid,Bool.and_false]
    · have hmod : v%3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [hmod]

def runOffsets (m K : ℕ) (is : List ℕ) : Bool := is.any fun i => term (m+i) (2^i*K)

private theorem offsets_false {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i<7) : runOffsets m K is=false := by
  simp only [runOffsets,List.any_eq_false]
  intro i hmem yes
  simp [term_false (by omega : m+i≠0) (h i (hi i hmem))] at yes

private theorem except_false {m K : ℕ} (h : ∀ i<7, (m+i).divisors.card=2^i*K) :
    SquarefulExceptions.knownBad m K=false := by
  by_contra! hn
  exact SquarefulExceptions.knownBad_sound m K (by simpa using hn) h

def alone (m K skip : ℕ) : Bool := runOffsets m K ([6,5,4,3,2,1,0].filter (·!=skip)) ||
  SquarefulExceptions.knownBad m K

def paired (l K : ℕ) : Bool := runOffsets l K [5,4,3,2,1] ||
  ((term l K || SquarefulExceptions.knownBad l K) &&
    (term (l+7) (128*K) || SquarefulExceptions.knownBad (l+1) (2*K)))

theorem alone_false {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K) (skip : ℕ) : alone m K skip=false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i<7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [alone,offsets_false hm h _ hi,except_false h]

theorem paired_left_false {l K : ℕ} (hl : 0<l) (h : ∀ i<7, (l+i).divisors.card=2^i*K) : paired l K=false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i<7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card=K := by simpa using h 0 (by decide)
  simp [paired,offsets_false hl h _ hi,term_false (by omega : l≠0) start,except_false h]

theorem paired_right_false {l K : ℕ} (h : ∀ i<7, (l+1+i).divisors.card=2^i*(2*K)) : paired l K=false := by
  have common : runOffsets l K [5,4,3,2,1]=false := by
    simp only [runOffsets,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have hi1 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K)=2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ=i by omega]
    rw [show l+1+(i-1)=l+i by omega,power] at eq
    simp [term_false (by omega : l+i≠0) eq] at yes
  have last : (l+7).divisors.card=128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [paired,common,term_false (by omega : l+7≠0) last,except_false h]

end A340230.ReducedCheck
end
section

namespace A340230.SquarefulTrees

inductive Family where
  | left | right | paired | half
  deriving DecidableEq

def bound (f : Family) : ℕ := if f=.half then 106768415253 else 213536830506

def divisorCount (f : Family) (K : ℕ) : ℕ := match f with
  | .left | .paired => 64*K
  | .right | .half => 32*K

def lower (f : Family) : ℕ := if f=.half then 5 else 3

def allowed (f : Family) (q : ℕ) : Bool := if f=.half then q%4 == 1 else true

end A340230.SquarefulTrees
end
section

namespace A340230.PrimePower

theorem scan_mono (f g : ℕ → Bool) (hfg : ∀ p, f p=true → g p=true)
    (cap exp step fuel start : ℕ) (h : scan f cap exp step fuel start=true) :
    scan g cap exp step fuel start=true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : start^exp ≤ cap
    · simp only [scan,if_pos hs,Bool.and_eq_true] at h ⊢
      exact ⟨hfg start h.1,ih _ h.2⟩
    · simp [scan,hs]

private theorem inspect_mono (bound : ℕ) (primeOK reject : ℕ → Bool)
    (f g : ℕ → ℕ → ℕ → Bool) (hfg : ∀ k l b, f k l b=true → g k l b=true)
    (k lo base v : ℕ) (h : inspect bound primeOK reject f k lo base v = true) :
    inspect bound primeOK reject g k lo base v = true := by
  by_cases hz : k-v=0
  · simpa only [inspect,if_pos hz] using h
  · simp only [inspect,if_neg hz] at h ⊢
    apply scan_mono _ _ _ _ _ _ _ _ h
    intro p hp
    simp only [Bool.or_eq_true] at hp ⊢
    exact hp.imp_right (hfg _ _ _)

def checkedTree (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, lo, base => known 0 k lo base || reject base
  | depth+1, k, lo, base =>
    known (depth+1) k lo base ||
      (if k=0 then reject base else (List.range k).all fun j =>
        inspect bound primeOK reject (checkedTree bound primeOK reject known depth) k lo base (j+1))

theorem checkedTree_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d k l b, known d k l b=true → verify bound primeOK reject d k l b=true)
    (depth k lo base : ℕ) (h : checkedTree bound primeOK reject known depth k lo base=true) :
    verify bound primeOK reject depth k lo base=true := by
  induction depth generalizing k lo base with
  | zero =>
    simp only [checkedTree,Bool.or_eq_true] at h
    exact h.elim (hk _ _ _ _) id
  | succ depth ih =>
    simp only [checkedTree,Bool.or_eq_true] at h
    rcases h with h | h
    · exact hk _ _ _ _ h
    by_cases hz : k=0
    · simpa only [verify,if_pos hz] using (show reject base=true by simpa [hz] using h)
    · simp only [verify,if_neg hz,List.all_eq_true] at h ⊢
      intro j hj
      exact inspect_mono _ _ _ _ _ ih _ _ _ _ (h j hj)

/-- One packed row represents a depth, remaining weight, prime lower bound and product. -/
def rowCheck (bound : ℕ) (primeOK reject : ℕ → Bool) (row : ℕ) : Bool :=
  verify bound primeOK reject (row%8) (row/8%8) (row/64%32768) (row/2097152)

def RowSpan (ok : ℕ → Bool) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → ok i=true

/-- Store an arithmetic interval and its proof as an ordinary checked data declaration. -/
structure RowCertificate (ok : ℕ → Bool) (first last : ℕ) : Type where
  checked : RowSpan ok first last

theorem RowSpan.join {ok : ℕ → Bool} {a b c : ℕ} (l : RowSpan ok a b) (r : RowSpan ok b c) :
    RowSpan ok a c := by
  intro i hlo hhi
  by_cases h : i < b
  · exact l i hlo h
  · exact r i (by omega) hhi

def rowBlock (ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, start => ok start && rowBlock ok n (start+1)

theorem rowBlock_sound (ok : ℕ → Bool) (len start : ℕ) (hh : rowBlock ok len start=true) :
    RowSpan ok start (start+len) := by
  induction len generalizing start with
  | zero => intro i h1 h2; omega
  | succ len ih =>
    simp only [rowBlock,Bool.and_eq_true] at hh
    intro i hlo hhi
    by_cases hi : i=start
    · simpa [hi] using hh.1
    · exact ih _ hh.2 i (by omega) (by omega)

def recognizedBy (rowAt indexOf : ℕ → ℕ) (size depth k lo base : ℕ) : Bool :=
  let i := indexOf base
  let row := rowAt i
  decide (i<size) && row%8 == depth && row/8%8 == k &&
    row/64%32768 == lo && row/2097152 == base

theorem recognizedBy_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (rowAt indexOf : ℕ → ℕ)
    (size : ℕ) (hRows : RowSpan (fun i => rowCheck bound primeOK reject (rowAt i)) 0 size)
    (d k l b : ℕ) (hit : recognizedBy rowAt indexOf size d k l b=true) :
    verify bound primeOK reject d k l b=true := by
  simp only [recognizedBy,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨hi,hd⟩,hk⟩,hl⟩,hb⟩ := hit
  have h := hRows (indexOf b) (by omega) hi
  simpa only [rowCheck,hd,hk,hl,hb] using h

end A340230.PrimePower
end
section

namespace A340230.PrimeFilter

/-- Modular binary exponentiation. The fuel counts exponent bits. -/
def powLoop (modulus : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % modulus
  | fuel+1, acc, a, e =>
    if e=0 then acc % modulus else
      powLoop modulus fuel (if e%2=1 then (acc*a)%modulus else acc)
        ((a*a)%modulus) (e/2)

theorem powLoop_eq (n fuel acc a e : ℕ) (limit : e < 2^fuel) :
    powLoop n fuel acc a e = (acc*a^e)%n := by
  induction fuel generalizing acc a e with
  | zero =>
    have he : e = 0 := by simpa using limit
    simp [powLoop,he]
  | succ fuel ih =>
    by_cases hz : e=0
    · simp [powLoop,hz]
    rw [powLoop,if_neg hz]
    have hl : e/2 < 2^fuel := by rw [pow_succ] at limit; omega
    rw [ih _ _ _ hl]
    have hsq : ((a*a)%n)^(e/2) ≡ (a*a)^(e/2) [MOD n] := (Nat.mod_modEq _ _).pow _
    by_cases he : e%2=1
    · rw [if_pos he]
      have hmod := (Nat.mod_modEq (acc*a) n).mul hsq
      have eq : (acc*a)*(a*a)^(e/2) = acc*a^e := by
        calc
          _ = acc*(a^(2*(e/2))*a) := by rw [pow_mul,pow_two]; ring
          _ = _ := by rw [←pow_succ, show 2*(e/2)+1=e by omega]
      rw [eq] at hmod
      exact hmod
    · rw [if_neg he]
      have hmod := (Nat.ModEq.refl acc).mul hsq
      have eq : acc*(a*a)^(e/2) = acc*a^e := by
        rw [←pow_two, ←pow_mul, show 2*(e/2)=e by omega]
      rw [eq] at hmod
      exact hmod

/-- A one-sided Fermat test. Its rejection proves compositeness. -/
def fermatTwo (n : ℕ) : Bool := powLoop n 38 1 2 (n-1) == 1

theorem fermatTwo_prime {p : ℕ} (hp : p.Prime) (h₂ : 2 < p) (hhi : p ≤ 2^38) :
    fermatTwo p = true := by
  have hf : ¬p ∣ 2 := fun h => (not_le_of_gt h₂) (Nat.le_of_dvd (by decide) h)
  have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hf).symm
  rw [Nat.totient_prime hp] at h
  change (2^(p-1))%p = 1%p at h
  rw [Nat.mod_eq_of_lt hp.one_lt] at h
  simp [fermatTwo, powLoop_eq p 38 1 2 (p-1) (by omega),h]


/-- Product of the primes through 997. The sole mathematical fact used about
the stored integer is its verified divisibility into 997 factorial. -/
def smallMask : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

set_option maxRecDepth 4096 in
private theorem smallMask_dvd : smallMask ∣ (997 : ℕ).factorial := by decide +kernel

/-- The trial mask covers the small divisors needed for the factor enumeration.
For a large input, the test may pass composites. This is safe for enumeration. -/
def trialMask : ℕ := 0x924cba6ae99dfa084537facc54948df0c23da044d8cabe0edd75bc6

def possiblePrime (p : ℕ) : Bool :=
  if p ≤ 167 then (0x8820a00a08800228a20208828828208a20a08a28ac).testBit p
  else p.gcd trialMask == 1

private theorem trialMask_dvd : trialMask ∣ (167 : ℕ).factorial := by decide +kernel
private theorem possiblePrime_small : ∀ n : Fin 168,
    n.val.Prime → possiblePrime n.val = true := by decide +kernel

theorem possiblePrime_prime (p : ℕ) (hp : p.Prime) : possiblePrime p = true := by
  by_cases h : p ≤ 167
  · exact possiblePrime_small ⟨p,by omega⟩ hp
  · have hno : ¬p ∣ trialMask := fun d => h (hp.dvd_factorial.mp (d.trans trialMask_dvd))
    simp [possiblePrime,h,hp.coprime_iff_not_dvd.mpr hno]

def viable (m : ℕ) : Bool :=
  let half := (m+1)/2
  (m%48 == 37 || m%768 == 637) &&
  (m%9 == 1 || m%9 == 4 || m%81 == 25 || m%81 == 52) &&
  (decide (m ≤ 1994) || (m*half).gcd smallMask == 1) &&
  fermatTwo m && fermatTwo half

theorem viable_of {m : ℕ} (hm : m.Prime) (hh : ((m+1)/2).Prime) (hu : m ≤ 2^38)
    (h₂ : m%48=37 ∨ m%768=637)
    (h₃ : m%9=1 ∨ m%9=4 ∨ m%81=25 ∨ m%81=52) : viable m = true := by
  have bound : (m+1)/2 ≤ 2^38 := by omega
  have hc : m ≤ 1994 ∨ (m*((m+1)/2)).gcd smallMask=1 := by
    by_cases h : m ≤ 1994
    · exact Or.inl h
    · have cop (p : ℕ) (hp : p.Prime) (big : 997<p) : p.Coprime smallMask :=
        hp.coprime_iff_not_dvd.mpr fun d =>
          (not_le_of_gt big) (hp.dvd_factorial.mp (d.trans smallMask_dvd))
      exact Or.inr (Nat.coprime_mul_iff_left.mpr
        ⟨cop m hm (by omega), cop _ hh (by omega)⟩)
  simp only [viable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨h₂,by tauto⟩,hc⟩,fermatTwo_prime hm (by omega) hu⟩,
    fermatTwo_prime hh (by omega) bound⟩

end A340230.PrimeFilter
end
section


namespace A340230.PrimeGaps

open PrimePower

private def word0 : Array ℕ := #[0x1001083105001083001001083001001083001001000042, 0x105001001083105001083105001083001001083001083105, 0x83105187001083105001083001083105001001083001083, 0x108310518720928b30d001083001001083001001083001, 0x105001083105001001083105187209001001083105001083, 0x1083105187209001001083105001083105001083001083, 0x108310518720928b00108310518720928b001001083001, 0x83105001083105187209001001083105001083001001083, 0x187209001001083001083105001001083105001083105001, 0x30d00108300100108300108310518720928b30d001083105, 0x8300100108310518720900108310500108310518720928b, 0x1083001083105001083105001083105187001083105001, 0x105187209001083105187001083001083105187001083105, 0x83105001083001083105001001083105187209001001083, 0x108310518720928b001083001001083001083105187001, 0x28b001083105001083001083105187001083001083105187, 0x10500108310518720928b30d38f411001001083105187209, 0x83105001001083105001083105001083105187209001083, 0x1083105001001083105001083105001083105187209001, 0x8310518720900108310518720928b001001083001083105, 0x8310518720928b001001083105001083105001083001001, 0x187001083105187209001083105187001083105001083001, 0x105001083105001083105187001083105187209001083105, 0x420c4146001083001083105001083105187001083001083]

private def word (i : ℕ) : ℕ :=
  (word0)[i%24]?.getD 0

def gap (n : ℕ) : ℕ := if n<768 then (word (n/32) >>> (6*(n%32)))%64 else 0

private def linked (n : ℕ) : Bool := gap n == 0 || (!PrimeFilter.possiblePrime n && gap n == gap (n+1)+1)

set_option maxRecDepth 4096 in
private def cert0 : RowCertificate linked 0 128 :=
  ⟨rowBlock_sound linked 128 0 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert128 : RowCertificate linked 128 256 :=
  ⟨rowBlock_sound linked 128 128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert256 : RowCertificate linked 256 384 :=
  ⟨rowBlock_sound linked 128 256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert384 : RowCertificate linked 384 512 :=
  ⟨rowBlock_sound linked 128 384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert512 : RowCertificate linked 512 640 :=
  ⟨rowBlock_sound linked 128 512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert640 : RowCertificate linked 640 768 :=
  ⟨rowBlock_sound linked 128 640 (by decide +kernel)⟩

private theorem table : RowSpan linked 0 768 :=
  (RowSpan.join (RowSpan.join cert0.checked (RowSpan.join cert128.checked cert256.checked)) (RowSpan.join cert384.checked (RowSpan.join cert512.checked cert640.checked)))

private theorem gap_step {n : ℕ} (h : 0<gap n) : PrimeFilter.possiblePrime n=false ∧ gap n=gap (n+1)+1 := by
  have low : n<768 := by by_contra! hx; simp [gap,not_lt.mpr hx] at h
  have hl := table n (by omega) low
  simpa [linked,Nat.ne_of_gt h] using hl

theorem reach {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤p) : n+gap n≤p := by
  induction h : p-n generalizing n with
  | zero =>
    have he : n=p := by omega
    subst n
    by_cases hz : gap p=0
    · simp [hz]
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).1
      simp [PrimeFilter.possiblePrime_prime p hp] at hc
  | succ d ih =>
    by_cases hz : gap n=0
    · simpa [hz] using hn
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).2
      have next := ih (n+1) (by omega) (by omega)
      omega

end A340230.PrimeGaps
end
section

namespace A340230.PrimeGapsMod4

open PrimePower

def okMod4 (r n : ℕ) : Bool := n % 4 == r && PrimeFilter.possiblePrime n

private def w1p0 : Array ℕ := #[0xc1c001040c2050c1c409142c001040c001040c2050c1c001040c205, 0x142c001040c2050c1c001040c2050c1c409142c001040c001040c205, 0x40c2050c1c001040c2050c1c409142c60d1c3c001040c2050c1c409, 0x142c60d1c3c811244ca152c5c001040c001040c2050c1c001040c001, 0x1c3c001040c2050c1c001040c2050c1c409142c001040c2050c1c409, 0x40c2050c1c409142c001040c2050c1c001040c2050c1c409142c60d, 0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7c001040c001, 0x40c2050c1c409142c60d1c3c001040c2050c1c001040c001040c205, 0xc1c409142c001040c001040c2050c1c001040c2050c1c409142c001, 0x244c001040c001040c2050c1c409142c60d1c3c811244c001040c205, 0x40c001040c2050c1c409142c001040c2050c1c409142c60d1c3c811, 0xc1c409142c60d1c3c001040c2050c1c409142c60d1c3c811244c001, 0xc1c409142c001040c2050c1c001040c001040c2050c1c001040c205, 0x40c2050c1c409142c60d1c3c001040c2050c1c409142c001040c205, 0x3c7d021448d2254c9d42954ad62d5cbc001040c001040c2050c1c001, 0x142c001040c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d, 0x1c3c001040c2050c1c409142c60d1c3c811244c001040c2050c1c409, 0x40c2050c1c001040c2050c1c409142c001040c2050c1c409142c60d, 0xc1c409142c001040c2050c1c001040c2050c1c409142c60d1c3c001, 0x40c2050c1c409142c60d1c3c811244ca152c5c001040c001040c205, 0x40c2050c1c409142c001040c2050c1c001040c2050c1c409142c001, 0xc1c001040c2050c1c409142c60d1c3c811244ca152c5c001040c001, 0x2c5c001040c2050c1c409142c60d1c3c811244ca152c5c001040c205, 0x40c2050c1c001040c001040c2050c1c409142c60d1c3c811244ca15]

private def w1p1 : Array ℕ := #[0x142c001040c2050c1c409142c60d1c3c811244ca152c5c001040c001, 0x2c5c001040c2050c1c001040c2050c1c409142c001040c2050c1c409, 0x1c3c811244c001040c001040c2050c1c409142c60d1c3c811244ca15, 0x448d2254c9d42954ad62d5cbc001040c001040c2050c1c409142c60d, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021, 0x244ca152c5c001040c2050c1c409142c001040c001040c2050c1c001, 0xc1c409142c60d1c3c811244c001040c2050c1c409142c60d1c3c811, 0x142c001040c2050c1c001040c001040c2050c1c409142c001040c205, 0xc1c409142c001040c2050c1c409142c60d1c3c001040c2050c1c409, 0xc1c409142c60d1c3c811244ca152c5c001040c2050c1c001040c205, 0x142c001040c2050c1c001040c2050c1c409142c001040c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5c001040c2050c1c409, 0x142c001040c2050c1c409142c60d1c3c811244ca152c5cc19346c001, 0x40c001040c2050c1c409142c001040c2050c1c001040c2050c1c409, 0x40c2050c1c409142c001040c2050c1c001040c2050c1c409142c001, 0x142c001040c2050c1c409142c60d1c3c811244ca152c5cc19346c001, 0x142c60d1c3c811244c001040c001040c2050c1c001040c2050c1c409, 0x244ca152c5cc19346ce1d3c7d021448d2254c9c001040c2050c1c409, 0xc1c001040c2050c1c409142c001040c2050c1c409142c60d1c3c811, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346c001040c205, 0x1c3c811244c001040c001040c2050c1c409142c60d1c3c811244c001, 0x142c60d1c3c811244ca152c5cc19346c001040c2050c1c409142c60d, 0x5cbd83164cda356cdc001040c001040c2050c1c001040c2050c1c409, 0x1c3c811244ca152c5cc19346ce1d3c7d021448d2254c9d42954ad62d]

private def w1p2 : Array ℕ := #[0x3c7d021448d2254c9d42954ac001040c001040c2050c1c409142c60d, 0x40c001040c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d, 0xc1c409142c60d1c3c001040c2050c1c001040c001040c2050c1c001, 0xc1c409142c001040c2050c1c409142c60d1c3c811244c001040c205, 0x40c001040c2050c1c409142c60d1c3c811244ca152c5c001040c205, 0xc1c409142c001040c2050c1c409142c001040c2050c1c409142c001, 0x244ca152c5c001040c2050c1c409142c001040c2050c1c001040c205, 0x142c001040c2050c1c409142c001040c2050c1c409142c60d1c3c811, 0x4c9d42954ad62d5cbd83164cda356cddc3974ec001040c2050c1c409, 0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021448d225, 0x40c2050c1c409142c001040c001040c2050c1c409142c001040c205, 0x1c3c811244c001040c2050c1c409142c001040c2050c1c409142c001, 0x2c5c001040c2050c1c409142c60d1c3c001040c2050c1c409142c60d, 0x142c60d1c3c811244c001040c2050c1c409142c60d1c3c811244ca15, 0x40c2050c1c409142c60d1c3c811244c001040c001040c2050c1c409, 0xc1c409142c60d1c3c811244ca152c5c001040c2050c1c409142c001, 0x40c2050c1c409142c001040c2050c1c409142c60d1c3c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5c001040c2050c1c001, 0x142c001040c001040c2050c1c001040c2050c1c409142c60d1c3c001, 0x4c9d42954ad62d5cbd83164cc001040c2050c1c001040c2050c1c409, 0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021448d225, 0x3c7c001040c2050c1c409142c60d1c3c001040c2050c1c001040c205, 0x40c001040c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d, 0xc1c409142c001040c001040c2050c1c409142c001040c2050c1c001]

private def w1p3 : Array ℕ := #[0xc1c001040c2050c1c409142c60d1c3c811244ca152c5c001040c205, 0x142c60d1c3c811244c001040c2050c1c409142c60d1c3c001040c205, 0x244ca152c5c001040c001040c2050c1c001040c001040c2050c1c409, 0xc1c409142c60d1c3c811244c001040c2050c1c409142c60d1c3c811, 0x142c60d1c3c811244ca152c5cc19346ce1d3c7c001040c001040c205, 0x346ce1d3c7d021448d2254c9d42954ac001040c001040c2050c1c409, 0x2c5cc19346c001040c2050c1c409142c60d1c3c811244ca152c5cc19, 0x448c001040c2050c1c001040c2050c1c409142c60d1c3c811244ca15, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021, 0x142c001040c001040c2050c1c001040c2050c1c409142c60d1c3c001, 0x40c2050c1c409142c60d1c3c811244ca152c5c001040c2050c1c409, 0x40c2050c1c409142c001040c2050c1c409142c60d1c3c811244c001, 0x142c60d1c3c001040c2050c1c409142c60d1c3c811244c001040c001, 0x40c001040c2050c1c001040c2050c1c409142c001040c2050c1c409, 0xc1c409142c001040c2050c1c409142c60d1c3c811244ca152c5c001, 0x244ca152c5cc19346ce1d3c7c001040c001040c2050c1c001040c205, 0x142c60d1c3c811244c001040c001040c2050c1c409142c60d1c3c811, 0x244ca152c5cc19346ce1d3c7d021448c001040c001040c2050c1c409, 0xc1c001040c2050c1c409142c001040c2050c1c409142c60d1c3c811, 0x142c60d1c3c811244ca152c5cc19346ce1d3c7d021448c001040c205, 0x346ce1d3c7c001040c2050c1c409142c001040c001040c2050c1c409, 0x3c7d021448c001040c2050c1c409142c60d1c3c811244ca152c5cc19, 0x40c001040c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d, 0x244ca152c5cc19346c001040c2050c1c409142c001040c2050c1c001]

private def w1p4 : Array ℕ := #[0xc1c409142c60d1c3c811244c001040c2050c1c409142c60d1c3c811, 0x40c2050c1c409142c60d1c3c001040c2050c1c409142c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7c001, 0x142c60d1c3c811244ca152c5cc19346c001040c2050c1c409142c001, 0x2c5c001040c2050c1c001040c001040c2050c1c001040c2050c1c409, 0x4c9d42954ac001040c001040c2050c1c409142c60d1c3c811244ca15, 0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021448d225, 0x40c2050c1c409142c60d1c3c001040c2050c1c409142c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7c001, 0x2c5c001040c2050c1c409142c60d1c3c001040c2050c1c409142c001, 0x142c60d1c3c811244c001040c2050c1c409142c60d1c3c811244ca15, 0x40c2050c1c001040c2050c1c409142c60d1c3c001040c2050c1c409, 0x3c7d021448d2254c9d42954ad62d5cbc001040c2050c1c001040c001, 0x142c001040c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d, 0xc1c409142c60d1c3c001040c2050c1c001040c001040c2050c1c409, 0x142c001040c2050c1c409142c60d1c3c811244ca152c5c001040c205, 0x40c001040c2050c1c409142c60d1c3c811244c001040c2050c1c409, 0x346ce1d3c7d021448c001040c2050c1c409142c60d1c3c811244c001, 0x244c001040c001040c2050c1c409142c60d1c3c811244ca152c5cc19, 0x2c5c001040c2050c1c001040c001040c2050c1c409142c60d1c3c811, 0x244ca152c5cc19346c001040c2050c1c409142c60d1c3c811244ca15, 0x244ca152c5c001040c2050c1c001040c2050c1c409142c60d1c3c811, 0x1c3c811244ca152c5c001040c001040c2050c1c409142c60d1c3c811, 0x1c3c811244c001040c2050c1c409142c001040c2050c1c409142c60d]

private def w1p5 : Array ℕ := #[0xc1c409142c60d1c3c811244ca152c5c001040c2050c1c409142c60d, 0x1c3c811244ca152c5cc19346c001040c2050c1c001040c001040c205, 0x6cddc3974ec001040c2050c1c409142c001040c2050c1c409142c60d, 0x2c5cc19346ce1d3c7d021448d2254c9d42954ad62d5cbd83164cda35, 0x40c2050c1c409142c001040c2050c1c409142c60d1c3c811244ca15, 0x244ca152c5cc19346c001040c2050c1c001040c2050c1c409142c001, 0x142c60d1c3c001040c2050c1c001040c2050c1c409142c60d1c3c811, 0x448c001040c2050c1c409142c60d1c3c811244c001040c2050c1c409, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021, 0x244c001040c001040c2050c1c409142c60d1c3c811244c001040c001, 0x142c60d1c3c811244ca152c5c001040c2050c1c409142c60d1c3c811, 0xc1c409142c001040c2050c1c409142c60d1c3c001040c2050c1c409, 0xc1c001040c2050c1c409142c001040c2050c1c409142c001040c205, 0x40c2050c1c409142c60d1c3c001040c2050c1c409142c001040c205, 0x244ca152c5cc19346ce1d3c7d021448d2254c9c001040c2050c1c001, 0xc1c001040c2050c1c409142c001040c2050c1c409142c60d1c3c811, 0x1c3c811244ca152c5c001040c2050c1c409142c60d1c3c001040c205, 0xc1c409142c001040c2050c1c409142c001040c2050c1c409142c60d, 0x142c60d1c3c001040c2050c1c409142c60d1c3c811244c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5c001040c2050c1c409, 0x40c2050c1c409142c60d1c3c811244c001040c2050c1c409142c001, 0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7c001040c001, 0x2c5cc19346ce1d3c7d021448c001040c2050c1c409142c001040c205, 0x1c3c811244ca152c5c001040c2050c1c409142c60d1c3c811244ca15]

private def w1p6 : Array ℕ := #[0x142c001040c2050c1c409142c60d1c3c001040c2050c1c409142c60d, 0x40c2050c1c409142c60d1c3c001040c2050c1c001040c2050c1c409, 0x244ca152c5cc19346ce1d3c7d021448d2254c9d42954ad62d5cbc001, 0x6cdc001040c001040c2050c1c001040c2050c1c409142c60d1c3c811, 0x2c5cc19346ce1d3c7d021448d2254c9d42954ad62d5cbd83164cda35, 0x40c2050c1c001040c001040c2050c1c409142c60d1c3c811244ca15, 0x3c7d021448d2254c9d42954ac001040c001040c2050c1c409142c001, 0x1c3c001040c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d, 0x1c3c811244c001040c2050c1c409142c001040c2050c1c409142c60d, 0xc1c409142c60d1c3c811244ca152c5c001040c2050c1c409142c60d, 0x142c001040c2050c1c409142c60d1c3c811244c001040c001040c205, 0x40c2050c1c409142c60d1c3c811244c001040c001040c2050c1c409, 0x6cdc001040c2050c1c409142c001040c2050c1c409142c60d1c3c001, 0x2c5cc19346ce1d3c7d021448d2254c9d42954ad62d5cbd83164cda35, 0x1c3c811244c001040c001040c2050c1c409142c60d1c3c811244ca15, 0x448d2254c9c001040c2050c1c409142c001040c2050c1c409142c60d, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021, 0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021448c001, 0x244ca152c5c001040c2050c1c409142c001040c2050c1c001040c205, 0x1c3c811244ca152c5c001040c001040c2050c1c409142c60d1c3c811, 0x40c2050c1c001040c2050c1c409142c001040c2050c1c409142c60d, 0x2c5c001040c2050c1c409142c001040c2050c1c409142c60d1c3c001, 0x4c9d42954ad62d5cbc001040c2050c1c409142c60d1c3c811244ca15, 0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021448d225]

private def w1p7 : Array ℕ := #[0xc1c409142c60d1c3c811244c001040c2050c1c409142c001040c205, 0x40c001040c2050c1c409142c60d1c3c811244c001040c001040c205, 0xc1c409142c60d1c3c811244ca152c5cc19346c001040c2050c1c001, 0x244c001040c2050c1c409142c60d1c3c811244ca152c5c001040c205, 0x2c5cc19346ce1d3c7d021448c001040c2050c1c409142c60d1c3c811, 0x40c2050c1c409142c001040c2050c1c409142c60d1c3c811244ca15, 0x54ad62d5cbd83164cda356cddc3974ec001040c2050c1c001040c001, 0x142c60d1c3c811244ca152c5cc19346ce1d3c7d021448d2254c9d429, 0xc1c409142c001040c001040c2050c1c409142c001040c2050c1c409, 0xc1c001040c001040c2050c1c409142c60d1c3c811244c001040c205, 0x142c60d1c3c811244c001040c2050c1c409142c60d1c3c001040c205, 0x54ad62d5cbd83164cc001040c2050c1c001040c001040c2050c1c409, 0x142c60d1c3c811244ca152c5cc19346ce1d3c7d021448d2254c9d429, 0x346c001040c2050c1c001040c2050c1c409142c001040c2050c1c409, 0x40c2050c1c001040c2050c1c409142c60d1c3c811244ca152c5cc19, 0x142c60d1c3c001040c2050c1c409142c001040c2050c1c001040c001, 0x448d2254c9d42954ad62d5cbd83164cda356cdc001040c2050c1c409, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021, 0x5cbc001040c2050c1c409142c60d1c3c811244ca152c5cc19346c001, 0x1c3c811244ca152c5cc19346ce1d3c7d021448d2254c9d42954ad62d, 0xc1c409142c60d1c3c001040c2050c1c001040c2050c1c409142c60d, 0x142c60d1c3c001040c2050c1c409142c60d1c3c811244c001040c205, 0x40c2050c1c409142c001040c2050c1c409142c001040c2050c1c409, 0x3c7d021448d2254c9c001040c2050c1c409142c001040c2050c1c001]

private def w1p8 : Array ℕ := #[0x2c5c001040c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d, 0x142c60d1c3c811244c001040c2050c1c409142c60d1c3c811244ca15, 0x244ca152c5cc19346c001040c2050c1c001040c001040c2050c1c409, 0xc1c001040c2050c1c409142c001040c2050c1c409142c60d1c3c811, 0x1c3c001040c2050c1c409142c60d1c3c811244ca152c5c001040c205, 0x40c2050c1c001040c2050c1c409142c001040c2050c1c409142c60d, 0xc1c409142c001040c2050c1c001040c2050c1c409142c60d1c3c001, 0x2c5c001040c2050c1c001040c2050c1c409142c60d1c3c001040c205, 0x244ca152c5cc19346c001040c2050c1c409142c60d1c3c811244ca15, 0xc1c409142c60d1c3c811244c001040c2050c1c409142c60d1c3c811, 0x346ce1d3c7d021448d2254c9c001040c2050c1c001040c001040c205, 0x40c2050c1c001040c2050c1c409142c60d1c3c811244ca152c5cc19, 0x142c60d1c3c001040c2050c1c409142c60d1c3c811244ca152c5c001, 0x5cbd83164cda356cdc001040c001040c2050c1c001040c2050c1c409, 0x1c3c811244ca152c5cc19346ce1d3c7d021448d2254c9d42954ad62d, 0xc1c001040c2050c1c409142c60d1c3c001040c2050c1c409142c60d, 0x40c2050c1c409142c60d1c3c001040c2050c1c409142c001040c205, 0x1c3c811244ca152c5c001040c2050c1c001040c2050c1c409142c001, 0x142c60d1c3c811244ca152c5c001040c001040c2050c1c409142c60d, 0x142c001040c2050c1c409142c60d1c3c811244c001040c2050c1c409, 0x1c3c811244ca152c5cc19346ce1d3c7d021448c001040c2050c1c409, 0x142c60d1c3c001040c2050c1c001040c001040c2050c1c409142c60d, 0x4c9d42954ad62d5cbc001040c2050c1c409142c001040c2050c1c409, 0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021448d225]

private def w1p9 : Array ℕ := #[0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7c001040c205, 0x40c2050c1c409142c60d1c3c001040c2050c1c409142c001040c205, 0xc1c409142c001040c001040c2050c1c409142c60d1c3c811244c001, 0x244ca152c5cc19346ce1d3c7d021448d2254c9d42954ac001040c205, 0x4c9c001040c2050c1c409142c001040c2050c1c409142c60d1c3c811, 0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021448d225, 0x54ad62d5cbc001040c2050c1c001040c2050c1c409142c001040c205, 0x142c60d1c3c811244ca152c5cc19346ce1d3c7d021448d2254c9d429, 0x1c3c811244c001040c2050c1c409142c60d1c3c001040c2050c1c409, 0xc1c001040c2050c1c409142c60d1c3c001040c2050c1c409142c60d, 0x448d2254c9d42954ac001040c2050c1c409142c60d1c3c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021, 0xc1c409142c001040c2050c1c409142c001040c2050c1c409142c001, 0x142c60d1c3c811244c001040c2050c1c409142c60d1c3c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5c001040c2050c1c409, 0x142c60d1c3c001040c2050c1c409142c60d1c3c811244ca152c5c001, 0x40c2050c1c409142c60d1c3c811244ca152c5c001040c2050c1c409, 0x40c2050c1c001040c001040c2050c1c409142c60d1c3c811244c001, 0x142c001040c2050c1c409142c60d1c3c811244ca152c5cc19346c001, 0x142c001040c2050c1c001040c001040c2050c1c001040c2050c1c409, 0xc1c409142c001040c001040c2050c1c409142c001040c2050c1c409, 0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346c001040c205, 0x40c2050c1c001040c001040c2050c1c409142c60d1c3c811244c001]

private def w1p10 : Array ℕ := #[0xc1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021448c001, 0x142c001040c2050c1c409142c60d1c3c811244ca152c5c001040c205, 0x1c3c811244ca152c5cc19346ce1d3c7c001040c001040c2050c1c409, 0x142c60d1c3c811244ca152c5c001040c001040c2050c1c409142c60d, 0x40c2050c1c409142c001040c2050c1c409142c001040c2050c1c409, 0x40c2050c1c409142c60d1c3c811244c001040c2050c1c409142c001, 0x3c7c001040c2050c1c409142c60d1c3c811244ca152c5c001040c001, 0x40c001040c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d, 0x346ce1d3c7d021448d2254c9d42954ac001040c2050c1c409142c001, 0x142c60d1c3c001040c2050c1c409142c60d1c3c811244ca152c5cc19, 0x2c5cc19346ce1d3c7d021448c001040c2050c1c001040c2050c1c409, 0xc1c409142c60d1c3c001040c2050c1c409142c60d1c3c811244ca15, 0xc1c001040c001040c2050c1c001040c2050c1c409142c001040c205, 0x448d2254c9d42954ac001040c2050c1c409142c60d1c3c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021, 0x244ca152c5cc19346ce1d3c7d021448d2254c9d42954ad62d5cbc001, 0x142c001040c2050c1c409142c001040c2050c1c409142c60d1c3c811, 0x1c3c811244ca152c5cc19346ce1d3c7c001040c001040c2050c1c409, 0xc1c409142c60d1c3c811244c001040c001040c2050c1c409142c60d, 0x142c001040c2050c1c409142c60d1c3c811244c001040c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5c001040c2050c1c409, 0xc1c409142c001040c2050c1c001040c2050c1c409142c60d1c3c001, 0x1c3c811244ca152c5cc19346ce1d3c7d021448d2254c9c001040c205, 0x1c3c811244ca152c5cc19346ce1d3c7c001040c2050c1c409142c60d]

private def w1p11 : Array ℕ := #[0x2c5cc19346ce1d3c7d021448d2254c9c001040c2050c1c409142c60d, 0x40c2050c1c409142c001040c2050c1c409142c60d1c3c811244ca15, 0x3c7d021448c001040c2050c1c409142c60d1c3c001040c2050c1c001, 0xc1c001040c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d, 0x40c2050c1c409142c001040c2050c1c409142c60d1c3c001040c205, 0x40c2050c1c409142c001040c2050c1c409142c60d1c3c811244c001, 0xc1c001040c2050c1c409142c60d1c3c811244ca152c5cc19346c001, 0x142c60d1c3c811244c001040c001040c2050c1c001040c001040c205, 0x40c2050c1c409142c60d1c3c811244ca152c5c001040c2050c1c409, 0x6cddc3974ec001040c2050c1c001040c2050c1c409142c001040c001, 0x2c5cc19346ce1d3c7d021448d2254c9d42954ad62d5cbd83164cda35, 0xc1c409142c60d1c3c001040c2050c1c409142c60d1c3c811244ca15, 0x3c7c001040c2050c1c409142c001040c2050c1c409142c001040c205, 0x448c001040c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021, 0x142c60d1c3c811244ca152c5cc19346c001040c2050c1c001040c001, 0x142c60d1c3c811244ca152c5cc19346ce1d3c7c001040c2050c1c409, 0xc1c409142c60d1c3c001040c2050c1c409142c001040c2050c1c409, 0x6cddc3974ec001040c2050c1c001040c2050c1c409142c001040c205, 0x2c5cc19346ce1d3c7d021448d2254c9d42954ad62d5cbd83164cda35, 0x1c3c811244ca152c5c001040c2050c1c409142c60d1c3c811244ca15, 0xc1c409142c60d1c3c811244c001040c001040c2050c1c409142c60d, 0x346c001040c2050c1c001040c2050c1c409142c001040c001040c205, 0xc1c409142c001040c2050c1c409142c60d1c3c811244ca152c5cc19]

private def w1p12 : Array ℕ := #[0x142c60d1c3c001040c2050c1c409142c60d1c3c811244c001040c205, 0x40c001040c2050c1c409142c60d1c3c811244c001040c2050c1c409, 0x346ce1d3c7d021448d2254c9d42954ac001040c2050c1c409142c001, 0xc1c001040c001040c2050c1c409142c60d1c3c811244ca152c5cc19, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346c001040c205, 0xc1c409142c60d1c3c001040c2050c1c409142c60d1c3c811244c001, 0x2c5c001040c001040c2050c1c409142c001040c2050c1c001040c205, 0x40c2050c1c409142c001040c2050c1c409142c60d1c3c811244ca15, 0x244ca152c5c001040c2050c1c409142c60d1c3c811244ca152c5c001, 0x850c001040c2050c1c409142c001040c2050c1c409142c60d1c3c811, 0x448d2254c9d42954ad62d5cbd83164cda356cddc3974ede3d7cfe041, 0x40c2050c1c409142c60d1c3c811244ca152c5cc19346ce1d3c7d021, 0x244c001040c2050c1c409142c60d1c3c001040c2050c1c409142c001, 0x1c3c001040c2050c1c409142c001040c2050c1c409142c60d1c3c811, 0x40c2050c1c001040c2050c1c409142c001040c2050c1c409142c60d, 0x2081840a18001040c2050c1c409142c60d1c3c811244ca152c5c001]

private def w1p (i : ℕ) : ℕ :=
  let j := i/24
  ((if j < 6 then (if j < 3 then (if j < 1 then w1p0 else (if j < 2 then w1p1 else w1p2)) else (if j < 4 then w1p3 else (if j < 5 then w1p4 else w1p5))) else (if j < 9 then (if j < 7 then w1p6 else (if j < 8 then w1p7 else w1p8)) else (if j < 11 then (if j < 10 then w1p9 else w1p10) else (if j < 12 then w1p11 else w1p12)))))[i%24]?.getD 0

def gap1 (n : ℕ) : ℕ := if n<9728 then (w1p (n/32) >>> (7*(n%32)))%128 else 0

private def linked1 (n : ℕ) : Bool := gap1 n == 0 || (!okMod4 1 n && gap1 n == gap1 (n+1)+1)

set_option maxRecDepth 4096 in
private def c1_0 : RowCertificate linked1 0 128 :=
  ⟨rowBlock_sound linked1 128 0 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_128 : RowCertificate linked1 128 256 :=
  ⟨rowBlock_sound linked1 128 128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_256 : RowCertificate linked1 256 384 :=
  ⟨rowBlock_sound linked1 128 256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_384 : RowCertificate linked1 384 512 :=
  ⟨rowBlock_sound linked1 128 384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_512 : RowCertificate linked1 512 640 :=
  ⟨rowBlock_sound linked1 128 512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_640 : RowCertificate linked1 640 768 :=
  ⟨rowBlock_sound linked1 128 640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_768 : RowCertificate linked1 768 896 :=
  ⟨rowBlock_sound linked1 128 768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_896 : RowCertificate linked1 896 1024 :=
  ⟨rowBlock_sound linked1 128 896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_1024 : RowCertificate linked1 1024 1152 :=
  ⟨rowBlock_sound linked1 128 1024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_1152 : RowCertificate linked1 1152 1280 :=
  ⟨rowBlock_sound linked1 128 1152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_1280 : RowCertificate linked1 1280 1408 :=
  ⟨rowBlock_sound linked1 128 1280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_1408 : RowCertificate linked1 1408 1536 :=
  ⟨rowBlock_sound linked1 128 1408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_1536 : RowCertificate linked1 1536 1664 :=
  ⟨rowBlock_sound linked1 128 1536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_1664 : RowCertificate linked1 1664 1792 :=
  ⟨rowBlock_sound linked1 128 1664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_1792 : RowCertificate linked1 1792 1920 :=
  ⟨rowBlock_sound linked1 128 1792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_1920 : RowCertificate linked1 1920 2048 :=
  ⟨rowBlock_sound linked1 128 1920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_2048 : RowCertificate linked1 2048 2176 :=
  ⟨rowBlock_sound linked1 128 2048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_2176 : RowCertificate linked1 2176 2304 :=
  ⟨rowBlock_sound linked1 128 2176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_2304 : RowCertificate linked1 2304 2432 :=
  ⟨rowBlock_sound linked1 128 2304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_2432 : RowCertificate linked1 2432 2560 :=
  ⟨rowBlock_sound linked1 128 2432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_2560 : RowCertificate linked1 2560 2688 :=
  ⟨rowBlock_sound linked1 128 2560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_2688 : RowCertificate linked1 2688 2816 :=
  ⟨rowBlock_sound linked1 128 2688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_2816 : RowCertificate linked1 2816 2944 :=
  ⟨rowBlock_sound linked1 128 2816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_2944 : RowCertificate linked1 2944 3072 :=
  ⟨rowBlock_sound linked1 128 2944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_3072 : RowCertificate linked1 3072 3200 :=
  ⟨rowBlock_sound linked1 128 3072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_3200 : RowCertificate linked1 3200 3328 :=
  ⟨rowBlock_sound linked1 128 3200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_3328 : RowCertificate linked1 3328 3456 :=
  ⟨rowBlock_sound linked1 128 3328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_3456 : RowCertificate linked1 3456 3584 :=
  ⟨rowBlock_sound linked1 128 3456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_3584 : RowCertificate linked1 3584 3712 :=
  ⟨rowBlock_sound linked1 128 3584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_3712 : RowCertificate linked1 3712 3840 :=
  ⟨rowBlock_sound linked1 128 3712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_3840 : RowCertificate linked1 3840 3968 :=
  ⟨rowBlock_sound linked1 128 3840 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_3968 : RowCertificate linked1 3968 4096 :=
  ⟨rowBlock_sound linked1 128 3968 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_4096 : RowCertificate linked1 4096 4224 :=
  ⟨rowBlock_sound linked1 128 4096 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_4224 : RowCertificate linked1 4224 4352 :=
  ⟨rowBlock_sound linked1 128 4224 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_4352 : RowCertificate linked1 4352 4480 :=
  ⟨rowBlock_sound linked1 128 4352 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_4480 : RowCertificate linked1 4480 4608 :=
  ⟨rowBlock_sound linked1 128 4480 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_4608 : RowCertificate linked1 4608 4736 :=
  ⟨rowBlock_sound linked1 128 4608 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_4736 : RowCertificate linked1 4736 4864 :=
  ⟨rowBlock_sound linked1 128 4736 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_4864 : RowCertificate linked1 4864 4992 :=
  ⟨rowBlock_sound linked1 128 4864 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_4992 : RowCertificate linked1 4992 5120 :=
  ⟨rowBlock_sound linked1 128 4992 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_5120 : RowCertificate linked1 5120 5248 :=
  ⟨rowBlock_sound linked1 128 5120 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_5248 : RowCertificate linked1 5248 5376 :=
  ⟨rowBlock_sound linked1 128 5248 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_5376 : RowCertificate linked1 5376 5504 :=
  ⟨rowBlock_sound linked1 128 5376 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_5504 : RowCertificate linked1 5504 5632 :=
  ⟨rowBlock_sound linked1 128 5504 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_5632 : RowCertificate linked1 5632 5760 :=
  ⟨rowBlock_sound linked1 128 5632 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_5760 : RowCertificate linked1 5760 5888 :=
  ⟨rowBlock_sound linked1 128 5760 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_5888 : RowCertificate linked1 5888 6016 :=
  ⟨rowBlock_sound linked1 128 5888 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_6016 : RowCertificate linked1 6016 6144 :=
  ⟨rowBlock_sound linked1 128 6016 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_6144 : RowCertificate linked1 6144 6272 :=
  ⟨rowBlock_sound linked1 128 6144 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_6272 : RowCertificate linked1 6272 6400 :=
  ⟨rowBlock_sound linked1 128 6272 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_6400 : RowCertificate linked1 6400 6528 :=
  ⟨rowBlock_sound linked1 128 6400 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_6528 : RowCertificate linked1 6528 6656 :=
  ⟨rowBlock_sound linked1 128 6528 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_6656 : RowCertificate linked1 6656 6784 :=
  ⟨rowBlock_sound linked1 128 6656 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_6784 : RowCertificate linked1 6784 6912 :=
  ⟨rowBlock_sound linked1 128 6784 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_6912 : RowCertificate linked1 6912 7040 :=
  ⟨rowBlock_sound linked1 128 6912 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_7040 : RowCertificate linked1 7040 7168 :=
  ⟨rowBlock_sound linked1 128 7040 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_7168 : RowCertificate linked1 7168 7296 :=
  ⟨rowBlock_sound linked1 128 7168 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_7296 : RowCertificate linked1 7296 7424 :=
  ⟨rowBlock_sound linked1 128 7296 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_7424 : RowCertificate linked1 7424 7552 :=
  ⟨rowBlock_sound linked1 128 7424 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_7552 : RowCertificate linked1 7552 7680 :=
  ⟨rowBlock_sound linked1 128 7552 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_7680 : RowCertificate linked1 7680 7808 :=
  ⟨rowBlock_sound linked1 128 7680 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_7808 : RowCertificate linked1 7808 7936 :=
  ⟨rowBlock_sound linked1 128 7808 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_7936 : RowCertificate linked1 7936 8064 :=
  ⟨rowBlock_sound linked1 128 7936 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_8064 : RowCertificate linked1 8064 8192 :=
  ⟨rowBlock_sound linked1 128 8064 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_8192 : RowCertificate linked1 8192 8320 :=
  ⟨rowBlock_sound linked1 128 8192 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_8320 : RowCertificate linked1 8320 8448 :=
  ⟨rowBlock_sound linked1 128 8320 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_8448 : RowCertificate linked1 8448 8576 :=
  ⟨rowBlock_sound linked1 128 8448 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_8576 : RowCertificate linked1 8576 8704 :=
  ⟨rowBlock_sound linked1 128 8576 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_8704 : RowCertificate linked1 8704 8832 :=
  ⟨rowBlock_sound linked1 128 8704 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_8832 : RowCertificate linked1 8832 8960 :=
  ⟨rowBlock_sound linked1 128 8832 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_8960 : RowCertificate linked1 8960 9088 :=
  ⟨rowBlock_sound linked1 128 8960 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_9088 : RowCertificate linked1 9088 9216 :=
  ⟨rowBlock_sound linked1 128 9088 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_9216 : RowCertificate linked1 9216 9344 :=
  ⟨rowBlock_sound linked1 128 9216 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_9344 : RowCertificate linked1 9344 9472 :=
  ⟨rowBlock_sound linked1 128 9344 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_9472 : RowCertificate linked1 9472 9600 :=
  ⟨rowBlock_sound linked1 128 9472 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c1_9600 : RowCertificate linked1 9600 9728 :=
  ⟨rowBlock_sound linked1 128 9600 (by decide +kernel)⟩

private theorem table1 : RowSpan linked1 0 9728 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join c1_0.checked c1_128.checked) (RowSpan.join c1_256.checked c1_384.checked)) (RowSpan.join (RowSpan.join c1_512.checked c1_640.checked) (RowSpan.join c1_768.checked (RowSpan.join c1_896.checked c1_1024.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join c1_1152.checked c1_1280.checked) (RowSpan.join c1_1408.checked (RowSpan.join c1_1536.checked c1_1664.checked))) (RowSpan.join (RowSpan.join c1_1792.checked c1_1920.checked) (RowSpan.join c1_2048.checked (RowSpan.join c1_2176.checked c1_2304.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join c1_2432.checked c1_2560.checked) (RowSpan.join c1_2688.checked c1_2816.checked)) (RowSpan.join (RowSpan.join c1_2944.checked c1_3072.checked) (RowSpan.join c1_3200.checked (RowSpan.join c1_3328.checked c1_3456.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join c1_3584.checked c1_3712.checked) (RowSpan.join c1_3840.checked (RowSpan.join c1_3968.checked c1_4096.checked))) (RowSpan.join (RowSpan.join c1_4224.checked c1_4352.checked) (RowSpan.join c1_4480.checked (RowSpan.join c1_4608.checked c1_4736.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join c1_4864.checked c1_4992.checked) (RowSpan.join c1_5120.checked c1_5248.checked)) (RowSpan.join (RowSpan.join c1_5376.checked c1_5504.checked) (RowSpan.join c1_5632.checked (RowSpan.join c1_5760.checked c1_5888.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join c1_6016.checked c1_6144.checked) (RowSpan.join c1_6272.checked (RowSpan.join c1_6400.checked c1_6528.checked))) (RowSpan.join (RowSpan.join c1_6656.checked c1_6784.checked) (RowSpan.join c1_6912.checked (RowSpan.join c1_7040.checked c1_7168.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join c1_7296.checked c1_7424.checked) (RowSpan.join c1_7552.checked c1_7680.checked)) (RowSpan.join (RowSpan.join c1_7808.checked c1_7936.checked) (RowSpan.join c1_8064.checked (RowSpan.join c1_8192.checked c1_8320.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join c1_8448.checked c1_8576.checked) (RowSpan.join c1_8704.checked (RowSpan.join c1_8832.checked c1_8960.checked))) (RowSpan.join (RowSpan.join c1_9088.checked c1_9216.checked) (RowSpan.join c1_9344.checked (RowSpan.join c1_9472.checked c1_9600.checked)))))))

private theorem gap1_step {n : ℕ} (h : 0<gap1 n) : okMod4 1 n=false ∧ gap1 n=gap1 (n+1)+1 := by
  have low : n<9728 := by by_contra! hx; simp [gap1,not_lt.mpr hx] at h
  have hl := table1 n (by omega) low
  simpa [linked1,Nat.ne_of_gt h] using hl

theorem reach1 {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) (n : ℕ) (hn : n≤p) : n+gap1 n≤p := by
  induction h : p-n generalizing n with
  | zero =>
    have he : n=p := by omega
    subst n
    by_cases hz : gap1 p=0
    · simp [hz]
    · have hc := (gap1_step (Nat.pos_of_ne_zero hz)).1
      simp [okMod4, hm, PrimeFilter.possiblePrime_prime p hp] at hc
  | succ d ih =>
    by_cases hz : gap1 n=0
    · simpa [hz] using hn
    · have hc := (gap1_step (Nat.pos_of_ne_zero hz)).2
      have next := ih (n+1) (by omega) (by omega)
      omega

private def w3p0 : Array ℕ := #[0x41030814307000410300041030814307000410300041030004103, 0x81430700041030814307102450b000410300041030814307102450b, 0x102450b183470f204491300041030004103081430700041030004103, 0x41030814307102450b183470f2044913000410300041030814307, 0x814307102450b00041030814307102450b000410308143070004103, 0x41030814307102450b00041030814307102450b00041030004103, 0x41030814307102450b00041030814307102450b00041030814307, 0x102450b00041030814307102450b00041030814307102450b0004103, 0x2854b1700041030814307102450b0004103081430700041030814307, 0x183470f2044913000410300041030814307102450b183470f2044913, 0x102450b00041030814307102450b183470f00041030814307102450b, 0x410300041030814307102450b0004103081430700041030814307, 0x814307102450b183470f20449132854b173064d1b3874f1f4085123, 0x204491300041030004103081430700041030814307102450b0004103, 0x41030814307102450b000410300041030814307102450b183470f, 0x183470f2044913000410300041030814307000410300041030814307, 0x814307102450b183470f20449132854b1700041030814307102450b, 0x183470f0004103081430700041030814307102450b183470f0004103, 0x4103081430700041030814307102450b00041030814307102450b, 0x814307102450b00041030814307102450b00041030814307102450b, 0x183470f20449132854b1700041030814307102450b00041030004103, 0x20449132854b173064d1b0004103081430700041030814307102450b, 0x814307102450b0004103081430700041030814307102450b183470f, 0x2854b173064d1b3874f1f40851230004103081430700041030004103]

private def w3p1 : Array ℕ := #[0x183470f20449132854b1700041030814307102450b183470f2044913, 0x102450b000410300041030814307102450b00041030814307102450b, 0x410300041030814307102450b183470f204491300041030814307, 0x183470f2044913000410300041030814307102450b183470f2044913, 0x2854b173064d1b00041030814307000410300041030814307102450b, 0x102450b183470f204491300041030814307102450b183470f2044913, 0x4103081430700041030814307102450b000410300041030814307, 0x102450b00041030814307102450b183470f20449132854b173064d1b, 0x102450b00041030814307102450b0004103081430700041030814307, 0x41030814307102450b183470f20449132854b1700041030814307, 0x814307102450b183470f204491300041030814307102450b0004103, 0x41030814307102450b183470f20449132854b173064d1b0004103, 0x814307102450b183470f0004103081430700041030814307102450b, 0x102450b183470f20449132854b173064d1b3874f1f40851230004103, 0x183470f20449132854b173064d1b0004103081430700041030814307, 0x41030814307102450b183470f204491300041030814307102450b, 0x102450b000410300041030814307102450b000410308143070004103, 0x3064d1b3874f1f408512348953270004103081430700041030814307, 0x3064d1b3874f1f00041030814307102450b183470f20449132854b17, 0x20449132854b1700041030814307102450b183470f20449132854b17, 0x41030814307102450b000410300041030814307102450b183470f, 0x41030814307102450b00041030814307000410300041030814307, 0x102450b00041030814307102450b000410300041030814307102450b, 0x102450b0004103081430700041030814307102450b00041030814307]

private def w3p2 : Array ℕ := #[0x4103081430700041030814307102450b183470f00041030814307, 0x102450b183470f20449132854b170004103000410308143070004103, 0x40851230004103081430700041030814307102450b00041030814307, 0x41030814307102450b183470f20449132854b173064d1b3874f1f, 0x814307102450b183470f20449132854b173064d1b3874f1f0004103, 0x2854b1700041030814307102450b183470f20449132854b170004103, 0x41030814307102450b00041030814307102450b183470f2044913, 0x2854b17000410300041030814307102450b183470f20449132854b17, 0x41030814307102450b00041030814307102450b183470f2044913, 0x183470f204491300041030814307102450b183470f00041030814307, 0x2854b173064d1b00041030814307000410300041030814307102450b, 0x183470f20449132854b1700041030814307102450b183470f2044913, 0x41030814307102450b183470f204491300041030814307102450b, 0x81430700041030814307102450b183470f20449132854b173064d1b, 0x183470f00041030814307000410300041030814307102450b0004103, 0x20449132854b1700041030814307102450b00041030814307102450b, 0x814307102450b183470f204491300041030814307102450b183470f, 0x41030814307102450b00041030814307102450b00041030004103, 0x41030814307102450b00041030814307102450b183470f2044913, 0x814307102450b183470f20449132854b173064d1b3874f1f4085123, 0x410300041030814307102450b183470f20449132854b170004103, 0x41030814307102450b183470f20449132854b173064d1b3874f1f, 0x204491300041030814307102450b183470f000410308143070004103, 0x102450b183470f20449132854b1700041030814307102450b183470f]

private def w3p3 : Array ℕ := #[0x814307102450b183470f20449132854b173064d1b00041030814307, 0x814307102450b183470f20449130004103000410308143070004103, 0x41030814307102450b183470f00041030814307102450b0004103, 0x20449132854b1700041030814307102450b00041030814307102450b, 0x81430700041030814307102450b00041030814307102450b183470f, 0x102450b183470f20449132854b173064d1b3874f1f40851230004103, 0x814307102450b183470f20449132854b173064d1b00041030814307, 0x2854b173064d1b000410308143070004103000410308143070004103, 0x41030814307102450b00041030814307102450b183470f2044913, 0x3064d1b3874f1f4085123489532750a552b58b572f60c593368d5b37, 0x814307102450b00041030814307102450b183470f20449132854b17, 0x410300041030814307102450b0004103081430700041030004103, 0x4103081430700041030004103081430700041030814307102450b, 0x20449132854b173064d1b3874f1f408512300041030814307102450b, 0x102450b183470f20449132854b1700041030814307102450b183470f, 0x814307102450b183470f00041030814307102450b00041030814307, 0x81430700041030814307102450b183470f20449132854b170004103, 0x41030814307102450b183470f20449132854b173064d1b0004103, 0x20449132854b1700041030814307102450b183470f00041030814307, 0x2854b1700041030814307102450b00041030814307102450b183470f, 0x3064d1b0004103081430700041030814307102450b183470f2044913, 0x814307102450b00041030814307102450b183470f20449132854b17, 0x3874f1f4085123489532750a552b0004103000410308143070004103, 0x102450b00041030814307102450b183470f20449132854b173064d1b]

private def w3p4 : Array ℕ := #[0x20449132854b173064d1b3874f1f4085123000410300041030814307, 0x3874f1f4085123489532750a552b00041030814307102450b183470f, 0x410300041030814307102450b183470f20449132854b173064d1b, 0x814307102450b000410300041030814307102450b183470f2044913, 0x2854b173064d1b3874f1f4085123489532750a552b58b572f0004103, 0x102450b0004103081430700041030814307102450b183470f2044913, 0x814307102450b183470f20449132854b173064d1b00041030814307, 0x814307000410300041030814307102450b000410308143070004103, 0x41030814307102450b000410300041030814307102450b0004103, 0x41030814307102450b183470f204491300041030814307102450b, 0x50a552b58b572f60c593368d5b3700041030814307102450b183470f, 0x102450b183470f20449132854b173064d1b3874f1f40851234895327, 0x814307102450b183470f20449132854b17000410300041030814307, 0x102450b183470f00041030814307102450b000410308143070004103, 0x102450b0004103081430700041030814307102450b00041030814307, 0x41030814307102450b00041030814307102450b00041030814307, 0x102450b183470f00041030814307102450b183470f20449132854b17, 0x183470f00041030814307102450b0004103081430700041030814307, 0x183470f204491300041030814307102450b00041030814307102450b, 0x102450b183470f20449132854b173064d1b00041030814307102450b, 0x3064d1b00041030814307102450b0004103081430700041030814307, 0x814307102450b00041030814307102450b183470f20449132854b17, 0x204491300041030814307102450b183470f20449132854b170004103, 0x102450b183470f20449132854b1700041030814307102450b183470f]

private def w3p5 : Array ℕ := #[0x489532750a552b00041030814307102450b000410300041030814307, 0x814307102450b183470f20449132854b173064d1b3874f1f4085123, 0x102450b0004103081430700041030004103081430700041030004103, 0x41030814307102450b183470f2044913000410300041030814307, 0x814307102450b183470f20449132854b173064d1b3874f1f4085123, 0x2854b170004103081430700041030814307102450b00041030004103, 0x20449132854b173064d1b00041030814307102450b183470f2044913, 0x81430700041030814307102450b00041030814307102450b183470f, 0x41030814307102450b183470f00041030814307102450b0004103, 0x41030814307102450b183470f204491300041030814307102450b, 0x2854b173064d1b3874f1f4085123489532750a552b58b572f60c5933, 0x102450b0004103081430700041030814307102450b183470f2044913, 0x814307102450b183470f00041030814307102450b00041030814307, 0x50a552b00041030814307102450b00041030814307102450b0004103, 0x102450b183470f20449132854b173064d1b3874f1f40851234895327, 0x183470f20449132854b1700041030814307102450b00041030814307, 0x102450b183470f20449132854b173064d1b00041030814307102450b, 0x102450b183470f20449132854b173064d1b3874f1f00041030814307, 0x41030814307102450b183470f20449132854b1700041030814307, 0x814307102450b183470f204491300041030814307102450b0004103, 0x102450b00041030814307102450b183470f20449132854b170004103, 0x814307102450b183470f20449132854b17000410300041030814307, 0x102450b183470f00041030814307102450b183470f20449130004103, 0x408512300041030814307102450b0004103081430700041030814307]

private def w3p6 : Array ℕ := #[0x41030814307102450b183470f20449132854b173064d1b3874f1f, 0x102450b183470f00041030814307102450b000410308143070004103, 0x41030814307102450b00041030814307102450b00041030814307, 0x20449132854b173064d1b00041030814307102450b183470f2044913, 0x20449132854b170004103081430700041030814307102450b183470f, 0x41030814307102450b000410300041030814307102450b183470f, 0x41030814307102450b183470f20449132854b173064d1b3874f1f, 0x102450b183470f20449132854b173064d1b3874f1f40851234895327, 0x102450b183470f20449132854b173064d1b3874f1f00041030814307, 0x814307102450b00041030814307102450b183470f00041030814307, 0x102450b183470f0004103081430700041030814307102450b0004103, 0x102450b00041030814307102450b183470f204491300041030814307, 0x41030814307102450b00041030814307000410300041030814307, 0x81430700041030814307102450b00041030814307102450b183470f, 0x41030814307102450b183470f20449132854b173064d1b0004103, 0x41030814307102450b0004103081430700041030814307102450b, 0x204491300041030814307102450b183470f20449132854b173064d1b, 0x58b572f00041030814307000410300041030814307102450b183470f, 0x183470f20449132854b173064d1b3874f1f4085123489532750a552b, 0x4085123489532750a552b58b572f000410300041030814307102450b, 0x41030814307102450b183470f20449132854b173064d1b3874f1f, 0x183470f204491300041030814307102450b183470f20449132854b17, 0x814307102450b183470f20449132854b1700041030814307102450b, 0x183470f20449132854b173064d1b3874f1f408512300041030004103]

private def w3p7 : Array ℕ := #[0x4103081430700041030814307102450b00041030814307102450b, 0x814307102450b00041030814307102450b00041030814307102450b, 0x41030814307102450b183470f20449132854b173064d1b0004103, 0x41030814307102450b183470f2044913000410300041030814307, 0x3874f1f00041030004103081430700041030814307102450b0004103, 0x3064d1b00041030814307102450b183470f20449132854b173064d1b, 0x3064d1b3874f1f00041030814307102450b183470f20449132854b17, 0x102450b183470f00041030814307102450b183470f20449132854b17, 0x2854b170004103081430700041030004103081430700041030814307, 0x20449132854b173064d1b00041030814307102450b183470f2044913, 0x20449132854b173064d1b3874f1f00041030814307102450b183470f, 0x2854b173064d1b3874f1f408512300041030814307102450b183470f, 0x41030814307000410300041030814307102450b183470f2044913, 0x814307102450b183470f204491300041030814307102450b183470f, 0x183470f00041030814307000410300041030814307102450b0004103, 0x20449132854b1700041030814307102450b00041030814307102450b, 0x814307102450b183470f204491300041030814307102450b183470f, 0x489532750a552b58b572f00041030814307102450b00041030004103, 0x814307102450b183470f20449132854b173064d1b3874f1f4085123, 0x3874f1f000410300041030814307102450b183470f20449130004103, 0x410300041030814307102450b183470f20449132854b173064d1b, 0x41030814307102450b00041030814307102450b183470f2044913, 0x2854b173064d1b3874f1f4085123489532700041030814307102450b, 0x41030814307102450b00041030814307102450b183470f2044913]

private def w3p8 : Array ℕ := #[0x3064d1b3874f1f408512300041030814307102450b00041030814307, 0x814307000410300041030814307102450b183470f20449132854b17, 0x102450b183470f20449132854b173064d1b3874f1f40851230004103, 0x4103081430700041030814307102450b183470f00041030814307, 0x102450b00041030814307102450b00041030814307102450b183470f, 0x102450b183470f204491300041030814307102450b00041030814307, 0x4103081430700041030814307102450b183470f00041030814307, 0x3874f1f4085123489532750a552b58b572f00041030814307102450b, 0x2854b1700041030814307102450b183470f20449132854b173064d1b, 0x3874f1f4085123489532700041030814307102450b183470f2044913, 0x68d5b3700041030814307102450b183470f20449132854b173064d1b, 0x2854b173064d1b3874f1f4085123489532750a552b58b572f60c5933, 0x814307102450b000410300041030814307102450b183470f2044913, 0x102450b183470f20449132854b173064d1b000410308143070004103, 0x489532700041030814307102450b0004103081430700041030814307, 0x814307102450b183470f20449132854b173064d1b3874f1f4085123, 0x814307102450b00041030814307102450b183470f20449130004103, 0x41030814307102450b183470f00041030814307102450b0004103, 0x183470f20449132854b173064d1b3874f1f4085123489532750a552b, 0x102450b00041030814307102450b183470f00041030814307102450b, 0x102450b183470f204491300041030814307102450b00041030814307, 0x20449132854b173064d1b3874f1f4085123000410300041030814307, 0x814307102450b0004103081430700041030814307102450b183470f, 0x41030004103081430700041030814307102450b183470f0004103]

private def w3p9 : Array ℕ := #[0x814307102450b183470f20449132854b173064d1b3874f1f4085123, 0x102450b00041030004103081430700041030814307102450b0004103, 0x183470f20449132854b173064d1b0004103081430700041030814307, 0x41030814307102450b0004103081430700041030814307102450b, 0x102450b183470f20449132854b173064d1b3874f1f40851230004103, 0x41030814307102450b183470f20449132854b1700041030814307, 0x20449132854b1700041030814307102450b183470f20449132854b17, 0x2854b173064d1b0004103081430700041030814307102450b183470f, 0x102450b183470f204491300041030814307102450b183470f2044913, 0x183470f20449132854b1700041030814307000410300041030814307, 0x2854b173064d1b3874f1f4085123000410300041030814307102450b, 0x183470f20449132854b1700041030814307102450b183470f2044913, 0x814307102450b183470f20449132854b1700041030814307102450b, 0x68d5b3770e5d3b00041030814307102450b183470f20449130004103, 0x2854b173064d1b3874f1f4085123489532750a552b58b572f60c5933, 0x3874f1f4085123489532700041030814307102450b183470f2044913, 0x81430700041030814307102450b183470f20449132854b173064d1b, 0x41030814307102450b183470f20449132854b173064d1b0004103, 0x814307102450b183470f0004103081430700041030814307102450b, 0x102450b00041030814307102450b183470f20449132854b170004103, 0x41030814307102450b183470f20449132854b1700041030814307, 0x3064d1b3874f1f000410300041030814307102450b00041030814307, 0x50a552b000410300041030814307102450b183470f20449132854b17, 0x102450b183470f20449132854b173064d1b3874f1f40851234895327]

private def w3p10 : Array ℕ := #[0x183470f2044913000410300041030814307000410300041030814307, 0x20449132854b173064d1b3874f1f000410300041030814307102450b, 0x60c593368d5b3770e5d3b78f5f3f00041030814307102450b183470f, 0x20449132854b173064d1b3874f1f4085123489532750a552b58b572f, 0x3874f1f4085123489532750a552b00041030814307102450b183470f, 0x102450b00041030814307102450b183470f20449132854b173064d1b, 0x814307102450b183470f20449132854b17000410300041030814307, 0x20449132854b170004103081430700041030814307102450b0004103, 0x58b572f00041030814307102450b00041030814307102450b183470f, 0x183470f20449132854b173064d1b3874f1f4085123489532750a552b, 0x102450b183470f20449132854b173064d1b00041030814307102450b, 0x3064d1b00041030814307102450b183470f204491300041030814307, 0x20449132854b1700041030814307102450b183470f20449132854b17, 0x2854b1700041030814307102450b00041030814307102450b183470f, 0x102450b183470f204491300041030814307102450b183470f2044913, 0x41030814307102450b00041030814307000410300041030814307, 0x102450b00041030814307102450b183470f20449132854b173064d1b, 0x102450b183470f204491300041030814307102450b00041030814307, 0x41030814307102450b183470f20449132854b1700041030814307, 0x58b572f60c593300041030814307102450b183470f20449130004103, 0x183470f20449132854b173064d1b3874f1f4085123489532750a552b, 0x814307102450b183470f20449132854b1700041030814307102450b, 0x814307102450b183470f20449132854b173064d1b3874f1f0004103, 0x410300041030814307102450b0004103081430700041030004103]

private def w3p11 : Array ℕ := #[0x60c593368d5b3770e5d3b00041030814307102450b183470f2044913, 0x20449132854b173064d1b3874f1f4085123489532750a552b58b572f, 0x410300041030814307102450b00041030814307102450b183470f, 0x3064d1b3874f1f408512300041030814307102450b183470f2044913, 0x20449132854b1700041030814307102450b183470f20449132854b17, 0x102450b183470f2044913000410300041030814307102450b183470f, 0x3874f1f408512300041030814307102450b183470f00041030814307, 0x81430700041030814307102450b183470f20449132854b173064d1b, 0x183470f00041030814307102450b00041030814307102450b0004103, 0x183470f20449132854b173064d1b3874f1f00041030814307102450b, 0x814307102450b183470f2044913000410300041030814307102450b, 0x41030814307102450b00041030814307102450b00041030004103, 0x41030814307102450b183470f20449132854b1700041030814307, 0x3874f1f408512300041030814307102450b183470f20449130004103, 0x3064d1b00041030814307102450b183470f20449132854b173064d1b, 0x814307102450b00041030814307102450b183470f20449132854b17, 0x102450b183470f20449132854b173064d1b000410308143070004103, 0x2854b173064d1b3874f1f00041030004103081430700041030814307, 0x814307102450b183470f00041030814307102450b183470f2044913, 0x814307102450b183470f20449132854b17000410308143070004103, 0x102450b183470f20449132854b1700041030814307102450b0004103, 0x41030814307102450b183470f20449132854b1700041030814307, 0x814307102450b183470f20449132854b173064d1b3874f1f4085123, 0x183470f20449132854b17000410300041030814307102450b0004103]

private def w3p12 : Array ℕ := #[0x489532750a552b00041030814307102450b00041030814307102450b, 0x814307102450b183470f20449132854b173064d1b3874f1f4085123, 0x41030814307102450b183470f20449132854b173064d1b0004103, 0x41030814307102450b183470f2044913000410300041030814307, 0x204491300041030814307102450b183470f20449132854b173064d1b, 0x183470f00041030814307102450b00041030814307102450b183470f, 0x4103081430700041030814307102450b00041030814307102450b, 0x102450b000410300041030814307102450b183470f20449132854b17, 0x102450b183470f204491300041030814307102450b00041030814307, 0x814307102450b183470f20449132854b173064d1b00041030814307, 0x2854b173064d1b3874f1f40851230004103000410308143070004103, 0x2854b173064d1b3874f1f00041030814307102450b183470f2044913, 0x41030814307000410300041030814307102450b183470f2044913, 0x20449132854b173064d1b3874f1f408512300041030814307102450b, 0x3064d1b3874f1f4085123489532700041030814307102450b183470f, 0x2081840a1838800041030814307102450b183470f20449132854b17]

private def w3p (i : ℕ) : ℕ :=
  let j := i/24
  ((if j < 6 then (if j < 3 then (if j < 1 then w3p0 else (if j < 2 then w3p1 else w3p2)) else (if j < 4 then w3p3 else (if j < 5 then w3p4 else w3p5))) else (if j < 9 then (if j < 7 then w3p6 else (if j < 8 then w3p7 else w3p8)) else (if j < 11 then (if j < 10 then w3p9 else w3p10) else (if j < 12 then w3p11 else w3p12)))))[i%24]?.getD 0

def gap3 (n : ℕ) : ℕ := if n<9728 then (w3p (n/32) >>> (7*(n%32)))%128 else 0

private def linked3 (n : ℕ) : Bool := gap3 n == 0 || (!okMod4 3 n && gap3 n == gap3 (n+1)+1)

set_option maxRecDepth 4096 in
private def c3_0 : RowCertificate linked3 0 128 :=
  ⟨rowBlock_sound linked3 128 0 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_128 : RowCertificate linked3 128 256 :=
  ⟨rowBlock_sound linked3 128 128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_256 : RowCertificate linked3 256 384 :=
  ⟨rowBlock_sound linked3 128 256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_384 : RowCertificate linked3 384 512 :=
  ⟨rowBlock_sound linked3 128 384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_512 : RowCertificate linked3 512 640 :=
  ⟨rowBlock_sound linked3 128 512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_640 : RowCertificate linked3 640 768 :=
  ⟨rowBlock_sound linked3 128 640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_768 : RowCertificate linked3 768 896 :=
  ⟨rowBlock_sound linked3 128 768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_896 : RowCertificate linked3 896 1024 :=
  ⟨rowBlock_sound linked3 128 896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_1024 : RowCertificate linked3 1024 1152 :=
  ⟨rowBlock_sound linked3 128 1024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_1152 : RowCertificate linked3 1152 1280 :=
  ⟨rowBlock_sound linked3 128 1152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_1280 : RowCertificate linked3 1280 1408 :=
  ⟨rowBlock_sound linked3 128 1280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_1408 : RowCertificate linked3 1408 1536 :=
  ⟨rowBlock_sound linked3 128 1408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_1536 : RowCertificate linked3 1536 1664 :=
  ⟨rowBlock_sound linked3 128 1536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_1664 : RowCertificate linked3 1664 1792 :=
  ⟨rowBlock_sound linked3 128 1664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_1792 : RowCertificate linked3 1792 1920 :=
  ⟨rowBlock_sound linked3 128 1792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_1920 : RowCertificate linked3 1920 2048 :=
  ⟨rowBlock_sound linked3 128 1920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_2048 : RowCertificate linked3 2048 2176 :=
  ⟨rowBlock_sound linked3 128 2048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_2176 : RowCertificate linked3 2176 2304 :=
  ⟨rowBlock_sound linked3 128 2176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_2304 : RowCertificate linked3 2304 2432 :=
  ⟨rowBlock_sound linked3 128 2304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_2432 : RowCertificate linked3 2432 2560 :=
  ⟨rowBlock_sound linked3 128 2432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_2560 : RowCertificate linked3 2560 2688 :=
  ⟨rowBlock_sound linked3 128 2560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_2688 : RowCertificate linked3 2688 2816 :=
  ⟨rowBlock_sound linked3 128 2688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_2816 : RowCertificate linked3 2816 2944 :=
  ⟨rowBlock_sound linked3 128 2816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_2944 : RowCertificate linked3 2944 3072 :=
  ⟨rowBlock_sound linked3 128 2944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_3072 : RowCertificate linked3 3072 3200 :=
  ⟨rowBlock_sound linked3 128 3072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_3200 : RowCertificate linked3 3200 3328 :=
  ⟨rowBlock_sound linked3 128 3200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_3328 : RowCertificate linked3 3328 3456 :=
  ⟨rowBlock_sound linked3 128 3328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_3456 : RowCertificate linked3 3456 3584 :=
  ⟨rowBlock_sound linked3 128 3456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_3584 : RowCertificate linked3 3584 3712 :=
  ⟨rowBlock_sound linked3 128 3584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_3712 : RowCertificate linked3 3712 3840 :=
  ⟨rowBlock_sound linked3 128 3712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_3840 : RowCertificate linked3 3840 3968 :=
  ⟨rowBlock_sound linked3 128 3840 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_3968 : RowCertificate linked3 3968 4096 :=
  ⟨rowBlock_sound linked3 128 3968 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_4096 : RowCertificate linked3 4096 4224 :=
  ⟨rowBlock_sound linked3 128 4096 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_4224 : RowCertificate linked3 4224 4352 :=
  ⟨rowBlock_sound linked3 128 4224 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_4352 : RowCertificate linked3 4352 4480 :=
  ⟨rowBlock_sound linked3 128 4352 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_4480 : RowCertificate linked3 4480 4608 :=
  ⟨rowBlock_sound linked3 128 4480 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_4608 : RowCertificate linked3 4608 4736 :=
  ⟨rowBlock_sound linked3 128 4608 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_4736 : RowCertificate linked3 4736 4864 :=
  ⟨rowBlock_sound linked3 128 4736 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_4864 : RowCertificate linked3 4864 4992 :=
  ⟨rowBlock_sound linked3 128 4864 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_4992 : RowCertificate linked3 4992 5120 :=
  ⟨rowBlock_sound linked3 128 4992 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_5120 : RowCertificate linked3 5120 5248 :=
  ⟨rowBlock_sound linked3 128 5120 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_5248 : RowCertificate linked3 5248 5376 :=
  ⟨rowBlock_sound linked3 128 5248 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_5376 : RowCertificate linked3 5376 5504 :=
  ⟨rowBlock_sound linked3 128 5376 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_5504 : RowCertificate linked3 5504 5632 :=
  ⟨rowBlock_sound linked3 128 5504 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_5632 : RowCertificate linked3 5632 5760 :=
  ⟨rowBlock_sound linked3 128 5632 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_5760 : RowCertificate linked3 5760 5888 :=
  ⟨rowBlock_sound linked3 128 5760 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_5888 : RowCertificate linked3 5888 6016 :=
  ⟨rowBlock_sound linked3 128 5888 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_6016 : RowCertificate linked3 6016 6144 :=
  ⟨rowBlock_sound linked3 128 6016 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_6144 : RowCertificate linked3 6144 6272 :=
  ⟨rowBlock_sound linked3 128 6144 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_6272 : RowCertificate linked3 6272 6400 :=
  ⟨rowBlock_sound linked3 128 6272 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_6400 : RowCertificate linked3 6400 6528 :=
  ⟨rowBlock_sound linked3 128 6400 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_6528 : RowCertificate linked3 6528 6656 :=
  ⟨rowBlock_sound linked3 128 6528 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_6656 : RowCertificate linked3 6656 6784 :=
  ⟨rowBlock_sound linked3 128 6656 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_6784 : RowCertificate linked3 6784 6912 :=
  ⟨rowBlock_sound linked3 128 6784 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_6912 : RowCertificate linked3 6912 7040 :=
  ⟨rowBlock_sound linked3 128 6912 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_7040 : RowCertificate linked3 7040 7168 :=
  ⟨rowBlock_sound linked3 128 7040 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_7168 : RowCertificate linked3 7168 7296 :=
  ⟨rowBlock_sound linked3 128 7168 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_7296 : RowCertificate linked3 7296 7424 :=
  ⟨rowBlock_sound linked3 128 7296 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_7424 : RowCertificate linked3 7424 7552 :=
  ⟨rowBlock_sound linked3 128 7424 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_7552 : RowCertificate linked3 7552 7680 :=
  ⟨rowBlock_sound linked3 128 7552 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_7680 : RowCertificate linked3 7680 7808 :=
  ⟨rowBlock_sound linked3 128 7680 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_7808 : RowCertificate linked3 7808 7936 :=
  ⟨rowBlock_sound linked3 128 7808 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_7936 : RowCertificate linked3 7936 8064 :=
  ⟨rowBlock_sound linked3 128 7936 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_8064 : RowCertificate linked3 8064 8192 :=
  ⟨rowBlock_sound linked3 128 8064 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_8192 : RowCertificate linked3 8192 8320 :=
  ⟨rowBlock_sound linked3 128 8192 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_8320 : RowCertificate linked3 8320 8448 :=
  ⟨rowBlock_sound linked3 128 8320 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_8448 : RowCertificate linked3 8448 8576 :=
  ⟨rowBlock_sound linked3 128 8448 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_8576 : RowCertificate linked3 8576 8704 :=
  ⟨rowBlock_sound linked3 128 8576 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_8704 : RowCertificate linked3 8704 8832 :=
  ⟨rowBlock_sound linked3 128 8704 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_8832 : RowCertificate linked3 8832 8960 :=
  ⟨rowBlock_sound linked3 128 8832 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_8960 : RowCertificate linked3 8960 9088 :=
  ⟨rowBlock_sound linked3 128 8960 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_9088 : RowCertificate linked3 9088 9216 :=
  ⟨rowBlock_sound linked3 128 9088 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_9216 : RowCertificate linked3 9216 9344 :=
  ⟨rowBlock_sound linked3 128 9216 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_9344 : RowCertificate linked3 9344 9472 :=
  ⟨rowBlock_sound linked3 128 9344 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_9472 : RowCertificate linked3 9472 9600 :=
  ⟨rowBlock_sound linked3 128 9472 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def c3_9600 : RowCertificate linked3 9600 9728 :=
  ⟨rowBlock_sound linked3 128 9600 (by decide +kernel)⟩

private theorem table3 : RowSpan linked3 0 9728 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join c3_0.checked c3_128.checked) (RowSpan.join c3_256.checked c3_384.checked)) (RowSpan.join (RowSpan.join c3_512.checked c3_640.checked) (RowSpan.join c3_768.checked (RowSpan.join c3_896.checked c3_1024.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join c3_1152.checked c3_1280.checked) (RowSpan.join c3_1408.checked (RowSpan.join c3_1536.checked c3_1664.checked))) (RowSpan.join (RowSpan.join c3_1792.checked c3_1920.checked) (RowSpan.join c3_2048.checked (RowSpan.join c3_2176.checked c3_2304.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join c3_2432.checked c3_2560.checked) (RowSpan.join c3_2688.checked c3_2816.checked)) (RowSpan.join (RowSpan.join c3_2944.checked c3_3072.checked) (RowSpan.join c3_3200.checked (RowSpan.join c3_3328.checked c3_3456.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join c3_3584.checked c3_3712.checked) (RowSpan.join c3_3840.checked (RowSpan.join c3_3968.checked c3_4096.checked))) (RowSpan.join (RowSpan.join c3_4224.checked c3_4352.checked) (RowSpan.join c3_4480.checked (RowSpan.join c3_4608.checked c3_4736.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join c3_4864.checked c3_4992.checked) (RowSpan.join c3_5120.checked c3_5248.checked)) (RowSpan.join (RowSpan.join c3_5376.checked c3_5504.checked) (RowSpan.join c3_5632.checked (RowSpan.join c3_5760.checked c3_5888.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join c3_6016.checked c3_6144.checked) (RowSpan.join c3_6272.checked (RowSpan.join c3_6400.checked c3_6528.checked))) (RowSpan.join (RowSpan.join c3_6656.checked c3_6784.checked) (RowSpan.join c3_6912.checked (RowSpan.join c3_7040.checked c3_7168.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join c3_7296.checked c3_7424.checked) (RowSpan.join c3_7552.checked c3_7680.checked)) (RowSpan.join (RowSpan.join c3_7808.checked c3_7936.checked) (RowSpan.join c3_8064.checked (RowSpan.join c3_8192.checked c3_8320.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join c3_8448.checked c3_8576.checked) (RowSpan.join c3_8704.checked (RowSpan.join c3_8832.checked c3_8960.checked))) (RowSpan.join (RowSpan.join c3_9088.checked c3_9216.checked) (RowSpan.join c3_9344.checked (RowSpan.join c3_9472.checked c3_9600.checked)))))))

private theorem gap3_step {n : ℕ} (h : 0<gap3 n) : okMod4 3 n=false ∧ gap3 n=gap3 (n+1)+1 := by
  have low : n<9728 := by by_contra! hx; simp [gap3,not_lt.mpr hx] at h
  have hl := table3 n (by omega) low
  simpa [linked3,Nat.ne_of_gt h] using hl

theorem reach3 {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) (n : ℕ) (hn : n≤p) : n+gap3 n≤p := by
  induction h : p-n generalizing n with
  | zero =>
    have he : n=p := by omega
    subst n
    by_cases hz : gap3 p=0
    · simp [hz]
    · have hc := (gap3_step (Nat.pos_of_ne_zero hz)).1
      simp [okMod4, hm, PrimeFilter.possiblePrime_prime p hp] at hc
  | succ d ih =>
    by_cases hz : gap3 n=0
    · simpa [hz] using hn
    · have hc := (gap3_step (Nat.pos_of_ne_zero hz)).2
      have next := ih (n+1) (by omega) (by omega)
      omega

end A340230.PrimeGapsMod4
end
section

namespace A340230.ExactEnumeration

private def select (key t : ℕ) (xs : List ℕ) : List ℕ := if t=key then xs else divisorChoices t

private theorem select_eq {k : ℕ} {xs : List ℕ} (hc : xs=divisorChoices k) (t : ℕ) : select k t xs=divisorChoices t := by
  unfold select; split <;> simp_all

private theorem list1 : [] = divisorChoices 1 := by decide +kernel

private theorem list2 : [2] = divisorChoices 2 := by decide +kernel

private theorem list3 : [3] = divisorChoices 3 := by decide +kernel

private theorem list4 : [2,4] = divisorChoices 4 := by decide +kernel

private theorem list6 : [2,3,6] = divisorChoices 6 := by decide +kernel

private theorem list8 : [2,4,8] = divisorChoices 8 := by decide +kernel

private theorem list9 : [3,9] = divisorChoices 9 := by decide +kernel

private theorem list12 : [2,3,4,6,12] = divisorChoices 12 := by decide +kernel

private theorem list16 : [2,4,8,16] = divisorChoices 16 := by decide +kernel

private theorem list18 : [2,3,6,9,18] = divisorChoices 18 := by decide +kernel

private theorem list24 : [2,3,4,6,8,12,24] = divisorChoices 24 := by decide +kernel

private theorem list32 : [2,4,8,16,32] = divisorChoices 32 := by decide +kernel

private theorem list36 : [2,3,4,6,9,12,18,36] = divisorChoices 36 := by decide +kernel

private theorem list48 : [2,3,4,6,8,12,16,24,48] = divisorChoices 48 := by decide +kernel

private theorem list64 : [2,4,8,16,32,64] = divisorChoices 64 := by decide +kernel

private theorem list72 : [2,3,4,6,8,9,12,18,24,36,72] = divisorChoices 72 := by decide +kernel

private theorem list96 : [2,3,4,6,8,12,16,24,32,48,96] = divisorChoices 96 := by decide +kernel

private theorem list128 : [2,4,8,16,32,64,128] = divisorChoices 128 := by decide +kernel

private theorem list144 : [2,3,4,6,8,9,12,16,18,24,36,48,72,144] = divisorChoices 144 := by decide +kernel

private theorem list192 : [2,3,4,6,8,12,16,24,32,48,64,96,192] = divisorChoices 192 := by decide +kernel

private theorem list256 : [2,4,8,16,32,64,128,256] = divisorChoices 256 := by decide +kernel

private theorem list288 : [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] = divisorChoices 288 := by decide +kernel

private theorem list384 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] = divisorChoices 384 := by decide +kernel

private theorem list512 : [2,4,8,16,32,64,128,256,512] = divisorChoices 512 := by decide +kernel

private theorem list576 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] = divisorChoices 576 := by decide +kernel

private theorem list768 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768] = divisorChoices 768 := by decide +kernel

private theorem list1152 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] = divisorChoices 1152 := by decide +kernel

private theorem list1536 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536] = divisorChoices 1536 := by decide +kernel

def fastChoices (t : ℕ) : List ℕ :=
  (if t<64 then (if t<12 then (if t<4 then (if t<2 then select 1 t [] else (if t<3 then select 2 t [2] else select 3 t [3])) else (if t<8 then (if t<6 then select 4 t [2,4] else select 6 t [2,3,6]) else (if t<9 then select 8 t [2,4,8] else select 9 t [3,9]))) else (if t<24 then (if t<16 then select 12 t [2,3,4,6,12] else (if t<18 then select 16 t [2,4,8,16] else select 18 t [2,3,6,9,18])) else (if t<36 then (if t<32 then select 24 t [2,3,4,6,8,12,24] else select 32 t [2,4,8,16,32]) else (if t<48 then select 36 t [2,3,4,6,9,12,18,36] else select 48 t [2,3,4,6,8,12,16,24,48])))) else (if t<288 then (if t<128 then (if t<72 then select 64 t [2,4,8,16,32,64] else (if t<96 then select 72 t [2,3,4,6,8,9,12,18,24,36,72] else select 96 t [2,3,4,6,8,12,16,24,32,48,96])) else (if t<192 then (if t<144 then select 128 t [2,4,8,16,32,64,128] else select 144 t [2,3,4,6,8,9,12,16,18,24,36,48,72,144]) else (if t<256 then select 192 t [2,3,4,6,8,12,16,24,32,48,64,96,192] else select 256 t [2,4,8,16,32,64,128,256]))) else (if t<576 then (if t<384 then select 288 t [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] else (if t<512 then select 384 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] else select 512 t [2,4,8,16,32,64,128,256,512])) else (if t<1152 then (if t<768 then select 576 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] else select 768 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768]) else (if t<1536 then select 1152 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] else select 1536 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536])))))

theorem fastChoices_eq (t : ℕ) : fastChoices t=divisorChoices t := by
  unfold fastChoices
  exact (if h : t<64 then by rw [if_pos h]; exact (if h : t<12 then by rw [if_pos h]; exact (if h : t<4 then by rw [if_pos h]; exact (if h : t<2 then by rw [if_pos h]; exact select_eq list1 t else by rw [if_neg h]; exact (if h : t<3 then by rw [if_pos h]; exact select_eq list2 t else by rw [if_neg h]; exact select_eq list3 t)) else by rw [if_neg h]; exact (if h : t<8 then by rw [if_pos h]; exact (if h : t<6 then by rw [if_pos h]; exact select_eq list4 t else by rw [if_neg h]; exact select_eq list6 t) else by rw [if_neg h]; exact (if h : t<9 then by rw [if_pos h]; exact select_eq list8 t else by rw [if_neg h]; exact select_eq list9 t))) else by rw [if_neg h]; exact (if h : t<24 then by rw [if_pos h]; exact (if h : t<16 then by rw [if_pos h]; exact select_eq list12 t else by rw [if_neg h]; exact (if h : t<18 then by rw [if_pos h]; exact select_eq list16 t else by rw [if_neg h]; exact select_eq list18 t)) else by rw [if_neg h]; exact (if h : t<36 then by rw [if_pos h]; exact (if h : t<32 then by rw [if_pos h]; exact select_eq list24 t else by rw [if_neg h]; exact select_eq list32 t) else by rw [if_neg h]; exact (if h : t<48 then by rw [if_pos h]; exact select_eq list36 t else by rw [if_neg h]; exact select_eq list48 t)))) else by rw [if_neg h]; exact (if h : t<288 then by rw [if_pos h]; exact (if h : t<128 then by rw [if_pos h]; exact (if h : t<72 then by rw [if_pos h]; exact select_eq list64 t else by rw [if_neg h]; exact (if h : t<96 then by rw [if_pos h]; exact select_eq list72 t else by rw [if_neg h]; exact select_eq list96 t)) else by rw [if_neg h]; exact (if h : t<192 then by rw [if_pos h]; exact (if h : t<144 then by rw [if_pos h]; exact select_eq list128 t else by rw [if_neg h]; exact select_eq list144 t) else by rw [if_neg h]; exact (if h : t<256 then by rw [if_pos h]; exact select_eq list192 t else by rw [if_neg h]; exact select_eq list256 t))) else by rw [if_neg h]; exact (if h : t<576 then by rw [if_pos h]; exact (if h : t<384 then by rw [if_pos h]; exact select_eq list288 t else by rw [if_neg h]; exact (if h : t<512 then by rw [if_pos h]; exact select_eq list384 t else by rw [if_neg h]; exact select_eq list512 t)) else by rw [if_neg h]; exact (if h : t<1152 then by rw [if_pos h]; exact (if h : t<768 then by rw [if_pos h]; exact select_eq list576 t else by rw [if_neg h]; exact select_eq list768 t) else by rw [if_neg h]; exact (if h : t<1536 then by rw [if_pos h]; exact select_eq list1152 t else by rw [if_neg h]; exact select_eq list1536 t)))))

theorem mem_fastChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ fastChoices (d*u) := fastChoices_eq (d*u) ▸ mem_divisorChoices d u hd hu

end A340230.ExactEnumeration
end
section

namespace A340230.PrimeScan
open ExactEnumeration

/-- The next admissible integer is known to lie at or before the next prime. -/
def walk (yes : ℕ → Bool) (cap e : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, lo =>
    let p := lo+PrimeGaps.gap lo
    if p^e≤cap then yes p && walk yes cap e fuel (p+1) else true

theorem walk_mem (yes : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (hf : p-lo<fuel) (hh : walk yes cap e fuel lo=true) : yes p=true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    have hx : x≤p := PrimeGaps.reach hp lo hl
    have he := (Nat.pow_le_pow_left hx e).trans hc
    change (if x^e≤cap then yes x && walk yes cap e fuel (x+1) else true)=true at hh
    rw [if_pos he,Bool.and_eq_true] at hh
    by_cases hxp : x=p
    · simpa [hxp] using hh.1
    · apply ih (x+1) (by omega) (by dsimp [x] at *; omega) hh.2

private theorem walk_mono (f g : ℕ → Bool) (fg : ∀ p, f p=true → g p=true)
    (cap e fuel lo : ℕ) (h : walk f cap e fuel lo=true) : walk g cap e fuel lo=true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    by_cases hc : x^e≤cap
    · simp only [walk,show (lo+PrimeGaps.gap lo)^e≤cap from hc, if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [walk,show ¬(lo+PrimeGaps.gap lo)^e≤cap from hc]

def branch (B : ℕ) (allowed reject : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then walk (fun p => let q := b*p^e; !allowed q || reject q) (B/b) e (B+1) lo else
    walk (fun p => next u (p+1) (b*p^e)) (B/b) (e+needed u) (B+1) lo

def tree (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t=1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t=1 then reject b else (fastChoices t).all fun d =>
      branch B allowed reject (tree B allowed reject known depth) t lo b d)

def empty (_ _ _ _ : ℕ) : Bool := false

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0<t := by
  induction c with
  | one => decide
  | step hp hl he tail ih => exact Nat.mul_pos (by omega) ih

private theorem tail_one {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have := count_pos tail
    have := Nat.mul_le_mul_left (e+1) this
    omega

theorem tree_sound (B : ℕ) (allowed reject : ℕ → Bool) (depth t lo n b : ℕ)
    (hb : 0<b) (c : DivisorChain lo t n) (bound : b*n≤B) (valid : allowed (b*n)=true)
    (h : tree B allowed reject empty depth t lo b=true) : reject (b*n)=true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [tree,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [tail_one c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [tree,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [tree,empty,Bool.false_or,if_neg hne,List.all_eq_true] at h
      have br := h (e+1) (mem_fastChoices (e+1) t (by omega) ht)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(needed t)≤u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ B/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans bound
      have pb : p ≤ B := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases hone : t=1
      · have hu := tail_one tail hone
        subst u
        simp only [Nat.mul_one] at bound valid ⊢
        simp only [branch,rest,Nat.add_sub_cancel,if_pos hone] at br
        have last : p^e ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using bound)
        have hh := walk_mem _ _ _ _ _ p hp hlp last (by omega) br
        simpa [valid] using hh
      · simp only [branch,rest,Nat.add_sub_cancel,if_neg hone] at br
        have hh := walk_mem _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using bound) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next

theorem expand (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, known d t lo b=true → tree B allowed reject empty d t lo b=true)
    (d t lo b : ℕ) (h : tree B allowed reject known d t lo b=true) :
    tree B allowed reject empty d t lo b=true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [tree,Bool.or_eq_true] at h
    simp only [tree,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [tree,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [tree,empty,Bool.false_or]
    by_cases ht : t=1
    · simpa only [if_pos ht] using (show reject b=true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e=1
      · simpa only [branch,if_pos hu] using hh
      · simp only [branch,if_neg hu] at hh ⊢
        exact walk_mono _ _ (fun p => ih _ _ _) _ _ _ _ hh


def walk1 (yes : ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, lo =>
    let p := lo+PrimeGapsMod4.gap1 lo
    if p≤cap then yes p && walk1 yes cap fuel (p+1) else true

theorem walk1_mem (yes : ℕ → Bool) (cap fuel lo p : ℕ) (hp : p.Prime) (hm : p % 4 = 1)
    (hl : lo≤p) (hc : p≤cap) (hf : p-lo<fuel) (hh : walk1 yes cap fuel lo=true) : yes p=true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    let x := lo+PrimeGapsMod4.gap1 lo
    have hx : x≤p := PrimeGapsMod4.reach1 hp hm lo hl
    have he : x≤cap := hx.trans hc
    change (if x≤cap then yes x && walk1 yes cap fuel (x+1) else true)=true at hh
    rw [if_pos he,Bool.and_eq_true] at hh
    by_cases hxp : x=p
    · simpa [hxp] using hh.1
    · apply ih (x+1) (by omega) (by dsimp [x] at *; omega) hh.2

def walk3 (yes : ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, lo =>
    let p := lo+PrimeGapsMod4.gap3 lo
    if p≤cap then yes p && walk3 yes cap fuel (p+1) else true

theorem walk3_mem (yes : ℕ → Bool) (cap fuel lo p : ℕ) (hp : p.Prime) (hm : p % 4 = 3)
    (hl : lo≤p) (hc : p≤cap) (hf : p-lo<fuel) (hh : walk3 yes cap fuel lo=true) : yes p=true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    let x := lo+PrimeGapsMod4.gap3 lo
    have hx : x≤p := PrimeGapsMod4.reach3 hp hm lo hl
    have he : x≤cap := hx.trans hc
    change (if x≤cap then yes x && walk3 yes cap fuel (x+1) else true)=true at hh
    rw [if_pos he,Bool.and_eq_true] at hh
    by_cases hxp : x=p
    · simpa [hxp] using hh.1
    · apply ih (x+1) (by omega) (by dsimp [x] at *; omega) hh.2

private theorem mod4_mul_eq_one {b p : ℕ} (h : (b * p) % 4 = 1) :
    (b % 4 = 1 ∧ p % 4 = 1) ∨ (b % 4 = 3 ∧ p % 4 = 3) := by
  have tab : ∀ x y : Fin 4, (x.val * y.val) % 4 = 1 →
      (x.val = 1 ∧ y.val = 1) ∨ (x.val = 3 ∧ y.val = 3) := by decide +kernel
  apply tab ⟨b % 4, Nat.mod_lt b (by decide)⟩ ⟨p % 4, Nat.mod_lt p (by decide)⟩
  simpa only [← Nat.mul_mod] using h

def branchHalf (B : ℕ) (allowed reject : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then
    if e=1 then
      if b%4 = 1 then
        walk1 (fun p => let q := b*p; !allowed q || reject q) (B/b) (B+1) lo
      else
        walk3 (fun p => let q := b*p; !allowed q || reject q) (B/b) (B+1) lo
    else
      walk (fun p => let q := b*p^e; !allowed q || reject q) (B/b) e (B+1) lo
  else
    walk (fun p => next u (p+1) (b*p^e)) (B/b) (e+needed u) (B+1) lo

def treeHalf (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t=1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t=1 then reject b else (fastChoices t).all fun d =>
      branchHalf B allowed reject (treeHalf B allowed reject known depth) t lo b d)

theorem treeHalf_sound (B : ℕ) (allowed reject : ℕ → Bool)
    (hmod4 : ∀ q, allowed q = true → q % 4 = 1) (depth t lo n b : ℕ)
    (hb : 0<b) (c : DivisorChain lo t n) (bound : b*n≤B) (valid : allowed (b*n)=true)
    (h : treeHalf B allowed reject empty depth t lo b=true) : reject (b*n)=true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [treeHalf,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [tail_one c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [treeHalf,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [treeHalf,empty,Bool.false_or,if_neg hne,List.all_eq_true] at h
      have br := h (e+1) (mem_fastChoices (e+1) t (by omega) ht)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(needed t)≤u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ B/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans bound
      have pb : p ≤ B := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases hone : t=1
      · have hu := tail_one tail hone
        subst u
        simp only [Nat.mul_one] at bound valid ⊢
        simp only [branchHalf,rest,Nat.add_sub_cancel,if_pos hone] at br
        have last : p^e ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using bound)
        by_cases he1 : e=1
        · rw [if_pos he1] at br
          subst e
          simp only [pow_one] at valid last ⊢
          have hbp4 := hmod4 (b*p) valid
          rcases mod4_mul_eq_one hbp4 with ⟨hb1, hp1⟩ | ⟨hb3, hp3⟩
          · rw [if_pos hb1] at br
            have hh := walk1_mem _ _ _ _ p hp hp1 hlp last (by omega) br
            simpa [valid] using hh
          · rw [if_neg (by omega : b % 4 ≠ 1)] at br
            have hh := walk3_mem _ _ _ _ p hp hp3 hlp last (by omega) br
            simpa [valid] using hh
        · rw [if_neg he1] at br
          have hh := walk_mem _ _ _ _ _ p hp hlp last (by omega) br
          simpa [valid] using hh
      · simp only [branchHalf,rest,Nat.add_sub_cancel,if_neg hone] at br
        have hh := walk_mem _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using bound) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next

theorem expandHalf (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, known d t lo b=true → treeHalf B allowed reject empty d t lo b=true)
    (d t lo b : ℕ) (h : treeHalf B allowed reject known d t lo b=true) :
    treeHalf B allowed reject empty d t lo b=true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [treeHalf,Bool.or_eq_true] at h
    simp only [treeHalf,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [treeHalf,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [treeHalf,empty,Bool.false_or]
    by_cases ht : t=1
    · simpa only [if_pos ht] using (show reject b=true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e=1
      · simpa only [branchHalf,if_pos hu] using hh
      · simp only [branchHalf,if_neg hu] at hh ⊢
        exact walk_mono _ _ (fun p => ih _ _ _) _ _ _ _ hh
end A340230.PrimeScan
end
section

namespace A340230.ReducedRuns
open SquarefulTrees

def reject (f : SquarefulTrees.Family) (K q : ℕ) : Bool := match f with
  | .left => ReducedCheck.alone (q-6) K 6
  | .right => ReducedCheck.alone (q-5) K 5
  | .paired => ReducedCheck.paired (q-6) K
  | .half => ReducedCheck.alone (2*q-6) K 6

def subtree (f : SquarefulTrees.Family) (K : ℕ) (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  PrimeScan.tree (bound f) (allowed f) (reject f K) hint

def search (f : SquarefulTrees.Family) (K : ℕ) := subtree f K PrimeScan.empty 12 (divisorCount f K) (lower f) 1

theorem search_sound {f : SquarefulTrees.Family} {K q : ℕ} (hq : 0<q) (small : q≤bound f)
    (ht : q.divisors.card=divisorCount f K) (hlo : ∀ p, p.Prime → p∣q → lower f≤p)
    (hres : allowed f q=true) (checked : search f K=true) : reject f K q=true := by
  have c := divisorChain_of_pos q (lower f) (by omega) hlo
  rw [ht] at c
  simpa using PrimeScan.tree_sound (bound f) (allowed f) (reject f K) 12 (divisorCount f K)
    (lower f) q 1 (by decide) c (by simpa using small) (by simpa using hres) checked

end A340230.ReducedRuns
end
section

namespace A340230.ReducedRuns
open PrimePower

/-- A tree state packs a depth, a divisor count, the lower prime and the prefix product. -/
def packedCheck (f : SquarefulTrees.Family) (K : ℕ) (known : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  subtree f K known (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

def hit (atRow index : ℕ → ℕ) (size d t l b : ℕ) : Bool :=
  let i := index b
  let x := atRow i
  decide (i<size) && x%16 == d && x/16%2048 == t && x/32768%32768 == l && x/1073741824 == b

theorem hit_sound (f : SquarefulTrees.Family) (K : ℕ) (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheck f K PrimeScan.empty (atRow i)) 0 size)
    (d t l b : ℕ) (h : hit atRow index size d t l b=true) : subtree f K PrimeScan.empty d t l b=true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheck,hd,ht,hl,hb] using hrow

end A340230.ReducedRuns
end
namespace A340230.CompositeRuns
abbrev Counts (m K : ℕ) : Prop := ∀ i < 7, (m+i).divisors.card=2^i*K
end A340230.CompositeRuns
namespace A340230.HalfSplit
open PrimePower ReducedRuns CompositeRuns
open OMA.S_oeis_a340230

def allowedHalf (q : ℕ) : Bool :=
  q % 4 == 1 &&
  (q % 16 != 9 &&
  (q % 64 != 33 &&
  (let p := (q - 3) / 2
   PrimeFilter.possiblePrime p &&
   ((decide (p ≤ 4093) || p.gcd (SmallSquarefreeMasks.value 3) == 1) &&
    (decide (p ≤ 65521) || p.gcd (SmallSquarefreeMasks.value 5) == 1)))))

private theorem allowedHalf_mod4 (q : ℕ) (h : allowedHalf q = true) : q % 4 = 1 := by
  unfold allowedHalf at h
  exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).1

private theorem mask_coprime {p : ℕ} (hp : p.Prime) (i : Fin 6) :
    (decide (p ≤ SmallSquarefreeMasks.cut i) || p.gcd (SmallSquarefreeMasks.value i) == 1) = true := by
  by_cases h : p ≤ SmallSquarefreeMasks.cut i
  · simp [h]
  · have hno : ¬ p ∣ SmallSquarefreeMasks.value i := by
      rw [SmallSquarefreeMasks.value_eq_primorial]
      exact fun hd => h (hp.dvd_primorial_iff.mp hd)
    have hcop : p.gcd (SmallSquarefreeMasks.value i) = 1 := hp.coprime_iff_not_dvd.mpr hno
    simp [h, hcop]

def subtreeHalf (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  PrimeScan.treeHalf (SquarefulTrees.bound .half) allowedHalf (reject .half 6) hint

def packedCheckHalf (known : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  subtreeHalf known (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

theorem hitHalf_sound (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheckHalf PrimeScan.empty (atRow i)) 0 size)
    (d t l b : ℕ) (h : hit atRow index size d t l b=true) :
    subtreeHalf PrimeScan.empty d t l b=true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheckHalf,hd,ht,hl,hb] using hrow

def exponents : List ℕ := [0,1,2,3,5,7,11,15]

def checkedState (e : ℕ) : Bool :=
  subtreeHalf PrimeScan.empty (if e = 0 then 12 else 11) (192 / (e+1)) 6 (5^e)

private theorem exponents_of_small (e : Fin 16) (h : e.val + 1 ∣ 192) :
    e.val ∈ exponents := by
  revert h; exact (by decide +kernel : ∀ i : Fin 16, i.val + 1 ∣ 192 → i.val ∈ exponents) e

private theorem state_sound {q : ℕ} (pos : 0 < q) (ub : q ≤ 106768415253)
    (cnt : q.divisors.card = 192) (lower : ∀ p, Nat.Prime p → p ∣ q → 5 ≤ p)
    (allowed : allowedHalf q = true)
    (checks : q.factorization 5 ∈ exponents → checkedState (q.factorization 5) = true) :
    reject .half 6 q = true := by
  let e := q.factorization 5
  let s := q / 5^e
  have hp : Nat.Prime 5 := by decide
  have eq : 5^e * s = q := Nat.ordProj_mul_ordCompl_eq_self q 5
  have ps : 0 < s := Nat.ordCompl_pos 5 pos.ne'
  have cop : ¬ 5 ∣ s := Nat.not_dvd_ordCompl hp pos.ne'
  have hc := ((Nat.coprime_ordCompl hp pos.ne').pow_left (q.factorization 5)).card_divisors_mul
  rw [show ((5:ℕ) ^ q.factorization 5) * (q / 5 ^ q.factorization 5) = q from eq,
      Nat.divisors_prime_pow hp,cnt] at hc
  have mult : (e+1)*s.divisors.card=192 := by simpa [e,s] using hc.symm
  have ubE : e < 16 := by
    by_contra! big
    have bad := (Nat.pow_le_pow_right (by decide : 0 < 5) big).trans
      ((Nat.le_mul_of_pos_right (5^e) ps).trans (eq.le.trans ub))
    norm_num at bad
  have ok := checks (exponents_of_small ⟨e,ubE⟩ ⟨_,mult.symm⟩)
  have sc : s.divisors.card = 192 / (e+1) := by
    rw [←mult, Nat.mul_div_cancel_left _ (by positivity)]
  have sd : s ∣ q := eq ▸ dvd_mul_left _ _
  have chain := divisorChain_of_pos s 6 ps.ne' (by
    intro p pp divides
    have lo := lower p pp (divides.trans sd)
    by_contra! low
    have : p = 5 := by omega
    subst p
    exact cop divides)
  rw [sc] at chain
  have val := PrimeScan.treeHalf_sound (SquarefulTrees.bound .half) allowedHalf
    (reject .half 6) allowedHalf_mod4 (if e=0 then 12 else 11) (192/(e+1)) 6 s (5^e) (by positivity)
    chain (by simpa [eq,SquarefulTrees.bound] using ub) (by simpa [eq] using allowed) ok
  simpa only [eq] using val

theorem four_prime {p : ℕ} (hp : p.Prime) (odd : Odd p) (small : 4*p<213536830501)
    (h : Counts (4*p) 6) (checks : (2*p+3).factorization 5 ∈ exponents → checkedState ((2*p+3).factorization 5) = true) : False := by
  let q := 2*p+3
  have qodd : ¬2∣q := by dsimp [q]; omega
  have eq : 2*q=4*p+6 := by dsimp [q]; omega
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr qodd).card_divisors_mul
  have h6 := h 6 (by decide)
  rw [eq,h6,show (2:ℕ).divisors.card=2 by decide] at hc
  have ht : q.divisors.card=192 := by omega
  have p3 : p≠3 := by
    rintro rfl
    have bad := h 1 (by decide)
    exact (by decide +kernel : (4*3+1:ℕ).divisors.card≠2^1*6) bad
  have nr : ¬3∣q := by
    intro hq
    have hd : 3∣2*p := (Nat.dvd_add_left (dvd_refl 3)).mp hq
    have hdp := (Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide)
    rcases (Nat.dvd_prime hp).mp hdp with h1 | h1 <;> omega
  have lower (r : ℕ) (hr : r.Prime) (hd : r∣q) : 5≤r := by
    by_contra! smallr
    have rh := hr.two_le
    interval_cases r <;> first | exact qodd hd | exact nr hd | norm_num at hr
  have h4 := h 4 (by decide)
  have hne16 : q % 16 ≠ 9 := by
    intro hq16
    let u := (p + 1) / 4
    have hu_odd : ¬ 2 ∣ u := by dsimp [q, u] at hq16 ⊢; omega
    have hu_eq : 16 * u = 4 * p + 4 := by dsimp [q, u] at hq16 ⊢; omega
    have hc4 := ((Nat.prime_two.coprime_iff_not_dvd.mpr hu_odd).pow_left 4).card_divisors_mul
    rw [show (2 : ℕ) ^ 4 = 16 by decide] at hc4
    rw [hu_eq, h4, show (16 : ℕ).divisors.card = 5 by decide] at hc4
    omega
  have hne64 : q % 64 ≠ 33 := by
    intro hq64
    let u := (p + 1) / 16
    have hu_odd : ¬ 2 ∣ u := by dsimp [q, u] at hq64 ⊢; omega
    have hu_eq : 64 * u = 4 * p + 4 := by dsimp [q, u] at hq64 ⊢; omega
    have hc6 := ((Nat.prime_two.coprime_iff_not_dvd.mpr hu_odd).pow_left 6).card_divisors_mul
    rw [show (2 : ℕ) ^ 6 = 64 by decide] at hc6
    rw [hu_eq, h4, show (64 : ℕ).divisors.card = 7 by decide] at hc6
    omega
  have hq4 : (q % 4 == 1) = true := by
    obtain ⟨v,hv⟩ := odd
    simp only [beq_iff_eq]; dsimp [q]; omega
  have hq16 : (q % 16 != 9) = true := by simp [hne16]
  have hq64 : (q % 64 != 33) = true := by simp [hne64]
  have hqp : (q - 3) / 2 = p := by dsimp [q]; omega
  have hpp : PrimeFilter.possiblePrime p = true := PrimeFilter.possiblePrime_prime p hp
  have hcut3 : SmallSquarefreeMasks.cut 3 = 4093 := by decide
  have hcut5 : SmallSquarefreeMasks.cut 5 = 65521 := by decide
  have hm3 : (decide (p ≤ 4093) || p.gcd (SmallSquarefreeMasks.value 3) == 1) = true := by
    simpa only [hcut3] using mask_coprime hp 3
  have hm5 : (decide (p ≤ 65521) || p.gcd (SmallSquarefreeMasks.value 5) == 1) = true := by
    simpa only [hcut5] using mask_coprime hp 5
  have hr : allowedHalf q = true := by
    change (q % 4 == 1 && (q % 16 != 9 && (q % 64 != 33 &&
      (PrimeFilter.possiblePrime ((q - 3) / 2) &&
      ((decide ((q - 3) / 2 ≤ 4093) || ((q - 3) / 2).gcd (SmallSquarefreeMasks.value 3) == 1) &&
       (decide ((q - 3) / 2 ≤ 65521) || ((q - 3) / 2).gcd (SmallSquarefreeMasks.value 5) == 1)))))) = true
    rw [hqp]
    simp only [hq4, hq16, hq64, hpp, hm3, hm5, Bool.and_self]
  have a := state_sound (q:=q) (by dsimp [q]; omega)
    (by dsimp [q]; omega) ht lower hr checks
  change ReducedCheck.alone (2*q-6) 6 6=true at a
  rw [eq,Nat.add_sub_cancel,ReducedCheck.alone_false (by have := hp.pos; omega) h] at a
  exact Bool.noConfusion a

theorem four_prime_lower (p : ℕ)
    (hp : p.Prime) (ho : Odd p) (checks : (2*p+3).factorization 5 ∈ exponents → checkedState ((2*p+3).factorization 5) = true) (run : Counts (4*p) (4*p).divisors.card) :
    213536830501 ≤ 4*p := by
  have notTwo : ¬2 ∣ p := by obtain ⟨a,ha⟩ := ho; omega
  have cop : Nat.Coprime 4 p := (Nat.prime_two.coprime_iff_not_dvd.mpr notTwo).pow_left 2
  have counts := cop.card_divisors_mul
  have second : p.divisors.card = 2 := by simp [hp.divisors,ne_of_lt hp.one_lt]
  rw [show (4 : ℕ).divisors.card = 3 by decide,second] at counts
  change (4*p).divisors.card = 6 at counts
  by_contra! small
  exact four_prime hp ho small (show Counts (4*p) 6 from counts ▸ run) checks

end A340230.HalfSplit

namespace A340230.HalfSplit
open ReducedRuns PrimePower

private def baseW0 : Array ℕ := #[0x1500400c00c8,0x3d0040100109,0x71bc0040130026,0xd37d00401b0026,0x1670200400c0037,0x1d1a600400f0037,0x7600c00700c9,0x24c500c01f0047,0x32bc00c02d0047,0xf3c0140150047,0x312e0140250047,0x9e1b0140070038,0x320460140790026,0x9301c00c0067,0x1ab01c0100088,0x4dc0801c09f0026,0x9d10e01c00c0027,0xcbb8a01c00f0027,0xf402401e0088,0x220a0240160048,0x462202401b0047,0x2f86d0240730026,0xe702c00c0088,0x29f02c0100088,0x3488302c0a60026,0x3bdd102c0720026,0x3f0f302c07e0026,0x4bbfa02c0810026,0x14022202c00f0027,0x1203401000c8,0x11103400c0067,0x19c60340370047]

private def baseW1 : Array ℕ := #[0x123b1a03400c0027,0x17a56e03400f0027,0x4e203c0130088,0xb1d03c0180047,0x161c03c00a0089,0xc89b03c0280026,0x2632c03c0870026,0x2ec0703c0610026,0x1a71ab03c0130027,0x23b85603c0100027,0x2780440150088,0x40d0440100088,0x11820440420047,0x26900440100048,0x31800440280047,0x1e0b60440360026,0x3e30c04406a0026,0x17d72204400c0027,0x1e404c0090089,0x3a14104c0cd0026,0x2900b204c0100027,0x105400a0189,0x33a0540070068,0x93e0540100047,0x117205400c0047,0x1016305401f0026,0x1632405402d0026,0x280e20540610026,0x499c70540930026,0x9905c0130088,0x16b05c0160067,0x1e305c00c0088]

private def baseW2 : Array ℕ := #[0x88705c0090068,0x26be05c0330047,0x1e06401600c8,0x1630640180067,0x132906402a0047,0x1c0c0640390047,0x21a206401e0047,0xf31b0640360026,0x132450640100048,0x2590906405b0026,0x3712406c0ae0026,0xdc40740340047,0x1cf807c0160047,0x286507c0130047,0xae3407c0090048,0x5120840070089,0x2095708404f0026,0x25d8f0840630026,0x15e08c00a0068,0xbe508c02d0047,0x117b08c00f0047,0x1c7008c0220047,0x1584208c0250026,0x1a67608c0370026,0x3410708c0880026,0x19f20940240047,0x2682109c04f0026,0xb0a400a00c8,0x11b0ac0070089,0xb540b40100047,0x1bbc0b400f0047,0x3e9db0b40700026]

private def baseW3 : Array ℕ := #[0x490ca0b408b0026,0x8270bc01f0047,0x10880bc00f0047,0x12ae0bc0280047,0x1030c401b0067,0x2070c40130088,0xefa0c400a0047,0x1d730c40180047,0x37270c40180047,0x169f30c40370026,0x50b0cc0160088,0xb5f0cc00c0089,0x6480d40180047,0xcfb0d40160047,0x12b90d40220047,0x1421a0d40310026,0xeb0dc00c0088,0x12b10dc02d0047,0x6cb290dc0070028,0xe30e40250088,0x1060e40150067,0x21e50e40160047,0x6ecf0e400a0048,0xbb820e401f0026,0xdb0ec00f0067,0x10da0ec0250047,0xacd90ec0160026,0x3c2660ec0be0026,0x10f40100189,0x100f400c00c8,0xc4f0f400f0047,0xf2680f40250026]

private def baseW4 : Array ℕ := #[0x112890f400c0048,0x4a5de0f409a0026,0xb750fc0150047,0x1427e0fc0400026,0x365ea0fc08e0026,0xd111040150047,0x161710402d0047,0x34d01040220047,0xca8f10401f0026,0x5210c004010a,0xfc10c00a0088,0x1d810c0180088,0x197a10c02a0047,0x5d2710c0150026,0x43ab910c0790026,0xb31140100088,0x427611401e0047,0x30cf41140640026,0x66911c00a0089,0x1bbd11c0330047,0x19b3c11c05b0026,0x119712401e0047,0x2e2a1240160047,0x7add1240130026,0xd7512c0090048,0x2fd512c0240047,0x19713401b0088,0x65113400c0047,0x12591340100047,0x1b3c1340240047,0x2ab131340870026,0x1fe8113c0400026]

private def baseW5 : Array ℕ := #[0x2b2b14400a0026,0x9ef81440180048,0x1778814402d0026,0x312191440630026,0x3604d1440700026,0x1214c00c0109,0x299d14c0250047,0x4cca014c09f0026,0x154009030a,0x731540130088,0x92311540100026,0xe0651540250026,0x2b1315c02a0047,0x37ad61640720026,0xe58ed16400c0027,0x129bf116400f0027,0x7e16c0100088,0x1e116c01b0088,0x666d16c0180047,0x531740090067,0x19e417401f0047,0x26e8f817400f0027,0x17c00a030a,0x4b17c00700c9,0x176617c01f0047,0x1151840220088,0x3d7221840750026,0x126a18c01f0047,0x1374418c0450026,0x1fac618c0400026,0x3502918c06a0026,0x3b1c718c0790026]

private def baseW6 : Array ℕ := #[0xf6019400f0047,0x10321940160047,0x16e51940420047,0x1b9f1940150047,0x21abc1940460026,0x3a1c01940750026,0x286fb919400f0027,0xee19c0100088,0x1f219c01e0067,0x1d4a19c0130048,0x2755919c08b0026,0x3870f19c0750026,0x18831a40160047,0x222e1a40130047,0x93671a40090048,0x9ac41a400a0048,0x3242e1a405a0026,0x1791ac01e0067,0x11ab41ac0220026,0x41b400f020a,0x131b401600c8,0x10e41b401b0047,0x23b1bc0100068,0xcc21bc0250047,0xcffe1bc01b0026,0x32fd81bc0570026,0x4dc751bc08b0026,0xf81c401f0088,0x26b41c40250047,0x1cc00c030a,0x10bd1cc00a0047,0x24131cc00f0048]

private def baseW7 : Array ℕ := #[0x3da41cc0180047,0x24a811cc0460026,0xbd81d400f0047,0xc641d401e0047,0x15471d40150047,0x470b1d401f0047,0x256ea1d40400026,0x2cc381d40750026,0x2751dc01b0067,0x9c31dc00c0047,0x13321dc0180047,0x15cb1dc0240047,0x1c5b1dc0100047,0x28a6d1dc0520026,0x3afb01dc09a0026,0x41fa91dc0870026,0x2acc1e40240047,0x106ef1e40220026,0x431671e40870026,0x2084f71e40100027,0x21e61ec02a0047,0x1ae1c1ec0360026,0x2417e1ec04b0026,0x37a4e1ec06a0026,0x21751f40370047,0x324f61f409f0026,0x65a181f400c0027,0xc01fc0250088,0xc3c1fc01b0047,0x1e5021fc0600026,0x3750c1fc0630026,0x4569a20408e0026]

private def baseW8 : Array ℕ := #[0x8c120c00f0047,0xfba20c0150047,0x2116120c0750026,0x4aa1b20c08e0026,0x6a66d20c00a0027,0x1fb12140100047,0x256f021404b0026,0xfcd21c01b0047,0x1ed721c02a0047,0x284b21c0280047,0x34f7621c0bb0026,0x14602c21c00c0027,0x1122400f0109,0x16322240400047,0x13e0922400a0037,0x1aad22c0250047,0x31a1422c0640026,0x15a2340150067,0xc042340160047,0x12df2340130047,0xa1502340240026,0x12a2b2340310026,0xc623c0100067,0xbbb23c00c0047,0x135e23c01b0047,0x2ffc423c0600026,0x4f49123c0870026,0x24400f030a,0x5aa24400f0047,0xa2d2440150047,0x17d92440280047,0x1ab82440390047]

private def baseW9 : Array ℕ := #[0x1df6524406a0026,0x169624c0070048,0xbe42540100047,0x41ba32540700026,0x4c47c25409c0026,0x13225c01b0088,0x4c025c00c0047,0x412e25c0180047,0x1abc225c0370026,0x12a26401f0067,0x103426401e0047,0x5ce726401f0047,0x3a8982640750026,0x60e26c0100047,0x5bc726c00c0026,0x29fb2740220047,0x376382740af0026,0x1b17ca27400c0027,0x66727c0100047,0x249e27c0250047,0x610c27c00c0026,0xa63a27c0130026,0x2364427c0700026,0x9ed2840160047,0xd3528400c0047,0x3bb12840090048,0xf6502840310026,0x269c72840420026,0x1c528c01e0088,0x823f28c01b0047,0x23f2940150088,0x10f92940400047]

private def baseW10 : Array ℕ := #[0xf33429400a0048,0xcf29c00f0067,0x17429c0150088,0xea2a40100067,0x8b52a40060069,0xddd2a400c0047,0x56e92a401e0047,0x14f0e2a40370026,0x3fb552a40840026,0x102ac01600c8,0xbf2ac0180088,0xf1a2ac0390047,0x121c2ac01e0047,0x67d52ac01f0047,0x219a42ac0450026,0x416c82ac0750026,0xf312a2ac0090028,0x712b40160088,0x17b6d2b40540026,0x315fe2b40810026,0x4fa402b409f0026,0x2576a32b400c0027,0x3097772b400f0027,0x2d2bc00f0109,0xd22bc0160067,0x9b52bc0180047,0x145f2bc0310047,0xeb6e2bc01e0026,0x25ee52bc0780026,0x2c0a62bc0540026,0x3f9762bc0a60026,0x1332c40160067]

private def baseW11 : Array ℕ := #[0x7372c40090068,0xe302c40180047,0x1dc62c40310047,0x11ef12c40390026,0x2b9822c409a0026,0x23663c2c400f0027,0xc22cc00c0067,0x6172cc00f0047,0x13a02cc02a0047,0x439622cc0880026,0x250952d404c0026,0x18e52dc0220047,0x6cfa2dc00a0048,0x3f0732dc0780026,0x2b72e40160088,0x73a2e40130047,0x3182ec0160068,0x10a12ec0220047,0x2c8f2ec0100047,0x11c2f40130088,0x97d2f40240047,0xfd62f40090089,0x2b5c42f405a0026,0x1add252f40100027,0x259f7b2f400c0028,0x922fc0180088,0x1d482fc0310047,0x22d0722fc00f0027,0x1393040090068,0x134053040250026,0x42e803040720026,0x467a630407e0026]

private def baseW12 : Array ℕ := #[0x3f7a30c0130047,0x907930c0180026,0xe331400c0088,0xe033140180047,0x188a3140100048,0x13ad7831400f0027,0xdb31c01b0088,0x1b731c0130067,0xeaa31c0240047,0x18eb31c0180047,0x1b1b31c0310047,0x3559231c05b0026,0x4c90931c09a0026,0x13c32400f0088,0x5bf3240160047,0x2be7732405a0026,0x33ae13240870026,0xa832c0130088,0x1e9932c01f0047,0x147f632c0250026,0x8023340150047,0x193c3340220047,0x2558a3340840026,0x3f01b3340c70026,0x105133c0280047,0x15ec33c01e0047,0x2b02733c0880026,0x13d73440240047,0x14cc3440090048,0x134c00a0189,0xaec34c0100047,0xfb534c00400ca]

private def baseW13 : Array ℕ := #[0x10d5234c0220026,0x1a3b634c02d0026,0x2f56834c0610026,0x803540100088,0x10c35401e0088,0xc8835401b0047,0xe723540150047,0x448d935408e0026,0x86635c0160047,0x2d2335c0220047,0x328235c0090048,0xe57935c0330026,0x20abc35c0420026,0x4b88435c0870026,0x157e36401f0047,0xcac83640160026,0x4c36c3640090027,0xaa936c01f0047,0x190436c0240047,0x2238e36c0790026,0x1323740100088,0x122137400c0047,0x20183740150047,0x28793740240047,0x1b6263740370026,0x1237c01500c8,0x25b37c0160088,0xe6d37c0180047,0xb55c37c01e0026,0x18093c37c0100027,0xa38400c00c8,0x23963840330047]

private def baseW14 : Array ℕ := #[0x24b38c00f0088,0xaac38c0160047,0x183940150109,0x54f39400c0047,0x250c3940180047,0x2e3039402d0047,0x48d93940180047,0xb37d3940280026,0x35fc439408d0026,0x1ff5c63940100027,0xb39c00a0109,0xca939c0100047,0x154639c0340047,0x237e39c0070048,0x25efa39c04c0026,0x51a4b39c08b0026,0xbcf3a40160047,0xf3693a401f0026,0x303483a40640026,0x92e3ac0180047,0x15363ac0330047,0x1b5d3ac0220047,0x25353ac0310047,0x29a633ac0540026,0x46f9b3ac0930026,0xe123b40220047,0x37f73b40240047,0x32fa73b40b40026,0x2a867e3b40100027,0x1583bc00f0067,0x207f3bc0370047,0x13c400c0189]

private def baseW15 : Array ℕ := #[0x151e3c400c0068,0x18ed3c40130047,0x1c5d3c402d0047,0x307ce3c40610026,0x1073cc00f0088,0xdb43cc0160047,0x175f3cc0150047,0x7a5d3d400f0026,0x1bf963dc0630026,0x1e9b23dc0370026,0x12b53e400a0068,0x1fa83e401f0047,0x28f813e40460026,0xb3ec0180109,0x4e623ec01b0047,0xda3f3ec0240026,0x2fdab3ec0a90026,0x38343f40240048,0x5dcd3f40090037,0xb8723f40180026,0x183103f40310026,0x1aa2a3f40330026,0x143fc00f00c8,0xffa3fc0160047,0xbced3fc0180026,0x177dc3fc00a0048,0x1dc14040280047,0x3a774040180048,0x1ea164040610026,0x384a74040930026,0xc3940c0150047,0x186440c0180047]

private def baseW16 : Array ℕ := #[0xaa2240c0220026,0x1a234140130047,0xdda54140180026,0x2d9f74140570026,0x4081d4140840026,0x4597641408b0026,0xf7141c0150047,0x824941c00f0026,0xef6341c01f0026,0xa5a42401b0047,0x165c142402d0026,0x124042c0160047,0x1d04340180088,0x21643400f0068,0x190e43402a0047,0x23a904340400026,0x143c0130189,0x43f0e43c08b0026,0xd44400a00c8,0x78264440100026,0x14a44c0160088,0xd2c344c02a0026,0x20e9544c0420026,0x3b9b144c0780026,0x52d2844c08d0026,0x9dc45c00c0047,0xff2245c02a0026,0x14d5645c0280026,0x299b345c0930026,0x4bd1f45c09d0026,0x12346400f0088,0x16684640250047]

private def baseW17 : Array ℕ := #[0x1e29a46404f0026,0x151e9b46400a0027,0x222c46c0220047,0x15d4546c02d0026,0x9b47401e0088,0x1b0847401b0047,0x20304740330047,0xd3274740180026,0x2b7694740570026,0xfc47c01f0088,0xd4a47c0100047,0x146647c0250047,0x27d2347c04c0026,0x19b34840220047,0x29f84840150047,0x129a24840420026,0x94348c01b0047,0x128f48c0130047,0x16cc48c0160047,0x29a249402a0047,0x194364940340026,0x267b74940880026,0x21544749400a0028,0xa49c0160109,0xb8649c01e0047,0x9ee849c0150026,0x3acf049c0700026,0x5c54a40130088,0xd224a40180047,0xee94a40240047,0x3b1f2f4a400c0028,0x7c54ac0130047]

private def baseW18 : Array ℕ := #[0x126f4ac0160047,0x18874ac00c0047,0x6edb4ac0090048,0x1c9704ac0310026,0x3778e4ac0730026,0x1f4b400f00c8,0x1eb54b40340047,0x53584b40220048,0x2604bc0130088,0x14264bc0180047,0xf7a64bc0370026,0x3a3ed4bc0b80026,0xbea4c401f0047,0x263f94c40790026,0x409114c40810026,0x1154cc01f0088,0x124f4cc0450047,0xa44d400c0067,0x15b24d40280047,0xaf8b54d400c0027,0xe8e4dc01b0047,0x1d2a4dc0130047,0x373d04dc0c30026,0x1ce2394dc0100027,0x1c4e401000c8,0x202184e40420026,0x2dc4c4e40520026,0x3ce6d4e409f0026,0x1ca6044e400c0027,0x13f64ec01b0047,0x194b4ec01e0047,0x1e7d4ec0330047]

private def baseW19 : Array ℕ := #[0x4d8ff4ec09c0026,0x12b34f40360047,0x1084fc0130067,0xe914fc0370047,0x30154fc01f0047,0x3cc8e4fc0c00026,0x1695040100088,0x203bf5040720026,0x28c9a5040810026,0x39e505040780026,0x41ca450409f0026,0x84e6e50400c0027,0x1250c0100109,0x1cb950c0220047,0x202450c0090069,0x2ee850c0150047,0x14ca650c0420026,0x1865140160088,0xfb45140130047,0x12075140180047,0x341d45140b80026,0x467175140780026,0xf8d815140100027,0x70f51c00c0047,0x1e7051c0240047,0xe6952400c0047,0x73b852400f0026,0x174e352402a0026,0x3ccf25240930026,0x155a52c0220047,0x38e2952c0610026,0x588b452c00a0027]

private def baseW20 : Array ℕ := #[0x12b953401f0047,0x3a51953408d0026,0x3c1ac5340790026,0xd1653c0220047,0x21de53c0280047,0x148e853c0360026,0x32d2a53c05b0026,0x21454401b0088,0x8f45440220047,0x17fe5440100047,0x239d5440240047,0x25875440330047,0x22c6054405b0026,0x37d405440870026,0x26a6215440130027,0x29354c0180088,0x237254c0310047,0x239554c02a0047,0xec6c54c01f0026,0x1c37b54c0360026,0xb05540220088,0x355675540810026,0x71555c01b0047,0xe3155c0130047,0x1dc4d55c0330026,0x2a6eb55c0570026,0x2f35640150068,0x14ff56400f0047,0x61b25640160026,0xc56c00a0109,0x1ed9a56c00a0038,0x2f34856c05a0026]

private def baseW21 : Array ℕ := #[0x305b55740750026,0xd8557c0130047,0x119f57c0240047,0x1c5c157c0330026,0x31e3d757c0100027,0x125840090109,0x12005840340047,0x18b35840360047,0x4515358408b0026,0x19058c01b0067,0xdde58c0240047,0x16e458c0370047,0x1c3958c0330047,0x19de858c0520026,0x4231558c07e0026,0x1159400a00c8,0x234d5940160047,0x5df45940130026,0x37e085940640026,0x89c59c0150047,0x1132e5a40240026,0x28e2a5a40630026,0x1ceb5ac0310047,0xb95b400f0067,0xe425b40250047,0x251435b40610026,0xd70915b400a0027,0x1605bc01f0088,0x45285c40100048,0x193065c40330026,0x23e785c40570026,0x1375cc0100088]

private def baseW22 : Array ℕ := #[0x1c6895cc05a0026,0xd5d400c00c8,0x86955d401b0026,0x128525d400f0048,0x296745d404f0026,0x4e0fa5d409d0026,0x192d5dc0280047,0x3a1065dc0630026,0x1385e40130067,0x9035e400a0047,0x150b5e402d0047,0x13bcf5e40460026,0x1eec65e404b0026,0x1715ec00c0088,0x4325ec0160088,0xb2b5ec0130047,0xaacf75ec0070028,0x1d985f401e0047,0x1c6ed5f40450026,0x2c8185f404c0026,0x3c6415f40730026,0x1205fc01e0067,0xd285fc0100047,0x52e25fc01b0047,0x382af5fc0730026,0xf0a60400a0048,0x3b7f96040d20026,0x6160c0130088,0x13360c00c0088,0x166460c0310047,0x187160c02d0047,0x7bb360c0100026]

private def baseW23 : Array ℕ := #[0x4129660c0870026,0x1a9f6660c00f0027,0xc26140180088,0x205761401f0047,0x239061401e0047,0x1773b6140390026,0x222ad6140450026,0xba61c0150088,0x31261c006010a,0xa2961c0130047,0xbaa61c0180047,0x22c561c0220047,0x192ae61c0420026,0x3562400f0109,0xf86240160088,0x18136240310047,0x1163c62401e0026,0x14f626240330026,0x1b362c00a00c9,0xf6e62c0280047,0x2c0162c02a0047,0xa0e662c0150026,0x247e862c0810026,0x2677d62c0450026,0x749263400f0026,0x1278963402d0026,0x43d166340b10026,0x1363c00a0109,0x72a63c0150047,0x385fd63c0c70026,0x1196440100088,0x1b8164401b0047]

private def baseW24 : Array ℕ := #[0x357bf6440a90026,0xd064c0220088,0x22e64c0100088,0x217cb64c06a0026,0x3f09164c0810026,0x10a67964c00f0027,0xc86540150067,0x19eb6540160047,0x10b5a65c0220026,0x11d6665c0240026,0x565bf65c0930026,0x1c9c66400c0048,0xaffe66401b0026,0x1837f66400f0048,0x2b2546640570026,0xdf366c01e0047,0x17067400a00c9,0x5fd67400f0047,0x88256740150026,0x427826740880026,0x1967c0160109,0x12c67c0180067,0x103667c02a0047,0x17bb67c0390047,0x17df8b67c0090028,0xd096840130047,0x10976840280047,0x2f5068402a0047,0x604c68400f0026,0xacff6840150026,0x1c63a6840390026,0x380606840b10026]

private def baseW25 : Array ℕ := #[0x108f68c0180047,0xa5db68c0250026,0x2406c68c0720026,0x9489968c00c0027,0x1694009020a,0x7a46940130047,0x100786940330026,0x1c69c00c0109,0x179b69c0220047,0xf6a401500c8,0x1fe6a40160067,0x17936a40180047,0x29186a401f0047,0x145b96a402a0026,0x1dccc6a40390026,0x1456956a40100027,0x76ac0100109,0x706ac00c0067,0x2a556ac02a0047,0x187746ac0330026,0x19b016ac0340026,0x322056ac0b10026,0x222d6b40310047,0x5b56bc00c0047,0x10d1b6bc00a0048,0x202076bc0370026,0x121e6c40250047,0x14e96c40150047,0x1cc86c40340047,0x6776cc0130047,0x17caa6cc0310026,0xaf26d401b0047]

private def baseW26 : Array ℕ := #[0xb5b6d40130047,0x1af16d40160047,0x1b1f46d40600026,0x317e26d40630026,0x1e366dc01b0047,0x309396dc0570026,0x2eb46e401e0048,0x2f0096e40a60026,0x43c666e40810026,0x33986ec0160047,0x502b6ec00a0026,0x4cc556ec09d0026,0x6db6f400f0047,0xc996f401f0047,0x11626f402d0047,0x1cde6f40280047,0x4c1806f40880026,0xfd46fc00a0089,0x41e36fc00f0026,0x22aa86fc0460026,0x3c0b66fc0780026,0x31648f6fc0100027,0xea70400a00c9,0x158f70401e0047,0x2bfec7040730026,0x1070c01300c8,0x7970c00a0067,0x14e270c0100047,0x357d7140160048,0x1bf72401b0067,0x6f172400c0047,0x16aa72401f0047]

private def baseW27 : Array ℕ := #[0x4698a72408d0026,0x49fae72407e0026,0x2afc572c0520026,0xdd7340100067,0xd1c73400c0047,0x15a573401b0047,0x35a177340600026,0x2173c01000c8,0x1cff73c0240047,0x20d373c0340047,0xf9174400a0068,0x1fd674402a0047,0x245974402d0047,0x2217d7440460026,0x140c74c0250047,0x6e475400a0047,0xce87540180047,0x3e897540280048,0x17a5b75404b0026,0x4614975408d0026,0x175c00c0189,0x11e75c00f0088,0x160975c0250047,0x218575c02d0047,0x3a6775c00c0026,0xc297640070048,0x31b76c0130088,0xd6676c0090068,0x2015776c0540026,0x214e476c0390026,0x50f5f76c09a0026,0x16bb1f76c0100027]

private def baseW28 : Array ℕ := #[0xe6c77401f0047,0x116e77402a0047,0x2214d7740070048,0x2e4cf7740790026,0xa4a77c0070048,0x66b677c01e0047,0x1a578401e0067,0x13b178401b0047,0x13bf67840220026,0x1618f7840090038,0x1c78c00900c9,0x1c0078c0250047,0x205178c0150047,0x1913e78c00c0037,0xdaa6478c00a0027,0xc37940160088,0x4977940090089,0x12f27940310047,0x14dc7940330047,0x28f5f7940540026,0x1686e079400f0027,0x14779c0220067,0x36d79c0100088,0x29e279c0280047,0x349f679c06a0026,0x44b2179c0a60026,0x142c3079c00c0027,0x1a2a2c79c00f0027,0xf777a40220047,0x4f0f07a409f0026,0x9fb4a7a400c0027,0x1a7ac00f00c8]

private def baseW29 : Array ℕ := #[0x21357ac01b0047,0x8f677ac0130026,0x16837b40370047,0x8b457b40100026,0xea047b40340026,0x1fbba7b40420026,0x16d7bc0130088,0x27bf7bc01e0047,0x7c9c7bc0100026,0x169f47bc0100048,0x2c6507bc05b0026,0x3fb6f7bc09a0026,0x26317c40220047,0x2cdf7c400a0069,0x8b7cc01b0088,0x1177cc0130067,0x6497cc0100089,0x8107cc00a0047,0x5f4a7cc0100026,0x30b917cc09a0026,0xec7d40130067,0x10f7d40180088,0x1f007d40330047,0x1cb9d7d405b0026,0x3662e7d40c00026,0x217dc00a018a,0xc607dc0150047,0xc6507dc0180026,0x2263a7dc05a0026,0x3abbd7dc08e0026,0x2d7e400600c9,0x967e40130088]

private def baseW30 : Array ℕ := #[0x13ba7e40330047,0x25c67e402d0047,0x125707e40250026,0x3fbd37e40720026,0x5117ec00f0047,0x4de67ec0070089,0x383e47ec0880026,0xef7f40070068,0x67fc006018a,0x157fc01300c8,0x7547fc0100047,0xb8980400c0047,0xb6298040180026,0x300af8040520026,0x1480c00a00c8,0x141e80c0340047,0x1f43e8140630026,0x11de81c00c0068,0x145481c01b0047,0x151781c0130047,0xb44a81c0240026,0x325ea81c0600026,0x138982400f0047,0x16138240280047,0x860c82401e0026,0xb782c01e0088,0x58082c00f0089,0x1c1482c00c0089,0x1ff282c01b0047,0x260a82c0330047,0x11b5082c0240026,0x2e48082c0700026]

private def baseW31 : Array ℕ := #[0x212f83400c0068,0x14ed38340240026,0x1c4218340640026,0x2771883404f0026,0x36b238340700026,0xa783c00f0088,0x11083c0220088,0x842d83c0160026,0x2bca783c06a0026,0x455b783c0840026,0x4694483c08e0026,0xdbf8440130047,0x9784c0100067,0xecf84c01b0047,0x24b1d84c0600026,0x294ce84c0640026,0x2685400c00c9,0x8f85400a0067,0xe8185402a0047,0x25e28540250047,0xf85c0090109,0x14e685c0360047,0x29f485c01b0048,0x541085c0130026,0x31fec85c0640026,0x7f8640150088,0x38b86400f0088,0x107e8640160047,0x12d018640220026,0x199498640310026,0x2493e86404c0026,0xb2186c01b0047]

private def baseW32 : Array ℕ := #[0x164d86c0130047,0x263386c0130047,0x20b87c01b0088,0x1def87c0370047,0x1e9e87c01e0047,0x24e887c0330047,0x1aaf787c0360026,0x21d4387c0520026,0x2d03a87c09f0026,0x1e8840130109,0xe188400a0067,0x33e8840180088,0x154a8840370047,0x16cb88402a0047,0x3c8c08840790026,0x3d90588407e0026,0x1f56a88c04c0026,0x8838940100047,0x11cf89401e0047,0x178d8940280047,0x35a189401b0047,0xd50b89401b0026,0x245808940730026,0x49d8f8940840026,0x10a89c00a0088,0x3d589c0180088,0x164a89c01f0047,0x192989c0370047,0x330089c0150048,0x1058c89c0340026,0x1cd9189c0460026,0xac68a400f0047]

private def baseW33 : Array ℕ := #[0x1b518a402d0047,0x3f8e38a40790026,0xa08ac01f0088,0xefb8ac0150047,0x1a5b88ac0400026,0x471948ac08e0026,0x5848b40090047,0xad98b40180047,0x19118b40330047,0x103ad8b40220026,0x3138c8b40540026,0xe5f8bc0070069,0x7d158c400c0048,0x93a48c40130026,0x353788c408b0026,0x10168cc0100047,0x20e78cc0370047,0x233a8cc02a0047,0x39c98cc0250048,0x156068cc0340026,0x100e8d400f0047,0x16128d40390047,0x186f8d40100047,0x106f8dc0100047,0x1858e400a0088,0xdce8e40280047,0x226b38e40450026,0x18ec00f0189,0x1ce98ec00a0068,0x106548ec0280026,0x4ee6d8ec08d0026,0x2294a48ec0130027]

private def baseW34 : Array ℕ := #[0x8d28f400c0047,0xf1c8f40130047,0x1c198f401b0047,0x24368fc0240047,0x88c28fc00f0026,0xde7b8fc0220026,0x47dd88fc0930026,0x1b84338fc0100027,0x136c9040100047,0x1dd09040250047,0xa990c0150088,0x15ee90c0160047,0x2cf8790c05a0026,0xeca91400f0047,0x3e459140280047,0x1234b9140250026,0x1cebd9140340026,0x28d7ec91400f0027,0x3091c00f00c9,0x8ec991c0160026,0xcdf391c0220026,0x2ca4591c05a0026,0xd792401b0088,0x23a4692407e0026,0x4b4c992409a0026,0xdef92c0130047,0x264592c0340047,0x66f092c0100026,0x29aba92c00c0048,0x1309340220088,0x1de69340360047,0xc48f93400c0048]

private def baseW35 : Array ℕ := #[0xdfa193401b0026,0x4d8459340840026,0x33593c0160088,0x88a93c0130047,0x2194400c0109,0x1994c0100109,0x4be194c01f0048,0xca3594c02d0026,0x295400c020a,0x2bf6395408b0026,0x9f95c00f0088,0xefa95c0180047,0x2dbd95c0250047,0x17f6f95c04c0026,0x2084a95c0730026,0x4212f95c0840026,0x4d496400c0047,0x1fe69640360047,0x1b2f29640370026,0xd96c00c0109,0xe84c96c00c0037,0x2bd8496c05b0026,0x1cc27496c00f0027,0xaa9740100088,0xa1997400c0047,0x17a297400a0048,0x33f3b9740630026,0x98399840220026,0x15c398c0250047,0xf2d698c0280026,0x2b3d7598c0100027,0x1748d9940280026]

private def baseW36 : Array ℕ := #[0x2e8049940930026,0x46f089940870026,0xd7f99c0330047,0x82cd99c0100026,0x1a81099c0540026,0x2b9c699c0720026,0x364eee99c00f0027,0x681c9a40150026,0x314639a40ae0026,0x25c9ac00a0089,0x81a9ac00f0047,0x148b9ac02d0047,0xb8329ac0150026,0xcb9bc0130088,0x17a9bc01b0067,0xf269bc0160047,0x177f39bc0310026,0x1b29a9bc0340026,0x3e9939bc07e0026,0x12669c40220047,0x12ac9c401b0047,0x2f9e9c40280047,0x270799c40460026,0x2e4469c40600026,0x9c19cc0250047,0xb429cc0150047,0x19b89d40250047,0x25349d40180048,0x339dc0100109,0x19b09dc0150047,0x1d3e9dc02a0047,0x12fc69dc00c0037]

private def baseW37 : Array ℕ := #[0x18a029dc00f0048,0x7e29e401e0047,0x3c859e400f0048,0xe19ec0150088,0x18ce9ec0400047,0x244a9ec0340047,0xd279f401b0047,0x2d259f40130047,0x34419f400c0026,0x1499fc00a0088,0x19909fc0340047,0xeca040160088,0x173a040130088,0x1aaa040180088,0xc68a040240047,0x16efa040310047,0x10910a0401e0026,0x17256a040520026,0x2d240a0405b0026,0x232130a040100027,0x1ca0c01500c8,0x12cda0c01e0047,0x2dea9a0c0780026,0x424a140100047,0x25a3a140340047,0x15383a1400c0037,0x19eb5a140360026,0x3c221a1409d0026,0x1f952a1c0640026,0x2c157a1c04f0026,0x1e54a2402a0047,0x27a0a240280047]

private def baseW38 : Array ℕ := #[0xb95ea240250026,0x2004d7a2c00c0027,0x102a340180088,0x123ca340280047,0x3401a3402a0047,0x16d0aa3c00c0048,0xfb6a440160047,0x1c54a440180047,0x3509a440220048,0x185e9a440310026,0x1876aa4402a0026,0x1870a6a440100027,0xccfa4c01f0047,0x1d5aa4c0280047,0x2223a4c02d0047,0x27e6fa4c08d0026,0x15a5401000c8,0x2a9a540130068,0x376fa540150047,0x8a5c00c00c8,0x1e1ca5c0330047,0x1f9da5c0340047,0x93d3a5c00c0048,0xae7ca5c0130026,0x3bc84a5c0d30026,0xa6400a0189,0x20da640070089,0x19faa6400a0048,0x5924a6400f0026,0xe1ffa6402d0026,0x142a6c00c0088,0x1e75a6c0370047]

private def baseW39 : Array ℕ := #[0x13c9ca6c0340026,0x22ebda6c0460026,0x5ca2a7401b0047,0x331caa7406a0026,0xba7c01000c8,0xb0a7c00c0088,0x123a7c01b0088,0x25a4a7c0240047,0x3038ca7c07e0026,0xbcbe3a7c00c0027,0xd5a840180088,0x12afa840100047,0x13f9a840220047,0xfd7a8c0220047,0x28ffa8c0280047,0xf8f2a8c01e0026,0x732a9400f0047,0xbb5a940220047,0x1731a9402a0047,0x1e4da940280047,0xa39aa940150026,0x2d791a9405b0026,0x4fdffa940880026,0x139ba9c0280047,0x1e22a9c0240047,0x37eaa9c02a0047,0x71cea9c00f0026,0x1aa40100189,0x1af69aa400c0048,0x1e8aac00f0088,0x8e1aac0160047,0x1a61aac0240047]

private def baseW40 : Array ℕ := #[0x4df1aac0150047,0xdc62aac0310026,0x228bfaac0420026,0x1bdab401e0067,0x11abc01800c8,0x16a0abc0240047,0x18d0abc00f0047,0x38065abc0700026,0x4b331abc0a90026,0x144ac401e0088,0x1580ac40060089,0xa8bfac40160026,0x1ec39ac40400026,0x34c23ac405a0026,0x1e6acc0150067,0x16f9acc01f0047,0xcdc9acc00a0048,0x36313acc0610026,0x219bad40220047,0x2d08ad40280047,0x4964ad401e0048,0x7e07ad40150026,0x3b329ad40bb0026,0x49dc5ad40a60026,0xfadc00a0109,0x14fadc01f0088,0x3192adc0070089,0xcae401b0109,0xbbae400a0088,0x8a9ae40100047,0xc2faec01e0047,0x1dd5caec00c0048]

private def baseW41 : Array ℕ := #[0x3286faec0840026,0x1c49af40340047,0x9c1eaf40130026,0x40be7af40a90026,0x175afc00f0088,0x1525afc0090048,0x95bb040100047,0x1333b040130047,0x23b4b0401b0047,0x2611b0400c0048,0xdd6b0c0220047,0xc159b0c0150026,0x1fbaab0c0390026,0x46bc9b0c09f0026,0x4d20db0c09a0026,0x8bfb140130047,0x1044b1401b0047,0x1b9db1400c0068,0xa6a8b140160026,0x116a1b140240026,0x1cbebb140370026,0x3dbcab140c30026,0x786ab1c01b0026,0x212fbb1c0450026,0x29bd6b1c0840026,0x45d81b1c09d0026,0x7bb240180088,0x16a1b2401e0047,0x15be2b240450026,0x3b3f1b2406a0026,0x4565db2409c0026,0x1b67fb2c0610026]

private def baseW42 : Array ℕ := #[0xb56b340090089,0xbe7b3400a0068,0x1c2e8b340390026,0x2fbb8b3405b0026,0x44815b3409a0026,0x135b3c0150067,0x82f4b3c00a0037,0x682b440100047,0xd9eb4401e0047,0x253bb440250047,0xa2eab4401b0026,0x1124b4c02a0047,0x1e17b4c01e0047,0x2074b4c0150048,0x18662b4c0400026,0x466eb540100026,0x1d3e31b5400f0027,0x22b1d1b540100027,0xfcfb5c0100047,0x437eeb5c0730026,0x202b640130088,0x24c88b640420026,0x430cab640af0026,0x105b6c0100067,0xf7eb6c00c0047,0x1a73b6c02a0047,0x6122b6c01e0047,0xcd6ab6c01b0026,0x41619b6c0930026,0xbcab740130047,0x23427b7400c0037,0x2c298b7409c0026]

private def baseW43 : Array ℕ := #[0x122fb7c01f0047,0xab95b7c0160026,0x3a610b7c0790026,0x404cfb7c0730026,0x407d1b7c0090027,0x108a8b8400a0048,0x2528fb8404b0026,0xe5b8c0180067,0x2638b8c01f0047,0x1bb74b8c0390026,0x28612b8c0450026,0x3f265b9408e0026,0x5a083b9400a0027,0xd5b9c0130088,0x1a7b9c00c0068,0x1b7eb9c0250047,0x15287b9c04b0026,0x3eb41b9c08d0026,0xaba4007018a,0x1293ba40460047,0x2e81ba401e0047,0x1535a1ba400a0028,0x1619bac0360047,0x1777bac00f0047,0x2e06bac0130048,0x6d30bac0160026,0x2909cbac0090027,0x3dcf9bac08b0026,0xbdbb401f0088,0xa4fbb401e0047,0x1f265bb40400026,0xc31bbc00c0047]

private def baseW44 : Array ℕ := #[0x3049bbc01f0048,0x1ab45bbc0460026,0x29d66bbc04b0026,0xadbc400c0067,0x3c78dbc40880026,0x1176bcc0180047,0x13b3cbcc0280026,0x2607fbcc04f0026,0x3c069bcc0870026,0x298e0cbcc0130027,0xdebd400f0088,0x1208bbd40400026,0x3ccd2bd407e0026,0x102676bd400a0027,0x7b1bdc0100047,0x2c00bdc0250047,0x315b9bdc09c0026,0x8dbe400f0067,0xc95be40150047,0x3aafdbe40840026,0xa4705be400a0027,0x1cbec00f0109,0x85bec0160088,0x495bec0150088,0xcf6bec0310047,0x2385bec0220047,0x95d1bec01e0026,0x14fbf40180067,0x107cbf401e0047,0xb1fbfc00f0047,0x183fbfc0280047,0x39591bfc0810026]

private def baseW45 : Array ℕ := #[0x1a8c040160088,0xb17c0402a0047,0x292bc040310047,0x2f2fc0402d0047,0x24210c040450026,0x3d0c0c0150088,0x122bc0c00f0047,0x44acbc0c0750026,0x2fc9dac0c00f0027,0x152c1401b0067,0x17e1c140330047,0x2ee44c140540026,0x38025c1407e0026,0x1b3c1c01f0067,0x13bfc1c0390047,0x11aeec1c0250026,0x15a1c240340047,0x28741c240540026,0xd1c2c00a0088,0x1f08c2c0390047,0x1d028c2c04c0026,0x1c3400a020a,0xa6c340150088,0x1591c340160047,0x4683c3400a0048,0x10c0c3c01f0047,0x1750c3c0330047,0x2ca4c3c02d0047,0x35c71c3c0790026,0x749c4400a0047,0xbc93c4402a0026,0x3554dc440780026]

private def baseW46 : Array ℕ := #[0x4a1aac4408d0026,0x57ac4c0150047,0x1a88c4c02d0047,0x26fec4c00f0047,0xb56fc4c0160026,0x94bac540130026,0x1d578c5400c0048,0x1faa8c540700026,0x15c5c00700c9,0x18b6c5c0150047,0x33fe1c5c0750026,0xdc6401000c8,0xd0c6400c0088,0x2c7cc640240047,0x190ac6c01e0047,0x25a8ac6c04c0026,0x33199c6c0730026,0xc6ec7400f0047,0x1439c740220047,0x141b0c7402a0026,0x32a75c740720026,0x40184c740810026,0xd0d88c7400c0027,0x8a97c7c01f0026,0x13d8ec7c0280026,0x3051ac7c0630026,0x10bec840150047,0x11b3c840180047,0x31c2dc840700026,0x41a56c840880026,0x4f769c8408e0026,0x21c8c01300c8]

private def baseW47 : Array ℕ := #[0x120c8c0240088,0xb84c8c0100047,0x1818c8c01e0047,0x1a8ec8c0360047,0xc9400c0189,0xfdcc940130047,0x11193c9402d0026,0x10c9c9c0240047,0x3199c9c0150047,0x1f50bc9c0520026,0x38f9cc9c0b40026,0x2f8741c9c0100027,0x1193ca40150047,0x24fa8ca40750026,0x33c0bca406a0026,0x53696ca408e0026,0x2ecac0130109,0x18ccac0180067,0x130ccac0370047,0x10fb4cac0360026,0x3bbfbcac09c0026,0x8e6cb400f0047,0x2f155cb406a0026,0x196b0cc405a0026,0x4912bcc40930026,0x1490ccc0220047,0x2219ccc0360047,0x3538ccc0280047,0x28f36ccc0520026,0x19bcd40150088,0x1370cd401f0047,0x16b8cd401b0047]

private def baseW48 : Array ℕ := #[0x5a42cd400c0026,0x384bacd40600026,0x6b1cdc00f0047,0x1f93cdc0390047,0x44118cdc08d0026,0x48042cdc0ae0026,0x154ce401e0088,0xf8cce40100047,0x2c67dce40640026,0x24d8cec0240047,0x2bf59cec0630026,0x9cf40150109,0x144cf40160067,0x1a26cf401f0047,0x3a9edcf40780026,0x14c9cfc01e0047,0x368ecfc0160047,0x9133cfc0130026,0x164b4cfc04f0026,0x2b111cfc0610026,0x78f8d040150048,0x13676d040330026,0x2a9edd040600026,0x1bd5d0c0280047,0x398ad0c0250047,0x379d8d0c0700026,0x408b7d0c09c0026,0x1678d140360047,0x1f5bd1402d0047,0x18d1c00c00c8,0xf54d1c0250047,0x185ad1c0340047]

private def baseW49 : Array ℕ := #[0xf9f0d1c01b0026,0x1fd2400a00c9,0x196d2400f0088,0x9b1d240150047,0x1f4bd240250047,0x18f34d240340026,0x17d2c01500c8,0xa12d2c00a0068,0x110bd2c01f0047,0x1499d2c02a0047,0xed29d2c01e0026,0x160f6d2c0460026,0x28639d2c05b0026,0x2fb87d2c0630026,0x27f15d3405a0026,0x685fd3d340070028,0x1650d3c0160047,0x2488d3c0310047,0x12b94d3c0240026,0xf4d4400f0067,0x15bcd440150047,0x18bed4402a0047,0xc12ed440160026,0x83d4c00f0088,0xecd4c0150088,0xbb8bd4c0180026,0x269a9d4c0570026,0x36953d4c0840026,0x21d540150109,0x1638d5401e0047,0x167ed5401b0047,0x1acad540180047]

private def baseW50 : Array ℕ := #[0x195fdd540330026,0x2ca36fd540100027,0x19d5c01300c8,0xbed5c00a0088,0xdcd5c0240088,0x3417ad5c07e0026,0xb1d640160088,0x836d640180047,0xf0cd6400f0047,0x187bd640220047,0x2627d6402d0047,0x2543dd640540026,0x2c98bd6408d0026,0x112d6c0160067,0x1aa3d6c0310047,0x100bcd6c0390026,0x319a1d6c0780026,0x44ec0d6c08d0026,0x47085d6c0790026,0x1d7400f0189,0x112cd740180047,0x137fd740240047,0x240ad740310047,0x49a3d7400f0026,0x13606d740280026,0x15b59d740390026,0x245f5d740520026,0x431bcd740780026,0x28de36d740130027,0x1b5f6d7c0390026,0x2f1c8d7c0720026,0xb4d840130067]

private def baseW51 : Array ℕ := #[0x23ad8400c0088,0x537d8400a0047,0x1743d840250047,0x2995d840310047,0x2d64d8402d0047,0x31712bd8400f0027,0x20d8c0100109,0x55bbd8c0160047,0xc14fd8c00c0048,0xfabbd8c00f0048,0x23089d8c04f0026,0xa4d9401b0088,0x987d9400a0047,0x1f1cd9401f0047,0x10d9c00f00c8,0x17f8d9c0180047,0x1120cd9c01f0026,0x14b32d9c02a0026,0x2bea9d9c04b0026,0x8da40130109,0x1142da40250047,0x850fda40160048,0x21b1dda404c0026,0x14fdac0130088,0x9b0dac00a0047,0xfffdac01b0047,0x213f9dac04b0026,0x27a3ddac0600026,0x1876db400a0068,0x3207db402a0047,0x1e5bbdb40340026,0x25264dbc05a0026]

private def baseW52 : Array ℕ := #[0x15dc40130109,0xbadc40240088,0x137dc400900c9,0x1a3e8dc40360026,0xea4dcc01e0047,0x11a6dcc0330047,0x22a8bdcc0540026,0x39079dcc0720026,0x4829adcc0810026,0x1063dd40240047,0x1b0ddd40370047,0x2111dd402d0047,0x55b4dd40220047,0x1f045dd40460026,0x5cddc00a0067,0x1e921ddc0450026,0x1f17de40340047,0x31acdde409d0026,0x32e5ade40610026,0x4b55ede409c0026,0x263b4dec0640026,0x783df40160047,0x2862df40220047,0x9ae5df401f0026,0x162eadf40280026,0x1d3b5df40420026,0x4394ddf40870026,0x361dfc0180068,0x1b300dfc0420026,0x318eedfc0af0026,0x42aa4dfc0ae0026,0x183db4dfc00c0027]

private def baseW53 : Array ℕ := #[0x1c56de040400026,0x1b2e0c0100088,0x102be0c0070048,0x907e140160047,0x6ac8e140180026,0x107e1c00900c9,0x1634ee1c0360026,0x4e221e1c09c0026,0x14e2401800c8,0xe4ce240360047,0x1abde240240047,0x6284e240130048,0xce2c00f00c8,0x124e2c0150067,0xa2ae2c0160047,0x185e3401f0067,0x36fcde340720026,0x3aa74e340640026,0x1afe3c0160088,0xaa6e3c00a0047,0x13f2e3c0180047,0x16f4e3c00f0048,0x18dee3c02d0047,0x22c5e3c01f0047,0x1139ce3c02a0026,0x19371e3c0390026,0x248bbe3c04b0026,0xc6e4400c0088,0x3bbe4c0130088,0x118fe4c0160047,0x1a95e4c01b0047,0x1fa9e4c0180047]

private def baseW54 : Array ℕ := #[0xebc3e4c0240026,0x18529e4c0370026,0x1b3c8e4c0310026,0x22de540180067,0xa8ee540280047,0x18e9e5401f0047,0x17e05e540360026,0x1a51fe540450026,0xaee5c0160088,0xe14e5c01f0047,0x10f3e5c0310047,0x2043e5c0280047,0xc3eae5c01e0026,0x28897e5c06a0026,0xcd1e640160047,0x156ee640240047,0x279de640310047,0x16fbde640340026,0x1f898e640360026,0x27face640520026,0xd32e6c0160047,0x4f5ee6c0090048,0x5355e6c00a0048,0x9c11e6c0180026,0x16899e6c0330026,0x44f87e6c0b40026,0xae7400f00c8,0xca62e7400a0037,0x6be7c0150088,0x2ffe7c00f0088,0x11faae7c01f0026,0x15a51e7c0310026]

private def baseW55 : Array ℕ := #[0x52456e7c0930026,0x13ae840150088,0xa56e8c0130047,0x4c5fe8c00c0026,0x2fa27e8c0600026,0xde9401300c8,0x11abe940100047,0x1b1fe940250047,0x24f7e9401e0047,0x4f1e9c0130047,0xf9be9c00c0047,0x13dc1e9c02d0026,0x16ea400a0109,0xcfea40280088,0x877ea40150047,0x1d62ea40360047,0x282faea408e0026,0x394b0ea400a0027,0x1b115eac00f0048,0xb5f3feac00a0027,0x33eb401000c9,0xb73eb400a0047,0x139deb40130047,0x2a2ceb40180047,0xf533eb401f0026,0x114c8eb40370026,0x12855eb402a0026,0x274b2eb404b0026,0x2ed8eeb40600026,0x7f6ebc00f0047,0x2187ebc0280047,0x15fe1cebc00f0027]

private def baseW56 : Array ℕ := #[0x8cec40100088,0x11a0dec40280026,0x1ca02ec404b0026,0xa7ecc00900c9,0x1a15ecc0390047,0x1f47ecc01e0047,0x2ad7aecc0700026,0x27ed401300c8,0xe4abed401e0026,0x2eaedc0150088,0x104a1edc0250026,0x19e07edc0340026,0x389ceedc0720026,0xe96a7edc00c0027,0x248b4cedc00f0027,0x17ee400f0109,0x1ee9ee40310047,0xfd7dee40240026,0xf0eec01b0088,0x2085eec02d0047,0x27d5deec07e0026,0x38f13eec0c90026,0x1f42ef402a0047,0x72cbef401e0047,0xef35ef40220026,0x4d44cef40930026,0x77efc00f0088,0x1490efc0150047,0x2e463efc04f0026,0x6f0400f0109,0x9def040180047,0xec2f0c00c0047]

private def baseW57 : Array ℕ := #[0xd9c9f0c01f0026,0x23fb25f0c0150027,0xf23f1401f0047,0xd2a5f1401e0026,0x21f02f140780026,0xa98f1c00f0047,0x1addf1c02d0047,0x217def1c0400026,0xf13f240250047,0x1166f240150047,0xd80df2400c0048,0x2727bf2404f0026,0x35d17f240be0026,0x75bbff2400a0027,0x194cf2c0360047,0xbd39f2c01b0026,0x39261f2c0750026,0x41975f2c0840026,0x152af340240047,0x79a7f340100026,0x277c0f340520026,0x3282b2f3400f0027,0x983f3c0100047,0xee1bf3c01b0026,0x347abf3c0640026,0x3e413f3c0810026,0x75f4400f0088,0x714f44007010a,0xa7cdf440180026,0x1ad0f4c0100047,0x17c6f540340047,0x9985f540160026]

private def baseW58 : Array ℕ := #[0x2a662f5404c0026,0x39883f540730026,0xb07f5c0130047,0x9261f5c0150026,0x47778f5c0880026,0x1261f6402d0047,0xa4cef640150026,0x1dc7a2f6400c0027,0x976f6c0150047,0x20d7f6c0360047,0x41edf6c01b0048,0x8419f6c0130026,0x2ce9ff6c08e0026,0x3cf9f740160047,0x18eabf7404f0026,0x30222f740610026,0x4aebff7400a0027,0x1f7c0100189,0xf8df7c02d0047,0x16dbf7c00f0047,0x4eb7f7c0100026,0x44157f7c0880026,0x1932c4f7c00c0027,0x1408f840310047,0x6eadf840100026,0xe789f8401e0026,0x1322ff840280026,0x41da0f840060049,0x486e6f840af0026,0x375f8c00c0089,0x6789f8c00f0026,0x14da2f8c02a0026]

private def baseW59 : Array ℕ := #[0x29e82f8c0570026,0x16ff940100067,0x13ef9f940240026,0x45f0df940a90026,0xeff9c01e0088,0x29c6f9c01b0047,0x56afa40100047,0x1efbfa40250047,0x521dfa400c0026,0x213c8fa40570026,0x4ea2bfa409d0026,0x12fac00c0109,0xe8bfac00f0047,0x11e7afac0250026,0x92efb40130047,0x1234fb400c0048,0x43d5fb400a0026,0x1b74cfb40570026,0x40f5bfb409d0026,0x7758fbc0180026,0x1890efbc0570026,0x18fc401600c8,0x1756fc40390047,0x391c9fc40730026,0x2c723fcc09d0026,0x17fd4009018a,0x204cfd40360047,0xfdc00f0189,0x168fdc0180088,0x158f1fdc02d0026,0x29f4afdc0540026,0x397d0fe408b0026]

private def baseW60 : Array ℕ := #[0x194fec0150088,0x172efec0130047,0xab3ffec00a0037,0x15e36fec02a0026,0x18fd7fec02d0026,0x43197fec08b0026,0x727ff40100047,0x6c76ff400c0026,0x15712ff404c0026,0x18c5cffc0330026]

private def baseAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 30 then (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then baseW0 else (if j < 2 then baseW1 else baseW2)) else (if j < 5 then (if j < 4 then baseW3 else baseW4) else (if j < 6 then baseW5 else baseW6))) else (if j < 11 then (if j < 9 then (if j < 8 then baseW7 else baseW8) else (if j < 10 then baseW9 else baseW10)) else (if j < 13 then (if j < 12 then baseW11 else baseW12) else (if j < 14 then baseW13 else baseW14)))) else (if j < 22 then (if j < 18 then (if j < 16 then baseW15 else (if j < 17 then baseW16 else baseW17)) else (if j < 20 then (if j < 19 then baseW18 else baseW19) else (if j < 21 then baseW20 else baseW21))) else (if j < 26 then (if j < 24 then (if j < 23 then baseW22 else baseW23) else (if j < 25 then baseW24 else baseW25)) else (if j < 28 then (if j < 27 then baseW26 else baseW27) else (if j < 29 then baseW28 else baseW29))))) else (if j < 45 then (if j < 37 then (if j < 33 then (if j < 31 then baseW30 else (if j < 32 then baseW31 else baseW32)) else (if j < 35 then (if j < 34 then baseW33 else baseW34) else (if j < 36 then baseW35 else baseW36))) else (if j < 41 then (if j < 39 then (if j < 38 then baseW37 else baseW38) else (if j < 40 then baseW39 else baseW40)) else (if j < 43 then (if j < 42 then baseW41 else baseW42) else (if j < 44 then baseW43 else baseW44)))) else (if j < 53 then (if j < 49 then (if j < 47 then (if j < 46 then baseW45 else baseW46) else (if j < 48 then baseW47 else baseW48)) else (if j < 51 then (if j < 50 then baseW49 else baseW50) else (if j < 52 then baseW51 else baseW52))) else (if j < 57 then (if j < 55 then (if j < 54 then baseW53 else baseW54) else (if j < 56 then baseW55 else baseW56)) else (if j < 59 then (if j < 58 then baseW57 else baseW58) else (if j < 60 then baseW59 else baseW60)))))))[i%32]?.getD 0

private def baseOffsetW0 : Array ℕ := #[0xd000d000900090006000600000000,0x220022001d001d0016001600120012,0x3d003d0035003500320032002a002a,0x4c004c004b004b004a004a00420042,0x5a005a0059005900520052004f004f,0x610061005d005d005c005c005b005b,0x700070006c006c006a006a00640064,0x820082007c007c0078007800730073,0x920092008f008f0089008900850085,0x9f009f009a009a0098009800950095,0xac00ac00a800a800a500a500a000a0,0xb600b600b300b300b000b000ad00ad,0xc700c700c000c000bb00bb00b900b9,0xd600d600d300d300d100d100cc00cc,0xe800e800e200e200dd00dd00db00db,0xfb00fb00f800f800f400f400f000f0,0x1070107010501050100010000ff00ff,0x116011601110111010f010f010c010c,0x12501250122012201210121011b011b,0x1320132012f012f012d012d01290129,0x1410141013e013e013c013c01370137,0x1570157015101510149014901430143,0x16b016b016a016a01660166015f015f,0x17901790173017301700170016e016e,0x18601860182018201800180017c017c,0x19801980194019401910191018d018d,0x1a801a801a301a3019d019d019b019b,0x1b901b901b401b401b101b101ae01ae,0x1ca01ca01c201c201c001c001be01be,0x1dd01dd01d901d901d301d301d001d0,0x1e801e801e701e701e401e401df01df,0x1f601f601f101f101ed01ed01ea01ea]

private def baseOffsetW1 : Array ℕ := #[0x20602060201020101fe01fe01fa01fa,0x2100210020c020c020b020b02090209,0x2190219021902190214021402120212,0x22902290224022402220222021e021e,0x23702370233023302300230022d022d,0x248024802450245023f023f023b023b,0x254025402510251024f024f024c024c,0x262026202610261025d025d02580258,0x277027702710271026c026c02660266,0x283028302800280027d027d02790279,0x296029602940294028f028f02870287,0x2a102a102a002a0029d029d029a029a,0x2b302b302af02af02a902a902a502a5,0x2bb02bb02b702b702b602b602b402b4,0x2c602c602c102c102bf02bf02bc02bc,0x2d502d502d102d102cd02cd02c802c8,0x2e702e702e202e202db02db02d902d9,0x2fb02fb02f802f802f202f202ed02ed,0x3080308030603060301030102fe02fe,0x314031403100310030f030f030b030b,0x3270327032403240320032003190319,0x3370337033603360330033003290329,0x3440344033f033f033d033d033a033a,0x3510351034c034c0349034903460346,0x35d035d035c035c0359035903560356,0x36703670363036303620362035d035d,0x3740374036f036f036e036e036a036a,0x384038403800380037a037a03790379,0x3950395038f038f038a038a03860386,0x3a603a603a203a2039f039f039c039c,0x3b903b903b403b403ae03ae03ac03ac,0x3c803c803c703c703c403c403be03be]

private def baseOffsetW2 : Array ℕ := #[0x3d103d103d003d003ce03ce03cb03cb,0x3e503e503e003e003d903d903d603d6,0x3f403f403f003f003ec03ec03eb03eb,0x40204020402040203ff03ff03f903f9,0x4180418041104110410041004090409,0x42b042b0426042604220422041f041f,0x437043704340434042f042f042c042c,0x443044304400440043b043b04380438,0x4520452044d044d044a044a04480448,0x4620462045d045d0459045904560456,0x46a046a046804680465046504640464,0x47b047b047704770473047304700470,0x4820482047f047f047c047c047b047b,0x48d048d048d048d0489048904870487,0x49c049c049a049a0498049804930493,0x4a904a904a604a604a304a304a104a1,0x4bc04bc04b704b704b404b404ab04ab,0x4c504c504c204c204c104c104be04be,0x4d304d304d004d004cc04cc04c604c6,0x4e404e404e204e204de04de04d904d9,0x4f704f704f004f004ed04ed04ea04ea,0x50405040503050304fd04fd04fb04fb,0x518051805120512050e050e05090509,0x524052405210521051e051e051b051b,0x5360536052f052f052a052a05260526,0x545054505400540053f053f053a053a,0x5520552054f054f054b054b05470547,0x5600560055d055d0557055705540554,0x56d056d056b056b0567056705650565,0x57f057f057c057c0576057605720572,0x58e058e058a058a0585058505830583,0x59d059d059b059b0595059505910591]

private def baseOffsetW3 : Array ℕ := #[0x5ad05ad05a905a905a505a505a005a0,0x5b905b905b505b505b205b205b005b0,0x5c805c805c505c505c105c105bd05bd,0x5d705d705d105d105ce05ce05cb05cb,0x5e705e705e405e405df05df05da05da,0x5f705f705f505f505f005f005ec05ec,0x602060205fd05fd05f905f905f705f7,0x60f060f060b060b0609060906060606,0x61d061d061b061b0617061706140614,0x6300630062e062e0626062606210621,0x6420642063c063c0637063706330633,0x65d065d06530653064d064d06460646,0x66e066e066b066b06660666065f065f,0x67f067f067c067c0677067706730673,0x68e068e068906890684068406800680,0x69b069b069506950694069406900690,0x6a506a506a306a306a106a106a006a0,0x6b206b206af06af06ac06ac06a806a8,0x6c806c806c306c306bc06bc06bb06bb,0x6dc06dc06da06da06d406d406ce06ce,0x6e906e906e506e506e206e206e106e1,0x6fd06fd06f406f406f206f206ec06ec,0x7090709070707070703070307000700,0x71a071a0716071607120712070f070f,0x725072507220722071f071f071d071d,0x736073607320732072e072e07280728,0x7420742073e073e073d073d073a073a,0x7510751074d074d0748074807450745,0x764076407610761075d075d07570757,0x7730773076e076e076b076b07660766,0x77b077b077907790778077807750775,0x78907890786078607800780077f077f]

private def baseOffsetW4 : Array ℕ := #[0x78a]

private def baseOffsetAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 2 then (if j < 1 then baseOffsetW0 else baseOffsetW1) else (if j < 3 then baseOffsetW2 else (if j < 4 then baseOffsetW3 else baseOffsetW4))))[i%32]?.getD 0

private def baseOffset (i : ℕ) := (baseOffsetAt (i/8) >>> (16*(i%8)))%65536

private def baseScan (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1930
  | k+1, i => if baseAt i/1073741824=b then i else baseScan b k (i+1)

private def baseIx (b : ℕ) :=
  let k := b%1024
  baseScan b (baseOffset (k+1)-baseOffset k) (baseOffset k)

private def baseK := hit baseAt baseIx 1930

private def baseOK (i : ℕ) := packedCheckHalf PrimeScan.empty (baseAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC0 : RowSpan baseOK 0 24 :=
  rowBlock_sound _ 24 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC24 : RowSpan baseOK 24 48 :=
  rowBlock_sound _ 24 24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC48 : RowSpan baseOK 48 63 :=
  rowBlock_sound _ 15 48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC63 : RowSpan baseOK 63 87 :=
  rowBlock_sound _ 24 63 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC87 : RowSpan baseOK 87 93 :=
  rowBlock_sound _ 6 87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC93 : RowSpan baseOK 93 109 :=
  rowBlock_sound _ 16 93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC109 : RowSpan baseOK 109 130 :=
  rowBlock_sound _ 21 109 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC130 : RowSpan baseOK 130 143 :=
  rowBlock_sound _ 13 130 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC143 : RowSpan baseOK 143 159 :=
  rowBlock_sound _ 16 143 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC159 : RowSpan baseOK 159 176 :=
  rowBlock_sound _ 17 159 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC176 : RowSpan baseOK 176 193 :=
  rowBlock_sound _ 17 176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC193 : RowSpan baseOK 193 217 :=
  rowBlock_sound _ 24 193 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC217 : RowSpan baseOK 217 241 :=
  rowBlock_sound _ 24 217 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC241 : RowSpan baseOK 241 265 :=
  rowBlock_sound _ 24 241 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC265 : RowSpan baseOK 265 285 :=
  rowBlock_sound _ 20 265 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC285 : RowSpan baseOK 285 298 :=
  rowBlock_sound _ 13 285 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC298 : RowSpan baseOK 298 312 :=
  rowBlock_sound _ 14 298 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC312 : RowSpan baseOK 312 336 :=
  rowBlock_sound _ 24 312 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC336 : RowSpan baseOK 336 360 :=
  rowBlock_sound _ 24 336 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC360 : RowSpan baseOK 360 384 :=
  rowBlock_sound _ 24 360 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC384 : RowSpan baseOK 384 401 :=
  rowBlock_sound _ 17 384 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC401 : RowSpan baseOK 401 419 :=
  rowBlock_sound _ 18 401 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC419 : RowSpan baseOK 419 436 :=
  rowBlock_sound _ 17 419 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC436 : RowSpan baseOK 436 451 :=
  rowBlock_sound _ 15 436 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC451 : RowSpan baseOK 451 459 :=
  rowBlock_sound _ 8 451 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC459 : RowSpan baseOK 459 483 :=
  rowBlock_sound _ 24 459 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC483 : RowSpan baseOK 483 507 :=
  rowBlock_sound _ 24 483 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC507 : RowSpan baseOK 507 531 :=
  rowBlock_sound _ 24 507 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC531 : RowSpan baseOK 531 555 :=
  rowBlock_sound _ 24 531 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC555 : RowSpan baseOK 555 578 :=
  rowBlock_sound _ 23 555 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC578 : RowSpan baseOK 578 602 :=
  rowBlock_sound _ 24 578 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC602 : RowSpan baseOK 602 626 :=
  rowBlock_sound _ 24 602 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC626 : RowSpan baseOK 626 649 :=
  rowBlock_sound _ 23 626 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC649 : RowSpan baseOK 649 673 :=
  rowBlock_sound _ 24 649 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC673 : RowSpan baseOK 673 691 :=
  rowBlock_sound _ 18 673 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC691 : RowSpan baseOK 691 715 :=
  rowBlock_sound _ 24 691 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC715 : RowSpan baseOK 715 731 :=
  rowBlock_sound _ 16 715 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC731 : RowSpan baseOK 731 746 :=
  rowBlock_sound _ 15 731 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC746 : RowSpan baseOK 746 770 :=
  rowBlock_sound _ 24 746 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC770 : RowSpan baseOK 770 794 :=
  rowBlock_sound _ 24 770 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC794 : RowSpan baseOK 794 817 :=
  rowBlock_sound _ 23 794 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC817 : RowSpan baseOK 817 831 :=
  rowBlock_sound _ 14 817 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC831 : RowSpan baseOK 831 855 :=
  rowBlock_sound _ 24 831 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC855 : RowSpan baseOK 855 879 :=
  rowBlock_sound _ 24 855 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC879 : RowSpan baseOK 879 896 :=
  rowBlock_sound _ 17 879 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC896 : RowSpan baseOK 896 920 :=
  rowBlock_sound _ 24 896 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC920 : RowSpan baseOK 920 944 :=
  rowBlock_sound _ 24 920 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC944 : RowSpan baseOK 944 959 :=
  rowBlock_sound _ 15 944 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC959 : RowSpan baseOK 959 968 :=
  rowBlock_sound _ 9 959 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC968 : RowSpan baseOK 968 979 :=
  rowBlock_sound _ 11 968 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC979 : RowSpan baseOK 979 1003 :=
  rowBlock_sound _ 24 979 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1003 : RowSpan baseOK 1003 1015 :=
  rowBlock_sound _ 12 1003 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1015 : RowSpan baseOK 1015 1039 :=
  rowBlock_sound _ 24 1015 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1039 : RowSpan baseOK 1039 1062 :=
  rowBlock_sound _ 23 1039 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1062 : RowSpan baseOK 1062 1079 :=
  rowBlock_sound _ 17 1062 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1079 : RowSpan baseOK 1079 1099 :=
  rowBlock_sound _ 20 1079 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1099 : RowSpan baseOK 1099 1123 :=
  rowBlock_sound _ 24 1099 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1123 : RowSpan baseOK 1123 1136 :=
  rowBlock_sound _ 13 1123 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1136 : RowSpan baseOK 1136 1144 :=
  rowBlock_sound _ 8 1136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1144 : RowSpan baseOK 1144 1165 :=
  rowBlock_sound _ 21 1144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1165 : RowSpan baseOK 1165 1189 :=
  rowBlock_sound _ 24 1165 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1189 : RowSpan baseOK 1189 1207 :=
  rowBlock_sound _ 18 1189 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1207 : RowSpan baseOK 1207 1231 :=
  rowBlock_sound _ 24 1207 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1231 : RowSpan baseOK 1231 1242 :=
  rowBlock_sound _ 11 1231 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1242 : RowSpan baseOK 1242 1255 :=
  rowBlock_sound _ 13 1242 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1255 : RowSpan baseOK 1255 1279 :=
  rowBlock_sound _ 24 1255 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1279 : RowSpan baseOK 1279 1303 :=
  rowBlock_sound _ 24 1279 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1303 : RowSpan baseOK 1303 1312 :=
  rowBlock_sound _ 9 1303 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1312 : RowSpan baseOK 1312 1334 :=
  rowBlock_sound _ 22 1312 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1334 : RowSpan baseOK 1334 1358 :=
  rowBlock_sound _ 24 1334 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1358 : RowSpan baseOK 1358 1382 :=
  rowBlock_sound _ 24 1358 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1382 : RowSpan baseOK 1382 1406 :=
  rowBlock_sound _ 24 1382 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1406 : RowSpan baseOK 1406 1426 :=
  rowBlock_sound _ 20 1406 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1426 : RowSpan baseOK 1426 1450 :=
  rowBlock_sound _ 24 1426 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1450 : RowSpan baseOK 1450 1469 :=
  rowBlock_sound _ 19 1450 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1469 : RowSpan baseOK 1469 1480 :=
  rowBlock_sound _ 11 1469 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1480 : RowSpan baseOK 1480 1489 :=
  rowBlock_sound _ 9 1480 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1489 : RowSpan baseOK 1489 1513 :=
  rowBlock_sound _ 24 1489 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1513 : RowSpan baseOK 1513 1537 :=
  rowBlock_sound _ 24 1513 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1537 : RowSpan baseOK 1537 1561 :=
  rowBlock_sound _ 24 1537 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1561 : RowSpan baseOK 1561 1585 :=
  rowBlock_sound _ 24 1561 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1585 : RowSpan baseOK 1585 1603 :=
  rowBlock_sound _ 18 1585 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1603 : RowSpan baseOK 1603 1623 :=
  rowBlock_sound _ 20 1603 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1623 : RowSpan baseOK 1623 1644 :=
  rowBlock_sound _ 21 1623 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1644 : RowSpan baseOK 1644 1668 :=
  rowBlock_sound _ 24 1644 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1668 : RowSpan baseOK 1668 1692 :=
  rowBlock_sound _ 24 1668 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1692 : RowSpan baseOK 1692 1715 :=
  rowBlock_sound _ 23 1692 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1715 : RowSpan baseOK 1715 1735 :=
  rowBlock_sound _ 20 1715 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1735 : RowSpan baseOK 1735 1759 :=
  rowBlock_sound _ 24 1735 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1759 : RowSpan baseOK 1759 1772 :=
  rowBlock_sound _ 13 1759 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1772 : RowSpan baseOK 1772 1792 :=
  rowBlock_sound _ 20 1772 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1792 : RowSpan baseOK 1792 1816 :=
  rowBlock_sound _ 24 1792 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1816 : RowSpan baseOK 1816 1822 :=
  rowBlock_sound _ 6 1816 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1822 : RowSpan baseOK 1822 1846 :=
  rowBlock_sound _ 24 1822 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1846 : RowSpan baseOK 1846 1859 :=
  rowBlock_sound _ 13 1846 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1859 : RowSpan baseOK 1859 1883 :=
  rowBlock_sound _ 24 1859 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1883 : RowSpan baseOK 1883 1902 :=
  rowBlock_sound _ 19 1883 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1902 : RowSpan baseOK 1902 1926 :=
  rowBlock_sound _ 24 1902 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseC1926 : RowSpan baseOK 1926 1930 :=
  rowBlock_sound _ 4 1926 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem baseAll : RowSpan baseOK 0 1930 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC0 (RowSpan.join baseC24 baseC48)) (RowSpan.join baseC63 (RowSpan.join baseC87 baseC93))) (RowSpan.join (RowSpan.join baseC109 (RowSpan.join baseC130 baseC143)) (RowSpan.join baseC159 (RowSpan.join baseC176 baseC193)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC217 (RowSpan.join baseC241 baseC265)) (RowSpan.join baseC285 (RowSpan.join baseC298 baseC312))) (RowSpan.join (RowSpan.join baseC336 (RowSpan.join baseC360 baseC384)) (RowSpan.join baseC401 (RowSpan.join baseC419 baseC436))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC451 (RowSpan.join baseC459 baseC483)) (RowSpan.join baseC507 (RowSpan.join baseC531 baseC555))) (RowSpan.join (RowSpan.join baseC578 (RowSpan.join baseC602 baseC626)) (RowSpan.join baseC649 (RowSpan.join baseC673 baseC691)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC715 (RowSpan.join baseC731 baseC746)) (RowSpan.join baseC770 (RowSpan.join baseC794 baseC817))) (RowSpan.join (RowSpan.join baseC831 (RowSpan.join baseC855 baseC879)) (RowSpan.join (RowSpan.join baseC896 baseC920) (RowSpan.join baseC944 baseC959)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC968 (RowSpan.join baseC979 baseC1003)) (RowSpan.join baseC1015 (RowSpan.join baseC1039 baseC1062))) (RowSpan.join (RowSpan.join baseC1079 (RowSpan.join baseC1099 baseC1123)) (RowSpan.join baseC1136 (RowSpan.join baseC1144 baseC1165)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC1189 (RowSpan.join baseC1207 baseC1231)) (RowSpan.join baseC1242 (RowSpan.join baseC1255 baseC1279))) (RowSpan.join (RowSpan.join baseC1303 (RowSpan.join baseC1312 baseC1334)) (RowSpan.join (RowSpan.join baseC1358 baseC1382) (RowSpan.join baseC1406 baseC1426))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join baseC1450 (RowSpan.join baseC1469 baseC1480)) (RowSpan.join baseC1489 (RowSpan.join baseC1513 baseC1537))) (RowSpan.join (RowSpan.join baseC1561 (RowSpan.join baseC1585 baseC1603)) (RowSpan.join baseC1623 (RowSpan.join baseC1644 baseC1668)))) (RowSpan.join (RowSpan.join (RowSpan.join baseC1692 (RowSpan.join baseC1715 baseC1735)) (RowSpan.join baseC1759 (RowSpan.join baseC1772 baseC1792))) (RowSpan.join (RowSpan.join baseC1816 (RowSpan.join baseC1822 baseC1846)) (RowSpan.join (RowSpan.join baseC1859 baseC1883) (RowSpan.join baseC1902 baseC1926)))))))

private theorem baseSound : ∀ d t l b, baseK d t l b = true → subtreeHalf PrimeScan.empty d t l b = true := hitHalf_sound baseAt baseIx 1930 baseAll

private def midW0 : Array ℕ := #[0x104007030a,0x6040060189,0x31c40070109,0x3c88400c0088,0x94c0090189,0x1acc004018a,0x580c00c0109,0x9e0c0090109,0x41140090109,0x3201400a0088,0xdc006030a,0x71c0070189,0x2cbdc0090088,0x519640100088,0x422c0060109,0x5c6c0070109,0x2236c0070088,0x4c52c00f0088,0x974006020a,0xd34007020a,0x48bc00a0109,0x13e73c0060089]

private def midAt (i : ℕ) : ℕ :=
  (midW0)[i%32]?.getD 0

private def midOffsetW0 : Array ℕ := #[0xa000a000800080004000400000000,0x14001400120012000e000e000d000d,0x16]

private def midOffsetAt (i : ℕ) : ℕ :=
  (midOffsetW0)[i%32]?.getD 0

private def midOffset (i : ℕ) := (midOffsetAt (i/8) >>> (16*(i%8)))%65536

private def midScan (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 22
  | k+1, i => if midAt i/1073741824=b then i else midScan b k (i+1)

private def midIx (b : ℕ) :=
  let k := b%16
  midScan b (midOffset (k+1)-midOffset k) (midOffset k)

private def midK := hit midAt midIx 22

private def midOK (i : ℕ) := packedCheckHalf baseK (midAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midC0 : RowSpan midOK 0 11 :=
  rowBlock_sound _ 11 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midC11 : RowSpan midOK 11 18 :=
  rowBlock_sound _ 7 11 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midC18 : RowSpan midOK 18 22 :=
  rowBlock_sound _ 4 18 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem midAll : RowSpan midOK 0 22 :=
  (RowSpan.join midC0 (RowSpan.join midC11 midC18))

private theorem midSound : ∀ d t l b, midK d t l b = true → subtreeHalf PrimeScan.empty d t l b = true := hitHalf_sound midAt midIx 22 (fun i lo hi => PrimeScan.expandHalf _ _ _ baseK baseSound _ _ _ _ (midAll i lo hi))

private def midJoin (d t l b : ℕ) := midK d t l b || baseK d t l b

private theorem midJoin_sound (d t l b : ℕ) (h : midJoin d t l b = true) : subtreeHalf PrimeScan.empty d t l b = true := by
  simp only [midJoin,Bool.or_eq_true] at h
  exact h.elim (midSound d t l b) (baseSound d t l b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cert1 : checkedState 1 = true :=
  PrimeScan.expandHalf _ _ _ midJoin midJoin_sound _ _ _ _ (by decide +kernel)

theorem group (e : ℕ) (mem : e ∈ exponents) (h : min e 3 = 1) : checkedState e = true := by
  simp [exponents] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at h
  · exact cert1
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h

end A340230.HalfSplit

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro p hp ho h good
  apply A340230.HalfSplit.four_prime_lower p hp ho _ good
  intro mem
  exact A340230.HalfSplit.group _ mem h
