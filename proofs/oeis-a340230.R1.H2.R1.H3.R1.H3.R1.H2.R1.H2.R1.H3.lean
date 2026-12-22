import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from reductions/oeis-a340230.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.lean

namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

open OMA.S_oeis_a340230

def H1 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  165375 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 201825 →
  Good 7 m → 213536830501 ≤ m

def H2 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  201825 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 239085 →
  Good 7 m → 213536830501 ≤ m

def H3 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  239085 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 292383 →
  Good 7 m → 213536830501 ≤ m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 q m hm kind div bot top good
  let x := (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod
  change 165375 ≤ x at bot
  change x < 292383 at top
  by_cases c0 : x < 201825
  · exact h1 q m hm kind div (show 165375 ≤ x by omega) (show x < 201825 by omega) good
  by_cases c1 : x < 239085
  · exact h2 q m hm kind div (show 201825 ≤ x by omega) (show x < 239085 by omega) good
  exact h3 q m hm kind div (show 239085 ≤ x by omega) (show x < 292383 by omega) good

end OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

-- Shared arithmetic infrastructure from the merged leaves.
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
private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (166746132844, 6, 4, 16), (170987977924, 6, 0, 268),
  (96821685724, 6, 0, 76), (137320744324, 6, 0, 76),
  (162304981924, 6, 5, 81), (143923896124, 6, 4, 64),
  (207599207524, 6, 0, 236), (98058948124, 6, 1, 625),
  (94718041324, 6, 4, 16), (202166259124, 6, 1, 17125),
  (135024109324, 6, 4, 16), (91046716924, 6, 4, 512),
  (99515376724, 6, 0, 14044), (201461821324, 6, 4, 16),
  (163100813324, 6, 4, 16), (99924284524, 6, 4, 16),
  (115744953724, 6, 0, 4916), (142986267124, 6, 1, 1625),
  (156605990524, 6, 2, 10602), (124554938524, 6, 5, 124554938529),
  (95207182324, 6, 2, 673542), (193804836219, 6, 0, 81),
  (140254818219, 6, 5, 16), (197555538759, 6, 1, 40),
  (204110183650, 12, 0, 1850), (62316197050, 12, 6, 64),
  (85148666950, 12, 1, 85148666951), (83563051450, 12, 6, 64),
  (188566884724, 6, 0, 1348), (171733314747, 6, 5, 64),
  (36583258630, 12, 0, 2890), (89251809250, 12, 0, 250),
  (99503447350, 12, 0, 2050), (197273879644, 12, 0, 306532),
  (206930977324, 6, 4, 16), (190029325450, 12, 6, 16),
  (201505107370, 12, 6, 16), (138793512580, 12, 2, 138793512582),
  (111222752020, 12, 3, 111222752023), (131206950520, 12, 0, 40),
  (172075334920, 12, 0, 40), (140254818220, 12, 4, 16),
  (126890919150, 12, 2, 16), (73248773319, 6, 1, 40),
  (99941522, 6, 4, 99941526), (1832424722, 6, 2, 640484),
  (2938224482, 6, 3, 35400295), (4237705922, 6, 1, 6171),
  (9228154658, 6, 5, 2401), (27527495522, 6, 1, 1539483),
  (32218895858, 6, 1, 252339), (59153552882, 6, 1, 1809),
  (64175830322, 6, 0, 146882), (72375666722, 6, 5, 8281),
  (167482726322, 6, 6, 167482726328), (193590064322, 6, 0, 354482),
  (182924541339, 6, 0, 123), (126814717023, 6, 2, 88126975),
  (174894357471, 6, 1, 10144), (165370584219, 6, 1, 860),
  (114832113819, 6, 0, 237), (124683605469, 6, 1, 1370),
  (124683605470, 12, 0, 1370), (213057829671, 6, 0, 123),
  (115348492869, 6, 1, 130), (115348492870, 12, 0, 130),
  (100072142619, 6, 1, 86980), (116833393671, 6, 1, 776),
  (204110183649, 6, 1, 1850), (85148666949, 6, 0, 573),
  (83563051449, 6, 1, 1150), (154227533223, 6, 1, 632),
  (115752327321, 6, 0, 16257), (115752327322, 12, 3, 115752327325),
  (100893821673, 6, 0, 46239), (208217540721, 6, 1, 25978),
  (151077000369, 6, 0, 489), (70274865369, 6, 1, 170),
  (70274865370, 12, 0, 170), (208837990929, 6, 1, 1030),
  (197273879643, 6, 0, 237), (185782352673, 6, 5, 185782352678),
  (131440234647, 6, 1, 56872), (128043923547, 6, 3, 6252450),
  (139513532889, 6, 1, 260830), (139513532890, 12, 0, 260830),
  (117209468084, 6, 0, 116)]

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

private def word0 : Array ℕ := #[0x1001083105001083001001083001001083001001000042, 0x105001001083105001083105001083001001083001083105, 0x83105187001083105001083001083105001001083001083, 0x108310518720928b30d001083001001083001001083001, 0x105001083105001001083105187209001001083105001083, 0x1083105187209001001083105001083105001083001083, 0x108310518720928b00108310518720928b001001083001, 0x83105001083105187209001001083105001083001001083, 0x187209001001083001083105001001083105001083105001, 0x30d00108300100108300108310518720928b30d001083105, 0x8300100108310518720900108310500108310518720928b, 0x1083001083105001083105001083105187001083105001, 0x105187209001083105187001083001083105187001083105, 0x83105001083001083105001001083105187209001001083, 0x108310518720928b001083001001083001083105187001, 0x28b001083105001083001083105187001083001083105187, 0x10500108310518720928b30d38f411001001083105187209, 0x83105001001083105001083105001083105187209001083, 0x1083105001001083105001083105001083105187209001, 0x8310518720900108310518720928b001001083001083105, 0x8310518720928b001001083105001083105001083001001, 0x187001083105187209001083105187001083105001083001, 0x105001083105001083105187001083105187209001083105, 0x83105187001083001083105001083105187001083001083]

private def word1 : Array ℕ := #[0x28b00108310518720900108310518720928b30d001083001, 0x209001001083001001083105187209001001083105187209, 0x108300100108300108310518720928b30d001083105187, 0x30d38f41149300108300100108300108310518720928b30d, 0x8310518720900108310518700108300108310518720928b, 0x20928b30d001083105001083105001083001083105187001, 0x1083105187001083105001083105001083001083105187, 0x20900100108310500108300108310518720928b001083105, 0x187209001001083105187209001083105001001083105187, 0x108310518720928b30d38f411001083105001001083105, 0x105001083105187001083105001083105001083001001083, 0x108310518720928b30d38f411493515001083105001083, 0x105001083105187209001083105187001083105187209001, 0x8300108310518720928b001083105187001083105001083, 0x8310518720928b001083105001001083105001083105001, 0x100108310518720928b30d38f411001083105187209001, 0x20928b001083001001083001083105001001083105001083, 0x49351559761969b71d79f821001083105001001083105187, 0x18700108310500108310500108310518720928b30d38f411, 0x8310518720900108310518720928b30d38f411001083105, 0x108310500108300100108300108310518720928b30d001, 0x108310518720928b001083105001001083001083105187, 0x20928b001083105001083001001083001001083105187209, 0x20928b00108310518700108310518720928b001083105187]

private def word2 : Array ℕ := #[0x1083105187001083105001083001083105001083105187, 0x8300108310518720928b30d001083001083105187001083, 0x187209001083105001001083105001083001001083105001, 0x108310500108310518720928b30d38f411493001083105, 0x8300108310518720928b30d38f411493515597001001083, 0x18720900100108310518720928b001083105187209001001, 0x1083105001083105001083105001083105187001083105, 0x28b00100108300108310500108310518720928b30d38f411, 0x108310518720928b001083105187209001083105187209, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83105187209001001083001001083001083105001083105, 0x30d38f41100108310500108310500108310518720928b001, 0x100108310518720928b30d38f00100108310518720928b, 0x10518700108310500108310518720928b30d38f411493515, 0x83105001083105187001083001001083001083105001083, 0x18720928b30d001083105187209001001083105187209001, 0x8310518720928b001083105001083105187209001083105, 0x108310518720928b001083105187209001001083001001, 0x100108300108310500100108310518720928b30d38f001, 0x10518720928b30d38f411001083105187001083105187209, 0x108300108310518720928b30d38f411493515597001083, 0x100108310518720928b30d38f001083105187001083105, 0x8300100108310518720928b30d38f001083105187001083, 0x18720928b001083001083105001083105001083105187001]

private def word3 : Array ℕ := #[0x10500108310518720928b30d38f411493515001001083105, 0x10518720928b30d001083105001083001083105001001083, 0x1083105001083001083105001001083001083105001083, 0x18720928b30d00108310500108310500108310518720928b, 0x10518700108310518720928b001083105001083001083105, 0x20928b30d38f411493515597619001083001083105001083, 0x10518720900108310518720928b30d38f411001083105187, 0x515001083105001001083105001083001083105187001083, 0x108310518720928b00108310518720928b30d38f411493, 0x28b00108300108310518700108310518720928b30d38f001, 0x8310518720900108310518720928b30d001083105187209, 0x1083001083105001083105001083105187001083001001, 0x1083105001001083001083105187001083105001083001, 0x83001083105187001083105187209001001083105187209, 0x18720928b00108310518720900108310518720928b30d001, 0x10518720928b30d38f001001083001083105001001083105, 0x10518700108310500108300108310518720928b30d001083, 0x108310518720928b30d38f411001083001083105001083, 0x187001083105001083105001083105187209001083105187, 0x28b30d00108310518720928b001083105187209001083105, 0x61969b001001083105001083105001083001083105187209, 0x10518720900100108310518720928b30d38f411493515597, 0x8300108310518720928b30d001083001083105187001083, 0x20928b00108310500108310518720928b001083105187001]

private def word4 : Array ℕ := #[0x18720928b30d38f411493001083105001083001083105187, 0x8310518720928b30d38f001001083105187209001083105, 0x108300108310518720928b30d38f411493515597619001, 0x10518720928b00108300108310500108310518720928b001, 0x515001083105187001083001083105187001083105001083, 0x20928b00100108300100108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001083105187, 0x83105001083001083105001083105001083105001001083, 0x108310518720928b00108300108310518720928b001001, 0x100108310518720928b30d38f001001083105187209001, 0x28b30d38f41149300108310500108310518720928b30d38f, 0x8310518700108310518720928b30d38f001083105187209, 0x10518720928b30d38f411493515001001083001001083001, 0x20900108310500108310518720928b001083105187001083, 0x187209001083105001001083105001083001001083105187, 0x100108310518720900108310518720928b001001083105, 0x8300108310500108310518720928b30d001083105187209, 0x30d38f001083105001083105001083105187001083105001, 0x30d00108300100108310518720928b00108310518720928b, 0x20900108310518700108300108310500108310518720928b, 0x493515001083105001083105001083105187001083105187, 0x10518720900100108310500108310518720928b30d38f411, 0x38f41100108310500108300108310518720928b30d001083, 0x20928b30d00108310518720900100108310518720928b30d]

private def word5 : Array ℕ := #[0x18720928b30d001083105187209001001083001083105187, 0x10518720928b30d38f411001083105187001083001083105, 0x20928b001001083105001083001001083105001083001083, 0x108310518720928b30d38f411493001083001083105187, 0x8310518720928b00108310518720928b30d38f411493515, 0x493515001083105001001083105001083105001083001001, 0x28b30d38f00108310500100108310518720928b30d38f411, 0x10500100108310518720928b001083105001083105187209, 0x108310518720928b30d38f00108310518720928b001083, 0x100108300108310518720928b30d001083105001083001, 0x28b30d38f41149351559700108310518720928b30d38f411, 0x187209001001083105001083105187209001083105187209, 0x105001083105187209001001083105187209001001083105, 0x83105001083105187209001001083105187209001001083, 0x20928b30d38f41149351559761969b71d001083105187001, 0x187001083105187209001001083105187209001083105187, 0x20928b30d38f411001083105187209001083105001083105, 0x18720928b00108310518720928b001083105001083105187, 0x108310500108310518720928b30d38f411001001083105, 0x8310518720928b30d38f411001083105001083105001083, 0x8310500108310518720928b30d001083105187209001001, 0x10518720928b30d38f411493515597001083001001083001, 0x20928b30d38f00108310500108310518720928b001001083, 0x38f411001083105001083105001083105187001083105187]

private def word6 : Array ℕ := #[0x100108310518720928b30d38f00108310518720928b30d, 0x83105187209001083105001083105001001083105001083, 0x108310518720928b00108310518720928b001083105001, 0x41100108300108310500100108310518720928b30d38f411, 0x41149351559700108310518700108310518720928b30d38f, 0x108310500108300100108300108310518720928b30d38f, 0x108310518720928b30d00108300108310518720928b001, 0x20900108310518720928b30d38f41149351559761969b71d, 0x20928b30d00108310518720928b001083105001083105187, 0x10518720928b001083105187209001083105001083105187, 0x209001083105001083105187001083105001083001001083, 0x8310500108310518720928b30d001083001001083105187, 0x1001083105187209001001083105001083001083105001, 0x10518700108310518720928b00108310518720928b30d38f, 0x108310500108300108310518720928b30d38f411001083, 0x108310500108310500108310500100108310518720928b, 0x8310500108310518720928b30d38f41149351559761969b, 0x18720900108310518700108300108310518720928b30d001, 0x30d38f41100108310518720928b001083105187001083105, 0x38f41149351559700108300100108300108310518720928b, 0x108310500108310518720928b00108310518720928b30d, 0x30d00108310500108310500108310518720928b30d38f001, 0x10518720928b30d00108310518720900108310518720928b, 0x18720928b30d38f41149351559761969b71d001083001083]

private def word7 : Array ℕ := #[0x1083105187001083105001083105001083105001083105, 0x8300108310500108310518720928b001001083001083105, 0x108310518720928b30d38f411493515001083105001001, 0x100108310518720928b30d38f411001083001001083105, 0x59761900108300108310500100108310518720928b001083, 0x8310500108310500108310518720928b30d38f411493515, 0x61969b71d79f001083105187209001083105187001083001, 0x20928b30d38f00108310518720928b30d38f411493515597, 0x187209001001083001001083001083105001001083105187, 0x18700108300108310500108310518720928b30d001083105, 0x28b30d38f411493001083105001083105187209001083105, 0x51559761969b71d001083105001001083001083105187209, 0x108310518700108300108310518720928b30d38f411493, 0x105001083105187001083105001083105001083105187209, 0x8310500100108310500108300108310518720928b001083, 0x28b30d38f001001083105187209001001083105001083001, 0x10518720928b30d38f411493001083105001083105187209, 0x8310518720928b30d00108310518720928b001083001083, 0x10500108310518720928b30d38f41149351559761969b001, 0x38f41100108300108310518720928b30d38f411493001083, 0x108300108310500108310518700108310518720928b30d, 0x108310500108310500108310518720928b30d001083105, 0x8310518720928b001083105187209001001083105187209, 0x1083105187209001001083105187209001083105187001]

private def word8 : Array ℕ := #[0x59700108310518720900108310518720928b001083105187, 0x10518700108300100108310518720928b30d38f411493515, 0x20928b30d38f411001083105187001083001083105001083, 0x1001083105001083105001083105187209001083105187, 0x20900100108310518720928b001083105187209001083105, 0x83105187001083105001083105001083105001083105187, 0x1083105001001083105001083105187209001083105001, 0x597001083105187001083105187209001083105001083105, 0x49351500108310500108310518720928b30d38f411493515, 0x18720928b30d38f41100100108310518720928b30d38f411, 0x69b71d001083105187209001083105187001083001083105, 0x8310518700108310518720928b30d38f411493515597619, 0x10518720900100108300108310518720928b30d38f411001, 0x20928b30d38f411001083001083105001001083105001083, 0x38f41100108310518720928b001083105187001083105187, 0x10500108310518720928b30d38f00108310518720928b30d, 0x8310518720900108310500108310518720928b001001083, 0x1083105187209001083105001001083105187209001001, 0x28b30d38f41149351559700108300108310518720928b30d, 0x20900100108310518720928b30d38f001001083105187209, 0x20928b30d38f411493001083105187209001001083105187, 0x28b30d38f001083105187001083001001083001083105187, 0x10518720928b001001083105001083105001083105187209, 0x108300108310518700108310518720928b30d38f001083]

private def word9 : Array ℕ := #[0x10518720928b30d38f41149351559761969b71d001083105, 0x83105001083001083105001001083105187209001001083, 0x18720928b001083001083105001083105187001083105001, 0x108310518720928b001083105187001083105001083105, 0x20900108310518720928b00108310518720928b30d001083, 0x108310518720928b30d38f411493515597001083105187, 0x41149351500100108310500108310518720928b001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x20928b30d001083105001083105187209001083105187209, 0x187001083105187209001083105001001083001083105187, 0x51559761969b71d001083105001083001083105001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x10518720900108310518720928b001001083105187209001, 0x28b30d38f41100100108310518720928b30d38f001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x28b30d38f00108310500108310518720928b30d38f411001, 0x8310500108310518720928b30d38f411001083105187209, 0x108310500108300108310518720928b30d38f411001001, 0x105001083105187209001083105187001083105187209001, 0x209001001083105001083001083105187001083105001083, 0x108310500108300108310518720928b001001083105187, 0x18720928b30d00108300108310518720928b001001083105, 0x8310500108300108310518720928b30d38f411001083105, 0x8310518700108300108310518720928b30d38f411493001]

private def word10 : Array ℕ := #[0x18720928b30d001083001083105187001083001083105001, 0x28b00108310518720928b30d001083001083105001083105, 0x38f41149351559761969b71d001001083001083105187209, 0x28b30d38f41149351559700108300108310518720928b30d, 0x8310518720928b001083105001083105001083105187209, 0x8310500108310518720928b30d00108310518720928b001, 0x10500108310518720928b30d38f411001083001001083001, 0x8300108310500108310518700108310518720928b001083, 0x69b71d00108310518720928b00100108310518720928b001, 0x28b30d38f00108310518720928b30d38f411493515597619, 0x20928b30d38f411493515001083105001001083105187209, 0x18720900108310500108310518720928b30d001083105187, 0x18700108300100108310500108310518720928b001083105, 0x515597001083105001083105001083105187209001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x108310518720928b001083105187001083001083105001, 0x20900100108310518720900108310518720928b30d38f411, 0x20928b30d38f411493001083105001083001001083105187, 0x108310518720928b30d001083001083105001083105187, 0x28b00108310500108310518720928b30d001083001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x105187209001083105187001083105001083105187209001, 0x10518720928b30d38f41149351559761969b71d001001083, 0x108300108310518720928b001001083105001083001083]

private def word11 : Array ℕ := #[0x59761969b71d79f82100108310500108310518720928b30d, 0x8310518720928b00108310518720928b30d38f411493515, 0x1083001001083105187209001083105001083105187001, 0x18700108310518720900108310518720928b30d38f411493, 0x8310518720900100108310518720928b30d38f001083105, 0x8310518720928b00100108300108310518720928b30d001, 0x18700108310500108310518720928b30d38f001083105001, 0x105187001083105001083001083105187001083001083105, 0x8310500108310518720928b001083105001083105001083, 0x30d38f411001083105187001083105001083105001083001, 0x10518720928b30d38f41149300108300108310518720928b, 0x108310518720900100108310518720928b001083001083, 0x100108310518720928b001083105187209001001083105, 0x71d00108310500108310518720928b30d38f411493001083, 0x8310500108310518720928b30d38f41149351559761969b, 0x10518720928b001083105187209001083105187001083001, 0x20928b30d38f41149351559761969b001001083105001083, 0x18720928b30d38f001001083001083105001001083105187, 0x10518720900108310500100108310518720928b001083105, 0x10518720928b30d38f411493515597001083105187001083, 0x20928b30d38f41100108310500108310518720928b001083, 0x108310518720928b30d001083001083105001083105187, 0x10500108310518700108310518720928b001083001083105, 0x18720928b00108310500108300108310518720928b001083]

private def word12 : Array ℕ := #[0x28b30d38f00100108310518720928b001083105001083105, 0x8300108310518720928b30d38f411493001083105187209, 0x108310518720928b30d38f411001083105187209001001, 0x100108300108310518720928b30d001083001083105187, 0x8310500108310518720928b30d38f411493515001083105, 0x18720900108310500108310500108310518720928b30d001, 0x1001083001001083105187209001001083105001083105, 0x8310500108300100108310518720928b30d38f411493515, 0x20928b30d00108310500108310518720928b001083105001, 0x10500108310518720928b001083105187209001083105187, 0x51559761969b71d79f8218a3001083001083105187001083, 0x8310518720928b30d00108310518720928b30d38f411493, 0x100108310500108300108310500108310518720928b001, 0x38f00108310518720928b00108310500108310518720928b, 0x8310518700108310518720900100108310518720928b30d, 0x18720928b00100108310518720928b30d38f411493515001, 0x20928b30d38f411001083105001083001083105001083105, 0x108300108310500108310518720928b001001083105187, 0x18720928b00108310500108310518700108310518720928b, 0x8310500108310518720928b001083105001083001083105, 0x108300108310518720928b00108310518720928b001001, 0x10518720928b30d38f00108310500108310518720928b30d, 0x411001083105187001083105187209001001083105001083, 0x61969b71d79f82100108310500108310518720928b30d38f]

private def word13 : Array ℕ := #[0x59761969b00100108310518720928b30d38f411493515597, 0x38f41149351500100108310518720928b30d38f411493515, 0x108310518720900100108310500108310518720928b30d, 0x108310518700108300108310500100108310518720928b, 0x20900100108310500108310518720928b30d38f411493515, 0x83105187001083105001083001083105187001083105187, 0x10518720928b30d38f41100108310518720928b001083001, 0x10518720928b30d38f41149300108310518720928b001083, 0x1083001083105187001083105001083105001083001083, 0x100108310518720928b00108310518720928b30d38f001, 0x83001001083105187209001083105187001083105187209, 0x8310518720928b00108310518720928b30d001083105001, 0x108310518700108310518720928b30d38f411493515001, 0x8300100108310518720928b30d38f41149351559761969b, 0x108300100108300108310518720928b30d38f411493001, 0x10518720928b00108310518720900108310518720928b30d, 0x8310518720928b30d38f00108310518720928b001001083, 0x108310518720928b30d38f41149351559761969b001001, 0x18700108310518720928b30d38f411493515001083105187, 0x10518720928b30d001083105001083105001083001083105, 0x8310500108310518720928b001083105187001083001083, 0x108310518720928b30d38f411493001083001083105001, 0x10518720928b00100108310518720928b30d38f411001083, 0x8310518720928b30d001083105001083001083105001083]

private def word14 : Array ℕ := #[0x18700108310518720900108310518720928b30d38f411001, 0x41149351559761969b71d79f001083105187209001083105, 0x108310518720900108310500108310518720928b30d38f, 0x10518720928b30d38f001083105001001083105001083105, 0x69b00108310500108310518720928b001001083105001083, 0x18720900100108310518720928b30d38f411493515597619, 0x10500108310518720928b30d38f001083105187001083105, 0x515597001083105187209001083105001083105187001083, 0x20928b30d38f41149300108310518720928b30d38f411493, 0x1001083105187209001001083105187209001083105187, 0x28b30d38f41149300108310500108300108310518720928b, 0x38f41100108310518720928b001001083001083105187209, 0x10518720900100108310518720900108310518720928b30d, 0x38f00108310518720928b30d38f411493001083001001083, 0x20928b30d38f41149351559761900108310518720928b30d, 0x28b001083001083105001083105187001083001083105187, 0x10518720928b001083105187001083105001083105187209, 0x8310518700108300108310500108310518720928b001083, 0x28b30d38f00100108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d001083105187209, 0x108310518720928b00108310518720928b001083105001, 0x30d38f41149300108300108310500108310518720928b30d, 0x8310500108310518720928b00108300108310518720928b, 0x108310518720928b30d38f001083105001083105001001]

private def word15 : Array ℕ := #[0x100108310518720928b30d38f411493515001083105187, 0x10518700108310518720928b30d38f41149351559761969b, 0x8310518720928b30d38f411493001083001083105001083, 0x28b30d38f41149351559700108310518720928b001083001, 0x8300108310518720928b30d38f411493001083105187209, 0x18720928b30d38f001001083105187209001083105187001, 0x108310518720928b00108310518720928b001001083105, 0x8310518720928b30d38f41149351559761969b71d79f821, 0x108310500108310518720928b001083105001083001001, 0x1083105001001083001083105001083105187001083105, 0x41149300108300108310518720928b30d38f411493515597, 0x108310500108310518720900108310518720928b30d38f, 0x10500108310500108300108310518720928b30d001083105, 0x8310518720900108310500108310518720928b001001083, 0x20928b30d38f411493001083105001083105187209001001, 0x18720928b30d38f411493515597619001083001083105187, 0x20928b30d38f411493515001083105001001083001083105, 0x8310518720928b30d38f411493515597001001083105187, 0x411493515597001083105001083001001083105001083001, 0x8300108310518700108310500108310518720928b30d38f, 0x18720928b30d38f41149351559761969b71d79f821001001, 0x10518720928b30d38f001083105187001083105001083105, 0x20900100108310518720900100108310518720928b001083, 0x83105187001083001083105187001083105001083105187]

private def word16 : Array ℕ := #[0x10518720928b30d38f41149351500108310518720928b001, 0x59761900108300108310518720928b30d001083105001083, 0x20928b00100108300108310518720928b30d38f411493515, 0x187001083001083105187001083105187209001083105187, 0x10518720928b30d00108300108310518720928b001083105, 0x108310500108310518720928b30d38f001083105001083, 0x1083105187001083105001083105001083001083105187, 0x10500100108310518720928b001083105187209001083105, 0x8310518700108310518720928b30d38f001083105001083, 0x10518720900108310518720928b001083105001083105001, 0x8300108310518720928b30d38f411001083105001001083, 0x108310518720928b001083105001083105001083105001, 0x108310500108310518700108310518720928b30d38f411, 0x10518720928b30d38f411001083105187001083105187209, 0x38f41100108310500108310518720928b30d001083001083, 0x108310518700108310518720900108310518720928b30d, 0x28b00108310500100108310518720928b001083105187209, 0x69b71d79f8218a300108310518720928b001083105187209, 0x10500108300108310518720928b30d38f411493515597619, 0x38f411001083001001083105001083001083105187001083, 0x108310500108310518720928b00108310518720928b30d, 0x28b30d38f411001083001083105001083105001083105187, 0x28b30d38f411493515597001001083001001083105187209, 0x20928b30d001083105001083105001083001083105187209]

private def word17 : Array ℕ := #[0x18720928b30d38f41149351559761969b71d001083105187, 0x8310518720928b001083105001083001083105001083105, 0x108300108310518720928b30d38f411493001083105001, 0x1083105001083105001083105187001083001083105187, 0x8310518720928b30d38f41149351559761969b71d001083, 0x8310518700108310518720928b001083105187209001001, 0x30d38f411493515597001083105187001083105187209001, 0x8300108310518720928b00108310500108310518720928b, 0x61969b00100108310500108300108310518720928b30d001, 0x18720928b30d00108310518720928b30d38f411493515597, 0x10518720928b00100108310518720928b30d38f001083105, 0x8310518720928b30d38f411493001083001083105001083, 0x187001083105001083105001083105001083105187209001, 0x28b30d00108310518720928b001083105187209001083105, 0x8310518720928b30d001083105187209001083105187209, 0x108310518720928b30d00108310518720928b30d38f001, 0x38f00108310500108310518720928b30d001083105187209, 0x8310500108310518700108310500108310518720928b30d, 0x18720928b30d38f41149300108310518720928b30d38f001, 0x83001001083001083105001001083105187209001083105, 0x8310500100108310518720900100108310518720928b001, 0x100108310500108310518720928b30d38f411493515001, 0x20900108310518700108310518720928b30d38f411001083, 0x18720928b30d38f411493515001083105187001083105187]

private def word18 : Array ℕ := #[0x10518720928b30d38f411001083105187209001001083105, 0x38f41100108300100108300108310518720928b30d001083, 0x8310518700108310500108300100108310518720928b30d, 0x30d38f41149351559761969b71d001001083105187209001, 0x38f41149351559761969b71d00108300108310518720928b, 0x38f41100100108310518720900100108310518720928b30d, 0x10518720928b30d38f41100108300108310518720928b30d, 0x8310518720900108310518720928b30d001083105001083, 0x8218a300108310518720928b30d38f411493001083001001, 0x108310518720928b30d38f41149351559761969b71d79f, 0x8300108310518720928b30d001083105001083001083105, 0x108310518720900108310518720928b30d38f411493001, 0x10518720928b30d38f41149351500108310518720928b30d, 0x28b30d38f41149351559761969b71d001001083105001083, 0x108310518720900108310518720928b001083105187209, 0x18720928b30d00108300100108310518720928b30d38f411, 0x8310518720928b30d38f411493515001083105001083105, 0x8310518720928b00100108310518720928b30d38f411001, 0x1083105187001083001083105187001083001083105001, 0x41100108310518720928b001001083105187209001083105, 0x20928b30d00108310518720900108310518720928b30d38f, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83001083105001001083105001083105001083001083105, 0x108310518720928b30d38f41149351559761969b001001]

private def word19 : Array ℕ := #[0x10500108310518720928b30d38f41149351559761969b001, 0x8300108310518720928b30d001083105001083001001083, 0x30d38f00108310518720928b30d00108310518720928b001, 0x10500108300108310518720928b30d00108310518720928b, 0x83105001083105001083001083105001083105187001083, 0x1083001083105187001083001083105187001083105001, 0x18700108310518720928b30d38f00108310518720928b30d, 0x10518700108310518720928b001083001083105001083105, 0x108310518720900100108310518720928b30d38f001083, 0x30d38f411493515597619001083105001083001083105187, 0x10518700108310518720900108310500108310518720928b, 0x20928b30d00108310518720928b001083105001083001083, 0x18720928b30d38f41149351559761969b71d001083105187, 0x38f41149351500108310518720928b30d001083001083105, 0x8310518720928b00108310518700108310518720928b30d, 0x105001083105187209001083105187001083105001083001, 0x8310500108310518720900108310518720928b30d001083, 0x18720928b00108310518720928b001083105187209001001, 0x108310500108310500108310518720928b30d001083105, 0x8310500108310518720900108310518720928b30d38f411, 0x108300108310518720928b30d38f411001083105187001, 0x105187209001001083105187209001083105001001083105, 0x83105187209001083105001083105001083105187001083, 0x108310518720900108310518720928b30d38f411001001]

private def word20 : Array ℕ := #[0x108310518700108310500108300108310518720928b001, 0x10518720928b30d00108310518720928b001083105187209, 0x18720900108310518700108300108310518720928b001083, 0x18720928b30d38f411493001083105001083105001083105, 0x20928b30d38f00108310518720928b30d001083001083105, 0x108310518720900108310518720928b30d001083105187, 0x100108310518720928b001083105187209001083105187, 0x10518720928b00108310500108310518720928b30d38f411, 0x108300100108310518720928b001083105187209001083, 0x108310518700108300108310500108310518720928b001, 0x41149351559761969b71d79f8218a39259a7a29aab001083, 0x18720900100108300100108300108310518720928b30d38f, 0x30d00108310500108310500108310518720928b001083105, 0x8310500108310500108310500108300108310518720928b, 0x51559761969b71d79f8218a3001083105001083105187001, 0x18720928b30d38f41100108310518720928b30d38f411493, 0x10500108310518720928b001001083105001083001083105, 0x8310518720928b30d001083001083105001083105001083, 0x10518720928b00108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d38f411001001083, 0x8310518720928b30d38f411493515597619001083105001, 0x100108300108310518720928b30d38f411493515597001, 0x8310500108300108310518720928b30d001083001001083, 0x108310518720928b30d38f001083105187001083105001]

private def word21 : Array ℕ := #[0x61969b71d79f8218a39259a7a2900100108310518720928b, 0x8300100108300108310518720928b30d38f411493515597, 0x108310500108310518720928b30d38f411493515597001, 0x30d00108300108310518720928b30d38f411001001083105, 0x38f41149351559761969b00108310500108310518720928b, 0x108310518720928b30d38f41100108310518720928b30d, 0x28b00108310518720900108310500108310518720928b30d, 0x71d00108310518720928b001083105001001083105187209, 0x8310500108310518720928b30d38f41149351559761969b, 0x108310518720928b30d001083105001083105001083001, 0x8300108310518720928b30d38f411493515597001001083, 0x20928b30d38f411493515597619001083105001083105001, 0x10518720928b30d38f411001083105187209001083105187, 0x71d001083105001083105001083105187001083105001083, 0x108300108310518720928b30d38f41149351559761969b, 0x28b30d38f00100108310518720928b00108310518720928b, 0x8310518720928b001083001083105001001083105187209, 0x108300108310500100108310518720928b30d38f411001, 0x18720928b00108310518720928b30d38f411493515597619, 0x51559700108300108310518720928b001083105001083105, 0x30d38f41149351559700108310518720928b30d38f411493, 0x100108310500108310518720928b00108310518720928b, 0x20928b30d38f41149351559761969b00108310518720928b, 0x18720928b001083105001083001083105187001083105187]

private def word22 : Array ℕ := #[0x108310500108310518720928b30d38f411001001083105, 0x10518720928b30d38f411493001083105001083105001083, 0x8310500108310500100108310518720928b30d38f001083, 0x10500108310518720900108310518720928b30d38f411001, 0x597001083105001083105001083105187001083001001083, 0x18720928b30d38f00108310518720928b30d38f411493515, 0x105001083105187209001083105187001083105001083105, 0x20928b30d38f41149351500108310518720928b30d001083, 0x108310518720928b30d38f001083105187001083105187, 0x41149351500100108300108310518720928b001001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x30d38f41149351559761969b71d79f821001083105187209, 0x18720928b30d38f41100108310500100108310518720928b, 0x209001083105187001083105001083105001083001083105, 0x8310518720928b30d38f411001083105187001083105187, 0x28b30d38f001083105187001083001001083001083105001, 0x10518720928b00108310518720928b001001083105187209, 0x108300108310518720928b30d38f411001083105001083, 0x18720928b001083105001001083105001083105001083105, 0x10518720928b30d38f411493001083105187209001083105, 0x8310518720928b30d38f41100108310518720928b001083, 0x100108310518720928b30d38f001001083105001083001, 0x69b71d00108300108310518720928b30d001083105187209, 0x18720900100108310518720928b30d38f411493515597619]

private def word23 : Array ℕ := #[0x30d38f41149351559700100108310518720928b001083105, 0x8310518720928b30d38f00108310500108310518720928b, 0x8310518720928b001001083105187209001083105187001, 0x100108310500108310518720928b30d38f411493515001, 0x10518720928b30d38f41149300108310518720928b30d38f, 0x20928b00108310518720928b001001083105187209001083, 0x10518720900108310518720928b30d38f411001083105187, 0x8310518720900100108310500108310518720928b001083, 0x18720928b30d38f411001083105187209001083105001001, 0x10500108300108310500108310518720928b001001083105, 0x69b00108310518720928b30d38f411493515597001001083, 0x108300100108310518720928b30d38f411493515597619, 0x28b00108310518720928b30d38f001001083105187209001, 0x20928b30d38f411493515001083105187001083105187209, 0x1083105187209001001083001083105001001083105187, 0x18720928b00108310518720928b30d38f411493001083105, 0x10518720928b001083105187001083105187209001083105, 0x30d38f411001083001083105001083105001083105001083, 0x41100108310518720928b00108300100108310518720928b, 0x10500108310518720928b00100108310518720928b30d38f, 0x18720928b00108310518720928b30d38f001001083001083, 0x108310518720928b30d00108310518720928b001083105, 0x8300108310518720928b30d38f411001083105187001083, 0x8310500108310518720928b30d00108310518720928b001]

private def word24 : Array ℕ := #[0x493001083001083105001083105187001083001083105001, 0x20900108310518720928b00108310518720928b30d38f411, 0x30d38f00100108300108310518720928b30d001083105187, 0x61969b71d00108310518720928b00100108310518720928b, 0x8310500108300108310518720928b30d38f411493515597, 0x38f41149300108310518720928b30d38f411493515597001, 0x18720928b30d38f41149351559700108310518720928b30d, 0x10518720928b001083105187001083105187209001083105, 0x108310500108310518720928b001083105187209001083, 0x18700108310500108310518720928b00108310518720928b, 0x10518720928b30d00108310518720928b30d38f001083105, 0x61969b71d79f8218a3001083105001083001083105001083, 0x30d38f41149300108310518720928b30d38f411493515597, 0x51559761969b71d00108310518720900108310518720928b, 0x108310518720928b00108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001001083001, 0x10500108310518720928b30d00108310518720928b001083, 0x8310518700108310518720928b30d38f411493515001083, 0x30d00108310500108310518720928b30d38f411001083001, 0x8300108310518720928b30d38f41100108310518720928b, 0x49351559761969b71d79f821001083105001001083105001, 0x10518720928b30d38f41100108310518720928b30d38f411, 0x38f41100108310500108310518720928b30d38f001001083, 0x20928b30d38f41149351559700100108310518720928b30d]

private def word25 : Array ℕ := #[0x108310518720928b001083105001001083001083105187, 0x10518700108310518720900108310518720928b001083105, 0x18720928b00108310518720928b30d38f001083105001083, 0x18720928b30d001083105187209001083105187001083105, 0x38f41149351559761969b71d79f8218a39259a7001083105, 0x108300108310500100108310500108310518720928b30d, 0x100108300108310518720928b30d00108310518720928b, 0x83105187209001083105001083105187001083001001083, 0x83105001083105001083105001001083105001083105001, 0x30d38f41149351559700108310500108310518720928b001, 0x8310518720900100108310518720900108310518720928b, 0x108310500108310500108310518720928b001083105001, 0xbafc31cb300108310500108310500108310518720928b30d, 0x38f41149351559761969b71d79f8218a39259a7a29aabb2d, 0x8310518720928b30d38f41149300108310518720928b30d, 0x187001083105187209001001083105187209001083105001, 0x20928b00108310518720928b001083105187209001083105, 0x8310518720928b30d001083001083105001001083105187, 0x18720928b00108310518700108310518720928b30d38f001, 0x8310518720928b30d38f411493515001083105001083105, 0x493515001083105001083105187001083105187209001001, 0x28b30d38f41149351500100108310518720928b30d38f411, 0x83105187209001083105187001083105001083105187209, 0x420c400100108310518720928b00108310518720928b001]

private def word (i : ℕ) : ℕ :=
  let j := i/24
  ((if j<13 then (if j<6 then (if j<3 then (if j<1 then word0 else (if j<2 then word1 else word2)) else (if j<4 then word3 else (if j<5 then word4 else word5))) else (if j<9 then (if j<7 then word6 else (if j<8 then word7 else word8)) else (if j<11 then (if j<10 then word9 else word10) else (if j<12 then word11 else word12)))) else (if j<19 then (if j<16 then (if j<14 then word13 else (if j<15 then word14 else word15)) else (if j<17 then word16 else (if j<18 then word17 else word18))) else (if j<22 then (if j<20 then word19 else (if j<21 then word20 else word21)) else (if j<24 then (if j<23 then word22 else word23) else (if j<25 then word24 else word25))))))[i%24]?.getD 0

def gap (n : ℕ) : ℕ := if n<19968 then (word (n/32) >>> (6*(n%32)))%64 else 0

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

set_option maxRecDepth 4096 in
private def cert768 : RowCertificate linked 768 896 :=
  ⟨rowBlock_sound linked 128 768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert896 : RowCertificate linked 896 1024 :=
  ⟨rowBlock_sound linked 128 896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1024 : RowCertificate linked 1024 1152 :=
  ⟨rowBlock_sound linked 128 1024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1152 : RowCertificate linked 1152 1280 :=
  ⟨rowBlock_sound linked 128 1152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1280 : RowCertificate linked 1280 1408 :=
  ⟨rowBlock_sound linked 128 1280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1408 : RowCertificate linked 1408 1536 :=
  ⟨rowBlock_sound linked 128 1408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1536 : RowCertificate linked 1536 1664 :=
  ⟨rowBlock_sound linked 128 1536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1664 : RowCertificate linked 1664 1792 :=
  ⟨rowBlock_sound linked 128 1664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1792 : RowCertificate linked 1792 1920 :=
  ⟨rowBlock_sound linked 128 1792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1920 : RowCertificate linked 1920 2048 :=
  ⟨rowBlock_sound linked 128 1920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2048 : RowCertificate linked 2048 2176 :=
  ⟨rowBlock_sound linked 128 2048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2176 : RowCertificate linked 2176 2304 :=
  ⟨rowBlock_sound linked 128 2176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2304 : RowCertificate linked 2304 2432 :=
  ⟨rowBlock_sound linked 128 2304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2432 : RowCertificate linked 2432 2560 :=
  ⟨rowBlock_sound linked 128 2432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2560 : RowCertificate linked 2560 2688 :=
  ⟨rowBlock_sound linked 128 2560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2688 : RowCertificate linked 2688 2816 :=
  ⟨rowBlock_sound linked 128 2688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2816 : RowCertificate linked 2816 2944 :=
  ⟨rowBlock_sound linked 128 2816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2944 : RowCertificate linked 2944 3072 :=
  ⟨rowBlock_sound linked 128 2944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3072 : RowCertificate linked 3072 3200 :=
  ⟨rowBlock_sound linked 128 3072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3200 : RowCertificate linked 3200 3328 :=
  ⟨rowBlock_sound linked 128 3200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3328 : RowCertificate linked 3328 3456 :=
  ⟨rowBlock_sound linked 128 3328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3456 : RowCertificate linked 3456 3584 :=
  ⟨rowBlock_sound linked 128 3456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3584 : RowCertificate linked 3584 3712 :=
  ⟨rowBlock_sound linked 128 3584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3712 : RowCertificate linked 3712 3840 :=
  ⟨rowBlock_sound linked 128 3712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3840 : RowCertificate linked 3840 3968 :=
  ⟨rowBlock_sound linked 128 3840 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3968 : RowCertificate linked 3968 4096 :=
  ⟨rowBlock_sound linked 128 3968 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4096 : RowCertificate linked 4096 4224 :=
  ⟨rowBlock_sound linked 128 4096 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4224 : RowCertificate linked 4224 4352 :=
  ⟨rowBlock_sound linked 128 4224 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4352 : RowCertificate linked 4352 4480 :=
  ⟨rowBlock_sound linked 128 4352 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4480 : RowCertificate linked 4480 4608 :=
  ⟨rowBlock_sound linked 128 4480 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4608 : RowCertificate linked 4608 4736 :=
  ⟨rowBlock_sound linked 128 4608 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4736 : RowCertificate linked 4736 4864 :=
  ⟨rowBlock_sound linked 128 4736 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4864 : RowCertificate linked 4864 4992 :=
  ⟨rowBlock_sound linked 128 4864 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4992 : RowCertificate linked 4992 5120 :=
  ⟨rowBlock_sound linked 128 4992 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5120 : RowCertificate linked 5120 5248 :=
  ⟨rowBlock_sound linked 128 5120 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5248 : RowCertificate linked 5248 5376 :=
  ⟨rowBlock_sound linked 128 5248 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5376 : RowCertificate linked 5376 5504 :=
  ⟨rowBlock_sound linked 128 5376 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5504 : RowCertificate linked 5504 5632 :=
  ⟨rowBlock_sound linked 128 5504 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5632 : RowCertificate linked 5632 5760 :=
  ⟨rowBlock_sound linked 128 5632 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5760 : RowCertificate linked 5760 5888 :=
  ⟨rowBlock_sound linked 128 5760 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5888 : RowCertificate linked 5888 6016 :=
  ⟨rowBlock_sound linked 128 5888 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6016 : RowCertificate linked 6016 6144 :=
  ⟨rowBlock_sound linked 128 6016 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6144 : RowCertificate linked 6144 6272 :=
  ⟨rowBlock_sound linked 128 6144 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6272 : RowCertificate linked 6272 6400 :=
  ⟨rowBlock_sound linked 128 6272 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6400 : RowCertificate linked 6400 6528 :=
  ⟨rowBlock_sound linked 128 6400 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6528 : RowCertificate linked 6528 6656 :=
  ⟨rowBlock_sound linked 128 6528 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6656 : RowCertificate linked 6656 6784 :=
  ⟨rowBlock_sound linked 128 6656 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6784 : RowCertificate linked 6784 6912 :=
  ⟨rowBlock_sound linked 128 6784 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6912 : RowCertificate linked 6912 7040 :=
  ⟨rowBlock_sound linked 128 6912 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7040 : RowCertificate linked 7040 7168 :=
  ⟨rowBlock_sound linked 128 7040 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7168 : RowCertificate linked 7168 7296 :=
  ⟨rowBlock_sound linked 128 7168 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7296 : RowCertificate linked 7296 7424 :=
  ⟨rowBlock_sound linked 128 7296 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7424 : RowCertificate linked 7424 7552 :=
  ⟨rowBlock_sound linked 128 7424 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7552 : RowCertificate linked 7552 7680 :=
  ⟨rowBlock_sound linked 128 7552 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7680 : RowCertificate linked 7680 7808 :=
  ⟨rowBlock_sound linked 128 7680 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7808 : RowCertificate linked 7808 7936 :=
  ⟨rowBlock_sound linked 128 7808 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7936 : RowCertificate linked 7936 8064 :=
  ⟨rowBlock_sound linked 128 7936 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8064 : RowCertificate linked 8064 8192 :=
  ⟨rowBlock_sound linked 128 8064 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8192 : RowCertificate linked 8192 8320 :=
  ⟨rowBlock_sound linked 128 8192 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8320 : RowCertificate linked 8320 8448 :=
  ⟨rowBlock_sound linked 128 8320 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8448 : RowCertificate linked 8448 8576 :=
  ⟨rowBlock_sound linked 128 8448 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8576 : RowCertificate linked 8576 8704 :=
  ⟨rowBlock_sound linked 128 8576 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8704 : RowCertificate linked 8704 8832 :=
  ⟨rowBlock_sound linked 128 8704 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8832 : RowCertificate linked 8832 8960 :=
  ⟨rowBlock_sound linked 128 8832 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8960 : RowCertificate linked 8960 9088 :=
  ⟨rowBlock_sound linked 128 8960 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9088 : RowCertificate linked 9088 9216 :=
  ⟨rowBlock_sound linked 128 9088 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9216 : RowCertificate linked 9216 9344 :=
  ⟨rowBlock_sound linked 128 9216 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9344 : RowCertificate linked 9344 9472 :=
  ⟨rowBlock_sound linked 128 9344 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9472 : RowCertificate linked 9472 9600 :=
  ⟨rowBlock_sound linked 128 9472 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9600 : RowCertificate linked 9600 9728 :=
  ⟨rowBlock_sound linked 128 9600 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9728 : RowCertificate linked 9728 9856 :=
  ⟨rowBlock_sound linked 128 9728 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9856 : RowCertificate linked 9856 9984 :=
  ⟨rowBlock_sound linked 128 9856 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9984 : RowCertificate linked 9984 10112 :=
  ⟨rowBlock_sound linked 128 9984 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10112 : RowCertificate linked 10112 10240 :=
  ⟨rowBlock_sound linked 128 10112 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10240 : RowCertificate linked 10240 10368 :=
  ⟨rowBlock_sound linked 128 10240 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10368 : RowCertificate linked 10368 10496 :=
  ⟨rowBlock_sound linked 128 10368 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10496 : RowCertificate linked 10496 10624 :=
  ⟨rowBlock_sound linked 128 10496 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10624 : RowCertificate linked 10624 10752 :=
  ⟨rowBlock_sound linked 128 10624 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10752 : RowCertificate linked 10752 10880 :=
  ⟨rowBlock_sound linked 128 10752 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10880 : RowCertificate linked 10880 11008 :=
  ⟨rowBlock_sound linked 128 10880 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11008 : RowCertificate linked 11008 11136 :=
  ⟨rowBlock_sound linked 128 11008 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11136 : RowCertificate linked 11136 11264 :=
  ⟨rowBlock_sound linked 128 11136 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11264 : RowCertificate linked 11264 11392 :=
  ⟨rowBlock_sound linked 128 11264 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11392 : RowCertificate linked 11392 11520 :=
  ⟨rowBlock_sound linked 128 11392 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11520 : RowCertificate linked 11520 11648 :=
  ⟨rowBlock_sound linked 128 11520 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11648 : RowCertificate linked 11648 11776 :=
  ⟨rowBlock_sound linked 128 11648 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11776 : RowCertificate linked 11776 11904 :=
  ⟨rowBlock_sound linked 128 11776 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11904 : RowCertificate linked 11904 12032 :=
  ⟨rowBlock_sound linked 128 11904 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12032 : RowCertificate linked 12032 12160 :=
  ⟨rowBlock_sound linked 128 12032 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12160 : RowCertificate linked 12160 12288 :=
  ⟨rowBlock_sound linked 128 12160 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12288 : RowCertificate linked 12288 12416 :=
  ⟨rowBlock_sound linked 128 12288 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12416 : RowCertificate linked 12416 12544 :=
  ⟨rowBlock_sound linked 128 12416 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12544 : RowCertificate linked 12544 12672 :=
  ⟨rowBlock_sound linked 128 12544 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12672 : RowCertificate linked 12672 12800 :=
  ⟨rowBlock_sound linked 128 12672 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12800 : RowCertificate linked 12800 12928 :=
  ⟨rowBlock_sound linked 128 12800 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12928 : RowCertificate linked 12928 13056 :=
  ⟨rowBlock_sound linked 128 12928 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13056 : RowCertificate linked 13056 13184 :=
  ⟨rowBlock_sound linked 128 13056 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13184 : RowCertificate linked 13184 13312 :=
  ⟨rowBlock_sound linked 128 13184 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13312 : RowCertificate linked 13312 13440 :=
  ⟨rowBlock_sound linked 128 13312 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13440 : RowCertificate linked 13440 13568 :=
  ⟨rowBlock_sound linked 128 13440 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13568 : RowCertificate linked 13568 13696 :=
  ⟨rowBlock_sound linked 128 13568 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13696 : RowCertificate linked 13696 13824 :=
  ⟨rowBlock_sound linked 128 13696 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13824 : RowCertificate linked 13824 13952 :=
  ⟨rowBlock_sound linked 128 13824 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13952 : RowCertificate linked 13952 14080 :=
  ⟨rowBlock_sound linked 128 13952 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14080 : RowCertificate linked 14080 14208 :=
  ⟨rowBlock_sound linked 128 14080 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14208 : RowCertificate linked 14208 14336 :=
  ⟨rowBlock_sound linked 128 14208 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14336 : RowCertificate linked 14336 14464 :=
  ⟨rowBlock_sound linked 128 14336 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14464 : RowCertificate linked 14464 14592 :=
  ⟨rowBlock_sound linked 128 14464 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14592 : RowCertificate linked 14592 14720 :=
  ⟨rowBlock_sound linked 128 14592 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14720 : RowCertificate linked 14720 14848 :=
  ⟨rowBlock_sound linked 128 14720 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14848 : RowCertificate linked 14848 14976 :=
  ⟨rowBlock_sound linked 128 14848 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14976 : RowCertificate linked 14976 15104 :=
  ⟨rowBlock_sound linked 128 14976 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15104 : RowCertificate linked 15104 15232 :=
  ⟨rowBlock_sound linked 128 15104 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15232 : RowCertificate linked 15232 15360 :=
  ⟨rowBlock_sound linked 128 15232 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15360 : RowCertificate linked 15360 15488 :=
  ⟨rowBlock_sound linked 128 15360 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15488 : RowCertificate linked 15488 15616 :=
  ⟨rowBlock_sound linked 128 15488 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15616 : RowCertificate linked 15616 15744 :=
  ⟨rowBlock_sound linked 128 15616 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15744 : RowCertificate linked 15744 15872 :=
  ⟨rowBlock_sound linked 128 15744 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15872 : RowCertificate linked 15872 16000 :=
  ⟨rowBlock_sound linked 128 15872 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16000 : RowCertificate linked 16000 16128 :=
  ⟨rowBlock_sound linked 128 16000 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16128 : RowCertificate linked 16128 16256 :=
  ⟨rowBlock_sound linked 128 16128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16256 : RowCertificate linked 16256 16384 :=
  ⟨rowBlock_sound linked 128 16256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16384 : RowCertificate linked 16384 16512 :=
  ⟨rowBlock_sound linked 128 16384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16512 : RowCertificate linked 16512 16640 :=
  ⟨rowBlock_sound linked 128 16512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16640 : RowCertificate linked 16640 16768 :=
  ⟨rowBlock_sound linked 128 16640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16768 : RowCertificate linked 16768 16896 :=
  ⟨rowBlock_sound linked 128 16768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16896 : RowCertificate linked 16896 17024 :=
  ⟨rowBlock_sound linked 128 16896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17024 : RowCertificate linked 17024 17152 :=
  ⟨rowBlock_sound linked 128 17024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17152 : RowCertificate linked 17152 17280 :=
  ⟨rowBlock_sound linked 128 17152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17280 : RowCertificate linked 17280 17408 :=
  ⟨rowBlock_sound linked 128 17280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17408 : RowCertificate linked 17408 17536 :=
  ⟨rowBlock_sound linked 128 17408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17536 : RowCertificate linked 17536 17664 :=
  ⟨rowBlock_sound linked 128 17536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17664 : RowCertificate linked 17664 17792 :=
  ⟨rowBlock_sound linked 128 17664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17792 : RowCertificate linked 17792 17920 :=
  ⟨rowBlock_sound linked 128 17792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17920 : RowCertificate linked 17920 18048 :=
  ⟨rowBlock_sound linked 128 17920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18048 : RowCertificate linked 18048 18176 :=
  ⟨rowBlock_sound linked 128 18048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18176 : RowCertificate linked 18176 18304 :=
  ⟨rowBlock_sound linked 128 18176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18304 : RowCertificate linked 18304 18432 :=
  ⟨rowBlock_sound linked 128 18304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18432 : RowCertificate linked 18432 18560 :=
  ⟨rowBlock_sound linked 128 18432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18560 : RowCertificate linked 18560 18688 :=
  ⟨rowBlock_sound linked 128 18560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18688 : RowCertificate linked 18688 18816 :=
  ⟨rowBlock_sound linked 128 18688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18816 : RowCertificate linked 18816 18944 :=
  ⟨rowBlock_sound linked 128 18816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18944 : RowCertificate linked 18944 19072 :=
  ⟨rowBlock_sound linked 128 18944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19072 : RowCertificate linked 19072 19200 :=
  ⟨rowBlock_sound linked 128 19072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19200 : RowCertificate linked 19200 19328 :=
  ⟨rowBlock_sound linked 128 19200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19328 : RowCertificate linked 19328 19456 :=
  ⟨rowBlock_sound linked 128 19328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19456 : RowCertificate linked 19456 19584 :=
  ⟨rowBlock_sound linked 128 19456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19584 : RowCertificate linked 19584 19712 :=
  ⟨rowBlock_sound linked 128 19584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19712 : RowCertificate linked 19712 19840 :=
  ⟨rowBlock_sound linked 128 19712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19840 : RowCertificate linked 19840 19968 :=
  ⟨rowBlock_sound linked 128 19840 (by decide +kernel)⟩

private theorem table : RowSpan linked 0 19968 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert0.checked cert128.checked) (RowSpan.join cert256.checked cert384.checked)) (RowSpan.join (RowSpan.join cert512.checked cert640.checked) (RowSpan.join cert768.checked (RowSpan.join cert896.checked cert1024.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert1152.checked cert1280.checked) (RowSpan.join cert1408.checked (RowSpan.join cert1536.checked cert1664.checked))) (RowSpan.join (RowSpan.join cert1792.checked cert1920.checked) (RowSpan.join cert2048.checked (RowSpan.join cert2176.checked cert2304.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert2432.checked cert2560.checked) (RowSpan.join cert2688.checked (RowSpan.join cert2816.checked cert2944.checked))) (RowSpan.join (RowSpan.join cert3072.checked cert3200.checked) (RowSpan.join cert3328.checked (RowSpan.join cert3456.checked cert3584.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert3712.checked cert3840.checked) (RowSpan.join cert3968.checked (RowSpan.join cert4096.checked cert4224.checked))) (RowSpan.join (RowSpan.join cert4352.checked cert4480.checked) (RowSpan.join cert4608.checked (RowSpan.join cert4736.checked cert4864.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert4992.checked cert5120.checked) (RowSpan.join cert5248.checked cert5376.checked)) (RowSpan.join (RowSpan.join cert5504.checked cert5632.checked) (RowSpan.join cert5760.checked (RowSpan.join cert5888.checked cert6016.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert6144.checked cert6272.checked) (RowSpan.join cert6400.checked (RowSpan.join cert6528.checked cert6656.checked))) (RowSpan.join (RowSpan.join cert6784.checked cert6912.checked) (RowSpan.join cert7040.checked (RowSpan.join cert7168.checked cert7296.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert7424.checked cert7552.checked) (RowSpan.join cert7680.checked (RowSpan.join cert7808.checked cert7936.checked))) (RowSpan.join (RowSpan.join cert8064.checked cert8192.checked) (RowSpan.join cert8320.checked (RowSpan.join cert8448.checked cert8576.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert8704.checked cert8832.checked) (RowSpan.join cert8960.checked (RowSpan.join cert9088.checked cert9216.checked))) (RowSpan.join (RowSpan.join cert9344.checked cert9472.checked) (RowSpan.join cert9600.checked (RowSpan.join cert9728.checked cert9856.checked))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert9984.checked cert10112.checked) (RowSpan.join cert10240.checked cert10368.checked)) (RowSpan.join (RowSpan.join cert10496.checked cert10624.checked) (RowSpan.join cert10752.checked (RowSpan.join cert10880.checked cert11008.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert11136.checked cert11264.checked) (RowSpan.join cert11392.checked (RowSpan.join cert11520.checked cert11648.checked))) (RowSpan.join (RowSpan.join cert11776.checked cert11904.checked) (RowSpan.join cert12032.checked (RowSpan.join cert12160.checked cert12288.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert12416.checked cert12544.checked) (RowSpan.join cert12672.checked (RowSpan.join cert12800.checked cert12928.checked))) (RowSpan.join (RowSpan.join cert13056.checked cert13184.checked) (RowSpan.join cert13312.checked (RowSpan.join cert13440.checked cert13568.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert13696.checked cert13824.checked) (RowSpan.join cert13952.checked (RowSpan.join cert14080.checked cert14208.checked))) (RowSpan.join (RowSpan.join cert14336.checked cert14464.checked) (RowSpan.join cert14592.checked (RowSpan.join cert14720.checked cert14848.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert14976.checked cert15104.checked) (RowSpan.join cert15232.checked cert15360.checked)) (RowSpan.join (RowSpan.join cert15488.checked cert15616.checked) (RowSpan.join cert15744.checked (RowSpan.join cert15872.checked cert16000.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert16128.checked cert16256.checked) (RowSpan.join cert16384.checked (RowSpan.join cert16512.checked cert16640.checked))) (RowSpan.join (RowSpan.join cert16768.checked cert16896.checked) (RowSpan.join cert17024.checked (RowSpan.join cert17152.checked cert17280.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert17408.checked cert17536.checked) (RowSpan.join cert17664.checked (RowSpan.join cert17792.checked cert17920.checked))) (RowSpan.join (RowSpan.join cert18048.checked cert18176.checked) (RowSpan.join cert18304.checked (RowSpan.join cert18432.checked cert18560.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert18688.checked cert18816.checked) (RowSpan.join cert18944.checked (RowSpan.join cert19072.checked cert19200.checked))) (RowSpan.join (RowSpan.join cert19328.checked cert19456.checked) (RowSpan.join cert19584.checked (RowSpan.join cert19712.checked cert19840.checked))))))))

private theorem gap_step {n : ℕ} (h : 0<gap n) : PrimeFilter.possiblePrime n=false ∧ gap n=gap (n+1)+1 := by
  have low : n<19968 := by by_contra! hx; simp [gap,not_lt.mpr hx] at h
  have hl := table n (by omega) low
  simpa [linked,Nat.ne_of_gt h] using hl

/-- Skipping a composite interval keeps every possible prime in the enumeration. -/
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


-- Adapted from proofs/oeis-a340230.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H1.lean
section

namespace A340230.PrimeScanV0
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



def page (i : ℕ) := (List.range' (64*i) 64).filter PrimeFilter.possiblePrime
def primes (i : ℕ) : List ℕ := (if i<156 then (if i<78 then (if i<39 then (if i<19 then (if i<9 then (if i<4 then (if i<2 then (if i<1 then [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] else [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]) else (if i<3 then [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] else [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251])) else (if i<6 then (if i<5 then [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] else [331, 337, 347, 349, 353, 359, 367, 373, 379, 383]) else (if i<7 then [389, 397, 401, 409, 419, 421, 431, 433, 439, 443] else (if i<8 then [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] else [521, 523, 541, 547, 557, 563, 569, 571])))) else (if i<14 then (if i<11 then (if i<10 then [577, 587, 593, 599, 601, 607, 613, 617, 619, 631] else [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]) else (if i<12 then [709, 719, 727, 733, 739, 743, 751, 757, 761] else (if i<13 then [769, 773, 787, 797, 809, 811, 821, 823, 827, 829] else [839, 853, 857, 859, 863, 877, 881, 883, 887]))) else (if i<16 then (if i<15 then [907, 911, 919, 929, 937, 941, 947, 953] else [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]) else (if i<17 then [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087] else (if i<18 then [1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151] else [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213]))))) else (if i<29 then (if i<24 then (if i<21 then (if i<20 then [1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279] else [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327]) else (if i<22 then [1361, 1367, 1373, 1381, 1399] else (if i<23 then [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471] else [1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]))) else (if i<26 then (if i<25 then [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597] else [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663]) else (if i<27 then [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723] else (if i<28 then [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789] else [1801, 1811, 1823, 1831, 1847])))) else (if i<34 then (if i<31 then (if i<30 then [1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913] else [1931, 1933, 1949, 1951, 1973, 1979]) else (if i<32 then [1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] else (if i<33 then [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111] else [2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]))) else (if i<36 then (if i<35 then [2179, 2203, 2207, 2213, 2221, 2237, 2239] else [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]) else (if i<37 then [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357] else (if i<38 then [2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423] else [2437, 2441, 2447, 2459, 2467, 2473, 2477])))))) else (if i<58 then (if i<48 then (if i<43 then (if i<41 then (if i<40 then [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557] else [2579, 2591, 2593, 2609, 2617, 2621]) else (if i<42 then [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687] else [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749])) else (if i<45 then (if i<44 then [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803] else [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879]) else (if i<46 then [2887, 2897, 2903, 2909, 2917, 2927, 2939] else (if i<47 then [2953, 2957, 2963, 2969, 2971, 2999, 3001] else [3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067])))) else (if i<53 then (if i<50 then (if i<49 then [3079, 3083, 3089, 3109, 3119, 3121] else [3137, 3163, 3167, 3169, 3181, 3187, 3191]) else (if i<51 then [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259] else (if i<52 then [3271, 3299, 3301, 3307, 3313, 3319, 3323] else [3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391]))) else (if i<55 then (if i<54 then [3407, 3413, 3433, 3449] else [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517]) else (if i<56 then [3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583] else (if i<57 then [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643] else [3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709]))))) else (if i<68 then (if i<63 then (if i<60 then (if i<59 then [3719, 3727, 3733, 3739, 3761, 3767, 3769] else [3779, 3793, 3797, 3803, 3821, 3823, 3833]) else (if i<61 then [3847, 3851, 3853, 3863, 3877, 3881, 3889] else (if i<62 then [3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967] else [3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027]))) else (if i<65 then (if i<64 then [4049, 4051, 4057, 4073, 4079, 4091, 4093] else [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159]) else (if i<66 then [4177, 4201, 4211, 4217, 4219] else (if i<67 then [4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283] else [4289, 4297, 4327, 4337, 4339, 4349])))) else (if i<73 then (if i<70 then (if i<69 then [4357, 4363, 4373, 4391, 4397, 4409] else [4421, 4423, 4441, 4447, 4451, 4457, 4463]) else (if i<71 then [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523] else (if i<72 then [4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603] else [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663]))) else (if i<75 then (if i<74 then [4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733] else [4751, 4759, 4783, 4787, 4789, 4793, 4799]) else (if i<76 then [4801, 4813, 4817, 4831, 4861] else (if i<77 then [4871, 4877, 4889, 4903, 4909, 4919] else [4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987]))))))) else (if i<117 then (if i<97 then (if i<87 then (if i<82 then (if i<80 then (if i<79 then [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051] else [5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119]) else (if i<81 then [5147, 5153, 5167, 5171, 5179] else [5189, 5197, 5209, 5227, 5231, 5233, 5237])) else (if i<84 then (if i<83 then [5261, 5273, 5279, 5281, 5297, 5303, 5309] else [5323, 5333, 5347, 5351]) else (if i<85 then [5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437] else (if i<86 then [5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503] else [5507, 5519, 5521, 5527, 5531, 5557, 5563])))) else (if i<92 then (if i<89 then (if i<88 then [5569, 5573, 5581, 5591, 5623] else [5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693]) else (if i<90 then [5701, 5711, 5717, 5737, 5741, 5743, 5749] else (if i<91 then [5779, 5783, 5791, 5801, 5807, 5813, 5821] else [5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881]))) else (if i<94 then (if i<93 then [5897, 5903, 5923, 5927, 5939] else [5953, 5981, 5987, 6007, 6011]) else (if i<95 then [6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079] else (if i<96 then [6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143] else [6151, 6163, 6173, 6197, 6199, 6203]))))) else (if i<107 then (if i<102 then (if i<99 then (if i<98 then [6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271] else [6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329]) else (if i<100 then [6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397] else (if i<101 then [6421, 6427, 6449, 6451] else [6469, 6473, 6481, 6491, 6521]))) else (if i<104 then (if i<103 then [6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581] else [6599, 6607, 6619, 6637, 6653]) else (if i<105 then [6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719] else (if i<106 then [6733, 6737, 6761, 6763, 6779, 6781] else [6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841])))) else (if i<112 then (if i<109 then (if i<108 then [6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911] else [6917, 6947, 6949, 6959, 6961, 6967, 6971]) else (if i<110 then [6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039] else (if i<111 then [7043, 7057, 7069, 7079, 7103] else [7109, 7121, 7127, 7129, 7151, 7159]))) else (if i<114 then (if i<113 then [7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229] else [7237, 7243, 7247, 7253, 7283]) else (if i<115 then [7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351] else (if i<116 then [7369, 7393, 7411, 7417] else [7433, 7451, 7457, 7459, 7477, 7481, 7487])))))) else (if i<136 then (if i<126 then (if i<121 then (if i<119 then (if i<118 then [7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549] else [7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607]) else (if i<120 then [7621, 7639, 7643, 7649, 7669, 7673] else [7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741])) else (if i<123 then (if i<122 then [7753, 7757, 7759, 7789, 7793] else [7817, 7823, 7829, 7841, 7853, 7867]) else (if i<124 then [7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933] else (if i<125 then [7937, 7949, 7951, 7963, 7993] else [8009, 8011, 8017, 8039, 8053, 8059])))) else (if i<131 then (if i<128 then (if i<127 then [8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123] else [8147, 8161, 8167, 8171, 8179, 8191]) else (if i<129 then [8209, 8219, 8221, 8231, 8233, 8237, 8243] else (if i<130 then [8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317] else [8329, 8353, 8363, 8369, 8377]))) else (if i<133 then (if i<132 then [8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447] else [8461, 8467, 8501]) else (if i<134 then [8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573] else (if i<135 then [8581, 8597, 8599, 8609, 8623, 8627, 8629] else [8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699]))))) else (if i<146 then (if i<141 then (if i<138 then (if i<137 then [8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761] else [8779, 8783, 8803, 8807, 8819, 8821, 8831]) else (if i<139 then [8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893] else (if i<140 then [8923, 8929, 8933, 8941, 8951] else [8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013]))) else (if i<143 then (if i<142 then [9029, 9041, 9043, 9049, 9059, 9067] else [9091, 9103, 9109, 9127, 9133, 9137, 9151]) else (if i<144 then [9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209] else (if i<145 then [9221, 9227, 9239, 9241, 9257, 9277] else [9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343])))) else (if i<151 then (if i<148 then (if i<147 then [9349, 9371, 9377, 9391, 9397, 9403] else [9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467]) else (if i<149 then [9473, 9479, 9491, 9497, 9511, 9521, 9533] else (if i<150 then [9539, 9547, 9551, 9587] else [9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661]))) else (if i<153 then (if i<152 then [9677, 9679, 9689, 9697, 9719, 9721] else [9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791]) else (if i<154 then [9803, 9811, 9817, 9829, 9833, 9839, 9851] else (if i<155 then [9857, 9859, 9871, 9883, 9887, 9901, 9907] else [9923, 9929, 9931, 9941, 9949, 9967, 9973])))))))) else (if i<234 then (if i<195 then (if i<175 then (if i<165 then (if i<160 then (if i<158 then (if i<157 then [10007, 10009, 10037, 10039] else [10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111]) else (if i<159 then [10133, 10139, 10141, 10151, 10159, 10163, 10169] else [10177, 10181, 10193, 10211, 10223])) else (if i<162 then (if i<161 then [10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303] else [10313, 10321, 10331, 10333, 10337, 10343, 10357]) else (if i<163 then [10369, 10391, 10399, 10427, 10429] else (if i<164 then [10433, 10453, 10457, 10459, 10463, 10477, 10487] else [10499, 10501, 10513, 10529, 10531, 10559])))) else (if i<170 then (if i<167 then (if i<166 then [10567, 10589, 10597, 10601, 10607, 10613] else [10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687]) else (if i<168 then [10691, 10709, 10711, 10723, 10729, 10733, 10739] else (if i<169 then [10753, 10771, 10781, 10789, 10799] else [10831, 10837, 10847, 10853, 10859, 10861, 10867]))) else (if i<172 then (if i<171 then [10883, 10889, 10891, 10903, 10909, 10937, 10939] else [10949, 10957, 10973, 10979, 10987, 10993, 11003]) else (if i<173 then [11027, 11047, 11057, 11059, 11069, 11071] else (if i<174 then [11083, 11087, 11093, 11113, 11117, 11119, 11131] else [11149, 11159, 11161, 11171, 11173, 11177, 11197]))))) else (if i<185 then (if i<180 then (if i<177 then (if i<176 then [11213, 11239, 11243, 11251, 11257, 11261] else [11273, 11279, 11287, 11299, 11311, 11317, 11321]) else (if i<178 then [11329, 11351, 11353, 11369, 11383] else (if i<179 then [11393, 11399, 11411, 11423, 11437, 11443, 11447] else [11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519]))) else (if i<182 then (if i<181 then [11527, 11549, 11551, 11579] else [11587, 11593, 11597, 11617, 11621, 11633]) else (if i<183 then [11657, 11677, 11681, 11689, 11699, 11701] else (if i<184 then [11717, 11719, 11731, 11743] else [11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839])))) else (if i<190 then (if i<187 then (if i<186 then [11863, 11867, 11887, 11897, 11903] else [11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959]) else (if i<188 then [11969, 11971, 11981, 11987, 12007, 12011] else (if i<189 then [12037, 12041, 12043, 12049, 12071, 12073] else [12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157]))) else (if i<192 then (if i<191 then [12161, 12163, 12197, 12203, 12211] else [12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281]) else (if i<193 then [12289, 12301, 12323, 12329, 12343, 12347] else (if i<194 then [12373, 12377, 12379, 12391, 12401, 12409, 12413] else [12421, 12433, 12437, 12451, 12457, 12473, 12479])))))) else (if i<214 then (if i<204 then (if i<199 then (if i<197 then (if i<196 then [12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541] else [12547, 12553, 12569, 12577, 12583, 12589, 12601]) else (if i<198 then [12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671] else [12689, 12697, 12703, 12713, 12721])) else (if i<201 then (if i<200 then [12739, 12743, 12757, 12763, 12781, 12791, 12799] else [12809, 12821, 12823, 12829, 12841, 12853]) else (if i<202 then [12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923] else (if i<203 then [12941, 12953, 12959, 12967, 12973, 12979, 12983] else [13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049])))) else (if i<209 then (if i<206 then (if i<205 then [13063, 13093, 13099, 13103, 13109] else [13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183]) else (if i<207 then [13187, 13217, 13219, 13229, 13241] else (if i<208 then [13249, 13259, 13267, 13291, 13297, 13309] else [13313, 13327, 13331, 13337, 13339, 13367]))) else (if i<211 then (if i<210 then [13381, 13397, 13399, 13411, 13417, 13421] else [13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499]) else (if i<212 then [13513, 13523, 13537, 13553, 13567] else (if i<213 then [13577, 13591, 13597, 13613, 13619, 13627] else [13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693]))))) else (if i<224 then (if i<219 then (if i<216 then (if i<215 then [13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759] else [13763, 13781, 13789, 13799, 13807]) else (if i<217 then [13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883] else (if i<218 then [13901, 13903, 13907, 13913, 13921, 13931, 13933] else [13963, 13967, 13997, 13999, 14009, 14011]))) else (if i<221 then (if i<220 then [14029, 14033, 14051, 14057, 14071] else [14081, 14083, 14087, 14107, 14143]) else (if i<222 then [14149, 14153, 14159, 14173, 14177, 14197, 14207] else (if i<223 then [14221, 14243, 14249, 14251] else [14281, 14293, 14303, 14321, 14323, 14327])))) else (if i<229 then (if i<226 then (if i<225 then [14341, 14347, 14369, 14387, 14389] else [14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461]) else (if i<227 then [14479, 14489, 14503, 14519] else (if i<228 then [14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591] else [14593, 14621, 14627, 14629, 14633, 14639, 14653]))) else (if i<231 then (if i<230 then [14657, 14669, 14683, 14699, 14713, 14717] else [14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783]) else (if i<232 then [14797, 14813, 14821, 14827, 14831, 14843] else (if i<233 then [14851, 14867, 14869, 14879, 14887, 14891, 14897] else [14923, 14929, 14939, 14947, 14951, 14957, 14969]))))))) else (if i<273 then (if i<253 then (if i<243 then (if i<238 then (if i<236 then (if i<235 then [14983, 15013, 15017, 15031] else [15053, 15061, 15073, 15077, 15083, 15091, 15101]) else (if i<237 then [15107, 15121, 15131, 15137, 15139, 15149, 15161] else [15173, 15187, 15193, 15199, 15217, 15227])) else (if i<240 then (if i<239 then [15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289] else [15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359]) else (if i<241 then [15361, 15373, 15377, 15383, 15391, 15401, 15413] else (if i<242 then [15427, 15439, 15443, 15451, 15461, 15467, 15473] else [15493, 15497, 15511, 15527, 15541, 15551])))) else (if i<248 then (if i<245 then (if i<244 then [15559, 15569, 15581, 15583, 15601, 15607] else [15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679]) else (if i<246 then [15683, 15727, 15731, 15733, 15737, 15739] else (if i<247 then [15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803] else [15809, 15817, 15823, 15859]))) else (if i<250 then (if i<249 then [15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923] else [15937, 15959, 15971, 15973, 15991]) else (if i<251 then [16001, 16007, 16033, 16057, 16061, 16063] else (if i<252 then [16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127] else [16139, 16141, 16183, 16187, 16189]))))) else (if i<263 then (if i<258 then (if i<255 then (if i<254 then [16193, 16217, 16223, 16229, 16231, 16249, 16253] else [16267, 16273, 16301, 16319]) else (if i<256 then [16333, 16339, 16349, 16361, 16363, 16369, 16381] else (if i<257 then [16411, 16417, 16421, 16427, 16433, 16447] else [16451, 16453, 16477, 16481, 16487, 16493]))) else (if i<260 then (if i<259 then [16519, 16529, 16547, 16553, 16561, 16567, 16573] else [16603, 16607, 16619, 16631, 16633]) else (if i<261 then [16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703] else (if i<262 then [16729, 16741, 16747, 16759, 16763] else [16787, 16811, 16823, 16829, 16831])))) else (if i<268 then (if i<265 then (if i<264 then [16843, 16871, 16879, 16883, 16889] else [16901, 16903, 16921, 16927, 16931, 16937, 16943]) else (if i<266 then [16963, 16979, 16981, 16987, 16993, 17011, 17021] else (if i<267 then [17027, 17029, 17033, 17041, 17047, 17053, 17077] else [17093, 17099, 17107, 17117, 17123, 17137]))) else (if i<270 then (if i<269 then [17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209] else [17231, 17239, 17257]) else (if i<271 then [17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341] else (if i<272 then [17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401] else [17417, 17419, 17431, 17443, 17449, 17467, 17471])))))) else (if i<292 then (if i<282 then (if i<277 then (if i<275 then (if i<274 then [17477, 17483, 17489, 17491, 17497, 17509, 17519] else [17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599]) else (if i<276 then [17609, 17623, 17627, 17657, 17659] else [17669, 17681, 17683, 17707, 17713])) else (if i<279 then (if i<278 then [17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791] else [17807, 17827, 17837, 17839, 17851]) else (if i<280 then [17863, 17881, 17891, 17903, 17909, 17911] else (if i<281 then [17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981] else [17987, 17989, 18013, 18041, 18043, 18047])))) else (if i<287 then (if i<284 then (if i<283 then [18049, 18059, 18061, 18077, 18089, 18097] else [18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169]) else (if i<285 then [18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233] else (if i<286 then [18251, 18253, 18257, 18269, 18287, 18289, 18301] else [18307, 18311, 18313, 18329, 18341, 18353, 18367]))) else (if i<289 then (if i<288 then [18371, 18379, 18397, 18401, 18413, 18427] else [18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493]) else (if i<290 then [18503, 18517, 18521, 18523, 18539, 18541, 18553] else (if i<291 then [18583, 18587, 18593, 18617] else [18637, 18661, 18671, 18679]))))) else (if i<302 then (if i<297 then (if i<294 then (if i<293 then [18691, 18701, 18713, 18719, 18731, 18743, 18749] else [18757, 18773, 18787, 18793, 18797, 18803]) else (if i<295 then [18839, 18859, 18869] else (if i<296 then [18899, 18911, 18913, 18917, 18919] else [18947, 18959, 18973, 18979, 19001]))) else (if i<299 then (if i<298 then [19009, 19013, 19031, 19037, 19051, 19069] else [19073, 19079, 19081, 19087, 19121]) else (if i<300 then [19139, 19141, 19157, 19163, 19181, 19183] else (if i<301 then [19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259] else [19267, 19273, 19289, 19301, 19309, 19319])))) else (if i<307 then (if i<304 then (if i<303 then [19333, 19373, 19379, 19381, 19387, 19391] else [19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447]) else (if i<305 then [19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507] else (if i<306 then [19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583] else [19597, 19603, 19609]))) else (if i<309 then (if i<308 then [19661, 19681, 19687, 19697, 19699, 19709] else [19717, 19727, 19739, 19751, 19753, 19759, 19763]) else (if i<310 then [19777, 19793, 19801, 19813, 19819] else (if i<311 then [19841, 19843, 19853, 19861, 19867, 19889, 19891] else [19913, 19919, 19927, 19937, 19949, 19961, 19963])))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pages : ∀ i : Fin 312, primes i = page i := by decide +kernel

private theorem mem_page {p : ℕ} (hp : p.Prime) (low : p<19968) : p ∈ primes (p/64) := by
  have eq : primes (p/64)=page (p/64) := pages ⟨p/64,by omega⟩
  simp only [eq, page, List.mem_filter, PrimeFilter.possiblePrime_prime p hp, and_true]
  exact List.mem_range'.mpr ⟨p%64,by omega,by omega⟩

def scanPages (visit : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, i =>
    (if lo ≤ 64*i ∧ 64*i+63 ≤ hi then (primes i).all visit else
      (primes i).all (fun p => if p<lo then true else if hi<p then true else visit p)) &&
    scanPages visit lo hi k (i+1)

private theorem page_mem (visit : ℕ → Bool) (lo hi k i p : ℕ)
    (hp : p.Prime) (hl : lo≤p) (hu : p≤hi) (hs : hi<19968)
    (hlo : i ≤ p/64) (hhi : p/64 < i+k)
    (h : scanPages visit lo hi k i=true) : visit p=true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [scanPages, Bool.and_eq_true] at h
    by_cases eq : i=p/64
    · subst i
      have mem := mem_page hp (by omega)
      have hit := h.1
      split at hit
      · exact List.all_eq_true.mp hit p mem
      · simpa [not_lt.mpr hl,not_lt.mpr hu] using List.all_eq_true.mp hit p mem
    · exact ih (i+1) (by omega) (by omega) h.2

def finish (visit : ℕ → Bool) (cap e fuel lo : ℕ) : Bool :=
  if e=1 ∧ cap<19968 then scanPages visit lo cap (cap/64+1-lo/64) (lo/64)
  else walk visit cap e fuel lo

theorem finish_mem (visit : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (hf : p-lo<fuel) (hh : finish visit cap e fuel lo=true) : visit p=true := by
  unfold finish at hh
  split at hh
  · rename_i hot
    rw [hot.1,pow_one] at hc
    exact page_mem visit lo cap _ _ p hp hl hc hot.2 (by omega) (by omega) hh
  · exact walk_mem _ _ _ _ _ _ hp hl hc hf hh


def branch (B : ℕ) (allowed reject : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then finish (fun p => let q := b*p^e; !allowed q || reject q) (B/b) e (B+1) lo else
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
        have hh := finish_mem _ _ _ _ _ p hp hlp last (by omega) br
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

end A340230.PrimeScanV0
end

section


namespace A340230.PairedGateV0

open ExactEnumeration

/-- The primes through 101 and their largest powers below 175. -/
def small : ℕ := 0xaf2fa8f8a2d02a93ae69c9f8987d5efe
def powers : ℕ := 0x1c38aa53309b071b9e15ce2291dd4a6b3499280
def mask : ℕ := powers*small

private theorem covered : ∀ p : Fin 103, p.val.Prime → p.val ∣ small := by decide +kernel
private theorem enough : ∀ x : Fin 175, x.val ∣ mask → x.val ∣ powers := by decide +kernel
private theorem primes : ∀ p : Fin 175, p.val.Prime → p.val ∣ mask → p.val < 103 := by decide +kernel

theorem lower {n t : ℕ} (hn : 0 < n) (count : n.divisors.card=t)
    (short : n.gcd mask < 175) :
    (n.gcd mask).divisors.card ∣ t ∧
    (n.gcd mask) * 103^(needed (t/(n.gcd mask).divisors.card)) ≤ n := by
  let g := n.gcd mask
  let r := n / g
  have dg : g ∣ n := Nat.gcd_dvd_left _ _
  have mg : g ∣ mask := Nat.gcd_dvd_right _ _
  have decomp : g*r=n := Nat.mul_div_cancel' dg
  have gn : 0<g := Nat.pos_of_dvd_of_pos dg hn
  have rn : r≠0 := by intro h; simp [h] at decomp; omega
  have rough (p : ℕ) (prime : p.Prime) (pr : p∣r) : 103≤p := by
    by_contra! h
    have dm : g*p ∣ mask := mul_dvd_mul (enough ⟨g,short⟩ mg) (covered ⟨p,h⟩ prime)
    have dn : g*p ∣ n := decomp ▸ mul_dvd_mul_left g pr
    have le := Nat.le_of_dvd gn (Nat.dvd_gcd dn dm)
    have gt := Nat.mul_lt_mul_of_pos_left prime.one_lt gn
    omega
  have co : g.Coprime r := by
    change g.gcd r = 1
    by_contra bad
    let p := (g.gcd r).minFac
    have hp := Nat.minFac_prime bad
    have pg : p ∣ g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left g r)
    have pr : p ∣ r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right g r)
    have hi := Nat.le_of_dvd gn pg
    exact (not_lt.mpr (rough p hp pr)) (primes ⟨p,lt_of_le_of_lt hi short⟩ hp (pg.trans mg))
  have num : g.divisors.card*r.divisors.card=t := by rw [←co.card_divisors_mul,decomp,count]
  have pos : 0<g.divisors.card := by exact Finset.card_pos.mpr ⟨1,by simp [gn.ne']⟩
  have eq : t/g.divisors.card=r.divisors.card := by rw [←num,Nat.mul_div_cancel_left _ pos]
  have chain := divisorChain_of_pos r 103 rn rough
  have lo := chain.rough_power (by decide) (needed_bound r.divisors.card)
  refine ⟨⟨_,num.symm⟩,?_⟩
  change g*103^(needed (t/g.divisors.card))≤n
  rw [eq,←decomp]
  exact Nat.mul_le_mul_left g lo

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem oddBound : ∀ x : Fin 175, x.val%2=1 → x.val%3≠0 →
    x.val.divisors.card ∣ 96 → 213536830506 < x.val*103^(needed (96/x.val.divisors.card)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem evenBound : ∀ x : Fin 140, x.val%2=0 → x.val%3≠0 →
    x.val.divisors.card ∣ 192 → 213536830506 < x.val*103^(needed (192/x.val.divisors.card)) := by
  decide +kernel

def impossible (q : ℕ) : Bool :=
  decide ((q-2).gcd mask < 175) || decide ((q-1).gcd mask < 140)

theorem passes (q : ℕ) (qb : 3≤q) (ub : q≤213536830506) (odd : q%2=1) (th : 3∣q)
    (h96 : (q-2).divisors.card=96) (h192 : (q-1).divisors.card=192) :
    impossible q=false := by
  let a := (q-2).gcd mask
  let b := (q-1).gcd mask
  have da : a ∣ q-2 := Nat.gcd_dvd_left _ _
  have db : b ∣ q-1 := Nat.gcd_dvd_left _ _
  have a2 : a%2=1 := by
    by_contra h
    have := (show 2 ∣ a by omega).trans da
    omega
  have a3 : a%3≠0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans da
    omega
  have b2 : b%2=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd (show 2∣q-1 by omega) (by decide))
  have b3 : b%3≠0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans db
    omega
  have largerA : ¬a < 175 := by
    intro h
    obtain ⟨hd,hl⟩ := lower (by omega) h96 h
    exact (not_lt.mpr (hl.trans (by omega))) (oddBound ⟨a,h⟩ a2 a3 hd)
  have largerB : ¬b < 140 := by
    intro h
    obtain ⟨hd,hl⟩ := lower (by omega) h192 (show b<175 by omega)
    exact (not_lt.mpr (hl.trans (by omega))) (evenBound ⟨b,h⟩ b2 b3 hd)
  change (decide (a<175) || decide (b<140))=false
  simp [largerA,largerB]

end A340230.PairedGateV0

namespace A340230.ReducedRunsV0
open SquarefulTrees

def reject (f : SquarefulTrees.Family) (K q : ℕ) : Bool := match f with
  | .left => ReducedCheck.alone (q-6) K 6
  | .right => ReducedCheck.alone (q-5) K 5
  | .paired => PairedGateV0.impossible q || ReducedCheck.paired (q-6) K
  | .half => ReducedCheck.alone (2*q-6) K 6

def subtree (f : SquarefulTrees.Family) (K : ℕ) (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  PrimeScanV0.tree (bound f) (allowed f) (reject f K) hint

def search (f : SquarefulTrees.Family) (K : ℕ) := subtree f K PrimeScanV0.empty 12 (divisorCount f K) (lower f) 1

theorem search_sound {f : SquarefulTrees.Family} {K q : ℕ} (hq : 0<q) (small : q≤bound f)
    (ht : q.divisors.card=divisorCount f K) (hlo : ∀ p, p.Prime → p∣q → lower f≤p)
    (hres : allowed f q=true) (checked : search f K=true) : reject f K q=true := by
  have c := divisorChain_of_pos q (lower f) (by omega) hlo
  rw [ht] at c
  simpa using PrimeScanV0.tree_sound (bound f) (allowed f) (reject f K) 12 (divisorCount f K)
    (lower f) q 1 (by decide) c (by simpa using small) (by simpa using hres) checked

end A340230.ReducedRunsV0
end

section

namespace A340230.ReducedRunsV0
open PrimePower

/-- A tree state packs a depth, a divisor count, the lower prime and the prefix product. -/
def packedCheck (f : SquarefulTrees.Family) (K : ℕ) (known : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  subtree f K known (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

def hit (atRow index : ℕ → ℕ) (size d t l b : ℕ) : Bool :=
  let i := index b
  let x := atRow i
  decide (i<size) && x%16 == d && x/16%2048 == t && x/32768%32768 == l && x/1073741824 == b

theorem hit_sound (f : SquarefulTrees.Family) (K : ℕ) (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheck f K PrimeScanV0.empty (atRow i)) 0 size)
    (d t l b : ℕ) (h : hit atRow index size d t l b=true) : subtree f K PrimeScanV0.empty d t l b=true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheck,hd,ht,hl,hb] using hrow

end A340230.ReducedRunsV0
end


namespace A340230.PairedPartsV0
open ReducedRunsV0 OMA.S_oeis_a340230

abbrev B := 213536830506
def primes : List ℕ := [3,5,7,11,13,17,19,23]
def key (ps : List ℕ) (n : ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod

private theorem strip_key {n p : ℕ} (pn : 0 < n) (hp : p.Prime) {ps : List ℕ} (sep : p ∉ ps) :
    let e := n.factorization p
    let u := n / p^e
    key (p::ps) n = p^e * key ps u := by
  let e := n.factorization p
  let u := n / p^e
  have hu : 0 < u := Nat.ordCompl_pos p pn.ne'
  have hm : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
  change p^e * key ps n = p^e * key ps u
  congr 1
  unfold key
  congr 1
  apply List.map_congr_left
  intro s hs
  have ne : s ≠ p := by intro eq; exact sep (eq ▸ hs)
  have zero : p.factorization s=0 := by
    rw [hp.factorization]
    simp [ne]
  have heq : n.factorization s = u.factorization s := by
    rw [←hm, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply,zero,smul_zero,zero_add]
  rw [heq]

def sweep (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(ExactEnumeration.needed t) ≤ B
    then root d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then sweep L U root ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true

private theorem key_pos (ps : List ℕ) (n : ℕ) (prime : ∀ p∈ps, Nat.Prime p) :
    0 < key ps n := by
  induction ps with
  | nil => simp [key]
  | cons p ps ih =>
    have hp := prime p (by simp)
    have htail := ih (fun q hq => prime q (by simp [hq]))
    change 0 < p^_ * key ps n
    exact Nat.mul_pos (pow_pos hp.pos _) htail

theorem sweep_sound (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, root d t b = true → subtree .paired 6 PrimeScanV0.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (cnt : n.divisors.card=t)
    (rough : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : sweep L U root ps d t b=true) :
    (PairedGateV0.impossible (b*n) || ReducedCheck.paired (b*n-6) 6)=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := divisorChain_of_pos n 29 pn.ne' (by
      intro p hp hd
      simpa using (rough p hp hd))
    rw [cnt] at c
    have pow_le := c.rough_power (by decide) (ExactEnumeration.needed_bound t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have thr : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have atRoot : root d t b = true := by simpa [sweep,l,u,thr,small] using ok
    exact PrimeScanV0.tree_sound (SquarefulTrees.bound .paired) (SquarefulTrees.allowed .paired)
      (reject .paired 6) d t 29 n b pb c (by simpa [SquarefulTrees.bound] using size)
      (by rfl) (root_ok d t b atRoot)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have tailprime : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,cnt,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have keyeq : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [strip_key pn hp dp.1, Nat.mul_assoc]
    have live : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (key_pos (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have bpow : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt bpow
      simp [List.mem_range]; omega
    simp only [sweep,if_neg live,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 tailprime pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v primev hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases rough v primev hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (keyeq ▸ lower) (keyeq ▸ upper) (keyeq ▸ three) next
    simpa only [eq] using a

private theorem root_checks (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key primes q) (hi : key primes q < U)
    (root : ℕ → ℕ → ℕ → Bool) (root_ok : ∀ d t b, root d t b=true →
       subtree .paired 6 PrimeScanV0.empty d t 29 b = true)
    (checked : sweep L U root primes 12 384 1=true) :
    (PairedGateV0.impossible (q) || ReducedCheck.paired (q-6) 6)=true := by
  have pp : ∀ p∈primes, Nat.Prime p := by decide
  have rough : ∀ p, p.Prime → p∣q → p∈primes ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈primes := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key primes q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using sweep_sound L U root root_ok primes 12 384 1 q (by decide) pp pos (by decide)
    ht rough (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked

theorem lower_bound (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, root d t b=true → subtree .paired 6 PrimeScanV0.empty d t 29 b=true)
    (checked : sweep L U root primes 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key primes (m+6) ∧ key primes (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key primes (m+5) ∧ key primes (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := root_checks (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ root_ok checked
    have ok := PairedGateV0.passes (m+6) (by omega) (by omega) (by omega) h3
      (by rw [show m+6-2=m+4 by omega]; exact h 4 (by decide))
      (by rw [show m+6-1=m+5 by omega]; exact h 5 (by decide))
    rw [ok, Bool.false_or] at r
    simp [ReducedCheck.paired_left_false pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := root_checks (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ root_ok checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    have ok := PairedGateV0.passes (m+5) (by omega) (by omega) (by omega) h3
      (by rw [show m+5-2=m+3 by omega]; exact h 3 (by decide))
      (by rw [show m+5-1=m+4 by omega]; exact h 4 (by decide))
    rw [ok, Bool.false_or] at r
    rw [ReducedCheck.paired_right_false h'] at r
    exact Bool.noConfusion r
end A340230.PairedPartsV0

namespace A340230.PairedLeafV0
open ReducedRunsV0 PrimePower PairedPartsV0

private def aw0 : Array ℕ := #[0x124b78c00f0048, 0x1271b4400f0047, 0x12c26ac00f0046, 0x12c85d400f0047, 0x12e466c00f0047, 0x12ef9dc00f0046, 0x133883400f0047, 0x138e7840100048, 0x13b756c0100047, 0x140984400f0047, 0x140d9e40100046, 0x1413f9c0100047, 0x141569400f0046, 0x142b80400f0046, 0x1431f240100047, 0x143def40100046, 0x148bdbc0100047, 0x14924dc00f0046, 0x14e743c00f0046, 0x14ede4400f0047, 0x156941400f0046, 0x156b46c0100047, 0x1577fdc0100046, 0x158f9ac0100046, 0x1597fbc00f0046, 0x15a3e0c00f0047, 0x15fd7f40100046, 0x16329cc00f0047, 0x16585140100046, 0x165f66c0100047, 0x16e345c0100046, 0x17153940100046]

private def aw1 : Array ℕ := #[0x1721f040100047, 0x175776c0130048, 0x17883e40130047, 0x17ba8440100047, 0x17ef38c0130046, 0x17f6cf40130047, 0x181a94c0130047, 0x1828e3c0130046, 0x1885e540130047, 0x19908e40130047, 0x199fbb40130046, 0x19bbea40130046, 0x19dd75c0150048, 0x1a138340150047, 0x1a3f13c0130046, 0x1a859fc0150046, 0x1a8e0840150047, 0x1aab79c0130046, 0x1ab3ee40130047, 0x1ab5abc0150047, 0x1ac586c0150046, 0x1b207540160048, 0x1b2c9640150047, 0x1b515340130046, 0x1b5925c0160047, 0x1b8cf1c0130046, 0x1b9c1ec0130047, 0x1bd0d340160046, 0x1bd9a4c0160047, 0x1c033740160047, 0x1c13d840160046, 0x1c523ac0130047]

private def aw2 : Array ℕ := #[0x1c541340150047, 0x1c64e440150046, 0x1c7feec0160047, 0x1c841f40150046, 0x1d1576c0150046, 0x1d8d94c0150046, 0x1d96f340150047, 0x1da67440180048, 0x1db5d5c0160047, 0x1dc778c0160046, 0x1de46ac0180047, 0x1de839c0160046, 0x1e455c40150046, 0x1e673a40180046, 0x1e70ddc0180047, 0x1e80a840160046, 0x1e876cc0150046, 0x1e983dc0150047, 0x1e9e4e40180047, 0x1eb07b40180046, 0x1efea240160046, 0x1f0875c0160047, 0x1f269fc0180047, 0x1f6209c0150047, 0x1fbf60c0160046, 0x2004aa40160046, 0x20164d40160047, 0x20795ac0180047, 0x208ca1c0180046, 0x20b06ec0180046, 0x20e9f140160047, 0x21570b40180046]

private def aw3 : Array ℕ := #[0x216f72c01b0048, 0x21b552401b0047, 0x21e0bd40180046, 0x21eb7ac0180047, 0x2248d4c01b0046, 0x2253b3401b0047, 0x2286f0c01b0047, 0x229b6fc01b0046, 0x22b369c0180046, 0x22ff2540180046, 0x23126c40180047, 0x2320a9401b0047, 0x23f9c040180047, 0x249ea2401b0047, 0x24b45f401b0046, 0x24dcbe401b0046, 0x253871401e0048, 0x258639c01e0047, 0x25989fc01b0046, 0x262a6f401e0046, 0x2633e5c01b0046, 0x263688c01e0047, 0x264002401b0047, 0x266f93401e0047, 0x267b70c01f0048, 0x268664401e0046, 0x26cbdc401f0047, 0x271ab2c01e0047, 0x272177401b0046, 0x2775a2c01f0046, 0x2776ddc01b0046, 0x278225401f0047]

private def aw4 : Array ℕ := #[0x278c9ac01b0047, 0x27bd1ec01f0047, 0x27d4b5c01f0046, 0x286e0b401f0047, 0x289176c01b0047, 0x28c3e9c01e0047, 0x28dc1cc01e0046, 0x29090dc01e0046, 0x29da34401e0046, 0x2a25ac401f0047, 0x2a3eb1401f0046, 0x2a446f40220048, 0x2a6d28401f0046, 0x2a870e401e0046, 0x2a9489c01e0047, 0x2a9cc3c0220047, 0x2b4565c01f0046, 0x2b573d40220046, 0x2b64fac0220047, 0x2b8f84c01e0046, 0x2ba5c140220047, 0x2bbfaa40220046, 0x2bee96401e0046, 0x2bf81bc01f0046, 0x2c060c401f0047, 0x2c06c9401e0047, 0x2c6814c0220047, 0x2cca6e40240048, 0x2d0989401f0046, 0x2d2808c0240047, 0x2d292d401e0047, 0x2d6bd3c01f0046]

private def aw5 : Array ℕ := #[0x2d84d8c01f0047, 0x2deda440240046, 0x2dfc33c0240047, 0x2e0d6dc0250048, 0x2e40d840240047, 0x2e4af3c0220047, 0x2e5c4d40240046, 0x2e666ec0220046, 0x2e6dab40250047, 0x2e9977c0220046, 0x2eb114c01f0047, 0x2f0ec5c0240047, 0x2f38d7c0250046, 0x2f47d040250047, 0x2f86fa40220046, 0x2f8e63c0250047, 0x2faa9ec0250046, 0x304b4440220046, 0x305a93c0220047, 0x30621e40250047, 0x310e78c0240047, 0x312b97c0240046, 0x3161acc0240046, 0x317796c0220046, 0x31d66c40280048, 0x31e38c40220046, 0x31ff0740220047, 0x323e92c0280047, 0x325d5d40240046, 0x32703b40250047, 0x328e2c40250046, 0x32c5c740250046]

private def aw6 : Array ℕ := #[0x331a7240280046, 0x332aa5c0280047, 0x332d5f40240046, 0x333d98c0240047, 0x3348cb40220047, 0x33770640280047, 0x33959340280046, 0x33c88ec0250046, 0x345c27c0280047, 0x345c6b402a0048, 0x346b9fc0240046, 0x349e6cc0250046, 0x34af1b40250047, 0x34c9d7c02a0047, 0x34de0740240046, 0x34fb2640240047, 0x35b0d9402a0046, 0x35c1dec02a0047, 0x35e5a440250046, 0x36121d402a0047, 0x363236402a0046, 0x36589a40240047, 0x365b44c0250046, 0x367935c0250047, 0x369582c0280047, 0x36b5e9c0280046, 0x36f216c0280046, 0x3702d8c02a0047, 0x37e081c0250047, 0x380a2340280046, 0x382569c02d0048, 0x389abf402d0047]

private def aw7 : Array ℕ := #[0x38f19540280046, 0x3903a2c0280047, 0x395907c02a0047, 0x397b12c02a0046, 0x399273c02d0046, 0x39a4b4402d0047, 0x39ba4bc02a0046, 0x39fabfc02d0047, 0x3a1d2ac02d0046, 0x3a53b1c0280046, 0x3ad2fd40280046, 0x3ae086402a0046, 0x3af36440280047, 0x3afce2402d0047, 0x3bd3b0402a0046, 0x3be6a7c02a0047, 0x3c783840280047, 0x3d3167c0310048, 0x3d47bac02a0046, 0x3d7e4f402d0047, 0x3da2d0402d0046, 0x3db14940310047, 0x3dcd78402a0046, 0x3de69b402d0046, 0x3def83402a0047, 0x3ebf41c0310046, 0x3ed32640310047, 0x3f221ac02d0046, 0x3f30edc0310047, 0x3f5670c0310046, 0x3f8807402a0047, 0x3fb766c0330048]

private def aw8 : Array ℕ := #[0x4026d8c02d0046, 0x403b2f402d0047, 0x403c8e40330047, 0x404a4440310047, 0x40fa6640340048, 0x4155a8c0330046, 0x416a5f40330047, 0x418230c0340047, 0x41b5c8402d0046, 0x41cc04c0330047, 0x41f313c0330046, 0x424530c02d0046, 0x4269b1c02d0047, 0x42a0dc40340046, 0x42b5fbc0340047, 0x42f0f540330047, 0x43055940310047, 0x43199040340047, 0x432d2240310046, 0x43416540340046, 0x43770540310046, 0x441fbdc02d0047, 0x44444dc0340047, 0x44cee0c0310046, 0x45c8de40330047, 0x45eb0ec0310046, 0x45f24b40330046, 0x46013940310047, 0x463f3a40330046, 0x479dda40310046, 0x47a543c0330046, 0x483a26c0310046]

private def aw9 : Array ℕ := #[0x4861efc0310047, 0x48cd29c0330046, 0x48e43e40330047, 0x4a3f5bc0310047, 0x3c19efaec00f0028, 0x3c978926400f0027, 0x3da0b0b0c00f0026, 0x3db43a57400f0027, 0x3e10558cc00f0027, 0x3e352d3bc00f0026, 0x3f24a72d400f0027, 0x41d34376400f0027, 0x41fa56c3400f0026, 0x4242e852400f0026, 0x4394a16bc00f0026, 0x44abbd91c00f0026, 0x44c182d6400f0027, 0x4656c75b400f0026, 0x46f04a09c00f0026, 0x47175d56c00f0027, 0x48ec44f2c00f0027, 0x4969d16840100028, 0x4a033ca6c0100027, 0x4b471f0e40100026, 0x4b5efc89c0100027, 0x4bcf7e6240100027, 0x4bfc7f1f40100026, 0x4d2103ebc0100027]

private def aAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then aw0 else aw1) else (if j < 3 then aw2 else (if j < 4 then aw3 else aw4))) else (if j < 7 then (if j < 6 then aw5 else aw6) else (if j < 8 then aw7 else (if j < 9 then aw8 else aw9)))))[i%32]?.getD 0

private def aIx (b : ℕ) : ℕ := (if b < 11838645 then (if b < 7996065 then (if b < 6333327 then (if b < 5486481 then (if b < 5252625 then (if b < 4952475 then (if b < 4917675 then (if b < 4835025 then 0 else 1) else (if b < 4923765 then 2 else 3)) else (if b < 5038605 then (if b < 4963959 then 4 else 5) else (if b < 5126625 then 6 else (if b < 5168475 then 7 else 8)))) else (if b < 5294025 then (if b < 5263335 then (if b < 5256825 then 9 else 10) else (if b < 5264805 then 11 else (if b < 5287425 then 12 else 13))) else (if b < 5386095 then (if b < 5306301 then 14 else 15) else (if b < 5392695 then 16 else (if b < 5479695 then 17 else 18))))) else (if b < 5864859 then (if b < 5660655 then (if b < 5614875 then (if b < 5612805 then 19 else 20) else (if b < 5627895 then 21 else (if b < 5652075 then 22 else 23))) else (if b < 5764605 then (if b < 5672835 then 24 else 25) else (if b < 5818995 then 26 else (if b < 5857605 then 27 else 28)))) else (if b < 6168825 then (if b < 6051045 then (if b < 5999895 then 29 else 30) else (if b < 6064065 then 31 else (if b < 6118875 then 32 else 33))) else (if b < 6274275 then (if b < 6220305 then 34 else 35) else (if b < 6282045 then 36 else (if b < 6318675 then 37 else 38)))))) else (if b < 7291725 then (if b < 6991335 then (if b < 6780375 then (if b < 6701625 then (if b < 6428565 then 39 else 40) else (if b < 6717165 then 41 else (if b < 6746025 then 42 else 43))) else (if b < 6880335 then (if b < 6835725 then 44 else 45) else (if b < 6952575 then 46 else (if b < 6961185 then 47 else 48)))) else (if b < 7123545 then (if b < 7001775 then (if b < 6999993 then 49 else 50) else (if b < 7018011 then 51 else (if b < 7111125 then 52 else 53))) else (if b < 7169175 then (if b < 7161165 then 54 else 55) else (if b < 7222215 then 56 else (if b < 7237755 then 57 else 58))))) else (if b < 7747155 then (if b < 7426125 then (if b < 7343325 then (if b < 7300755 then 59 else 60) else (if b < 7360353 then 61 else (if b < 7424235 then 62 else 63))) else (if b < 7471035 then (if b < 7443345 then 64 else 65) else (if b < 7475325 then 66 else (if b < 7624155 then 67 else 68)))) else (if b < 7836075 then (if b < 7772625 then (if b < 7756749 then 69 else 70) else (if b < 7788375 then 71 else (if b < 7806435 then 72 else 73))) else (if b < 7935345 then (if b < 7839975 then 74 else 75) else (if b < 7970025 then 76 else (if b < 7979895 then 77 else 78))))))) else (if b < 10027017 then (if b < 8880885 then (if b < 8322435 then (if b < 8045037 then (if b < 8020215 then (if b < 8002995 then 79 else 80) else (if b < 8026425 then 81 else 82)) else (if b < 8135127 then (if b < 8125065 then 83 else 84) else (if b < 8166015 then 85 else (if b < 8226855 then 86 else 87)))) else (if b < 8569275 then (if b < 8411445 then (if b < 8393385 then 88 else 89) else (if b < 8512875 then 90 else (if b < 8532615 then 91 else 92))) else (if b < 8739885 then (if b < 8628165 then 93 else 94) else (if b < 8764875 then 95 else (if b < 8836425 then 96 else 97))))) else (if b < 9430785 then (if b < 9072063 then (if b < 8987475 then (if b < 8891883 then 98 else 99) else (if b < 8998605 then 100 else (if b < 9051075 then 101 else 102))) else (if b < 9174165 then (if b < 9096615 then 103 else 104) else (if b < 9193905 then 105 else (if b < 9208485 then 106 else 107)))) else (if b < 9836775 then (if b < 9621885 then (if b < 9599625 then 108 else 109) else (if b < 9663225 then 110 else (if b < 9757125 then 111 else 112))) else (if b < 10004925 then (if b < 9855615 then 113 else 114) else (if b < 10014615 then 115 else (if b < 10017315 then 116 else 117)))))) else (if b < 11074245 then (if b < 10367595 then (if b < 10250955 then (if b < 10087875 then (if b < 10075725 then 118 else 119) else (if b < 10099089 then 120 else (if b < 10170225 then 121 else 122))) else (if b < 10344075 then (if b < 10257885 then 123 else 124) else (if b < 10345335 then 125 else (if b < 10356885 then 126 else 127)))) else (if b < 10686375 then (if b < 10441431 then (if b < 10417275 then 128 else 129) else (if b < 10598445 then 130 else (if b < 10634715 then 131 else 132))) else (if b < 10757175 then (if b < 10711155 then 133 else 134) else (if b < 10971345 then 135 else (if b < 11048625 then 136 else 137))))) else (if b < 11441925 then (if b < 11170575 then (if b < 11121825 then (if b < 11080125 then 138 else 139) else (if b < 11148345 then 140 else (if b < 11162151 then 141 else 142))) else (if b < 11361525 then (if b < 11343255 then 143 else 144) else (if b < 11375595 then 145 else (if b < 11419155 then 146 else 147)))) else (if b < 11541285 then (if b < 11516505 then (if b < 11468457 then 148 else 149) else (if b < 11526255 then 150 else (if b < 11540529 then 151 else 152))) else (if b < 11741625 then (if b < 11640915 then 153 else 154) else (if b < 11806245 then 155 else (if b < 11837475 then 156 else 157)))))))) else (if b < 15463305 then (if b < 13491225 then (if b < 12659985 then (if b < 12163515 then (if b < 12054735 then (if b < 11932515 then (if b < 11906895 then 158 else 159) else (if b < 12039825 then 160 else 161)) else (if b < 12125025 then (if b < 12072375 then 162 else 163) else (if b < 12135375 then 164 else (if b < 12153141 then 165 else 166)))) else (if b < 12378975 then (if b < 12215775 then (if b < 12170925 then 167 else 168) else (if b < 12239955 then 169 else (if b < 12335895 then 170 else 171))) else (if b < 12458985 then (if b < 12394305 then 172 else 173) else (if b < 12466575 then 174 else (if b < 12495483 then 175 else 176))))) else (if b < 13171275 then (if b < 12945075 then (if b < 12683385 then (if b < 12675663 then 177 else 178) else (if b < 12859875 then 179 else (if b < 12889695 then 180 else 181))) else (if b < 13064625 then (if b < 12967515 then 182 else 183) else (if b < 13078065 then 184 else (if b < 13106205 then 185 else 186)))) else (if b < 13396425 then (if b < 13222125 then (if b < 13202805 then 187 else 188) else (if b < 13252785 then 189 else (if b < 13309725 then 190 else 191))) else (if b < 13415805 then (if b < 13413015 then 192 else 193) else (if b < 13432419 then 194 else (if b < 13443885 then 195 else 196)))))) else (if b < 14342055 then (if b < 13888665 then (if b < 13741695 then (if b < 13574715 then (if b < 13522509 then 197 else 198) else (if b < 13725855 then 199 else (if b < 13726125 then 200 else 201))) else (if b < 13810797 then (if b < 13793715 then 202 else 203) else (if b < 13838175 then 204 else (if b < 13858845 then 205 else 206)))) else (if b < 14207193 then (if b < 14092155 then (if b < 14074725 then 207 else 208) else (if b < 14128785 then 209 else (if b < 14174325 then 210 else 211))) else (if b < 14249235 then (if b < 14246505 then 212 else 213) else (if b < 14279895 then 214 else (if b < 14308875 then 215 else 216))))) else (if b < 15068235 then (if b < 14718375 then (if b < 14420835 then (if b < 14403675 then 217 else 218) else (if b < 14647815 then 219 else (if b < 14690445 then 220 else 221))) else (if b < 14927445 then (if b < 14838525 then 222 else 223) else (if b < 14945931 then 224 else (if b < 15033375 then 225 else 226)))) else (if b < 15234219 then (if b < 15110865 then (if b < 15092175 then 227 else 228) else (if b < 15132975 then 229 else (if b < 15198975 then 230 else 231))) else (if b < 15420405 then (if b < 15290055 then 232 else 233) else (if b < 15434265 then 234 else (if b < 15453585 then 235 else 236))))))) else (if b < 17685525 then (if b < 16816995 then (if b < 16201185 then (if b < 16041375 then (if b < 15702687 then (if b < 15683265 then 237 else 238) else (if b < 15851745 then 239 else 240)) else (if b < 16120125 then (if b < 16064235 then 241 else 242) else (if b < 16157505 then 243 else (if b < 16172325 then 244 else 245)))) else (if b < 16549995 then (if b < 16236045 then (if b < 16226925 then 246 else 247) else (if b < 16448775 then 248 else (if b < 16469145 then 249 else 250))) else (if b < 16603587 then (if b < 16565175 then 251 else 252) else (if b < 16654365 then 253 else (if b < 16702875 then 254 else 255))))) else (if b < 17288271 then (if b < 17127075 then (if b < 16839225 then (if b < 16837821 then 256 else 257) else (if b < 16853265 then 258 else (if b < 17033625 then 259 else 260))) else (if b < 17172675 then (if b < 17148285 then 261 else 262) else (if b < 17225505 then 263 else (if b < 17248275 then 264 else 265)))) else (if b < 17548245 then (if b < 17409735 then (if b < 17372355 then 266 else 267) else (if b < 17466225 then 268 else (if b < 17487855 then 269 else 270))) else (if b < 17589825 then (if b < 17569125 then 271 else 272) else (if b < 17609865 then 273 else (if b < 17630613 then 274 else 275)))))) else (if b < 4165031475 then (if b < 18781455 then (if b < 18328635 then (if b < 17895735 then (if b < 17858295 then 276 else 277) else (if b < 18037635 then 278 else (if b < 18293625 then 279 else 280))) else (if b < 18351333 then (if b < 18336045 then 281 else 282) else (if b < 18414825 then 283 else (if b < 18773865 then 284 else 285)))) else (if b < 19463535 then (if b < 18974655 then (if b < 18933915 then 286 else 287) else (if b < 19084455 then 288 else (if b < 19108089 then 289 else 290))) else (if b < 4066256025 then (if b < 4033330875 then 291 else 292) else (if b < 4135764675 then 293 else (if b < 4140886365 then 294 else 295))))) else (if b < 4760610855 then (if b < 4446724425 then (if b < 4237466805 then (if b < 4174689519 then 296 else 297) else (if b < 4417457625 then 298 else (if b < 4427701005 then 299 else 300))) else (if b < 4608423495 then (if b < 4535256495 then 301 else 302) else (if b < 4614130521 then 303 else (if b < 4720369005 then 304 else 305)))) else (if b < 5051808825 then (if b < 4893774795 then (if b < 4770854235 then 306 else 307) else (if b < 4926686625 then 308 else (if b < 4966904475 then 309 else 310))) else (if b < 5087558025 then (if b < 5058064935 then 311 else 312) else (if b < 5099355261 then 313 else (if b < 5176037295 then 314 else 315)))))))))

private def aKnown := hit aAt aIx 316

private def aOK (i : ℕ) := packedCheck .paired 6 PrimeScanV0.empty (aAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah0 : RowSpan aOK 0 4 :=
  rowBlock_sound aOK 4 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah4 : RowSpan aOK 4 8 :=
  rowBlock_sound aOK 4 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah8 : RowSpan aOK 8 12 :=
  rowBlock_sound aOK 4 8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah12 : RowSpan aOK 12 16 :=
  rowBlock_sound aOK 4 12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah16 : RowSpan aOK 16 20 :=
  rowBlock_sound aOK 4 16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah20 : RowSpan aOK 20 24 :=
  rowBlock_sound aOK 4 20 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah24 : RowSpan aOK 24 28 :=
  rowBlock_sound aOK 4 24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah28 : RowSpan aOK 28 32 :=
  rowBlock_sound aOK 4 28 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah32 : RowSpan aOK 32 36 :=
  rowBlock_sound aOK 4 32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah36 : RowSpan aOK 36 40 :=
  rowBlock_sound aOK 4 36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah40 : RowSpan aOK 40 44 :=
  rowBlock_sound aOK 4 40 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah44 : RowSpan aOK 44 48 :=
  rowBlock_sound aOK 4 44 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah48 : RowSpan aOK 48 52 :=
  rowBlock_sound aOK 4 48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah52 : RowSpan aOK 52 56 :=
  rowBlock_sound aOK 4 52 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah56 : RowSpan aOK 56 60 :=
  rowBlock_sound aOK 4 56 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah60 : RowSpan aOK 60 64 :=
  rowBlock_sound aOK 4 60 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah64 : RowSpan aOK 64 68 :=
  rowBlock_sound aOK 4 64 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah68 : RowSpan aOK 68 72 :=
  rowBlock_sound aOK 4 68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah72 : RowSpan aOK 72 76 :=
  rowBlock_sound aOK 4 72 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah76 : RowSpan aOK 76 80 :=
  rowBlock_sound aOK 4 76 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah80 : RowSpan aOK 80 84 :=
  rowBlock_sound aOK 4 80 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah84 : RowSpan aOK 84 88 :=
  rowBlock_sound aOK 4 84 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah88 : RowSpan aOK 88 92 :=
  rowBlock_sound aOK 4 88 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah92 : RowSpan aOK 92 96 :=
  rowBlock_sound aOK 4 92 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah96 : RowSpan aOK 96 100 :=
  rowBlock_sound aOK 4 96 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah100 : RowSpan aOK 100 104 :=
  rowBlock_sound aOK 4 100 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah104 : RowSpan aOK 104 108 :=
  rowBlock_sound aOK 4 104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah108 : RowSpan aOK 108 112 :=
  rowBlock_sound aOK 4 108 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah112 : RowSpan aOK 112 116 :=
  rowBlock_sound aOK 4 112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah116 : RowSpan aOK 116 120 :=
  rowBlock_sound aOK 4 116 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah120 : RowSpan aOK 120 124 :=
  rowBlock_sound aOK 4 120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah124 : RowSpan aOK 124 128 :=
  rowBlock_sound aOK 4 124 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah128 : RowSpan aOK 128 132 :=
  rowBlock_sound aOK 4 128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah132 : RowSpan aOK 132 136 :=
  rowBlock_sound aOK 4 132 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah136 : RowSpan aOK 136 140 :=
  rowBlock_sound aOK 4 136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah140 : RowSpan aOK 140 144 :=
  rowBlock_sound aOK 4 140 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah144 : RowSpan aOK 144 148 :=
  rowBlock_sound aOK 4 144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah148 : RowSpan aOK 148 152 :=
  rowBlock_sound aOK 4 148 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah152 : RowSpan aOK 152 156 :=
  rowBlock_sound aOK 4 152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah156 : RowSpan aOK 156 160 :=
  rowBlock_sound aOK 4 156 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah160 : RowSpan aOK 160 164 :=
  rowBlock_sound aOK 4 160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah164 : RowSpan aOK 164 168 :=
  rowBlock_sound aOK 4 164 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah168 : RowSpan aOK 168 172 :=
  rowBlock_sound aOK 4 168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah172 : RowSpan aOK 172 176 :=
  rowBlock_sound aOK 4 172 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah176 : RowSpan aOK 176 180 :=
  rowBlock_sound aOK 4 176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah180 : RowSpan aOK 180 184 :=
  rowBlock_sound aOK 4 180 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah184 : RowSpan aOK 184 188 :=
  rowBlock_sound aOK 4 184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah188 : RowSpan aOK 188 192 :=
  rowBlock_sound aOK 4 188 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah192 : RowSpan aOK 192 196 :=
  rowBlock_sound aOK 4 192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah196 : RowSpan aOK 196 200 :=
  rowBlock_sound aOK 4 196 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah200 : RowSpan aOK 200 204 :=
  rowBlock_sound aOK 4 200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah204 : RowSpan aOK 204 208 :=
  rowBlock_sound aOK 4 204 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah208 : RowSpan aOK 208 212 :=
  rowBlock_sound aOK 4 208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah212 : RowSpan aOK 212 216 :=
  rowBlock_sound aOK 4 212 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah216 : RowSpan aOK 216 220 :=
  rowBlock_sound aOK 4 216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah220 : RowSpan aOK 220 224 :=
  rowBlock_sound aOK 4 220 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah224 : RowSpan aOK 224 228 :=
  rowBlock_sound aOK 4 224 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah228 : RowSpan aOK 228 232 :=
  rowBlock_sound aOK 4 228 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah232 : RowSpan aOK 232 236 :=
  rowBlock_sound aOK 4 232 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah236 : RowSpan aOK 236 240 :=
  rowBlock_sound aOK 4 236 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah240 : RowSpan aOK 240 244 :=
  rowBlock_sound aOK 4 240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah244 : RowSpan aOK 244 248 :=
  rowBlock_sound aOK 4 244 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah248 : RowSpan aOK 248 252 :=
  rowBlock_sound aOK 4 248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah252 : RowSpan aOK 252 256 :=
  rowBlock_sound aOK 4 252 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah256 : RowSpan aOK 256 260 :=
  rowBlock_sound aOK 4 256 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah260 : RowSpan aOK 260 264 :=
  rowBlock_sound aOK 4 260 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah264 : RowSpan aOK 264 268 :=
  rowBlock_sound aOK 4 264 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah268 : RowSpan aOK 268 272 :=
  rowBlock_sound aOK 4 268 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah272 : RowSpan aOK 272 276 :=
  rowBlock_sound aOK 4 272 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah276 : RowSpan aOK 276 280 :=
  rowBlock_sound aOK 4 276 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah280 : RowSpan aOK 280 284 :=
  rowBlock_sound aOK 4 280 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah284 : RowSpan aOK 284 288 :=
  rowBlock_sound aOK 4 284 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah288 : RowSpan aOK 288 292 :=
  rowBlock_sound aOK 4 288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah292 : RowSpan aOK 292 296 :=
  rowBlock_sound aOK 4 292 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah296 : RowSpan aOK 296 300 :=
  rowBlock_sound aOK 4 296 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah300 : RowSpan aOK 300 304 :=
  rowBlock_sound aOK 4 300 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah304 : RowSpan aOK 304 308 :=
  rowBlock_sound aOK 4 304 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah308 : RowSpan aOK 308 312 :=
  rowBlock_sound aOK 4 308 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah312 : RowSpan aOK 312 316 :=
  rowBlock_sound aOK 4 312 (by decide +kernel)

private theorem aAll : RowSpan aOK 0 316 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah0 ah4) (RowSpan.join ah8 ah12)) (RowSpan.join (RowSpan.join ah16 ah20) (RowSpan.join ah24 (RowSpan.join ah28 ah32)))) (RowSpan.join (RowSpan.join (RowSpan.join ah36 ah40) (RowSpan.join ah44 (RowSpan.join ah48 ah52))) (RowSpan.join (RowSpan.join ah56 ah60) (RowSpan.join ah64 (RowSpan.join ah68 ah72))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah76 ah80) (RowSpan.join ah84 (RowSpan.join ah88 ah92))) (RowSpan.join (RowSpan.join ah96 ah100) (RowSpan.join ah104 (RowSpan.join ah108 ah112)))) (RowSpan.join (RowSpan.join (RowSpan.join ah116 ah120) (RowSpan.join ah124 (RowSpan.join ah128 ah132))) (RowSpan.join (RowSpan.join ah136 ah140) (RowSpan.join ah144 (RowSpan.join ah148 ah152)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah156 ah160) (RowSpan.join ah164 (RowSpan.join ah168 ah172))) (RowSpan.join (RowSpan.join ah176 ah180) (RowSpan.join ah184 (RowSpan.join ah188 ah192)))) (RowSpan.join (RowSpan.join (RowSpan.join ah196 ah200) (RowSpan.join ah204 (RowSpan.join ah208 ah212))) (RowSpan.join (RowSpan.join ah216 ah220) (RowSpan.join ah224 (RowSpan.join ah228 ah232))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah236 ah240) (RowSpan.join ah244 (RowSpan.join ah248 ah252))) (RowSpan.join (RowSpan.join ah256 ah260) (RowSpan.join ah264 (RowSpan.join ah268 ah272)))) (RowSpan.join (RowSpan.join (RowSpan.join ah276 ah280) (RowSpan.join ah284 (RowSpan.join ah288 ah292))) (RowSpan.join (RowSpan.join ah296 ah300) (RowSpan.join ah304 (RowSpan.join ah308 ah312)))))))

private theorem aSound : ∀ d t l b, aKnown d t l b = true → subtree .paired 6 PrimeScanV0.empty d t l b=true :=
  hit_sound _ _ aAt aIx 316 aAll

private def rw0 : Array ℕ := #[0xa17fc00e8089, 0xa1d0c00e8109, 0xa2d1400e8088, 0xa3cec00e80c7, 0xa473c00e80c9, 0xa599c00e8087, 0xa5ce400e8088, 0xa6c5c00e8088, 0xa728c00e8087, 0xa9ac400e8088, 0xa9d3400e8109, 0xaa46c00e8108, 0xabd5c00e80c9, 0xac92c00e8067, 0xadf3400e8109, 0xaf43400e8109, 0xaf79400e80c9, 0xb0e1400e8088, 0xb0f4c00e8108, 0xb14a400e8087, 0xb20d400e8087, 0xb553c00e8109, 0xb589c00e80c9, 0xb598c00e8087, 0xb714400e80c7, 0xb86d400e8108, 0xb886c00e8087, 0xb8c1400e8088, 0xbbe9c00e80c8, 0xbd02400e8087, 0xbe9ec00e8087, 0xbf07c00e8088]

private def rw1 : Array ℕ := #[0xbf12400e8109, 0xc0e0400e8067, 0xc197400e8108, 0xc1b9c00e8109, 0xc25a400e80c9, 0xc3e1c00e80c8, 0xc3f3c00e8088]

private def rAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 1 then rw0 else rw1))[i%32]?.getD 0

private def rIx (b : ℕ) : ℕ := (if b < 181545 then (if b < 173745 then (if b < 168399 then (if b < 166725 then (if b < 165699 then 0 else 1) else (if b < 167739 then 2 else 3)) else (if b < 169785 then (if b < 169575 then 4 else 5) else (if b < 170775 then 6 else (if b < 171171 then 7 else 8)))) else (if b < 178125 then (if b < 174363 then (if b < 173901 then 9 else 10) else (if b < 175959 then 11 else (if b < 176715 then 12 else 13))) else (if b < 179685 then (if b < 179469 then 14 else 15) else (if b < 181125 then 16 else (if b < 181203 then 17 else 18))))) else (if b < 193545 then (if b < 187473 then (if b < 185679 then (if b < 182325 then 19 else 20) else (if b < 185895 then 21 else (if b < 185955 then 22 else 23))) else (if b < 188955 then (if b < 188853 then 24 else 25) else (if b < 189189 then 26 else (if b < 192423 then 27 else 28)))) else (if b < 198237 then (if b < 195615 then (if b < 195195 then 29 else 30) else (if b < 195657 then 31 else (if b < 197505 then 32 else 33))) else (if b < 199017 then (if b < 198375 then 34 else 35) else (if b < 200583 then 36 else (if b < 200655 then 37 else 38))))))

private def rKnown := hit rAt rIx 39

private def rOK (i : ℕ) := packedCheck .paired 6 aKnown (rAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh0 : RowSpan rOK 0 2 :=
  rowBlock_sound rOK 2 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh2 : RowSpan rOK 2 4 :=
  rowBlock_sound rOK 2 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh4 : RowSpan rOK 4 6 :=
  rowBlock_sound rOK 2 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh6 : RowSpan rOK 6 8 :=
  rowBlock_sound rOK 2 6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh8 : RowSpan rOK 8 10 :=
  rowBlock_sound rOK 2 8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh10 : RowSpan rOK 10 12 :=
  rowBlock_sound rOK 2 10 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh12 : RowSpan rOK 12 14 :=
  rowBlock_sound rOK 2 12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh14 : RowSpan rOK 14 16 :=
  rowBlock_sound rOK 2 14 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh16 : RowSpan rOK 16 18 :=
  rowBlock_sound rOK 2 16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh18 : RowSpan rOK 18 20 :=
  rowBlock_sound rOK 2 18 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh20 : RowSpan rOK 20 22 :=
  rowBlock_sound rOK 2 20 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh22 : RowSpan rOK 22 24 :=
  rowBlock_sound rOK 2 22 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh24 : RowSpan rOK 24 26 :=
  rowBlock_sound rOK 2 24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh26 : RowSpan rOK 26 28 :=
  rowBlock_sound rOK 2 26 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh28 : RowSpan rOK 28 30 :=
  rowBlock_sound rOK 2 28 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh30 : RowSpan rOK 30 32 :=
  rowBlock_sound rOK 2 30 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh32 : RowSpan rOK 32 34 :=
  rowBlock_sound rOK 2 32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh34 : RowSpan rOK 34 36 :=
  rowBlock_sound rOK 2 34 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh36 : RowSpan rOK 36 38 :=
  rowBlock_sound rOK 2 36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh38 : RowSpan rOK 38 39 :=
  rowBlock_sound rOK 1 38 (by decide +kernel)

private theorem rAll : RowSpan rOK 0 39 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh0 rh2) (RowSpan.join rh4 (RowSpan.join rh6 rh8))) (RowSpan.join (RowSpan.join rh10 rh12) (RowSpan.join rh14 (RowSpan.join rh16 rh18)))) (RowSpan.join (RowSpan.join (RowSpan.join rh20 rh22) (RowSpan.join rh24 (RowSpan.join rh26 rh28))) (RowSpan.join (RowSpan.join rh30 rh32) (RowSpan.join rh34 (RowSpan.join rh36 rh38)))))

private theorem rSound : ∀ d t l b, rKnown d t l b = true → subtree .paired 6 PrimeScanV0.empty d t l b=true :=
  hit_sound _ _ rAt rIx 39 (fun k h₀ h₁ => PrimeScanV0.expand _ _ _ aKnown aSound _ _ _ _ (rAll k h₀ h₁))

private def root (d t b : ℕ) := rKnown d t 29 b

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covered : sweep 165375 201825 root primes 12 384 1=true := by decide +kernel

def finish := lower_bound 165375 201825 root (fun d t b => rSound d t 29 b) covered

end A340230.PairedLeafV0

private theorem result0 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro q m hm cases div lo hi good
  apply A340230.PairedLeafV0.finish m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩


-- Adapted from proofs/oeis-a340230.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.lean
section

namespace A340230.PrimeScanV1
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



def page (i : ℕ) := (List.range' (64*i) 64).filter PrimeFilter.possiblePrime
def primes (i : ℕ) : List ℕ := (if i<156 then (if i<78 then (if i<39 then (if i<19 then (if i<9 then (if i<4 then (if i<2 then (if i<1 then [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] else [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]) else (if i<3 then [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] else [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251])) else (if i<6 then (if i<5 then [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] else [331, 337, 347, 349, 353, 359, 367, 373, 379, 383]) else (if i<7 then [389, 397, 401, 409, 419, 421, 431, 433, 439, 443] else (if i<8 then [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] else [521, 523, 541, 547, 557, 563, 569, 571])))) else (if i<14 then (if i<11 then (if i<10 then [577, 587, 593, 599, 601, 607, 613, 617, 619, 631] else [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]) else (if i<12 then [709, 719, 727, 733, 739, 743, 751, 757, 761] else (if i<13 then [769, 773, 787, 797, 809, 811, 821, 823, 827, 829] else [839, 853, 857, 859, 863, 877, 881, 883, 887]))) else (if i<16 then (if i<15 then [907, 911, 919, 929, 937, 941, 947, 953] else [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]) else (if i<17 then [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087] else (if i<18 then [1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151] else [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213]))))) else (if i<29 then (if i<24 then (if i<21 then (if i<20 then [1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279] else [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327]) else (if i<22 then [1361, 1367, 1373, 1381, 1399] else (if i<23 then [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471] else [1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]))) else (if i<26 then (if i<25 then [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597] else [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663]) else (if i<27 then [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723] else (if i<28 then [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789] else [1801, 1811, 1823, 1831, 1847])))) else (if i<34 then (if i<31 then (if i<30 then [1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913] else [1931, 1933, 1949, 1951, 1973, 1979]) else (if i<32 then [1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] else (if i<33 then [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111] else [2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]))) else (if i<36 then (if i<35 then [2179, 2203, 2207, 2213, 2221, 2237, 2239] else [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]) else (if i<37 then [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357] else (if i<38 then [2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423] else [2437, 2441, 2447, 2459, 2467, 2473, 2477])))))) else (if i<58 then (if i<48 then (if i<43 then (if i<41 then (if i<40 then [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557] else [2579, 2591, 2593, 2609, 2617, 2621]) else (if i<42 then [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687] else [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749])) else (if i<45 then (if i<44 then [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803] else [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879]) else (if i<46 then [2887, 2897, 2903, 2909, 2917, 2927, 2939] else (if i<47 then [2953, 2957, 2963, 2969, 2971, 2999, 3001] else [3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067])))) else (if i<53 then (if i<50 then (if i<49 then [3079, 3083, 3089, 3109, 3119, 3121] else [3137, 3163, 3167, 3169, 3181, 3187, 3191]) else (if i<51 then [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259] else (if i<52 then [3271, 3299, 3301, 3307, 3313, 3319, 3323] else [3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391]))) else (if i<55 then (if i<54 then [3407, 3413, 3433, 3449] else [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517]) else (if i<56 then [3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583] else (if i<57 then [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643] else [3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709]))))) else (if i<68 then (if i<63 then (if i<60 then (if i<59 then [3719, 3727, 3733, 3739, 3761, 3767, 3769] else [3779, 3793, 3797, 3803, 3821, 3823, 3833]) else (if i<61 then [3847, 3851, 3853, 3863, 3877, 3881, 3889] else (if i<62 then [3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967] else [3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027]))) else (if i<65 then (if i<64 then [4049, 4051, 4057, 4073, 4079, 4091, 4093] else [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159]) else (if i<66 then [4177, 4201, 4211, 4217, 4219] else (if i<67 then [4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283] else [4289, 4297, 4327, 4337, 4339, 4349])))) else (if i<73 then (if i<70 then (if i<69 then [4357, 4363, 4373, 4391, 4397, 4409] else [4421, 4423, 4441, 4447, 4451, 4457, 4463]) else (if i<71 then [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523] else (if i<72 then [4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603] else [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663]))) else (if i<75 then (if i<74 then [4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733] else [4751, 4759, 4783, 4787, 4789, 4793, 4799]) else (if i<76 then [4801, 4813, 4817, 4831, 4861] else (if i<77 then [4871, 4877, 4889, 4903, 4909, 4919] else [4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987]))))))) else (if i<117 then (if i<97 then (if i<87 then (if i<82 then (if i<80 then (if i<79 then [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051] else [5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119]) else (if i<81 then [5147, 5153, 5167, 5171, 5179] else [5189, 5197, 5209, 5227, 5231, 5233, 5237])) else (if i<84 then (if i<83 then [5261, 5273, 5279, 5281, 5297, 5303, 5309] else [5323, 5333, 5347, 5351]) else (if i<85 then [5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437] else (if i<86 then [5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503] else [5507, 5519, 5521, 5527, 5531, 5557, 5563])))) else (if i<92 then (if i<89 then (if i<88 then [5569, 5573, 5581, 5591, 5623] else [5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693]) else (if i<90 then [5701, 5711, 5717, 5737, 5741, 5743, 5749] else (if i<91 then [5779, 5783, 5791, 5801, 5807, 5813, 5821] else [5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881]))) else (if i<94 then (if i<93 then [5897, 5903, 5923, 5927, 5939] else [5953, 5981, 5987, 6007, 6011]) else (if i<95 then [6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079] else (if i<96 then [6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143] else [6151, 6163, 6173, 6197, 6199, 6203]))))) else (if i<107 then (if i<102 then (if i<99 then (if i<98 then [6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271] else [6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329]) else (if i<100 then [6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397] else (if i<101 then [6421, 6427, 6449, 6451] else [6469, 6473, 6481, 6491, 6521]))) else (if i<104 then (if i<103 then [6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581] else [6599, 6607, 6619, 6637, 6653]) else (if i<105 then [6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719] else (if i<106 then [6733, 6737, 6761, 6763, 6779, 6781] else [6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841])))) else (if i<112 then (if i<109 then (if i<108 then [6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911] else [6917, 6947, 6949, 6959, 6961, 6967, 6971]) else (if i<110 then [6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039] else (if i<111 then [7043, 7057, 7069, 7079, 7103] else [7109, 7121, 7127, 7129, 7151, 7159]))) else (if i<114 then (if i<113 then [7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229] else [7237, 7243, 7247, 7253, 7283]) else (if i<115 then [7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351] else (if i<116 then [7369, 7393, 7411, 7417] else [7433, 7451, 7457, 7459, 7477, 7481, 7487])))))) else (if i<136 then (if i<126 then (if i<121 then (if i<119 then (if i<118 then [7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549] else [7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607]) else (if i<120 then [7621, 7639, 7643, 7649, 7669, 7673] else [7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741])) else (if i<123 then (if i<122 then [7753, 7757, 7759, 7789, 7793] else [7817, 7823, 7829, 7841, 7853, 7867]) else (if i<124 then [7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933] else (if i<125 then [7937, 7949, 7951, 7963, 7993] else [8009, 8011, 8017, 8039, 8053, 8059])))) else (if i<131 then (if i<128 then (if i<127 then [8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123] else [8147, 8161, 8167, 8171, 8179, 8191]) else (if i<129 then [8209, 8219, 8221, 8231, 8233, 8237, 8243] else (if i<130 then [8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317] else [8329, 8353, 8363, 8369, 8377]))) else (if i<133 then (if i<132 then [8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447] else [8461, 8467, 8501]) else (if i<134 then [8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573] else (if i<135 then [8581, 8597, 8599, 8609, 8623, 8627, 8629] else [8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699]))))) else (if i<146 then (if i<141 then (if i<138 then (if i<137 then [8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761] else [8779, 8783, 8803, 8807, 8819, 8821, 8831]) else (if i<139 then [8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893] else (if i<140 then [8923, 8929, 8933, 8941, 8951] else [8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013]))) else (if i<143 then (if i<142 then [9029, 9041, 9043, 9049, 9059, 9067] else [9091, 9103, 9109, 9127, 9133, 9137, 9151]) else (if i<144 then [9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209] else (if i<145 then [9221, 9227, 9239, 9241, 9257, 9277] else [9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343])))) else (if i<151 then (if i<148 then (if i<147 then [9349, 9371, 9377, 9391, 9397, 9403] else [9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467]) else (if i<149 then [9473, 9479, 9491, 9497, 9511, 9521, 9533] else (if i<150 then [9539, 9547, 9551, 9587] else [9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661]))) else (if i<153 then (if i<152 then [9677, 9679, 9689, 9697, 9719, 9721] else [9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791]) else (if i<154 then [9803, 9811, 9817, 9829, 9833, 9839, 9851] else (if i<155 then [9857, 9859, 9871, 9883, 9887, 9901, 9907] else [9923, 9929, 9931, 9941, 9949, 9967, 9973])))))))) else (if i<234 then (if i<195 then (if i<175 then (if i<165 then (if i<160 then (if i<158 then (if i<157 then [10007, 10009, 10037, 10039] else [10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111]) else (if i<159 then [10133, 10139, 10141, 10151, 10159, 10163, 10169] else [10177, 10181, 10193, 10211, 10223])) else (if i<162 then (if i<161 then [10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303] else [10313, 10321, 10331, 10333, 10337, 10343, 10357]) else (if i<163 then [10369, 10391, 10399, 10427, 10429] else (if i<164 then [10433, 10453, 10457, 10459, 10463, 10477, 10487] else [10499, 10501, 10513, 10529, 10531, 10559])))) else (if i<170 then (if i<167 then (if i<166 then [10567, 10589, 10597, 10601, 10607, 10613] else [10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687]) else (if i<168 then [10691, 10709, 10711, 10723, 10729, 10733, 10739] else (if i<169 then [10753, 10771, 10781, 10789, 10799] else [10831, 10837, 10847, 10853, 10859, 10861, 10867]))) else (if i<172 then (if i<171 then [10883, 10889, 10891, 10903, 10909, 10937, 10939] else [10949, 10957, 10973, 10979, 10987, 10993, 11003]) else (if i<173 then [11027, 11047, 11057, 11059, 11069, 11071] else (if i<174 then [11083, 11087, 11093, 11113, 11117, 11119, 11131] else [11149, 11159, 11161, 11171, 11173, 11177, 11197]))))) else (if i<185 then (if i<180 then (if i<177 then (if i<176 then [11213, 11239, 11243, 11251, 11257, 11261] else [11273, 11279, 11287, 11299, 11311, 11317, 11321]) else (if i<178 then [11329, 11351, 11353, 11369, 11383] else (if i<179 then [11393, 11399, 11411, 11423, 11437, 11443, 11447] else [11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519]))) else (if i<182 then (if i<181 then [11527, 11549, 11551, 11579] else [11587, 11593, 11597, 11617, 11621, 11633]) else (if i<183 then [11657, 11677, 11681, 11689, 11699, 11701] else (if i<184 then [11717, 11719, 11731, 11743] else [11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839])))) else (if i<190 then (if i<187 then (if i<186 then [11863, 11867, 11887, 11897, 11903] else [11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959]) else (if i<188 then [11969, 11971, 11981, 11987, 12007, 12011] else (if i<189 then [12037, 12041, 12043, 12049, 12071, 12073] else [12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157]))) else (if i<192 then (if i<191 then [12161, 12163, 12197, 12203, 12211] else [12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281]) else (if i<193 then [12289, 12301, 12323, 12329, 12343, 12347] else (if i<194 then [12373, 12377, 12379, 12391, 12401, 12409, 12413] else [12421, 12433, 12437, 12451, 12457, 12473, 12479])))))) else (if i<214 then (if i<204 then (if i<199 then (if i<197 then (if i<196 then [12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541] else [12547, 12553, 12569, 12577, 12583, 12589, 12601]) else (if i<198 then [12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671] else [12689, 12697, 12703, 12713, 12721])) else (if i<201 then (if i<200 then [12739, 12743, 12757, 12763, 12781, 12791, 12799] else [12809, 12821, 12823, 12829, 12841, 12853]) else (if i<202 then [12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923] else (if i<203 then [12941, 12953, 12959, 12967, 12973, 12979, 12983] else [13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049])))) else (if i<209 then (if i<206 then (if i<205 then [13063, 13093, 13099, 13103, 13109] else [13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183]) else (if i<207 then [13187, 13217, 13219, 13229, 13241] else (if i<208 then [13249, 13259, 13267, 13291, 13297, 13309] else [13313, 13327, 13331, 13337, 13339, 13367]))) else (if i<211 then (if i<210 then [13381, 13397, 13399, 13411, 13417, 13421] else [13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499]) else (if i<212 then [13513, 13523, 13537, 13553, 13567] else (if i<213 then [13577, 13591, 13597, 13613, 13619, 13627] else [13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693]))))) else (if i<224 then (if i<219 then (if i<216 then (if i<215 then [13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759] else [13763, 13781, 13789, 13799, 13807]) else (if i<217 then [13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883] else (if i<218 then [13901, 13903, 13907, 13913, 13921, 13931, 13933] else [13963, 13967, 13997, 13999, 14009, 14011]))) else (if i<221 then (if i<220 then [14029, 14033, 14051, 14057, 14071] else [14081, 14083, 14087, 14107, 14143]) else (if i<222 then [14149, 14153, 14159, 14173, 14177, 14197, 14207] else (if i<223 then [14221, 14243, 14249, 14251] else [14281, 14293, 14303, 14321, 14323, 14327])))) else (if i<229 then (if i<226 then (if i<225 then [14341, 14347, 14369, 14387, 14389] else [14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461]) else (if i<227 then [14479, 14489, 14503, 14519] else (if i<228 then [14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591] else [14593, 14621, 14627, 14629, 14633, 14639, 14653]))) else (if i<231 then (if i<230 then [14657, 14669, 14683, 14699, 14713, 14717] else [14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783]) else (if i<232 then [14797, 14813, 14821, 14827, 14831, 14843] else (if i<233 then [14851, 14867, 14869, 14879, 14887, 14891, 14897] else [14923, 14929, 14939, 14947, 14951, 14957, 14969]))))))) else (if i<273 then (if i<253 then (if i<243 then (if i<238 then (if i<236 then (if i<235 then [14983, 15013, 15017, 15031] else [15053, 15061, 15073, 15077, 15083, 15091, 15101]) else (if i<237 then [15107, 15121, 15131, 15137, 15139, 15149, 15161] else [15173, 15187, 15193, 15199, 15217, 15227])) else (if i<240 then (if i<239 then [15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289] else [15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359]) else (if i<241 then [15361, 15373, 15377, 15383, 15391, 15401, 15413] else (if i<242 then [15427, 15439, 15443, 15451, 15461, 15467, 15473] else [15493, 15497, 15511, 15527, 15541, 15551])))) else (if i<248 then (if i<245 then (if i<244 then [15559, 15569, 15581, 15583, 15601, 15607] else [15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679]) else (if i<246 then [15683, 15727, 15731, 15733, 15737, 15739] else (if i<247 then [15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803] else [15809, 15817, 15823, 15859]))) else (if i<250 then (if i<249 then [15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923] else [15937, 15959, 15971, 15973, 15991]) else (if i<251 then [16001, 16007, 16033, 16057, 16061, 16063] else (if i<252 then [16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127] else [16139, 16141, 16183, 16187, 16189]))))) else (if i<263 then (if i<258 then (if i<255 then (if i<254 then [16193, 16217, 16223, 16229, 16231, 16249, 16253] else [16267, 16273, 16301, 16319]) else (if i<256 then [16333, 16339, 16349, 16361, 16363, 16369, 16381] else (if i<257 then [16411, 16417, 16421, 16427, 16433, 16447] else [16451, 16453, 16477, 16481, 16487, 16493]))) else (if i<260 then (if i<259 then [16519, 16529, 16547, 16553, 16561, 16567, 16573] else [16603, 16607, 16619, 16631, 16633]) else (if i<261 then [16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703] else (if i<262 then [16729, 16741, 16747, 16759, 16763] else [16787, 16811, 16823, 16829, 16831])))) else (if i<268 then (if i<265 then (if i<264 then [16843, 16871, 16879, 16883, 16889] else [16901, 16903, 16921, 16927, 16931, 16937, 16943]) else (if i<266 then [16963, 16979, 16981, 16987, 16993, 17011, 17021] else (if i<267 then [17027, 17029, 17033, 17041, 17047, 17053, 17077] else [17093, 17099, 17107, 17117, 17123, 17137]))) else (if i<270 then (if i<269 then [17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209] else [17231, 17239, 17257]) else (if i<271 then [17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341] else (if i<272 then [17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401] else [17417, 17419, 17431, 17443, 17449, 17467, 17471])))))) else (if i<292 then (if i<282 then (if i<277 then (if i<275 then (if i<274 then [17477, 17483, 17489, 17491, 17497, 17509, 17519] else [17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599]) else (if i<276 then [17609, 17623, 17627, 17657, 17659] else [17669, 17681, 17683, 17707, 17713])) else (if i<279 then (if i<278 then [17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791] else [17807, 17827, 17837, 17839, 17851]) else (if i<280 then [17863, 17881, 17891, 17903, 17909, 17911] else (if i<281 then [17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981] else [17987, 17989, 18013, 18041, 18043, 18047])))) else (if i<287 then (if i<284 then (if i<283 then [18049, 18059, 18061, 18077, 18089, 18097] else [18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169]) else (if i<285 then [18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233] else (if i<286 then [18251, 18253, 18257, 18269, 18287, 18289, 18301] else [18307, 18311, 18313, 18329, 18341, 18353, 18367]))) else (if i<289 then (if i<288 then [18371, 18379, 18397, 18401, 18413, 18427] else [18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493]) else (if i<290 then [18503, 18517, 18521, 18523, 18539, 18541, 18553] else (if i<291 then [18583, 18587, 18593, 18617] else [18637, 18661, 18671, 18679]))))) else (if i<302 then (if i<297 then (if i<294 then (if i<293 then [18691, 18701, 18713, 18719, 18731, 18743, 18749] else [18757, 18773, 18787, 18793, 18797, 18803]) else (if i<295 then [18839, 18859, 18869] else (if i<296 then [18899, 18911, 18913, 18917, 18919] else [18947, 18959, 18973, 18979, 19001]))) else (if i<299 then (if i<298 then [19009, 19013, 19031, 19037, 19051, 19069] else [19073, 19079, 19081, 19087, 19121]) else (if i<300 then [19139, 19141, 19157, 19163, 19181, 19183] else (if i<301 then [19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259] else [19267, 19273, 19289, 19301, 19309, 19319])))) else (if i<307 then (if i<304 then (if i<303 then [19333, 19373, 19379, 19381, 19387, 19391] else [19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447]) else (if i<305 then [19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507] else (if i<306 then [19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583] else [19597, 19603, 19609]))) else (if i<309 then (if i<308 then [19661, 19681, 19687, 19697, 19699, 19709] else [19717, 19727, 19739, 19751, 19753, 19759, 19763]) else (if i<310 then [19777, 19793, 19801, 19813, 19819] else (if i<311 then [19841, 19843, 19853, 19861, 19867, 19889, 19891] else [19913, 19919, 19927, 19937, 19949, 19961, 19963])))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pages : ∀ i : Fin 312, primes i = page i := by decide +kernel

private theorem mem_page {p : ℕ} (hp : p.Prime) (low : p<19968) : p ∈ primes (p/64) := by
  have eq : primes (p/64)=page (p/64) := pages ⟨p/64,by omega⟩
  simp only [eq, page, List.mem_filter, PrimeFilter.possiblePrime_prime p hp, and_true]
  exact List.mem_range'.mpr ⟨p%64,by omega,by omega⟩

def scanPages (visit : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, i =>
    (if lo ≤ 64*i ∧ 64*i+63 ≤ hi then (primes i).all visit else
      (primes i).all (fun p => if p<lo then true else if hi<p then true else visit p)) &&
    scanPages visit lo hi k (i+1)

private theorem page_mem (visit : ℕ → Bool) (lo hi k i p : ℕ)
    (hp : p.Prime) (hl : lo≤p) (hu : p≤hi) (hs : hi<19968)
    (hlo : i ≤ p/64) (hhi : p/64 < i+k)
    (h : scanPages visit lo hi k i=true) : visit p=true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [scanPages, Bool.and_eq_true] at h
    by_cases eq : i=p/64
    · subst i
      have mem := mem_page hp (by omega)
      have hit := h.1
      split at hit
      · exact List.all_eq_true.mp hit p mem
      · simpa [not_lt.mpr hl,not_lt.mpr hu] using List.all_eq_true.mp hit p mem
    · exact ih (i+1) (by omega) (by omega) h.2

def finish (visit : ℕ → Bool) (cap e fuel lo : ℕ) : Bool :=
  if e=1 ∧ cap<19968 then scanPages visit lo cap (cap/64+1-lo/64) (lo/64)
  else walk visit cap e fuel lo

theorem finish_mem (visit : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (hf : p-lo<fuel) (hh : finish visit cap e fuel lo=true) : visit p=true := by
  unfold finish at hh
  split at hh
  · rename_i hot
    rw [hot.1,pow_one] at hc
    exact page_mem visit lo cap _ _ p hp hl hc hot.2 (by omega) (by omega) hh
  · exact walk_mem _ _ _ _ _ _ hp hl hc hf hh


def branch (B : ℕ) (allowed reject : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then finish (fun p => let q := b*p^e; !allowed q || reject q) (B/b) e (B+1) lo else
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
        have hh := finish_mem _ _ _ _ _ p hp hlp last (by omega) br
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

end A340230.PrimeScanV1
end

section


namespace A340230.PairedGateV1

open ExactEnumeration

/-- The primes through 101 and their largest powers below 175. -/
def small : ℕ := 0xaf2fa8f8a2d02a93ae69c9f8987d5efe
def powers : ℕ := 0x1c38aa53309b071b9e15ce2291dd4a6b3499280
def mask : ℕ := powers*small

private theorem covered : ∀ p : Fin 103, p.val.Prime → p.val ∣ small := by decide +kernel
private theorem enough : ∀ x : Fin 175, x.val ∣ mask → x.val ∣ powers := by decide +kernel
private theorem primes : ∀ p : Fin 175, p.val.Prime → p.val ∣ mask → p.val < 103 := by decide +kernel

theorem lower {n t : ℕ} (hn : 0 < n) (count : n.divisors.card=t)
    (short : n.gcd mask < 175) :
    (n.gcd mask).divisors.card ∣ t ∧
    (n.gcd mask) * 103^(needed (t/(n.gcd mask).divisors.card)) ≤ n := by
  let g := n.gcd mask
  let r := n / g
  have dg : g ∣ n := Nat.gcd_dvd_left _ _
  have mg : g ∣ mask := Nat.gcd_dvd_right _ _
  have decomp : g*r=n := Nat.mul_div_cancel' dg
  have gn : 0<g := Nat.pos_of_dvd_of_pos dg hn
  have rn : r≠0 := by intro h; simp [h] at decomp; omega
  have rough (p : ℕ) (prime : p.Prime) (pr : p∣r) : 103≤p := by
    by_contra! h
    have dm : g*p ∣ mask := mul_dvd_mul (enough ⟨g,short⟩ mg) (covered ⟨p,h⟩ prime)
    have dn : g*p ∣ n := decomp ▸ mul_dvd_mul_left g pr
    have le := Nat.le_of_dvd gn (Nat.dvd_gcd dn dm)
    have gt := Nat.mul_lt_mul_of_pos_left prime.one_lt gn
    omega
  have co : g.Coprime r := by
    change g.gcd r = 1
    by_contra bad
    let p := (g.gcd r).minFac
    have hp := Nat.minFac_prime bad
    have pg : p ∣ g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left g r)
    have pr : p ∣ r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right g r)
    have hi := Nat.le_of_dvd gn pg
    exact (not_lt.mpr (rough p hp pr)) (primes ⟨p,lt_of_le_of_lt hi short⟩ hp (pg.trans mg))
  have num : g.divisors.card*r.divisors.card=t := by rw [←co.card_divisors_mul,decomp,count]
  have pos : 0<g.divisors.card := by exact Finset.card_pos.mpr ⟨1,by simp [gn.ne']⟩
  have eq : t/g.divisors.card=r.divisors.card := by rw [←num,Nat.mul_div_cancel_left _ pos]
  have chain := divisorChain_of_pos r 103 rn rough
  have lo := chain.rough_power (by decide) (needed_bound r.divisors.card)
  refine ⟨⟨_,num.symm⟩,?_⟩
  change g*103^(needed (t/g.divisors.card))≤n
  rw [eq,←decomp]
  exact Nat.mul_le_mul_left g lo

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem oddBound : ∀ x : Fin 175, x.val%2=1 → x.val%3≠0 →
    x.val.divisors.card ∣ 96 → 213536830506 < x.val*103^(needed (96/x.val.divisors.card)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem evenBound : ∀ x : Fin 140, x.val%2=0 → x.val%3≠0 →
    x.val.divisors.card ∣ 192 → 213536830506 < x.val*103^(needed (192/x.val.divisors.card)) := by
  decide +kernel

def impossible (q : ℕ) : Bool :=
  decide ((q-2).gcd mask < 175) || decide ((q-1).gcd mask < 140)

theorem passes (q : ℕ) (qb : 3≤q) (ub : q≤213536830506) (odd : q%2=1) (th : 3∣q)
    (h96 : (q-2).divisors.card=96) (h192 : (q-1).divisors.card=192) :
    impossible q=false := by
  let a := (q-2).gcd mask
  let b := (q-1).gcd mask
  have da : a ∣ q-2 := Nat.gcd_dvd_left _ _
  have db : b ∣ q-1 := Nat.gcd_dvd_left _ _
  have a2 : a%2=1 := by
    by_contra h
    have := (show 2 ∣ a by omega).trans da
    omega
  have a3 : a%3≠0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans da
    omega
  have b2 : b%2=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd (show 2∣q-1 by omega) (by decide))
  have b3 : b%3≠0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans db
    omega
  have largerA : ¬a < 175 := by
    intro h
    obtain ⟨hd,hl⟩ := lower (by omega) h96 h
    exact (not_lt.mpr (hl.trans (by omega))) (oddBound ⟨a,h⟩ a2 a3 hd)
  have largerB : ¬b < 140 := by
    intro h
    obtain ⟨hd,hl⟩ := lower (by omega) h192 (show b<175 by omega)
    exact (not_lt.mpr (hl.trans (by omega))) (evenBound ⟨b,h⟩ b2 b3 hd)
  change (decide (a<175) || decide (b<140))=false
  simp [largerA,largerB]

end A340230.PairedGateV1

namespace A340230.ReducedRunsV1
open SquarefulTrees

def reject (f : SquarefulTrees.Family) (K q : ℕ) : Bool := match f with
  | .left => ReducedCheck.alone (q-6) K 6
  | .right => ReducedCheck.alone (q-5) K 5
  | .paired => PairedGateV1.impossible q || ReducedCheck.paired (q-6) K
  | .half => ReducedCheck.alone (2*q-6) K 6

def subtree (f : SquarefulTrees.Family) (K : ℕ) (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  PrimeScanV1.tree (bound f) (allowed f) (reject f K) hint

def search (f : SquarefulTrees.Family) (K : ℕ) := subtree f K PrimeScanV1.empty 12 (divisorCount f K) (lower f) 1

theorem search_sound {f : SquarefulTrees.Family} {K q : ℕ} (hq : 0<q) (small : q≤bound f)
    (ht : q.divisors.card=divisorCount f K) (hlo : ∀ p, p.Prime → p∣q → lower f≤p)
    (hres : allowed f q=true) (checked : search f K=true) : reject f K q=true := by
  have c := divisorChain_of_pos q (lower f) (by omega) hlo
  rw [ht] at c
  simpa using PrimeScanV1.tree_sound (bound f) (allowed f) (reject f K) 12 (divisorCount f K)
    (lower f) q 1 (by decide) c (by simpa using small) (by simpa using hres) checked

end A340230.ReducedRunsV1
end

section

namespace A340230.ReducedRunsV1
open PrimePower

/-- A tree state packs a depth, a divisor count, the lower prime and the prefix product. -/
def packedCheck (f : SquarefulTrees.Family) (K : ℕ) (known : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  subtree f K known (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

def hit (atRow index : ℕ → ℕ) (size d t l b : ℕ) : Bool :=
  let i := index b
  let x := atRow i
  decide (i<size) && x%16 == d && x/16%2048 == t && x/32768%32768 == l && x/1073741824 == b

theorem hit_sound (f : SquarefulTrees.Family) (K : ℕ) (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheck f K PrimeScanV1.empty (atRow i)) 0 size)
    (d t l b : ℕ) (h : hit atRow index size d t l b=true) : subtree f K PrimeScanV1.empty d t l b=true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheck,hd,ht,hl,hb] using hrow

end A340230.ReducedRunsV1
end


namespace A340230.PairedPartsV1
open ReducedRunsV1 OMA.S_oeis_a340230

abbrev B := 213536830506
def primes : List ℕ := [3,5,7,11,13,17,19,23]
def key (ps : List ℕ) (n : ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod

private theorem strip_key {n p : ℕ} (pn : 0 < n) (hp : p.Prime) {ps : List ℕ} (sep : p ∉ ps) :
    let e := n.factorization p
    let u := n / p^e
    key (p::ps) n = p^e * key ps u := by
  let e := n.factorization p
  let u := n / p^e
  have hu : 0 < u := Nat.ordCompl_pos p pn.ne'
  have hm : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
  change p^e * key ps n = p^e * key ps u
  congr 1
  unfold key
  congr 1
  apply List.map_congr_left
  intro s hs
  have ne : s ≠ p := by intro eq; exact sep (eq ▸ hs)
  have zero : p.factorization s=0 := by
    rw [hp.factorization]
    simp [ne]
  have heq : n.factorization s = u.factorization s := by
    rw [←hm, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply,zero,smul_zero,zero_add]
  rw [heq]

def sweep (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(ExactEnumeration.needed t) ≤ B
    then root d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then sweep L U root ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true

private theorem key_pos (ps : List ℕ) (n : ℕ) (prime : ∀ p∈ps, Nat.Prime p) :
    0 < key ps n := by
  induction ps with
  | nil => simp [key]
  | cons p ps ih =>
    have hp := prime p (by simp)
    have htail := ih (fun q hq => prime q (by simp [hq]))
    change 0 < p^_ * key ps n
    exact Nat.mul_pos (pow_pos hp.pos _) htail

theorem sweep_sound (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, root d t b = true → subtree .paired 6 PrimeScanV1.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (cnt : n.divisors.card=t)
    (rough : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : sweep L U root ps d t b=true) :
    (PairedGateV1.impossible (b*n) || ReducedCheck.paired (b*n-6) 6)=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := divisorChain_of_pos n 29 pn.ne' (by
      intro p hp hd
      simpa using (rough p hp hd))
    rw [cnt] at c
    have pow_le := c.rough_power (by decide) (ExactEnumeration.needed_bound t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have thr : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have atRoot : root d t b = true := by simpa [sweep,l,u,thr,small] using ok
    exact PrimeScanV1.tree_sound (SquarefulTrees.bound .paired) (SquarefulTrees.allowed .paired)
      (reject .paired 6) d t 29 n b pb c (by simpa [SquarefulTrees.bound] using size)
      (by rfl) (root_ok d t b atRoot)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have tailprime : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,cnt,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have keyeq : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [strip_key pn hp dp.1, Nat.mul_assoc]
    have live : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (key_pos (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have bpow : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt bpow
      simp [List.mem_range]; omega
    simp only [sweep,if_neg live,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 tailprime pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v primev hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases rough v primev hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (keyeq ▸ lower) (keyeq ▸ upper) (keyeq ▸ three) next
    simpa only [eq] using a

private theorem root_checks (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key primes q) (hi : key primes q < U)
    (root : ℕ → ℕ → ℕ → Bool) (root_ok : ∀ d t b, root d t b=true →
       subtree .paired 6 PrimeScanV1.empty d t 29 b = true)
    (checked : sweep L U root primes 12 384 1=true) :
    (PairedGateV1.impossible (q) || ReducedCheck.paired (q-6) 6)=true := by
  have pp : ∀ p∈primes, Nat.Prime p := by decide
  have rough : ∀ p, p.Prime → p∣q → p∈primes ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈primes := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key primes q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using sweep_sound L U root root_ok primes 12 384 1 q (by decide) pp pos (by decide)
    ht rough (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked

theorem lower_bound (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, root d t b=true → subtree .paired 6 PrimeScanV1.empty d t 29 b=true)
    (checked : sweep L U root primes 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key primes (m+6) ∧ key primes (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key primes (m+5) ∧ key primes (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := root_checks (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ root_ok checked
    have ok := PairedGateV1.passes (m+6) (by omega) (by omega) (by omega) h3
      (by rw [show m+6-2=m+4 by omega]; exact h 4 (by decide))
      (by rw [show m+6-1=m+5 by omega]; exact h 5 (by decide))
    rw [ok, Bool.false_or] at r
    simp [ReducedCheck.paired_left_false pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := root_checks (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ root_ok checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    have ok := PairedGateV1.passes (m+5) (by omega) (by omega) (by omega) h3
      (by rw [show m+5-2=m+3 by omega]; exact h 3 (by decide))
      (by rw [show m+5-1=m+4 by omega]; exact h 4 (by decide))
    rw [ok, Bool.false_or] at r
    rw [ReducedCheck.paired_right_false h'] at r
    exact Bool.noConfusion r
end A340230.PairedPartsV1

namespace A340230.PairedLeafV1
open ReducedRunsV1 PrimePower PairedPartsV1

private def aw0 : Array ℕ := #[0x1653bf400f0047, 0x165c3e400f0047, 0x168af8c00f0046, 0x16b573c00f0046, 0x16ec2ac00f0046, 0x1745e2c00f0047, 0x177df5c00f0047, 0x17859b400f0048, 0x17ddefc0100047, 0x17e4c3400f0046, 0x17e704c0100047, 0x17ee1bc00f0046, 0x1818f840100046, 0x181e89400f0047, 0x18466140100046, 0x184fd0400f0046, 0x1880de40100046, 0x18c330c00f0046, 0x18e0c640100047, 0x191cb740100047, 0x192284400f0047, 0x1924e3c0100048, 0x194dd8c00f0046, 0x196163400f0046, 0x198a9bc0100046, 0x19949940100046, 0x199cdc400f0048, 0x19c85dc0100047, 0x19fd0ac0100046, 0x1a02d0400f0047, 0x1a4362400f0046, 0x1a6d03c00f0047]

private def aw1 : Array ℕ := #[0x1a786040100046, 0x1ade46c0100047, 0x1b0c9840100046, 0x1b217bc0100046, 0x1b610ec0100048, 0x1bce0ac0100047, 0x1c1310c0100046, 0x1c3f9140100047, 0x1c7c8140130047, 0x1c875840130047, 0x1cc2f6c0130046, 0x1cf929c0130046, 0x1d3ef8c0130046, 0x1db170c0130047, 0x1df8fbc0130047, 0x1e02bd40130048, 0x1e7c2540130046, 0x1e8811c0130046, 0x1ec5db40130047, 0x1f04ba40130046, 0x1f90e240150047, 0x1f97eec0130046, 0x1f9ce540150047, 0x1fdef5c0150046, 0x20118e40130047, 0x201b04c0150046, 0x2048d6c0130046, 0x2061c540130046, 0x20685fc0150046, 0x20ada640130048, 0x20e737c0150047, 0x211b12c0160047]

private def aw2 : Array ℕ := #[0x2127abc0160047, 0x212fba40130047, 0x21367ec0150047, 0x21414e40150048, 0x216cf540160046, 0x21821c40130046, 0x21abf240160046, 0x21b739c0130047, 0x21c7d640150046, 0x21d50cc0150046, 0x21fd1340160046, 0x22198440150047, 0x225f2f40150046, 0x22821b40160047, 0x22d54040160047, 0x22e096c0160048, 0x23024dc0150046, 0x236daec0160046, 0x237b8a40160046, 0x23891340150047, 0x23c358c0160047, 0x23c655c0150046, 0x23e1f640150046, 0x240c69c0160046, 0x242f73c0180047, 0x24360b40150048, 0x243d38c0180047, 0x2488f440180046, 0x24b77d40160046, 0x24c62f40150047, 0x24cdcd40180046, 0x25217940150046]

private def aw3 : Array ℕ := #[0x25267a40180046, 0x2544d5c0160047, 0x255c54c0150047, 0x25851540160046, 0x25a20ec0160046, 0x25b7e240180047, 0x25fa3dc0160048, 0x2612c340180047, 0x261f27c0180048, 0x269169c0160047, 0x26b95fc0180046, 0x26c88540180046, 0x26f127c0160046, 0x271701c0180047, 0x272ee240160047, 0x2766dec0180046, 0x2821dc40180046, 0x28bc5ac0180047, 0x28ce05401b0047, 0x28dd8c401b0047, 0x29029440180046, 0x29223fc0180046, 0x2932f2c01b0046, 0x298095c01b0046, 0x2982a2c0180048, 0x29e494c01b0046, 0x2a27dec0180047, 0x2a888cc01b0047, 0x2a9084c0180046, 0x2ad3fd40180047, 0x2aef07c01b0047, 0x2afd01401b0048]

private def aw4 : Array ℕ := #[0x2baae9401b0046, 0x2bbbfdc01b0046, 0x2c147f401b0047, 0x2c6e8e401b0046, 0x2d416ac01b0046, 0x2d6c96c01e0047, 0x2d7ddfc01e0047, 0x2ddcf1401e0046, 0x2defa2401b0047, 0x2e335e401e0046, 0x2e3ed2c01b0046, 0x2e6289401b0046, 0x2ea2af401e0046, 0x2ecf3a401b0048, 0x2ef6c7401f0047, 0x2f08a6401f0047, 0x2f5937401e0047, 0x2f6af0c01f0046, 0x2f898e401b0047, 0x2fc44bc01f0046, 0x2fcb4c401e0047, 0x2fdadac01e0048, 0x2fff90401b0046, 0x303762c01f0046, 0x304ba5c01b0047, 0x309c72c01e0046, 0x30af76401e0046, 0x30f41ac01f0047, 0x3111fcc01e0047, 0x316a0dc01f0047, 0x31763dc01e0046, 0x317a23401f0048]

private def aw5 : Array ℕ := #[0x32424b401f0046, 0x3255f3c01f0046, 0x3260f9401e0046, 0x32bbd1401f0047, 0x3322e9c01e0047, 0x332378401f0046, 0x337b11401e0046, 0x339558c0220047, 0x33a2d2c01e0046, 0x33a8f9c0220047, 0x3414ef40220046, 0x341628c01f0046, 0x341bd1c01e0048, 0x34771440220046, 0x34deac401f0047, 0x34eb3dc01e0047, 0x34f57d40220046, 0x3539d0c01f0046, 0x3562eb401f0046, 0x356e9bc01e0046, 0x35c34e401e0047, 0x35c4c540220047, 0x35e004401f0048, 0x36465240220047, 0x3657fcc0220048, 0x36a9b9c0240047, 0x36b678401f0047, 0x36be86c0240047, 0x3730ee40240046, 0x3733d4c0220046, 0x373e4a401f0046, 0x37496c40220046]

private def aw6 : Array ℕ := #[0x3795dbc01f0047, 0x3798ef40240046, 0x37b94ec0220047, 0x381ee440240046, 0x382b27c0220046, 0x3833ea40250047, 0x38494d40250047, 0x38beedc0250046, 0x38fa8c40240047, 0x3929dcc0250046, 0x3935b740220046, 0x3983d540240047, 0x39968dc0240048, 0x39b397c0250046, 0x3a11f3c0220047, 0x3a760f40220046, 0x3a7f85c0240046, 0x3a956fc0250047, 0x3a966740240046, 0x3aa334c0220046, 0x3b0cf7c0240047, 0x3b2296c0250047, 0x3b2c9bc0220048, 0x3b35d640250048, 0x3b859cc0240046, 0x3c1827c0220047, 0x3c255e40250046, 0x3c3ce4c0250046, 0x3ca01640240046, 0x3cad55c0220046, 0x3cb6cc40250047, 0x3cd27bc0280047]

private def aw7 : Array ℕ := #[0x3ce9a0c0280047, 0x3d0d8440220047, 0x3d32d740250046, 0x3d68ec40280046, 0x3d8978c0240047, 0x3ddca540280046, 0x3df38e40240046, 0x3e2365c0240046, 0x3e5545c0250046, 0x3e71b240280046, 0x3eb500c0240048, 0x3f453b40250047, 0x3f661a40280047, 0x3fae9cc0240047, 0x3fb24dc0250046, 0x3fe37e40250046, 0x3fe6dcc02a0047, 0x3ffedb40280047, 0x3fff2dc02a0047, 0x4013afc0280048, 0x404cb2c0240046, 0x40793340250048, 0x4084eb402a0046, 0x40b29f40240047, 0x40fe80402a0046, 0x4116e7c0280046, 0x41305d40280046, 0x4179d740250047, 0x419b19402a0046, 0x41b449c0280047, 0x421c6140250046, 0x423a86c0280046]

private def aw8 : Array ℕ := #[0x42852cc0250047, 0x429be1402a0047, 0x433c5e402a0047, 0x435240c02a0048, 0x4374d440280046, 0x446298c02a0046, 0x447882c0280047, 0x447d58402a0046, 0x44856e402d0047, 0x449f81402d0047, 0x44ee8c40280046, 0x4507f2c02a0047, 0x4523c7c0280046, 0x452ee9c02d0046, 0x4594fbc02a0046, 0x45b148c02d0046, 0x45c5cac0280048, 0x465933c02d0046, 0x46db86c0280047, 0x46df33402a0046, 0x476c8bc02d0047, 0x478b6cc0280046, 0x47f007c02a0047, 0x47fcd540280047, 0x4818a2c02d0047, 0x48301a402d0048, 0x486c0b402a0046, 0x48a3f8c02a0046, 0x494e2fc02a0048, 0x495422402d0046, 0x4970d0c02d0046, 0x4a0570402d0047]

private def aw9 : Array ℕ := #[0x4a71fbc02a0047, 0x4a9cab402d0046, 0x4aae3040310047, 0x4aca9b40310047, 0x4b2ac9c02a0046, 0x4b66e7c0310046, 0x4ba1f0402a0047, 0x4bf4fec0310046, 0x4bfec1c02d0046, 0x4cac01c0310046, 0x4d234f402d0047, 0x4da849c02d0046, 0x4dd819c0310047, 0x4de442402d0046, 0x4e9ac7402d0048, 0x4fd3ab402d0047, 0x5099d5402d0046, 0x511998c02d0047, 0x49591f49400f0027, 0x49750880400f0027, 0x4a0e8b2ec00f0026, 0x4a9a1941c00f0026, 0x4b4dd870c00f0026, 0x4c7495e8c00f0027, 0x4d2ccc53c00f0027, 0x4d45eb05400f0028, 0x4e7e856d400f0026, 0x4e9d3929c00f0026, 0x4f3c50e3400f0027, 0x4fde3322400f0026, 0x51593b26c00f0026, 0x52926476400f0027]

private def aw10 : Array ℕ := #[0x5320bd0ec00f0026, 0x5360ef0d400f0026, 0x54244f8e400f0028, 0x55733e22400f0027]

private def aAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then aw0 else aw1) else (if j < 3 then aw2 else (if j < 4 then aw3 else aw4))) else (if j < 8 then (if j < 6 then aw5 else (if j < 7 then aw6 else aw7)) else (if j < 9 then aw8 else (if j < 10 then aw9 else aw10)))))[i%32]?.getD 0

private def aIx (b : ℕ) : ℕ := (if b < 13206501 then (if b < 9287355 then (if b < 7467525 then (if b < 6588945 then (if b < 6265875 then (if b < 6100875 then (if b < 5909475 then (if b < 5861625 then 0 else 1) else (if b < 5952975 then 2 else (if b < 6009003 then 3 else 4))) else (if b < 6166125 then (if b < 6158295 then 5 else 6) else (if b < 6256575 then 7 else (if b < 6263565 then 8 else 9)))) else (if b < 6373185 then (if b < 6317025 then (if b < 6273135 then 10 else 11) else (if b < 6322725 then 12 else (if b < 6363525 then 13 else 14))) else (if b < 6491331 then (if b < 6423417 then 15 else 16) else (if b < 6521625 then 17 else (if b < 6583005 then 18 else 19))))) else (if b < 6884745 then (if b < 6705765 then (if b < 6633315 then (if b < 6591375 then 20 else 21) else (if b < 6653325 then 22 else (if b < 6695535 then 23 else 24))) else (if b < 6758775 then (if b < 6714225 then 25 else 26) else (if b < 6812715 then 27 else (if b < 6818625 then 28 else 29)))) else (if b < 7112175 then (if b < 6939009 then (if b < 6927375 then 30 else 31) else (if b < 7043355 then 32 else (if b < 7090785 then 33 else 34))) else (if b < 7288875 then (if b < 7177275 then 35 else 36) else (if b < 7359555 then 37 else (if b < 7405125 then 38 else 39)))))) else (if b < 8495487 then (if b < 8066925 then (if b < 7783875 then (if b < 7539675 then (if b < 7478625 then 40 else 41) else (if b < 7595175 then 42 else (if b < 7666659 then 43 else 44))) else (if b < 7867125 then (if b < 7857135 then 45 else 46) else (if b < 7991445 then 47 else (if b < 8003655 then 48 else 49)))) else (if b < 8354775 then (if b < 8274825 then (if b < 8131305 then 50 else 51) else (if b < 8282043 then 52 else (if b < 8287125 then 53 else 54))) else (if b < 8416275 then (if b < 8406585 then 55 else 56) else (if b < 8463195 then 57 else (if b < 8488725 then 58 else 59))))) else (if b < 8826825 then (if b < 8699625 then (if b < 8625375 then (if b < 8566425 then 60 else 61) else (if b < 8678475 then 62 else (if b < 8691375 then 63 else 64))) else (if b < 8717625 then (if b < 8706555 then 65 else 66) else (if b < 8762325 then 67 else (if b < 8783985 then 68 else 69)))) else (if b < 8939025 then (if b < 8855385 then (if b < 8838375 then 70 else 71) else (if b < 8868915 then 72 else (if b < 8909901 then 73 else 74))) else (if b < 9131265 then (if b < 9010365 then 75 else (if b < 9046125 then 76 else 77)) else (if b < 9142875 then 78 else (if b < 9177399 then 79 else 80))))))) else (if b < 10981971 then (if b < 9887625 then (if b < 9577425 then (if b < 9406425 then (if b < 9315405 then (if b < 9301545 then 81 else 82) else (if b < 9375075 then 83 else (if b < 9378135 then 84 else 85))) else (if b < 9485775 then (if b < 9449895 then 86 else 87) else (if b < 9492525 then 88 else (if b < 9499875 then 89 else 90)))) else (if b < 9738729 then (if b < 9640125 then (if b < 9625077 then 91 else 92) else (if b < 9647925 then 93 else (if b < 9733605 then 94 else 95))) else (if b < 9793875 then (if b < 9769815 then 96 else 97) else (if b < 9835605 then 98 else (if b < 9865275 then 99 else 100))))) else (if b < 10328955 then (if b < 10151295 then (if b < 9980685 then (if b < 9955575 then 101 else 102) else (if b < 9993375 then 103 else (if b < 10110375 then 104 else 105))) else (if b < 10208415 then (if b < 10166805 then 106 else 107) else (if b < 10247175 then 108 else (if b < 10271625 then 109 else 110)))) else (if b < 10750545 then (if b < 10678635 then (if b < 10520433 then 111 else 112) else (if b < 10696725 then 113 else (if b < 10712625 then 114 else 115))) else (if b < 10800075 then (if b < 10782975 then 116 else 117) else (if b < 10879575 then 118 else (if b < 10881675 then 119 else 120)))))) else (if b < 12270825 then (if b < 11647545 then (if b < 11254815 then (if b < 11149875 then (if b < 11050875 then 121 else 122) else (if b < 11158035 then 123 else (if b < 11227125 then 124 else 125))) else (if b < 11447205 then (if b < 11269125 then 126 else 127) else (if b < 11464695 then 128 else (if b < 11555325 then 129 else 130)))) else (if b < 12041865 then (if b < 11907675 then (if b < 11863467 then 131 else 132) else (if b < 11925375 then 133 else (if b < 12022725 then 134 else 135))) else (if b < 12122955 then (if b < 12111225 then 136 else 137) else (if b < 12159525 then 138 else (if b < 12225213 then 139 else 140))))) else (if b < 12639627 then (if b < 12461625 then (if b < 12329625 then (if b < 12311325 then 141 else 142) else (if b < 12412125 then 143 else (if b < 12430275 then 144 else 145))) else (if b < 12528945 then (if b < 12521775 then 146 else 147) else (if b < 12544875 then 148 else (if b < 12582465 then 149 else 150)))) else (if b < 12863475 then (if b < 12743115 then (if b < 12660375 then 151 else 152) else (if b < 12762585 then 153 else (if b < 12832875 then 154 else 155))) else (if b < 12970125 then (if b < 12953655 then 156 else (if b < 12966135 then 157 else 158)) else (if b < 13175085 then 159 else (if b < 13195215 then 160 else 161)))))))) else (if b < 16797375 then (if b < 14997213 then (if b < 14123025 then (if b < 13659975 then (if b < 13522275 then (if b < 13405095 then (if b < 13299525 then 162 else 163) else (if b < 13405665 then 164 else (if b < 13495365 then 165 else 166))) else (if b < 13542375 then (if b < 13536075 then 167 else 168) else (if b < 13652925 then 169 else (if b < 13654179 then 170 else 171)))) else (if b < 13952835 then (if b < 13859505 then (if b < 13753425 then 172 else 173) else (if b < 13872375 then 174 else (if b < 13882869 then 175 else 176))) else (if b < 14006895 then (if b < 13994925 then 177 else 178) else (if b < 14093625 then 179 else (if b < 14095125 then 180 else 181))))) else (if b < 14571375 then (if b < 14350875 then (if b < 14245875 then (if b < 14227785 then 182 else 183) else (if b < 14329575 then 184 else (if b < 14342625 then 185 else 186))) else (if b < 14470995 then (if b < 14468025 then 187 else 188) else (if b < 14481705 then 189 else (if b < 14493105 then 190 else 191)))) else (if b < 14733225 then (if b < 14607675 then (if b < 14574525 then 192 else 193) else (if b < 14711697 then 194 else (if b < 14724255 then 195 else 196))) else (if b < 14875575 then (if b < 14755125 then 197 else 198) else (if b < 14936625 then 199 else (if b < 14985075 then 200 else 201)))))) else (if b < 15915825 then (if b < 15479775 then (if b < 15325245 then (if b < 15096375 then (if b < 15077205 then 202 else 203) else (if b < 15126111 then 204 else (if b < 15222735 then 205 else 206))) else (if b < 15357375 then (if b < 15334935 then 207 else 208) else (if b < 15358365 then 209 else (if b < 15371475 then 210 else 211)))) else (if b < 15753375 then (if b < 15512175 then (if b < 15501915 then 212 else 213) else (if b < 15521625 then 214 else (if b < 15603315 then 215 else 216))) else (if b < 15790995 then (if b < 15766905 then 217 else 218) else (if b < 15892569 then 219 else (if b < 15906135 then 220 else 221))))) else (if b < 16340247 then (if b < 16098225 then (if b < 15967875 then (if b < 15944175 then 222 else 223) else (if b < 16004625 then 224 else (if b < 16042845 then 225 else 226))) else (if b < 16216725 then (if b < 16131555 then 227 else 228) else (if b < 16240185 then 229 else (if b < 16289175 then 230 else 231)))) else (if b < 16693875 then (if b < 16438275 then (if b < 16369353 then 232 else 233) else (if b < 16585965 then 234 else (if b < 16619625 then 235 else 236))) else (if b < 16751475 then (if b < 16697655 then 237 else (if b < 16748025 then 238 else 239)) else (if b < 16776045 then 240 else (if b < 16776375 then 241 else 242))))))) else (if b < 19042275 then (if b < 17954145 then (if b < 17223975 then (if b < 17037825 then (if b < 16901325 then (if b < 16855755 then 243 else 244) else (if b < 16913325 then 245 else (if b < 16960125 then 246 else 247))) else (if b < 17088885 then (if b < 17062815 then 248 else 249) else (if b < 17164125 then 250 else (if b < 17198181 then 251 else 252)))) else (if b < 17625465 then (if b < 17361435 then (if b < 17330565 then 253 else 254) else (if b < 17437875 then 255 else (if b < 17461125 then 256 else 257))) else (if b < 17683281 then (if b < 17647875 then 258 else 259) else (if b < 17926755 then 260 else (if b < 17949195 then 261 else 262))))) else (if b < 18441423 then (if b < 18124575 then (if b < 17989125 then (if b < 17962425 then 263 else 264) else (if b < 18070065 then 265 else (if b < 18096075 then 266 else 267))) else (if b < 18240495 then (if b < 18135975 then 268 else 269) else (if b < 18269475 then 270 else (if b < 18290475 then 271 else 272)))) else (if b < 18858015 then (if b < 18578637 then (if b < 18574875 then 273 else 274) else (if b < 18723375 then 275 else (if b < 18754995 then 276 else 277))) else (if b < 18899595 then (if b < 18871125 then 278 else 279) else (if b < 18923625 then 280 else (if b < 18985005 then 281 else 282)))))) else (if b < 20926125 then (if b < 19766175 then (if b < 19515375 then (if b < 19222665 then (if b < 19216575 then 283 else 284) else (if b < 19252035 then 285 else (if b < 19404225 then 286 else 287))) else (if b < 19577025 then (if b < 19559085 then 288 else 289) else (if b < 19606125 then 290 else (if b < 19704615 then 291 else 292)))) else (if b < 20221245 then (if b < 19911675 then (if b < 19826625 then 293 else 294) else (if b < 19921671 then 295 else (if b < 20099079 then 296 else 297))) else (if b < 20406375 then (if b < 20357415 then 298 else 299) else (if b < 20418825 then 300 else (if b < 20605725 then 301 else 302))))) else (if b < 5185711125 then (if b < 4969868475 then (if b < 21259875 then (if b < 21129045 then 303 else 304) else (if b < 4922309925 then 305 else (if b < 4929626625 then 306 else 307))) else (if b < 5053571523 then (if b < 5006451975 then 308 else 309) else (if b < 5130835875 then 310 else (if b < 5179126095 then 311 else 312)))) else (if b < 5459209371 then (if b < 5275706535 then (if b < 5267658165 then 313 else 314) else (if b < 5317411725 then 315 else (if b < 5359848585 then 316 else 317))) else (if b < 5595446325 then (if b < 5541302745 then 318 else (if b < 5578617915 then 319 else 320)) else (if b < 5646663225 then 321 else (if b < 5734463625 then 322 else 323)))))))))

private def aKnown := hit aAt aIx 324

private def aOK (i : ℕ) := packedCheck .paired 6 PrimeScanV1.empty (aAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah0 : RowSpan aOK 0 4 :=
  rowBlock_sound aOK 4 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah4 : RowSpan aOK 4 8 :=
  rowBlock_sound aOK 4 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah8 : RowSpan aOK 8 12 :=
  rowBlock_sound aOK 4 8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah12 : RowSpan aOK 12 16 :=
  rowBlock_sound aOK 4 12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah16 : RowSpan aOK 16 20 :=
  rowBlock_sound aOK 4 16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah20 : RowSpan aOK 20 24 :=
  rowBlock_sound aOK 4 20 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah24 : RowSpan aOK 24 28 :=
  rowBlock_sound aOK 4 24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah28 : RowSpan aOK 28 32 :=
  rowBlock_sound aOK 4 28 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah32 : RowSpan aOK 32 36 :=
  rowBlock_sound aOK 4 32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah36 : RowSpan aOK 36 40 :=
  rowBlock_sound aOK 4 36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah40 : RowSpan aOK 40 44 :=
  rowBlock_sound aOK 4 40 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah44 : RowSpan aOK 44 48 :=
  rowBlock_sound aOK 4 44 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah48 : RowSpan aOK 48 52 :=
  rowBlock_sound aOK 4 48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah52 : RowSpan aOK 52 56 :=
  rowBlock_sound aOK 4 52 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah56 : RowSpan aOK 56 60 :=
  rowBlock_sound aOK 4 56 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah60 : RowSpan aOK 60 64 :=
  rowBlock_sound aOK 4 60 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah64 : RowSpan aOK 64 68 :=
  rowBlock_sound aOK 4 64 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah68 : RowSpan aOK 68 72 :=
  rowBlock_sound aOK 4 68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah72 : RowSpan aOK 72 76 :=
  rowBlock_sound aOK 4 72 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah76 : RowSpan aOK 76 80 :=
  rowBlock_sound aOK 4 76 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah80 : RowSpan aOK 80 84 :=
  rowBlock_sound aOK 4 80 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah84 : RowSpan aOK 84 88 :=
  rowBlock_sound aOK 4 84 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah88 : RowSpan aOK 88 92 :=
  rowBlock_sound aOK 4 88 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah92 : RowSpan aOK 92 96 :=
  rowBlock_sound aOK 4 92 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah96 : RowSpan aOK 96 100 :=
  rowBlock_sound aOK 4 96 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah100 : RowSpan aOK 100 104 :=
  rowBlock_sound aOK 4 100 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah104 : RowSpan aOK 104 108 :=
  rowBlock_sound aOK 4 104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah108 : RowSpan aOK 108 112 :=
  rowBlock_sound aOK 4 108 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah112 : RowSpan aOK 112 116 :=
  rowBlock_sound aOK 4 112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah116 : RowSpan aOK 116 120 :=
  rowBlock_sound aOK 4 116 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah120 : RowSpan aOK 120 124 :=
  rowBlock_sound aOK 4 120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah124 : RowSpan aOK 124 128 :=
  rowBlock_sound aOK 4 124 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah128 : RowSpan aOK 128 132 :=
  rowBlock_sound aOK 4 128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah132 : RowSpan aOK 132 136 :=
  rowBlock_sound aOK 4 132 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah136 : RowSpan aOK 136 140 :=
  rowBlock_sound aOK 4 136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah140 : RowSpan aOK 140 144 :=
  rowBlock_sound aOK 4 140 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah144 : RowSpan aOK 144 148 :=
  rowBlock_sound aOK 4 144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah148 : RowSpan aOK 148 152 :=
  rowBlock_sound aOK 4 148 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah152 : RowSpan aOK 152 156 :=
  rowBlock_sound aOK 4 152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah156 : RowSpan aOK 156 160 :=
  rowBlock_sound aOK 4 156 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah160 : RowSpan aOK 160 164 :=
  rowBlock_sound aOK 4 160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah164 : RowSpan aOK 164 168 :=
  rowBlock_sound aOK 4 164 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah168 : RowSpan aOK 168 172 :=
  rowBlock_sound aOK 4 168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah172 : RowSpan aOK 172 176 :=
  rowBlock_sound aOK 4 172 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah176 : RowSpan aOK 176 180 :=
  rowBlock_sound aOK 4 176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah180 : RowSpan aOK 180 184 :=
  rowBlock_sound aOK 4 180 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah184 : RowSpan aOK 184 188 :=
  rowBlock_sound aOK 4 184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah188 : RowSpan aOK 188 192 :=
  rowBlock_sound aOK 4 188 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah192 : RowSpan aOK 192 196 :=
  rowBlock_sound aOK 4 192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah196 : RowSpan aOK 196 200 :=
  rowBlock_sound aOK 4 196 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah200 : RowSpan aOK 200 204 :=
  rowBlock_sound aOK 4 200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah204 : RowSpan aOK 204 208 :=
  rowBlock_sound aOK 4 204 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah208 : RowSpan aOK 208 212 :=
  rowBlock_sound aOK 4 208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah212 : RowSpan aOK 212 216 :=
  rowBlock_sound aOK 4 212 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah216 : RowSpan aOK 216 220 :=
  rowBlock_sound aOK 4 216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah220 : RowSpan aOK 220 224 :=
  rowBlock_sound aOK 4 220 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah224 : RowSpan aOK 224 228 :=
  rowBlock_sound aOK 4 224 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah228 : RowSpan aOK 228 232 :=
  rowBlock_sound aOK 4 228 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah232 : RowSpan aOK 232 236 :=
  rowBlock_sound aOK 4 232 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah236 : RowSpan aOK 236 240 :=
  rowBlock_sound aOK 4 236 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah240 : RowSpan aOK 240 244 :=
  rowBlock_sound aOK 4 240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah244 : RowSpan aOK 244 248 :=
  rowBlock_sound aOK 4 244 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah248 : RowSpan aOK 248 252 :=
  rowBlock_sound aOK 4 248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah252 : RowSpan aOK 252 256 :=
  rowBlock_sound aOK 4 252 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah256 : RowSpan aOK 256 260 :=
  rowBlock_sound aOK 4 256 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah260 : RowSpan aOK 260 264 :=
  rowBlock_sound aOK 4 260 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah264 : RowSpan aOK 264 268 :=
  rowBlock_sound aOK 4 264 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah268 : RowSpan aOK 268 272 :=
  rowBlock_sound aOK 4 268 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah272 : RowSpan aOK 272 276 :=
  rowBlock_sound aOK 4 272 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah276 : RowSpan aOK 276 280 :=
  rowBlock_sound aOK 4 276 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah280 : RowSpan aOK 280 284 :=
  rowBlock_sound aOK 4 280 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah284 : RowSpan aOK 284 288 :=
  rowBlock_sound aOK 4 284 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah288 : RowSpan aOK 288 292 :=
  rowBlock_sound aOK 4 288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah292 : RowSpan aOK 292 296 :=
  rowBlock_sound aOK 4 292 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah296 : RowSpan aOK 296 300 :=
  rowBlock_sound aOK 4 296 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah300 : RowSpan aOK 300 304 :=
  rowBlock_sound aOK 4 300 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah304 : RowSpan aOK 304 308 :=
  rowBlock_sound aOK 4 304 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah308 : RowSpan aOK 308 312 :=
  rowBlock_sound aOK 4 308 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah312 : RowSpan aOK 312 316 :=
  rowBlock_sound aOK 4 312 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah316 : RowSpan aOK 316 320 :=
  rowBlock_sound aOK 4 316 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah320 : RowSpan aOK 320 324 :=
  rowBlock_sound aOK 4 320 (by decide +kernel)

private theorem aAll : RowSpan aOK 0 324 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah0 ah4) (RowSpan.join ah8 (RowSpan.join ah12 ah16))) (RowSpan.join (RowSpan.join ah20 ah24) (RowSpan.join ah28 (RowSpan.join ah32 ah36)))) (RowSpan.join (RowSpan.join (RowSpan.join ah40 ah44) (RowSpan.join ah48 (RowSpan.join ah52 ah56))) (RowSpan.join (RowSpan.join ah60 ah64) (RowSpan.join ah68 (RowSpan.join ah72 ah76))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah80 ah84) (RowSpan.join ah88 (RowSpan.join ah92 ah96))) (RowSpan.join (RowSpan.join ah100 ah104) (RowSpan.join ah108 (RowSpan.join ah112 ah116)))) (RowSpan.join (RowSpan.join (RowSpan.join ah120 ah124) (RowSpan.join ah128 (RowSpan.join ah132 ah136))) (RowSpan.join (RowSpan.join ah140 ah144) (RowSpan.join ah148 (RowSpan.join ah152 ah156)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah160 ah164) (RowSpan.join ah168 (RowSpan.join ah172 ah176))) (RowSpan.join (RowSpan.join ah180 ah184) (RowSpan.join ah188 (RowSpan.join ah192 ah196)))) (RowSpan.join (RowSpan.join (RowSpan.join ah200 ah204) (RowSpan.join ah208 (RowSpan.join ah212 ah216))) (RowSpan.join (RowSpan.join ah220 ah224) (RowSpan.join ah228 (RowSpan.join ah232 ah236))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah240 ah244) (RowSpan.join ah248 (RowSpan.join ah252 ah256))) (RowSpan.join (RowSpan.join ah260 ah264) (RowSpan.join ah268 (RowSpan.join ah272 ah276)))) (RowSpan.join (RowSpan.join (RowSpan.join ah280 ah284) (RowSpan.join ah288 (RowSpan.join ah292 ah296))) (RowSpan.join (RowSpan.join ah300 (RowSpan.join ah304 ah308)) (RowSpan.join ah312 (RowSpan.join ah316 ah320)))))))

private theorem aSound : ∀ d t l b, aKnown d t l b = true → subtree .paired 6 PrimeScanV1.empty d t l b=true :=
  hit_sound _ _ aAt aIx 324 aAll

private def rw0 : Array ℕ := #[0xc518400e8088, 0xc563400e8088, 0xc5c6400e8108, 0xc6dec00e8109, 0xc6ffc00e8087, 0xc876c00e8087, 0xca59c00e8087, 0xcae5400e80c9, 0xcbf3400e8067, 0xcd71c00e8088, 0xce1fc00e8108, 0xcf60c00e8088, 0xcfa4400e8089, 0xd002c00e80c9, 0xd121400e8108, 0xd205400e80c8, 0xd292400e8109, 0xd2ec400e8087, 0xd33ec00e8087, 0xd467c00e8109, 0xd4ea400e8088, 0xd635c00e8108, 0xd69d400e8087, 0xd7e7400e8109, 0xd85dc00e8108, 0xda97c00e8087, 0xdaed400e8109, 0xdd9f400e8108, 0xdde1400e8088, 0xde14400e80c8, 0xde44400e8109, 0xdf5fc00e8087]

private def rw1 : Array ℕ := #[0xe00c400e8087, 0xe147400e80c8, 0xe219400e8089, 0xe3f1c00e8067, 0xe59d400e8088, 0xe7d7400e8087, 0xe946c00e8088]

private def rAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 1 then rw0 else rw1))[i%32]?.getD 0

private def rIx (b : ℕ) : ℕ := (if b < 217503 then (if b < 210375 then (if b < 203775 then (if b < 202521 then (if b < 202125 then 0 else 1) else (if b < 203643 then 2 else 3)) else (if b < 207207 then (if b < 205275 then 4 else 5) else (if b < 207765 then 6 else (if b < 208845 then 7 else 8)))) else (if b < 214149 then (if b < 212355 then (if b < 211071 then 9 else 10) else (if b < 212625 then 11 else (if b < 213003 then 12 else 13))) else (if b < 215625 then (if b < 215061 then 14 else 15) else (if b < 215985 then 16 else (if b < 216315 then 17 else 18))))) else (if b < 227409 then (if b < 221559 then (if b < 219351 then (if b < 218025 then 19 else 20) else (if b < 219765 then 21 else (if b < 221085 then 22 else 23))) else (if b < 224181 then (if b < 223839 then 24 else 25) else (if b < 226941 then 26 else (if b < 227205 then 27 else 28)))) else (if b < 231525 then (if b < 228735 then (if b < 227601 then 29 else 30) else (if b < 229425 then 31 else (if b < 230685 then 32 else 33))) else (if b < 235125 then (if b < 233415 then 34 else 35) else (if b < 237405 then 36 else (if b < 238875 then 37 else 38))))))

private def rKnown := hit rAt rIx 39

private def rOK (i : ℕ) := packedCheck .paired 6 aKnown (rAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh0 : RowSpan rOK 0 2 :=
  rowBlock_sound rOK 2 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh2 : RowSpan rOK 2 4 :=
  rowBlock_sound rOK 2 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh4 : RowSpan rOK 4 6 :=
  rowBlock_sound rOK 2 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh6 : RowSpan rOK 6 8 :=
  rowBlock_sound rOK 2 6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh8 : RowSpan rOK 8 10 :=
  rowBlock_sound rOK 2 8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh10 : RowSpan rOK 10 12 :=
  rowBlock_sound rOK 2 10 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh12 : RowSpan rOK 12 14 :=
  rowBlock_sound rOK 2 12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh14 : RowSpan rOK 14 16 :=
  rowBlock_sound rOK 2 14 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh16 : RowSpan rOK 16 18 :=
  rowBlock_sound rOK 2 16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh18 : RowSpan rOK 18 20 :=
  rowBlock_sound rOK 2 18 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh20 : RowSpan rOK 20 22 :=
  rowBlock_sound rOK 2 20 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh22 : RowSpan rOK 22 24 :=
  rowBlock_sound rOK 2 22 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh24 : RowSpan rOK 24 26 :=
  rowBlock_sound rOK 2 24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh26 : RowSpan rOK 26 28 :=
  rowBlock_sound rOK 2 26 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh28 : RowSpan rOK 28 30 :=
  rowBlock_sound rOK 2 28 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh30 : RowSpan rOK 30 32 :=
  rowBlock_sound rOK 2 30 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh32 : RowSpan rOK 32 34 :=
  rowBlock_sound rOK 2 32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh34 : RowSpan rOK 34 36 :=
  rowBlock_sound rOK 2 34 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh36 : RowSpan rOK 36 38 :=
  rowBlock_sound rOK 2 36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh38 : RowSpan rOK 38 39 :=
  rowBlock_sound rOK 1 38 (by decide +kernel)

private theorem rAll : RowSpan rOK 0 39 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh0 rh2) (RowSpan.join rh4 (RowSpan.join rh6 rh8))) (RowSpan.join (RowSpan.join rh10 rh12) (RowSpan.join rh14 (RowSpan.join rh16 rh18)))) (RowSpan.join (RowSpan.join (RowSpan.join rh20 rh22) (RowSpan.join rh24 (RowSpan.join rh26 rh28))) (RowSpan.join (RowSpan.join rh30 rh32) (RowSpan.join rh34 (RowSpan.join rh36 rh38)))))

private theorem rSound : ∀ d t l b, rKnown d t l b = true → subtree .paired 6 PrimeScanV1.empty d t l b=true :=
  hit_sound _ _ rAt rIx 39 (fun k h₀ h₁ => PrimeScanV1.expand _ _ _ aKnown aSound _ _ _ _ (rAll k h₀ h₁))

private def root (d t b : ℕ) := rKnown d t 29 b

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covered : sweep 201825 239085 root primes 12 384 1=true := by decide +kernel

def finish := lower_bound 201825 239085 root (fun d t b => rSound d t 29 b) covered

end A340230.PairedLeafV1

private theorem result1 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro q m hm cases div lo hi good
  apply A340230.PairedLeafV1.finish m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩


-- Adapted from proofs/oeis-a340230.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.lean
section

namespace A340230.PrimeScanV2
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



def page (i : ℕ) := (List.range' (64*i) 64).filter PrimeFilter.possiblePrime
def primes (i : ℕ) : List ℕ := (if i<156 then (if i<78 then (if i<39 then (if i<19 then (if i<9 then (if i<4 then (if i<2 then (if i<1 then [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] else [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]) else (if i<3 then [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] else [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251])) else (if i<6 then (if i<5 then [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] else [331, 337, 347, 349, 353, 359, 367, 373, 379, 383]) else (if i<7 then [389, 397, 401, 409, 419, 421, 431, 433, 439, 443] else (if i<8 then [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] else [521, 523, 541, 547, 557, 563, 569, 571])))) else (if i<14 then (if i<11 then (if i<10 then [577, 587, 593, 599, 601, 607, 613, 617, 619, 631] else [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]) else (if i<12 then [709, 719, 727, 733, 739, 743, 751, 757, 761] else (if i<13 then [769, 773, 787, 797, 809, 811, 821, 823, 827, 829] else [839, 853, 857, 859, 863, 877, 881, 883, 887]))) else (if i<16 then (if i<15 then [907, 911, 919, 929, 937, 941, 947, 953] else [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]) else (if i<17 then [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087] else (if i<18 then [1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151] else [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213]))))) else (if i<29 then (if i<24 then (if i<21 then (if i<20 then [1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279] else [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327]) else (if i<22 then [1361, 1367, 1373, 1381, 1399] else (if i<23 then [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471] else [1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]))) else (if i<26 then (if i<25 then [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597] else [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663]) else (if i<27 then [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723] else (if i<28 then [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789] else [1801, 1811, 1823, 1831, 1847])))) else (if i<34 then (if i<31 then (if i<30 then [1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913] else [1931, 1933, 1949, 1951, 1973, 1979]) else (if i<32 then [1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] else (if i<33 then [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111] else [2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]))) else (if i<36 then (if i<35 then [2179, 2203, 2207, 2213, 2221, 2237, 2239] else [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]) else (if i<37 then [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357] else (if i<38 then [2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423] else [2437, 2441, 2447, 2459, 2467, 2473, 2477])))))) else (if i<58 then (if i<48 then (if i<43 then (if i<41 then (if i<40 then [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557] else [2579, 2591, 2593, 2609, 2617, 2621]) else (if i<42 then [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687] else [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749])) else (if i<45 then (if i<44 then [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803] else [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879]) else (if i<46 then [2887, 2897, 2903, 2909, 2917, 2927, 2939] else (if i<47 then [2953, 2957, 2963, 2969, 2971, 2999, 3001] else [3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067])))) else (if i<53 then (if i<50 then (if i<49 then [3079, 3083, 3089, 3109, 3119, 3121] else [3137, 3163, 3167, 3169, 3181, 3187, 3191]) else (if i<51 then [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259] else (if i<52 then [3271, 3299, 3301, 3307, 3313, 3319, 3323] else [3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391]))) else (if i<55 then (if i<54 then [3407, 3413, 3433, 3449] else [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517]) else (if i<56 then [3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583] else (if i<57 then [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643] else [3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709]))))) else (if i<68 then (if i<63 then (if i<60 then (if i<59 then [3719, 3727, 3733, 3739, 3761, 3767, 3769] else [3779, 3793, 3797, 3803, 3821, 3823, 3833]) else (if i<61 then [3847, 3851, 3853, 3863, 3877, 3881, 3889] else (if i<62 then [3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967] else [3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027]))) else (if i<65 then (if i<64 then [4049, 4051, 4057, 4073, 4079, 4091, 4093] else [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159]) else (if i<66 then [4177, 4201, 4211, 4217, 4219] else (if i<67 then [4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283] else [4289, 4297, 4327, 4337, 4339, 4349])))) else (if i<73 then (if i<70 then (if i<69 then [4357, 4363, 4373, 4391, 4397, 4409] else [4421, 4423, 4441, 4447, 4451, 4457, 4463]) else (if i<71 then [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523] else (if i<72 then [4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603] else [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663]))) else (if i<75 then (if i<74 then [4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733] else [4751, 4759, 4783, 4787, 4789, 4793, 4799]) else (if i<76 then [4801, 4813, 4817, 4831, 4861] else (if i<77 then [4871, 4877, 4889, 4903, 4909, 4919] else [4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987]))))))) else (if i<117 then (if i<97 then (if i<87 then (if i<82 then (if i<80 then (if i<79 then [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051] else [5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119]) else (if i<81 then [5147, 5153, 5167, 5171, 5179] else [5189, 5197, 5209, 5227, 5231, 5233, 5237])) else (if i<84 then (if i<83 then [5261, 5273, 5279, 5281, 5297, 5303, 5309] else [5323, 5333, 5347, 5351]) else (if i<85 then [5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437] else (if i<86 then [5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503] else [5507, 5519, 5521, 5527, 5531, 5557, 5563])))) else (if i<92 then (if i<89 then (if i<88 then [5569, 5573, 5581, 5591, 5623] else [5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693]) else (if i<90 then [5701, 5711, 5717, 5737, 5741, 5743, 5749] else (if i<91 then [5779, 5783, 5791, 5801, 5807, 5813, 5821] else [5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881]))) else (if i<94 then (if i<93 then [5897, 5903, 5923, 5927, 5939] else [5953, 5981, 5987, 6007, 6011]) else (if i<95 then [6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079] else (if i<96 then [6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143] else [6151, 6163, 6173, 6197, 6199, 6203]))))) else (if i<107 then (if i<102 then (if i<99 then (if i<98 then [6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271] else [6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329]) else (if i<100 then [6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397] else (if i<101 then [6421, 6427, 6449, 6451] else [6469, 6473, 6481, 6491, 6521]))) else (if i<104 then (if i<103 then [6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581] else [6599, 6607, 6619, 6637, 6653]) else (if i<105 then [6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719] else (if i<106 then [6733, 6737, 6761, 6763, 6779, 6781] else [6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841])))) else (if i<112 then (if i<109 then (if i<108 then [6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911] else [6917, 6947, 6949, 6959, 6961, 6967, 6971]) else (if i<110 then [6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039] else (if i<111 then [7043, 7057, 7069, 7079, 7103] else [7109, 7121, 7127, 7129, 7151, 7159]))) else (if i<114 then (if i<113 then [7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229] else [7237, 7243, 7247, 7253, 7283]) else (if i<115 then [7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351] else (if i<116 then [7369, 7393, 7411, 7417] else [7433, 7451, 7457, 7459, 7477, 7481, 7487])))))) else (if i<136 then (if i<126 then (if i<121 then (if i<119 then (if i<118 then [7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549] else [7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607]) else (if i<120 then [7621, 7639, 7643, 7649, 7669, 7673] else [7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741])) else (if i<123 then (if i<122 then [7753, 7757, 7759, 7789, 7793] else [7817, 7823, 7829, 7841, 7853, 7867]) else (if i<124 then [7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933] else (if i<125 then [7937, 7949, 7951, 7963, 7993] else [8009, 8011, 8017, 8039, 8053, 8059])))) else (if i<131 then (if i<128 then (if i<127 then [8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123] else [8147, 8161, 8167, 8171, 8179, 8191]) else (if i<129 then [8209, 8219, 8221, 8231, 8233, 8237, 8243] else (if i<130 then [8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317] else [8329, 8353, 8363, 8369, 8377]))) else (if i<133 then (if i<132 then [8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447] else [8461, 8467, 8501]) else (if i<134 then [8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573] else (if i<135 then [8581, 8597, 8599, 8609, 8623, 8627, 8629] else [8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699]))))) else (if i<146 then (if i<141 then (if i<138 then (if i<137 then [8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761] else [8779, 8783, 8803, 8807, 8819, 8821, 8831]) else (if i<139 then [8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893] else (if i<140 then [8923, 8929, 8933, 8941, 8951] else [8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013]))) else (if i<143 then (if i<142 then [9029, 9041, 9043, 9049, 9059, 9067] else [9091, 9103, 9109, 9127, 9133, 9137, 9151]) else (if i<144 then [9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209] else (if i<145 then [9221, 9227, 9239, 9241, 9257, 9277] else [9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343])))) else (if i<151 then (if i<148 then (if i<147 then [9349, 9371, 9377, 9391, 9397, 9403] else [9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467]) else (if i<149 then [9473, 9479, 9491, 9497, 9511, 9521, 9533] else (if i<150 then [9539, 9547, 9551, 9587] else [9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661]))) else (if i<153 then (if i<152 then [9677, 9679, 9689, 9697, 9719, 9721] else [9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791]) else (if i<154 then [9803, 9811, 9817, 9829, 9833, 9839, 9851] else (if i<155 then [9857, 9859, 9871, 9883, 9887, 9901, 9907] else [9923, 9929, 9931, 9941, 9949, 9967, 9973])))))))) else (if i<234 then (if i<195 then (if i<175 then (if i<165 then (if i<160 then (if i<158 then (if i<157 then [10007, 10009, 10037, 10039] else [10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111]) else (if i<159 then [10133, 10139, 10141, 10151, 10159, 10163, 10169] else [10177, 10181, 10193, 10211, 10223])) else (if i<162 then (if i<161 then [10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303] else [10313, 10321, 10331, 10333, 10337, 10343, 10357]) else (if i<163 then [10369, 10391, 10399, 10427, 10429] else (if i<164 then [10433, 10453, 10457, 10459, 10463, 10477, 10487] else [10499, 10501, 10513, 10529, 10531, 10559])))) else (if i<170 then (if i<167 then (if i<166 then [10567, 10589, 10597, 10601, 10607, 10613] else [10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687]) else (if i<168 then [10691, 10709, 10711, 10723, 10729, 10733, 10739] else (if i<169 then [10753, 10771, 10781, 10789, 10799] else [10831, 10837, 10847, 10853, 10859, 10861, 10867]))) else (if i<172 then (if i<171 then [10883, 10889, 10891, 10903, 10909, 10937, 10939] else [10949, 10957, 10973, 10979, 10987, 10993, 11003]) else (if i<173 then [11027, 11047, 11057, 11059, 11069, 11071] else (if i<174 then [11083, 11087, 11093, 11113, 11117, 11119, 11131] else [11149, 11159, 11161, 11171, 11173, 11177, 11197]))))) else (if i<185 then (if i<180 then (if i<177 then (if i<176 then [11213, 11239, 11243, 11251, 11257, 11261] else [11273, 11279, 11287, 11299, 11311, 11317, 11321]) else (if i<178 then [11329, 11351, 11353, 11369, 11383] else (if i<179 then [11393, 11399, 11411, 11423, 11437, 11443, 11447] else [11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519]))) else (if i<182 then (if i<181 then [11527, 11549, 11551, 11579] else [11587, 11593, 11597, 11617, 11621, 11633]) else (if i<183 then [11657, 11677, 11681, 11689, 11699, 11701] else (if i<184 then [11717, 11719, 11731, 11743] else [11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839])))) else (if i<190 then (if i<187 then (if i<186 then [11863, 11867, 11887, 11897, 11903] else [11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959]) else (if i<188 then [11969, 11971, 11981, 11987, 12007, 12011] else (if i<189 then [12037, 12041, 12043, 12049, 12071, 12073] else [12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157]))) else (if i<192 then (if i<191 then [12161, 12163, 12197, 12203, 12211] else [12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281]) else (if i<193 then [12289, 12301, 12323, 12329, 12343, 12347] else (if i<194 then [12373, 12377, 12379, 12391, 12401, 12409, 12413] else [12421, 12433, 12437, 12451, 12457, 12473, 12479])))))) else (if i<214 then (if i<204 then (if i<199 then (if i<197 then (if i<196 then [12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541] else [12547, 12553, 12569, 12577, 12583, 12589, 12601]) else (if i<198 then [12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671] else [12689, 12697, 12703, 12713, 12721])) else (if i<201 then (if i<200 then [12739, 12743, 12757, 12763, 12781, 12791, 12799] else [12809, 12821, 12823, 12829, 12841, 12853]) else (if i<202 then [12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923] else (if i<203 then [12941, 12953, 12959, 12967, 12973, 12979, 12983] else [13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049])))) else (if i<209 then (if i<206 then (if i<205 then [13063, 13093, 13099, 13103, 13109] else [13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183]) else (if i<207 then [13187, 13217, 13219, 13229, 13241] else (if i<208 then [13249, 13259, 13267, 13291, 13297, 13309] else [13313, 13327, 13331, 13337, 13339, 13367]))) else (if i<211 then (if i<210 then [13381, 13397, 13399, 13411, 13417, 13421] else [13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499]) else (if i<212 then [13513, 13523, 13537, 13553, 13567] else (if i<213 then [13577, 13591, 13597, 13613, 13619, 13627] else [13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693]))))) else (if i<224 then (if i<219 then (if i<216 then (if i<215 then [13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759] else [13763, 13781, 13789, 13799, 13807]) else (if i<217 then [13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883] else (if i<218 then [13901, 13903, 13907, 13913, 13921, 13931, 13933] else [13963, 13967, 13997, 13999, 14009, 14011]))) else (if i<221 then (if i<220 then [14029, 14033, 14051, 14057, 14071] else [14081, 14083, 14087, 14107, 14143]) else (if i<222 then [14149, 14153, 14159, 14173, 14177, 14197, 14207] else (if i<223 then [14221, 14243, 14249, 14251] else [14281, 14293, 14303, 14321, 14323, 14327])))) else (if i<229 then (if i<226 then (if i<225 then [14341, 14347, 14369, 14387, 14389] else [14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461]) else (if i<227 then [14479, 14489, 14503, 14519] else (if i<228 then [14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591] else [14593, 14621, 14627, 14629, 14633, 14639, 14653]))) else (if i<231 then (if i<230 then [14657, 14669, 14683, 14699, 14713, 14717] else [14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783]) else (if i<232 then [14797, 14813, 14821, 14827, 14831, 14843] else (if i<233 then [14851, 14867, 14869, 14879, 14887, 14891, 14897] else [14923, 14929, 14939, 14947, 14951, 14957, 14969]))))))) else (if i<273 then (if i<253 then (if i<243 then (if i<238 then (if i<236 then (if i<235 then [14983, 15013, 15017, 15031] else [15053, 15061, 15073, 15077, 15083, 15091, 15101]) else (if i<237 then [15107, 15121, 15131, 15137, 15139, 15149, 15161] else [15173, 15187, 15193, 15199, 15217, 15227])) else (if i<240 then (if i<239 then [15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289] else [15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359]) else (if i<241 then [15361, 15373, 15377, 15383, 15391, 15401, 15413] else (if i<242 then [15427, 15439, 15443, 15451, 15461, 15467, 15473] else [15493, 15497, 15511, 15527, 15541, 15551])))) else (if i<248 then (if i<245 then (if i<244 then [15559, 15569, 15581, 15583, 15601, 15607] else [15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679]) else (if i<246 then [15683, 15727, 15731, 15733, 15737, 15739] else (if i<247 then [15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803] else [15809, 15817, 15823, 15859]))) else (if i<250 then (if i<249 then [15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923] else [15937, 15959, 15971, 15973, 15991]) else (if i<251 then [16001, 16007, 16033, 16057, 16061, 16063] else (if i<252 then [16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127] else [16139, 16141, 16183, 16187, 16189]))))) else (if i<263 then (if i<258 then (if i<255 then (if i<254 then [16193, 16217, 16223, 16229, 16231, 16249, 16253] else [16267, 16273, 16301, 16319]) else (if i<256 then [16333, 16339, 16349, 16361, 16363, 16369, 16381] else (if i<257 then [16411, 16417, 16421, 16427, 16433, 16447] else [16451, 16453, 16477, 16481, 16487, 16493]))) else (if i<260 then (if i<259 then [16519, 16529, 16547, 16553, 16561, 16567, 16573] else [16603, 16607, 16619, 16631, 16633]) else (if i<261 then [16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703] else (if i<262 then [16729, 16741, 16747, 16759, 16763] else [16787, 16811, 16823, 16829, 16831])))) else (if i<268 then (if i<265 then (if i<264 then [16843, 16871, 16879, 16883, 16889] else [16901, 16903, 16921, 16927, 16931, 16937, 16943]) else (if i<266 then [16963, 16979, 16981, 16987, 16993, 17011, 17021] else (if i<267 then [17027, 17029, 17033, 17041, 17047, 17053, 17077] else [17093, 17099, 17107, 17117, 17123, 17137]))) else (if i<270 then (if i<269 then [17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209] else [17231, 17239, 17257]) else (if i<271 then [17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341] else (if i<272 then [17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401] else [17417, 17419, 17431, 17443, 17449, 17467, 17471])))))) else (if i<292 then (if i<282 then (if i<277 then (if i<275 then (if i<274 then [17477, 17483, 17489, 17491, 17497, 17509, 17519] else [17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599]) else (if i<276 then [17609, 17623, 17627, 17657, 17659] else [17669, 17681, 17683, 17707, 17713])) else (if i<279 then (if i<278 then [17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791] else [17807, 17827, 17837, 17839, 17851]) else (if i<280 then [17863, 17881, 17891, 17903, 17909, 17911] else (if i<281 then [17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981] else [17987, 17989, 18013, 18041, 18043, 18047])))) else (if i<287 then (if i<284 then (if i<283 then [18049, 18059, 18061, 18077, 18089, 18097] else [18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169]) else (if i<285 then [18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233] else (if i<286 then [18251, 18253, 18257, 18269, 18287, 18289, 18301] else [18307, 18311, 18313, 18329, 18341, 18353, 18367]))) else (if i<289 then (if i<288 then [18371, 18379, 18397, 18401, 18413, 18427] else [18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493]) else (if i<290 then [18503, 18517, 18521, 18523, 18539, 18541, 18553] else (if i<291 then [18583, 18587, 18593, 18617] else [18637, 18661, 18671, 18679]))))) else (if i<302 then (if i<297 then (if i<294 then (if i<293 then [18691, 18701, 18713, 18719, 18731, 18743, 18749] else [18757, 18773, 18787, 18793, 18797, 18803]) else (if i<295 then [18839, 18859, 18869] else (if i<296 then [18899, 18911, 18913, 18917, 18919] else [18947, 18959, 18973, 18979, 19001]))) else (if i<299 then (if i<298 then [19009, 19013, 19031, 19037, 19051, 19069] else [19073, 19079, 19081, 19087, 19121]) else (if i<300 then [19139, 19141, 19157, 19163, 19181, 19183] else (if i<301 then [19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259] else [19267, 19273, 19289, 19301, 19309, 19319])))) else (if i<307 then (if i<304 then (if i<303 then [19333, 19373, 19379, 19381, 19387, 19391] else [19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447]) else (if i<305 then [19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507] else (if i<306 then [19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583] else [19597, 19603, 19609]))) else (if i<309 then (if i<308 then [19661, 19681, 19687, 19697, 19699, 19709] else [19717, 19727, 19739, 19751, 19753, 19759, 19763]) else (if i<310 then [19777, 19793, 19801, 19813, 19819] else (if i<311 then [19841, 19843, 19853, 19861, 19867, 19889, 19891] else [19913, 19919, 19927, 19937, 19949, 19961, 19963])))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pages : ∀ i : Fin 312, primes i = page i := by decide +kernel

private theorem mem_page {p : ℕ} (hp : p.Prime) (low : p<19968) : p ∈ primes (p/64) := by
  have eq : primes (p/64)=page (p/64) := pages ⟨p/64,by omega⟩
  simp only [eq, page, List.mem_filter, PrimeFilter.possiblePrime_prime p hp, and_true]
  exact List.mem_range'.mpr ⟨p%64,by omega,by omega⟩

def scanPages (visit : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, i =>
    (if lo ≤ 64*i ∧ 64*i+63 ≤ hi then (primes i).all visit else
      (primes i).all (fun p => if p<lo then true else if hi<p then true else visit p)) &&
    scanPages visit lo hi k (i+1)

private theorem page_mem (visit : ℕ → Bool) (lo hi k i p : ℕ)
    (hp : p.Prime) (hl : lo≤p) (hu : p≤hi) (hs : hi<19968)
    (hlo : i ≤ p/64) (hhi : p/64 < i+k)
    (h : scanPages visit lo hi k i=true) : visit p=true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [scanPages, Bool.and_eq_true] at h
    by_cases eq : i=p/64
    · subst i
      have mem := mem_page hp (by omega)
      have hit := h.1
      split at hit
      · exact List.all_eq_true.mp hit p mem
      · simpa [not_lt.mpr hl,not_lt.mpr hu] using List.all_eq_true.mp hit p mem
    · exact ih (i+1) (by omega) (by omega) h.2

def finish (visit : ℕ → Bool) (cap e fuel lo : ℕ) : Bool :=
  if e=1 ∧ cap<19968 then scanPages visit lo cap (cap/64+1-lo/64) (lo/64)
  else walk visit cap e fuel lo

theorem finish_mem (visit : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (hf : p-lo<fuel) (hh : finish visit cap e fuel lo=true) : visit p=true := by
  unfold finish at hh
  split at hh
  · rename_i hot
    rw [hot.1,pow_one] at hc
    exact page_mem visit lo cap _ _ p hp hl hc hot.2 (by omega) (by omega) hh
  · exact walk_mem _ _ _ _ _ _ hp hl hc hf hh


def branch (B : ℕ) (allowed reject : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then finish (fun p => let q := b*p^e; !allowed q || reject q) (B/b) e (B+1) lo else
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
        have hh := finish_mem _ _ _ _ _ p hp hlp last (by omega) br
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

end A340230.PrimeScanV2
end

section


namespace A340230.PairedGateV2

open ExactEnumeration

/-- The primes through 101 and their largest powers below 175. -/
def small : ℕ := 0xaf2fa8f8a2d02a93ae69c9f8987d5efe
def powers : ℕ := 0x1c38aa53309b071b9e15ce2291dd4a6b3499280
def mask : ℕ := powers*small

private theorem covered : ∀ p : Fin 103, p.val.Prime → p.val ∣ small := by decide +kernel
private theorem enough : ∀ x : Fin 175, x.val ∣ mask → x.val ∣ powers := by decide +kernel
private theorem primes : ∀ p : Fin 175, p.val.Prime → p.val ∣ mask → p.val < 103 := by decide +kernel

theorem lower {n t : ℕ} (hn : 0 < n) (count : n.divisors.card=t)
    (short : n.gcd mask < 175) :
    (n.gcd mask).divisors.card ∣ t ∧
    (n.gcd mask) * 103^(needed (t/(n.gcd mask).divisors.card)) ≤ n := by
  let g := n.gcd mask
  let r := n / g
  have dg : g ∣ n := Nat.gcd_dvd_left _ _
  have mg : g ∣ mask := Nat.gcd_dvd_right _ _
  have decomp : g*r=n := Nat.mul_div_cancel' dg
  have gn : 0<g := Nat.pos_of_dvd_of_pos dg hn
  have rn : r≠0 := by intro h; simp [h] at decomp; omega
  have rough (p : ℕ) (prime : p.Prime) (pr : p∣r) : 103≤p := by
    by_contra! h
    have dm : g*p ∣ mask := mul_dvd_mul (enough ⟨g,short⟩ mg) (covered ⟨p,h⟩ prime)
    have dn : g*p ∣ n := decomp ▸ mul_dvd_mul_left g pr
    have le := Nat.le_of_dvd gn (Nat.dvd_gcd dn dm)
    have gt := Nat.mul_lt_mul_of_pos_left prime.one_lt gn
    omega
  have co : g.Coprime r := by
    change g.gcd r = 1
    by_contra bad
    let p := (g.gcd r).minFac
    have hp := Nat.minFac_prime bad
    have pg : p ∣ g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left g r)
    have pr : p ∣ r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right g r)
    have hi := Nat.le_of_dvd gn pg
    exact (not_lt.mpr (rough p hp pr)) (primes ⟨p,lt_of_le_of_lt hi short⟩ hp (pg.trans mg))
  have num : g.divisors.card*r.divisors.card=t := by rw [←co.card_divisors_mul,decomp,count]
  have pos : 0<g.divisors.card := by exact Finset.card_pos.mpr ⟨1,by simp [gn.ne']⟩
  have eq : t/g.divisors.card=r.divisors.card := by rw [←num,Nat.mul_div_cancel_left _ pos]
  have chain := divisorChain_of_pos r 103 rn rough
  have lo := chain.rough_power (by decide) (needed_bound r.divisors.card)
  refine ⟨⟨_,num.symm⟩,?_⟩
  change g*103^(needed (t/g.divisors.card))≤n
  rw [eq,←decomp]
  exact Nat.mul_le_mul_left g lo

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem oddBound : ∀ x : Fin 175, x.val%2=1 → x.val%3≠0 →
    x.val.divisors.card ∣ 96 → 213536830506 < x.val*103^(needed (96/x.val.divisors.card)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem evenBound : ∀ x : Fin 140, x.val%2=0 → x.val%3≠0 →
    x.val.divisors.card ∣ 192 → 213536830506 < x.val*103^(needed (192/x.val.divisors.card)) := by
  decide +kernel

def impossible (q : ℕ) : Bool :=
  decide ((q-2).gcd mask < 175) || decide ((q-1).gcd mask < 140)

theorem passes (q : ℕ) (qb : 3≤q) (ub : q≤213536830506) (odd : q%2=1) (th : 3∣q)
    (h96 : (q-2).divisors.card=96) (h192 : (q-1).divisors.card=192) :
    impossible q=false := by
  let a := (q-2).gcd mask
  let b := (q-1).gcd mask
  have da : a ∣ q-2 := Nat.gcd_dvd_left _ _
  have db : b ∣ q-1 := Nat.gcd_dvd_left _ _
  have a2 : a%2=1 := by
    by_contra h
    have := (show 2 ∣ a by omega).trans da
    omega
  have a3 : a%3≠0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans da
    omega
  have b2 : b%2=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd (show 2∣q-1 by omega) (by decide))
  have b3 : b%3≠0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans db
    omega
  have largerA : ¬a < 175 := by
    intro h
    obtain ⟨hd,hl⟩ := lower (by omega) h96 h
    exact (not_lt.mpr (hl.trans (by omega))) (oddBound ⟨a,h⟩ a2 a3 hd)
  have largerB : ¬b < 140 := by
    intro h
    obtain ⟨hd,hl⟩ := lower (by omega) h192 (show b<175 by omega)
    exact (not_lt.mpr (hl.trans (by omega))) (evenBound ⟨b,h⟩ b2 b3 hd)
  change (decide (a<175) || decide (b<140))=false
  simp [largerA,largerB]

end A340230.PairedGateV2

namespace A340230.ReducedRunsV2
open SquarefulTrees

def reject (f : SquarefulTrees.Family) (K q : ℕ) : Bool := match f with
  | .left => ReducedCheck.alone (q-6) K 6
  | .right => ReducedCheck.alone (q-5) K 5
  | .paired => PairedGateV2.impossible q || ReducedCheck.paired (q-6) K
  | .half => ReducedCheck.alone (2*q-6) K 6

def subtree (f : SquarefulTrees.Family) (K : ℕ) (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  PrimeScanV2.tree (bound f) (allowed f) (reject f K) hint

def search (f : SquarefulTrees.Family) (K : ℕ) := subtree f K PrimeScanV2.empty 12 (divisorCount f K) (lower f) 1

theorem search_sound {f : SquarefulTrees.Family} {K q : ℕ} (hq : 0<q) (small : q≤bound f)
    (ht : q.divisors.card=divisorCount f K) (hlo : ∀ p, p.Prime → p∣q → lower f≤p)
    (hres : allowed f q=true) (checked : search f K=true) : reject f K q=true := by
  have c := divisorChain_of_pos q (lower f) (by omega) hlo
  rw [ht] at c
  simpa using PrimeScanV2.tree_sound (bound f) (allowed f) (reject f K) 12 (divisorCount f K)
    (lower f) q 1 (by decide) c (by simpa using small) (by simpa using hres) checked

end A340230.ReducedRunsV2
end

section

namespace A340230.ReducedRunsV2
open PrimePower

/-- A tree state packs a depth, a divisor count, the lower prime and the prefix product. -/
def packedCheck (f : SquarefulTrees.Family) (K : ℕ) (known : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  subtree f K known (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

def hit (atRow index : ℕ → ℕ) (size d t l b : ℕ) : Bool :=
  let i := index b
  let x := atRow i
  decide (i<size) && x%16 == d && x/16%2048 == t && x/32768%32768 == l && x/1073741824 == b

theorem hit_sound (f : SquarefulTrees.Family) (K : ℕ) (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheck f K PrimeScanV2.empty (atRow i)) 0 size)
    (d t l b : ℕ) (h : hit atRow index size d t l b=true) : subtree f K PrimeScanV2.empty d t l b=true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheck,hd,ht,hl,hb] using hrow

end A340230.ReducedRunsV2
end


namespace A340230.PairedPartsV2
open ReducedRunsV2 OMA.S_oeis_a340230

abbrev B := 213536830506
def primes : List ℕ := [3,5,7,11,13,17,19,23]
def key (ps : List ℕ) (n : ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod

private theorem strip_key {n p : ℕ} (pn : 0 < n) (hp : p.Prime) {ps : List ℕ} (sep : p ∉ ps) :
    let e := n.factorization p
    let u := n / p^e
    key (p::ps) n = p^e * key ps u := by
  let e := n.factorization p
  let u := n / p^e
  have hu : 0 < u := Nat.ordCompl_pos p pn.ne'
  have hm : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
  change p^e * key ps n = p^e * key ps u
  congr 1
  unfold key
  congr 1
  apply List.map_congr_left
  intro s hs
  have ne : s ≠ p := by intro eq; exact sep (eq ▸ hs)
  have zero : p.factorization s=0 := by
    rw [hp.factorization]
    simp [ne]
  have heq : n.factorization s = u.factorization s := by
    rw [←hm, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply,zero,smul_zero,zero_add]
  rw [heq]

def sweep (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(ExactEnumeration.needed t) ≤ B
    then root d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then sweep L U root ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true

private theorem key_pos (ps : List ℕ) (n : ℕ) (prime : ∀ p∈ps, Nat.Prime p) :
    0 < key ps n := by
  induction ps with
  | nil => simp [key]
  | cons p ps ih =>
    have hp := prime p (by simp)
    have htail := ih (fun q hq => prime q (by simp [hq]))
    change 0 < p^_ * key ps n
    exact Nat.mul_pos (pow_pos hp.pos _) htail

theorem sweep_sound (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, root d t b = true → subtree .paired 6 PrimeScanV2.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (cnt : n.divisors.card=t)
    (rough : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : sweep L U root ps d t b=true) :
    (PairedGateV2.impossible (b*n) || ReducedCheck.paired (b*n-6) 6)=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := divisorChain_of_pos n 29 pn.ne' (by
      intro p hp hd
      simpa using (rough p hp hd))
    rw [cnt] at c
    have pow_le := c.rough_power (by decide) (ExactEnumeration.needed_bound t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have thr : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have atRoot : root d t b = true := by simpa [sweep,l,u,thr,small] using ok
    exact PrimeScanV2.tree_sound (SquarefulTrees.bound .paired) (SquarefulTrees.allowed .paired)
      (reject .paired 6) d t 29 n b pb c (by simpa [SquarefulTrees.bound] using size)
      (by rfl) (root_ok d t b atRoot)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have tailprime : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,cnt,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have keyeq : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [strip_key pn hp dp.1, Nat.mul_assoc]
    have live : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (key_pos (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have bpow : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt bpow
      simp [List.mem_range]; omega
    simp only [sweep,if_neg live,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 tailprime pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v primev hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases rough v primev hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (keyeq ▸ lower) (keyeq ▸ upper) (keyeq ▸ three) next
    simpa only [eq] using a

private theorem root_checks (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key primes q) (hi : key primes q < U)
    (root : ℕ → ℕ → ℕ → Bool) (root_ok : ∀ d t b, root d t b=true →
       subtree .paired 6 PrimeScanV2.empty d t 29 b = true)
    (checked : sweep L U root primes 12 384 1=true) :
    (PairedGateV2.impossible (q) || ReducedCheck.paired (q-6) 6)=true := by
  have pp : ∀ p∈primes, Nat.Prime p := by decide
  have rough : ∀ p, p.Prime → p∣q → p∈primes ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈primes := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key primes q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using sweep_sound L U root root_ok primes 12 384 1 q (by decide) pp pos (by decide)
    ht rough (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked

theorem lower_bound (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (root_ok : ∀ d t b, root d t b=true → subtree .paired 6 PrimeScanV2.empty d t 29 b=true)
    (checked : sweep L U root primes 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key primes (m+6) ∧ key primes (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key primes (m+5) ∧ key primes (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := root_checks (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ root_ok checked
    have ok := PairedGateV2.passes (m+6) (by omega) (by omega) (by omega) h3
      (by rw [show m+6-2=m+4 by omega]; exact h 4 (by decide))
      (by rw [show m+6-1=m+5 by omega]; exact h 5 (by decide))
    rw [ok, Bool.false_or] at r
    simp [ReducedCheck.paired_left_false pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := root_checks (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ root_ok checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    have ok := PairedGateV2.passes (m+5) (by omega) (by omega) (by omega) h3
      (by rw [show m+5-2=m+3 by omega]; exact h 3 (by decide))
      (by rw [show m+5-1=m+4 by omega]; exact h 4 (by decide))
    rw [ok, Bool.false_or] at r
    rw [ReducedCheck.paired_right_false h'] at r
    exact Bool.noConfusion r
end A340230.PairedPartsV2

namespace A340230.PairedLeafV2
open ReducedRunsV2 PrimePower PairedPartsV2

private def aw0 : Array ℕ := #[0x1ab461c00f0046, 0x1ae8b7c00f0047, 0x1b49e9c00f0046, 0x1b5e79400f0047, 0x1b8123400f0047, 0x1bc368400f0047, 0x1c1784c00f0047, 0x1c47f2400f0046, 0x1c8bdb40100046, 0x1cc3cd40100047, 0x1d071bc00f0047, 0x1d2bb340100046, 0x1d3270400f0047, 0x1d41adc0100047, 0x1d43c5400f0046, 0x1d66bbc0100047, 0x1d7aa7c00f0046, 0x1dad92c0100047, 0x1db46dc00f0047, 0x1df9c1c00f0046, 0x1e077c40100047, 0x1e366b400f0047, 0x1e3b40c0100046, 0x1e96c3c00f0047, 0x1eb868c00f0047, 0x1ebd81c00f0047, 0x1f079940100047, 0x1f35eac0100047, 0x1f4871c0100046, 0x1f4df0c00f0047, 0x1f7cab400f0047, 0x1f831d40100046]

private def aw1 : Array ℕ := #[0x1fc0df40100047, 0x1fcad5400f0046, 0x200afb40100046, 0x204bd3c0100047, 0x20539ec00f0046, 0x20b2d140100047, 0x20d6c840100047, 0x20dc3b40100047, 0x2176a040100047, 0x21a893c0100047, 0x21fc21c0100046, 0x221247c0130046, 0x22550dc0130047, 0x228e5a40100046, 0x22d10fc0130046, 0x22eb4b40130047, 0x23178540130047, 0x236c1240130047, 0x23d762c0130047, 0x24152c40130046, 0x250911c0130047, 0x25405a40130047, 0x25567740130046, 0x259c7dc0130046, 0x25c13ac0150046, 0x25e633c0130047, 0x260b38c0150047, 0x263ea7c0130046, 0x268c0d40130047, 0x2694a2c0150046, 0x26b1b440150047, 0x26e2b640150047]

private def aw2 : Array ℕ := #[0x2706f9c0130047, 0x2731e6c0130047, 0x273867c0130047, 0x27406740150047, 0x2798b440160046, 0x27b751c0150047, 0x27e64e40160047, 0x27f0aec0130047, 0x27fbc940150046, 0x282c4d40130047, 0x28766c40160046, 0x28900740130046, 0x2894e8c0160047, 0x28c84ec0160047, 0x290a0cc0150047, 0x292a91c0160047, 0x293e8cc0130046, 0x29474f40150047, 0x295fd040150046, 0x29a74940160047, 0x29ad68c0150046, 0x29ef17c0160046, 0x29ff16c0150047, 0x2a611ac0150046, 0x2ab6de40150047, 0x2b0a8a40160047, 0x2b3f14c0150047, 0x2b47a740180046, 0x2b4ac9c0160047, 0x2b647cc0160046, 0x2b6ea5c0150047, 0x2b75dac0150047]

private def aw3 : Array ℕ := #[0x2b9c7940180047, 0x2bb5de40160046, 0x2c0b8840160047, 0x2c39ff40180046, 0x2c420dc0150047, 0x2c5b51c0180047, 0x2c725440160046, 0x2c841e40150047, 0x2c937fc0180047, 0x2ccc46c0160047, 0x2cf2a040150046, 0x2cfee6c0180047, 0x2d5b2240160047, 0x2d873840180047, 0x2d8d0540160047, 0x2d949440160047, 0x2db403c0150046, 0x2dd5b4c0180046, 0x2e6abd40160047, 0x2eb006c0160047, 0x2f0b8540180047, 0x2f23ecc0160046, 0x2f51bec0180047, 0x2f6dd5c0180046, 0x2fc6c940180046, 0x2feebf40160046, 0x30246b40180047, 0x3094c740180046, 0x30ce13c01b0046, 0x30f717c0180047, 0x312db9c01b0047, 0x31933d40180047]

private def aw4 : Array ℕ := #[0x31c9c440180047, 0x31d20740180047, 0x31df5bc01b0046, 0x3204ef401b0047, 0x324449401b0047, 0x32bc1c40180047, 0x32bd66401b0047, 0x3307d7c0180047, 0x33571ec01b0047, 0x338685c0180046, 0x33afa0401b0046, 0x34643640180046, 0x350cfdc01b0047, 0x355c2e401b0047, 0x357bdb401b0046, 0x35e029c01b0046, 0x3649bfc01b0047, 0x365480401e0046, 0x36befa401e0047, 0x36c873c01b0046, 0x373751401b0047, 0x3784b8401e0046, 0x37ae8cc01e0047, 0x37e765c01b0047, 0x37f512c01e0047, 0x3824e2c01b0047, 0x382bf9c01f0046, 0x382e33c01b0047, 0x387be5c01e0047, 0x389a0fc01f0047, 0x392705401e0047, 0x39362ac01b0047]

private def aw5 : Array ℕ := #[0x396681c01f0046, 0x39898bc01e0046, 0x398b91401b0047, 0x3991c1401f0047, 0x39daab401f0047, 0x3a1a6b401b0046, 0x3a6610401f0047, 0x3b0e76401e0047, 0x3b1468c01b0046, 0x3b16fcc01f0047, 0x3b669dc01e0047, 0x3b7cda401f0046, 0x3b89e0c01e0046, 0x3bf98a401e0046, 0x3c6f14401e0047, 0x3cfc20401e0046, 0x3d0ef3c01f0047, 0x3d6a18401f0047, 0x3d778ac01e0047, 0x3d8e8d401f0046, 0x3db26640220046, 0x3e01ffc01f0046, 0x3e2b5040220047, 0x3e3b8e401e0047, 0x3e7b85c01f0047, 0x3e8001401e0047, 0x3e8a60401e0047, 0x3f0bde40220046, 0x3f0d59c01f0046, 0x3f3b5ec0220047, 0x3f8b74c0220047, 0x3f8cf3401f0047]

private def aw6 : Array ℕ := #[0x3fb039401e0047, 0x400f4ac01e0047, 0x40248fc0220047, 0x40579bc01f0047, 0x409e60c01f0047, 0x40a919c01f0047, 0x40ae50c01e0046, 0x40e6e340220047, 0x4156c5c0220046, 0x41615940240046, 0x41c49b401e0046, 0x41d8e8c01f0047, 0x41e17b40240047, 0x423b33401f0047, 0x42cf7140240046, 0x42df9d401f0046, 0x4301c7c0240047, 0x43106c40220047, 0x4338d2c0250046, 0x4356a5c0240047, 0x437487c0220047, 0x439c92c0220046, 0x43bc90c0250047, 0x43f8e4c0240047, 0x43ff56c01f0046, 0x441b6040220046, 0x44a0da40220047, 0x44b13ac0250046, 0x44c6d240240047, 0x44e4fc40250047, 0x453c3e40250047, 0x453d62c0240046]

private def aw7 : Array ℕ := #[0x45410640220046, 0x45cd2cc0220047, 0x45e30f40250047, 0x46abc440220047, 0x46b6c9c0250047, 0x46f97f40220047, 0x47054640220047, 0x47116740240047, 0x4730b140250046, 0x477b7cc0240047, 0x47a5ebc0240046, 0x482c4b40240046, 0x4852f740220047, 0x48b9bd40240047, 0x48beecc0220047, 0x48bf3f40280046, 0x4911e4c0250047, 0x494dd140280047, 0x49637940240046, 0x497382c0220046, 0x497ef740250047, 0x49aa9840250046, 0x49f7fdc0240047, 0x4a34c0c0250046, 0x4a569740280046, 0x4a8e99c0280047, 0x4aaf8940220046, 0x4ac62ec0250047, 0x4ae3df40240047, 0x4aed07c0280047, 0x4b363e40240047, 0x4b42b940240047]

private def aw8 : Array ℕ := #[0x4b74b2c0250046, 0x4ba18ec0280047, 0x4c0d6640250047, 0x4c6e32402a0046, 0x4c86b040280047, 0x4ca45640240047, 0x4cffecc0250047, 0x4d03fc402a0047, 0x4d0a9cc0280046, 0x4d16bdc0240047, 0x4d549dc0250047, 0x4d6172c0250047, 0x4dd61bc0240046, 0x4e1a2a402a0046, 0x4e5502c02a0047, 0x4eb838c02a0047, 0x4ecd05c0250047, 0x4f135d40280047, 0x4f250040240046, 0x4f42a640250047, 0x4f75e3c02a0047, 0x4f8966c0280047, 0x4fb89dc0280046, 0x50076840250046, 0x504e2140280046, 0x50669f402a0047, 0x50eb8340280047, 0x50f139c02a0046, 0x515fbbc0250046, 0x51a85f40280046, 0x51f49ec02d0046, 0x524d9fc0280047]

private def aw9 : Array ℕ := #[0x52953cc02d0047, 0x531458402a0047, 0x53541540280047, 0x53905bc02a0047, 0x53afbc40280047, 0x53bd9f40280047, 0x53c1f6c02a0046, 0x545f0c402a0046, 0x550466402a0047, 0x55471440280047, 0x55c65fc0280047, 0x55cad2402a0046, 0x567870c02a0047, 0x569b4dc0280046, 0x578c30402a0047, 0x57ec7b402a0047, 0x57fb12402a0047, 0x580fee40280046, 0x599873402a0047, 0x5a1e30c02a0047, 0x5afde6c02a0046, 0x5c8565402a0046]

private def aAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then aw0 else aw1) else (if j < 3 then aw2 else (if j < 4 then aw3 else aw4))) else (if j < 7 then (if j < 6 then aw5 else aw6) else (if j < 8 then aw7 else (if j < 9 then aw8 else aw9)))))[i%32]?.getD 0

private def aIx (b : ℕ) : ℕ := (if b < 14727375 then (if b < 10690875 then (if b < 8608545 then (if b < 7857927 then (if b < 7540533 then (if b < 7210125 then (if b < 7153575 then (if b < 7054047 then 0 else 1) else (if b < 7174629 then 2 else 3)) else (if b < 7364115 then (if b < 7277985 then 4 else 5) else (if b < 7413705 then 6 else (if b < 7483245 then 7 else 8)))) else (if b < 7671573 then (if b < 7646925 then (if b < 7609455 then 9 else 10) else (if b < 7653825 then 11 else (if b < 7669431 then 12 else 13))) else (if b < 7727775 then (if b < 7707375 then 14 else 15) else (if b < 7779915 then 16 else (if b < 7786935 then 17 else 18))))) else (if b < 8200647 then (if b < 8018703 then (if b < 7920045 then (if b < 7871985 then 19 else 20) else (if b < 7924995 then 21 else 22)) else (if b < 8058375 then (if b < 8053155 then 23 else 24) else (if b < 8134245 then 25 else (if b < 8181675 then 26 else 27)))) else (if b < 8334165 then (if b < 8254125 then (if b < 8206275 then 28 else 29) else (if b < 8260725 then 30 else (if b < 8323965 then 31 else 32))) else (if b < 8466255 then (if b < 8399853 then 33 else 34) else (if b < 8474235 then 35 else (if b < 8571717 then 36 else 37)))))) else (if b < 9935055 then (if b < 9153837 then (if b < 8908935 then (if b < 8772225 then (if b < 8614125 then 38 else 39) else (if b < 8823375 then 40 else 41)) else (if b < 8999991 then (if b < 8931615 then 42 else 43) else (if b < 9058665 then 44 else (if b < 9126975 then 45 else 46)))) else (if b < 9708615 then (if b < 9285705 then (if b < 9199125 then 47 else 48) else (if b < 9395595 then 49 else (if b < 9458865 then 50 else 51))) else (if b < 9787869 then (if b < 9765225 then 52 else 53) else (if b < 9859575 then 54 else (if b < 9897195 then 55 else 56))))) else (if b < 10289565 then (if b < 10143441 then (if b < 10025631 then (if b < 9972963 then 57 else 58) else (if b < 10104885 then 59 else (if b < 10113675 then 60 else 61))) else (if b < 10230759 then (if b < 10193625 then 62 else 63) else (if b < 10274715 then 64 else (if b < 10281375 then 65 else 66)))) else (if b < 10481445 then (if b < 10411335 then (if b < 10379985 then 67 else 68) else (if b < 10459449 then 69 else (if b < 10470075 then 70 else 71))) else (if b < 10607025 then (if b < 10531125 then 72 else 73) else (if b < 10633245 then 74 else (if b < 10638243 then 75 else 76))))))) else (if b < 12332565 then (if b < 11432421 then (if b < 11009115 then (if b < 10820925 then (if b < 10791495 then (if b < 10758195 then 77 else 78) else (if b < 10811955 then 79 else 80)) else (if b < 10919205 then (if b < 10846017 then 81 else 82) else (if b < 10925475 then 83 else (if b < 10992735 then 84 else 85)))) else (if b < 11345565 then (if b < 11197305 then (if b < 11109483 then 86 else 87) else (if b < 11282985 then 88 else (if b < 11336787 then 89 else 90))) else (if b < 11375091 then (if b < 11348775 then 91 else 92) else (if b < 11385495 then 93 else (if b < 11392875 then 94 else 95))))) else (if b < 11782785 then (if b < 11627847 then (if b < 11546145 then (if b < 11458425 then 96 else 97) else (if b < 11593725 then 98 else (if b < 11601975 then 99 else 100))) else (if b < 11669625 then (if b < 11651409 then 101 else 102) else (if b < 11685375 then 103 else (if b < 11743515 then 104 else 105)))) else (if b < 11948625 then (if b < 11889801 then (if b < 11795355 then 106 else 107) else (if b < 11934945 then 108 else (if b < 11940885 then 109 else 110))) else (if b < 12015315 then (if b < 11980815 then 111 else 112) else (if b < 12167925 then 113 else (if b < 12238875 then 114 else 115)))))) else (if b < 13377375 then (if b < 12835935 then (if b < 12524325 then (if b < 12404475 then (if b < 12357555 then 116 else 117) else (if b < 12433239 then 118 else 119)) else (if b < 12620205 then (if b < 12565245 then 120 else 121) else (if b < 12735261 then 122 else (if b < 12793935 then 123 else 124)))) else (if b < 13073775 then (if b < 12995829 then (if b < 12891879 then 125 else 126) else (if b < 13051665 then 127 else (if b < 13060125 then 128 else 129))) else (if b < 13177125 then (if b < 13112253 then 130 else 131) else (if b < 13299825 then 132 else (if b < 13301145 then 133 else 134))))) else (if b < 14242305 then (if b < 13906935 then (if b < 13507095 then (if b < 13458555 then 135 else 136) else (if b < 13549185 then 137 else (if b < 13734105 then 138 else 139))) else (if b < 14020461 then (if b < 13988025 then 140 else 141) else (if b < 14123175 then 142 else (if b < 14231295 then 143 else 144)))) else (if b < 14596659 then (if b < 14361039 then (if b < 14351337 then 145 else 146) else (if b < 14474565 then 147 else (if b < 14553825 then 148 else 149))) else (if b < 14668875 then (if b < 14654871 then 150 else 151) else (if b < 14717835 then 152 else (if b < 14725095 then 153 else 154)))))))) else (if b < 18662085 then (if b < 16792875 then (if b < 15842385 then (if b < 15166125 then (if b < 14997675 then (if b < 14837823 then (if b < 14806935 then 155 else 156) else (if b < 14982165 then 157 else 158)) else (if b < 15083055 then (if b < 15047175 then 159 else 160) else (if b < 15085125 then 161 else (if b < 15091461 then 162 else 163)))) else (if b < 15490035 then (if b < 15308865 then (if b < 15231405 then 164 else 165) else (if b < 15481305 then 166 else (if b < 15487395 then 167 else 168))) else (if b < 15594345 then (if b < 15571575 then 169 else 170) else (if b < 15607683 then 171 else (if b < 15722025 then 172 else 173))))) else (if b < 16313913 then (if b < 16113195 then (if b < 16006095 then (if b < 15986817 then 174 else 175) else (if b < 16099425 then 176 else 177)) else (if b < 16173465 then (if b < 16136757 then 178 else 179) else (if b < 16254975 then 180 else (if b < 16297281 then 181 else 182)))) else (if b < 16528743 then (if b < 16384005 then (if b < 16379415 then 183 else 184) else (if b < 16394625 then 185 else (if b < 16527225 then 186 else 187))) else (if b < 16657875 then (if b < 16575867 then 188 else 189) else (if b < 16659405 then 190 else (if b < 16695525 then 191 else 192)))))) else (if b < 17682975 then (if b < 17240685 then (if b < 16950375 then (if b < 16866927 then (if b < 16814655 then 193 else 194) else (if b < 16939395 then 195 else 196)) else (if b < 17013645 then (if b < 16955715 then 197 else 198) else (if b < 17128215 then 199 else (if b < 17139045 then 200 else 201)))) else (if b < 17530485 then (if b < 17270253 then (if b < 17261475 then 202 else 203) else (if b < 17362125 then 204 else (if b < 17513925 then 205 else 206))) else (if b < 17580465 then (if b < 17565471 then 207 else 208) else (if b < 17621835 then 209 else (if b < 17652375 then 210 else 211))))) else (if b < 18149625 then (if b < 17853825 then (if b < 17756739 then (if b < 17723979 then 212 else 213) else (if b < 17818515 then 214 else (if b < 17825115 then 215 else 216))) else (if b < 18007275 then (if b < 17990505 then 217 else 218) else (if b < 18029385 then 219 else (if b < 18060273 then 220 else 221)))) else (if b < 18525969 then (if b < 18154521 then (if b < 18150795 then 222 else 223) else (if b < 18298035 then 224 else (if b < 18320445 then 225 else 226))) else (if b < 18605565 then (if b < 18537255 then 227 else 228) else (if b < 18617625 then 229 else (if b < 18630045 then 230 else 231))))))) else (if b < 20635875 then (if b < 19601595 then (if b < 19216197 then (if b < 18959325 then (if b < 18782127 then (if b < 18738675 then 232 else 233) else (if b < 18919725 then 234 else 235)) else (if b < 19069875 then (if b < 19064565 then 236 else 237) else (if b < 19070205 then 238 else (if b < 19154835 then 239 else 240)))) else (if b < 19390455 then (if b < 19254795 then (if b < 19238373 then 241 else 242) else (if b < 19266525 then 243 else (if b < 19311201 then 244 else 245))) else (if b < 19487325 then (if b < 19452675 then 246 else 247) else (if b < 19544679 then 248 else (if b < 19578405 then 249 else 250))))) else (if b < 20091225 then (if b < 19780299 then (if b < 19641375 then (if b < 19631997 then 251 else 252) else (if b < 19716345 then 253 else (if b < 19729125 then 254 else 255))) else (if b < 19936665 then (if b < 19826235 then 256 else 257) else (if b < 20035785 then 258 else (if b < 20060865 then 259 else 260)))) else (if b < 20271735 then (if b < 20189169 then (if b < 20185011 then 261 else 262) else (if b < 20195955 then 263 else (if b < 20208375 then 264 else 265))) else (if b < 20404335 then (if b < 20284875 then 266 else 267) else (if b < 20474025 then 268 else (if b < 20534283 then 269 else 270)))))) else (if b < 21844053 then (if b < 21051525 then (if b < 20777625 then (if b < 20729205 then (if b < 20657175 then 271 else 272) else (if b < 20747265 then 273 else 274)) else (if b < 20850075 then (if b < 20830095 then 275 else 276) else (if b < 20898423 then 277 else (if b < 20979105 then 278 else 279)))) else (if b < 21406077 then (if b < 21212685 then (if b < 21076605 then 280 else 281) else (if b < 21218535 then 282 else (if b < 21331695 then 283 else 284))) else (if b < 21575295 then (if b < 21484155 then 285 else 286) else (if b < 21648627 then 287 else (if b < 21778785 then 288 else 289))))) else (if b < 22667715 then (if b < 22117425 then (if b < 21937905 then (if b < 21905775 then 290 else 291) else (if b < 21952125 then 292 else (if b < 21956571 then 293 else 294))) else (if b < 22355025 then (if b < 22286745 then 295 else 296) else (if b < 22485375 then 297 else (if b < 22489929 then 298 else 299)))) else (if b < 23084985 then (if b < 22950081 then (if b < 22703415 then 300 else 301) else (if b < 23048685 then 302 else (if b < 23063625 then 303 else 304))) else (if b < 23623875 then (if b < 23486925 then 305 else 306) else (if b < 23852955 then 307 else (if b < 24253845 then 308 else 309)))))))))

private def aKnown := hit aAt aIx 310

private def aOK (i : ℕ) := packedCheck .paired 6 PrimeScanV2.empty (aAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah0 : RowSpan aOK 0 4 :=
  rowBlock_sound aOK 4 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah4 : RowSpan aOK 4 8 :=
  rowBlock_sound aOK 4 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah8 : RowSpan aOK 8 12 :=
  rowBlock_sound aOK 4 8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah12 : RowSpan aOK 12 16 :=
  rowBlock_sound aOK 4 12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah16 : RowSpan aOK 16 20 :=
  rowBlock_sound aOK 4 16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah20 : RowSpan aOK 20 24 :=
  rowBlock_sound aOK 4 20 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah24 : RowSpan aOK 24 28 :=
  rowBlock_sound aOK 4 24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah28 : RowSpan aOK 28 32 :=
  rowBlock_sound aOK 4 28 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah32 : RowSpan aOK 32 36 :=
  rowBlock_sound aOK 4 32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah36 : RowSpan aOK 36 40 :=
  rowBlock_sound aOK 4 36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah40 : RowSpan aOK 40 44 :=
  rowBlock_sound aOK 4 40 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah44 : RowSpan aOK 44 48 :=
  rowBlock_sound aOK 4 44 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah48 : RowSpan aOK 48 52 :=
  rowBlock_sound aOK 4 48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah52 : RowSpan aOK 52 56 :=
  rowBlock_sound aOK 4 52 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah56 : RowSpan aOK 56 60 :=
  rowBlock_sound aOK 4 56 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah60 : RowSpan aOK 60 64 :=
  rowBlock_sound aOK 4 60 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah64 : RowSpan aOK 64 68 :=
  rowBlock_sound aOK 4 64 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah68 : RowSpan aOK 68 72 :=
  rowBlock_sound aOK 4 68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah72 : RowSpan aOK 72 76 :=
  rowBlock_sound aOK 4 72 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah76 : RowSpan aOK 76 80 :=
  rowBlock_sound aOK 4 76 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah80 : RowSpan aOK 80 84 :=
  rowBlock_sound aOK 4 80 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah84 : RowSpan aOK 84 88 :=
  rowBlock_sound aOK 4 84 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah88 : RowSpan aOK 88 92 :=
  rowBlock_sound aOK 4 88 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah92 : RowSpan aOK 92 96 :=
  rowBlock_sound aOK 4 92 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah96 : RowSpan aOK 96 100 :=
  rowBlock_sound aOK 4 96 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah100 : RowSpan aOK 100 104 :=
  rowBlock_sound aOK 4 100 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah104 : RowSpan aOK 104 108 :=
  rowBlock_sound aOK 4 104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah108 : RowSpan aOK 108 112 :=
  rowBlock_sound aOK 4 108 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah112 : RowSpan aOK 112 116 :=
  rowBlock_sound aOK 4 112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah116 : RowSpan aOK 116 120 :=
  rowBlock_sound aOK 4 116 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah120 : RowSpan aOK 120 124 :=
  rowBlock_sound aOK 4 120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah124 : RowSpan aOK 124 128 :=
  rowBlock_sound aOK 4 124 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah128 : RowSpan aOK 128 132 :=
  rowBlock_sound aOK 4 128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah132 : RowSpan aOK 132 136 :=
  rowBlock_sound aOK 4 132 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah136 : RowSpan aOK 136 140 :=
  rowBlock_sound aOK 4 136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah140 : RowSpan aOK 140 144 :=
  rowBlock_sound aOK 4 140 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah144 : RowSpan aOK 144 148 :=
  rowBlock_sound aOK 4 144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah148 : RowSpan aOK 148 152 :=
  rowBlock_sound aOK 4 148 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah152 : RowSpan aOK 152 156 :=
  rowBlock_sound aOK 4 152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah156 : RowSpan aOK 156 160 :=
  rowBlock_sound aOK 4 156 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah160 : RowSpan aOK 160 164 :=
  rowBlock_sound aOK 4 160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah164 : RowSpan aOK 164 168 :=
  rowBlock_sound aOK 4 164 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah168 : RowSpan aOK 168 172 :=
  rowBlock_sound aOK 4 168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah172 : RowSpan aOK 172 176 :=
  rowBlock_sound aOK 4 172 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah176 : RowSpan aOK 176 180 :=
  rowBlock_sound aOK 4 176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah180 : RowSpan aOK 180 184 :=
  rowBlock_sound aOK 4 180 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah184 : RowSpan aOK 184 188 :=
  rowBlock_sound aOK 4 184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah188 : RowSpan aOK 188 192 :=
  rowBlock_sound aOK 4 188 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah192 : RowSpan aOK 192 196 :=
  rowBlock_sound aOK 4 192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah196 : RowSpan aOK 196 200 :=
  rowBlock_sound aOK 4 196 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah200 : RowSpan aOK 200 204 :=
  rowBlock_sound aOK 4 200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah204 : RowSpan aOK 204 208 :=
  rowBlock_sound aOK 4 204 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah208 : RowSpan aOK 208 212 :=
  rowBlock_sound aOK 4 208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah212 : RowSpan aOK 212 216 :=
  rowBlock_sound aOK 4 212 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah216 : RowSpan aOK 216 220 :=
  rowBlock_sound aOK 4 216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah220 : RowSpan aOK 220 224 :=
  rowBlock_sound aOK 4 220 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah224 : RowSpan aOK 224 228 :=
  rowBlock_sound aOK 4 224 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah228 : RowSpan aOK 228 232 :=
  rowBlock_sound aOK 4 228 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah232 : RowSpan aOK 232 236 :=
  rowBlock_sound aOK 4 232 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah236 : RowSpan aOK 236 240 :=
  rowBlock_sound aOK 4 236 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah240 : RowSpan aOK 240 244 :=
  rowBlock_sound aOK 4 240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah244 : RowSpan aOK 244 248 :=
  rowBlock_sound aOK 4 244 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah248 : RowSpan aOK 248 252 :=
  rowBlock_sound aOK 4 248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah252 : RowSpan aOK 252 256 :=
  rowBlock_sound aOK 4 252 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah256 : RowSpan aOK 256 260 :=
  rowBlock_sound aOK 4 256 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah260 : RowSpan aOK 260 264 :=
  rowBlock_sound aOK 4 260 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah264 : RowSpan aOK 264 268 :=
  rowBlock_sound aOK 4 264 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah268 : RowSpan aOK 268 272 :=
  rowBlock_sound aOK 4 268 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah272 : RowSpan aOK 272 276 :=
  rowBlock_sound aOK 4 272 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah276 : RowSpan aOK 276 280 :=
  rowBlock_sound aOK 4 276 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah280 : RowSpan aOK 280 284 :=
  rowBlock_sound aOK 4 280 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah284 : RowSpan aOK 284 288 :=
  rowBlock_sound aOK 4 284 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah288 : RowSpan aOK 288 292 :=
  rowBlock_sound aOK 4 288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah292 : RowSpan aOK 292 296 :=
  rowBlock_sound aOK 4 292 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah296 : RowSpan aOK 296 300 :=
  rowBlock_sound aOK 4 296 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah300 : RowSpan aOK 300 304 :=
  rowBlock_sound aOK 4 300 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah304 : RowSpan aOK 304 308 :=
  rowBlock_sound aOK 4 304 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ah308 : RowSpan aOK 308 310 :=
  rowBlock_sound aOK 2 308 (by decide +kernel)

private theorem aAll : RowSpan aOK 0 310 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah0 ah4) (RowSpan.join ah8 ah12)) (RowSpan.join (RowSpan.join ah16 ah20) (RowSpan.join ah24 (RowSpan.join ah28 ah32)))) (RowSpan.join (RowSpan.join (RowSpan.join ah36 ah40) (RowSpan.join ah44 (RowSpan.join ah48 ah52))) (RowSpan.join (RowSpan.join ah56 ah60) (RowSpan.join ah64 (RowSpan.join ah68 ah72))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah76 ah80) (RowSpan.join ah84 (RowSpan.join ah88 ah92))) (RowSpan.join (RowSpan.join ah96 ah100) (RowSpan.join ah104 (RowSpan.join ah108 ah112)))) (RowSpan.join (RowSpan.join (RowSpan.join ah116 ah120) (RowSpan.join ah124 (RowSpan.join ah128 ah132))) (RowSpan.join (RowSpan.join ah136 ah140) (RowSpan.join ah144 (RowSpan.join ah148 ah152)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah156 ah160) (RowSpan.join ah164 ah168)) (RowSpan.join (RowSpan.join ah172 ah176) (RowSpan.join ah180 (RowSpan.join ah184 ah188)))) (RowSpan.join (RowSpan.join (RowSpan.join ah192 ah196) (RowSpan.join ah200 (RowSpan.join ah204 ah208))) (RowSpan.join (RowSpan.join ah212 ah216) (RowSpan.join ah220 (RowSpan.join ah224 ah228))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join ah232 ah236) (RowSpan.join ah240 (RowSpan.join ah244 ah248))) (RowSpan.join (RowSpan.join ah252 ah256) (RowSpan.join ah260 (RowSpan.join ah264 ah268)))) (RowSpan.join (RowSpan.join (RowSpan.join ah272 ah276) (RowSpan.join ah280 (RowSpan.join ah284 ah288))) (RowSpan.join (RowSpan.join ah292 ah296) (RowSpan.join ah300 (RowSpan.join ah304 ah308)))))))

private theorem aSound : ∀ d t l b, aKnown d t l b = true → subtree .paired 6 PrimeScanV2.empty d t l b=true :=
  hit_sound _ _ aAt aIx 310 aAll

private def rw0 : Array ℕ := #[0xe97b400e8067, 0xe9bbc00e8108, 0xebbcc00e8087, 0xed1ec00e8109, 0xed8ac00e8088, 0xef69400e80c7, 0xf0e4c00e8087, 0xf19a400e8088, 0xf2cc400e8088, 0xf515400e8088, 0xf59c400e80c9, 0xf5a9c00e80c9, 0xf632400e8109, 0xf7fbc00e8088, 0xf834c00e80c8, 0xf945c00e8066, 0xf9a7400e8087, 0xfd28400e8108, 0xfd76400e80c8, 0xfdc8c00e8068, 0xfe27400e80c9, 0xfe3c400e80c8, 0x1003ec00e8088, 0x101bd400e8088, 0x10256400e8087, 0x1026cc00e810a, 0x1043ac00e8087, 0x10638c00e8088, 0x1089cc00e8087, 0x10904400e8109, 0x10ab4400e8088, 0x10af7c00e80ca]

private def rw1 : Array ℕ := #[0x10b93c00e8108, 0x10d0f400e8109, 0x10e06c00e8088, 0x10f2fc00e8088, 0x10f5cc00e8088, 0x113eec00e8067, 0x11457c00e8088, 0x115f4400e8088, 0x11699400e8066, 0x118a6400e8087, 0x11af0c00e80c7, 0x11c0dc00e80c9, 0x11d5dc00e8087]

private def rAt (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 1 then rw0 else rw1))[i%32]?.getD 0

private def rIx (b : ℕ) : ℕ := (if b < 262395 then (if b < 251559 then (if b < 245157 then (if b < 241395 then (if b < 239343 then 0 else 1) else (if b < 242811 then 2 else (if b < 243243 then 3 else 4))) else (if b < 248625 then (if b < 246675 then 5 else (if b < 247401 then 6 else 7)) else (if b < 250965 then 8 else (if b < 251505 then 9 else 10)))) else (if b < 255645 then (if b < 253935 then (if b < 252105 then 11 else 12) else (if b < 254163 then 13 else (if b < 255255 then 14 else 15))) else (if b < 259875 then (if b < 259233 then 16 else (if b < 259545 then 17 else 18)) else (if b < 260253 then 19 else (if b < 260337 then 20 else 21))))) else (if b < 275517 then (if b < 268515 then (if b < 264537 then (if b < 263925 then 22 else 23) else (if b < 264627 then 24 else (if b < 266475 then 25 else 26))) else (if b < 273105 then (if b < 270963 then 27 else (if b < 271377 then 28 else 29)) else (if b < 273375 then 30 else (if b < 273999 then 31 else 32)))) else (if b < 284625 then (if b < 277875 then (if b < 276507 then 33 else (if b < 277695 then 34 else 35)) else (if b < 282555 then 36 else (if b < 282975 then 37 else 38))) else (if b < 289731 then (if b < 285285 then 39 else (if b < 287385 then 40 else 41)) else (if b < 290871 then 42 else (if b < 292215 then 43 else 44))))))

private def rKnown := hit rAt rIx 45

private def rOK (i : ℕ) := packedCheck .paired 6 aKnown (rAt i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh0 : RowSpan rOK 0 2 :=
  rowBlock_sound rOK 2 0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh2 : RowSpan rOK 2 4 :=
  rowBlock_sound rOK 2 2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh4 : RowSpan rOK 4 6 :=
  rowBlock_sound rOK 2 4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh6 : RowSpan rOK 6 8 :=
  rowBlock_sound rOK 2 6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh8 : RowSpan rOK 8 10 :=
  rowBlock_sound rOK 2 8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh10 : RowSpan rOK 10 12 :=
  rowBlock_sound rOK 2 10 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh12 : RowSpan rOK 12 14 :=
  rowBlock_sound rOK 2 12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh14 : RowSpan rOK 14 16 :=
  rowBlock_sound rOK 2 14 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh16 : RowSpan rOK 16 18 :=
  rowBlock_sound rOK 2 16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh18 : RowSpan rOK 18 20 :=
  rowBlock_sound rOK 2 18 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh20 : RowSpan rOK 20 22 :=
  rowBlock_sound rOK 2 20 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh22 : RowSpan rOK 22 24 :=
  rowBlock_sound rOK 2 22 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh24 : RowSpan rOK 24 26 :=
  rowBlock_sound rOK 2 24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh26 : RowSpan rOK 26 28 :=
  rowBlock_sound rOK 2 26 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh28 : RowSpan rOK 28 30 :=
  rowBlock_sound rOK 2 28 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh30 : RowSpan rOK 30 32 :=
  rowBlock_sound rOK 2 30 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh32 : RowSpan rOK 32 34 :=
  rowBlock_sound rOK 2 32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh34 : RowSpan rOK 34 36 :=
  rowBlock_sound rOK 2 34 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh36 : RowSpan rOK 36 38 :=
  rowBlock_sound rOK 2 36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh38 : RowSpan rOK 38 40 :=
  rowBlock_sound rOK 2 38 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh40 : RowSpan rOK 40 42 :=
  rowBlock_sound rOK 2 40 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh42 : RowSpan rOK 42 44 :=
  rowBlock_sound rOK 2 42 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rh44 : RowSpan rOK 44 45 :=
  rowBlock_sound rOK 1 44 (by decide +kernel)

private theorem rAll : RowSpan rOK 0 45 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join rh0 rh2) (RowSpan.join rh4 (RowSpan.join rh6 rh8))) (RowSpan.join (RowSpan.join rh10 (RowSpan.join rh12 rh14)) (RowSpan.join rh16 (RowSpan.join rh18 rh20)))) (RowSpan.join (RowSpan.join (RowSpan.join rh22 (RowSpan.join rh24 rh26)) (RowSpan.join rh28 (RowSpan.join rh30 rh32))) (RowSpan.join (RowSpan.join rh34 (RowSpan.join rh36 rh38)) (RowSpan.join rh40 (RowSpan.join rh42 rh44)))))

private theorem rSound : ∀ d t l b, rKnown d t l b = true → subtree .paired 6 PrimeScanV2.empty d t l b=true :=
  hit_sound _ _ rAt rIx 45 (fun k h₀ h₁ => PrimeScanV2.expand _ _ _ aKnown aSound _ _ _ _ (rAll k h₀ h₁))

private def root (d t b : ℕ) := rKnown d t 29 b

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covered : sweep 239085 292383 root primes 12 384 1=true := by decide +kernel

def finish := lower_bound 239085 292383 root (fun d t b => rSound d t 29 b) covered

end A340230.PairedLeafV2

private theorem result2 : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro q m hm cases div lo hi good
  apply A340230.PairedLeafV2.finish m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.main result0 result1 result2
