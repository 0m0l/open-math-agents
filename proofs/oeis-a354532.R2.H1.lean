import OMAReductions.R_oeis_a354532_R2

/-!
## A354532. A local obstruction for three offsets

Suppose N = 2ⁿ + b has no prime factor exceeding 47, with n ≥ 62.
Write N = q d² by isolating the odd exponents. Since N is 5 modulo 8,
so is q. Modulo 60 in the exponent, most candidate primes are excluded
by periodicity. Requiring q N to be square at the primes dividing 2⁶⁰−1
leaves just 17 pairs of residue and q across the three offsets.

Fix one surviving pair. For each small prime p we bound its exponent in N.
If p^(c+1) divides N, the possible exponents n satisfy a further periodic
condition. In every surviving residue class, q N fails to be square at a
specified auxiliary modulus. Multiplying the certified prime power bounds
gives N < 2⁶², a contradiction.

The local computations below use integer arithmetic only. In particular
the proof does not assume any S-unit height bound or imported tables.
-/

namespace OffsetSieve
open OMA.S_oeis_a354532

def primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47]

/-- Does any exponent in the given residue class permit the divisor p? -/
def possible (b r p : ℕ) : Bool :=
  (List.range (p-1)).any fun t => (2^(r+60*t) + b) % p == 0

def choices : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let l := choices ps
    l ++ l.map (p * ·)

/-- A finite nonresidue witness. The modulus need not be prime. -/
def obstructs (m z : ℕ) : Bool :=
  (0 < m) && (List.range m).all (fun u => z % m != (u*u) % m)

def screen (b r q : ℕ) : Bool :=
  [3,5,7,11,13,31,41,61,151,331,1321].any fun m =>
    2^60 % m == 1 % m && obstructs m ((2^r+b)*q)

/-- The four fields specify p, the exponent cap, an auxiliary modulus,
and a period in the progression r + 60 t. A modulus of one is sufficient
when p^(cap+1) never divides N in the progression. -/
structure Bound where
  p : ℕ
  cap : ℕ
  m : ℕ
  period : ℕ

structure Row where
  r : ℕ
  q : ℕ
  bounds : List Bound

def first (b : ℕ) (rows : List Row) : Bool :=
  (List.range 60).all fun r =>
    (choices (primes.filter (possible b r))).all fun q =>
      q % 8 != 5 || screen b r q || rows.any (fun w => w.r == r && w.q == q)

def test (b r q : ℕ) (v : Bound) : Bool :=
  let f := v.p^(v.cap+1)
  (0 < v.period) &&
    2^(60*v.period) % f == 1 % f &&
    2^(60*v.period) % v.m == 1 % v.m &&
    (List.range v.period).all fun t =>
      let z := 2^(r+60*t) + b
      z % f != 0 || obstructs v.m (z*q)

def check (b : ℕ) (w : Row) : Bool :=
  w.bounds.map Bound.p == primes &&
    w.bounds.all (test b w.r w.q) &&
    (w.bounds.map fun v => v.p^v.cap).prod < 2^62

theorem prime_data :
    primes.Nodup ∧ (∀ i : Fin 48, i.val.Prime → i.val ≠ 2 → i.val ∈ primes) ∧
    primes.all (fun p => 2^(60*(p-1)) % p == 1 % p) = true := by
  decide +kernel

/-- Only the residue t modulo d of the progression index is needed when
2^(60 d) is one modulo m. -/
theorem sample (n b d m : ℕ) (h : 2^(60*d) % m = 1 % m) :
    2^n + b ≡ 2^(n%60 + 60*((n/60)%d)) + b [MOD m] := by
  have hpow := Nat.ModEq.pow (n/60/d) (show 2^(60*d) ≡ 1 [MOD m] from h)
  rw [one_pow] at hpow
  have hsum : n%60 + 60*((n/60)%d) + 60*d*(n/60/d) = n := by
    rw [add_assoc, mul_assoc, ← mul_add, Nat.mod_add_div, Nat.mod_add_div]
  simpa only [← pow_mul, ← pow_add, mul_one, hsum] using
    (hpow.mul_left (2^(n%60 + 60*((n/60)%d)))).add_right b

theorem included {n b p : ℕ}
    (h8 : (2^n+b) % 8 = 5) (hs : Smooth 47 (2^n+b))
    (h : p ∈ (2^n+b).primeFactors) :
    p ∈ primes.filter (possible b (n%60)) := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
  have hne : p ≠ 2 := by
    intro he
    subst p
    omega
  have ple : p ≤ 47 := hs p hp hd
  have hm : p ∈ primes := prime_data.2.1 ⟨p, by omega⟩ hp hne
  have hper := List.all_eq_true.mp prime_data.2.2 _ hm
  have he := sample n b (p-1) p (eq_of_beq hper)
  refine List.mem_filter.mpr ⟨hm, List.any_eq_true.mpr ⟨(n/60)%(p-1), ?_, beq_iff_eq.mpr ?_⟩⟩
  · exact List.mem_range.mpr (Nat.mod_lt (n/60) (show 0 < p-1 by have := hp.two_le; omega))
  · exact Eq.trans he.symm (Nat.mod_eq_zero_of_dvd hd)

theorem product_eq (m : ℕ) (hm : m ≠ 0) (l : List ℕ)
    (hnd : l.Nodup) (hs : ∀ p ∈ m.primeFactors, p ∈ l) :
    m = (l.map fun p => p ^ m.factorization p).prod := by
  have sub : m.factorization.support ⊆ l.toFinset := by
    rw [Nat.support_factorization]
    exact fun p hp => List.mem_toFinset.mpr (hs p hp)
  exact (Nat.prod_factorization_pow_eq_self hm).symm.trans <|
    (Finsupp.prod_of_support_subset _ sub (fun p k => p^k) (by simp)).trans
      (List.prod_toFinset _ hnd)

/-- Split off the square in a list product of prime powers. -/
theorem split_product (l : List ℕ) (a : ℕ → ℕ) :
    ∃ q ∈ choices l, ∃ d : ℕ, (l.map fun p => p ^ a p).prod = q * d^2 := by
  induction l with
  | nil => exact ⟨1, by simp [choices], 1, by simp⟩
  | cons p ps ih =>
    obtain ⟨q, hq, d, hd⟩ := ih
    rw [choices, List.map_cons, List.prod_cons, hd]
    by_cases h : a p % 2 = 0
    · refine ⟨q, List.mem_append_left _ hq, p^(a p/2) * d, ?_⟩
      have hh : p^(a p) = (p^(a p/2))^2 := by rw [← pow_mul]; congr 1; omega
      rw [hh]
      ring
    · refine ⟨p*q, List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩), p^(a p/2)*d, ?_⟩
      have hh : p^(a p) = (p^(a p/2))^2 * p := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        omega
      rw [hh]
      ring

theorem residue {q d : ℕ} (h : (q*d^2) % 8 = 5) : q % 8 = 5 := by
  have table : ∀ u v : Fin 8, (u.val * v.val^2) % 8 = 5 → u.val = 5 := by
    decide +kernel
  apply table ⟨q%8, Nat.mod_lt _ (by decide)⟩ ⟨d%8, Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.mod_mul_mod, ← Nat.pow_mod, Nat.mod_mod] using
    (show (q%8 * (d%8)^2) % 8 = 5 by
      rw [Nat.mod_mul_mod, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      exact h)

theorem square_ok {m z N q d : ℕ} (hm : N ≡ z [MOD m]) (hsq : N = q*d^2) :
    obstructs m (z*q) ≠ true := by
  intro h
  simp only [obstructs, Bool.and_eq_true] at h
  obtain ⟨hp, ha⟩ := h
  have ht := List.all_eq_true.mp ha ((q*d)%m)
    (List.mem_range.mpr (Nat.mod_lt _ (of_decide_eq_true hp)))
  apply (bne_iff_ne.mp ht)
  calc
    (z*q) % m = (N*q)%m := hm.symm.mul_right q
    _ = ((q*d)*(q*d))%m := by rw [hsq]; ring_nf
    _ = _ := Nat.mul_mod _ _ _

theorem screen_ok {b n q d : ℕ} (hsq : 2^n+b = q*d^2) :
    screen b (n%60) q ≠ true := by
  intro h
  obtain ⟨m, _, ht⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at ht
  obtain ⟨hm, obs⟩ := ht
  have hs := sample n b 1 m (eq_of_beq hm)
  simp only [Nat.mod_one, mul_zero, add_zero] at hs
  exact square_ok hs hsq obs

theorem cap_ok {n b q d : ℕ} {v : Bound}
    (hsq : 2^n+b = q*d^2) (hv : test b (n%60) q v = true) :
    (2^n+b).factorization v.p ≤ v.cap := by
  by_contra! h
  have hd : v.p^(v.cap+1) ∣ 2^n+b :=
    (Nat.pow_dvd_pow _ h).trans (Nat.ordProj_dvd _ _)
  simp only [test, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hpos, hf⟩, hm⟩, ha⟩ := hv
  have ht := List.all_eq_true.mp ha ((n/60)%v.period)
    (List.mem_range.mpr (Nat.mod_lt _ hpos))
  simp only [Bool.or_eq_true] at ht
  rcases ht with hbad | hbad
  · have hs := sample n b v.period (v.p^(v.cap+1)) hf
    apply (bne_iff_ne.mp hbad)
    exact Eq.trans hs.symm (Nat.mod_eq_zero_of_dvd hd)
  · exact square_ok (sample n b v.period v.m hm) hsq hbad

theorem row_ok {n b d : ℕ} {w : Row} (hr : w.r = n%60)
    (hsq : 2^n+b = w.q*d^2)
    (hs : ∀ p ∈ (2^n+b).primeFactors, p ∈ primes)
    (hk : check b w = true) : 2^n+b < 2^62 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
  obtain ⟨⟨he, ha⟩, small⟩ := hk
  rw [hr] at ha
  have hprod := product_eq (2^n+b) (by positivity) primes prime_data.1 hs
  rw [← he, List.map_map] at hprod
  refine lt_of_le_of_lt (hprod.le.trans (List.prod_le_prod' ?_)) small
  intro v hv
  have hm : v.p ∈ primes := he ▸ List.mem_map.mpr ⟨v,hv,rfl⟩
  have hp : 0 < v.p := by simp [primes] at hm; omega
  exact Nat.pow_le_pow_right hp (cap_ok hsq (List.all_eq_true.mp ha v hv))

theorem conclude (n b : ℕ) (rows : List Row)
    (h8 : b % 8 = 5)
    (hc : first b rows = true ∧ rows.all (check b) = true)
    (h : Smooth 47 (2^n+b)) : n < 62 := by
  by_contra! hn
  have hv : (2^n+b) % 8 = 5 := by
    have hdiv : 8 ∣ 2^n := Nat.pow_dvd_pow 2 (show 3 ≤ n by omega)
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, h8]
  have hs := fun p hp => included (n := n) (b := b) (p := p) hv h hp
  have hprod := product_eq (2^n+b) (by positivity) _ (prime_data.1.filter _) hs
  obtain ⟨q,hq,d,hd⟩ := split_product (primes.filter (possible b (n%60))) (2^n+b).factorization
  have hsq : 2^n+b = q*d^2 := hprod.trans hd
  have hq8 := residue (hsq ▸ hv : (q*d^2) % 8 = 5)
  have hcand := List.all_eq_true.mp hc.1 (n%60)
    (List.mem_range.mpr (Nat.mod_lt n (by decide)))
  have ht := List.all_eq_true.mp hcand q hq
  simp only [Bool.or_eq_true] at ht
  rcases ht with fail | hit
  · rcases fail with fail | fail
    · exact bne_iff_ne.mp fail hq8
    · exact screen_ok hsq fail
  obtain ⟨w, hw, he⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true] at he
  obtain ⟨hr, hq'⟩ := he
  rw [← eq_of_beq hq'] at hsq
  have hlt := row_ok (eq_of_beq hr) hsq (fun p hp => (List.mem_filter.mp (hs p hp)).1)
    (List.all_eq_true.mp hc.2 _ hw)
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans
    (Nat.le_add_right _ b))) hlt
def rows21 : List Row :=
  [⟨3, 29,
      [⟨3,0,1,1⟩, ⟨5,0,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,0,1,1⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,67,11⟩,
        ⟨29,1,59,203⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,211,7⟩, ⟨47,0,1,23⟩]⟩,
   ⟨4, 37,
      [⟨3,0,1,1⟩, ⟨5,0,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,0,1,1⟩, ⟨17,0,1,2⟩, ⟨19,0,109,3⟩, ⟨23,0,683,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,1,593,111⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,1,23⟩]⟩,
   ⟨6, 85,
      [⟨3,0,1,1⟩, ⟨5,1,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,0,1,1⟩, ⟨17,1,103,34⟩, ⟨19,0,1,3⟩, ⟨23,0,89,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,1,23⟩]⟩,
   ⟨9, 533,
      [⟨3,0,1,1⟩, ⟨5,0,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,1,79,13⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,67,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,1,83,41⟩,
        ⟨43,0,29,7⟩, ⟨47,0,1,23⟩]⟩,
   ⟨10, 1045,
      [⟨3,0,1,1⟩, ⟨5,1,1,1⟩, ⟨7,0,1,1⟩, ⟨11,1,67,11⟩,
        ⟨13,0,1,1⟩, ⟨17,0,241,2⟩, ⟨19,1,457,57⟩, ⟨23,0,397,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,1,23⟩]⟩,
   ⟨58, 85,
      [⟨3,0,1,1⟩, ⟨5,1,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,0,1,1⟩, ⟨17,1,103,34⟩, ⟨19,0,109,3⟩, ⟨23,0,67,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,1,23⟩]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cert21 : first 21 rows21 = true ∧ rows21.all (check 21) = true := by
  decide +kernel

def rows29 : List Row :=
  [⟨3, 37,
      [⟨3,0,1,1⟩, ⟨5,0,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,0,1,1⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,1,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,1,149,111⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,139,23⟩]⟩,
   ⟨4, 5,
      [⟨3,2,19,3⟩, ⟨5,1,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,0,1,1⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,1,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,277,23⟩]⟩,
   ⟨6, 93,
      [⟨3,1,1,1⟩, ⟨5,0,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,0,1,1⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,1,11⟩,
        ⟨29,0,1,7⟩, ⟨31,1,311,31⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,139,23⟩]⟩,
   ⟨8, 285,
      [⟨3,1,1,1⟩, ⟨5,1,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,0,1,1⟩, ⟨17,0,1,2⟩, ⟨19,1,191,57⟩, ⟨23,0,1,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,277,23⟩]⟩,
   ⟨10, 13,
      [⟨3,4,2593,27⟩, ⟨5,0,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,1,157,13⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,1,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,277,23⟩]⟩,
   ⟨12, 165,
      [⟨3,1,1,1⟩, ⟨5,3,2251,25⟩, ⟨7,0,1,1⟩, ⟨11,1,67,11⟩,
        ⟨13,0,1,1⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,1,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,139,23⟩]⟩,
   ⟨16, 7285,
      [⟨3,3,271,9⟩, ⟨5,1,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,0,1,1⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,1,11⟩,
        ⟨29,0,1,7⟩, ⟨31,1,311,31⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,1,283,1081⟩]⟩,
   ⟨58, 13,
      [⟨3,2,631,3⟩, ⟨5,0,1,1⟩, ⟨7,0,1,1⟩, ⟨11,0,1,1⟩,
        ⟨13,1,157,13⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,1,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,277,23⟩]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cert29 : first 29 rows29 = true ∧ rows29.all (check 29) = true := by
  decide +kernel

def rows45 : List Row :=
  [⟨5, 77,
      [⟨3,0,1,1⟩, ⟨5,0,1,1⟩, ⟨7,1,29,7⟩, ⟨11,1,67,11⟩,
        ⟨13,0,1,1⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,683,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,139,23⟩]⟩,
   ⟨8, 301,
      [⟨3,0,1,1⟩, ⟨5,0,1,1⟩, ⟨7,1,71,7⟩, ⟨11,0,1,1⟩,
        ⟨13,0,1,1⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,0,67,11⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,1,3613,301⟩, ⟨47,0,139,23⟩]⟩,
   ⟨11, 2093,
      [⟨3,0,1,1⟩, ⟨5,0,1,1⟩, ⟨7,1,29,7⟩, ⟨11,0,1,1⟩,
        ⟨13,1,53,13⟩, ⟨17,0,1,2⟩, ⟨19,0,1,3⟩, ⟨23,1,277,253⟩,
        ⟨29,0,1,7⟩, ⟨31,0,1,1⟩, ⟨37,0,1,3⟩, ⟨41,0,1,1⟩,
        ⟨43,0,1,7⟩, ⟨47,0,277,23⟩]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cert45 : first 45 rows45 = true ∧ rows45.all (check 45) = true := by
  decide +kernel

end OffsetSieve

open OffsetSieve in
theorem OMA.solution : OMA.R_oeis_a354532_R2.H1 := by
  intro n b hb hs
  rcases hb with rfl | rfl | rfl
  · exact conclude n 21 rows21 (by decide) cert21 hs
  · exact conclude n 29 rows29 (by decide) cert29 hs
  · exact conclude n 45 rows45 (by decide) cert45 hs
