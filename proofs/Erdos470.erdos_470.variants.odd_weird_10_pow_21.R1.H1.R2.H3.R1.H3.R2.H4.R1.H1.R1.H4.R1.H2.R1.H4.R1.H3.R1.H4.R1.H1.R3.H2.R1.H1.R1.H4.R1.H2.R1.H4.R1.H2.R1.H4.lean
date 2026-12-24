import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-!
# Four large prime factors after 3² · 5² · 11² · 67

For both branches we prove a uniform assertion for the least remaining
prime P ≥ 2203. The size bound forces the remaining exponents to be one
and gives P ≤ 5000. Write B = 1824075, m = pqr, and n = BPm.

An interval of subset sums of the divisors of B grows on adjoining
successive primes. Deficiency of n/r bounds the excess σ(n) − 2n
from above. Only the values 2 and 22 escape the subset sums. In either
case none of the four large primes can be −1 modulo three, so reducing
the excess modulo three rules out 22.

For excess two, 4σ(BP) divides 1 + BPm. The three even successors of
p, q, r account for the factor four after division by two. The kernel
checks the inverse and the short progression of possible m for each
P ≡ 1 mod 6 in range. Since P < p < q < r and p ≤ 6600, gcd(m,P!) = 1
and gcd(m,6600!) > 1. These tests and the size and mod-three restrictions
eliminate every candidate.

Reference: W. Fang, arXiv:2207.12906, Theorem 1.1 and Proposition 3.1.
-/

namespace LargeTail

open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L16-L17 (via LTS Wiki)
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L34-L34 (via LTS Wiki)
def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L36-L38 (via LTS Wiki)
def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L40-L63 (via LTS Wiki)
lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L65-L67 (via LTS Wiki)
def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := (1 <<< (b + 1 - a)) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L69-L79 (via LTS Wiki)
lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb


lemma extend {m q L U : ℕ} (hm : 0 < m) (hq : q.Prime) (hc : q.Coprime m)
    (hL : 0 < L) (hw : (q+1)*L ≤ U) (h : Covered m.divisors L U) :
    Covered (m*q).divisors L (U*q) := by
  intro x hl hu
  have pos := hq.pos
  have sub := Nat.divisors_subset_of_dvd (Nat.mul_pos hm pos).ne' (dvd_mul_right m q)
  by_cases small : x ≤ U
  · obtain ⟨s, hs, he⟩ := h x hl small
    exact ⟨s, hs.trans sub, he⟩
  let a := (x-L) % q + L
  let b := (x-L) / q
  have high : q+L ≤ U := by
    rw [add_mul, one_mul] at hw
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hL) _).trans hw
  obtain ⟨s, hs, se⟩ := h a (Nat.le_add_left ..)
    (by dsimp [a]; have := Nat.mod_lt (x-L) pos; omega)
  have low : L ≤ b := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_comm]
    rw [add_mul, one_mul] at hw
    omega
  have up : b ≤ U := by
    apply (Nat.div_le_iff_le_mul pos).mpr
    omega
  obtain ⟨t, ht, te⟩ := h b low up
  have disj : Disjoint s (t.image (q*·)) := by
    rw [disjoint_left]
    intro d hd hmem
    obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
    exact hq.coprime_iff_not_dvd.mp hc ((dvd_mul_right q i).trans (Nat.mem_divisors.mp (hs hd)).1)
  refine ⟨s ∪ t.image (q*·), union_subset (hs.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    rw [Nat.mem_divisors, mul_comm q]
    exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ht hi)).1 q, (Nat.mul_pos hm pos).ne'⟩
  · rw [sum_union disj, sum_image (mul_right_injective₀ pos.ne').injOn, se,
      ← mul_sum, te]
    dsimp [a,b]
    have := Nat.mod_add_div (x-L) q
    omega

lemma prime_divisor_sum {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma omit_excess {n d E : ℕ} (hn : 0 < n) (hd : d ∣ n) (hl : E < n)
    (hx : E + 2*n = sigma 1 n) (hs : ∃ s ⊆ d.divisors, ∑ i ∈ s, i = E) :
    n.Pseudoperfect := by
  obtain ⟨s, hsub, hsum⟩ := hs
  have h : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (fun j _ => Nat.zero_le j) hi
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hsub hi)).1.trans hd,
      hle.trans_lt (hsum ▸ hl)⟩
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have htotal := sum_sdiff (f := fun i : ℕ => i) h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hx
  omega

/-- Only small divisors are needed to start the interval. -/
def seed : List ℕ :=
  [1,3,5,9,11,15,25,33,45,55,67,75,99,121,165,201,225,275,335,363,495,
   603,605,737,825,1005,1089,1675,1815,2211,2475,3015,3025,3685,5025,
   5445,6633,8107,9075,11055,15075,18425,24321]

lemma seed_mem : seed.toFinset ⊆ Nat.divisors 1824075 := by
  have h : ∀ d ∈ seed, d ∣ 1824075 := by decide +kernel
  intro d hd
  exact Nat.mem_divisors.mpr ⟨h d (List.mem_toFinset.mp hd), by decide⟩

lemma seed_cover : Covered (Nat.divisors 1824075) 23 120000 := by
  have c := cover_of_bitIntervalOk (ds := seed) (a := 23) (b := 120000)
    (by decide +kernel) (by decide +kernel)
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans seed_mem, he⟩

lemma seed_low {x : ℕ} (hx : 0 < x) (hl : x < 23) (hev : 2 ∣ x) (h₂ : x ≠ 2) (h₂₂ : x ≠ 22) :
    ∃ t ⊆ Nat.divisors 1824075, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 23, 0 < i.val → 2 ∣ i.val → i.val ≠ 2 → i.val ≠ 22 →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x, hl⟩ hx hev h₂ h₂₂)
  exact ⟨t, ht.trans seed_mem, he⟩

lemma base_sigma : sigma 1 1824075 = 3644732 := by
  rw [show (1824075 : ℕ) = 3^2 * 5^2 * 11^2 * 67 by decide]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2 * 5^2 * 11^2) 67),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2 * 5^2) (11^2)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (5^2)),
      sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_five,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11), prime_divisor_sum (by decide : Nat.Prime 67)]
  decide

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 2000 < p) : p.Coprime 1824075 := by
  change p.Coprime (3^2 * 5^2 * 11^2 * 67)
  refine (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right 2 |>.mul_right
    (((Nat.coprime_primes hp Nat.prime_five).mpr (by omega)).pow_right 2) |>.mul_right
    (((Nat.coprime_primes hp (by decide : Nat.Prime 11)).mpr (by omega)).pow_right 2) |>.mul_right
    ((Nat.coprime_primes hp (by decide : Nat.Prime 67)).mpr (by omega)))

/-- A necessary profile of the product of the last three primes, in
the case of excess two. The least of them is at most 6600. -/
def Possible (P m : ℕ) : Prop :=
  m % 3 = 1 ∧ P^3 ≤ m ∧ 1824075*P*m < 10^21 ∧
    m.Coprime (Nat.factorial P) ∧ ¬m.Coprime (Nat.factorial 6600)

/-- A candidate negative inverse, always checked by multiplication below. -/
def residue (b s : ℕ) : ℕ := ((-b.gcdA s) % (s : ℤ)).toNat

def Test (P : ℕ) : Prop :=
  let s := 14578928*(P+1)
  let b := 1824075*P
  let t := residue b s
  P.Coprime (Nat.factorial 100) → s.gcd b = 1 →
    s ∣ 1 + b*t ∧ ∀ j : Fin 10, ¬ Possible P (s*j.val + t%s)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
lemma verified : ∀ i : Fin 467, Test (2203 + 6*i.val) := by
  unfold Test Possible
  decide +kernel

lemma one_mod_three {q : ℕ} (hp : q.Prime) (hl : 2000 < q) (h : ¬3 ∣ q+1) :
    q % 3 = 1 := by
  have h₀ : ¬3 ∣ q := by
    intro d
    rcases (Nat.dvd_prime hp).mp d with e | e <;> omega
  omega

lemma possible {P p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (Pp : P < p) (pq : p < q) (qr : q < r) (hi : p*q*r ≤ 275000000000)
    (size : 1824075*P*(p*q*r) < 10^21)
    (hp₃ : p%3=1) (hq₃ : q%3=1) (hr₃ : r%3=1) : Possible P (p*q*r) := by
  refine ⟨?_, ?_, size, ?_, ?_⟩
  · rw [Nat.mul_mod, Nat.mul_mod p, hp₃, hq₃, hr₃]
  · rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul Pp.le (by omega)) (by omega)
  · rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd,
        hq.coprime_iff_not_dvd, hr.coprime_iff_not_dvd, hp.dvd_factorial, hq.dvd_factorial, hr.dvd_factorial]
    omega
  · have small : p ≤ 6600 := by
      by_contra! hh
      have bad := (Nat.mul_le_mul (Nat.mul_le_mul (show 6601 ≤ p by omega)
        (show 6601 ≤ q by omega)) (show 6601 ≤ r by omega)).trans hi
      exact absurd bad (by decide)
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, hp.dvd_factorial]
    exact fun c => c.1.1 small

lemma checked {P : ℕ} (hp : P.Prime) (lo : 2203 ≤ P) (hi : P ≤ 5000)
    (h₃ : P%3=1) : Test P := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let i : Fin 467 := ⟨(P-2203)/6, by omega⟩
  have e : 2203 + 6*i.val = P := by dsimp [i]; omega
  exact e ▸ verified i

lemma exclude {P m : ℕ} (hP : P.Prime) (lo : 2203 ≤ P) (hi : P ≤ 5000)
    (h₃ : P%3=1) (hm : m ≤ 275000000000) (hp : Possible P m)
    (hd : 14578928*(P+1) ∣ 1 + (1824075*P)*m) : False := by
  let s := 14578928*(P+1)
  let b := 1824075*P
  let t := residue b s
  have hcop : s.gcd b = 1 := by
    have h := (Nat.gcd_dvd_left s b).trans hd
    exact Nat.dvd_one.mp ((Nat.dvd_add_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right s b) m)).mp h)
  have primeTest : P.Coprime (Nat.factorial 100) := by
    rw [hP.coprime_iff_not_dvd, hP.dvd_factorial]
    omega
  obtain ⟨ht, check⟩ := checked hP lo hi h₃ primeTest hcop
  have he : b*m ≡ b*t [MOD s] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1)
    ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr ht).symm)
  have hm' : m % s = t % s := he.cancel_left_of_coprime hcop
  have hs : 28000000000 ≤ s := by dsimp [s]; omega
  have small : m/s < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  apply check ⟨m/s, small⟩
  change Possible P (s*(m/s) + t%s)
  rwa [← hm', Nat.div_add_mod]

/-- Keep the divisor sum together with the interval of subset sums
as each of the four remaining primes is adjoined. -/
structure Pack (n S U : ℕ) : Prop where
  pos : 0 < n
  value : sigma 1 n = S
  sums : Covered n.divisors 23 U

lemma Pack.add {n S U p : ℕ} (h : Pack n S U) (hp : p.Prime) (hc : p.Coprime n)
    (room : (p+1)*23 ≤ U) : Pack (n*p) (S*(p+1)) (U*p) where
  pos := Nat.mul_pos h.pos hp.pos
  value := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc.symm, h.value, prime_divisor_sum hp]
  sums := extend h.pos hp hc (by decide) room h.sums

lemma discard {m S U q : ℕ} (hm : Pack m S U) (hq : q.Prime) (hc : q.Coprime m)
    (hroom : (q+1)*23 ≤ U) (hu : 2*m ≤ U*q)
    (hw : (m*q).Weird) (hd : ∀ d ∈ (m*q).properDivisors, d.Deficient) :
    ∃ E : ℕ, 0 < E ∧ E < 23 ∧ E + 2*(m*q) = S*(q+1) := by
  have pack := hm.add hq hc hroom
  have hdef := hd m (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right m q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm.pos⟩)
  have sl : S < 2*m := by
    rw [← hm.value, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have high : 2*(m*q) < S*(q+1) := by
    rw [← pack.value, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have ha := hw.1
    unfold Nat.Abundant at ha
    omega
  let E := S*(q+1) - 2*(m*q)
  have hE : E + 2*(m*q) = S*(q+1) := Nat.sub_add_cancel high.le
  have low : E < 2*m := by
    have step := Nat.mul_le_mul_right q sl.le
    rw [mul_add, mul_one, ← mul_assoc] at hE
    omega
  have below : E < m*q := low.trans_le (by simpa [mul_comm] using Nat.mul_le_mul_left m hq.two_le)
  refine ⟨E, by omega, ?_, hE⟩
  by_contra! hn
  exact hw.2 (omit_excess pack.pos (dvd_refl _) below (hE.trans pack.value.symm)
    (pack.sums E hn (low.le.trans hu)))

/-- When the excess is 2 or 22, no successor can be divisible by 3.
This forces every large prime to be 1 modulo 3 and the excess to be 2. -/
lemma small_cases {P p q r E : ℕ} (hP : P.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lower : 2203 ≤ P) (upper : P ≤ 5000) (Pp : P < p) (pq : p < q) (qr : q < r)
    (hi : p*q*r ≤ 275000000000) (size : 1824075*P*(p*q*r) < 10^21)
    (he : E = 2 ∨ E = 22)
    (hs : E + 2*(1824075*P*(p*q*r)) = (3644732*(P+1))*((p+1)*(q+1)*(r+1))) :
    False := by
  have nd : ¬3 ∣ (3644732*(P+1))*((p+1)*(q+1)*(r+1)) := by
    rw [← hs, mul_assoc 1824075]
    omega
  have hP₃ := one_mod_three hP (by omega) (fun d => nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _))
  have hp₃ := one_mod_three hp (by omega) (fun d => nd (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _) _))
  have hq₃ := one_mod_three hq (by omega) (fun d => nd (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _) _))
  have hr₃ := one_mod_three hr (by omega) (fun d => nd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d _) _))
  have hmod : ((3644732*(P+1))*((p+1)*(q+1)*(r+1))) % 3 = 2 := by
    rw [Nat.mul_mod, Nat.mul_mod 3644732, Nat.mul_mod ((p+1)*(q+1)), Nat.mul_mod (p+1),
        show (P+1)%3=2 by omega, show (p+1)%3=2 by omega,
        show (q+1)%3=2 by omega, show (r+1)%3=2 by omega]
  rw [← hs, mul_assoc 1824075] at hmod
  have hE : E = 2 := by omega
  subst E
  apply exclude hP lower upper hP₃ hi (possible hp hq hr Pp pq qr hi size hp₃ hq₃ hr₃)
  have eight : 8 ∣ (p+1)*(q+1)*(r+1) := by
    have pd : 2 ∣ p+1 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
    have qd : 2 ∣ q+1 := by have := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega)); omega
    have rd : 2 ∣ r+1 := by have := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega)); omega
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul pd qd) rd
  obtain ⟨t, ht⟩ := eight
  refine ⟨t, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add, mul_one, hs, ht]
  ring

lemma squarefree {P p q r : ℕ} (hP : P.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lo : 2203 ≤ P) (Pp : P < p) (pq : p < q) (qr : q < r)
    (size : 1824075*P*p*q*r < 10^21) (hw : (1824075*P*p*q*r).Weird)
    (hd : ∀ d ∈ (1824075*P*p*q*r).properDivisors, d.Deficient) : False := by
  have lower : 2000 < P := by omega
  have upper : P ≤ 5000 := by
    by_contra! h
    have bad := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1824075
      (show 5000 ≤ P by omega)) (show 5000 ≤ p by omega))
      (show 5000 ≤ q by omega)) (show 5000 ≤ r by omega)).trans_lt size
    exact absurd bad (by decide)
  have big : 1824075*2000*2000*2000 ≤ 1824075*P*p*q :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ lower.le) (by omega)) (by omega)
  have cap : r < 70000 := by
    have := (Nat.mul_le_mul_right r big).trans_lt size
    omega
  have c₀ : Pack 1824075 3644732 120000 := ⟨by decide, base_sigma, seed_cover⟩
  have c₁ := c₀.add hP (base_coprime hP lower) (by omega)
  have c₂ := c₁.add hp ((base_coprime hp (by omega)).mul_right
    ((Nat.coprime_primes hp hP).mpr Pp.ne')) (by omega)
  have c₃ := c₂.add hq (((base_coprime hq (by omega)).mul_right
    ((Nat.coprime_primes hq hP).mpr (by omega))).mul_right ((Nat.coprime_primes hq hp).mpr pq.ne'))
    (by have := Nat.mul_le_mul_left (120000*P) (show 1 ≤ p by omega); omega)
  have hc : r.Coprime (1824075*P*p*q) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨base_coprime hr (by omega), (Nat.coprime_primes hr hP).mpr (by omega)⟩,
      (Nat.coprime_primes hr hp).mpr (by omega)⟩, (Nat.coprime_primes hr hq).mpr qr.ne'⟩
  have room : (r+1)*23 ≤ 120000*P*p*q := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 120000 lower.le)
      (show 1 ≤ p by omega)) (show 1 ≤ q by omega)
    omega
  have hu : 2*(1824075*P*p*q) ≤ 120000*P*p*q*r := by
    have h := Nat.mul_le_mul_left (120000*P*p*q) (show 2000 ≤ r by omega)
    apply le_trans _ h
    have := Nat.zero_le (P*p*q)
    nlinarith only [this]
  obtain ⟨E, hpos, hsmall, hE⟩ := discard c₃ hr hc room hu hw hd
  have smallProd : p*q*r ≤ 275000000000 := by
    have h := (Nat.mul_le_mul_right (p*q*r) (Nat.mul_le_mul_left 1824075 lower.le))
    rw [mul_assoc (1824075*P), mul_assoc (1824075*P)] at size
    omega
  have ev : 2 ∣ E := by
    rw [mul_assoc 3644732, mul_assoc 3644732, mul_assoc 3644732] at hE
    omega
  by_cases bad : E = 2 ∨ E = 22
  · have size' : 1824075*P*(p*q*r) < 10^21 := by simpa only [mul_assoc] using size
    apply small_cases hP hp hq hr lo upper Pp pq qr smallProd size' bad
    simpa only [mul_assoc] using hE
  have he : E < 1824075*P*p*q*r := by
    have h := Nat.le_of_dvd (Nat.mul_pos c₃.pos hr.pos) (show 1824075 ∣ 1824075*P*p*q*r by
      simp only [mul_assoc]; exact dvd_mul_right _ _)
    omega
  apply hw.2 (omit_excess (Nat.mul_pos c₃.pos hr.pos) (d := 1824075) ?_ he ?_
    (seed_low hpos hsmall ev (by omega) (by omega)))
  · simp only [mul_assoc]
    exact dvd_mul_right _ _
  · exact hE.trans (c₃.add hr hc room).value.symm

lemma flatten {P p q r a b c d : ℕ} (hl : 2000 < P) (hp : P < p) (hq : p < q) (hr : q < r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : 1824075*P^a*p^b*q^c*r^d < 10^21) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  by_contra! bad
  have he : 5 ≤ a+b+c+d := by omega
  have bound : 1824075 * 2000^5 ≤ 1824075*P^a*p^b*q^c*r^d := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2000) he))
    rw [pow_add, pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hl.le a)) (Nat.pow_le_pow_left (by omega) b))
      (Nat.pow_le_pow_left (by omega) c)) (Nat.pow_le_pow_left (by omega) d)
  exact absurd (bound.trans_lt size) (by decide)

lemma all_four {P p q r a b c d : ℕ}
    (hP : P.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lo : 2203 ≤ P) (Pp : P < p) (pq : p < q) (qr : q < r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : 1824075*P^a*p^b*q^c*r^d < 10^21)
    (hw : (1824075*P^a*p^b*q^c*r^d).Weird)
    (hdef : ∀ x ∈ (1824075*P^a*p^b*q^c*r^d).properDivisors, x.Deficient) : False := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := flatten (by omega : 2000 < P) Pp pq qr ha hb hc hd size
  simp only [pow_one] at size hw hdef
  exact squarefree hP hp hq hr lo Pp pq qr size hw hdef

end LargeTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H4 := by
  constructor
  · intro xs ys hslots _
    obtain ⟨hx, hy, len⟩ := hslots
    obtain ⟨⟨u, i⟩, x₁, hi, hxs1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
    obtain ⟨⟨v, j⟩, x₂, hj, hxs2, rfl⟩ := List.forall₂_cons_left_iff.mp hxs1
    obtain ⟨⟨w, k⟩, x₃, hk, hxs3, rfl⟩ := List.forall₂_cons_left_iff.mp hxs2
    obtain ⟨⟨z, l⟩, x₄, hl, hxs4, rfl⟩ := List.forall₂_cons_left_iff.mp hxs3
    obtain ⟨⟨t, a⟩, x₅, ha, hxs5, rfl⟩ := List.forall₂_cons_left_iff.mp hxs4
    obtain rfl := List.forall₂_nil_left_iff.mp hxs5
    obtain ⟨⟨p, b⟩, ⟨q, c⟩, ⟨r, d⟩, rfl⟩ := List.length_eq_three.mp len
    dsimp only at hi hj hk hl ha
    obtain ⟨_, rfl, _, ei⟩ := hi
    obtain ⟨_, rfl, _, ej⟩ := hj
    obtain ⟨_, rfl, _, ek⟩ := hk
    obtain ⟨_, rfl, _, el⟩ := hl
    obtain ⟨hP, rfl, hₐ, _⟩ := ha
    dsimp only [List.foldr] at hy
    obtain ⟨low, _, hp, _, hₐ₁, pq, _, hq, _, hₐ₂, qr, _, hr, _, hₐ₃, _⟩ := hy
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ← ei rfl, ← ej rfl, ← ek rfl, ← el rfl, pow_one, ← mul_assoc,
      show (3:ℕ)^2*5^2*11^2*67 = 1824075 by decide]
    exact LargeTail.all_four hP hp hq hr (by decide) (by omega) (by omega) (by omega)
      hₐ hₐ₁ hₐ₂ hₐ₃
  · intro xs ys hslots _
    obtain ⟨hx, hy, len⟩ := hslots
    obtain ⟨⟨u, i⟩, x₁, hi, hxs1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
    obtain ⟨⟨v, j⟩, x₂, hj, hxs2, rfl⟩ := List.forall₂_cons_left_iff.mp hxs1
    obtain ⟨⟨w, k⟩, x₃, hk, hxs3, rfl⟩ := List.forall₂_cons_left_iff.mp hxs2
    obtain ⟨⟨z, l⟩, x₄, hl, hxs4, rfl⟩ := List.forall₂_cons_left_iff.mp hxs3
    obtain rfl := List.forall₂_nil_left_iff.mp hxs4
    obtain ⟨⟨P,a⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
      intro eq; simp [eq] at len)
    have hlen : rest.length = 3 := by simpa using len
    obtain ⟨⟨p, b⟩, ⟨q, c⟩, ⟨r, d⟩, rfl⟩ := List.length_eq_three.mp hlen
    dsimp only at hi hj hk hl
    obtain ⟨_, rfl, _, ei⟩ := hi
    obtain ⟨_, rfl, _, ej⟩ := hj
    obtain ⟨_, rfl, _, ek⟩ := hk
    obtain ⟨_, rfl, _, el⟩ := hl
    dsimp only [List.foldr] at hy
    obtain ⟨start, _, hP, _, hₐ, low, _, hp, _, hₐ₁, pq, _, hq, _, hₐ₂, qr, _, hr, _, hₐ₃, _⟩ := hy
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ← ei rfl, ← ej rfl, ← ek rfl, ← el rfl, pow_one, ← mul_assoc,
      show (3:ℕ)^2*5^2*11^2*67 = 1824075 by decide]
    exact LargeTail.all_four hP hp hq hr (by omega) (by omega) (by omega) (by omega)
      hₐ hₐ₁ hₐ₂ hₐ₃
