import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1

/-!
# Erdős 699. A sieve at the first missing index

Fix a row n. If the conclusion first fails at i, a prime q witnessing i-1
cannot exceed i, since every larger witness survives in the next column.
The two possibilities are distinguished by the second base-q digit of n.
If that digit vanishes then i = q+1, and otherwise i = q. Taking also the
first failing j forces either the boundary of the band or a prime divisor
of j larger than q in the last i row factors.

For every prime p ≥ i and every power P = p^a > i dividing n-r, 0 ≤ r < i,
a failure forces P to divide j-s for some 0 ≤ s ≤ r. This gives a sieve
using just divisibility of short intervals. In particular powers A and B
from consecutive entries n-r and n-r-1 satisfy A*B < (r+1)*(n-r).
This follows by taking the difference of two cross products, and removes
whole rows of candidates without searching over j.

Once these tests pass, any remaining carry must come from above the
matched block of digits. H2 asks for a prime divisor of a single binomial
in the smaller row n / P. In particular only p ≤ √n can contribute there.

The Kummer argument follows @rickmanelius (R1.H2.R1). The descent in
both indices is inspired by @aptimass's reduction for the strict variant.
-/

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1_H4_R1

/-- A finite remainder test. For each r < i, list the powers P = p^a > i
of primes p ≥ i dividing n-r. Only the largest entry of each list is
needed for the adjacent product test (take zero for an empty list).
For each surviving pair (n,i), a candidate j must have j % P ≤ r for
every listed P. Thus one can enumerate j by starting with the largest P
and testing only the intervals [d*P,d*P+r] in the given range. -/
def H1 : Prop := ∀ n i j : ℕ, 3 ≤ i → 6 * i < j → 2 * j ≤ n → n ≤ 10000 →
    (∀ r : ℕ, r < i → ¬ (n-r).Prime) →
    (∀ r p a t b : ℕ, r + 1 < i → p.Prime → t.Prime → i ≤ p → i ≤ t →
      i < p ^ a → i < t ^ b → p ^ a ∣ n - r → t ^ b ∣ n - (r+1) →
      p ^ a * t ^ b < (r+1) * (n-r)) →
    ∃ p a : ℕ, p.Prime ∧ i ≤ p ∧ i < p ^ a ∧ p ^ a ≤ n ∧
      n % p ^ a < i ∧ n % p ^ a < j % p ^ a

/-- After matching the short intervals, test the quotient binomials at
the maximal powers of primes in the row factors. -/
def H2 : Prop := ∀ n j q : ℕ, 10000 < n → 2 * j ≤ n → q.Prime →
    (∃ e : ℕ, 0 < e ∧ n % q ^ e < j % q ^ e) →
    let i := if n % q ^ 2 < q then q + 1 else q
    3 ≤ i → n % q < i - 1 →
    (i : ℝ) * max 6 (Real.log i ^ 2) < j →
    n ^ i ≤ n ^ Nat.primeCounting' i * j ^ i →
    ((↑(j - 1 : ℕ) : ℝ) ≤ i * max 6 (Real.log i ^ 2) ∨
      ∃ t : ℕ, t.Prime ∧ q < t ∧ t ∣ j ∧ n % t < i) →
    (∀ r p a t b : ℕ, r + 1 < i → p.Prime → t.Prime → i ≤ p → i ≤ t →
      i < p ^ a → i < t ^ b → p ^ a ∣ n - r → t ^ b ∣ n - (r+1) →
      p ^ a * t ^ b < (r+1) * (n-r)) →
    (∀ r p a : ℕ, r < i → p.Prime → i ≤ p → i < p ^ a → p ^ a ∣ n - r →
      ∃ s : ℕ, s ≤ r ∧ p ^ a ∣ j - s) →
    ∃ r p a : ℕ, r < i ∧ p.Prime ∧ i ≤ p ∧ i < p ^ a ∧
      p ^ a ∣ n - r ∧ ¬ p ^ (a + 1) ∣ n - r ∧ p ∣ (n / p ^ a).choose (j / p ^ a)

open E699B3

private theorem carry_of_dvd {n k p : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (hd : p ∣ n.choose k) : ∃ e : ℕ, 0 < e ∧ n % p ^ e < k % p ^ e := by
  have h := hp.factorization_pos_of_dvd (Nat.choose_pos hk).ne' hd
  rw [Nat.factorization_choose hp hk (Nat.lt_succ_self _)] at h
  obtain ⟨e, he⟩ := Finset.card_pos.mp h
  rw [Finset.mem_filter, Finset.mem_Ico] at he
  obtain ⟨⟨he, -⟩, hc⟩ := he
  refine ⟨e, he, ?_⟩
  have h1 := Nat.mod_lt k (pow_pos hp.pos e)
  have h2 := Nat.mod_lt (n-k) (pow_pos hp.pos e)
  have hs := Nat.add_mod k (n-k) (p ^ e)
  rw [Nat.add_sub_of_le hk, Nat.mod_eq_sub_mod hc] at hs
  have hlt : k % p ^ e + (n-k) % p ^ e - p ^ e < p ^ e := by omega
  rw [Nat.mod_eq_of_lt hlt] at hs
  omega

private theorem low_digit {n k p : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (hd : p ∣ n.choose k) : n % p < k := by
  obtain ⟨e, he, hc⟩ := carry_of_dvd hp hk hd
  calc
    n % p = n % p ^ e % p := (Nat.mod_mod_of_dvd n (dvd_pow_self p he.ne')).symm
    _ ≤ n % p ^ e := Nat.mod_le _ _
    _ < k := hc.trans_le (Nat.mod_le _ _)

/-- For the column indexed by the prime itself, the units place cannot
give a carry. The next place detects all possible higher carries. -/
private theorem self_digit {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n) :
    q ∣ n.choose q ↔ n % q ^ 2 < q := by
  constructor
  · intro hd
    obtain ⟨e, he, hc⟩ := carry_of_dvd hq hqn hd
    have h2 : 2 ≤ e := by
      by_contra! h
      rw [show e = 1 by omega, pow_one, Nat.mod_self] at hc
      omega
    rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow q h2)]
    exact (Nat.mod_le _ _).trans_lt (hc.trans_le (Nat.mod_le _ _))
  · intro h
    apply dvd_choose_of_digit (e := 2) hq hqn (by decide)
    have hq2 : q < q ^ 2 := by nlinarith [hq.two_le]
    rwa [Nat.mod_eq_of_lt hq2]

private theorem lift_divisor {n j p a : ℕ} (hp : p.Prime) (hj : j ≤ n)
    (hd : p ∣ (n / p ^ a).choose (j / p ^ a)) : p ∣ n.choose j := by
  obtain ⟨b, hb, h⟩ := carry_of_dvd hp (Nat.div_le_div_right hj) hd
  apply dvd_choose_of_digit (e := a + b) hp hj (by omega)
  rw [pow_add]
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self] at h
  exact lt_of_not_ge (fun hle => h.not_ge (Nat.div_le_div_right hle))

private theorem row_digit {n i r p a : ℕ} (hin : i ≤ n) (hr : r < i)
    (hp : p.Prime) (ha : i < p ^ a) (hd : p ^ a ∣ n - r) :
    n % p ^ a = r ∧ p ∣ n.choose i := by
  have hm := (Nat.modEq_iff_dvd' (hr.le.trans hin)).2 hd
  have hn : n % p ^ a = r := Eq.trans hm.symm (Nat.mod_eq_of_lt (hr.trans ha))
  refine ⟨hn, dvd_choose_of_digit (e := a) hp hin ?_ ?_⟩
  · by_contra! h
    rw [show a = 0 by omega, pow_zero] at ha
    omega
  · rwa [hn, Nat.mod_eq_of_lt ha]

/-- If A,B divide consecutive entries m,m-1 and also j-s,j-u, then A*B
divides the difference of the two cross products. This difference cannot
vanish, since modulo m it is ±(j-s). -/
private theorem adjacent {m j r s u A B : ℕ}
    (hs : s ≤ r) (hu : u ≤ r+1) (hr : r+1 < j) (hj : j < m)
    (ha : A ∣ m) (hb : B ∣ m-1) (has : A ∣ j-s) (hbu : B ∣ j-u) :
    A * B < (r+1) * m := by
  have dx : A * B ∣ (j-s) * (m-1) := Nat.mul_dvd_mul has hb
  have dy : A * B ∣ m * (j-u) := Nat.mul_dvd_mul ha hbu
  have eq : (j-s) * (m-1) + (j-s) + s*m = m * (j-u) + u*m := by
    rw [← Nat.mul_succ, show (m-1).succ = m by omega,
      ← Nat.add_mul, Nat.sub_add_cancel (by omega : s ≤ j), Nat.mul_comm m (j-u),
      ← Nat.add_mul, Nat.sub_add_cancel (by omega : u ≤ j)]
  have hs' := Nat.mul_le_mul_right m hs
  have hu' := Nat.mul_le_mul_right m hu
  have hne : (j-s) * (m-1) ≠ m * (j-u) := by
    intro h
    rcases le_or_gt u s with hl | hl
    · have := Nat.mul_le_mul_right m hl
      omega
    · have := Nat.mul_le_mul_right m (show s+1 ≤ u by omega)
      rw [Nat.succ_mul] at this
      omega
  rw [Nat.succ_mul] at hu' ⊢
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dy dx)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dx dy)
    omega

private theorem transition {n k j q : ℕ} (hkn : k + 1 ≤ n)
    (hq : q.Prime) (hkq : k ≤ q) (hx : q ∣ n.choose k) (hy : q ∣ n.choose j)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ k + 1 ≤ p ∧ p ∣ Nat.gcd (n.choose (k+1)) (n.choose j)) :
    q ≤ k+1 ∧ (if n % q ^ 2 < q then q+1 else q) = k+1 := by
  have hle : q ≤ k+1 := by
    by_contra! h
    have hm : q ∣ n.choose (k+1) * (k+1).choose k := by
      rw [Nat.choose_mul (Nat.le_succ k)]
      exact dvd_mul_of_dvd_left hx _
    rw [Nat.choose_succ_self_right] at hm
    have hd := (hq.dvd_mul.mp hm).resolve_right
      (fun d => h.not_ge (Nat.le_of_dvd (Nat.succ_pos k) d))
    exact bad ⟨q, hq, h.le, Nat.dvd_gcd hd hy⟩
  refine ⟨hle, ?_⟩
  rcases (show q = k ∨ q = k+1 by omega) with rfl | rfl
  · rw [if_pos ((self_digit hq (by omega)).mp hx)]
  · have hnd : ¬ k+1 ∣ n.choose (k+1) :=
      fun hd => bad ⟨_, hq, le_rfl, Nat.dvd_gcd hd hy⟩
    rw [if_neg (mt (self_digit hq hkn).mpr hnd)]

private theorem upper_step {n i j q : ℕ} (hin : i ≤ n) (hj : 1 ≤ j)
    (hq : q ≤ i) (hy : q ∣ n.choose j)
    (prev : ∃ t : ℕ, t.Prime ∧ i ≤ t ∧ t ∣ Nat.gcd (n.choose i) (n.choose (j-1)))
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    ∃ t : ℕ, t.Prime ∧ q < t ∧ t ∣ j ∧ n % t < i := by
  obtain ⟨t, ht, hit, hd⟩ := prev
  have hx := hd.trans (Nat.gcd_dvd_left _ _)
  have hnd : ¬ t ∣ n.choose j := fun h => bad ⟨t, ht, hit, Nat.dvd_gcd hx h⟩
  have hne : q ≠ t := fun e => hnd (e ▸ hy)
  have hm := dvd_mul_of_dvd_left (hd.trans (Nat.gcd_dvd_right _ _)) (n-(j-1))
  rw [← Nat.choose_succ_right_eq, Nat.sub_add_cancel hj] at hm
  exact ⟨t, ht, by omega, (ht.dvd_mul.mp hm).resolve_left hnd, low_digit ht hin hx⟩

private theorem six_lt {i j : ℕ} (hlog : (i : ℝ) * max 6 (Real.log i ^ 2) < j) :
    6 * i < j := by
  have h := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_max_left (6 : ℝ) (Real.log i ^ 2)) (Nat.cast_nonneg i)) hlog
  rw [mul_comm] at h
  exact_mod_cast h

private theorem previous_band {k j : ℕ} (hk : 1 ≤ k)
    (hlog : (↑(k+1 : ℕ) : ℝ) * max 6 (Real.log ↑(k+1 : ℕ) ^ 2) < j) :
    (k : ℝ) * max 6 (Real.log k ^ 2) < j := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : (k : ℝ) ≤ ↑(k+1 : ℕ) := by exact_mod_cast Nat.le_succ k
  exact lt_of_le_of_lt (mul_le_mul hle (max_le_max le_rfl
    (pow_le_pow_left₀ (Real.log_nonneg hk1)
      (Real.log_le_log (by linarith) hle) 2)) (by positivity) (by positivity)) hlog

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3_H2_R1.H4 := by
  intro small large n i j hi hij hjn hlog
  induction i generalizing j with
  | zero => omega
  | succ k lower =>
    induction j using Nat.strong_induction_on with
    | h j upper =>
      have h6 := six_lt hlog
      have hj : j ≤ n := by omega
      have hin : k+1 ≤ n := by omega
      by_contra bad
      have hpow := OMA.R_Erdos699_erdos_699_R3_H2_R1.counting hi (by omega) hjn bad
      have hk : 2 ≤ k := by
        by_contra! h
        have hz : Nat.primeCounting' (k+1) = 0 := by interval_cases k <;> decide
        rw [hz, pow_zero, one_mul] at hpow
        have := (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero k)).mp hpow
        omega
      have matching : ∀ r p a : ℕ, r < k+1 → p.Prime → k+1 ≤ p → k+1 < p ^ a →
          p ^ a ∣ n - r → ∃ s : ℕ, s ≤ r ∧ p ^ a ∣ j - s := by
        intro r p a hr hp hip ha hdiv
        obtain ⟨hm, hdi⟩ := row_digit hin hr hp ha hdiv
        refine ⟨j % p ^ a, ?_, Nat.dvd_sub_mod _⟩
        by_contra! h
        have ha0 : 0 < a := by
          by_contra! h0
          rw [show a = 0 by omega, pow_zero] at ha
          omega
        exact bad ⟨p, hp, hip, Nat.dvd_gcd hdi (dvd_choose_of_digit hp hj ha0 (hm ▸ h))⟩
      have pairs : ∀ r p a t b : ℕ, r + 1 < k+1 → p.Prime → t.Prime → k+1 ≤ p → k+1 ≤ t →
          k+1 < p ^ a → k+1 < t ^ b → p ^ a ∣ n - r → t ^ b ∣ n - (r+1) →
          p ^ a * t ^ b < (r+1) * (n-r) := by
        intro r p a t b hr hp ht hip hit ha hb hd he
        obtain ⟨s, hs, hsp⟩ := matching r p a (by omega) hp hip ha hd
        obtain ⟨u, hu, hut⟩ := matching (r+1) t b hr ht hit hb he
        exact adjacent hs hu (by omega) (by omega) hd (by rwa [Nat.sub_sub]) hsp hut
      by_cases hn : n ≤ 10000
      · have gap : ∀ r : ℕ, r < k+1 → ¬ (n-r).Prime := by
          intro r hr hp
          exact bad (window hi (by omega) hjn hp (Nat.sub_le _ _) (by omega))
        obtain ⟨p, a, hp, hip, ha, -, hr, hd⟩ :=
          small n (k+1) j (by omega) h6 (by omega) hn gap pairs
        have ha0 : 0 < a := by
          by_contra! h
          rw [show a = 0 by omega, pow_zero] at ha
          omega
        refine bad ⟨p, hp, hip, Nat.dvd_gcd (dvd_choose_of_digit hp hin ha0 ?_)
          (dvd_choose_of_digit hp hj ha0 hd)⟩
        rwa [Nat.mod_eq_of_lt ha]
      obtain ⟨q, hq, hkq, hd⟩ :=
        lower j (by omega) (by omega) hjn (previous_band (by omega) hlog)
      have hx := hd.trans (Nat.gcd_dvd_left _ _)
      have hy := hd.trans (Nat.gcd_dvd_right _ _)
      obtain ⟨hqle, hindex⟩ := transition hin hq hkq hx hy bad
      have test := large n j q (by omega) (by omega) hq (carry_of_dvd hq hj hy)
      dsimp only at test
      rw [hindex] at test
      have hqlo := low_digit hq (by omega : k ≤ n) hx
      specialize test (by omega) (by omega) hlog hpow
      have edge : (↑(j - 1 : ℕ) : ℝ) ≤ (↑(k+1 : ℕ) : ℝ) * max 6 (Real.log ↑(k+1 : ℕ) ^ 2) ∨
          ∃ t : ℕ, t.Prime ∧ q < t ∧ t ∣ j ∧ n % t < k+1 := by
        apply or_iff_not_imp_left.mpr
        intro h
        exact upper_step hin (by omega) hqle hy
          (upper (j-1) (by omega) (by omega) (by omega) (lt_of_not_ge h)) bad
      obtain ⟨r, p, a, hr, hp, hip, ha, hdiv, -, hquot⟩ := test edge pairs matching
      exact bad ⟨p, hp, hip, Nat.dvd_gcd (row_digit hin hr hp ha hdiv).2
        (lift_divisor hp hj hquot)⟩

end OMA.R_Erdos699_erdos_699_R3_H2_R1_H4_R1
