import OMAReductions.R_oeis_a219966_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a219966.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a219966.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @YhuiYin

namespace OMA.R_oeis_a219966_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- OEIS A219966. On (13150, 4000000] one sieve supplies all residual primes.
   Both shifts can share a bitset because their parities distinguish them.
   Above the cutoff we relax primality of the residual to a prime power.
   The two estimates below are sufficient conditions and remain open.
   They use the same scale, so that injectivity rules out an all-exceptional fibre. -/

open scoped Classical

/-- Lower bound for the number of admissible shifts giving prime powers. -/
def H1 : Prop := ∀ n : ℕ, 4000000 < n →
  n.sqrt < 3 * ((Finset.Icc 1 (n/2)).filter fun q =>
    q.Prime ∧ (q+6).Prime ∧ IsPrimePow (n-(q+(n%2)*q))).card

/-- Global upper bound for the exceptional proper prime powers. -/
def H2 : Prop := ∀ n : ℕ, 4000000 < n →
  3 * ((Finset.Icc 1 n).filter fun j => IsPrimePow j ∧ ¬j.Prime).card ≤ n.sqrt

/-- A geometric series written as one quotient. Only the forward
    implication for bits is needed, even at the last multiple. -/
lemma hits (d k i : ℕ) (hd : 0 < d) (hi : i < k) :
    (((2:ℕ)^(d*k)-1)/(2^d-1)).testBit (d*i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    have ha : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
    have hb : 0 < (2:ℕ)^(d*k) := Nat.two_pow_pos _
    have eq : (2:ℕ)^(d*(k+1))-1 =
        (2^(d*k)-1) + 2^(d*k)*(2^d-1) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_sub, Nat.mul_one]
      have := Nat.mul_le_mul_left (2^(d*k)) ha.le
      rw [Nat.mul_one] at this
      omega
    rw [eq, Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · have small : (2^(d*i)-1)/(2^d-1) < 2^(d*i) :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow small]
      rfl
    · rw [Nat.testBit_two_pow_add_gt (Nat.mul_lt_mul_of_pos_left h hd)]
      exact ih h

/-- The fold clears exactly the bits hit by a divisor mask. -/
lemma survives (f : ℕ → ℕ) (ds : List ℕ) (b i : ℕ)
    (h : (ds.foldr (fun d w => w ^^^ (w &&& f d)) b).testBit i = true) :
    ∀ d ∈ ds, (f d).testBit i = false := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldr_cons, Nat.testBit_xor, Nat.testBit_and] at h
    have rule (x y : Bool) (hxy : (x ^^ (x && y)) = true) :
        x = true ∧ y = false := by cases x <;> cases y <;> simp_all
    obtain ⟨hrest, hd⟩ := rule _ _ h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hd
    · exact ih hrest e he

lemma sieve (C M i : ℕ) (hM : M ≤ C^2) (lo : 1 < i) (hi : i ≤ M)
    (h : (((List.range (C+1)).filter (fun d => decide (2 ≤ d ∧ Nat.gcd d d.sqrt.factorial = 1))).foldr
      (fun d w => w ^^^ (w &&& ((2^(d*(M/d+1))-1)/(2^d-1))))
      (2^(M+1)-1 : ℕ)).testBit i = true) : i.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (show i ≠ 1 by omega)
  have hd := hp.pos
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < i) hn
  have hle : i.minFac ≤ C := by nlinarith
  have hm : i.minFac ∈ (List.range (C+1)).filter (fun d => decide (2 ≤ d ∧ Nat.gcd d d.sqrt.factorial = 1)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hp.two_le,
      (hp.coprime_factorial_of_lt (Nat.sqrt_lt_self hp.one_lt)).gcd_eq_one⟩⟩
  have off := survives (fun d => (2^(d*(M/d+1))-1)/(2^d-1)) _ _ i h i.minFac hm
  have on := hits i.minFac (M/i.minFac+1) (i/i.minFac) hd
    (Nat.lt_succ_of_le (Nat.div_le_div_right hi))
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd i), off] at on
  contradiction

lemma unpack {w n : ℕ} {qs : List ℕ}
    (h : (qs.foldr (fun q v => ((w <<< q) ||| (w <<< (2*q))) ||| v)
      (0 : ℕ)).testBit n = true) :
    ∃ q ∈ qs, ∃ p, (p+q=n ∨ p+2*q=n) ∧ w.testBit p = true := by
  induction qs with
  | nil => simp at h
  | cons q qs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨hle, ht⟩ | ⟨hle, ht⟩) | ht
    · exact ⟨q, by simp, n-q, Or.inl (by omega), ht⟩
    · exact ⟨q, by simp, n-2*q, Or.inr (by omega), ht⟩
    · obtain ⟨r, hr, hpr⟩ := ih ht
      exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

lemma covered {w lo len k : ℕ}
    (h : ((w >>> lo) &&& (2^len-1)) = 2^len-1)
    (ha : lo ≤ k) (hb : k < lo+len) : w.testBit k = true := by
  have e := congrArg (fun v : ℕ => v.testBit (k-lo)) h
  have lt : k-lo < len := by omega
  have eq : lo + (k-lo) = k := by omega
  simpa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, lt, eq] using e

lemma prime_gcd (p : ℕ) (hp : 1 < p) (g : Nat.gcd p p.sqrt.factorial = 1) : p.Prime := by
  by_contra hn
  have hle := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega : 0 < p) hn)
  have hlt := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp
    (show p.Coprime p.sqrt.factorial from g)
  omega

lemma certify (C M : ℕ) (hM : M ≤ C^2) (qs : List ℕ)
    (valid : qs.all (fun q => decide (5 ≤ q ∧ q ≤ 6500 ∧
      Nat.gcd q q.sqrt.factorial = 1 ∧ Nat.gcd (q+6) (q+6).sqrt.factorial = 1)) = true)
    (cov : let w := ((List.range (C+1)).filter (fun d => decide (2 ≤ d ∧ Nat.gcd d d.sqrt.factorial = 1))).foldr
                (fun d v => v ^^^ (v &&& ((2^(d*(M/d+1))-1)/(2^d-1)))) (2^(M+1)-1 : ℕ)
           let u := qs.foldr (fun q v => ((w <<< q) ||| (w <<< (2*q))) ||| v) (0 : ℕ)
           ((u >>> 13151) &&& (2^(M-13150)-1)) = 2^(M-13150)-1)
    (n : ℕ) (lo : 13150 < n) (hi : n ≤ M) :
    ∃ p q : ℕ, p+q+(n%2)*q=n ∧ 2*q≤n ∧ p.Prime ∧ q.Prime ∧ (q+6).Prime := by
  dsimp only at cov
  have ht := covered cov (show 13151 ≤ n by omega) (by omega)
  obtain ⟨q, hq, p, e, bit⟩ := unpack ht
  obtain ⟨ql, qu, gq, gs⟩ := of_decide_eq_true (List.all_eq_true.mp valid q hq)
  have qp := prime_gcd q (by omega) gq
  have sp := prime_gcd (q+6) (by omega) gs
  have pp := sieve C M p hM (by omega) (by omega) bit
  refine ⟨p, q, ?_, by omega, pp, qp, sp⟩
  have := pp.eq_two_or_odd
  have := qp.eq_two_or_odd
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> rw [hn] <;>
    simp only [zero_mul, one_mul] <;> omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma band (n : ℕ) (lo : 13150 < n) (hi : n ≤ 4000000) :
    ∃ p q : ℕ, p+q+(n%2)*q=n ∧ 2*q≤n ∧ p.Prime ∧ q.Prime ∧ (q+6).Prime := by
  refine certify 2000 4000000 (by decide)
    [5, 7, 11, 13, 17, 23, 31, 37, 41, 47, 53, 61,
     67, 73, 83, 97, 101, 103, 107, 131, 151, 157, 167, 173,
     191, 193, 223, 227, 233, 251, 257, 263, 271, 277, 307, 311,
     331, 347, 353, 367, 373, 383, 433, 443, 457, 461, 503, 541,
     557, 563, 571, 587, 593, 601, 607, 613, 641, 647, 653, 677,
     727, 733, 751, 821, 823, 853, 857, 877, 881, 941, 947, 971,
     977, 991, 1013, 1033, 1063, 1087, 1091, 1097, 1103, 1117, 1123, 1181,
     1187, 1217, 1223, 1231, 1277, 1283, 1291, 1297, 1301, 1321, 1361, 1367,
     1423, 1427, 1447, 1453, 1481, 1483, 1493, 1543, 1553, 1601, 1607, 1621,
     1657, 1663, 1693, 1741, 1747, 1753, 1777, 1861, 1867, 1901, 1987, 1993,
     2131, 2281, 2287]
    ?_ ?_ n lo hi
  · decide +kernel
  · decide +kernel

lemma inject (n a b : ℕ) (ha : 2*a≤n) (hb : 2*b≤n)
    (h : n-(a+(n%2)*a)=n-(b+(n%2)*b)) : a=b := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e <;> rw [e] at h <;>
    simp only [zero_mul, one_mul] at h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a219966_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n lo _
  by_cases hi : n ≤ 4000000
  · exact band n lo hi
  have hn := Nat.lt_of_not_le hi
  have lower := h₁ n hn
  have upper := h₂ n hn
  by_contra h
  let W := (Finset.Icc 1 (n/2)).filter fun q =>
    q.Prime ∧ (q+6).Prime ∧ IsPrimePow (n-(q+(n%2)*q))
  let U := (Finset.Icc 1 n).filter fun j => IsPrimePow j ∧ ¬j.Prime
  have bound : W.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun q => n-(q+(n%2)*q))
    · intro q hq
      obtain ⟨iq, qp, sp, pw⟩ := Finset.mem_filter.mp hq
      obtain ⟨ql, qu⟩ := Finset.mem_Icc.mp iq
      have e : q+(n%2)*q < n := by
        rcases Nat.mod_two_eq_zero_or_one n with he | he <;> rw [he] <;>
          simp only [zero_mul, one_mul] <;> omega
      change n-(q+(n%2)*q) ∈ U
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, pw, ?_⟩
      intro pp
      exact h ⟨n-(q+(n%2)*q), q, by omega, by omega, pp, qp, sp⟩
    · intro a ha b hb e
      have hqa := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      have hqb := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      exact inject n a b (by omega) (by omega) e
  exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_left 3 bound) upper)) lower

end OMA.R_oeis_a219966_R1_H2_R1_H2_R1_H2_R1_H2_R1
