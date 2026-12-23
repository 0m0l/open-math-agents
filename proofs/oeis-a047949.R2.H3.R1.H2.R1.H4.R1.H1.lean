import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1

-- Credit: @YhuiYin
/-!
An independent finite Goldbach certificate for A047949. This also covers
the even centres in the stated interval. Only 44 prime shifts are needed.
Their union contains each even bit from 108002 through 208000. Read these
bits using the very same geometric series as in the sieve with stride two.

The sieve lemmas are adapted from my A219966 reduction.
Source: https://github.com/lefttosolve2/open-math-agents/pull/299843
-/

namespace OddCentreSieve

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

lemma prime_gcd (p : ℕ) (hp : 1 < p) (g : Nat.gcd p p.sqrt.factorial = 1) : p.Prime := by
  by_contra hn
  have hle := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega : 0 < p) hn)
  have hlt := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp
    (show p.Coprime p.sqrt.factorial from g)
  omega

/-- Bitwise union of the translates of the support of w. -/
def spread (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (w <<< x) ||| spread w xs

lemma unpack {w k : ℕ} {xs : List ℕ} (h : (spread w xs).testBit k = true) :
    ∃ x ∈ xs, ∃ j, k = x+j ∧ w.testBit j = true := by
  induction xs with
  | nil => simp [spread] at h
  | cons x xs ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, ht⟩ | ht
    · exact ⟨x, by simp, k-x, by omega, ht⟩
    · obtain ⟨y, hy, hj⟩ := ih ht
      exact ⟨y, List.mem_cons_of_mem _ hy, hj⟩

lemma even_band (u : ℕ)
    (h : let a := (2^(2*50000)-1)/(2^2-1)
         ((u >>> 108002) &&& a) = a)
    (n : ℕ) (lo : 54000 < n) (hi : n ≤ 104000) : u.testBit (2*n) = true := by
  have ht := hits 2 50000 (n-54001) (by decide) (by omega)
  have e := congrArg (fun b : ℕ => b.testBit (2*(n-54001))) h
  have he : 108002+2*(n-54001) = 2*n := by omega
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, ht, Bool.and_true, he] using e

lemma certify (w : ℕ) (qs : List ℕ)
    (sift : ∀ i, 1 < i → i ≤ 208000 → w.testBit i = true → i.Prime)
    (valid : qs.all (fun q => decide (2 ≤ q ∧ q ≤ 1000 ∧
      Nat.gcd q q.sqrt.factorial = 1)) = true)
    (cov : let a := (2^(2*50000)-1)/(2^2-1)
           ((spread w qs >>> 108002) &&& a) = a)
    (n : ℕ) (lo : 54000 < n) (hi : n ≤ 104000) :
    ∃ m : ℕ, m ≤ n ∧ (n-m).Prime ∧ (n+m).Prime := by
  obtain ⟨q, hq, p, hsum, bit⟩ := unpack (even_band _ cov n lo hi)
  obtain ⟨ql, qu, gq⟩ := of_decide_eq_true (List.all_eq_true.mp valid q hq)
  have pq := prime_gcd q ql gq
  have pp := sift p (by omega) (by omega) bit
  exact ⟨n-q, by omega, by rwa [show n-(n-q)=q by omega], by rwa [show n+(n-q)=p by omega]⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma band (n : ℕ) (lo : 54000 < n) (hi : n ≤ 104000) :
    ∃ m : ℕ, m ≤ n ∧ (n-m).Prime ∧ (n+m).Prime := by
  refine certify _
    [317, 991, 3, 349, 491, 313, 5, 457, 59, 503, 337,
     431, 409, 359, 541, 397, 347, 421, 719, 433, 251, 19,
     683, 31, 677, 499, 701, 73, 353, 139, 977, 43, 461,
     727, 443, 947, 619, 479, 331, 761, 157, 269, 97, 137]
    (sieve 457 208000 · (by decide)) ?_ ?_ n lo hi
  · decide +kernel
  · decide +kernel

end OddCentreSieve

theorem OMA.solution : OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1.H1 := by
  intro n lo hi _ _
  exact OddCentreSieve.band n lo hi
