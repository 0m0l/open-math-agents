import OMAReductions.R_oeis_a005259_R2_H3_R1

-- Credit: @timosachsenberg
-- Prepared with AI assistance. The dyadic and Lucas reduction at the
-- beginning of this file is from PR 283684 by the same contributor.
-- The result AQ.noRationalRoot applies to every degree greater than one.
-- For large denominators the proof uses the coefficients of the putative
-- quotient by 1+bX and finite differences of integer-valued polynomials.
-- For small denominators every possible base-p digit is tested at each
-- prime up to 109. The remaining denominator 4 is excluded separately.

namespace OMA.R_oeis_a005259_R2_H3_R1_H1_R1

open Polynomial Finset OMA.S_oeis_a005259

private def bin (n k : ℕ) := n.choose k * (n+k).choose k
private def fac (k : ℕ) := padicValNat 2 k.factorial
private def v (n k : ℕ) := padicValNat 2 (bin n k)

private lemma bin_ne {n k : ℕ} (h : k ≤ n) : bin n k ≠ 0 :=
  mul_ne_zero (Nat.choose_ne_zero h) (Nat.choose_ne_zero (by omega))

private lemma bin_eq (n k : ℕ) :
    bin n k = (n+k).choose (2*k) * (2*k).choose k := by
  rw [Nat.choose_mul (by omega : k ≤ 2*k), Nat.add_sub_cancel,
      show 2*k-k = k by omega, mul_comm]
  rfl

/-- Legendre's formula at twice the index. -/
private lemma central (k : ℕ) : padicValNat 2 ((2*k).choose k) + fac k = k := by
  have hc := Nat.choose_ne_zero (by omega : k ≤ 2*k)
  have he := Nat.add_choose_mul_factorial_mul_factorial k k
  rw [← two_mul] at he
  have h := congrArg (padicValNat 2) he
  rw [padicValNat.mul (mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      padicValNat.mul hc (Nat.factorial_ne_zero _), padicValNat_factorial_mul] at h
  unfold fac
  omega

private lemma val_eq {n k : ℕ} (hk : k ≤ n) :
    v n k + fac k = k + padicValNat 2 ((n+k).choose (2*k)) := by
  unfold v
  rw [bin_eq, padicValNat.mul (Nat.choose_ne_zero (by omega)) (Nat.choose_ne_zero (by omega))]
  have := central k
  omega

private lemma top (n : ℕ) : v n n + fac n = n := by
  rw [val_eq le_rfl, ← two_mul, Nat.choose_self]
  simp

private lemma penultimate (k : ℕ) : v (k+1) k + fac k = k := by
  rw [val_eq (by omega), show k+1+k = 2*k+1 by omega, Nat.choose_succ_self_right,
      padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

private lemma fac_step (n : ℕ) : fac n = fac (n/2) + n/2 :=
  (padicValNat_mul_div_factorial (p:=2) n).symm.trans (padicValNat_factorial_mul (n/2))

private lemma fac_mono {k n : ℕ} (h : k ≤ n) : fac k ≤ fac n :=
  (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
    (pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial h))

/-- Truncating Legendre after two terms leaves a monotone remainder. -/
private lemma gap {k n : ℕ} (h : k ≤ n) :
    fac k + n/2 + n/4 ≤ fac n + k/2 + k/4 := by
  have h1 := fac_step n
  have h2 := fac_step k
  have h3 := fac_step (n/2)
  have h4 := fac_step (k/2)
  have h5 := fac_mono (show k/2/2 ≤ n/2/2 by omega)
  omega

private lemma strictSum {q : ℚ} (f : ℕ → ℚ) (s : Finset ℕ)
    (hlt : ∀ i ∈ s, padicValRat 2 q < padicValRat 2 (f i))
    (hne : ∑ i ∈ s, f i ≠ 0) : padicValRat 2 q < padicValRat 2 (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [sum_insert ha] at hne ⊢
    have h := hlt a (mem_insert_self ..)
    by_cases hz : ∑ i ∈ s, f i = 0
    · simpa only [hz, add_zero] using h
    exact padicValRat.lt_add_of_lt hne h (ih (fun i hi => hlt i (mem_insert_of_mem hi)) hz)

/-- A sum with a unique term of least 2-adic valuation cannot vanish. -/
private lemma uniqueTerm {n a : ℕ} {x : ℚ} (hx : x ≠ 0) (ha : a ≤ n)
    (hlt : ∀ k ≤ n, k ≠ a → 2 * (v n a : ℤ) + (a:ℤ) * padicValRat 2 x <
      2 * (v n k : ℤ) + (k:ℤ) * padicValRat 2 x) :
    (aperyPoly n).eval x ≠ 0 := by
  let f (k : ℕ) : ℚ := (bin n k : ℚ)^2 * x^k
  have nz (k : ℕ) (hk : k ≤ n) : (bin n k : ℚ) ≠ 0 := by exact_mod_cast bin_ne hk
  have vf (k : ℕ) (hk : k ≤ n) :
      padicValRat 2 (f k) = 2 * (v n k : ℤ) + (k:ℤ) * padicValRat 2 x := by
    unfold f v
    rw [padicValRat.mul (pow_ne_zero _ (nz k hk)) (pow_ne_zero _ hx),
        padicValRat.pow, padicValRat.of_nat, padicValRat.pow]
    norm_num
  have evalEq : (aperyPoly n).eval x = ∑ k ∈ range (n+1), f k := by
    simp only [aperyPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, f, bin,
      Nat.cast_mul, mul_pow]
  rw [evalEq, ← add_sum_erase _ _ (mem_range.mpr (by omega : a < n+1))]
  intro h
  have he := eq_neg_of_add_eq_zero_right h
  have hh : ∑ i ∈ (range (n+1)).erase a, f i ≠ 0 := by
    rw [he]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (nz a ha)) (pow_ne_zero _ hx))
  have hl := strictSum (q := f a) f _ (by
    intro k hk
    obtain ⟨hne, hm⟩ := mem_erase.mp hk
    have hk' := Nat.le_of_lt_succ (mem_range.mp hm)
    rw [vf a ha, vf k hk']
    exact hlt k hk' hne) hh
  rw [he, padicValRat.neg] at hl
  exact (lt_irrefl _ hl)

private lemma topWins {n k : ℕ} (h : k < n) {t : ℤ}
    (ht : t ≤ -3 ∨ (t = -2 ∧ n % 2 = 0) ∨ (t = -1 ∧ n % 4 = 0)) :
    2 * (v n n : ℤ) + (n:ℤ)*t < 2 * (v n k : ℤ) + (k:ℤ)*t := by
  have ht' := top n
  have hk := val_eq h.le
  have hg := gap h.le
  rcases ht with h3 | ⟨rfl,h2⟩ | ⟨rfl,h1⟩
  · have hh : (n:ℤ)*t - (k:ℤ)*t ≤ -3*((n:ℤ)-k) := by
      rw [← sub_mul, mul_comm (-3)]
      exact mul_le_mul_of_nonneg_left h3 (by omega)
    omega
  · omega
  · omega

private lemma nextWins {m k : ℕ} (hm : m % 4 = 0) (h : k ≤ m+1) (hne : k ≠ m) :
    2 * (v (m+1) m : ℤ) + (m:ℤ)*(-1) < 2 * (v (m+1) k : ℤ) + (k:ℤ)*(-1) := by
  have hn := penultimate m
  have hk := val_eq h
  by_cases he : k = m+1
  · subst k
    have hf : fac (m+1) = fac m := by
      rw [fac_step (m+1), fac_step m, show (m+1)/2=m/2 by omega]
    omega
  · have hg := gap (show k ≤ m by omega)
    omega

/-- Rational roots must lie on one of two 2-adic slopes, with the index
residue determining which slopes can occur. -/
theorem rootValuation {n : ℕ} {x : ℚ} (h : (aperyPoly n).eval x = 0) :
    (padicValRat 2 x = -1 ∧ 2 ≤ n % 4) ∨ (padicValRat 2 x = -2 ∧ n % 2 = 1) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [aperyPoly, eval_finsetSum, zero_pow_eq] at h
  have ht : padicValRat 2 x < 0 := by
    by_contra ht
    apply uniqueTerm hx (Nat.zero_le n) _ h
    intro k hk hne
    have hv := val_eq hk
    have hf : fac k < k := padicValNat_factorial_lt_of_ne_zero 2 hne
    have hz : v n 0 = 0 := by simp [v, bin]
    have hn : 0 ≤ (k:ℤ) * padicValRat 2 x :=
      mul_nonneg (by omega) (by omega)
    rw [Nat.cast_zero, zero_mul]
    omega
  by_contra bad
  by_cases hn : padicValRat 2 x = -1 ∧ n % 4 = 1
  · obtain ⟨ht',hn'⟩ := hn
    cases n with
    | zero => omega
    | succ m =>
      apply uniqueTerm hx (Nat.le_succ m) _ h
      intro k hk hne
      rw [ht']
      exact nextWins (by omega) hk hne
  · apply uniqueTerm hx (le_refl n) _ h
    intro k hk hne
    exact topWins (by omega) (by omega)

/-- In particular, every multiple of four is free of rational roots. -/
theorem noRoot_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) (x : ℚ) :
    (aperyPoly n).eval x ≠ 0 := by
  intro he
  have := rootValuation he
  omega


private lemma twiceBin (m : ℕ) :
    2 * bin (m+1) m = (m+1) * bin (m+1) (m+1) := by
  unfold bin
  rw [Nat.choose_self, one_mul, Nat.choose_succ_self_right]
  have h := Nat.add_one_mul_choose_eq (m+1+m) m
  rw [show (m+1+m+1) = m+1+(m+1) by omega] at h
  convert h using 1 <;> ring

/-- After normalization by the last term, the two highest terms sum to
1 - n²t when the denominator is 4t. Every earlier term vanishes modulo 4. -/
theorem fourPart {n : ℕ} {t : ℤ} (hb : 0 < 4*t)
    (he : (aperyPoly n).eval (-1/((4*t:ℤ):ℚ)) = 0)
    (ht : padicValRat 2 (-1/((4*t:ℤ):ℚ)) = -2) : t % 4 = 1 := by
  have hn : n % 2 = 1 := by
    have := rootValuation he
    omega
  cases n with
  | zero => omega
  | succ m =>
    let x : ℚ := -1/((4*t:ℤ):ℚ)
    have hne : ((4*t:ℤ):ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hx : x ≠ 0 := div_ne_zero (by decide) hne
    let f (k : ℕ) : ℚ := (bin (m+1) k : ℚ)^2 * x^k
    have nz (k : ℕ) (hk : k ≤ m+1) : (bin (m+1) k : ℚ) ≠ 0 := by exact_mod_cast bin_ne hk
    have last : f (m+1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (nz _ le_rfl)) (pow_ne_zero _ hx)
    have vf (k : ℕ) (hk : k ≤ m+1) :
        padicValRat 2 (f k) = 2 * (v (m+1) k : ℤ) - 2*k := by
      unfold f v
      rw [padicValRat.mul (pow_ne_zero _ (nz k hk)) (pow_ne_zero _ hx),
          padicValRat.pow, padicValRat.of_nat, padicValRat.pow,
          show padicValRat 2 x = -2 from ht]
      push_cast
      ring
    let z : ℤ := 1 - ((m:ℤ)+1)^2 * t
    have pair : f m + f (m+1) = (z:ℚ) * f (m+1) := by
      have hbin : 2 * (bin (m+1) m : ℚ) = ((m:ℚ)+1) * (bin (m+1) (m+1) : ℚ) := by
        exact_mod_cast twiceBin m
      have hxx : 4 * (t:ℚ) * x = -1 := by
        rw [show 4*(t:ℚ) = ((4*t:ℤ):ℚ) by push_cast; rfl]
        exact mul_div_cancel₀ _ hne
      unfold f z
      push_cast
      rw [pow_succ x m]
      have hbin2 := congrArg (fun y : ℚ => y^2) hbin
      linear_combination (x^m / 4) * hbin2 +
        (((m:ℚ)+1)^2 * (bin (m+1) (m+1) : ℚ)^2 * x^m / 4) * hxx
    have hs : ∑ k ∈ range (m+1+1), f k = 0 := by
      simpa only [aperyPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, f,
        bin, Nat.cast_mul, mul_pow, x] using he
    rw [sum_range_succ, sum_range_succ, add_assoc, pair] at hs
    have hz4 : 4 ∣ z.natAbs := by
      by_cases hz : z = 0
      · simp [hz]
      have hzq : (z:ℚ) ≠ 0 := by exact_mod_cast hz
      have heq := eq_neg_of_add_eq_zero_left hs
      have hsum : ∑ i ∈ range m, f i ≠ 0 := by
        rw [heq]
        exact neg_ne_zero.mpr (mul_ne_zero hzq last)
      have hl := strictSum (q := 2*f (m+1)) f _ (by
        intro k hk
        have hkm := mem_range.mp hk
        rw [padicValRat.mul (by decide) last, show padicValRat 2 2 = 1 from
          by simpa using padicValRat.self (p:=2) (by decide), vf _ le_rfl, vf k (by omega)]
        have h1 := top (m+1)
        have h2 := val_eq (show k ≤ m+1 by omega)
        have h3 := gap (show k ≤ m+1 by omega)
        omega) hsum
      rw [heq, padicValRat.neg, padicValRat.mul hzq last,
          padicValRat.mul (by decide) last, padicValRat.of_int, padicValInt,
          show padicValRat 2 2 = 1 from by simpa using padicValRat.self (p:=2) (by decide)] at hl
      exact (padicValNat_dvd_iff_le (p:=2) (n:=2) (show z.natAbs ≠ 0 by omega)).mpr (by omega)
    have hz : 4 ∣ z := by omega
    obtain ⟨u,hu⟩ : ∃ u : ℤ, (m:ℤ)+1 = 2*u+1 := ⟨(m:ℤ)/2, by omega⟩
    unfold z at hz
    rw [hu] at hz
    have hdiv : 4 ∣ 1-t := by
      obtain ⟨w, hw⟩ := hz
      refine ⟨w + (u^2+u)*t, ?_⟩
      linear_combination hw
    omega

/-- For a rational root -1/b with positive b, the residue of b forces
a corresponding restriction on the index. -/
theorem denominator {n : ℕ} {b : ℤ} (hb : 0 < b)
    (he : (aperyPoly n).eval (-1/(b:ℚ)) = 0) :
    (b % 4 = 2 ∧ 2 ≤ n % 4) ∨ (b % 16 = 4 ∧ n % 2 = 1) := by
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hv : padicValRat 2 (-1/(b:ℚ)) = -(padicValNat 2 b.natAbs : ℤ) := by
    rw [padicValRat.div (by decide) hb', padicValRat.neg, padicValRat.one,
        padicValRat.of_int, padicValInt, zero_sub]
  have hz : b.natAbs ≠ 0 := by omega
  have d1 := padicValNat_dvd_iff_le (p := 2) (n := 1) hz
  have d2 := padicValNat_dvd_iff_le (p := 2) (n := 2) hz
  norm_num at d1 d2
  rcases rootValuation he with ⟨ht,hn⟩ | ⟨ht,hn⟩
  · exact Or.inl ⟨by omega,hn⟩
  · obtain ⟨t,rfl⟩ : 4 ∣ b := by omega
    have := fourPart hb he ht
    exact Or.inr ⟨by omega,hn⟩

/- The single-digit Lucas lemma and the block summation below are adapted
from teamwong111's oeis-a005259.R3. We use reciprocal polynomials to avoid
division at primes dividing b, and treat both possible carry cases. -/
private theorem choose_lucas_pair {q : ℕ} (hq : q.Prime) (d e i j : ℕ) (he : e < q) (hj : j < q) :
      ((d*q+e).choose (i*q+j) : ZMod q) = e.choose j * d.choose i := by
    let : Fact q.Prime := ⟨hq⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := d*q+e) (k := i*q+j) (p := q)
    have A := (ZMod.natCast_eq_natCast_iff ..).mpr h
    simpa [Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt he, Nat.div_eq_of_lt hj,
      Nat.add_comm (_*q), Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hj] using A

/-- Reciprocal evaluation over a finite field, allowing y = 0. -/
private def revEval (p : ℕ) [NeZero p] (n : ℕ) (y : ZMod p) : ZMod p :=
  ∑ k ∈ range (n+1), (bin n k : ZMod p)^2 * y^(n-k)

private theorem lucasStep {p : ℕ} [Fact p.Prime] (a b : ℕ) (hb : b < p) (y : ZMod p) :
    revEval p (a*p+b) y = revEval p a y * revEval p b y := by
  have hp : p.Prime := Fact.out
  let T (n k : ℕ) := (bin n k : ZMod p)^2 * y^(n-k)
  have ht (i j : ℕ) (hi : i ≤ a) (hj : j < p) :
      T (a*p+b) (i*p+j) = T a i * T b j := by
    simp only [T, bin, Nat.cast_mul]
    rw [choose_lucas_pair hp _ _ _ _ hb hj]
    by_cases hjb : j ≤ b
    · by_cases h : b+j < p
      · have ht : a*p+b-(i*p+j) = p*(a-i)+(b-j) := by
          rw [Nat.mul_sub, mul_comm p a, mul_comm p i]
          have := Nat.mul_le_mul_right p hi
          omega
        rw [show a*p+b+(i*p+j) = (a+i)*p+(b+j) by ring,
            choose_lucas_pair hp _ _ _ _ h hj, ht, pow_add, pow_mul, ZMod.pow_card]
        ring
      · have hc : b+j-p < p := by omega
        have hzero : (b+j-p).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hsmall : ((b+j).choose j : ZMod p) = 0 := by
          have hd := choose_lucas_pair hp 1 (b+j-p) 0 j hc hj
          rw [zero_mul, zero_add, show 1*p+(b+j-p) = b+j by rw [one_mul]; omega,
              hzero, Nat.cast_zero, zero_mul] at hd
          exact hd
        rw [show a*p+b+(i*p+j) = (a+i+1)*p+(b+j-p) by rw [Nat.succ_mul, Nat.add_mul]; omega,
            choose_lucas_pair hp _ _ _ _ hc hj, hzero, hsmall]
        simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : b < j)]
  have blocks (z : ℕ) : (∑ k ∈ range (z*p), T (a*p+b) k) =
      ∑ i ∈ range z, ∑ j ∈ range p, T (a*p+b) (i*p+j) := by
    induction z with
    | zero => simp
    | succ z ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
  have trunc (d m : ℕ) (hle : d+1 ≤ m) :
      (∑ k ∈ range m, T d k) = ∑ k ∈ range (d+1), T d k := by
    symm
    apply sum_subset (range_mono hle)
    intro k _ h
    have hu : d < k := by simpa [mem_range] using h
    simp [T, bin, Nat.choose_eq_zero_of_lt hu]
  change (∑ k ∈ range (a*p+b+1), T (a*p+b) k) =
    (∑ i ∈ range (a+1), T a i) * (∑ j ∈ range (b+1), T b j)
  rw [← trunc (a*p+b) ((a+1)*p) (by rw [Nat.succ_mul]; omega), blocks, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← trunc b p (by omega), mul_sum]
  apply sum_congr rfl
  intro j hj
  exact ht _ _ (Nat.le_of_lt_succ (mem_range.mp hi)) (mem_range.mp hj)

private theorem digitZero {p : ℕ} [Fact p.Prime] (n : ℕ) (y : ZMod p)
    (h : revEval p n y = 0) : ∃ i < n, revEval p (n / p^i % p) y = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp : p.Prime := Fact.out
    by_cases hn : n = 0
    · subst n
      simp [revEval, bin] at h
    have hl := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    have hs := lucasStep (n/p) (n%p) (Nat.mod_lt n hp.pos) y
    rw [Nat.div_add_mod' n p, h] at hs
    rcases mul_eq_zero.mp hs.symm with ha | hb
    · obtain ⟨i,hi,hz⟩ := ih _ hl ha
      exact ⟨i+1, by omega, by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hz⟩
    · exact ⟨0, by omega, by simpa using hb⟩

private theorem clearRoot {n : ℕ} {b : ℤ} (hb : 0 < b)
    (he : (aperyPoly n).eval (-1/(b:ℚ)) = 0) :
    (∑ k ∈ range (n+1), (bin n k : ℤ)^2 * (-b)^(n-k)) = 0 := by
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have h : (∑ k ∈ range (n+1), (bin n k : ℚ)^2 * (-1/(b:ℚ))^k) = 0 := by
    simpa only [aperyPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, bin,
      Nat.cast_mul, mul_pow] using he
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [← mul_zero ((-(b:ℚ))^n), ← h, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have hx : (-(b:ℚ))^n * (-1/(b:ℚ))^k = (-(b:ℚ))^(n-k) := by
    have h1 : (-(b:ℚ))*(-1/(b:ℚ)) = 1 := by
      rw [neg_div, neg_mul_neg, mul_one_div, div_self hb']
    calc
      _ = ((-(b:ℚ))^(n-k) * (-(b:ℚ))^k) * (-1/(b:ℚ))^k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      _ = _ := by rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
  rw [mul_left_comm ((-(b:ℚ))^n), hx]

/-- Every prime gives a necessary digit test, even when it divides b. -/
theorem rootDigit {n : ℕ} {b : ℤ} (hb : 0 < b)
    (he : (aperyPoly n).eval (-1/(b:ℚ)) = 0) (p : ℕ) [Fact p.Prime] :
    ∃ i < n, revEval p (n / p^i % p) (-(b : ZMod p)) = 0 := by
  apply digitZero
  have h := congrArg (Int.castRingHom (ZMod p)) (clearRoot hb he)
  simp only [map_sum, map_mul, map_pow, map_neg, map_natCast, map_zero] at h
  exact h

/-- The base-11 alphabet {0, 2, 3} rules out every positive denominator. -/
theorem baseEleven {n : ℕ}
    (hd : ∀ i < n, let d := n / 11^i % 11; d = 0 ∨ d = 2 ∨ d = 3)
    {b : ℤ} (hb : 0 < b) : (aperyPoly n).eval (-1/(b:ℚ)) ≠ 0 := by
  intro he
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨i,hi,hz⟩ := rootDigit hb he 11
  have hn : ∀ y : ZMod 11, revEval 11 0 y ≠ 0 ∧ revEval 11 2 y ≠ 0 ∧ revEval 11 3 y ≠ 0 := by
    decide +kernel
  specialize hn (-(b:ZMod 11))
  rcases hd i hi with h | h | h
  · rw [h] at hz
    exact hn.1 hz
  · rw [h] at hz
    exact hn.2.1 hz
  · rw [h] at hz
    exact hn.2.2 hz

/-- A denominator with exactly one factor of 2 requires n ≡ 2 or 3 modulo 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p r : ℕ, p.Prime → n ≠ p^(r+1)) →
    (∀ r : ℕ, n ≠ 3*11^r) → 2 ≤ n % 4 →
    ∀ b : ℤ, 0 < b → b % 4 = 2 → b ∣ ((2*n).choose n : ℤ)^2 →
      (∀ (p : ℕ) [Fact p.Prime], p < n → ∃ i < n,
        let d := n / p^i % p
        (∑ k ∈ Finset.range (d+1), ((d.choose k * (d+k).choose k : ℕ) : ZMod p)^2 *
          (-(b : ZMod p))^(d-k)) = 0) →
      (OMA.S_oeis_a005259.aperyPoly n).eval (-1/(b:ℚ)) ≠ 0

/-- The second case has odd index and denominator congruent to 4 modulo 16. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p r : ℕ, p.Prime → n ≠ p^(r+1)) →
    (∀ r : ℕ, n ≠ 3*11^r) → n % 2 = 1 →
    ∀ b : ℤ, 0 < b → b % 16 = 4 → b ∣ ((2*n).choose n : ℤ)^2 →
      (∀ (p : ℕ) [Fact p.Prime], p < n → ∃ i < n,
        let d := n / p^i % p
        (∑ k ∈ Finset.range (d+1), ((d.choose k * (d+k).choose k : ℕ) : ZMod p)^2 *
          (-(b : ZMod p))^(d-k)) = 0) →
      (OMA.S_oeis_a005259.aperyPoly n).eval (-1/(b:ℚ)) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a005259_R2_H3_R1.H1 := by
  intro h₁ h₂ n hn hp he b hb _ hd hroot
  rcases denominator hb hroot with ⟨hb₁,hn₁⟩ | ⟨hb₂,hn₂⟩
  · exact h₁ n hn hp he hn₁ b hb hb₁ hd (fun p _ _ => rootDigit hb hroot p) hroot
  · exact h₂ n hn hp he hn₂ b hb hb₂ hd (fun p _ _ => rootDigit hb hroot p) hroot

end OMA.R_oeis_a005259_R2_H3_R1_H1_R1

/- Prime -/
section
namespace AperyNext

open Polynomial Finset OMA.S_oeis_a005259 OMA.R_oeis_a005259_R2_H3_R1_H1_R1
/- A missing carry locates a large prime power dividing an odd number
just below 2n. We compare only the second binomial in each coefficient. -/

private lemma higherSum {p : ℕ} [Fact p.Prime] {q : ℚ} (f : ℕ → ℚ) (s : Finset ℕ)
    (hlt : ∀ i ∈ s, padicValRat p q < padicValRat p (f i))
    (hne : ∑ i ∈ s, f i ≠ 0) : padicValRat p q < padicValRat p (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [sum_insert ha] at hne ⊢
    have h := hlt a (mem_insert_self ..)
    by_cases hz : ∑ i ∈ s, f i = 0
    · simpa only [hz, add_zero] using h
    exact padicValRat.lt_add_of_lt hne h (ih (fun i hi => hlt i (mem_insert_of_mem hi)) hz)

private lemma lowerTerm {p : ℕ} [Fact p.Prime] {b n : ℕ} (hb : 0 < b)
    (he : (aperyPoly n).eval (-1/(b:ℚ)) = 0) :
    ∃ k < n, (n-k)*padicValNat p b + 2*padicValNat p ((n+k).choose k)
      ≤ 2*padicValNat p ((n+n).choose n) := by
  let x : ℚ := -1/(b:ℚ)
  let f (k : ℕ) := ((n.choose k:ℚ)^2 * ((n+k).choose k:ℚ)^2) * x^k
  have hn : (b:ℚ) ≠ 0 := by positivity
  have hx : x ≠ 0 := div_ne_zero (by decide) hn
  have hv : padicValRat p x = -(padicValNat p b:ℤ) := by
    unfold x
    rw [padicValRat.div (by decide) hn, padicValRat.neg, padicValRat.one,
        padicValRat.of_nat, zero_sub]
  have hw (k : ℕ) (hk : k ≤ n) : f k ≠ 0 ∧ padicValRat p (f k) =
      2 * (padicValNat p (n.choose k):ℤ) + 2 * (padicValNat p ((n+k).choose k):ℤ)
        - k * (padicValNat p b:ℤ) := by
    have h1 : (n.choose k:ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hk
    have h2 : ((n+k).choose k:ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (by omega : k ≤ n+k)
    have h12 := mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)
    refine ⟨mul_ne_zero h12 (pow_ne_zero k hx),?_⟩
    unfold f
    rw [padicValRat.mul h12 (pow_ne_zero _ hx), padicValRat.mul (pow_ne_zero _ h1)
        (pow_ne_zero _ h2), padicValRat.pow, padicValRat.pow, padicValRat.pow, hv,
        padicValRat.of_nat, padicValRat.of_nat]
    push_cast
    ring
  have hz : (∑ k ∈ range n, f k) + f n = 0 := by
    rw [← sum_range_succ f n]
    simpa only [aperyPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, f,x] using he
  have hs := eq_neg_of_add_eq_zero_left hz
  have hfn := hw n le_rfl
  by_contra bad
  have hh := higherSum (p:=p) (q:=f n) f (range n) (by
    intro k hk
    have hkn := mem_range.mp hk
    have hc : 2*padicValNat p ((n+n).choose n) <
        (n-k)*padicValNat p b + 2*padicValNat p ((n+k).choose k) :=
      lt_of_not_ge (fun h => bad ⟨k,hkn,h⟩)
    have hl := Nat.mul_le_mul_right (padicValNat p b) hkn.le
    rw [Nat.sub_mul] at hc
    rw [hfn.2,(hw k hkn.le).2,Nat.choose_self,padicValNat_one_right]
    omega) (by rw [hs]; exact neg_ne_zero.mpr hfn.1)
  rw [hs, padicValRat.neg] at hh
  exact lt_irrefl _ hh

private lemma carryGap {q n k : ℕ} (hq : 0 < q) (hk : k < n)
    (hu : q ≤ n%q+n%q) (hl : k%q + n%q < q) :
    (2*n)%q < n-k ∧ (2*n)%q = 2*(n%q)-q := by
  have ha := Nat.mod_lt n hq
  have he : (2*n)%q = 2*(n%q)-q := by
    rw [two_mul, Nat.add_mod, Nat.mod_eq_sub_mod hu, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsub : n%q < n-k + k%q ∨ n%q = n-k + k%q := by
    have hm := Nat.mod_le (n-k + k%q) q
    rw [Nat.add_mod_mod, Nat.sub_add_cancel hk.le] at hm
    omega
  omega

/-- A necessary condition for every odd prime power q dividing the
denominator. Some r satisfies q^r ∣ 2n+1-2r, with 1 ≤ 2r ≤ n. -/
theorem primePowerWindow {n b p e : ℕ} (hb : 0 < b)
    (he : (aperyPoly n).eval (-1/(b:ℚ)) = 0) (hp : p.Prime) (ho : p ≠ 2)
    (hepos : 0 < e) (hd : p^e ∣ b) :
    ∃ r : ℕ, 0 < r ∧ 2*r ≤ n ∧ (p^e)^r ∣ 2*n+1-2*r := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := (padicValNat_dvd_iff_le (p:=p) hb.ne').mp hd
  obtain ⟨k,hk,hval⟩ := lowerTerm (p:=p) hb he
  let L := Nat.log p (n+n) + 1
  let A := (Ico 1 L).filter (fun i => p^i ≤ n%p^i + n%p^i)
  let B := (Ico 1 L).filter (fun i => p^i ≤ k%p^i + n%p^i)
  have hA : padicValNat p ((n+n).choose n) = A.card :=
    padicValNat_choose' (by unfold L; omega)
  have hB : padicValNat p ((n+k).choose k) = B.card :=
    padicValNat_choose' (by unfold L; have := Nat.log_mono_right (b:=p) (by omega : n+k≤n+n); omega)
  rw [hA,hB] at hval
  have hc := card_sdiff_add_card_inter A B
  have hle : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
  have hbig : (n-k)*e ≤ 2*(A \ B).card := by
    have := Nat.mul_le_mul_left (n-k) hv
    omega
  have hpos := Nat.mul_pos (show 0<n-k by omega) hepos
  have hx : ∃ i ∈ A \ B, (A \ B).card ≤ i := by
    by_contra bad
    have hsub : A \ B ⊆ Ico 1 (A \ B).card := by
      intro i hi
      have hi' := (mem_filter.mp (mem_sdiff.mp hi).1).1
      exact mem_Ico.mpr ⟨(mem_Ico.mp hi').1, lt_of_not_ge (fun h => bad ⟨i,hi,h⟩)⟩
    have ha := card_le_card hsub
    rw [Nat.card_Ico] at ha
    omega
  obtain ⟨i,hi,hci⟩ := hx
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  obtain ⟨hil,hc1⟩ := mem_filter.mp hia
  have hc2 : k%p^i+n%p^i < p^i := lt_of_not_ge (fun h => hib (mem_filter.mpr ⟨hil,h⟩))
  obtain ⟨hnear,hform⟩ := carryGap (pow_pos hp.pos i) hk hc1 hc2
  have hodd : p^i % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two ho).pow)
  let r := ((2*n)%p^i+1)/2
  have hr : 2*r = (2*n)%p^i + 1 := by unfold r; omega
  refine ⟨r,by omega,by omega,?_⟩
  rw [← pow_mul, show 2*n+1-2*r=2*n-(2*n)%p^i by omega]
  have hh : e*r ≤ i := by
    have ha := Nat.mul_le_mul_right e (show 2*r ≤ n-k by omega)
    rw [mul_assoc, mul_comm r e] at ha
    omega
  exact (pow_dvd_pow p hh).trans (Nat.dvd_sub_mod _)
end AperyNext
end

/- CheckTree -/
section
namespace AperyNext
def tile (p x k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) x (fun j y =>
    if (p <<< j) ≤ 100000 then y ||| (y <<< (p <<< j)) else y) k

def offsets (q r : ℕ) : ℕ :=
  let v := q^r
  if v ≤ 200000 ∧ (2*r-2)%q ≠ 0 then tile v (1 <<< ((v+2*r-1)/2)) 17 else 0

def choices (q count : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j y => y ||| offsets q (j+2)) count

def leaf (m a : ℕ) : Bool :=
  if 200000*a < 134217728 then true else
    (m >>> ((134217727 / a + 1) / 2 + 1)) == 0

def walk (size : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) leaf
    (fun j recFn m a =>
      let q := 2*j+3
      let hit := m &&& choices q 10
      recFn m a && (hit == 0 || recFn hit (Nat.lcm a q))) size

def full : ℕ := (1 <<< 100001) - 1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem verified : walk 223 full 1 := by decide +kernel

end AperyNext
end

/- Bound -/
section
namespace AperyNext

open Polynomial Finset OMA.S_oeis_a005259 OMA.R_oeis_a005259_R2_H3_R1_H1_R1

private lemma tileHit {a p k t : ℕ} (ht : t < 2^k) (ha : a+p*t ≤ 100000) :
    (tile p (1 <<< a) k).testBit (a+p*t) := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by norm_num at ht; omega
    subst t
    change (1 <<< a : ℕ).testBit (a+p*0) = true
    simp [Nat.testBit_shiftLeft]
  | succ k ih =>
    change (if (p <<< k) ≤ 100000 then tile p (1 <<< a) k |||
        (tile p (1 <<< a) k <<< (p <<< k)) else tile p (1 <<< a) k).testBit (a+p*t) = true
    by_cases h : t < 2^k
    · split
      · rw [Nat.testBit_or, ih h ha]; rfl
      · exact ih h ha
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [hu,Nat.mul_add] at ha ⊢
    rw [pow_succ] at ht
    have hu' : u < 2^k := by omega
    rw [Nat.shiftLeft_eq p k, if_pos (by omega), Nat.testBit_or, Bool.or_eq_true]
    right
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
    refine ⟨decide_eq_true (by omega), ?_⟩
    rw [show a+(p*2^k+p*u)-p*2^k = a+p*u by omega]
    exact ih hu' (by omega)

private lemma pickOffset {q r k n : ℕ} (hl : 2 ≤ r) (hu : r < k+2)
    (ht : (offsets q r).testBit n) : (choices q k).testBit n := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (choices q k ||| offsets q (k+2)).testBit n = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases h : r=k+2
    · exact .inr (h ▸ ht)
    exact .inl (ih (by omega))

/-- The mask for q covers every index where the prime power condition
can hold outside the leading factor 2n-1. -/
private lemma choiceHit {n q r : ℕ} (hn : n ≤ 100000) (hq : 3 ≤ q) (ho : Odd q)
    (hr : 0 < r) (hs : 2*r ≤ n) (hd : q^r ∣ 2*n+1-2*r) (h1 : ¬q ∣ 2*n-1) :
    q ≤ 447 ∧ (choices q 10).testBit n := by
  have he : ¬ q ∣ 2*r-2 := by
    intro h
    apply h1
    rw [show 2*n-1=(2*n+1-2*r)+(2*r-2) by omega]
    exact dvd_add ((dvd_pow_self _ hr.ne').trans hd) h
  have hl : 2 ≤ r := by
    by_contra bad
    have : r = 1 := by omega
    simp [this] at he
  have hv := Nat.le_of_dvd (show 0<2*n+1-2*r by omega) hd
  have hj : q^r ≤ 200000 := by omega
  have hx : r < 12 := by
    by_contra bad
    have hw : 3^12 ≤ q^r :=
      (Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    norm_num at hw
    omega
  have hq' : q ≤ 447 := by
    by_contra bad
    have hw : 448^2 ≤ q^r :=
      (Nat.pow_le_pow_left (by omega : 448 ≤ q) _).trans (Nat.pow_le_pow_right (by omega) hl)
    norm_num at hw
    omega
  refine ⟨hq',pickOffset (r:=r) hl hx ?_⟩
  have hm : (2*r-2)%q ≠ 0 := fun h => he (Nat.dvd_of_mod_eq_zero h)
  simp only [offsets, if_pos (And.intro hj hm)]
  obtain ⟨u,hu⟩ := hd
  have hodd : Odd u := by
    have h : (q^r*u)%2 = 1 := by omega
    rw [Nat.mul_mod, Nat.odd_iff.mp ho.pow, one_mul,Nat.mod_mod] at h
    exact Nat.odd_iff.mpr h
  obtain ⟨t,ht⟩ := hodd
  rw [ht, Nat.mul_add, Nat.mul_one, show q^r*(2*t) = 2*(q^r*t) by ring] at hu
  have hn' : n = (q^r+2*r-1)/2+q^r*t := by omega
  rw [hn']
  apply tileHit _ (by omega)
  have := Nat.le_mul_of_pos_left t (pow_pos (by omega : 0<q) r)
  norm_num
  omega

private lemma leafBound {n a m : ℕ} (hn : n ≤ 100000) (hi : m.testBit n)
    (hc : leaf m a) : (2*n-1)*a ≤ 134217727 := by
  unfold leaf at hc
  split at hc
  · have := Nat.mul_le_mul_right a (show 2*n-1 ≤ 200000 by omega)
    omega
  · have he := beq_iff_eq.mp hc
    let j := (134217727 / a + 1) / 2 + 1
    have hj : n < j := by
      by_contra bad
      have hh := Nat.testBit_shiftRight (i:=j) (j:=n-j) m
      rw [show j+(n-j)=n by omega, hi] at hh
      change m >>> j = 0 at he
      rw [he,Nat.zero_testBit] at hh
      contradiction
    exact Nat.mul_le_of_le_div _ _ _ (by unfold j at hj; generalize 134217727 / a = t at hj ⊢; omega)

private lemma walkBound {n s a m : ℕ} (hn : n ≤ 100000) (hi : m.testBit n)
    (ha : 0 < a) (hc : walk s m a) :
    ∃ z, 0 < z ∧ a ∣ z ∧ (2*n-1)*z ≤ 134217727 ∧
      ∀ j < s, (choices (2*j+3) 10).testBit n → 2*j+3 ∣ z := by
  induction s generalizing a m with
  | zero => exact ⟨a,ha,dvd_refl _,leafBound hn hi hc,by intro j hj;omega⟩
  | succ s ih =>
    let q := 2*s+3
    let mask := m &&& choices q 10
    change (walk s m a && (mask == 0 || walk s mask (Nat.lcm a q))) = true at hc
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hc
    by_cases h : (choices q 10).testBit n
    · have hbit : mask.testBit n := by unfold mask; rw [Nat.testBit_and, hi, h]; rfl
      have hs : walk s mask (Nat.lcm a q) := by
        rcases Bool.or_eq_true_iff.mp h1 with hz | hz
        · rw [beq_iff_eq.mp hz,Nat.zero_testBit] at hbit; contradiction
        exact hz
      obtain ⟨z,hz,hz1,hz2,hh⟩ := ih hbit (Nat.lcm_pos ha (by unfold q;omega)) hs
      refine ⟨z,hz,(Nat.dvd_lcm_left a q).trans hz1,hz2,?_⟩
      intro j hj hj'
      by_cases he : j=s
      · subst j; exact (Nat.dvd_lcm_right a q).trans hz1
      exact hh j (by omega) hj'
    · obtain ⟨z,hz,hz1,hz2,hh⟩ := ih hi ha h0
      refine ⟨z,hz,hz1,hz2,?_⟩
      intro j hj hj'
      by_cases he : j=s
      · subst j; exact (h hj').elim
      exact hh j (by omega) hj'

/-- The mask check gives a divisibility bound for all possible denominators.
The only property of the polynomial used here is the prime power condition
together with the 2-adic restriction. -/
theorem finiteUpper (hw : walk 223 full 1) {n b : ℕ} (hn : 1 < n) (hu : n ≤ 100000)
    (hb : 0 < b) (he : (aperyPoly n).eval (-1/(b:ℚ)) = 0) : b < 536870912 := by
  have hi : full.testBit n := by
    unfold full
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨z,hz,_,hbound,hzq⟩ := walkBound hu hi (by decide : 0<1) hw
  have hd : b ∣ 4 * ((2*n-1)*z) := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p e hp hd
    by_cases h0 : e = 0
    · simp [h0]
    by_cases ht : p = 2
    · subst p
      have hh : (aperyPoly n).eval (-1/((b:ℤ):ℚ)) = 0 := by simpa using he
      have h := denominator (b := b) (by omega) hh
      have he2 : e ≤ 2 := by
        by_contra bad
        have h8 : 8 ∣ b := (pow_dvd_pow 2 (show 3 ≤ e by omega)).trans hd
        omega
      exact dvd_mul_of_dvd_left (show 2^e ∣ 4 from pow_dvd_pow 2 he2) _
    have hq := primePowerWindow hb he hp ht (by omega) hd
    obtain ⟨r, hr, hs, hd'⟩ := hq
    apply dvd_mul_of_dvd_right
    by_cases h1 : p^e ∣ 2*n-1
    · exact dvd_mul_of_dvd_left h1 _
    have hp' : 3 ≤ p := by have := hp.two_le; omega
    have hpe : 3 ≤ p^e :=
      hp'.trans (by simpa using (Nat.pow_le_pow_right hp.pos (show 1≤e by omega)))
    have ho : Odd (p^e) := (hp.odd_of_ne_two ht).pow
    obtain ⟨hq1, hq2⟩ := choiceHit hu hpe ho hr hs hd' h1
    have hmod := Nat.odd_iff.mp ho
    have hrepr : 2*((p^e-3)/2)+3=p^e := by omega
    apply dvd_mul_of_dvd_right
    have h := hzq ((p^e-3)/2) (by omega)
    rw [hrepr] at h
    exact h hq2
  have hb' := Nat.le_of_dvd (show 0<4*((2*n-1)*z) from Nat.mul_pos
    (by decide) (Nat.mul_pos (by omega) hz)) hd
  omega
end AperyNext
end

/- Dyad -/
section
namespace AperyNext

open Polynomial Finset OMA.S_oeis_a005259 OMA.R_oeis_a005259_R2_H3_R1_H1_R1
private def bin (n k : ℕ) := n.choose k * (n+k).choose k
private def fac (k : ℕ) := padicValNat 2 k.factorial
private def v (n k : ℕ) := padicValNat 2 (bin n k)

private lemma bin_ne {n k : ℕ} (h : k ≤ n) : bin n k ≠ 0 :=
  mul_ne_zero (Nat.choose_ne_zero h) (Nat.choose_ne_zero (by omega))

private lemma bin_eq (n k : ℕ) :
    bin n k = (n+k).choose (2*k) * (2*k).choose k := by
  rw [Nat.choose_mul (by omega : k ≤ 2*k), Nat.add_sub_cancel,
      show 2*k-k = k by omega, mul_comm]
  rfl

/-- Legendre's formula at twice the index. -/
private lemma central (k : ℕ) : padicValNat 2 ((2*k).choose k) + fac k = k := by
  have hc := Nat.choose_ne_zero (by omega : k ≤ 2*k)
  have he := Nat.add_choose_mul_factorial_mul_factorial k k
  rw [← two_mul] at he
  have h := congrArg (padicValNat 2) he
  rw [padicValNat.mul (mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      padicValNat.mul hc (Nat.factorial_ne_zero _), padicValNat_factorial_mul] at h
  unfold fac
  omega

private lemma val_eq {n k : ℕ} (hk : k ≤ n) :
    v n k + fac k = k + padicValNat 2 ((n+k).choose (2*k)) := by
  unfold v
  rw [bin_eq, padicValNat.mul (Nat.choose_ne_zero (by omega)) (Nat.choose_ne_zero (by omega))]
  have := central k
  omega

private lemma top (n : ℕ) : v n n + fac n = n := by
  rw [val_eq le_rfl, ← two_mul, Nat.choose_self]
  simp

private lemma fac_step (n : ℕ) : fac n = fac (n/2) + n/2 :=
  (padicValNat_mul_div_factorial (p:=2) n).symm.trans (padicValNat_factorial_mul (n/2))

private lemma fac_mono {k n : ℕ} (h : k ≤ n) : fac k ≤ fac n :=
  (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
    (pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial h))
private lemma strictSum {q : ℚ} (f : ℕ → ℚ) (s : Finset ℕ)
    (hlt : ∀ i ∈ s, padicValRat 2 q < padicValRat 2 (f i))
    (hne : ∑ i ∈ s, f i ≠ 0) : padicValRat 2 q < padicValRat 2 (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [sum_insert ha] at hne ⊢
    have h := hlt a (mem_insert_self ..)
    by_cases hz : ∑ i ∈ s, f i = 0
    · simpa only [hz, add_zero] using h
    exact padicValRat.lt_add_of_lt hne h (ih (fun i hi => hlt i (mem_insert_of_mem hi)) hz)

private lemma twiceBin (m : ℕ) :
    2 * bin (m+1) m = (m+1) * bin (m+1) (m+1) := by
  unfold bin
  rw [Nat.choose_self, one_mul, Nat.choose_succ_self_right]
  have h := Nat.add_one_mul_choose_eq (m+1+m) m
  rw [show (m+1+m+1) = m+1+(m+1) by omega] at h
  convert h using 1 <;> ring

private lemma fsplit {m k : ℕ} (h : k ≤ m) :
    padicValNat 2 (m.choose k) + fac k + fac (m-k) = fac m := by
  have ha := congrArg (padicValNat 2) (Nat.choose_mul_factorial_mul_factorial h)
  rw [padicValNat.mul (mul_ne_zero (Nat.choose_ne_zero h) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _), padicValNat.mul (Nat.choose_ne_zero h)
    (Nat.factorial_ne_zero _)] at ha
  exact ha

private lemma vfac {n k : ℕ} (h : k ≤ n) :
    v n k + fac k + fac k + fac (n-k) = fac (n+k) := by
  have hv := fsplit (Nat.le_add_left k n)
  rw [Nat.add_sub_cancel] at hv
  have hw := fsplit h
  unfold v bin
  rw [padicValNat.mul (Nat.choose_ne_zero h) (Nat.choose_ne_zero (by omega))]
  omega

private lemma fprev {m : ℕ} (h : 0 < m) :
    fac m = padicValNat 2 m + fac (m-1) := by
  cases m with
  | zero => omega
  | succ a =>
    unfold fac
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    rfl

private lemma vodd {n : ℕ} (h : n%2=1) : padicValNat 2 n = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

private lemma vtwo {n : ℕ} (h : n%4=2) : padicValNat 2 n = 1 := by
  have h1 := padicValNat_dvd_iff_le (p:=2) (n:=1) (show n ≠ 0 by omega)
  have h2 := padicValNat_dvd_iff_le (p:=2) (n:=2) (show n ≠ 0 by omega)
  norm_num at h1 h2
  omega

/-- At odd n=m+1 with m twice an odd number the first unpaired
minimum is at k=m-2. The term at k=m-1 lies strictly above it. -/
private lemma edge {m : ℕ} (hm : m%4 = 2) :
    v (m+1) (m-2) + fac (m+1) = m-2+1 ∧
    v (m+1) (m-1) + fac (m+1) = m-1+2 := by
  have hp := vfac (n:=m+1) (k:=m-2) (by omega)
  have hq := vfac (n:=m+1) (k:=m-1) (by omega)
  rw [show m+1-(m-2)=3 by omega, show m+1+(m-2)=2*m-1 by omega,
      show fac 3 = 1 from by rw [fprev (by decide : 0 < 3), vodd (by decide)]; norm_num [fac, Nat.factorial, padicValNat_self],
      fac_step (2*m-1), show (2*m-1)/2=m-1 by omega] at hp
  rw [show m+1-(m-1)=2 by omega, show m+1+(m-1)=2*m by omega,
      show fac 2 = 1 from by norm_num [fac, Nat.factorial, padicValNat_self],
      fac_step (2*m), show 2*m/2=m by omega] at hq
  have h1 := fprev (show 0 < m by omega)
  have h2 := fprev (show 0 < m-1 by omega)
  have h3 := fprev (show 0 < m+1 by omega)
  rw [vtwo hm] at h1
  rw [vodd (by omega), show m-1-1=m-2 by omega] at h2
  rw [vodd (by omega), Nat.add_sub_cancel] at h3
  omega

private lemma dominant {a b : ℚ} (ha : a ≠ 0)
    (h : b ≠ 0 → padicValRat 2 a < padicValRat 2 b) :
    a + b ≠ 0 ∧ padicValRat 2 (a+b) = padicValRat 2 a := by
  by_cases hb : b = 0
  · simpa [hb] using ha
  have hne : a + b ≠ 0 := by
    intro he
    have hu := h hb
    rw [eq_neg_of_add_eq_zero_left he, padicValRat.neg] at hu
    exact (lt_irrefl _ hu)
  exact ⟨hne, padicValRat.add_eq_of_lt hne ha hb (h hb)⟩

/- The valuation of the sum after subtracting the linear dependence on t.
For m divisible by four the top pair wins. For m twice an odd number the
term at m-2 wins instead. -/
set_option maxHeartbeats 1300000 in
private lemma remainderVal {m : ℕ} (hm : 0 < m) (hev : m%2=0)
    (f : ℕ → ℚ) (hf : ∀ k ≤ m+1, f k ≠ 0)
    (vf : ∀ k ≤ m+1, padicValRat 2 (f k) = 2 * (v (m+1) k : ℤ) - 2*k) :
    let a := (1-((m:ℚ)+1)^2)*f (m+1) + ∑ k ∈ range m, f k
    a ≠ 0 ∧ padicValRat 2 a = padicValRat 2 (f (m+1)) + padicValNat 2 m + 1 := by
  let c := (1-((m:ℚ)+1)^2)*f (m+1)
  have hc : c = -((m:ℚ)*((m+2:ℕ):ℚ))*f (m+1) := by unfold c; push_cast; ring
  have hn : (m:ℚ) ≠ 0 := by positivity
  have hn' : ((m+2:ℕ):ℚ) ≠ 0 := by positivity
  have hcn : c ≠ 0 := by rw [hc]; exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn hn')) (hf _ le_rfl)
  have vc : padicValRat 2 c = padicValRat 2 (f (m+1)) +
      padicValNat 2 m + padicValNat 2 (m+2) := by
    rw [hc, padicValRat.mul (neg_ne_zero.mpr (mul_ne_zero hn hn')) (hf _ le_rfl),
      padicValRat.neg, padicValRat.mul hn hn', padicValRat.of_nat, padicValRat.of_nat]
    ring
  have ht := top (m+1)
  have hfm : fac (m+1) = padicValNat 2 m + fac (m-1) := by
    rw [fprev (by omega : 0 < m+1), vodd (by omega), zero_add, Nat.add_sub_cancel,
      fprev hm]
  have vt := vf (m+1) le_rfl
  change c + _ ≠ 0 ∧ padicValRat 2 (c + _) = _
  by_cases h4 : m%4 = 0
  · have hvm : 2 ≤ padicValNat 2 m :=
      (padicValNat_dvd_iff_le (p:=2) (n:=2) hm.ne').mp (by norm_num; omega)
    rw [vtwo (by omega : (m+2)%4=2)] at vc
    have H := dominant (b:=∑ k ∈ range m, f k) hcn (by
      apply strictSum
      intro k hk
      have := mem_range.mp hk
      have hu := val_eq (n:=m+1) (k:=k) (by omega)
      have hd := fac_mono (by omega : k ≤ m-1)
      rw [vf k (by omega)]
      omega)
    exact ⟨H.1,H.2.trans vc⟩
  · have h2 : m%4=2 := by omega
    have hvm := vtwo h2
    have hu : 2 ≤ padicValNat 2 (m+2) :=
      (padicValNat_dvd_iff_le (p:=2) (n:=2) (show m+2 ≠ 0 by omega)).mp (by norm_num; omega)
    have hq := edge h2
    have vw := vf (m-2) (by omega)
    have hlt : padicValRat 2 (f (m-2)) < padicValRat 2 c := by omega
    have H := dominant (b:=c + ∑ k ∈ (range m).erase (m-2), f k) (hf (m-2) (by omega)) (by
      intro hne
      by_cases hz : ∑ k ∈ (range m).erase (m-2), f k = 0
      · rwa [hz, add_zero]
      apply padicValRat.lt_add_of_lt hne hlt
      apply strictSum _ _ _ hz
      intro k hk
      obtain ⟨hneq, hk'⟩ := mem_erase.mp hk
      have := mem_range.mp hk'
      rw [vf k (by omega)]
      by_cases he : k = m-1
      · rw [he]; omega
      have hv := val_eq (n:=m+1) (k:=k) (by omega)
      have hd := fac_mono (show k ≤ m-3 by omega)
      have hf2 := fac_step (m-1)
      have hf3 := fac_step (m-3)
      have hh := fac_mono (show (m-3)/2 ≤ (m-1)/2 by omega)
      omega)
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega : m-2 < m)), add_left_comm]
    exact ⟨H.1,H.2.trans (by omega)⟩

/- For odd n > 1 a root with denominator 4t, t odd, requires
v₂(t-1) = v₂(n-1)+1. In particular t cannot be one. -/
set_option maxHeartbeats 600000 in
theorem exactShift {n : ℕ} (hbig : 1 < n) (hn : n % 2 = 1)
    {t : ℤ} (hb : 0 < 4*t) (hod : t%2=1)
    (he : (aperyPoly n).eval (-1/((4*t:ℤ):ℚ)) = 0) :
    t ≠ 1 ∧ padicValInt 2 (t-1) = padicValNat 2 (n-1)+1 := by
  have ht : padicValRat 2 (-1/((4*t:ℤ):ℚ)) = -2 := by
    have hu : (t:ℚ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    have hv : padicValRat 2 (t:ℚ) = 0 := by
      rw [padicValRat.of_int, padicValInt, vodd (by omega)]
      rfl
    have hw : padicValRat 2 4 = 2 := by
      rw [show (4:ℚ)=((2:ℕ):ℚ)^2 by norm_num, padicValRat.pow, padicValRat.of_nat, padicValNat_self]
      norm_num
    push_cast
    rw [padicValRat.div (by decide) (mul_ne_zero (by decide) hu), padicValRat.neg,
      padicValRat.one, padicValRat.mul (by decide) hu, hv, hw]
    norm_num
  cases n with
  | zero => omega
  | succ m =>
    let x : ℚ := -1/((4*t:ℤ):ℚ)
    have hne : ((4*t:ℤ):ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hx : x ≠ 0 := div_ne_zero (by decide) hne
    let f (k : ℕ) : ℚ := (bin (m+1) k : ℚ)^2 * x^k
    have nz (k : ℕ) (hk : k ≤ m+1) : (bin (m+1) k : ℚ) ≠ 0 := by exact_mod_cast bin_ne hk
    have vf (k : ℕ) (hk : k ≤ m+1) :
        padicValRat 2 (f k) = 2 * (v (m+1) k : ℤ) - 2*k := by
      unfold f v
      rw [padicValRat.mul (pow_ne_zero _ (nz k hk)) (pow_ne_zero _ hx),
          padicValRat.pow, padicValRat.of_nat, padicValRat.pow,
          show padicValRat 2 x = -2 from ht]
      push_cast
      ring
    let z : ℤ := 1 - ((m:ℤ)+1)^2 * t
    have pair : f m + f (m+1) = (z:ℚ) * f (m+1) := by
      have hbin : 2 * (bin (m+1) m : ℚ) = ((m:ℚ)+1) * (bin (m+1) (m+1) : ℚ) := by
        exact_mod_cast twiceBin m
      have hxx : 4 * (t:ℚ) * x = -1 := by
        rw [show 4*(t:ℚ) = ((4*t:ℤ):ℚ) by push_cast; rfl]
        exact mul_div_cancel₀ _ hne
      unfold f z
      push_cast
      rw [pow_succ x m]
      have hbin2 := congrArg (fun y : ℚ => y^2) hbin
      linear_combination (x^m / 4) * hbin2 +
        (((m:ℚ)+1)^2 * (bin (m+1) (m+1) : ℚ)^2 * x^m / 4) * hxx
    have hs : ∑ k ∈ range (m+1+1), f k = 0 := by
      simpa only [aperyPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, f,
        bin, Nat.cast_mul, mul_pow, x] using he
    rw [sum_range_succ, sum_range_succ, add_assoc, pair] at hs
    have hF (k : ℕ) (hk : k ≤ m+1) : f k ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (nz k hk)) (pow_ne_zero _ hx)
    have hv := remainderVal (m:=m) (by omega) (by omega) f hF vf
    have heq : (1-((m:ℚ)+1)^2)*f (m+1) + ∑ k ∈ range m, f k =
        ((m+1:ℕ):ℚ)^2 * ((t-1:ℤ):ℚ) * f (m+1) := by
      unfold z at hs
      push_cast at hs ⊢
      linear_combination hs
    dsimp only at hv
    rw [heq] at hv
    have ht1 : t ≠ 1 := by
      intro h
      rw [h] at hv
      simp at hv
    have hu : ((m+1:ℕ):ℚ) ≠ 0 := by positivity
    have hw : ((t-1:ℤ):ℚ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr ht1)
    have last := hF (m+1) le_rfl
    have hh := hv.2
    rw [padicValRat.mul (mul_ne_zero (pow_ne_zero _ hu) hw) last,
        padicValRat.mul (pow_ne_zero _ hu) hw, padicValRat.pow, padicValRat.of_nat,
        padicValRat.of_int, vodd (by omega : (m+1)%2=1)] at hh
    exact ⟨ht1,by rw [Nat.add_sub_cancel]; omega⟩

/-- All indices greater than one are free of the exceptional root -1/4. -/
theorem noQuarter {n : ℕ} (hn : 1 < n) : (aperyPoly n).eval (-1/4) ≠ 0 := by
  intro he
  have he' : (aperyPoly n).eval (-1/((4*1:ℤ):ℚ)) = 0 := by simpa using he
  have hd := denominator (n:=n) (b:=4*1) (by decide) he'
  exact (exactShift hn (by omega) (t:=1) (by decide) (by decide) he').1 rfl
end AperyNext
end

/- Rational -/
section
namespace AperyNext

open Polynomial Finset OMA.S_oeis_a005259 OMA.R_oeis_a005259_R2_H3_R1_H1_R1
/-- Clearing a rational root in lowest terms forces numerator -1.
Positivity excludes the other sign. -/
theorem rootShape {n : ℕ} {x : ℚ} (he : (aperyPoly n).eval x = 0) :
    x = -1/(x.den:ℚ) := by
  let c (k : ℕ) := n.choose k * (n+k).choose k
  have hh : (∑ k ∈ range (n+1), (c k : ℚ)^2 * x^k) = 0 := by
    simpa only [aperyPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,c,
      Nat.cast_mul,mul_pow] using he
  have hneg : x < 0 := by
    by_contra h
    have hu := not_lt.mp h
    have hpos : 0 < ∑ k ∈ range (n+1), (c k : ℚ)^2 * x^k :=
      sum_pos' (fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg hu _))
        ⟨0,mem_range.mpr (by omega),by simp [c]⟩
    exact hpos.ne' hh
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  let term (k : ℕ) : ℤ := (c k:ℤ)^2 * x.num^k * (x.den:ℤ)^(n-k)
  have hc : ∑ k ∈ range (n+1), term k = 0 := by
    apply Int.cast_injective (α:=ℚ)
    unfold term
    push_cast
    rw [← mul_zero ((x.den:ℚ)^n), ← hh, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hpow : (x.den:ℚ)^k * x^k = (x.num:ℚ)^k := by
      rw [← mul_pow, show (x.den:ℚ)*x=(x.num:ℚ) by
        exact (congrArg (fun t : ℚ => (x.den:ℚ)*t) x.num_div_den.symm).trans
          (mul_div_cancel₀ _ hd)]
    calc
      _ = (c k:ℚ)^2 * ((x.den:ℚ)^k * x^k) * (x.den:ℚ)^(n-k) := by rw [hpow]
      _ = ((x.den:ℚ)^k * (x.den:ℚ)^(n-k)) * ((c k:ℚ)^2 * x^k) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [sum_range_succ'] at hc
  have hdv : x.num ∣ (x.den:ℤ)^n := by
    have hl : x.num ∣ ∑ k ∈ range n, term (k+1) := by
      apply dvd_sum
      intro k _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
    rw [eq_neg_of_add_eq_zero_left hc] at hl
    simpa [term,c] using hl
  have hw : x.num.natAbs ∣ x.den^n := by
    simpa [Int.natAbs_pow] using (Int.natAbs_dvd_natAbs.mpr hdv)
  have hone := (x.reduced.pow_right n).eq_one_of_dvd hw
  have hnn := Rat.num_neg.mpr hneg
  have hnum : x.num = -1 := by omega
  calc x = (x.num:ℚ) / (x.den:ℚ) := x.num_div_den.symm
       _ = _ := by rw [hnum]; norm_num
end AperyNext
end

/- Strong -/
section
namespace AperyNext

open Polynomial Finset OMA.S_oeis_a005259 OMA.R_oeis_a005259_R2_H3_R1_H1_R1
def factorialFast (a : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun k r => (k+1)*r) a
def coef (n k : Nat) : Nat :=
  (factorialFast (n+k) / (factorialFast k * factorialFast k * factorialFast (n-k)))^2
def horner (d x l : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k a => a*x + coef d k) l
def allLess (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k a => a && f k) n
def valid (p m : Nat) := allLess p fun b =>
  m.testBit b || allLess p (fun d => horner d (p-b) (d+1) % p != 0)
def repeatMask (p x k : Nat) :=
  Nat.rec (motive := fun _ => Nat) x (fun j y => y ||| (y <<< (p <<< j))) k

lemma fast_eq (n : ℕ) : factorialFast n = n.factorial := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (k+1) * factorialFast k = _
    rw [ih, Nat.factorial_succ]

lemma coef_eq {n k : ℕ} (h : k ≤ n) :
    coef n k = (n.choose k * (n+k).choose k)^2 := by
  have ha := Nat.choose_mul_factorial_mul_factorial h
  have hb := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
  rw [Nat.add_sub_cancel] at hb
  have hid : (n+k).factorial =
      (n.choose k * (n+k).choose k) * (k.factorial*k.factorial*(n-k).factorial) := by
    calc
      _ = (n+k).choose k * k.factorial * (n.choose k * k.factorial * (n-k).factorial) :=
        by rw [ha, hb]
      _ = _ := by ring
  unfold coef
  simp only [fast_eq]
  rw [hid, Nat.mul_div_cancel _ (by positivity)]

lemma horner_eq (d x j : ℕ) (hj : j ≤ d) : horner d x (j+1) =
    ∑ k ∈ range (j+1), (d.choose k * (d+k).choose k)^2 * x^(j-k) := by
  induction j with
  | zero =>
    change 0*x + coef d 0 = _
    simp [coef_eq (Nat.zero_le d)]
  | succ j ih =>
    change horner d x (j+1)*x + coef d (j+1) = _
    rw [ih (by omega), sum_mul, coef_eq hj, sum_range_succ _ (j+1)]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [show j+1-k=j-k+1 by omega, pow_succ x, mul_assoc]

lemma allLess_of {n : ℕ} {f : ℕ → Bool} (h : allLess n f = true)
    (j : ℕ) (hj : j < n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allLess n f && f n) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact hr
    · exact ih hl lt

lemma repeatBit {p x b k : ℕ} (hb : b < p <<< k) (hm : x.testBit (b%p)) :
    (repeatMask p x k).testBit b := by
  induction k generalizing b with
  | zero =>
    rw [Nat.shiftLeft_zero] at hb
    rw [Nat.mod_eq_of_lt hb] at hm
    exact hm
  | succ j ih =>
    change (repeatMask p x j ||| (repeatMask p x j <<< (p <<< j))).testBit b = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases h : b < p <<< j
    · exact .inl (ih h hm)
    right
    rw [Bool.and_eq_true_iff]
    refine ⟨decide_eq_true (by omega), ih ?_ ?_⟩
    · rw [Nat.shiftLeft_eq, pow_succ, ← mul_assoc, ← Nat.shiftLeft_eq] at hb
      omega
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      rw [hr, Nat.shiftLeft_eq, add_comm, Nat.add_mul_mod_self_left] at hm
      rwa [hr, Nat.add_sub_cancel_left]

lemma allowed {n b : ℕ} (hb : 0 < b)
    (he : (aperyPoly n).eval (-1/(b:ℚ)) = 0)
    (p m : ℕ) (hp : p.Prime) (hm : valid p m) :
    m.testBit (b%p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hh : (aperyPoly n).eval (-1/((b:ℤ):ℚ)) = 0 := by simpa using he
  obtain ⟨i,_,hz⟩ := rootDigit (n:=n) (b:=(b:ℤ)) (by omega) hh p
  let d := n / p^i % p
  have hd : d < p := Nat.mod_lt _ hp.pos
  have hh' : (∑ k ∈ range (d+1), ((d.choose k * (d+k).choose k : ℕ) : ZMod p)^2 *
      (-((b:ℤ) : ZMod p))^(d-k)) = 0 := hz
  have hx : ((p-b%p:ℕ) : ZMod p) = -((b:ℤ) : ZMod p) := by
    rw [Nat.cast_sub (Nat.mod_lt b hp.pos).le, ZMod.natCast_self, zero_sub, Int.cast_natCast]
    congr 1
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_modEq _ _)
  have heq : horner d (p-b%p) (d+1) % p = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [horner_eq d _ _ le_rfl, Nat.cast_sum]
    simp only [Nat.cast_mul, Nat.cast_pow, hx] at hh' ⊢
    exact hh'
  rcases Bool.or_eq_true_iff.mp (allLess_of (f:=fun a =>
        m.testBit a || allLess p (fun j => horner j (p-a) (j+1) % p != 0))
        hm (b%p) (Nat.mod_lt _ hp.pos)) with h | h
  · exact h
  · have := allLess_of h d hd
    simp [heq] at this

def offset (p m s c l : ℕ) : ℕ :=
  Nat.rec (motive:= fun _ => ℕ) 0 (fun j z =>
    z ||| (if m.testBit ((s*j+c)%p) then 1 <<< j else 0)) l

/-- Transfer a permitted set of residues under the substitution b = s*a+c. -/
lemma offsetBit {n a p m s c k : ℕ}
    (hb : 0 < s*a+c) (he : (aperyPoly n).eval (-1/((s*a+c:ℕ):ℚ)) = 0)
    (hp : p.Prime) (hm : valid p m) (ha : a < p <<< k) :
    (repeatMask p (offset p m s c p) k).testBit a := by
  apply repeatBit ha
  have hh := allowed hb he p m hp hm
  have hh' : m.testBit ((s*(a%p)+c)%p) := by
    rwa [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  suffices hh0 : ∀ l : ℕ, a%p < l →
      (offset p m s c l).testBit (a%p) from
    hh0 p (Nat.mod_lt _ hp.pos)
  intro l
  induction l with
  | zero => omega
  | succ l ih =>
    intro hlt
    change ((offset p m s c l) ||| (if m.testBit ((s*l+c)%p) then 1 <<< l else 0)).testBit (a%p) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases h : a%p=l
    · right
      rw [← h, if_pos hh', Nat.testBit_shiftLeft, Nat.sub_self]
      simp
    · exact .inl (ih (by omega))

end AperyNext
end

/- QSData -/
section
/-! Masks at the primes up to 109. Only the necessary digit condition is used. -/
namespace AQ.Sieve
open AperyNext OMA.S_oeis_a005259

def seed (c : ℕ) : Bool :=
  (3 : ℕ).testBit ((c)%3) &&
  (17 : ℕ).testBit ((c)%5) &&
  (1043 : ℕ).testBit ((c)%11) &&
  (2205 : ℕ).testBit ((c)%13)

def cut (u : ℕ) : ℕ := (1 <<< u)-1

def block16 (c : ℕ) : ℕ :=
  (cut 2002316) &&&
  (repeatMask 7 (offset 7 59 34320 c 7) 19) &&&
  (repeatMask 17 (offset 17 87347 34320 c 17) 17) &&&
  (repeatMask 19 (offset 19 428627 34320 c 19) 17) &&&
  (repeatMask 23 (offset 23 504343 34320 c 23) 17) &&&
  (repeatMask 29 (offset 29 183021265 34320 c 29) 17) &&&
  (repeatMask 31 (offset 31 1659145527 34320 c 31) 16) &&&
  (repeatMask 37 (offset 37 82355397969 34320 c 37) 16) &&&
  (repeatMask 41 (offset 41 1153905127381 34320 c 41) 16) &&&
  (repeatMask 43 (offset 43 473761719323 34320 c 43) 16) &&&
  (repeatMask 47 (offset 47 13263153802643 34320 c 47) 16) &&&
  (repeatMask 53 (offset 53 2254311769018521 34320 c 53) 16) &&&
  (repeatMask 59 (offset 59 297279430950261907 34320 c 59) 16) &&&
  (repeatMask 61 (offset 61 1479580869046909393 34320 c 61) 16) &&&
  (repeatMask 67 (offset 67 2093330626296415411 34320 c 67) 15) &&&
  (repeatMask 71 (offset 71 74738927501512607955 34320 c 71) 15) &&&
  (repeatMask 73 (offset 73 7274962303021866850517 34320 c 73) 15) &&&
  (repeatMask 79 (offset 79 264805977238445907715231 34320 c 79) 15) &&&
  (repeatMask 83 (offset 83 2192091360751506797945083 34320 c 83) 15) &&&
  (repeatMask 89 (offset 89 78452975061628264200623409 34320 c 89) 15) &&&
  (repeatMask 97 (offset 97 100906628180107628754035296433 34320 c 97) 15) &&&
  (repeatMask 101 (offset 101 242714451006186543355534026005 34320 c 101) 15) &&&
  (repeatMask 103 (offset 103 1962213751480022400321052287291 34320 c 103) 15) &&&
  (repeatMask 107 (offset 107 21810871539866332897372226473651 34320 c 107) 15) &&&
  (repeatMask 109 (offset 109 35893499806823281429544938505585 34320 c 109) 15)

def good16 (i : ℕ) : Bool :=
  !seed (16*i+4) || (block16 (16*i+4) == (if i = 0 then 1 else 0))

def block4 (c : ℕ) : ℕ :=
  (cut 8009264) &&&
  (repeatMask 7 (offset 7 59 8580 c 7) 21) &&&
  (repeatMask 17 (offset 17 87347 8580 c 17) 19) &&&
  (repeatMask 19 (offset 19 428627 8580 c 19) 19) &&&
  (repeatMask 23 (offset 23 504343 8580 c 23) 19) &&&
  (repeatMask 29 (offset 29 183021265 8580 c 29) 19) &&&
  (repeatMask 31 (offset 31 1659145527 8580 c 31) 18) &&&
  (repeatMask 37 (offset 37 82355397969 8580 c 37) 18) &&&
  (repeatMask 41 (offset 41 1153905127381 8580 c 41) 18) &&&
  (repeatMask 43 (offset 43 473761719323 8580 c 43) 18) &&&
  (repeatMask 47 (offset 47 13263153802643 8580 c 47) 18) &&&
  (repeatMask 53 (offset 53 2254311769018521 8580 c 53) 18) &&&
  (repeatMask 59 (offset 59 297279430950261907 8580 c 59) 18) &&&
  (repeatMask 61 (offset 61 1479580869046909393 8580 c 61) 18) &&&
  (repeatMask 67 (offset 67 2093330626296415411 8580 c 67) 17) &&&
  (repeatMask 71 (offset 71 74738927501512607955 8580 c 71) 17) &&&
  (repeatMask 73 (offset 73 7274962303021866850517 8580 c 73) 17) &&&
  (repeatMask 79 (offset 79 264805977238445907715231 8580 c 79) 17) &&&
  (repeatMask 83 (offset 83 2192091360751506797945083 8580 c 83) 17) &&&
  (repeatMask 89 (offset 89 78452975061628264200623409 8580 c 89) 17) &&&
  (repeatMask 97 (offset 97 100906628180107628754035296433 8580 c 97) 17) &&&
  (repeatMask 101 (offset 101 242714451006186543355534026005 8580 c 101) 17) &&&
  (repeatMask 103 (offset 103 1962213751480022400321052287291 8580 c 103) 17) &&&
  (repeatMask 107 (offset 107 21810871539866332897372226473651 8580 c 107) 17) &&&
  (repeatMask 109 (offset 109 35893499806823281429544938505585 8580 c 109) 17)

def good4 (i : ℕ) : Bool :=
  !seed (4*i+2) || (block4 (4*i+2) == 0)


def Checks (f : ℕ → Bool) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → f i

theorem verify {f : ℕ → Bool} {lo hi : ℕ} (h : allLess (hi-lo) (fun j => f (lo+j)) = true) :
    Checks f lo hi := by
  intro i hl hu
  simpa [Nat.add_sub_of_le hl] using
    (allLess_of (f:=fun j => f (lo+j)) h (i-lo) (by omega))

theorem join {f : ℕ → Bool} {lo mid hi : ℕ}
    (h : Checks f lo mid) (h' : Checks f mid hi) : Checks f lo hi := by
  intro i hl hu
  by_cases hlt : i < mid
  · exact h i hl hlt
  · exact h' i (by omega) hu

end AQ.Sieve
end

/- QSeed -/
section
/-! Masks at the primes up to 109. Only the necessary digit condition is used. -/
namespace AQ.Sieve
open AperyNext OMA.S_oeis_a005259

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m3 : valid 3 3 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m5 : valid 5 17 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m7 : valid 7 59 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m11 : valid 11 1043 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m13 : valid 13 2205 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m17 : valid 17 87347 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m19 : valid 19 428627 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m23 : valid 23 504343 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m29 : valid 29 183021265 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m31 : valid 31 1659145527 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m37 : valid 37 82355397969 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m41 : valid 41 1153905127381 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m43 : valid 43 473761719323 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m47 : valid 47 13263153802643 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m53 : valid 53 2254311769018521 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m59 : valid 59 297279430950261907 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m61 : valid 61 1479580869046909393 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m67 : valid 67 2093330626296415411 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m71 : valid 71 74738927501512607955 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m73 : valid 73 7274962303021866850517 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m79 : valid 79 264805977238445907715231 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m83 : valid 83 2192091360751506797945083 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m89 : valid 89 78452975061628264200623409 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m97 : valid 97 100906628180107628754035296433 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m101 : valid 101 242714451006186543355534026005 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m103 : valid 103 1962213751480022400321052287291 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m107 : valid 107 21810871539866332897372226473651 := by decide +kernel
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem m109 : valid 109 35893499806823281429544938505585 := by decide +kernel

theorem seed_hit {s c a n : ℕ}
    (hpos : 0 < (s*2145)*a+c)
    (he : (aperyPoly n).eval (-1/(((s*2145)*a+c:ℕ):ℚ)) = 0) : seed c = true := by
  simp only [seed,Bool.and_eq_true]
  have h3 := allowed hpos he 3 _ (by decide) m3
  rw [show (s*2145)*a+c = 3*(s*a*715)+c by ring, Nat.mul_add_mod] at h3
  have h5 := allowed hpos he 5 _ (by decide) m5
  rw [show (s*2145)*a+c = 5*(s*a*429)+c by ring, Nat.mul_add_mod] at h5
  have h11 := allowed hpos he 11 _ (by decide) m11
  rw [show (s*2145)*a+c = 11*(s*a*195)+c by ring, Nat.mul_add_mod] at h11
  have h13 := allowed hpos he 13 _ (by decide) m13
  rw [show (s*2145)*a+c = 13*(s*a*165)+c by ring, Nat.mul_add_mod] at h13
  exact ⟨⟨⟨h3,
    h5⟩,
    h11⟩,
    h13⟩

lemma cut_hit {a u : ℕ} (h : a < u) : (cut u).testBit a := by
  simp [cut,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,h]

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
theorem hit16 {n c a : ℕ} (hlim : a < 2002316) (hpos : 0 < 34320*a+c)
    (he : (aperyPoly n).eval (-1/((34320*a+c:ℕ):ℚ)) = 0) :
    (block16 c).testBit a := by
  simp only [block16,Nat.testBit_and, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cut_hit hlim,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 7) m7 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 17) m17 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 19) m19 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 23) m23 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 29) m29 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 31) m31 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 37) m37 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 41) m41 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 43) m43 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 47) m47 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 53) m53 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 59) m59 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 61) m61 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 67) m67 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 71) m71 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 73) m73 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 79) m79 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 83) m83 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 89) m89 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 97) m97 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 101) m101 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 103) m103 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 107) m107 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=34320) (c:=c) hpos he (by decide : Nat.Prime 109) m109 (lt_of_lt_of_le hlim (by decide))⟩

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
theorem hit4 {n c a : ℕ} (hlim : a < 8009264) (hpos : 0 < 8580*a+c)
    (he : (aperyPoly n).eval (-1/((8580*a+c:ℕ):ℚ)) = 0) :
    (block4 c).testBit a := by
  simp only [block4,Nat.testBit_and, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cut_hit hlim,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 7) m7 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 17) m17 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 19) m19 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 23) m23 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 29) m29 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 31) m31 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 37) m37 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 41) m41 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 43) m43 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 47) m47 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 53) m53 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 59) m59 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 61) m61 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 67) m67 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 71) m71 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 73) m73 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 79) m79 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 83) m83 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 89) m89 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 97) m97 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 101) m101 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 103) m103 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 107) m107 (lt_of_lt_of_le hlim (by decide))⟩,
    offsetBit (s:=8580) (c:=c) hpos he (by decide : Nat.Prime 109) m109 (lt_of_lt_of_le hlim (by decide))⟩


end AQ.Sieve
end

/- SQPass4 -/
section
namespace AQ.Sieve

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_0 : Checks good4 0 38 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_38 : Checks good4 38 52 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_52 : Checks good4 52 127 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_127 : Checks good4 127 137 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_137 : Checks good4 137 167 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_167 : Checks good4 167 182 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_182 : Checks good4 182 193 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_193 : Checks good4 193 233 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_233 : Checks good4 233 247 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_247 : Checks good4 247 272 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_272 : Checks good4 272 283 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_283 : Checks good4 283 292 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_292 : Checks good4 292 332 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_332 : Checks good4 332 338 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_338 : Checks good4 338 358 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_358 : Checks good4 358 413 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_413 : Checks good4 413 442 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_442 : Checks good4 442 448 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_448 : Checks good4 448 467 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_467 : Checks good4 467 478 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_478 : Checks good4 478 533 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_533 : Checks good4 533 578 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_578 : Checks good4 578 622 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_622 : Checks good4 622 643 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_643 : Checks good4 643 662 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_662 : Checks good4 662 673 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_673 : Checks good4 673 688 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_688 : Checks good4 688 712 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_712 : Checks good4 712 728 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_728 : Checks good4 728 767 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_767 : Checks good4 767 778 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_778 : Checks good4 778 787 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_787 : Checks good4 787 838 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_838 : Checks good4 838 842 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_842 : Checks good4 842 877 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_877 : Checks good4 877 907 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_907 : Checks good4 907 908 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_908 : Checks good4 908 943 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_943 : Checks good4 943 962 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_962 : Checks good4 962 973 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_973 : Checks good4 973 998 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_998 : Checks good4 998 1007 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1007 : Checks good4 1007 1072 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1072 : Checks good4 1072 1073 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1073 : Checks good4 1073 1102 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1102 : Checks good4 1102 1117 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1117 : Checks good4 1117 1138 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1138 : Checks good4 1138 1157 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1157 : Checks good4 1157 1163 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1163 : Checks good4 1163 1168 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1168 : Checks good4 1168 1183 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1183 : Checks good4 1183 1193 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1193 : Checks good4 1193 1207 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1207 : Checks good4 1207 1267 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1267 : Checks good4 1267 1273 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1273 : Checks good4 1273 1333 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1333 : Checks good4 1333 1337 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1337 : Checks good4 1337 1358 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1358 : Checks good4 1358 1372 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1372 : Checks good4 1372 1388 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1388 : Checks good4 1388 1402 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1402 : Checks good4 1402 1403 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1403 : Checks good4 1403 1427 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1427 : Checks good4 1427 1468 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1468 : Checks good4 1468 1493 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1493 : Checks good4 1493 1502 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1502 : Checks good4 1502 1553 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1553 : Checks good4 1553 1567 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1567 : Checks good4 1567 1592 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1592 : Checks good4 1592 1597 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1597 : Checks good4 1597 1612 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1612 : Checks good4 1612 1622 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1622 : Checks good4 1622 1658 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1658 : Checks good4 1658 1663 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1663 : Checks good4 1663 1688 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1688 : Checks good4 1688 1702 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1702 : Checks good4 1702 1762 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1762 : Checks good4 1762 1768 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1768 : Checks good4 1768 1787 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1787 : Checks good4 1787 1817 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1817 : Checks good4 1817 1832 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1832 : Checks good4 1832 1843 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1843 : Checks good4 1843 1853 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1853 : Checks good4 1853 1883 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1883 : Checks good4 1883 1897 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1897 : Checks good4 1897 1898 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1898 : Checks good4 1898 1922 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1922 : Checks good4 1922 1963 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1963 : Checks good4 1963 1982 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1982 : Checks good4 1982 1988 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_1988 : Checks good4 1988 2008 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_2008 : Checks good4 2008 2048 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_2048 : Checks good4 2048 2087 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_2087 : Checks good4 2087 2092 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_2092 : Checks good4 2092 2117 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part4_2117 : Checks good4 2117 2145 := verify (by decide +kernel)

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
theorem checked4 : Checks good4 0 2145 :=
  (join (join (join (join (join (join (join part4_0 part4_38) (join part4_52 part4_127)) (join (join part4_137 part4_167) (join part4_182 part4_193))) (join (join (join part4_233 part4_247) (join part4_272 part4_283)) (join (join part4_292 part4_332) (join part4_338 part4_358)))) (join (join (join (join part4_413 part4_442) (join part4_448 part4_467)) (join (join part4_478 part4_533) (join part4_578 part4_622))) (join (join (join part4_643 part4_662) (join part4_673 part4_688)) (join (join part4_712 part4_728) (join part4_767 part4_778))))) (join (join (join (join (join part4_787 part4_838) (join part4_842 part4_877)) (join (join part4_907 part4_908) (join part4_943 part4_962))) (join (join (join part4_973 part4_998) (join part4_1007 part4_1072)) (join (join part4_1073 part4_1102) (join part4_1117 part4_1138)))) (join (join (join (join part4_1157 part4_1163) (join part4_1168 part4_1183)) (join (join part4_1193 part4_1207) (join part4_1267 part4_1273))) (join (join (join part4_1333 part4_1337) (join part4_1358 part4_1372)) (join (join part4_1388 part4_1402) (join part4_1403 part4_1427)))))) (join (join (join (join (join part4_1468 part4_1493) (join part4_1502 part4_1553)) (join (join part4_1567 part4_1592) (join part4_1597 part4_1612))) (join (join (join part4_1622 part4_1658) (join part4_1663 part4_1688)) (join (join part4_1702 part4_1762) (join part4_1768 part4_1787)))) (join (join (join (join part4_1817 part4_1832) (join part4_1843 part4_1853)) (join (join part4_1883 part4_1897) (join part4_1898 part4_1922))) (join (join (join part4_1963 part4_1982) (join part4_1988 part4_2008)) (join (join part4_2048 part4_2087) (join part4_2092 part4_2117))))))

end AQ.Sieve
end

/- SQPass16 -/
section
namespace AQ.Sieve

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_0 : Checks good16 0 11 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_11 : Checks good16 11 21 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_21 : Checks good16 21 30 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_30 : Checks good16 30 50 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_50 : Checks good16 50 65 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_65 : Checks good16 65 66 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_66 : Checks good16 66 105 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_105 : Checks good16 105 120 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_120 : Checks good16 120 131 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_131 : Checks good16 131 186 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_186 : Checks good16 186 195 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_195 : Checks good16 195 206 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_206 : Checks good16 206 261 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_261 : Checks good16 261 281 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_281 : Checks good16 281 336 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_336 : Checks good16 336 341 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_341 : Checks good16 341 351 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_351 : Checks good16 351 380 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_380 : Checks good16 380 440 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_440 : Checks good16 440 446 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_446 : Checks good16 446 450 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_450 : Checks good16 450 495 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_495 : Checks good16 495 536 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_536 : Checks good16 536 560 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_560 : Checks good16 560 611 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_611 : Checks good16 611 615 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_615 : Checks good16 615 635 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_635 : Checks good16 635 666 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_666 : Checks good16 666 671 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_671 : Checks good16 671 690 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_690 : Checks good16 690 710 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_710 : Checks good16 710 726 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_726 : Checks good16 726 765 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_765 : Checks good16 765 770 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_770 : Checks good16 770 780 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_780 : Checks good16 780 791 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_791 : Checks good16 791 836 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_836 : Checks good16 836 846 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_846 : Checks good16 846 866 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_866 : Checks good16 866 875 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_875 : Checks good16 875 921 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_921 : Checks good16 921 965 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_965 : Checks good16 965 996 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_996 : Checks good16 996 1001 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1001 : Checks good16 1001 1031 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1031 : Checks good16 1031 1040 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1040 : Checks good16 1040 1056 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1056 : Checks good16 1056 1095 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1095 : Checks good16 1095 1100 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1100 : Checks good16 1100 1106 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1106 : Checks good16 1106 1121 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1121 : Checks good16 1121 1155 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1155 : Checks good16 1155 1161 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1161 : Checks good16 1161 1196 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1196 : Checks good16 1196 1220 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1220 : Checks good16 1220 1251 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1251 : Checks good16 1251 1265 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1265 : Checks good16 1265 1275 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1275 : Checks good16 1275 1295 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1295 : Checks good16 1295 1326 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1326 : Checks good16 1326 1350 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1350 : Checks good16 1350 1386 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1386 : Checks good16 1386 1425 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1425 : Checks good16 1425 1430 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1430 : Checks good16 1430 1451 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1451 : Checks good16 1451 1460 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1460 : Checks good16 1460 1485 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1485 : Checks good16 1485 1496 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1496 : Checks good16 1496 1506 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1506 : Checks good16 1506 1535 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1535 : Checks good16 1535 1550 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1550 : Checks good16 1550 1551 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1551 : Checks good16 1551 1581 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1581 : Checks good16 1581 1590 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1590 : Checks good16 1590 1616 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1616 : Checks good16 1616 1625 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1625 : Checks good16 1625 1680 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1680 : Checks good16 1680 1691 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1691 : Checks good16 1691 1716 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1716 : Checks good16 1716 1746 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1746 : Checks good16 1746 1755 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1755 : Checks good16 1755 1766 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1766 : Checks good16 1766 1781 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1781 : Checks good16 1781 1815 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1815 : Checks good16 1815 1821 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1821 : Checks good16 1821 1836 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1836 : Checks good16 1836 1880 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1880 : Checks good16 1880 1911 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1911 : Checks good16 1911 1925 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1925 : Checks good16 1925 1935 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1935 : Checks good16 1935 1980 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_1980 : Checks good16 1980 2010 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_2010 : Checks good16 2010 2045 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_2045 : Checks good16 2045 2096 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_2096 : Checks good16 2096 2120 := verify (by decide +kernel)
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem part16_2120 : Checks good16 2120 2145 := verify (by decide +kernel)

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
theorem checked16 : Checks good16 0 2145 :=
  (join (join (join (join (join (join (join part16_0 part16_11) (join part16_21 part16_30)) (join (join part16_50 part16_65) (join part16_66 part16_105))) (join (join (join part16_120 part16_131) (join part16_186 part16_195)) (join (join part16_206 part16_261) (join part16_281 part16_336)))) (join (join (join (join part16_341 part16_351) (join part16_380 part16_440)) (join (join part16_446 part16_450) (join part16_495 part16_536))) (join (join (join part16_560 part16_611) (join part16_615 part16_635)) (join (join part16_666 part16_671) (join part16_690 part16_710))))) (join (join (join (join (join part16_726 part16_765) (join part16_770 part16_780)) (join (join part16_791 part16_836) (join part16_846 part16_866))) (join (join (join part16_875 part16_921) (join part16_965 part16_996)) (join (join part16_1001 part16_1031) (join part16_1040 part16_1056)))) (join (join (join (join part16_1095 part16_1100) (join part16_1106 part16_1121)) (join (join part16_1155 part16_1161) (join part16_1196 part16_1220))) (join (join (join part16_1251 part16_1265) (join part16_1275 part16_1295)) (join (join part16_1326 part16_1350) (join part16_1386 part16_1425)))))) (join (join (join (join (join part16_1430 part16_1451) (join part16_1460 part16_1485)) (join (join part16_1496 part16_1506) (join part16_1535 part16_1550))) (join (join (join part16_1551 part16_1581) (join part16_1590 part16_1616)) (join (join part16_1625 part16_1680) (join part16_1691 part16_1716)))) (join (join (join (join part16_1746 part16_1755) (join part16_1766 part16_1781)) (join (join part16_1815 part16_1821) (join part16_1836 part16_1880))) (join (join (join part16_1911 part16_1925) (join part16_1935 part16_1980)) (join (join part16_2010 part16_2045) (join part16_2096 part16_2120))))))

end AQ.Sieve
end

/- QSieve -/
section
/-! The sieve is uniform in the degree. The only possible positive
denominator below 2^36 is 4. -/
namespace AQ.Sieve
open OMA.S_oeis_a005259 OMA.R_oeis_a005259_R2_H3_R1_H1_R1

private theorem firstBlock {n i a : ℕ} (hi : i < 2145) (ha : a < 8009264)
    (he : (aperyPoly n).eval (-1/((8580*a+(4*i+2):ℕ):ℚ)) = 0) : False := by
  have hp : 0 < 8580*a+(4*i+2) := by omega
  have hs := seed_hit (s:=4) (a:=a) (c:=4*i+2) hp he
  have hh := checked4 i (Nat.zero_le _) hi
  simp only [good4,hs,Bool.not_true,Bool.false_or,beq_iff_eq] at hh
  have hit := hit4 ha hp he
  rw [hh] at hit
  simp at hit

private theorem secondBlock {n i a : ℕ} (hi : i < 2145) (ha : a < 2002316)
    (he : (aperyPoly n).eval (-1/((34320*a+(16*i+4):ℕ):ℚ)) = 0) :
    i = 0 ∧ a = 0 := by
  have hp : 0 < 34320*a+(16*i+4) := by omega
  have hs := seed_hit (s:=16) (a:=a) (c:=16*i+4) hp he
  have hh := checked16 i (Nat.zero_le _) hi
  simp only [good16,hs,Bool.not_true,Bool.false_or,beq_iff_eq] at hh
  have hit := hit16 ha hp he
  rw [hh] at hit
  split at hit
  · rename_i h
    rw [show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow] at hit
    exact ⟨h,(of_decide_eq_true hit).symm⟩
  · simp at hit

theorem small {n b : ℕ} (hb : 0 < b) (hu : b < 68719476736)
    (he : (aperyPoly n).eval (-1/(b:ℚ)) = 0) : b = 4 := by
  have hh : (aperyPoly n).eval (-1/((b:ℤ):ℚ)) = 0 := by simpa using he
  rcases denominator (b := b) (by omega) hh with h | h
  · let i := (b/4)%2145
    let a := (b/4)/2145
    have hi : i < 2145 := Nat.mod_lt _ (by decide)
    have ha : a < 8009264 := by unfold a; omega
    have hrep : b = 8580*a+(4*i+2) := by unfold a i; omega
    exact (firstBlock hi ha (n:=n) (by rwa [← hrep])).elim
  · let i := (b/16)%2145
    let a := (b/16)/2145
    have hi : i < 2145 := Nat.mod_lt _ (by decide)
    have ha : a < 2002316 := by unfold a; omega
    have hrep : b = 34320*a+(16*i+4) := by unfold a i; omega
    have := secondBlock hi ha (n:=n) (by rwa [← hrep])
    omega

end AQ.Sieve
end

/- QDefs -/
section
/-! Common definitions for a rational-root argument by finite differences. -/
namespace AQ

def B (n k : ℕ) := n.choose k * (n+k).choose k

def Q (n b : ℕ) : ℕ → ℤ
  | 0 => 1
  | k+1 => (B n (k+1):ℤ)^2 - (b:ℤ)*Q n b k

def W (r t k : ℕ) : ℚ :=
  ((k+r).choose r : ℚ)^3 / (((k+t+3*r).choose (3*r):ℚ)*(k+t:ℚ))

def L (n : ℕ) : ℕ := (Finset.range n).lcm (fun i => i+1)

def D (n r b : ℕ) : ℕ :=
  L n ^ 2 * L r * (n-r).choose (n-r-(n+r)/2) * L (Nat.sqrt (2*n)) ^ 2 * b^2

end AQ
end

/- QBound -/
section
namespace AQ
open Polynomial Finset OMA.S_oeis_a005259

theorem q_prefix (n b k : ℕ) :
    Q n b k = ∑ i ∈ range (k+1), (B n i : ℤ)^2 * (-(b:ℤ))^(k-i) := by
  induction k with
  | zero => simp [Q, B]
  | succ k ih =>
    rw [Q,sum_range_succ,ih, Nat.sub_self,pow_zero,mul_one, sub_eq_neg_add,←neg_mul, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show k+1-i=k-i+1 by omega, pow_succ]
    ring

theorem q_top {n b : ℕ} (hb : 0 < b) (he : (aperyPoly n).eval (-1/(b:ℚ))=0) :
    Q n b n = 0 := by
  rw [q_prefix]
  have hb' : (b:ℚ) ≠ 0 := by positivity
  have h : (∑ k ∈ range (n+1), (B n k : ℚ)^2 * (-1/(b:ℚ))^k) = 0 := by
    simpa only [aperyPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, B,
      Nat.cast_mul, mul_pow] using he
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [← mul_zero ((-(b:ℚ))^n), ← h, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have hx : (-(b:ℚ))^n * (-1/(b:ℚ))^k = (-(b:ℚ))^(n-k) := by
    have h1 : (-(b:ℚ))*(-1/(b:ℚ)) = 1 := by
      rw [neg_div, neg_mul_neg, mul_one_div, div_self hb']
    calc
      _ = ((-(b:ℚ))^(n-k) * (-(b:ℚ))^k) * (-1/(b:ℚ))^k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      _ = _ := by rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
  rw [mul_left_comm ((-(b:ℚ))^n), hx]

private def Rising (n b k : ℕ) : Prop :=
  b*(k+1)^4 ≤ ((n-k)*(n+k+1))^2

private lemma rising_mono {n b i j : ℕ} (h : i ≤ j) (hj : j ≤ n)
    (hu : Rising n b j) : Rising n b i := by
  have prod (k : ℕ) (hk : k≤n) :
      (n-k)*(n+k+1)+k*(k+1) = n*(n+1) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hk
    rw [ht,Nat.add_sub_cancel_left]
    ring
  have hu' : (n-j)*(n+j+1) ≤ (n-i)*(n+i+1) := by
    have := prod i (h.trans hj)
    have := prod j hj
    have : i*(i+1) ≤ j*(j+1) := Nat.mul_le_mul h (Nat.succ_le_succ h)
    omega
  unfold Rising at *
  exact (Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.succ_le_succ h) 4)).trans
    (hu.trans (Nat.pow_le_pow_left hu' 2))

private lemma b_ratio (n k : ℕ) :
    (B n (k+1))^2 * (k+1)^4 = (B n k)^2 * ((n-k)*(n+k+1))^2 := by
  have hh : B n (k+1) * (k+1)^2 = B n k * ((n-k)*(n+k+1)) := by
    unfold B
    rw [show n+(k+1)=n+k+1 by omega,pow_two, mul_mul_mul_comm,
        Nat.choose_succ_right_eq, ← Nat.add_one_mul_choose_eq]
    ring
  calc
    _ = (B n (k+1)*(k+1)^2)^2 := by ring
    _ = _ := by rw [hh,mul_pow]

private lemma comparison (n b k : ℕ) :
    Rising n b k → (b:ℤ)*(B n k:ℤ)^2 ≤ (B n (k+1):ℤ)^2 := by
  intro h
  have hh : b*(B n k)^2 ≤ (B n (k+1))^2 := by
    apply (Nat.mul_le_mul_right_iff (show 0<(k+1)^4 by positivity)).mp
    rw [b_ratio,mul_comm b, mul_assoc]
    exact Nat.mul_le_mul_left _ h
  exact_mod_cast hh

private lemma comparison' (n b k : ℕ) :
    ¬ Rising n b k → (B n (k+1):ℤ)^2 ≤ (b:ℤ)*(B n k:ℤ)^2 := by
  intro h
  have hh : (B n (k+1))^2 ≤ b*(B n k)^2 := by
    apply (Nat.mul_le_mul_right_iff (show 0<(k+1)^4 by positivity)).mp
    rw [b_ratio,mul_comm b, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_of_not_ge h)
  exact_mod_cast hh

private theorem forward {n b k : ℕ} (hk : k ≤ n)
    (h : ∀ i < k, Rising n b i) :
    0 ≤ Q n b k ∧ Q n b k ≤ (B n k : ℤ)^2 := by
  induction k with
  | zero => simp [Q,B]
  | succ k ih =>
    have hp := ih (by omega) (fun i hi => h i (by omega))
    have hr := comparison n b k (h k (by omega))
    rw [Q]
    constructor
    · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hp.2 (by positivity)).trans hr)
    · exact sub_le_self _ (mul_nonneg (by positivity) hp.1)

private theorem backward {n b k : ℕ} (hb : 0<b) (ht : Q n b n = 0) (hk : k ≤ n)
    (h : ¬ Rising n b k) :
    0 ≤ Q n b k ∧ Q n b k ≤ (B n k : ℤ)^2 := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [ht]
    exact ⟨le_rfl, sq_nonneg _⟩
  | of_succ k hk ih =>
    have hp := ih (fun hf => h (rising_mono (Nat.le_succ k) hk hf))
    have hr := comparison' n b k h
    have hb' : (0:ℤ)<b := by positivity
    rw [Q] at hp
    constructor
    · apply (mul_le_mul_iff_right₀ hb').mp
      rw [mul_zero]
      exact (sub_le_self_iff _).mp hp.2
    · apply (mul_le_mul_iff_right₀ hb').mp
      exact (sub_nonneg.mp hp.1).trans hr

/-- The normalized coefficient ratios decrease. Before the crossover use
the recurrence forwards, and after the crossover use it backwards from Q_n = 0. -/
theorem q_bound {n b : ℕ} (hb : 0<b) (he : (aperyPoly n).eval (-1/(b:ℚ))=0)
    (k : ℕ) (hk : k ≤ n) : 0 ≤ Q n b k ∧ Q n b k ≤ (B n k:ℤ)^2 := by
  by_cases h : Rising n b k
  · exact forward hk (fun i hi => rising_mono hi.le hk h)
  · exact backward hb (q_top hb he) hk h

theorem q_past {n b k : ℕ} (htop : Q n b n = 0) (hk : n ≤ k) :
    Q n b k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => exact htop
  | succ k hk ih =>
    rw [Q,ih,B,Nat.choose_eq_zero_of_lt (by omega : n < k+1)]
    simp

theorem q_reverse {n b k : ℕ} (hb : 0 < b) :
    (Q n b k : ℚ) = ((B n (k+1):ℚ)^2 - (Q n b (k+1):ℚ)) / (b:ℚ) := by
  rw [eq_div_iff (by positivity : (b:ℚ) ≠ 0),Q]
  push_cast
  ring

private theorem q_expand' {n b k : ℕ} (hb : 0<b) (r : ℕ) :
    (Q n b k : ℚ) = (∑ j ∈ range r, (-1:ℚ)^j / (b:ℚ)^(j+1) * (B n (k+(j+1)):ℚ)^2)
      + (-1:ℚ)^r / (b:ℚ)^r * (Q n b (k+r):ℚ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih,sum_range_succ, q_reverse (k:=k+r) hb,
        show k+(r+1)=k+r+1 by omega, pow_succ (-1:ℚ) r, pow_succ (b:ℚ) r]
    ring

theorem q_expand {n b r k : ℕ} (hb : 0<b) (htop : Q n b n = 0) (_hk : k≤n) :
    (Q n b k : ℚ) = (∑ j ∈ range r, (-1:ℚ)^j / (b:ℚ)^(j+1) * (B n (k+(j+1)):ℚ)^2) +
      (-1:ℚ)^r / (b:ℚ)^r * (if k+r≤n then (Q n b (k+r):ℚ) else 0) := by
  clear _hk
  have hh := q_expand' (n:=n) (k:=k) hb r
  split
  · exact hh
  · simpa only [q_past htop (show n ≤ k+r by omega), Int.cast_zero] using hh

end AQ
end

/- QDen -/
section
/-!
Prime-power bookkeeping for the coefficientwise quotient. Two simultaneous
carries at a level above r force a carry in the numerator of W, except for
a narrow interval of levels detected by a single binomial factor in D.
-/
namespace AQ
open Finset

private lemma dropCarry {N j m : ℕ} (hm : 0 < m) (hj : j ≤ N)
    (h : m ≤ j%m + (N-j)%m) : N%m < j%m := by
  have ha := Nat.mod_lt j hm
  have hb := Nat.mod_lt (N-j) hm
  have hc := Nat.add_mod j (N-j) m
  rw [Nat.add_sub_of_le hj, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : j%m + (N-j)%m - m < m)] at hc
  omega

private lemma doubleCarry {n r k m : ℕ} (hn : 100000 ≤ n) (hr : 4*r+5 ≤ n) (hr' : n ≤ 4*r+8)
    (hk : k < n) (hm : 0 < m)
    (h : m ≤ k%m + (n-k)%m) (h' : m ≤ k%m + n%m) :
    m ≤ r ∨ m ≤ r%m + k%m ∨
    m ≤ (n-r-(n+r)/2)%m + (n-r-(n-r-(n+r)/2))%m := by
  by_cases hm' : m ≤ r
  · exact Or.inl hm'
  have ha := dropCarry hm hk.le h
  have ht := Nat.mod_lt k hm
  have hlt : m ≤ n := by
    by_contra! hnm
    rw [Nat.mod_eq_of_lt hnm] at ha
    have := Nat.mod_le k m
    omega
  by_cases hb : m ≤ r%m + k%m
  · exact Or.inr (Or.inl hb)
  rw [Nat.mod_eq_of_lt (by omega : r < m)] at hb
  have hl : n < 2*m := by
    by_contra! hmn
    have hc := Nat.mod_eq_sub_mod hlt
    rw [Nat.mod_eq_sub_mod (show m ≤ n - m by omega)] at hc
    have := Nat.mod_le (n-m-m) m
    omega
  rw [Nat.mod_eq_sub_mod hlt,Nat.mod_eq_of_lt (show n-m < m by omega)] at ha h'
  right; right
  rw [Nat.mod_eq_of_lt (by omega : n-r-(n+r)/2 < m),
    Nat.mod_eq_of_lt (by omega : n-r-(n-r-(n+r)/2) < m)]
  omega

private lemma qBNZ {n k : ℕ} (hk : k ≤ n) : B n k ≠ 0 :=
  mul_ne_zero (Nat.choose_ne_zero hk) (Nat.choose_ne_zero (by omega))

private lemma qBVal {p n r k : ℕ} (hp : p.Prime) (hn : 100000 ≤ n)
    (hr : 4*r+5 ≤ n) (hr' : n ≤ 4*r+8) (hk : k < n) :
    padicValNat p (B n k) ≤ Nat.log p (n+k) + Nat.log p r +
      padicValNat p ((k+r).choose r) + padicValNat p ((n-r).choose (n-r-(n+r)/2)) := by
  let : Fact p.Prime := ⟨hp⟩
  let s := Ico 1 (Nat.log p (n+k)+1)
  let a := s.filter (fun i => p^i ≤ k%p^i + (n-k)%p^i)
  let b := s.filter (fun i => p^i ≤ k%p^i + n%p^i)
  let c := s.filter (fun i => p^i ≤ r%p^i + k%p^i)
  let d := s.filter (fun i => p^i ≤ (n-r-(n+r)/2)%p^i + (n-r-(n-r-(n+r)/2))%p^i)
  let u := Ico 1 (Nat.log p r + 1)
  have he : padicValNat p (B n k) = #a + #b := by
    rw [B,padicValNat.mul (Nat.choose_ne_zero hk.le) (Nat.choose_ne_zero (by omega)),
        padicValNat_choose hk.le (Nat.lt_succ_of_le (Nat.log_mono_right (by omega : n ≤ n+k))),
        padicValNat_choose' (lt_add_one (Nat.log p (n+k)))]
  have hec : padicValNat p ((k+r).choose r) = #c := by
    rw [padicValNat_choose' (Nat.lt_succ_of_le (Nat.log_mono_right (by omega : k+r ≤ n+k)))]
  have hed : padicValNat p ((n-r).choose (n-r-(n+r)/2)) = #d := by
    rw [padicValNat_choose (Nat.sub_le _ _) (Nat.lt_succ_of_le (Nat.log_mono_right (by omega : n-r ≤ n+k)))]
  have hab : a ∪ b ⊆ s := union_subset (filter_subset _ _) (filter_subset _ _)
  have hd : a ∩ b ⊆ u ∪ c ∪ d := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    obtain ⟨hs,h1⟩ := mem_filter.mp ha
    rcases doubleCarry hn hr hr' hk (pow_pos hp.pos i) h1 (mem_filter.mp hb).2 with hm | hm | hm
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_Ico.mpr
        ⟨(mem_Ico.mp hs).1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hm)⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hs,hm⟩))))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hs,hm⟩))
  have hs : #s = Nat.log p (n+k) := by simp [s,Nat.card_Ico]
  have hu : #u = Nat.log p r := by simp [u,Nat.card_Ico]
  rw [he, hec, hed, ←card_union_add_card_inter]
  have := card_le_card hab
  have := card_le_card hd
  have := card_union_le (u ∪ c) d
  have := card_union_le u c
  omega

/-- The factor 1 / ((k+t) * choose(k+t+3r,3r)) has simple poles.
At levels dividing k+t, the binomial cannot contribute another carry. -/
private lemma qPoleVal {p n k r t : ℕ} (hp : p.Prime) (ht : 0 < t) (ht' : t+3*r ≤ n) :
    padicValNat p (((k+t+3*r).choose (3*r))*(k+t)) ≤ Nat.log p (n+k) := by
  let : Fact p.Prime := ⟨hp⟩
  have hkt : k+t ≠ 0 := by omega
  have hl : padicValNat p (k+t) ≤ Nat.log p (n+k) :=
    Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by omega : 0 < k+t)
      pow_padicValNat_dvd).trans (by omega))
  rw [padicValNat.mul (Nat.choose_ne_zero (by omega)) hkt, padicValNat_choose'
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega : k+t+3*r ≤ n+k)))]
  have h : {i ∈ Ico 1 (Nat.log p (n+k)+1) | p^i ≤ 3*r % p^i + (k+t) % p^i} ⊆
      Ico (padicValNat p (k+t)+1) (Nat.log p (n+k)+1) := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    refine mem_Ico.mpr ⟨?_,(mem_Ico.mp hi).2⟩
    by_contra! h
    have hx : p^i ∣ k+t := (padicValNat_dvd_iff_le hkt).mpr (by omega)
    rw [Nat.mod_eq_zero_of_dvd hx, add_zero] at hc
    exact (not_le_of_gt (Nat.mod_lt (3*r) (pow_pos hp.pos _))) hc
  have hh := card_le_card h
  rw [Nat.card_Ico] at hh
  simp only [Nat.succ_eq_add_one]
  omega

private lemma qLNZ (n : ℕ) : L n ≠ 0 := by
  simp [L]

private lemma qLVal {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    Nat.log p n ≤ padicValNat p (L n) := by
  let : Fact p.Prime := ⟨hp⟩
  apply (padicValNat_dvd_iff_le (qLNZ n)).mp
  have hh : p^(Nat.log p n) ≤ n := Nat.pow_log_le_self p hn.ne'
  have hu := pow_pos hp.pos (Nat.log p n)
  have he := @dvd_lcm ℕ ℕ _ _ (range n) (fun i => i+1) (p^(Nat.log p n)-1)
    (mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hu] at he
  exact he

private lemma qLogVal {p n k : ℕ} (hp : p.Prime) (hn : 100000 ≤ n) (hk : k < n)
    (hpn : p ≤ n) :
    Nat.log p (n+k) ≤ padicValNat p (L n) + padicValNat p (L (Nat.sqrt (2*n))) := by
  have hv := qLVal hp (by omega : 0 < n)
  by_cases hs : p ≤ Nat.sqrt (2*n)
  · have hm := qLVal hp (show 0 < Nat.sqrt (2*n) from hp.pos.trans_le hs)
    have hh := Nat.le_log_of_pow_le hp.one_lt (show p^1 ≤ Nat.sqrt (2*n) by simpa using hs)
    have hlt : n+k < p^(Nat.log p n + 1 + 1) := by
      rw [pow_succ]
      have h := Nat.lt_pow_succ_log_self hp.one_lt n
      simp only [Nat.succ_eq_add_one] at h
      have := Nat.mul_le_mul_right (p^(Nat.log p n+1)) hp.two_le
      rw [mul_comm _ p]
      omega
    have := Nat.log_lt_of_lt_pow (by omega : n+k ≠ 0) hlt
    omega
  · have hh := Nat.le_log_of_pow_le hp.one_lt (show p^1 ≤ n by simpa using hpn)
    have hlt : n+k < p^2 := by rw [pow_two]; rw [Nat.le_sqrt] at hs; omega
    have := Nat.log_lt_of_lt_pow (by omega : n+k ≠ 0) hlt
    omega

private lemma qLargePrime {p n j : ℕ} (hp : p.Prime) (hj : j ≤ n)
    (hpn : n < p) (hjp : p ≤ n+j) : p ∣ B n j := by
  let : Fact p.Prime := ⟨hp⟩
  apply dvd_mul_of_dvd_right
  apply dvd_of_one_le_padicValNat (p:=p)
  rw [padicValNat_choose' (lt_add_one (Nat.log p (n+j)))]
  apply Finset.card_pos.mpr
  use 1
  apply mem_filter.mpr
  constructor
  · exact mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (by simpa using hjp))⟩
  · rw [pow_one, Nat.mod_eq_of_lt (by omega : j<p), Nat.mod_eq_of_lt hpn]
    omega

private lemma qLargeTail {p n b k : ℕ} (hp : p.Prime) (hpn : n < p) (hjp : p ≤ n+k)
    (hb : ¬ p ∣ b) (he : Q n b n = 0) (hk : k ≤ n) : p^2 ∣ (Q n b k).natAbs := by
  induction hk using Nat.decreasingInduction with
  | self => simp [he]
  | of_succ j hj ih =>
    have ha := qLargePrime hp hj hpn (by omega : p ≤ n+(j+1))
    have hb' : (p^2).Coprime b := (hp.coprime_iff_not_dvd.mpr hb).pow_left _
    apply hb'.dvd_of_dvd_mul_left
    have hh := ih (by omega)
    rw [← Int.natCast_dvd] at hh
    have hs : ((p^2:ℕ):ℤ) ∣ (B n (j+1):ℤ)^2 := by
      rw [Nat.cast_pow]
      exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr ha) _
    rw [Q] at hh
    have hm := dvd_sub hs hh
    rw [sub_sub_cancel, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hm
    exact hm

private lemma qDoubleLog {p n k b : ℕ} (hp : p.Prime) (hn : 100000 ≤ n) (hk : k < n)
    (hb : 0 < b) (he : Q n b n = 0) (hq : (Q n b k).natAbs ≠ 0) :
    2*Nat.log p (n+k) ≤ 2*padicValNat p (L n) + 2*padicValNat p (L (Nat.sqrt (2*n))) +
      2*padicValNat p b + padicValNat p (Q n b k).natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hpn : p ≤ n
  · have := qLogVal hp hn hk hpn
    omega
  by_cases hpk : p ≤ n+k
  · have hl : n+k < p^2 := by
      rw [pow_two]
      have := Nat.mul_le_mul_right p hp.two_le
      omega
    have := Nat.log_lt_of_lt_pow (by omega : n+k ≠ 0) hl
    by_cases hbp : p ∣ b
    · have := one_le_padicValNat_of_dvd hb.ne' hbp
      omega
    have hv := (padicValNat_dvd_iff_le hq).mp (qLargeTail hp (by omega) hpk hbp he hk.le)
    omega
  · have := Nat.log_lt_of_lt_pow (by omega : n+k ≠ 0) (by rw [pow_one]; omega : n+k < p^1)
    omega

private lemma qPositiveD {n r b : ℕ} (hb : 0 < b) : D n r b ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (qLNZ n)) (qLNZ r)) (Nat.choose_ne_zero (Nat.sub_le _ _)))
    (pow_ne_zero _ (qLNZ _))) (pow_ne_zero _ hb.ne')

private lemma qNatDen {n r b k t : ℕ} (hn : 100000 ≤ n)
    (hr : 4*r+5 ≤ n) (hr' : n ≤ 4*r+8) (hk : k < n)
    (ht : 0 < t) (ht' : t+3*r ≤ n) (hb : 0 < b) (he : Q n b n = 0) :
    B n k * (((k+t+3*r).choose (3*r))*(k+t)) ∣
      D n r b * (Q n b k).natAbs * ((k+r).choose r)^3 := by
  by_cases hq : (Q n b k).natAbs = 0
  · simp [hq]
  have hw : (k+r).choose r ≠ 0 := Nat.choose_ne_zero (by omega)
  have hc : (k+t+3*r).choose (3*r) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hd := qPositiveD (n:=n) (r:=r) hb
  have hleft := mul_ne_zero (qBNZ hk.le) (mul_ne_zero hc (by omega : k+t ≠ 0))
  have hright := mul_ne_zero (mul_ne_zero hd hq) (pow_ne_zero 3 hw)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p i hp hi
  let : Fact p.Prime := ⟨hp⟩
  apply (padicValNat_dvd_iff_le hright).mpr
  replace hi := (padicValNat_dvd_iff_le hleft).mp hi
  rw [padicValNat.mul (qBNZ hk.le) (mul_ne_zero hc (by omega))] at hi
  have hv : padicValNat p (D n r b) =
      2 * padicValNat p (L n) + padicValNat p (L r) +
      padicValNat p ((n-r).choose (n-r-(n+r)/2)) +
      2 * padicValNat p (L (Nat.sqrt (2*n))) + 2 * padicValNat p b := by
    have h1 := mul_ne_zero (pow_ne_zero 2 (qLNZ n)) (qLNZ r)
    have h2 := mul_ne_zero h1 (Nat.choose_ne_zero (Nat.sub_le (n-r) ((n+r)/2)))
    have h3 := pow_ne_zero 2 (qLNZ (Nat.sqrt (2*n)))
    rw [D, padicValNat.mul (mul_ne_zero h2 h3) (pow_ne_zero _ hb.ne'),
      padicValNat.mul h2 h3,padicValNat.mul h1 (Nat.choose_ne_zero (Nat.sub_le _ _)),
      padicValNat.mul (pow_ne_zero _ (qLNZ n)) (qLNZ r),padicValNat.pow,padicValNat.pow,padicValNat.pow]
  rw [padicValNat.mul (mul_ne_zero hd hq) (pow_ne_zero 3 hw),
    padicValNat.mul hd hq,padicValNat.pow,hv]
  have := qDoubleLog hp hn hk hb he hq
  have := qBVal hp hn hr hr' hk
  have := qPoleVal hp (k:=k) ht ht'
  have := qLVal hp (by omega : 0 < r)
  omega

theorem qDen {n r b k t : ℕ} (hn : 100000 ≤ n)
    (hr : 4*r+5 ≤ n) (hr' : n ≤ 4*r+8) (hk : k < n)
    (ht : 0 < t) (ht' : t+3*r ≤ n) (hb : 0 < b) (he : Q n b n = 0) :
    ∃ z : ℤ, (D n r b:ℚ) * ((-1:ℚ)^k * (Q n b k:ℚ) / (B n k:ℚ) * W r t k) = z := by
  have hh : ((B n k * (((k+t+3*r).choose (3*r))*(k+t)):ℕ):ℤ) ∣
      (D n r b:ℤ) * Q n b k * ((k+r).choose r : ℤ)^3 := by
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,
      Int.natAbs_natCast,Int.natAbs_natCast]
    exact qNatDen hn hr hr' hk ht ht' hb he
  obtain ⟨z,hz⟩ := hh
  refine ⟨(-1:ℤ)^k * z,?_⟩
  have hc : (B n k:ℚ) ≠ 0 := by exact_mod_cast qBNZ hk.le
  have hw : ((k+t+3*r).choose (3*r):ℚ)*(k+t:ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (Nat.choose_ne_zero (by omega : 3*r ≤ k+t+3*r))
      (by omega : k+t ≠ 0)
  have hh' := congrArg (Int.castRingHom ℚ) hz
  simp only [map_mul,map_pow, map_natCast,Int.coe_castRingHom] at hh'
  rw [W, div_mul_div_comm, ← mul_div_assoc, div_eq_iff (mul_ne_zero hc hw)]
  push_cast at hh' ⊢
  linear_combination (-1:ℚ)^k * hh'

end AQ
end

/- QLCM -/
section
/-! Elementary bound on the least common multiple of the first n positive integers. -/
namespace AQ
open Finset

theorem L_pos (n : ℕ) : 0 < L n :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (by intro i _; exact Nat.succ_ne_zero i))

private lemma toL {n k : ℕ} (hk : 0 < k) (hle : k ≤ n) : k ∣ L n := by
  obtain _|j := k
  · omega
  exact Finset.dvd_lcm (f:=fun i => i+1) (mem_range.mpr (by omega : j<n))

private lemma carry {n p i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hl : n-n/2 < p^i) (hu : p^i ≤ n) : p ∣ n.choose (n/2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hk : n/2 ≤ n := by omega
  have hone : 1 ≤ padicValNat p (n.choose (n/2)) := by
    rw [padicValNat_choose hk (Nat.lt_succ_self _)]
    apply Finset.card_pos.mpr
    refine ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le hp.one_lt hu)⟩, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (by omega : n/2 < p^i), Nat.mod_eq_of_lt hl, Nat.add_sub_of_le hk]
    exact hu
  exact dvd_trans (dvd_pow_self _ (by omega : padicValNat p (n.choose (n/2)) ≠ 0))
    pow_padicValNat_dvd

/-- Only one extra factor of p is needed when a power p^i exceeds ceil(n/2).
A carry at this power puts the factor into the central binomial coefficient. -/
theorem L_split (n : ℕ) : L n ∣ n.choose (n/2) * L (n-n/2) := by
  apply Finset.lcm_dvd
  intro j hj
  have hj' := mem_range.mp hj
  change j+1 ∣ _
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p i hp hd
  have hu : p^i ≤ n := (Nat.le_of_dvd (by omega) hd).trans hj'
  by_cases h : p^i ≤ n-n/2
  · exact dvd_mul_of_dvd_right (toL (pow_pos hp.pos _) h) _
  obtain _|i := i
  · simp
  have ha := carry hp (show 0 < i+1 by omega) (by omega) hu
  rw [pow_succ'] at hu ⊢
  have hall := Nat.mul_le_mul_right (p^i) hp.two_le
  exact mul_dvd_mul ha (toL (pow_pos hp.pos _) (by omega))

private lemma middle (n : ℕ) : n.choose (n/2) ≤ 2^(2*(n/2)) := by
  by_cases h : n%2=0
  · rw [show 2*(n/2)=n by omega]
    exact Nat.choose_le_two_pow _ _
  have sub : ({n/2,n-n/2}:Finset ℕ) ⊆ range (n+1) := by
    intro x hx
    simp only [mem_insert, mem_singleton,mem_range] at hx ⊢
    omega
  have hs := Finset.sum_le_sum_of_subset (f:=n.choose) sub
  rw [sum_pair (by omega : n/2 ≠ n-n/2),Nat.choose_symm (by omega : n/2 ≤ n),
    Nat.sum_range_choose] at hs
  have hpow : (2:ℕ)^n = 2^(2*(n/2))*2 := by rw [←pow_succ, show 2*(n/2)+1=n by omega]
  omega

theorem L_bound (n : ℕ) : L n ≤ 2^(2*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · obtain rfl|rfl := show n=0 ∨ n=1 by omega
      · simp [L]
      · simp [L,Finset.range_one]
    calc
      _ ≤ n.choose (n/2) * L (n-n/2) :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) (L_pos _)) (L_split n)
      _ ≤ 2^(2*(n/2)) * 2^(2*(n-n/2)) := Nat.mul_le_mul (middle n) (ih _ (by omega))
      _ = _ := by rw [←pow_add,show 2*(n/2) + 2*(n-n/2) = 2*n by omega]

end AQ
end

/- QDSize -/
section
/-! The common denominator leaves a strict margin after bounding the sum. -/
namespace AQ

theorem D_pos {n r b : ℕ} (hb : 0 < b) : 0 < D n r b := by
  unfold D
  exact Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (L_pos _) _) (L_pos _))
      (Nat.choose_pos (Nat.sub_le _ _))) (pow_pos (L_pos _) _)) (pow_pos hb _)

private lemma square_vs_power {s : ℕ} (h : 6 ≤ s) : (s+1)^2 ≤ 2^s := by
  induction s, h using Nat.le_induction with
  | base => decide
  | succ s h ih =>
    rw [pow_succ 2]
    have hs : (s+1+1)^2 ≤ (s+1)^2*2 := by nlinarith
    exact hs.trans (Nat.mul_le_mul_right _ ih)

private lemma L_sq (n : ℕ) : L n ^ 2 ≤ 2^(4*n) := by
  have hh := Nat.pow_le_pow_left (L_bound n) 2
  rwa [←pow_mul,show 2*n*2=4*n by omega] at hh

theorem D_bound {n r b : ℕ} (hn : 100000 ≤ n) (hl : 4*r+5 ≤ n) (hu : n ≤ 4*r+8)
    (hb : 68719476736 ≤ b) :
    D n r b * (n+1) * (2:ℕ)^(14*r) < b^r := by
  let s := Nat.sqrt (2*n)
  have hs : 400 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs' : 200*s ≤ n := by
    have ha := Nat.mul_le_mul_right s hs
    have hb' : s*s ≤ 2*n := Nat.sqrt_le _
    omega
  have hn' : n+1 ≤ 2^s := by
    have ha : 2*n < (s+1)^2 := Nat.lt_succ_sqrt' _
    exact (show n+1 ≤ (s+1)^2 by omega).trans (square_vs_power (by omega))
  let a := (n-r).choose (n-r-(n+r)/2)
  have ha : a ≤ 2^(n-r) := Nat.choose_le_two_pow _ _
  have hb' : 2^36 ≤ b := hb
  calc
    _ = L n ^ 2 * L r * a * L s ^ 2 * (n+1) * 2^(14*r) * b^2 := by
      unfold D a s
      ring
    _ ≤ 2^(4*n) * 2^(2*r) * 2^(n-r) * 2^(4*s) * 2^s * 2^(14*r) * b^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (L_sq n) (L_bound r)) ha)
          (L_sq s)) hn'))
    _ < (2^36)^(r-2) * b^2 := by
      apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by omega) _)
      simp only [←pow_add,←pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ b^(r-2) * b^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb' _)
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel (by omega : 2≤r)]

end AQ
end

/- QSize -/
section
/-!
A uniform Archimedean estimate for the weighted Apéry coefficients.
Two of the three binomials in the numerator of W combine with B using
the subset-of-a-subset identity. Vandermonde removes the third one.
The four binomial weights below make the dependence on k cancel.
-/
namespace AQ
open Finset

private lemma vandermondeTerm (a b c d : ℕ) :
    a.choose c * b.choose d ≤ (a+b).choose (c+d) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f:=fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (c,d) ∈ antidiagonal (c+d) from mem_antidiagonal.mpr rfl)

private lemma factorialStep (r : ℕ) :
    (3*(r+1)).choose (2*(r+1)) * ((2*r+2)*(2*r+1)*(r+1)) =
    (3*r).choose (2*r) * ((3*r+3)*(3*r+2)*(3*r+1)) := by
  have ha := Nat.choose_mul_factorial_mul_factorial (show 2*(r+1) ≤ 3*(r+1) by omega)
  have hb := Nat.choose_mul_factorial_mul_factorial (show 2*r ≤ 3*r by omega)
  rw [show 3*(r+1)-2*(r+1)=r+1 by omega, show 3*(r+1)=3*r+3 by omega,
      show 2*(r+1)=2*r+2 by omega] at ha
  rw [show 3*r-2*r=r by omega] at hb
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (2*r)) (Nat.factorial_pos r))
  rw [show 3*(r+1)=3*r+3 by omega,show 2*(r+1)=2*r+2 by omega]
  simp only [Nat.factorial_succ] at ha
  calc
    _ = (3*r+3) * ((3*r+2) * ((3*r+1) * (3*r).factorial)) := by
      convert ha using 1
      ring
    _ = _ := by rw [←hb]; ring

private lemma centralStep (r : ℕ) (h : 4 ≤ r) :
    6 * (3*r).choose (2*r) ≤ (3*(r+1)).choose (2*(r+1)) := by
  have hu : 6*((2*r+2)*(2*r+1)*(r+1)) ≤ (3*r+3)*(3*r+2)*(3*r+1) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<(2*r+2)*(2*r+1)*(r+1) by positivity)
  rw [factorialStep, mul_comm 6, mul_assoc]
  exact Nat.mul_le_mul_left _ hu

private lemma central (r : ℕ) : 6^r ≤ 4*(3*r).choose (2*r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    by_cases hr : 4 ≤ r
    · rw [pow_succ']
      calc
        _ ≤ 6*(4*(3*r).choose (2*r)) := Nat.mul_le_mul_left _ ih
        _ = 4*(6*(3*r).choose (2*r)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (centralStep r hr)
    rcases (by omega : r=0 ∨ r=1 ∨ r=2 ∨ r=3) with rfl|rfl|rfl|rfl <;> decide +kernel

private lemma lowerDenom {r t k : ℕ} (ht : r+1 ≤ t) :
    (k+r).choose r * 6^r ≤ 4*((k+t+3*r).choose (3*r)*(k+t)) := by
  have hv := vandermondeTerm (k+r) (3*r) r (2*r)
  rw [show r+2*r=3*r by omega] at hv
  calc
    _ ≤ (k+r).choose r * (4*(3*r).choose (2*r)) := Nat.mul_le_mul_left _ (central r)
    _ = 4*((k+r).choose r * (3*r).choose (2*r)) := by ring
    _ ≤ 4*((k+r+3*r).choose (3*r)) := Nat.mul_le_mul_left _ hv
    _ ≤ 4*((k+t+3*r).choose (3*r)) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))

private lemma shuffle {n k r : ℕ} (hk : k+r ≤ n) :
    (k+r).choose r ^2 * B n (k+r) =
    B n k * (n-k).choose r * (n+k+r).choose r := by
  have ha := Nat.choose_mul (n:=n) (show k ≤ k+r by omega)
  rw [show k+r-k=r by omega,
    show (k+r).choose k=(k+r).choose r by
      simpa using Nat.choose_symm (show r ≤ k+r by omega)] at ha
  have hb := Nat.choose_mul (n:=n+k+r) (show r ≤ k+r by omega)
  rw [show n+k+r-r=n+k by omega,show k+r-r=k by omega] at hb
  unfold B
  rw [←add_assoc n k r]
  calc
    _ = (n.choose (k+r) * (k+r).choose r) *
        ((n+k+r).choose (k+r) * (k+r).choose r) := by ring
    _ = _ := by rw [ha,hb]; ring

private lemma weighted {n k : ℕ} (hk : k ≤ n) {u v : ℚ}
    (hu : 0 < u) (hv : u*v=1) :
    (n.choose k:ℚ) ≤ (u+1)^n * v^k := by
  have h : u^k * 1^(n-k) * (n.choose k:ℚ) ≤ (u+1)^n := by
    rw [add_pow]
    exact single_le_sum (f:=fun i => u^i * 1^(n-i) * (n.choose i:ℚ))
      (fun i _ => by positivity) (mem_range.mpr (by omega : k<n+1))
  have hv' : 0 < v := pos_of_mul_pos_right (hv.symm ▸ (by decide : (0:ℚ)<1)) hu.le
  calc
    _ = u^k * 1^(n-k) * (n.choose k:ℚ) * v^k := by
      rw [one_pow,mul_one,mul_comm (u^k),mul_assoc, ←mul_pow,hv,one_pow,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

private lemma weights {n k r : ℕ} (hk : k+r ≤ n) :
    (((11/4:ℚ)^n * (4/7)^(k+r)) * ((5/3)^(n+k+r) * (3/2)^(k+r))) *
      (((5/3)^(n-k) * (3/2)^r) * ((7/6)^(n+k+r) * 6^r)) =
    (1925/216:ℚ)^n * 15^r := by
  calc
    _ = (11/4:ℚ)^n * ((5/3)^(n+k+r) * (5/3)^(n-k)) * (7/6)^(n+(k+r)) *
        ((4/7) * (3/2))^(k+r) * ((3/2)*6)^r := by
      rw [mul_pow,mul_pow,← add_assoc n k r]
      ring
    _ = _ := by
      rw [←pow_add,show n+k+r+(n-k) = n*2+r by omega,
          pow_add (5/3:ℚ),pow_mul,pow_add (7/6:ℚ)]
      calc
        _ = ((11/4:ℚ) * (5/3)^2 * (7/6))^n *
            ((4/7)*(3/2)*(7/6))^(k+r) * ((5/3)*((3/2)*6))^r := by
          simp only [mul_pow]
          rw [←pow_mul (5/3:ℚ) 2 n, mul_comm 2 n, pow_mul]
          ring
        _ = _ := by norm_num

private lemma product {n k r : ℕ} (hk : k+r ≤ n) :
    (B n (k+r):ℚ) * (n-k).choose r * (n+k+r).choose r ≤
      (1925/216:ℚ)^n * 15^r := by
  have ha := weighted hk (u:=7/4) (v:=4/7) (by norm_num) (by norm_num)
  have hb := weighted (show k+r ≤ n+k+r by omega) (u:=2/3) (v:=3/2)
    (by norm_num) (by norm_num)
  have hc := weighted (show r ≤ n-k by omega) (u:=2/3) (v:=3/2)
    (by norm_num) (by norm_num)
  have hd := weighted (show r ≤ n+k+r by omega) (u:=1/6) (v:=6)
    (by norm_num) (by norm_num)
  rw [show (7/4:ℚ)+1=11/4 by norm_num] at ha
  rw [show (2/3:ℚ)+1=5/3 by norm_num] at hb hc
  rw [show (1/6:ℚ)+1=7/6 by norm_num] at hd
  unfold B
  rw [← add_assoc n k r,Nat.cast_mul,mul_assoc _ (_ : ℚ) (((n+k+r).choose r):ℚ),
    ←weights hk]
  exact mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity))
    (mul_le_mul hc hd (by positivity) (by positivity)) (by positivity) (by positivity)

private lemma geometric {n r : ℕ} (h0 : 100000 ≤ n) (hu : n ≤ 4*r+8) :
    4 * ((1925/216:ℚ)^n * 15^r) ≤ (2:ℚ)^(14*r) * 6^r := by
  have hsmall : (31/32:ℚ)^r ≤ (1/2:ℚ)^32 := by
    calc
      _ ≤ (31/32:ℚ)^(32*32) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ 4 * ((1925/216:ℚ)^(4*r+8) * 15^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hu) (by positivity)) (by norm_num)
    _ = (4*(1925/216:ℚ)^8) * ((1925/216)^4*15)^r := by
      rw [pow_add,pow_mul,mul_pow]
      ring
    _ ≤ (4*(1925/216:ℚ)^8) * ((2^14*6)*(31/32))^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ = (4*(1925/216:ℚ)^8*(31/32)^r) * (2^(14*r)*6^r) := by
      rw [mul_pow,mul_pow,pow_mul]
      ring
    _ ≤ 1 * ((2:ℚ)^(14*r)*6^r) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℚ) ≤ 4*(1925/216)^8)).trans
        (by norm_num)
    _ = _ := one_mul _

/-- Uniform Archimedean bound for the weighted square of an Apéry
coefficient divided by the unshifted coefficient. -/
theorem size {r t k n : ℕ} (h0 : 100000 ≤ n) (hu : n ≤ 4*r+8)
    (ht : r+1 ≤ t) (hk : k+r ≤ n) :
    W r t k * (B n (k+r):ℚ)^2 / (B n k:ℚ) ≤ (2:ℚ)^(14*r) := by
  have hb : (0:ℚ) < B n k := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega : k ≤ n))
      (Nat.choose_pos (by omega : k ≤ n+k))
  have hd : (0:ℚ) < ((k+t+3*r).choose (3*r):ℚ)*(k+t:ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega : 3*r ≤ k+t+3*r))
      (by omega : 0 < k+t)
  have hsh : ((k+r).choose r:ℚ)^2 * B n (k+r) =
      (B n k:ℚ) * (n-k).choose r * (n+k+r).choose r := by
    exact_mod_cast shuffle hk
  have hv : ((k+r).choose r:ℚ) * 6^r ≤ 4*((k+t+3*r).choose (3*r)*(k+t:ℚ)) := by
    exact_mod_cast lowerDenom (k:=k) ht
  have hg := (mul_le_mul_of_nonneg_left (product hk) (by norm_num : (0:ℚ) ≤ 4)).trans
    (geometric h0 hu)
  rw [W,div_le_iff₀ hb,div_mul_eq_mul_div,div_le_iff₀ hd]
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < 4*6^r by positivity)
  calc
    _ = ((k+r).choose r:ℚ) * 6^r * (B n k:ℚ) *
        (4 * ((B n (k+r):ℚ) * (n-k).choose r * (n+k+r).choose r)) := by
      calc
        _ = ((k+r).choose r:ℚ)*6^r*(B n (k+r):ℚ)*4 *
            (((k+r).choose r:ℚ)^2 * B n (k+r)) := by ring
        _ = _ := by rw [hsh]; ring
    _ ≤ (4*((k+t+3*r).choose (3*r)*(k+t:ℚ))) * (B n k:ℚ) *
          ((2:ℚ)^(14*r)*6^r) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hv hb.le) hg (by positivity) (by positivity)
    _ = _ := by ring
end AQ
end

/- QTail -/
section
/-! The integral linear form has absolute value strictly below one.
The sum contains n+1 terms. All those with k+r beyond n vanish. -/
namespace AQ
open Finset OMA.S_oeis_a005259

private theorem term_le {n b r t : ℕ} (hn : 100000 ≤ n) (hu : n ≤ 4*r+8)
    (hb : 0 < b) (he : (aperyPoly n).eval (-1/(b:ℚ))=0) (ht : r+1 ≤ t) (k : ℕ) :
    |(-1:ℚ)^k * (Q n b (k+r):ℚ) / (B n k:ℚ) * W r t k| ≤ (2:ℚ)^(14*r) := by
  by_cases hk : k+r ≤ n
  · have hq := q_bound hb he (k+r) hk
    have hq0 : 0 ≤ (Q n b (k+r):ℚ) := by exact_mod_cast hq.1
    have hq1 : (Q n b (k+r):ℚ) ≤ (B n (k+r):ℚ)^2 := by exact_mod_cast hq.2
    have hw : 0 ≤ W r t k := by unfold W; positivity
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hq0, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hw,
        div_mul_eq_mul_div, mul_comm _ (W r t k)]
    exact le_trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hw) (Nat.cast_nonneg _))
      (size hn hu ht hk)
  · rw [q_past (q_top hb he) (by omega : n ≤ k+r), Int.cast_zero,mul_zero,
        zero_div, zero_mul, abs_zero]
    positivity

theorem tail_lt {n b r t : ℕ} (hn : 100000 ≤ n) (hl : 4*r+5 ≤ n) (hu : n ≤ 4*r+8)
    (hb : 68719476736 ≤ b) (he : (aperyPoly n).eval (-1/(b:ℚ))=0) (ht : r+1 ≤ t) :
    |(D n r b:ℚ) * ((-1:ℚ)^r / (b:ℚ)^r *
      ∑ k ∈ range (n+1), (-1:ℚ)^k * (Q n b (k+r):ℚ) / (B n k:ℚ) * W r t k)| < 1 := by
  have hb' : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  let f (k : ℕ) := (-1:ℚ)^k * (Q n b (k+r):ℚ) / (B n k:ℚ) * W r t k
  have hs : |∑ k ∈ range (n+1), f k| ≤ ((n+1:ℕ):ℚ) * 2^(14*r) := by
    refine le_trans (abs_sum_le_sum_abs f (range (n+1))) ?_
    have hsum := sum_le_card_nsmul (range (n+1)) (fun k => |f k|) ((2:ℚ)^(14*r))
      (fun k _ => term_le hn hu (by omega : 0 < b) he ht k)
    rwa [card_range, nsmul_eq_mul] at hsum
  rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow,
      abs_of_nonneg hb'.le, abs_of_nonneg (Nat.cast_nonneg _),div_mul_eq_mul_div,
      one_mul,←mul_div_assoc,div_lt_one (pow_pos hb' _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) ?_
  rw [←mul_assoc]
  exact_mod_cast D_bound hn hl hu hb

end AQ
end

/- QDifference -/
section
/-! The alternating binomial sum annihilates all polynomials of degree below n. -/
namespace AQ
open Polynomial Finset

private theorem differencePowers {n k : ℕ} (h : k < n) :
    (∑ m ∈ range (n+1), (-1:ℚ)^m * (n.choose m:ℚ) * (m:ℚ)^k) = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      have hz := add_pow (-1:ℚ) 1 (n+1)
      simpa using hz.symm
    | succ k =>
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero]
      calc
        _ = ∑ m ∈ range (n+1), (-(n+1:ℚ)) *
            ((-1:ℚ)^m * (n.choose m:ℚ)) * ((m:ℚ)+1)^k := by
          apply sum_congr rfl
          intro m _
          have hr := congrArg (fun x : ℕ => (x:ℚ)) (Nat.add_one_mul_choose_eq n m)
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hr
          rw [Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
          linear_combination -(-1:ℚ)^m * ((m:ℚ)+1)^k * hr.symm
        _ = 0 := by
          simp only [add_pow (R:=ℚ) _ 1 k, one_pow, mul_one, mul_sum]
          rw [sum_comm]
          apply sum_eq_zero
          intro i hi
          have hp := ih (k:=i) (by have := mem_range.mp hi; omega)
          calc
            _ = (-(n+1:ℚ)) * (k.choose i:ℚ) *
                ∑ m ∈ range (n+1), (-1:ℚ)^m * (n.choose m:ℚ) * (m:ℚ)^i := by
              rw [mul_sum]
              apply sum_congr rfl
              intro m _
              ring
            _ = 0 := by rw [hp, mul_zero]

theorem difference {n : ℕ} (P : ℚ[X]) (h : P.natDegree < n) :
    (∑ m ∈ range (n+1), (-1:ℚ)^m * (n.choose m:ℚ) * P.eval (m:ℚ)) = 0 := by
  simp only [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have hp := differencePowers (n:=n) (k:=i) (by have := mem_range.mp hi; omega)
  calc
    _ = P.coeff i * ∑ m ∈ range (n+1), (-1:ℚ)^m * (n.choose m:ℚ) * (m:ℚ)^i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      ring
    _ = 0 := by rw [hp, mul_zero]

end AQ
end

/- QOrth -/
section
/-!
For a shift j in 1,...,r, cancellation leaves a polynomial of degree n−1
against the alternating binomial weight of order n.
-/

namespace AQ
open Finset Polynomial
namespace Orth

/-- Product of the next d integers after a. -/
def A (a d : ℕ) := (a+1).ascFactorial d

private lemma facA (a d : ℕ) : a.factorial * A a d = (a+d).factorial :=
  Nat.factorial_mul_ascFactorial a d

private lemma A_split (a d e : ℕ) : A a d * A (a+d) e = A a (d+e) := by
  unfold A
  rw [show a+d+1=a+1+d by omega, Nat.ascFactorial_mul_ascFactorial]

private lemma B_fact {n m : ℕ} (hm : m ≤ n) :
    B n m * m.factorial^2 * (n-m).factorial = (n+m).factorial := by
  unfold B
  calc
    _ = (n+m).choose m * (n.choose m * m.factorial * (n-m).factorial) * m.factorial := by ring
    _ = _ := by
      rw [Nat.choose_mul_factorial_mul_factorial hm, Nat.add_choose_mul_factorial_mul_factorial]

private lemma ratio {n k j : ℕ} (h : k+j ≤ n) :
    B n (k+j) * A k j ^ 2 = B n k * A (n+k) j * A (n-(k+j)) j := by
  apply Nat.mul_right_cancel (show 0 < k.factorial^2 * (n-(k+j)).factorial from
    Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _))
  calc
    _ = B n (k+j) * (k.factorial * A k j)^2 * (n-(k+j)).factorial := by ring
    _ = (n+(k+j)).factorial := by rw [facA, B_fact h]
    _ = (B n k * k.factorial^2 * ((n-(k+j)).factorial * A (n-(k+j)) j)) * A (n+k) j := by
      rw [facA, show n-(k+j)+j=n-k by omega, B_fact (by omega : k ≤ n), facA, Nat.add_assoc]
    _ = _ := by ring

/-- The factor indexed by k+t,...,k+t+3r is a consecutive part of
the ascending factorial starting at k+j+1. -/
private lemma interval {n r t j : ℕ} (ht : j+1 ≤ t) (hn : t+3*r ≤ n) (k : ℕ) :
    (n+(k+j)).choose (k+j) * n.factorial =
      A (k+j) (t-j-1) * ((3*r).factorial * ((k+t+3*r).choose (3*r) * (k+t))) *
        A (k+t+3*r) (n-(t-j+3*r)) := by
  have hc : (3*r).factorial * ((k+t+3*r).choose (3*r) * (k+t)) = A (k+t-1) (3*r+1) := by
    apply Nat.mul_left_cancel (Nat.factorial_pos (k+t-1))
    rw [facA, show k+t-1+(3*r+1)=k+t+3*r by omega]
    have hf : (k+t) * (k+t-1).factorial = (k+t).factorial := by
      have hh := Nat.factorial_succ (k+t-1)
      rw [Nat.sub_add_cancel (by omega : 1≤k+t)] at hh
      exact hh.symm
    calc
      _ = (k+t+3*r).choose (3*r) * ((k+t) * (k+t-1).factorial) * (3*r).factorial := by ring
      _ = _ := by rw [hf, Nat.add_choose_mul_factorial_mul_factorial]
  have hy : (n+(k+j)).choose (k+j) * n.factorial = A (k+j) n := by
    unfold A
    rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.add_comm (k+j) n,
      Nat.choose_symm_add (a:=n), Nat.mul_comm]
  rw [hy, hc, show k+t-1 = k+j+(t-j-1) by omega, A_split,
    show k+t+3*r=k+j+(t-j-1+(3*r+1)) by omega, A_split,
    show t-j-1+(3*r+1)+(n-(t-j+3*r))=n by omega]

/-- Product left after removing two of the three copies of A k j
and the entire denominator of the weight. -/
def core (n r t j k : ℕ) :=
  (3*r).factorial * A (k+j) (t-j-1) * A (k+t+3*r) (n-(t-j+3*r)) *
    A (n+k) j * A (n-(k+j)) j * A k j * A (k+j) (r-j)^3

private lemma cross {n k j r t : ℕ} (ht : r+1 ≤ t) (hn : t+3*r ≤ n)
    (hj : j ≤ r) (hk : k+j ≤ n) :
    n.factorial * r.factorial^3 * B n (k+j)^2 * (k+r).choose r ^3 =
      n.choose (k+j) * core n r t j k * B n k * ((k+t+3*r).choose (3*r)*(k+t)) := by
  have hw : r.factorial * (k+r).choose r = A k j * A (k+j) (r-j) := by
    rw [A_split, Nat.add_sub_of_le hj]
    exact (Nat.ascFactorial_eq_factorial_mul_choose k r).symm
  calc
    _ = n.choose (k+j) * ((n+(k+j)).choose (k+j) * n.factorial) * B n (k+j) *
        (r.factorial * (k+r).choose r)^3 := by unfold B; ring
    _ = n.choose (k+j) * (A (k+j) (t-j-1) *
        ((3*r).factorial * ((k+t+3*r).choose (3*r) * (k+t))) *
          A (k+t+3*r) (n-(t-j+3*r))) * (B n (k+j) * A k j^2) *
          A k j * A (k+j) (r-j)^3 := by
      rw [interval (by omega : j+1 ≤ t) hn, hw]
      ring
    _ = _ := by rw [ratio hk]; unfold core; ring

private noncomputable def rise (u : ℚ[X]) : ℕ → ℚ[X]
  | 0 => 1
  | d+1 => (u + C ((d:ℚ)+1)) * rise u d

private lemma rise_eval {u : ℚ[X]} {a : ℕ} {x : ℚ} (h : u.eval x = (a:ℚ)) (d : ℕ) :
    (rise u d).eval x = (A a d:ℚ) := by
  induction d with
  | zero => simp [rise, A]
  | succ d ih =>
    rw [rise, eval_mul, eval_add, eval_C, h, ih]
    unfold A
    rw [Nat.ascFactorial_succ]
    push_cast
    ring

private lemma rise_degree {u : ℚ[X]} (h : u.natDegree ≤ 1) (d : ℕ) :
    (rise u d).natDegree ≤ d := by
  induction d with
  | zero => simp [rise]
  | succ d ih =>
    rw [rise]
    apply natDegree_mul_le.trans
    have hu := natDegree_add_le u (C ((d:ℚ)+1))
    rw [natDegree_C] at hu
    omega

private lemma rise_zero {u : ℚ[X]} {x : ℚ} {d i : ℕ} (hi : i < d)
    (h : u.eval x + ((i:ℚ)+1) = 0) : (rise u d).eval x = 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [rise, eval_mul, eval_add, eval_C]
    by_cases he : i=d
    · subst i; rw [h, zero_mul]
    rw [ih (by omega), mul_zero]

private noncomputable def poly (n r t j : ℕ) : ℚ[X] :=
  C ((3*r).factorial:ℚ) * rise X (t-j-1) *
    rise (X + C ((t-j+3*r:ℕ):ℚ)) (n-(t-j+3*r)) *
    rise (X+C ((n-j:ℕ):ℚ)) j * rise (C (n:ℚ)-X) j *
    rise (X-C (j:ℚ)) j * rise X (r-j)^3

private lemma poly_eval {n r t j k : ℕ} (ht : j+1 ≤ t) (hk : k+j ≤ n) :
    (poly n r t j).eval ((k+j:ℕ):ℚ) = (core n r t j k:ℚ) := by
  have hw : (X + C ((t-j+3*r:ℕ):ℚ)).eval ((k+j:ℕ):ℚ) = ((k+t+3*r:ℕ):ℚ) := by
    rw [eval_add, eval_X, eval_C, ← Nat.cast_add, show k+j+(t-j+3*r)=k+t+3*r by omega]
  have hv : (X+C ((n-j:ℕ):ℚ)).eval ((k+j:ℕ):ℚ) = ((n+k:ℕ):ℚ) := by
    rw [eval_add, eval_X, eval_C, ← Nat.cast_add, show k+j+(n-j)=n+k by omega]
  have hy : (C (n:ℚ)-X).eval ((k+j:ℕ):ℚ) = ((n-(k+j):ℕ):ℚ) := by
    rw [eval_sub, eval_X, eval_C, Nat.cast_sub hk]
  have hz : (X-C (j:ℚ)).eval ((k+j:ℕ):ℚ) = (k:ℚ) := by
    rw [eval_sub, eval_X, eval_C, Nat.cast_add, add_sub_cancel_right]
  unfold poly core
  simp only [eval_mul, eval_C, eval_pow, rise_eval hw, rise_eval hv, rise_eval hy,
    rise_eval hz, rise_eval (a:=k+j) eval_X, Nat.cast_mul, Nat.cast_pow]

private lemma poly_zero {n r t j m : ℕ} (hm : m < j) : (poly n r t j).eval (m:ℚ) = 0 := by
  have hv : (X-C (j:ℚ)).eval (m:ℚ) + (((j-m-1:ℕ):ℚ)+1) = 0 := by
    rw [eval_sub, eval_X, eval_C, Nat.cast_sub (by omega : 1 ≤ j-m), Nat.cast_sub hm.le]
    push_cast
    ring
  unfold poly
  simp only [eval_mul, rise_zero (by omega : j-m-1 < j) hv, mul_zero, zero_mul]

private lemma poly_degree {n r t j : ℕ} (ht : r+1 ≤ t) (hn : t+3*r ≤ n) (hj : j ≤ r) :
    (poly n r t j).natDegree < n := by
  have hx : (X:ℚ[X]).natDegree ≤ 1 := by simp
  have hy (a : ℚ) : (X+C a).natDegree ≤ 1 := by simp
  have hz (a : ℚ) : (C a-X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hu (a : ℚ) : (X-C a).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have mul {f g : ℚ[X]} {a b : ℕ} (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
      (f*g).natDegree ≤ a+b := natDegree_mul_le.trans (Nat.add_le_add hf hg)
  unfold poly
  apply lt_of_le_of_lt (mul
    (mul (mul (mul (mul (mul (natDegree_C _).le (rise_degree hx _))
      (rise_degree (hy _) _)) (rise_degree (hy _) _)) (rise_degree (hz _) _))
      (rise_degree (hu _) _))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left 3 (rise_degree hx _))))
  omega

private lemma scaled {n r t j k : ℕ} (ht : r+1 ≤ t) (hn : t+3*r ≤ n) (hj : j ≤ r)
    (hk : k+j ≤ n) :
    (n.factorial:ℚ) * (r.factorial:ℚ)^3 *
      ((B n (k+j):ℚ)^2 / (B n k:ℚ) * W r t k) =
        (n.choose (k+j):ℚ) * (poly n r t j).eval ((k+j:ℕ):ℚ) := by
  have hb : (B n k:ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (mul_ne_zero
      (Nat.choose_ne_zero (by omega : k ≤ n)) (Nat.choose_ne_zero (by omega : k ≤ n+k)))
  have hc : ((k+t+3*r).choose (3*r):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
  have hd : (k+t:ℚ) ≠ 0 := by exact_mod_cast (show k+t ≠ 0 by omega)
  rw [poly_eval (by omega : j+1 ≤ t) hk, W, div_mul_div_comm, ← mul_div_assoc,
    div_eq_iff (mul_ne_zero hb (mul_ne_zero hc hd))]
  have h := congrArg (fun x : ℕ => (x:ℚ)) (cross ht hn hj hk)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at h ⊢
  linear_combination h

end Orth

open Orth in
/-- Each of the first r positive shifts is killed by the weight W. -/
theorem orth {n r t j : ℕ} (ht : r+1 ≤ t) (hn : t+3*r ≤ n)
    (_hj : 1 ≤ j) (hjr : j ≤ r) :
    (∑ k ∈ range (n+1-j), (-1:ℚ)^k * (B n (k+j):ℚ)^2 / (B n k:ℚ) * W r t k) = 0 := by
  have h := difference (poly n r t j) (poly_degree ht hn hjr)
  let f := fun m : ℕ => (-1:ℚ)^m * (n.choose m:ℚ) * (poly n r t j).eval (m:ℚ)
  change ∑ m ∈ range (n+1), f m = 0 at h
  have hh : ∑ m ∈ range j, f m = 0 := by
    apply sum_eq_zero
    intro m hm
    unfold f
    rw [poly_zero (mem_range.mp hm), mul_zero]
  rw [show n+1=j+(n+1-j) by omega, sum_range_add, hh, zero_add] at h
  have ha : (-1:ℚ)^j * (n.factorial:ℚ) * (r.factorial:ℚ)^3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  apply mul_left_cancel₀ ha
  rw [mul_zero, ← h, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k+j ≤ n := by have := mem_range.mp hk; omega
  unfold f
  rw [Nat.add_comm j k, pow_add]
  linear_combination ((-1:ℚ)^k * (-1:ℚ)^j) * scaled ht hn hjr hk'

end AQ
end

/- QSum -/
section
/-! Reverse the recurrence for r steps. Orthogonality kills each of the
first r summands, leaving the shifted tail with the factor b^(-r). -/
namespace AQ
open Finset

private theorem extendedQ {n b r k : ℕ} (hb : 0 < b) (hq : Q n b n = 0) (hk : k ≤ n) :
    (Q n b k : ℚ) = (∑ j ∈ range r, (-1:ℚ)^j / (b:ℚ)^(j+1) * (B n (k+(j+1)):ℚ)^2) +
      (-1:ℚ)^r / (b:ℚ)^r * (Q n b (k+r):ℚ) := by
  rw [q_expand (r:=r) hb hq hk]
  split
  · rfl
  · rw [q_past hq (by omega : n ≤ k+r),Int.cast_zero]

private theorem fullRange {n j r t : ℕ}
    (ho : (∑ k ∈ range (n+1-j), (-1:ℚ)^k * (B n (k+j):ℚ)^2 / (B n k:ℚ) * W r t k) = 0) :
    (∑ k ∈ range (n+1), (-1:ℚ)^k * (B n (k+j):ℚ)^2 / (B n k:ℚ) * W r t k) = 0 := by
  rw [←ho]
  symm
  apply sum_subset (range_mono (Nat.sub_le _ _))
  intro i _ hi
  rw [mem_range] at hi
  have hh : B n (i+j) = 0 := by
    rw [B,Nat.choose_eq_zero_of_lt (by omega : n < i+j),zero_mul]
  simp [hh]

theorem reduceSum {n b r t : ℕ}
    (hb : 0 < b) (hq : Q n b n = 0) (ht : r+1 ≤ t) (ht' : t+3*r ≤ n) :
    (∑ k ∈ range (n+1), (-1:ℚ)^k * (Q n b k:ℚ) / (B n k:ℚ) * W r t k) =
    (-1:ℚ)^r / (b:ℚ)^r *
      ∑ k ∈ range (n+1), (-1:ℚ)^k * (Q n b (k+r):ℚ) / (B n k:ℚ) * W r t k := by
  have hh : (∑ j ∈ range r, (-1:ℚ)^j / (b:ℚ)^(j+1) *
      ∑ k ∈ range (n+1), (-1:ℚ)^k * (B n (k+(j+1)):ℚ)^2 / (B n k:ℚ) * W r t k) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [fullRange (orth ht ht' (by omega : 1 ≤ j+1) (by omega)),mul_zero]
  simp only [mul_sum] at hh
  rw [sum_comm] at hh
  rw [←zero_add ((-1:ℚ)^r / (b:ℚ)^r * _),←hh,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [extendedQ (r:=r) hb hq (by omega : k ≤ n),mul_add,add_div,add_mul]
  congr 1
  · rw [mul_sum,div_eq_mul_inv,sum_mul,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · ring

end AQ
end

/- QInterpMom -/
section
/-!
Sliding a consecutive block of poles by one and taking a difference
extends it by one pole. This converts the rational identities into
all moments of the common-denominator sequence up to degree n-4r-1.
-/
namespace AQ
open Finset Polynomial
namespace Moments

private def V (r j d k : ℕ) : ℚ :=
  ((k+r).choose r : ℚ)^3 * (3*r).factorial * (k+j).factorial /
    ((k+j+3*r+d+1).factorial : ℚ)

private lemma fac_ne (m : ℕ) : (m.factorial:ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma choose_ne {m j : ℕ} (h : j ≤ m) : (m.choose j : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_ne_zero h)

private lemma V_zero (r j k : ℕ) : V r j 0 k = W r (j+1) k := by
  have hc : (((k+j+1+3*r).choose (3*r)):ℚ) * (((k+j+1).factorial):ℚ) *
      (((3*r).factorial):ℚ) = ((k+j+1+3*r).factorial:ℚ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (k+j+1) (3*r)
  rw [Nat.factorial_succ,Nat.cast_mul] at hc
  unfold V W
  rw [Nat.add_zero,show k+j+3*r+1=k+j+1+3*r by omega,show k+(j+1)=k+j+1 by omega,
    ← Nat.cast_add (m:=k) (n:=j+1),show k+(j+1)=k+j+1 by omega]
  apply (div_eq_div_iff (fac_ne _) (mul_ne_zero (choose_ne (by omega)) (Nat.cast_ne_zero.mpr (by omega)))).mpr
  rw [← hc]
  ring

private lemma V_shift (r j d k : ℕ) :
    ((k:ℚ)+j+1)*V r j (d+1) k = V r (j+1) d k := by
  unfold V
  rw [show k+(j+1)+3*r+d+1 = k+j+3*r+(d+1)+1 by omega,show k+(j+1)=k+j+1 by omega,
    Nat.factorial_succ (k+j)]
  push_cast
  ring

private lemma V_diff (r j d k : ℕ) :
    (3*(r:ℚ)+d+1)*V r j (d+1) k = V r j d k - V r (j+1) d k := by
  rw [← V_shift]
  have h : ((k:ℚ)+j+3*r+d+1+1)*V r j (d+1) k = V r j d k := by
    unfold V
    rw [show k+j+3*r+(d+1)+1 = k+j+3*r+d+1+1 by omega,
      Nat.factorial_succ (k+j+3*r+d+1),Nat.cast_mul]
    rw [show ((k:ℚ)+j+3*r+d+1+1)=((k+j+3*r+d+1+1:ℕ):ℚ) by push_cast; ring]
    have hn : ((k+j+3*r+d+1+1:ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hn]
  linear_combination h

private theorem extended {n r : ℕ} (a : ℕ → ℚ)
    (hs : ∀ t : ℕ, r+1 ≤ t → t+3*r ≤ n → ∑ k ∈ range (n+1), a k * W r t k = 0)
    (d j : ℕ) (hj : r ≤ j) (hu : j+3*r+d+1 ≤ n) (i : ℕ) (hi : i ≤ d) :
    ∑ k ∈ range (n+1), a k * V r j d k * (k:ℚ)^i = 0 := by
  induction d generalizing i j with
  | zero =>
    have : i = 0 := by omega
    simpa only [this,pow_zero,mul_one,V_zero] using hs (j+1) (by omega) (by omega)
  | succ d ih =>
    have low (l : ℕ) (hl : l ≤ d) :
        ∑ k ∈ range (n+1), a k * V r j (d+1) k * (k:ℚ)^l = 0 := by
      apply mul_left_cancel₀ (by positivity : 3*(r:ℚ)+d+1 ≠ 0)
      rw [mul_zero,mul_sum]
      have h := congrArg₂ (· - ·) (ih j hj (by omega) l hl)
        (ih (j+1) (by omega) (by omega) l hl)
      rw [sub_zero,←sum_sub_distrib] at h
      rw [← h]
      refine sum_congr rfl fun k _ => ?_
      linear_combination a k * (k:ℚ)^l * V_diff r j d k
    cases i with
    | zero => exact low 0 (by omega)
    | succ i =>
      have h := congrArg₂ (· - ·) (ih (j+1) (by omega) (by omega) i (by omega))
        (congrArg (fun x : ℚ => ((j:ℚ)+1)*x) (low i (by omega)))
      rw [mul_zero,sub_zero,mul_sum,←sum_sub_distrib] at h
      rw [← h]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ]
      linear_combination a k * (k:ℚ)^i * V_shift r j d k


def values (n r b k : ℕ) : ℚ :=
  (Q n b k : ℚ) * ((k+r).choose r : ℚ)^4 / (B n k:ℚ)^2

private lemma terminal {n r b k : ℕ} (h : 4*r < n) (hk : k ≤ n) :
    (-1:ℚ)^k * (Q n b k:ℚ) / (B n k:ℚ) * V r r (n-4*r-1) k =
    ((3*r).factorial : ℚ) * r.factorial / n.factorial *
      ((-1:ℚ)^k * (n.choose k:ℚ) * values n r b k) := by
  have hc : (((k+r).choose r):ℚ) * (k.factorial:ℚ) *
      (r.factorial:ℚ) = ((k+r).factorial:ℚ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k r
  have hd : (((n+k).choose k):ℚ) * (n.factorial:ℚ) *
      (k.factorial:ℚ) = ((n+k).factorial:ℚ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  unfold V values B
  rw [show k+r+3*r+(n-4*r-1)+1 = n+k by omega,← hc,← hd,Nat.cast_mul]
  have ha := choose_ne hk
  have hf := choose_ne (show k ≤ n+k by omega)
  have hk' := fac_ne k
  have hn := fac_ne n
  field_simp

private theorem powers {n r b : ℕ} (hl : 4*r < n)
    (hs : ∀ t:ℕ, r+1≤t → t+3*r≤n → ∑ k ∈ range (n+1),
      (-1:ℚ)^k * (Q n b k:ℚ) / (B n k:ℚ) * W r t k = 0)
    (i : ℕ) (hi : i < n-4*r) :
    ∑ k ∈ range (n+1), (-1:ℚ)^k * (n.choose k:ℚ) * values n r b k * (k:ℚ)^i = 0 := by
  have h := extended (n:=n) (r:=r)
    (fun k => (-1:ℚ)^k * (Q n b k:ℚ) / (B n k:ℚ)) hs (n-4*r-1) r le_rfl (by omega) i (by omega)
  apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero (fac_ne (3*r)) (fac_ne r)) (fac_ne n))
  rw [mul_zero,mul_sum,←h]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [terminal hl (by omega)]
  ring

theorem orthogonal {n r b : ℕ} (hl : 4*r < n)
    (hs : ∀ t:ℕ, r+1≤t → t+3*r≤n → ∑ k ∈ range (n+1),
      (-1:ℚ)^k * (Q n b k:ℚ) / (B n k:ℚ) * W r t k = 0)
    (P : ℚ[X]) (hP : P.natDegree < n-4*r) :
    ∑ k ∈ range (n+1), (-1:ℚ)^k * (n.choose k:ℚ) * values n r b k * P.eval (k:ℚ) = 0 := by
  rw [P.as_sum_range_C_mul_X_pow]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have hp := powers hl hs i (by have := mem_range.mp hi; omega)
  calc
    _ = P.coeff i * ∑ k ∈ range (n+1),
          (-1:ℚ)^k * (n.choose k:ℚ) * values n r b k * (k:ℚ)^i := by
      rw [mul_sum]
      exact sum_congr rfl (fun k _ => mul_left_comm _ _ _)
    _ = 0 := by rw [hp,mul_zero]

end Moments
end AQ
end

/- QInterp -/
section
/-!
Interpolate on the first 4r+1 nodes. For an extra node, multiply the
difference between the values and the interpolant by the polynomial
vanishing on every other extra node. The moment identities and the
finite difference lemma leave only the chosen discrepancy.
-/
namespace AQ
open Polynomial Finset Moments

private noncomputable def node (s : Finset ℕ) (i : ℕ) : ℚ[X] :=
  ∏ j ∈ s.erase i, (X - C (j:ℚ))

private lemma node_degree {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    (node s i).natDegree ≤ s.card - 1 := by
  apply (natDegree_prod_le _ _).trans
  simp only [natDegree_X_sub_C,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hi]
  exact le_rfl

private lemma node_self (s : Finset ℕ) (i : ℕ) : (node s i).eval (i:ℚ) ≠ 0 := by
  rw [node,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (Nat.cast_inj.mp h.symm))

private lemma node_other {s : Finset ℕ} {i k : ℕ} (hk : k ∈ s) (hki : k ≠ i) :
    (node s i).eval (k:ℚ) = 0 := by
  rw [node,eval_prod]
  apply prod_eq_zero (mem_erase.mpr ⟨hki,hk⟩)
  rw [eval_sub,eval_X,eval_C,sub_self]

private theorem initial (m : ℕ) (v : ℕ → ℚ) :
    ∃ f : ℚ[X], f.natDegree ≤ m ∧ ∀ k : ℕ, k ≤ m → f.eval (k:ℚ) = v k := by
  let s := range (m+1)
  let f (i : ℕ) := C (v i / (node s i).eval (i:ℚ)) * node s i
  refine ⟨∑ i ∈ s, f i, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    simpa [s] using node_degree hi
  intro k hk
  have hks : k ∈ s := mem_range.mpr (by omega)
  rw [eval_finsetSum,sum_eq_single k]
  · unfold f
    rw [eval_mul,eval_C,div_mul_cancel₀ _ (node_self s k)]
  · intro j _ hj
    unfold f
    rw [eval_mul,node_other hks (Ne.symm hj),mul_zero]
  · exact fun h => (h hks).elim

private theorem extend {n m : ℕ} (v : ℕ → ℚ) (hm : m < n)
    (hv : ∀ P : ℚ[X], P.natDegree < n-m →
      ∑ k ∈ range (n+1), (-1:ℚ)^k * (n.choose k:ℚ) * v k * P.eval (k:ℚ) = 0) :
    ∃ f : ℚ[X], f.natDegree ≤ m ∧ ∀ k : ℕ, k ≤ n → f.eval (k:ℚ) = v k := by
  obtain ⟨f,hf,hi⟩ := initial m v
  refine ⟨f,hf,?_⟩
  intro i hi'
  by_cases h : i ≤ m
  · exact hi i h
  let s := Ioc m n
  let P := node s i
  have his : i ∈ s := mem_Ioc.mpr ⟨by omega,hi'⟩
  have hP : P.natDegree < n-m := by
    have hh := node_degree his
    rw [show s=Ioc m n by rfl,Nat.card_Ioc] at hh
    exact lt_of_le_of_lt hh (by omega)
  have he := difference (n:=n) (f*P) (natDegree_mul_le.trans_lt (by omega))
  let a (k : ℕ) := (-1:ℚ)^k * (n.choose k:ℚ)
  have hz : ∑ k ∈ range (n+1), a k * (f.eval (k:ℚ)-v k) * P.eval (k:ℚ) = 0 := by
    have hh := congrArg₂ (· - ·) he (hv P hP)
    rw [sub_zero,←sum_sub_distrib] at hh
    rw [← hh]
    refine sum_congr rfl fun k _ => ?_
    unfold a
    rw [eval_mul]
    ring
  rw [sum_eq_single i] at hz
  · have ha : a i ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide : (-1:ℚ) ≠ 0))
      (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hi'))
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (node_self s i))).resolve_left ha)
  · intro k hk hki
    by_cases hkm : k ≤ m
    · rw [hi k hkm,sub_self,mul_zero,zero_mul]
    · have hks : k ∈ s := mem_Ioc.mpr ⟨by omega,Nat.le_of_lt_succ (mem_range.mp hk)⟩
      rw [show P.eval (k:ℚ)=0 from node_other hks hki,mul_zero]
  · exact fun h => (h (mem_range.mpr (by omega))).elim

/-- Only the inequality 4r < n is needed in the interpolation step. -/
theorem interpGeneral {n r b : ℕ} (hl : 4*r < n)
    (hs : ∀ t : ℕ, r+1 ≤ t → t+3*r ≤ n → ∑ k ∈ range (n+1),
      (-1:ℚ)^k * (Q n b k:ℚ) / (B n k:ℚ) * W r t k = 0) :
    ∃ f : Polynomial ℚ, f.natDegree ≤ 4*r ∧ ∀ k : ℕ, k ≤ n →
      f.eval (k:ℚ) * (B n k:ℚ)^2 = (Q n b k:ℚ) * ((k+r).choose r:ℚ)^4 := by
  obtain ⟨f,hf,hv⟩ := extend (values n r b) hl (orthogonal hl hs)
  refine ⟨f,hf,?_⟩
  intro k hk
  have hB : (B n k:ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.choose_ne_zero hk) (Nat.choose_ne_zero (by omega)))
  rw [hv k hk,values,div_mul_cancel₀ _ (pow_ne_zero _ hB)]

theorem interp {n r b : ℕ} (_hn : 100000 ≤ n) (hl : 4*r+5 ≤ n) (_hu : n ≤ 4*r+8)
    (hs : ∀ t : ℕ, r+1 ≤ t → t+3*r ≤ n → ∑ k ∈ range (n+1),
      (-1:ℚ)^k * (Q n b k:ℚ) / (B n k:ℚ) * W r t k = 0) :
    ∃ f : Polynomial ℚ, f.natDegree ≤ 4*r ∧ ∀ k : ℕ, k ≤ n →
      f.eval (k:ℚ) * (B n k:ℚ)^2 = (Q n b k:ℚ) * ((k+r).choose r:ℚ)^4 :=
  interpGeneral (by omega) hs

end AQ
end

/- QImpossible -/
section
/-! A rational interpolation of Q(k)/B(k)^2 of the indicated form is
impossible. The first-order recurrence becomes a polynomial identity by
degree counting. Its poles at the negative integers are then removable. -/
namespace AQ
open Polynomial Finset

private theorem qBstep {n k : ℕ} (hk : k < n) :
    (B n (k+1):ℚ)^2 * ((k:ℚ)+1)^4 =
    (B n k:ℚ)^2 * ((k:ℚ)+(n:ℚ)+1)^2 * ((k:ℚ)-n)^2 := by
  have hh : B n (k+1) * (k+1)^2 = B n k * (n-k) * (n+k+1) := by
    unfold B
    rw [← Nat.add_assoc]
    calc
      _ = (n.choose (k+1) * (k+1)) * ((n+k+1).choose (k+1) * (k+1)) := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq, ← Nat.add_one_mul_choose_eq]; ring
  have h := congrArg (fun z : ℕ => (z:ℚ)^2) hh
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk.le] at h
  linear_combination h

private theorem qUstep (r k : ℕ) :
    ((k+1+r).choose r:ℚ)^4 * ((k:ℚ)+1)^4 =
    ((k+r).choose r:ℚ)^4 * ((k:ℚ)+1+r)^4 := by
  have h : (k+1+r).choose r * (k+1) = (k+r).choose r * (k+1+r) := by
    rw [← Nat.choose_symm_add, ← Nat.choose_symm_add (a:=k),
        show k+1+r=k+r+1 by omega, ←Nat.add_one_mul_choose_eq,mul_comm]
  have h' := congrArg (fun z : ℕ => (z:ℚ)^4) h
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow] using h'

private theorem qRec {n r b k : ℕ} {f : ℚ[X]}
    (hev : ∀ i : ℕ, i ≤ n → f.eval (i:ℚ) * (B n i:ℚ)^2 =
       (Q n b i : ℚ) * ((i+r).choose r : ℚ)^4)
    (hk : k < n) :
    ((k:ℚ)+n+1)^2 * ((k:ℚ)-n)^2 *
      (f.eval ((k:ℚ)+1) - ((k+1+r).choose r:ℚ)^4) +
      (b:ℚ) * ((k:ℚ)+1+r)^4 * f.eval (k:ℚ) = 0 := by
  have h1 := hev (k+1) hk
  rw [Q,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      Nat.cast_add,Nat.cast_one] at h1
  have h0 := hev k hk.le
  have hn : (B n k:ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (Nat.choose_ne_zero hk.le) (Nat.choose_ne_zero (by omega : k ≤ n+k))
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  rw [mul_zero,mul_add,←mul_assoc,←mul_assoc,←qBstep hk]
  linear_combination ((k:ℚ)+1)^4 * h1 +
    (b:ℚ)*((k:ℚ)+1+r)^4 * h0 - (b:ℚ)*(Q n b k : ℚ) * qUstep r k

private noncomputable def qProd (r : ℕ) : ℚ[X] :=
  ∏ j ∈ range r, (X + C ((j:ℚ)+1))^4

private theorem qProdDeg (r : ℕ) : (qProd r).natDegree = 4*r := by
  unfold qProd
  rw [natDegree_prod_of_monic _ _ (fun j _ => (monic_X_add_C _).pow _)]
  simp only [Polynomial.natDegree_pow,natDegree_X_add_C,mul_one,sum_const,card_range,smul_eq_mul]
  exact Nat.mul_comm _ _

private theorem qProdEval (r k : ℕ) :
    (qProd r).eval (k:ℚ) = ((k+1).ascFactorial r:ℚ)^4 := by
  induction r with
  | zero => simp [qProd]
  | succ r ih =>
    unfold qProd at *
    rw [prod_range_succ,eval_mul,ih,eval_pow,eval_add,eval_X,eval_C,Nat.ascFactorial_succ]
    push_cast
    ring

private noncomputable def qChoose (r : ℕ) : ℚ[X] := C (((r.factorial:ℚ)^4)⁻¹) * qProd r

private theorem qChooseEval (r k : ℕ) :
    (qChoose r).eval (k:ℚ) = ((k+r).choose r:ℚ)^4 := by
  have hh : (r.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [qChoose,eval_mul,eval_C,qProdEval,Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.cast_mul,mul_pow,←mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hh),one_mul]

private noncomputable def qA (n : ℕ) : ℚ[X] := (X+C (n:ℚ))^2 * (X-C ((n:ℚ)+1))^2

private noncomputable def qError (n r b : ℕ) (f : ℚ[X]) :=
  qA n * (f - qChoose r) + C (b:ℚ) * (X+C (r:ℚ))^4 * f.comp (X-C 1)

private theorem qDegree {n r b : ℕ} {f : ℚ[X]} (hf : f.natDegree ≤ 4*r) :
    (qError n r b f).natDegree ≤ 4*r+4 := by
  have ha : (qA n).natDegree ≤ 4 := by
    unfold qA
    apply natDegree_mul_le.trans
    simp only [natDegree_pow,natDegree_X_add_C,natDegree_X_sub_C]; omega
  have hu : (qChoose r).natDegree ≤ 4*r := by
    unfold qChoose
    exact natDegree_mul_le.trans (by rw [natDegree_C,qProdDeg,zero_add])
  have hd : (f-qChoose r).natDegree ≤ 4*r :=
    (natDegree_sub_le _ _).trans (max_le hf hu)
  have hc : (f.comp (X-C 1)).natDegree ≤ 4*r :=
    natDegree_comp_le.trans (by rwa [natDegree_X_sub_C,mul_one])
  have ht : (C (b:ℚ) * (X+C (r:ℚ))^4).natDegree ≤ 4 := by
    apply natDegree_mul_le.trans
    simp only [natDegree_C,natDegree_pow,natDegree_X_add_C]; omega
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
    (natDegree_mul_le.trans (by omega)))

private theorem qIdentity {n r b : ℕ} {f : ℚ[X]} (hr : 4*r+5 ≤ n) (hf : f.natDegree ≤ 4*r)
    (hev : ∀ k : ℕ, k ≤ n → f.eval (k:ℚ) * (B n k:ℚ)^2 =
       (Q n b k : ℚ) * ((k+r).choose r : ℚ)^4) :
    qError n r b f = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f:=fun i : Fin n => (i.val:ℚ)+1)
  · intro i j h
    exact Fin.ext (Nat.cast_injective (add_right_cancel h))
  · intro i
    have hh := qRec hev i.isLt
    simp only [qError,qA,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_sub,eval_comp,
      add_sub_cancel_right]
    rw [show (i.val:ℚ)+1 = ((i.val+1:ℕ):ℚ) by simp, qChooseEval,Nat.cast_add,Nat.cast_one]
    linear_combination hh
  · rw [Fintype.card_fin]
    exact lt_of_le_of_lt (qDegree hf) (by omega)

private theorem qAway {n j : ℕ} (hj : j < n) :
    IsCoprime ((X+C (j:ℚ))^4) (qA n) := by
  have ha : -(j:ℚ) ≠ -(n:ℚ) := by
    exact fun h => hj.ne (Nat.cast_injective (neg_injective h))
  have hb : -(j:ℚ) ≠ (n:ℚ)+1 := by
    have hu : 0 ≤ (j:ℚ) := by positivity
    have hv : 0 ≤ (n:ℚ) := by positivity
    linarith
  have hx := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha))
  have hy := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb))
  rw [map_neg,map_neg,sub_neg_eq_add,sub_neg_eq_add] at hx
  rw [map_neg,sub_neg_eq_add] at hy
  exact hx.pow.mul_right hy.pow

private theorem qRemove {n r b j : ℕ} {f : ℚ[X]} (hr : r < n) (hj : 0 < j) (hjr : j ≤ r)
    (hid : qError n r b f = 0)
    (hnext : j < r → (X+C ((j+1:ℕ):ℚ))^4 ∣ f) :
    (X+C (j:ℚ))^4 ∣ f := by
  have hu : (X+C (j:ℚ))^4 ∣ qChoose r := by
    have hh := dvd_prod_of_mem (s:=range r) (fun i : ℕ => (X+C ((i:ℚ)+1))^4)
      (mem_range.mpr (by omega : j-1 < r))
    rw [Nat.cast_sub hj,Nat.cast_one,sub_add_cancel] at hh
    exact dvd_mul_of_dvd_right hh _
  have ht : (X+C (j:ℚ))^4 ∣ C (b:ℚ) * (X+C (r:ℚ))^4 * f.comp (X-C 1) := by
    rcases eq_or_lt_of_le hjr with h|h
    · subst j
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    obtain ⟨g,hg⟩ := hnext h
    apply dvd_mul_of_dvd_right
    rw [hg,mul_comp,pow_comp,add_comp,X_comp,C_comp,Nat.cast_add,Nat.cast_one,
      map_add,map_one,show (X:ℚ[X])-1+(C (j:ℚ)+1) = X+C (j:ℚ) by ring]
    exact dvd_mul_right _ _
  have hp : (X+C (j:ℚ))^4 ∣ qA n * (f-qChoose r) := by
    have hh : qA n * (f-qChoose r) =
        -(C (b:ℚ) * (X+C (r:ℚ))^4 * f.comp (X-C 1)) := eq_neg_of_add_eq_zero_left hid
    rw [hh]
    exact dvd_neg.mpr ht
  have hz := (qAway (lt_of_le_of_lt hjr hr)).dvd_of_dvd_mul_left hp
  exact (dvd_sub_left hu).mp hz

private theorem qAll {n r b : ℕ} {f : ℚ[X]} (hr : r < n)
    (hid : qError n r b f = 0) : qProd r ∣ f := by
  unfold qProd
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    have h : -((i:ℚ)+1) ≠ -((j:ℚ)+1) := by
      exact fun he => hij (Nat.cast_injective (add_right_cancel (neg_injective he)))
    have hh := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))
    rw [map_neg,map_neg,sub_neg_eq_add,sub_neg_eq_add] at hh
    exact hh.pow
  · intro i hi
    have hh := mem_range.mp hi
    rw [← Nat.cast_one (R:=ℚ), ← Nat.cast_add]
    refine Nat.decreasingInduction' (P:=fun j => (X + C (j:ℚ))^4 ∣ f) ?_ hh ?_
    · intro k hk hk' h
      exact qRemove hr (by omega) hk.le hid (fun _ => h)
    · exact qRemove hr (by omega) le_rfl hid (fun h => False.elim (lt_irrefl _ h))

/-- The interpolation and the vanishing at the endpoint cannot hold together. -/
theorem impossible {n r b : ℕ} (hr : 4*r+5 ≤ n) (_hb : 0 < b) (hq : Q n b n = 0)
    (f : ℚ[X]) (hf : f.natDegree ≤ 4*r)
    (hev : ∀ k : ℕ, k ≤ n → f.eval (k:ℚ) * (B n k:ℚ)^2 =
       (Q n b k : ℚ) * ((k+r).choose r : ℚ)^4) : False := by
  have hv := qIdentity hr hf hev
  obtain ⟨g,hg⟩ := qAll (by omega) hv
  have hf0 : f.eval 0 = 1 := by simpa [B,Q] using hev 0 (Nat.zero_le _)
  have hfn : f.eval (n:ℚ) = 0 := by
    have h := hev n le_rfl
    rw [hq,Int.cast_zero,zero_mul] at h
    have hn : (B n n:ℚ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (Nat.choose_ne_zero (le_refl n)) (Nat.choose_ne_zero (by omega : n ≤ n+n))
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hn)
  have hne : f ≠ 0 := by intro h; rw [h, eval_zero] at hf0; exact zero_ne_one hf0
  rw [hg] at hf hne hf0 hfn
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),qProdDeg] at hf
  have hg0 := eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)
  rw [hg0,eval_mul,qProdEval,eval_C] at hfn
  have hn : (((n+1).ascFactorial r):ℚ) ≠ 0 := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact_mod_cast mul_ne_zero (Nat.factorial_ne_zero r) (Nat.choose_ne_zero (by omega : r ≤ n+r))
  have hz := (mul_eq_zero.mp hfn).resolve_left (pow_ne_zero _ hn)
  rw [hg0,hz,map_zero,mul_zero] at hne
  exact hne rfl

end AQ
end

/- QLarge -/
section
/-!
The common denominator turns every weighted sum into an integer.
On the other hand, expanding the quotient backwards r times and applying
the cancellation identity gives absolute value strictly below one.
The resulting vanishing identities force an impossible polynomial.
-/
namespace AQ
open Finset OMA.S_oeis_a005259

private theorem intSum {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ z : ℤ, ∑ i ∈ s, f i = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu⟩ := h a (mem_insert_self ..)
    obtain ⟨v,hv⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    exact ⟨u+v, by rw [sum_insert ha,hu,hv,Int.cast_add]⟩

theorem vanish {n r b t : ℕ} (hn : 100000 ≤ n) (hl : 4*r+5 ≤ n) (hu : n ≤ 4*r+8)
    (hb : 68719476736 ≤ b) (he : (aperyPoly n).eval (-1/(b:ℚ))=0)
    (ht : r+1 ≤ t) (ht' : t+3*r ≤ n) :
    (∑ k ∈ range (n+1), (-1:ℚ)^k * (Q n b k:ℚ) / (B n k:ℚ) * W r t k) = 0 := by
  have hb' : 0 < b := by omega
  have hq := q_top hb' he
  let f (k : ℕ) := (-1:ℚ)^k * (Q n b k:ℚ) / (B n k:ℚ) * W r t k
  have hi : ∃ z : ℤ, (D n r b:ℚ) * ∑ k ∈ range (n+1), f k = z := by
    rw [mul_sum]
    apply intSum
    intro k hk
    have := mem_range.mp hk
    by_cases h : k = n
    · exact ⟨0, by simp [f,h,hq]⟩
    exact qDen hn hl hu (by omega : k < n) (by omega : 0 < t) ht' hb' hq
  obtain ⟨z,hz⟩ := hi
  have hz' : |(z:ℚ)| < 1 := by
    rw [← hz]
    unfold f
    rw [reduceSum hb' hq ht ht']
    exact tail_lt hn hl hu hb he ht
  have hz0 : z = 0 := by
    have : |z| < 1 := by exact_mod_cast hz'
    have := abs_lt.mp this
    omega
  rw [hz0, Int.cast_zero] at hz
  have hd : (D n r b:ℚ) ≠ 0 := by
    exact_mod_cast (D_pos (n:=n) (r:=r) hb').ne'
  exact (mul_eq_zero.mp hz).resolve_left hd

/-- Uniform nonvanishing for large degrees and large denominators.
No congruence restrictions on n or b enter this theorem. -/
theorem large {n b : ℕ} (hn : 100000 ≤ n) (hb : 68719476736 ≤ b) :
    (aperyPoly n).eval (-1/(b:ℚ)) ≠ 0 := by
  intro he
  let r := (n-5)/4
  have hl : 4*r+5 ≤ n := by unfold r; omega
  have hu : n ≤ 4*r+8 := by unfold r; omega
  have hp : 0 < b := by omega
  obtain ⟨f,hf,hev⟩ := interp hn hl hu (fun _ ht ht' => vanish hn hl hu hb he ht ht')
  exact impossible hl hp (q_top hp he) f hf hev

end AQ
end

/- AperyRational -/
section
/-!
Rational nonvanishing of the Apéry polynomials of degree greater than one.
The unrestricted theorem is proved before specializing it to the two
original statements of open-math-agents PR 283684.
-/
namespace AQ
open AperyNext OMA.S_oeis_a005259

theorem noNegativeReciprocal {n b : ℕ} (hn : 1 < n) (hb : 0 < b) :
    (aperyPoly n).eval (-1/(b:ℚ)) ≠ 0 := by
  intro he
  have hb' : 68719476736 ≤ b := by
    by_contra! h
    obtain rfl := Sieve.small hb h he
    exact noQuarter hn (by simpa using he)
  by_cases hu : n ≤ 100000
  · have := finiteUpper verified hn hu hb he
    omega
  · exact large (by omega) hb' he

/-- No rational root occurs at any degree strictly greater than one. -/
theorem noRationalRoot {n : ℕ} (hn : 1 < n) (x : ℚ) :
    (aperyPoly n).eval x ≠ 0 := by
  intro he
  exact noNegativeReciprocal hn x.den_pos (by rwa [← rootShape he])

end AQ

namespace OMA.R_oeis_a005259_R2_H3_R1_H1_R1

theorem solveH1 : H1 := by
  intro n hn _ _ _ b _ _ _ _
  exact AQ.noRationalRoot hn _

theorem solveH2 : H2 := by
  intro n hn _ _ _ b _ _ _ _
  exact AQ.noRationalRoot hn _

theorem solveParent : OMA.R_oeis_a005259_R2_H3_R1.H1 :=
  main solveH1 solveH2

end OMA.R_oeis_a005259_R2_H3_R1_H1_R1
end

theorem OMA.solution : OMA.R_oeis_a005259_R2_H3_R1.H1 :=
  OMA.R_oeis_a005259_R2_H3_R1_H1_R1.solveParent
