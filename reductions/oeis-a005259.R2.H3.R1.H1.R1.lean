import OMAReductions.R_oeis_a005259_R2_H3_R1

-- Credit: @timosachsenberg

/-!
Dyadic and digit restrictions on rational roots of Apéry polynomials.

Write F(k) for the exponent of 2 in k!. The unsquared binomial product
has valuation at least k - F(k), with equality at the last two indices.
The first two floor terms of Legendre's formula already give enough
separation to detect a unique minimum in all excluded cases.

The degree bound in oeis-a005259.R1 also excludes linear factors when 4 divides n.
The argument below works directly with rational evaluations and records
the valuation of the root in the other residue classes as well.
For an odd index and denominator 4t, combining the two leading terms
forces t ≡ 1 modulo 4.

For each prime p, the reciprocal evaluation factors into the evaluations
at the base-p digits. This adds a finite test for each prime below n.
No inversion modulo p is needed, including when p divides the denominator.
The single-digit Lucas lemma and block summation adapt teamwong111's R3.
-/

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
