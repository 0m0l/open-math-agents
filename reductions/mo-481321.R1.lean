import OMAStatements.S_mo_481321
import Mathlib

/-!
# Factorial digits and convergence of the series of fractional parts

Write u(n) for the floor of (n+1)! x. The canonical digit is
d(n) = u(n+1) − (n+2)u(n). The series of fractional parts converges
exactly when the nonnegative digits divided by n+2 are summable.
For bounded digits this is equivalent to summability of 1/(n+2) on
their support.

If zero-digit intervals have unbounded ratios of their endpoints,
the successive factorial truncations agree along each such interval.
This produces rational approximations of every prescribed order and
proves transcendence by Liouville's theorem. The two remaining
arithmetic questions concern supports meeting every interval of a
fixed multiplicative length. The first asks for a divergence test
depending only on the support. The second retains digit multiplicity.
-/

namespace OMA.R_mo_481321_R1

private theorem normalized_digits (s : ℕ → ℝ) (d : ℕ → ℤ)
    (lo : ∀ n, 0 ≤ s n) (hi : ∀ n, s n < 1)
    (rec : ∀ n : ℕ, (n+2 : ℝ)*s n = (d n : ℝ) + s (n+1)) :
    (∀ n, 0 ≤ d n) ∧ (Summable s ↔ Summable (fun n : ℕ => (d n : ℝ)/(n+2))) := by
  have nonneg (n : ℕ) : 0 ≤ d n := by
    have b : 0 ≤ (n+2 : ℝ)*s n := mul_nonneg (by positivity) (lo n)
    have e : (-1:ℝ) < d n := by linarith only [rec n,hi (n+1),b]
    exact Int.add_one_le_iff.mpr (by exact_mod_cast e)
  refine ⟨nonneg,?_⟩
  let w (n : ℕ) : ℝ := d n / (n+2)
  have pos (n : ℕ) : 0 ≤ w n :=
    div_nonneg (by exact_mod_cast nonneg n) (by positivity)
  have bal (n : ℕ) : s n = w n + s (n+1)/(n+2) := by
    unfold w
    field_simp
    linarith only [rec n]
  change Summable s ↔ Summable w
  constructor
  · intro h
    exact Summable.of_nonneg_of_le pos (fun n => by
      have h' : 0 ≤ s (n+1)/(n+2 : ℝ) := div_nonneg (lo _) (by positivity)
      linarith only [bal n,h']) h
  · intro h
    apply summable_of_sum_range_le (c := 2 * (∑' n, w n) + 1) lo
    intro N
    have step (n : ℕ) : s n ≤ w n + s (n+1)/2 := by
      rw [bal n]
      exact add_le_add_right (div_le_div_of_nonneg_left (lo _) (by norm_num) (by simp)) _
    have total := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range N) => step n)
    rw [Finset.sum_add_distrib,← Finset.sum_div] at total
    have shift := Finset.sum_range_succ' s N
    rw [Finset.sum_range_succ] at shift
    linarith only [total,shift,h.sum_le_tsum (Finset.range N) (fun n _ => pos n),hi N,lo 0]

private theorem bounded_digit_support (d : ℕ → ℤ) (lo : ∀ n, 0 ≤ d n)
    (B : ℤ) (bound : ∀ n, d n ≤ B) :
    Summable (fun n : ℕ => (d n : ℝ)/(n+2)) ↔
      Summable (fun n : ℕ => if d n = 0 then (0:ℝ) else 1/(n+2)) := by
  let f (n : ℕ) : ℝ := if d n = 0 then 0 else 1/(n+2)
  have pos (n : ℕ) : 0 ≤ f n := by dsimp [f]; split <;> positivity
  constructor
  · intro h
    apply Summable.of_nonneg_of_le pos _ h
    intro n
    by_cases hn : d n = 0
    · simp [f,hn]
    · rw [show f n = 1/(n+2) by simp [f,hn]]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show (1:ℤ) ≤ d n by have := lo n; omega)) (by positivity)
  · intro h
    have H : Summable (fun n => (B:ℝ)*f n) := h.mul_left _
    apply Summable.of_nonneg_of_le (fun n => div_nonneg (by exact_mod_cast lo n) (by positivity)) _ H
    intro n
    by_cases hn : d n = 0
    · simp [f,hn]
    · simpa [f,hn,div_eq_mul_inv] using
        (div_le_div_of_nonneg_right (by exact_mod_cast bound n : (d n : ℝ) ≤ B) (by positivity : 0 ≤ (n+2 : ℝ)))

private theorem factorial_power (n k : ℕ) : (n.factorial)^k ≤ (k*n).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ ih).trans (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

private theorem long_gaps (x : ℝ) (irr : Irrational x) (a : ℕ → ℤ)
    (approx : ∀ n, |x - (a n : ℝ)/(Nat.factorial (n+1) : ℝ)| < 1/(Nat.factorial (n+1) : ℝ))
    (gaps : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ ∀ j, n ≤ j → j < n+k*(n+1) →
        a (j+1) - (j+2 : ℤ)*a j = 0) : Liouville x := by
  intro k
  obtain ⟨n,hn,gap⟩ := gaps k
  let b := Nat.factorial (n+1)
  have hb : 1 < b := by
    change 1 < (n+1).factorial
    exact (by decide : 1 < Nat.factorial 2).trans_le (Nat.factorial_le (by omega))
  let r (j : ℕ) := (a j : ℝ)/(Nat.factorial (j+1) : ℝ)
  have flat (i : ℕ) (hi : i ≤ k*(n+1)) : r (n+i) = r n := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have step := sub_eq_zero.mp (gap (n+i) (by omega) (by omega))
      calc
        r (n+(i+1)) = r (n+i) := by
          simp only [r,Nat.add_succ,step,Nat.factorial_succ (n+i+1)]
          push_cast
          field_simp
          ring
        _ = r n := ih (by omega)
  let m := n+k*(n+1)
  have denominator : b^k ≤ Nat.factorial (m+1) :=
    (factorial_power (n+1) k).trans (Nat.factorial_le (by dsimp [m]; omega))
  refine ⟨a n,(b:ℤ),by exact_mod_cast hb,irr.ne_rational _ _,?_⟩
  change |x - r n| < 1/(b:ℝ)^k
  rw [← flat (k*(n+1)) le_rfl]
  exact (approx m).trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast denominator))

/-- For a bounded digit alphabet with a nonzero digit in every multiplicative
window, must the reciprocals of the support indices diverge at an algebraic irrational? -/
def H1 : Prop := ∀ (x : ℝ), Irrational x → IsAlgebraic ℚ x →
  let a (n : ℕ) := ⌊(Nat.factorial (n+1) : ℝ) * x⌋
  let d (n : ℕ) := a (n+1) - (n+2 : ℤ) * a n
  (∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ j, n ≤ j ∧ j < n + K*(n+1) ∧ d j ≠ 0) →
  (∃ B : ℤ, ∀ n, d n ≤ B) →
  ¬ Summable (fun n : ℕ => if d n = 0 then (0:ℝ) else 1/(n+2))

/-- For unbounded digits with no long zero runs, must the weighted integer
partial sums be unbounded at an algebraic irrational? -/
def H2 : Prop := ∀ (x : ℝ), Irrational x → IsAlgebraic ℚ x →
  let a (n : ℕ) := ⌊(Nat.factorial (n+1) : ℝ) * x⌋
  let d (n : ℕ) := a (n+1) - (n+2 : ℤ) * a n
  (∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ j, n ≤ j ∧ j < n + K*(n+1) ∧ d j ≠ 0) →
  (∀ B : ℤ, ∃ n, B < d n) →
  ∀ M : ℝ, ∃ N : ℕ, M < ∑ n ∈ Finset.range N, (d n : ℝ)/(n+2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_481321.main := by
  intro h1 h2 x irr sum
  let v (n : ℕ) := (Nat.factorial (n+1) : ℝ)*x
  let a (n : ℕ) := ⌊v n⌋
  let d (n : ℕ) := a (n+1) - (n+2 : ℤ)*a n
  let s (n : ℕ) := Int.fract (v n)
  have carry (n : ℕ) : (n+2 : ℝ)*s n = (d n : ℝ) + s (n+1) := by
    have h : v (n+1) = (n+2 : ℝ)*v n := by
      simp only [v,Nat.factorial_succ (n+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    simp only [s,Int.fract,d,a,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
    linarith
  obtain ⟨nonneg,iff⟩ := normalized_digits s d (fun _ => Int.fract_nonneg _) (fun _ => Int.fract_lt_one _) carry
  have weights := iff.mp sum
  by_cases win : ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ j, n ≤ j ∧ j < n+K*(n+1) ∧ d j ≠ 0
  · intro alg
    by_cases bounded : ∃ B : ℤ, ∀ n, d n ≤ B
    · obtain ⟨B,hB⟩ := bounded
      exact h1 x irr alg win ⟨B,hB⟩ ((bounded_digit_support d nonneg B hB).mp weights)
    · push Not at bounded
      obtain ⟨N,hN⟩ := h2 x irr alg win bounded (∑' n : ℕ, (d n : ℝ)/(n+2))
      exact (not_lt_of_ge (weights.sum_le_tsum (Finset.range N)
        (fun n _ => div_nonneg (by exact_mod_cast nonneg n) (by positivity)))) hN
  · push Not at win
    have approx (n : ℕ) : |x - (a n : ℝ)/(Nat.factorial (n+1) : ℝ)| < 1/(Nat.factorial (n+1) : ℝ) := by
      have pos : (0:ℝ) < Nat.factorial (n+1) := by positivity
      have id : x - (a n : ℝ)/(Nat.factorial (n+1) : ℝ) = s n / (Nat.factorial (n+1) : ℝ) := by
        simp only [s,a,Int.fract,v]; field_simp
      rw [id,abs_of_nonneg (div_nonneg (Int.fract_nonneg _) pos.le)]
      exact div_lt_div_of_pos_right (Int.fract_lt_one _) pos
    exact fun alg => (long_gaps x irr a approx win).transcendental ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr alg)

end OMA.R_mo_481321_R1
