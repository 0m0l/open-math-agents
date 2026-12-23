import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R1_H1_R1
import Mathlib

/-!
The fourth and sixteenth Euler convolutions force even partition values in the
intervals on which an odd number of generalized pentagonal shifts occur.
Jacobi's identity gives triangular support for the fourth convolution and a
sum-of-two-squares obstruction for the sixteenth convolution.
-/

namespace PartitionParityMiddle

open PowerSeries Finset Filter
open scoped Topology

-- The finite Jacobi identity is from oeis-a355870.
namespace Jacobi

section qbinom
variable {K : Type*} [CommRing K]

/-- Gaussian binomial coefficients, by the q-Pascal recurrence. -/
def gb (q : K) : ℕ → ℕ → K
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, j + 1 => gb q N j + q ^ (j + 1) * gb q N (j + 1)

lemma gb_zero (q : K) (N : ℕ) : gb q N 0 = 1 := by cases N <;> rfl

lemma gb_succ (q : K) (N j : ℕ) :
    gb q (N + 1) (j + 1) = gb q N j + q ^ (j + 1) * gb q N (j + 1) := rfl

lemma gb_eq_zero (q : K) : ∀ N j : ℕ, N < j → gb q N j = 0
  | 0, j + 1, _ => rfl
  | N + 1, j + 1, h => by
    rw [gb_succ, gb_eq_zero q N j (by omega), gb_eq_zero q N (j + 1) (by omega)]; simp

lemma gb_map {L : Type*} [CommRing L] (f : K →+* L) (q : K) :
    ∀ N j : ℕ, gb (f q) N j = f (gb q N j)
  | N, 0 => by simp [gb_zero]
  | 0, j + 1 => by simp [gb]
  | N + 1, j + 1 => by
    rw [gb_succ, gb_succ, gb_map f q N j, gb_map f q N (j + 1)]; simp

lemma tri_succ (j : ℕ) : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

lemma tri_two (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

/-- The q-binomial theorem. -/
lemma qbinom (q : K) : ∀ (N : ℕ) (a t : K),
    ∏ k ∈ Finset.range N, (a - t * q ^ (k + 1)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * t ^ p.2 := by
  intro N
  induction N with
  | zero => intro a t; simp [gb_zero]
  | succ N ih =>
    intro a t
    have h1 := Finset.Nat.sum_antidiagonal_succ (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    have h2 := Finset.Nat.sum_antidiagonal_succ' (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    rw [h1] at h2
    simp only [gb_eq_zero q N (N + 1) (Nat.lt_succ_self N), gb_zero, mul_zero, zero_mul,
      zero_add] at h2
    have hk : ∀ k : ℕ, a - t * q ^ (k + 1 + 1) = a - (t * q) * q ^ (k + 1) := fun k => by ring
    rw [Finset.prod_range_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [hk, ih a (t * q), Finset.sum_mul, gb_zero]
    have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2 *
            (a - t * q ^ (0 + 1)) -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q (N + 1) (p.2 + 1) *
            a ^ p.1 * t ^ (p.2 + 1) =
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ (p.1 + 1) * (t * q) ^ p.2 -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q N (p.2 + 1) *
            a ^ p.1 * (t * q) ^ (p.2 + 1) := by
      intro p _
      rw [gb_succ, tri_succ]
      ring
    have key2 := Finset.sum_congr rfl key
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key2
    simp only [pow_zero, mul_one, one_mul, Nat.zero_mul, Nat.zero_div] at h2 key2 ⊢
    linear_combination key2 + h2

/-- The finite product `(q;q)_k`. -/
def P (q : K) (k : ℕ) : K := ∏ j ∈ Finset.range k, (1 - q ^ (j + 1))

lemma P_succ (q : K) (k : ℕ) : P q (k + 1) = P q k * (1 - q ^ (k + 1)) :=
  Finset.prod_range_succ _ _

lemma gb_prod (q : K) : ∀ N j r : ℕ, j + r = N → gb q N j * P q j * P q r = P q N
  | 0, j, r, h => by
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ r = 0 := by omega
    simp [gb_zero, P]
  | N + 1, 0, r, h => by
    obtain rfl : r = N + 1 := by omega
    simp [gb_zero, P]
  | N + 1, j + 1, 0, h => by
    obtain rfl : j = N := by omega
    have h1 := gb_prod q j j 0 (by omega)
    rw [gb_succ, gb_eq_zero q j (j + 1) (by omega), P_succ q j]
    linear_combination (1 - q ^ (j + 1)) * h1
  | N + 1, j + 1, r + 1, h => by
    obtain rfl : N = j + r + 1 := by omega
    have h1 := gb_prod q (j + r + 1) j (r + 1) (by omega)
    have h2 := gb_prod q (j + r + 1) (j + 1) r (by omega)
    rw [P_succ q r] at h1
    rw [P_succ q j] at h2
    rw [gb_succ, P_succ q j, P_succ q r, P_succ q (j + r + 1)]
    linear_combination (1 - q ^ (j + 1)) * h1 + q ^ (j + 1) * (1 - q ^ (r + 1)) * h2

lemma prod_neg_pow (q : K) (m : ℕ) :
    ∏ k ∈ Finset.range m, (-q ^ (k + 1)) = (-1) ^ m * q ^ (m * (m + 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, tri_succ]; ring

lemma prodU (q : K) (m : ℕ) :
    ∏ k ∈ Finset.range m, (q ^ (m + 1) - q ^ (k + 1)) =
      (-1) ^ m * q ^ (m * (m + 1) / 2) * P q m := by
  have hr := Finset.prod_range_reflect (fun j => 1 - q ^ (j + 1)) m
  rw [← prod_neg_pow, P, ← hr, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have : q ^ (m + 1) = q ^ (k + 1) * q ^ (m - 1 - k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

lemma prodV (q : K) (m : ℕ) :
    ∏ k ∈ Finset.Ico (m + 1) (2 * m + 1), (q ^ (m + 1) - q ^ (k + 1)) =
      (q ^ (m + 1)) ^ m * P q m := by
  rw [Finset.prod_Ico_eq_prod_range, show 2 * m + 1 - (m + 1) = m by omega, P,
    show (q ^ (m + 1)) ^ m = ∏ _k ∈ Finset.range m, q ^ (m + 1) by simp,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [show m + 1 + k + 1 = (m + 1) + (k + 1) by ring, pow_add]; ring

lemma deriv_id (q : K) (m : ℕ) :
    (∏ k ∈ Finset.range m, (q ^ (m + 1) - q ^ (k + 1))) * (-q ^ (m + 1) *
        ∏ k ∈ Finset.Ico (m + 1) (2 * m + 1), (q ^ (m + 1) - q ^ (k + 1))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1),
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q (2 * m + 1) p.2 * (q ^ (m + 1)) ^ p.1 *
          (p.2 : K) := by
  have h := qbinom (Polynomial.C q) (2 * m + 1) (Polynomial.C (q ^ (m + 1))) Polynomial.X
  rw [← Finset.prod_range_mul_prod_Ico _ (by omega : m ≤ 2 * m + 1),
    Finset.prod_eq_prod_Ico_succ_bot (by omega : m < 2 * m + 1)] at h
  have hterm : ∀ p : ℕ × ℕ,
      (-1 : Polynomial K) ^ p.2 * Polynomial.C q ^ (p.2 * (p.2 + 1) / 2) *
          gb (Polynomial.C q) (2 * m + 1) p.2 * Polynomial.C (q ^ (m + 1)) ^ p.1 *
          Polynomial.X ^ p.2 =
        Polynomial.C ((-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q (2 * m + 1) p.2 *
          (q ^ (m + 1)) ^ p.1) * Polynomial.X ^ p.2 := by
    intro p
    rw [gb_map Polynomial.C]; simp
  simp only [hterm] at h
  have h' := congrArg (fun F => Polynomial.eval 1 (Polynomial.derivative F)) h
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.derivative_sub,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow,
    zero_sub, one_mul, mul_zero, zero_mul,
    sub_self, add_zero, zero_add, Polynomial.eval_neg] at h'
  rw [← h']

lemma anti_fold {α : Type*} [AddCommMonoid α] (F : ℕ × ℕ → α) (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1), F p =
      ∑ i ∈ Finset.range (m + 1), (F (m - i, m + 1 + i) + F (m + 1 + i, m - i)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_add_sum_Ico (fun k => F (k, 2 * m + 1 - k))
      (show m + 1 ≤ (2 * m + 1).succ by omega), Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show m + 1 - 1 - i = m - i by omega, show 2 * m + 1 - (m - i) = m + 1 + i by omega]
  · rw [Finset.sum_Ico_eq_sum_range, show (2 * m + 1).succ - (m + 1) = m + 1 by omega]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show 2 * m + 1 - (m + 1 + i) = m - i by omega]

lemma ex1 (i d : ℕ) : (i + d + 1 + i) * (i + d + 1 + i + 1) / 2 + (i + d + 1) * d =
    (i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1) + i * (i + 1) / 2 := by
  have h1 := tri_two (i + d + 1 + i)
  have h2 := tri_two (i + d)
  have h3 := tri_two i
  nlinarith

lemma ex2 (i d : ℕ) : d * (d + 1) / 2 + (i + d + 1) * (i + d + 1 + i) =
    (i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1) + i * (i + 1) / 2 := by
  have h1 := tri_two d
  have h2 := tri_two (i + d)
  have h3 := tri_two i
  nlinarith

/-- Finite form of Jacobi's identity for `(q;q)^3`. -/
lemma star [IsDomain K] (q : K) (hq : q ≠ 0) (m : ℕ) :
    P q m ^ 2 = ∑ i ∈ Finset.range (m + 1), (-1) ^ i * q ^ (i * (i + 1) / 2) *
      (((m + 1 + i : ℕ) : K) * gb q (2 * m + 1) (m + 1 + i) -
        ((m - i : ℕ) : K) * gb q (2 * m + 1) (m - i)) := by
  have h := deriv_id q m
  rw [prodU, prodV, anti_fold] at h
  dsimp only at h
  have hs : ∀ i ∈ Finset.range (m + 1),
      ((-1) ^ (m + 1 + i) * q ^ ((m + 1 + i) * (m + 1 + i + 1) / 2) *
          gb q (2 * m + 1) (m + 1 + i) * (q ^ (m + 1)) ^ (m - i) * ((m + 1 + i : ℕ) : K) +
        (-1) ^ (m - i) * q ^ ((m - i) * (m - i + 1) / 2) * gb q (2 * m + 1) (m - i) *
          (q ^ (m + 1)) ^ (m + 1 + i) * ((m - i : ℕ) : K)) =
      ((-1) ^ (m + 1) * q ^ (m * (m + 1) / 2 + (m + 1) * (m + 1))) *
        ((-1) ^ i * q ^ (i * (i + 1) / 2) *
          (((m + 1 + i : ℕ) : K) * gb q (2 * m + 1) (m + 1 + i) -
            ((m - i : ℕ) : K) * gb q (2 * m + 1) (m - i))) := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    simp only [Nat.add_sub_cancel_left]
    have hp1 : q ^ ((i + d + 1 + i) * (i + d + 1 + i + 1) / 2) * (q ^ (i + d + 1)) ^ d =
        q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) * q ^ (i * (i + 1) / 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ex1]
    have hp2 : q ^ (d * (d + 1) / 2) * (q ^ (i + d + 1)) ^ (i + d + 1 + i) =
        q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) * q ^ (i * (i + 1) / 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ex2]
    have hsq : (-1 : K) ^ i * (-1) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hsgn : (-1 : K) ^ (i + d + 1 + i) = -(-1) ^ d := by
      rw [show i + d + 1 + i = 2 * i + d + 1 by ring, pow_succ, pow_add, pow_mul]; simp
    rw [hsgn]
    linear_combination
      (-(-1) ^ d * gb q (2 * (i + d) + 1) (i + d + 1 + i) *
        ((i + d + 1 + i : ℕ) : K)) * hp1 +
      ((-1) ^ d * gb q (2 * (i + d) + 1) d * ((d : ℕ) : K)) * hp2 +
      ((-1) ^ d * q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) *
        q ^ (i * (i + 1) / 2) * (((i + d + 1 + i : ℕ) : K) * gb q (2 * (i + d) + 1) (i + d + 1 + i)
          - ((d : ℕ) : K) * gb q (2 * (i + d) + 1) d)) * hsq
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum] at h
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (m + 1) (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero (m * (m + 1) / 2 + (m + 1) * (m + 1)) hq)) ?_
  rw [← h]; ring

end qbinom


section jacobi

/-- Reduction of integer power series modulo `x^(n+1)`. -/
noncomputable def pr (n : ℕ) :
    PowerSeries ℤ →+* (PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) :=
  Ideal.Quotient.mk _

lemma pr_X_pow (n k : ℕ) (h : n < k) : pr n (X ^ k) = 0 := by
  rw [pr, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow X h

lemma pr_eq (n : ℕ) (f g : PowerSeries ℤ) (h : pr n f = pr n g) : coeff n f = coeff n g := by
  rw [pr, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have h' := h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h'

lemma pr_P (n : ℕ) : ∀ k : ℕ, n ≤ k → pr n (P X k) = pr n (P X n) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [P_succ, map_mul, ih, map_sub, map_one, pr_X_pow n (k + 1) (by omega), sub_zero, mul_one]

lemma constantCoeff_P (n : ℕ) : constantCoeff (P (X : PowerSeries ℤ) n) = 1 := by
  simp [P, map_prod]

lemma isUnit_pr_P (n : ℕ) : IsUnit (pr n (P X n)) := by
  apply IsUnit.map
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_P]
  exact isUnit_one

lemma pr_gb (n j r : ℕ) (hj : n ≤ j) (hr : n ≤ r) :
    pr n (gb X (j + r) j) * pr n (P X n) = 1 := by
  have h := congrArg (pr n) (gb_prod (X : PowerSeries ℤ) (j + r) j r rfl)
  rw [map_mul, map_mul, pr_P n j hj, pr_P n r hr, pr_P n (j + r) (by omega)] at h
  exact (isUnit_pr_P n).mul_right_cancel (h.trans (one_mul _).symm)

/-- Partial sums of Jacobi's series `∑ (-1)^i (2i+1) x^(i(i+1)/2)`. -/
noncomputable def J (M : ℕ) : PowerSeries ℤ :=
  ∑ i ∈ Finset.range M, (-1) ^ i * ((2 * i + 1 : ℕ) : PowerSeries ℤ) * X ^ (i * (i + 1) / 2)

lemma le_tri (i : ℕ) : i ≤ i * (i + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases i with _ | i
  · simp
  · nlinarith

lemma pr_J (n : ℕ) : ∀ M : ℕ, n + 1 ≤ M → pr n (J M) = pr n (J (n + 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have := le_tri M
    rw [J, Finset.sum_range_succ, map_add, map_mul, pr_X_pow n _ (by omega), mul_zero, add_zero]
    exact ih

/-- Jacobi's identity `(x;x)^3 = ∑ (-1)^i (2i+1) x^(i(i+1)/2)`, modulo `x^(n+1)`. -/
lemma jac (n : ℕ) : pr n (P X n) ^ 3 = pr n (J (n + 1)) := by
  rw [← pr_J n (2 * n + 1) (by omega)]
  have h := congrArg (pr n) (star (X : PowerSeries ℤ) X_ne_zero (2 * n))
  rw [map_pow, pr_P n (2 * n) (by omega), map_sum] at h
  rw [show pr n (P X n) ^ 3 = pr n (P X n) ^ 2 * pr n (P X n) from pow_succ _ 2, h,
    Finset.sum_mul, J, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases hin : i ≤ n
  · have g1 := pr_gb n (2 * n + 1 + i) (2 * n - i) (by omega) (by omega)
    have g2 := pr_gb n (2 * n - i) (2 * n + 1 + i) (by omega) (by omega)
    rw [show 2 * n + 1 + i + (2 * n - i) = 2 * (2 * n) + 1 by omega] at g1
    rw [show 2 * n - i + (2 * n + 1 + i) = 2 * (2 * n) + 1 by omega] at g2
    have hc : ((2 * n + 1 + i : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) -
        ((2 * n - i : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) =
        ((2 * i + 1 : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) := by
      rw [← Nat.cast_sub (by omega)]; congr 1; omega
    simp only [map_mul, map_pow, map_neg, map_one, map_sub, map_natCast, mul_assoc, sub_mul,
      g1, g2, mul_one, hc]
    ring
  · have := le_tri i
    simp only [map_mul, pr_X_pow n (i * (i + 1) / 2) (by omega), mul_zero, zero_mul]

end jacobi

end Jacobi

noncomputable section

open PowerSeries.WithPiTopology

private abbrev E := pentagonalSeries (ZMod 2)
private abbrev P := PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)
private def tri (i : ℕ) := i * (i + 1) / 2

-- The partition series inverse is from PartitionParity.kolberg.
private theorem partition_mul_euler : P * E = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : P = ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    simpa [Nat.Partition.restricted, Nat.partitionNumber, P] using
      Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  change P * pentagonalSeries (ZMod 2) = 1
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := fun i => by
    simpa [pow_mul] using tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i + 1) : (ZMod 2)⟦X⟧)) (by simp)
  simp_rw [h2]
  exact tprod_one

private theorem coeff_int_cube (n : ℕ) :
    coeff n (pentagonalSeries ℤ ^ 3) = coeff n (Jacobi.J (n + 1)) := by
  have h : Tendsto (fun m => Jacobi.P (X : PowerSeries ℤ) m) atTop
      (𝓝 (pentagonalSeries ℤ)) := (hasProd_one_sub_X_pow ℤ).tendsto_prod_nat
  have hlim := ((continuous_coeff ℤ n).tendsto _).comp (h.pow 3)
  have heq : ∀ᶠ m : ℕ in atTop,
      coeff n (Jacobi.P (X : PowerSeries ℤ) m ^ 3) = coeff n (Jacobi.J (n + 1)) := by
    filter_upwards [eventually_ge_atTop n] with m hm
    apply Jacobi.pr_eq
    rw [map_pow, Jacobi.pr_P n m hm, Jacobi.jac]
  exact tendsto_nhds_unique hlim (tendsto_nhds_of_eventually_eq heq)

private theorem cube_supported {n : ℕ} (h : coeff n (E ^ 3) ≠ 0) : ∃ i, n = tri i := by
  by_contra! hnone
  have hmap : PowerSeries.map (Int.castRingHom (ZMod 2)) (pentagonalSeries ℤ) = E := by
    ext k
    rw [coeff_map]
    by_cases hk : k ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := hk
      simp [E]
    · rw [coeff_pentagonalSeries_eq_zero _ hk, map_zero, E,
        coeff_pentagonalSeries_eq_zero _ hk]
  apply h
  rw [← hmap, ← map_pow, coeff_map, coeff_int_cube, Jacobi.J, map_sum]
  simp only [map_sum]
  apply sum_eq_zero
  intro i hi
  rw [show (-1 : PowerSeries ℤ) ^ i * (↑(2 * i + 1 : ℕ) : PowerSeries ℤ) =
      PowerSeries.C ((-1 : ℤ) ^ i * (↑(2 * i + 1 : ℕ) : ℤ)) by simp]
  rw [coeff_C_mul, coeff_X_pow, if_neg (by simpa [tri, eq_comm] using hnone i), mul_zero, map_zero]

-- Frobenius and its description on power series are as in
-- PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H1.
private theorem pow_eq_expand (Q : PowerSeries (ZMod 2)) (i : ℕ) :
    Q ^ (2 ^ i) = PowerSeries.expand (2 ^ i) (by positivity) Q := by
  have f : iterateFrobenius (ZMod 2) 2 i = RingHom.id _ := by
    apply RingHom.ext
    intro x
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
    simp
  have g := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide : 2 ≠ 0) Q i
  rw [f, MvPowerSeries.map_id] at g
  exact g.symm

private theorem fourth : PowerSeries.expand 4 (by decide) E * P = E ^ 3 := by
  rw [← show E ^ 4 = PowerSeries.expand 4 (by decide) E from pow_eq_expand E 2]
  rw [pow_succ, mul_assoc, mul_comm E P, partition_mul_euler, mul_one]

private theorem sixteenth : PowerSeries.expand 16 (by decide) E * P =
    E ^ 3 * PowerSeries.expand 4 (by decide) (E ^ 3) := by
  rw [← show E ^ 16 = PowerSeries.expand 16 (by decide) E from pow_eq_expand E 4,
    ← show (E ^ 3) ^ 4 = PowerSeries.expand 4 (by decide) (E ^ 3) from pow_eq_expand (E ^ 3) 2,
    ← pow_mul, ← pow_add, show 3 + 3 * 4 = 15 by decide, pow_succ, mul_assoc,
    mul_comm E P, partition_mul_euler, mul_one]

private theorem sixteenth_supported {n : ℕ}
    (h : coeff n (PowerSeries.expand 16 (by decide) E * P) ≠ 0) :
    ∃ a b : ℕ, 8 * n + 5 = a ^ 2 + b ^ 2 := by
  rw [sixteenth, coeff_mul] at h
  obtain ⟨⟨u,v⟩, huv, hp⟩ := exists_ne_zero_of_sum_ne_zero h
  have hs : u + v = n := by simpa using huv
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hp
  have hx : ∃ i, u = tri i := cube_supported hu
  rw [coeff_expand] at hv
  split_ifs at hv with hd <;> try contradiction
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := cube_supported hv
  have ht (k : ℕ) : 8 * tri k + 1 = (2 * k + 1) ^ 2 := by
    have := Jacobi.tri_two k
    dsimp [tri]
    nlinarith
  have hdiv := Nat.mul_div_cancel' hd
  refine ⟨2 * i + 1, 2 * (2 * j + 1), ?_⟩
  rw [mul_pow, ← ht, ← ht, ← hj]
  omega

/- The generalized pentagonal numbers in increasing order. -/

-- The pentagonal indexing is from PartitionParity.bellaiche_nicolas.even.R2.H1.
private def pentNat (i : ℕ) : ℕ :=
  if i % 2 = 0 then (i / 2) * (3 * (i / 2) + 1) / 2
  else ((i + 1) / 2) * (3 * ((i + 1) / 2) - 1) / 2

private lemma two_mul_pentNat_even (j : ℕ) : 2 * pentNat (2 * j) = j * (3 * j + 1) := by
  have hev : 2 ∣ j * (3 * j + 1) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  unfold pentNat
  rw [if_pos (by omega), show 2 * j / 2 = j by omega]
  exact Nat.mul_div_cancel' hev

private lemma two_mul_pentNat_odd (j : ℕ) : 2 * pentNat (2 * j + 1) = (j + 1) * (3 * j + 2) := by
  have hev : 2 ∣ (j + 1) * (3 * j + 2) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * (3 * m + 1), by ring⟩
    · exact ⟨(m + 1) * (3 * (2 * m + 1) + 2), by ring⟩
  unfold pentNat
  rw [if_neg (by omega), show (2 * j + 1 + 1) / 2 = j + 1 by omega,
    show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
  exact Nat.mul_div_cancel' hev

private lemma pentNat_step_even (j : ℕ) : pentNat (2 * j + 1) = pentNat (2 * j) + (2 * j + 1) := by
  have h1 := two_mul_pentNat_even j
  have h2 := two_mul_pentNat_odd j
  nlinarith

private lemma pentNat_step_odd (j : ℕ) : pentNat (2 * j + 2) = pentNat (2 * j + 1) + (j + 1) := by
  have h1 := two_mul_pentNat_odd j
  have h2 := two_mul_pentNat_even (j + 1)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at h2
  nlinarith

private lemma pentNat_strictMono : StrictMono pentNat := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega, pentNat_step_even]; omega
  · rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, pentNat_step_odd]; omega

private lemma le_pentNat (i : ℕ) : i ≤ pentNat i :=
  pentNat_strictMono.id_le i

private lemma pentNat_zero : pentNat 0 = 0 := by
  have h := two_mul_pentNat_even 0
  simpa using h

private lemma pentNat_iff_int (d : ℕ) :
    (∃ i : ℕ, pentNat i = d) ↔ ∃ k : ℤ, k * (3 * k + 1) = 2 * (d : ℤ) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨(j : ℤ), ?_⟩
      have h := two_mul_pentNat_even j
      rw [show j + j = 2 * j by omega]
      exact_mod_cast h.symm
    · refine ⟨-((j + 1 : ℕ) : ℤ), ?_⟩
      have h := two_mul_pentNat_odd j
      have hz : ((j + 1) * (3 * j + 2) : ℤ) = 2 * (pentNat (2 * j + 1) : ℤ) := by
        exact_mod_cast h.symm
      push_cast at hz ⊢
      linarith
  · rintro ⟨k, hk⟩
    by_cases h0 : 0 ≤ k
    · lift k to ℕ using h0
      refine ⟨2 * k, ?_⟩
      have h := two_mul_pentNat_even k
      have hk' : k * (3 * k + 1) = 2 * d := by exact_mod_cast hk
      omega
    · set j : ℕ := (-k).toNat - 1
      have hkj : k = -((j + 1 : ℕ) : ℤ) := by omega
      rw [hkj] at hk
      refine ⟨2 * j + 1, ?_⟩
      have h := two_mul_pentNat_odd j
      have hz : (2 * pentNat (2 * j + 1) : ℤ) = ((j + 1) * (3 * j + 2) : ℤ) := by
        exact_mod_cast h
      push_cast at hk hz
      have : (2 * pentNat (2 * j + 1) : ℤ) = 2 * (d : ℤ) := by linarith
      omega

private theorem pent_range (n : ℕ) :
    n ∈ Set.range pentagonal ↔ ∃ i, pentNat i = n := by
  rw [pentNat_iff_int]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨-z, by nlinarith [two_mul_natCast_pentagonal z]⟩
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hh := two_mul_natCast_pentagonal (-k)
    have h : (pentagonal (-k) : ℤ) = n := by nlinarith
    exact_mod_cast h

open scoped Classical in
private theorem coeff_E (n : ℕ) :
    coeff n E = if ∃ i, pentNat i = n then 1 else 0 := by
  classical
  by_cases hn : n ∈ Set.range pentagonal
  · rw [if_pos ((pent_range n).mp hn)]
    have hne : coeff n E ≠ 0 := by simpa [E] using hn
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hne
  · rw [if_neg (mt (pent_range n).mpr hn)]
    exact coeff_pentagonalSeries_eq_zero _ hn

private abbrev conv (d : ℕ) (hd : d ≠ 0) := PowerSeries.expand d hd E * P

private def window (d j : ℕ) : Finset ℕ :=
  Ico (d * pentNat (2*j)) (d * pentNat (2*j+1))

private theorem window_card (d j : ℕ) : (window d j).card = d * (2*j+1) := by
  simp [window, Nat.card_Ico, pentNat_step_even, mul_add]

private def evenUpTo (x : ℝ) : Set ℕ := {n | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}

private theorem evenUpTo_finite (x : ℝ) : (evenUpTo x).Finite :=
  (Set.finite_Iic ⌊x⌋₊).subset fun _ h => Nat.le_floor h.1

private def A (x : ℝ) : ℝ := ((evenUpTo x).ncard : ℝ)

-- The convolution count uses the odd-length windows of
-- PartitionParity.bellaiche_nicolas.even.R2.H1.
set_option maxHeartbeats 1200000 in
private theorem witness {d j n : ℕ} (hd : 0 < d) (hn : n ∈ window d j)
    (hz : coeff n (conv d hd.ne') = 0) :
    ∃ i < 2*j+1, Even (Nat.partitionNumber (n - d * pentNat i)) := by
  classical
  have hn' := mem_Ico.mp hn
  let S := (range (2*j+1)).image (fun i => d * pentNat i)
  have sub : S ⊆ range (n+1) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hi' := mem_range.mp hi
    have hmono : pentNat i ≤ pentNat (2*j) := pentNat_strictMono.monotone (by omega)
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left d hmono).trans hn'.1))
  have inS : ∀ a ∈ S, coeff a (expand d hd.ne' E) = 1 := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [coeff_expand, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hd, coeff_E,
      if_pos ⟨i,rfl⟩]
  have outS : ∀ a ∈ range (n+1), a ∉ S → coeff a (expand d hd.ne' E) = 0 := by
    intro a ha hnot
    rw [coeff_expand]
    split_ifs with hdiv <;> try rfl
    rw [coeff_E, if_neg]
    rintro ⟨i,hi⟩
    have hid : d * pentNat i = a := by rw [hi]; exact Nat.mul_div_cancel' hdiv
    have hilt : i < 2*j+1 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left d (pentNat_strictMono.monotone h)
      have := mem_range.mp ha
      change d * pentNat (2*j) ≤ n ∧ n < d * pentNat (2*j+1) at hn'
      omega
    exact hnot (mem_image.mpr ⟨i,mem_range.mpr hilt,hid⟩)
  have count : S.card = 2*j+1 := by
    dsimp [S]
    rw [card_image_of_injective _ (fun _ _ h =>
      pentNat_strictMono.injective (Nat.eq_of_mul_eq_mul_left hd h)), card_range]
  change coeff n (expand d hd.ne' E * P) = 0 at hz
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hz
  simp only [P, coeff_mk] at hz
  change (∑ a ∈ range (n+1), coeff a (expand d hd.ne' E) *
    (Nat.partitionNumber (n-a) : ZMod 2)) = 0 at hz
  rw [← sum_subset sub (fun a ha hnot => by rw [outS a ha hnot, zero_mul])] at hz
  by_contra! bad
  have all : ∀ a ∈ S, coeff a (expand d hd.ne' E) * (Nat.partitionNumber (n-a) : ZMod 2) = 1 := by
    intro a ha
    rw [inS a ha, one_mul]
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ZMod.natCast_eq_one_iff_odd.mpr (Nat.not_even_iff_odd.mp (bad i (mem_range.mp hi)))
  rw [sum_congr rfl all, sum_const, nsmul_one, count] at hz
  have he : Even (2*j+1) := ZMod.natCast_eq_zero_iff_even.mp hz
  exact (Nat.not_even_iff_odd.mpr ⟨j,rfl⟩) he

private theorem sum_odd (J : ℕ) : (∑ j ∈ range J, (2*j+1)) = J^2 := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; ring

private theorem windows_disjoint (d J : ℕ) :
    Set.PairwiseDisjoint (range J : Set ℕ) (window d) := by
  intro a _ b _ hab
  rw [Function.onFun, Finset.disjoint_left]
  intro n ha hb
  have ha' := mem_Ico.mp ha
  have hb' := mem_Ico.mp hb
  change d * pentNat (2*a) ≤ n ∧ n < d * pentNat (2*a+1) at ha'
  change d * pentNat (2*b) ≤ n ∧ n < d * pentNat (2*b+1) at hb'
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have := Nat.mul_le_mul_left d (pentNat_strictMono.monotone (show 2*a+1 ≤ 2*b by omega))
    omega
  · have := Nat.mul_le_mul_left d (pentNat_strictMono.monotone (show 2*b+1 ≤ 2*a by omega))
    omega

private theorem window_le {d J j n : ℕ} (hj : j < J) (hn : n ∈ window d j) :
    n ≤ d * pentNat (2*J) := by
  have hu : n < d * pentNat (2*j+1) := (mem_Ico.mp hn).2
  exact hu.le.trans (Nat.mul_le_mul_left d
    (pentNat_strictMono.monotone (show 2*j+1 ≤ 2*J by omega)))

private theorem count_windows {d J : ℕ} (hd : 0 < d) {x : ℝ}
    (hx : (d * pentNat (2*J) : ℕ) ≤ x) (q : ℕ → Prop) [DecidablePred q]
    (hq : ∀ n, q n → coeff n (conv d hd.ne') = 0) :
    (∑ j ∈ range J, (((window d j).filter q).card : ℝ)) ≤ A x * (2*J+2) := by
  classical
  let C := (range J).biUnion (fun j => (window d j).filter q)
  let V := (evenUpTo_finite x).toFinset
  have disj : Set.PairwiseDisjoint (range J : Set ℕ)
      (fun j => (window d j).filter q) := by
    intro a ha b hb hab
    exact (windows_disjoint d J ha hb hab).mono (filter_subset _ _) (filter_subset _ _)
  have total : C.card ≤ V.card * (2*J+2) := by
    have sub : C ⊆ (V ×ˢ range (2*J+2)).image (fun p => p.1 + d * pentNat p.2) := by
      intro n hn
      obtain ⟨j,hj,hnj⟩ := mem_biUnion.mp hn
      obtain ⟨hnw,hnq⟩ := mem_filter.mp hnj
      have hj' := mem_range.mp hj
      obtain ⟨i,hi,he⟩ := witness hd hnw (hq n hnq)
      have hs : d * pentNat i ≤ n := by
        have h := Nat.mul_le_mul_left d (pentNat_strictMono.monotone (show i ≤ 2*j by omega))
        exact h.trans (mem_Ico.mp hnw).1
      have hnx : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr (window_le hj' hnw)).trans hx
      have hv : n - d * pentNat i ∈ V :=
        (evenUpTo_finite x).mem_toFinset.mpr ⟨(Nat.cast_le.mpr (Nat.sub_le _ _)).trans hnx,he⟩
      exact mem_image.mpr ⟨(n - d * pentNat i,i),
        mem_product.mpr ⟨hv,mem_range.mpr (by omega)⟩, Nat.sub_add_cancel hs⟩
    exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product,card_range]))
  have hC : C.card = ∑ j ∈ range J, ((window d j).filter q).card :=
    card_biUnion disj
  have hV : V.card = (evenUpTo x).ncard := (Set.ncard_eq_toFinset_card _ _).symm
  rw [hC,hV] at total
  dsimp [A]
  exact_mod_cast total

private theorem choose_layer (d : ℕ) (hd : 0 < d) (x : ℝ) (hx : 0 ≤ x) :
    ∃ J : ℕ, (d * pentNat (2*J) : ℕ) ≤ x ∧ x < (d * pentNat (2*(J+1)) : ℕ) := by
  let N := ⌊x⌋₊
  let S := (range (N+1)).filter (fun j => d * pentNat (2*j) ≤ N)
  have ne : S.Nonempty := ⟨0, by simp [S,pentNat_zero]⟩
  let J := S.max' ne
  have hj : d * pentNat (2*J) ≤ N := (mem_filter.mp (max'_mem S ne)).2
  refine ⟨J,(Nat.cast_le.mpr hj).trans (Nat.floor_le hx),?_⟩
  by_contra! bad
  have h := Nat.le_floor bad
  have hz : J+1 ≤ d * pentNat (2*(J+1)) :=
    (show J+1 ≤ pentNat (2*(J+1)) from (by omega : J+1 ≤ 2*(J+1)).trans
      (le_pentNat _)).trans (Nat.le_mul_of_pos_left _ hd)
  have mem : J+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  have := le_max' S (J+1) mem
  omega
/- Each prime congruent to three modulo four excludes precisely the
nonzero multiples of that prime modulo its square. -/

private def passes (S : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ S, n % p ≠ 0 ∨ n % p^2 = 0

private def modulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, p^2
private def survivors (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p^2+1-p)
open scoped Classical in
private def residues (S : Finset ℕ) : Finset ℕ :=
  (range (modulus S)).filter (passes S)

private theorem passes_mod {S : Finset ℕ} {m n : ℕ}
    (hm : ∀ p ∈ S, p^2 ∣ m) : passes S (n % m) ↔ passes S n := by
  apply forall₂_congr
  intro p hp
  have hp2 := hm p hp
  have hp1 : p ∣ m := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
  rw [Nat.mod_mod_of_dvd _ hp1, Nat.mod_mod_of_dvd _ hp2]

private theorem modulus_pos {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) :
    0 < modulus S :=
  prod_pos fun p hp => pow_pos (h p hp).pos _

private theorem residue_bound_single (p : ℕ) (hp : 0 < p) :
    ((range (p^2)).filter (fun n => n%p ≠ 0 ∨ n%p^2 = 0)).card ≤ p^2+1-p := by
  let Q : ℕ → Prop := fun n => n%p ≠ 0 ∨ n%p^2 = 0
  have bad : p-1 ≤ ((range (p^2)).filter (fun n => ¬ Q n)).card := by
    rw [← card_range (p-1)]
    apply card_le_card_of_injOn (fun i => p*(i+1))
    · intro i hi
      have hb : i+1 < p := by
        have := mem_range.mp hi
        omega
      have hlt : p*(i+1) < p^2 := by rw [pow_two]; gcongr
      have hpos : 0 < p*(i+1) := by positivity
      exact mem_filter.mpr ⟨mem_range.mpr hlt, by
        simp [Q, Nat.mod_eq_of_lt hlt, hpos.ne']⟩
    · intro a _ b _ hab
      have := Nat.eq_of_mul_eq_mul_left hp hab
      omega
  have hcard := card_filter_add_card_filter_not (s := range (p^2)) Q
  rw [card_range] at hcard
  change ((range (p^2)).filter Q).card ≤ _
  omega

private theorem residue_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (residues S).card ≤ survivors S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    change ((range 1).filter (passes ∅)).card ≤ 1
    exact (card_filter_le _ _).trans_eq (card_range _)
  | insert p S hp ih =>
    have hpP := hS p (mem_insert_self _ _)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : (p^2).Coprime (modulus S) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes hpP (hS' q hq)).mpr (by
        intro e
        exact hp (e.symm ▸ hq))
    have hM : modulus (insert p S) = p^2 * modulus S := prod_insert hp
    let T := (range (p^2)).filter (fun n => n%p ≠ 0 ∨ n%p^2 = 0)
    have hr : (residues (insert p S)).card ≤ (T ×ˢ residues S).card := by
      apply card_le_card_of_injOn (fun n => (n % p^2, n % modulus S))
      · intro n hn
        obtain ⟨_,hnp⟩ := mem_filter.mp hn
        have hpp := hnp p (mem_insert_self _ _)
        have hdiv : p ∣ p^2 := dvd_pow_self p (by decide)
        apply mem_product.mpr
        refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hpP.pos 2)),?_⟩,?_⟩
        · simpa [Nat.mod_mod_of_dvd _ hdiv] using hpp
        · refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (modulus_pos hS')),?_⟩
          apply (passes_mod (fun q hq => dvd_prod_of_mem (fun r => r^2) hq)).mpr
          exact fun q hq => hnp q (mem_insert_of_mem hq)
      · intro a ha b hb hab
        have hmod : a ≡ b [MOD p^2 * modulus S] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
            ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩
        have ha' := mem_range.mp (mem_filter.mp ha).1
        have hb' := mem_range.mp (mem_filter.mp hb).1
        rw [hM] at ha' hb'
        simpa [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using hmod
    rw [card_product] at hr
    exact hr.trans (by
      change _ ≤ ∏ q ∈ insert p S, (q^2+1-q)
      rw [prod_insert hp]
      exact Nat.mul_le_mul (residue_bound_single p hpP.pos) (ih hS'))

private theorem eight_coprime_modulus {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p%4 = 3) : (modulus S).Coprime 8 := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_right
  intro p hp
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, (hS p hp).1.coprime_iff_not_dvd]
  intro h
  have h2 : p ∣ (2:ℕ)^3 := h
  have h' := (Nat.dvd_prime Nat.prime_two).mp ((hS p hp).1.dvd_of_dvd_pow h2)
  have := (hS p hp).2
  omega

open scoped Classical in
private theorem sieve_interval {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p%4 = 3)
    {δ : ℝ} (hδ : (survivors S : ℝ) ≤ δ * (modulus S : ℝ)) (hδ1 : δ ≤ 1)
    (a b : ℕ) :
    (1-δ) * ((Ico a b).card : ℝ) - (modulus S : ℝ) ≤
      (((Ico a b).filter (fun n => ¬ passes S (8*n+5))).card : ℝ) := by
  classical
  let m := modulus S
  let I := Ico a b
  let bad := I.filter (fun n => passes S (8*n+5))
  have hm : 0 < m := modulus_pos fun p hp => (hS p hp).1
  have hinj : bad.card ≤ (I.card / m + 1) * (residues S).card := by
    rw [← card_range (I.card / m + 1), ← card_product]
    apply card_le_card_of_injOn (fun n => ((n-a)/m, (8*n+5)%m))
    · intro n hn
      obtain ⟨hnI,hnS⟩ := mem_filter.mp hn
      have h := mem_Ico.mp hnI
      change a ≤ n ∧ n < b at h
      have hlen : n-a ≤ I.card := by rw [Nat.card_Ico]; omega
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlen)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
      exact (passes_mod (fun p hp => dvd_prod_of_mem (fun q => q^2) hp)).mpr hnS
    · intro n hn n' hn' heq
      have eq1 : (n-a)/m = (n'-a)/m := congrArg Prod.fst heq
      have eq2 : 8*n+5 ≡ 8*n'+5 [MOD m] := congrArg Prod.snd heq
      have nn' := Nat.ModEq.cancel_left_of_coprime (eight_coprime_modulus hS)
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 5) eq2)
      have hd : n-a ≡ n'-a [MOD m] := by
        have h1 := (mem_Ico.mp (mem_filter.mp hn).1).1
        have h2 := (mem_Ico.mp (mem_filter.mp hn').1).1
        exact Nat.ModEq.sub h1 h2 nn' (Nat.ModEq.refl a)
      have hn1 := Nat.mod_add_div (n-a) m
      have hn2 := Nat.mod_add_div (n'-a) m
      rw [Nat.ModEq] at hd
      rw [hd,eq1] at hn1
      have h1 := (mem_Ico.mp (mem_filter.mp hn).1).1
      have h2 := (mem_Ico.mp (mem_filter.mp hn').1).1
      omega
  have hn := hinj.trans (Nat.mul_le_mul_left _ (residue_bound S fun p hp => (hS p hp).1))
  have hc : (bad.card : ℝ) ≤ ((I.card / m : ℕ) + 1 : ℝ) * (survivors S : ℝ) := by
    exact_mod_cast hn
  have hl : ((I.card / m : ℕ) : ℝ) * (m : ℝ) ≤ I.card := by
    exact_mod_cast Nat.div_mul_le_self I.card m
  have hdpos : 0 ≤ δ := by
    rcases le_or_gt 0 δ with h | h
    · exact h
    have := mul_neg_of_neg_of_pos h (Nat.cast_pos.mpr hm)
    linarith [Nat.cast_nonneg (α := ℝ) (survivors S)]
  have he := mul_le_mul_of_nonneg_left hδ (show 0 ≤ ((I.card / m : ℕ) + 1 : ℝ) by positivity)
  have hδm := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg (α := ℝ) m)
  have hℓ := mul_le_mul_of_nonneg_left hl hdpos
  have hs : (bad.card : ℝ) + (((Ico a b).filter (fun n => ¬ passes S (8*n+5))).card : ℝ) =
      (I.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := I) (fun n => passes S (8*n+5))
  change (survivors S : ℝ) ≤ δ * (m : ℝ) at hδ
  change (1-δ) * (I.card : ℝ) - (m : ℝ) ≤ _
  nlinarith only [hc,he,hδm,hℓ,hs]
private theorem sixteenth_zero {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p%4 = 3) {n : ℕ} (h : ¬ passes S (8*n+5)) :
    coeff n (conv 16 (by decide)) = 0 := by
  by_contra hn
  apply h
  intro p hp
  have hpP := (hS p hp).1
  by_cases hdiv : (8*n+5)%p = 0
  · right
    have hd := Nat.dvd_of_mod_eq_zero hdiv
    have hne : 8*n+5 ≠ 0 := by omega
    let _ : Fact p.Prime := ⟨hpP⟩
    have he := (Nat.eq_sq_add_sq_iff.mp (sixteenth_supported hn)) p
      (Nat.mem_primeFactors.mpr ⟨hpP,hd,hne⟩) (hS p hp).2
    have hpos := one_le_padicValNat_of_dvd hne hd
    have htwo : 2 ≤ padicValNat p (8*n+5) := by
      rw [Nat.even_iff] at he
      omega
    exact Nat.mod_eq_zero_of_dvd ((padicValNat_dvd_iff_le hne).mpr htwo)
  · exact Or.inl hdiv

open Real in
private theorem sqrt_layer {d J : ℕ} {x a b : ℝ}
    (hu : x < (d * pentNat (2*(J+1)) : ℕ))
    (h : (d : ℝ) * ((J+1 : ℕ) * (3*(J+1 : ℕ)+1) : ℕ) ≤ 2*(a*((J : ℝ)+b))^2)
    (hp : 0 ≤ a*((J : ℝ)+b)) :
    sqrt x ≤ a*((J : ℝ)+b) := by
  apply (sqrt_le_left hp).mpr
  have ht := congrArg (fun n : ℕ => (n : ℝ)) (two_mul_pentNat_even (J+1))
  push_cast at ht hu h
  rw [← ht] at h
  nlinarith only [h, hu]

private theorem sieve_windows {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p%4 = 3)
    {δ x : ℝ} (hδ : (survivors S : ℝ) ≤ δ * (modulus S : ℝ)) (hδ1 : δ ≤ 1/2)
    (hx : 0 ≤ x) (hsize : 10000 * (modulus S : ℝ) ≤ Real.sqrt x) :
    (1-δ)*1.63*Real.sqrt x ≤ A x := by
  classical
  obtain ⟨J,hJ,hu⟩ := choose_layer 16 (by decide) x hx
  let m : ℝ := modulus S
  let j : ℝ := J
  have hmm : (1:ℝ) ≤ m := by
    change 1 ≤ (modulus S : ℝ)
    exact_mod_cast (show 1 ≤ modulus S from modulus_pos (fun p hp => (hS p hp).1))
  have sup : Real.sqrt x ≤ 4.9*(j+1.2) := by
    apply sqrt_layer hu
    · norm_num
      nlinarith only [Nat.cast_nonneg (α := ℝ) J, sq_nonneg (J : ℝ)]
    · positivity
  have hj : 2000*m ≤ j := by linarith
  have hj0 : 0 ≤ j := by linarith
  have hj' : 2000 ≤ j := by linarith
  have hjm : 2000*m*j ≤ j*j := by gcongr
  have hnum : 1.63 * Real.sqrt x * (2*j+2) ≤ 16*j^2-2*m*j := by
    calc
      _ ≤ 1.63 * (4.9*(j+1.2)) * (2*j+2) := by gcongr
      _ ≤ _ := by nlinarith only [hjm, hj', mul_le_mul_of_nonneg_right hj' hj0]
  have hq : ∀ n : ℕ, ¬ passes S (8*n+5) → coeff n (conv 16 (by decide)) = 0 :=
    fun _ hn => sixteenth_zero hS hn
  have hcount := count_windows (by decide : 0 < 16) hJ (fun n => ¬ passes S (8*n+5)) hq
  have htotal :
      (1-δ)*(16*j^2)-m*j ≤ A x * (2*j+2) := by
    apply le_trans _ hcount
    have ha :
        (∑ k ∈ range J, ((1-δ) * (16*(2*(k : ℝ)+1)) - m)) ≤
          ∑ k ∈ range J, (((window 16 k).filter (fun n => ¬ passes S (8*n+5))).card : ℝ) := by
      apply sum_le_sum
      intro k _
      have h := sieve_interval hS hδ (by linarith : δ ≤ 1)
        (16 * pentNat (2*k)) (16 * pentNat (2*k+1))
      change (1-δ) * ((window 16 k).card : ℝ) - m ≤ _ at h
      rw [window_card] at h
      push_cast at h
      exact h
    have hs : (∑ k ∈ range J, (2*(k : ℝ)+1)) = j^2 := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_odd J)
      push_cast at h
      exact h
    calc
      _ = ∑ k ∈ range J, ((1-δ) * (16*(2*(k : ℝ)+1)) - m) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul, hs]
        change _ = _ - (J : ℝ) * m
        ring
      _ ≤ _ := ha
  have hn := mul_le_mul_of_nonneg_left hnum (show 0 ≤ 1-δ by linarith)
  have hdiff : m*j ≤ (1-δ)*(2*m*j) := by
    have hh := mul_le_mul_of_nonneg_right hδ1 (show 0 ≤ 2*m*j by positivity)
    linarith
  have hfinal : ((1-δ)*1.63*Real.sqrt x)*(2*j+2) ≤ A x*(2*j+2) := by
    linarith only [hn,hdiff,htotal]
  exact le_of_mul_le_mul_right hfinal (by positivity)

open scoped Classical in
private theorem fourth_count {x : ℝ} {J : ℕ}
    (hJ : (4 * pentNat (2*J) : ℕ) ≤ x)
    (hu : x < (4 * pentNat (2*(J+1)) : ℕ)) :
    4*(J : ℝ)^2 - (4*J+4) ≤ A x * (2*J+2) := by
  classical
  let q : ℕ → Prop := fun n => ¬ ∃ i, n = tri i
  have hq (n : ℕ) (hn : q n) : coeff n (conv 4 (by decide)) = 0 := by
    change coeff n (expand 4 (by decide) E * P) = 0
    rw [fourth]
    exact not_ne_iff.mp (mt cube_supported hn)
  have hc := count_windows (by decide : 0 < 4) hJ q hq
  apply le_trans _ hc
  let B := (range J).biUnion (fun j => (window 4 j).filter (fun n => ¬q n))
  have hcard : B.card = ∑ j ∈ range J, ((window 4 j).filter (fun n => ¬q n)).card := by
    apply card_biUnion
    intro a ha b hb hab
    exact (windows_disjoint 4 J ha hb hab).mono (filter_subset _ _) (filter_subset _ _)
  have hsmall : B ⊆ (range (4*J+4)).image tri := by
    intro n hn
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hn
    obtain ⟨hnw,hbad⟩ := mem_filter.mp h
    have hh : ∃ i, n = tri i := not_not.mp hbad
    obtain ⟨i,rfl⟩ := hh
    refine mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩
    by_contra! hge
    have htri := Jacobi.tri_two i
    have hnn := (Nat.cast_le.mpr (window_le (mem_range.mp hj) hnw)).trans hJ
    have htriR := congrArg (fun n : ℕ => (n : ℝ)) htri
    change (↑(2 * tri i) : ℝ) = _ at htriR
    have hhi : (4*(J : ℝ)+4) ≤ (i : ℝ) := by exact_mod_cast hge
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 4*(J : ℝ)+4) hhi 2
    have ht := congrArg (fun n : ℕ => (n : ℝ)) (two_mul_pentNat_even (J+1))
    push_cast at htriR ht hu
    nlinarith only [htriR,ht,hu,hnn,hs,Nat.cast_nonneg (α := ℝ) i,
      Nat.cast_nonneg (α := ℝ) J, sq_nonneg (J : ℝ)]
  have hb : (B.card : ℝ) ≤ 4*(J : ℝ)+4 := by
    exact_mod_cast ((card_le_card hsmall).trans (card_image_le.trans_eq (card_range _)))
  have ht :
      (∑ j ∈ range J, (((window 4 j).filter q).card : ℝ)) + (B.card : ℝ) = 4*(J : ℝ)^2 := by
    rw [hcard, Nat.cast_sum, ← sum_add_distrib]
    calc
      _ = ∑ j ∈ range J, (4*(2*(j : ℝ)+1)) := by
        apply sum_congr rfl
        intro j _
        have hh := card_filter_add_card_filter_not (s := window 4 j) q
        rw [window_card] at hh
        exact_mod_cast hh
      _ = _ := by rw [← mul_sum]; congr 1; exact_mod_cast sum_odd J
  linarith

open Real in
private theorem fourth_bounds {x : ℝ} (hx : 400 ≤ x) :
    0.5 * sqrt x ≤ A x ∧ (400000 ≤ x → 0.8 * sqrt x ≤ A x) := by
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨J,hJ,hu⟩ := choose_layer 4 (by decide) x hx0
  have hb : ∀ {k : ℕ}, ((4 * pentNat (2*k) : ℕ) : ℝ) ≤ x → k ≤ J := by
    intro k hk
    by_contra! hn
    have hh : 4 * pentNat (2*(J+1)) ≤ 4 * pentNat (2*k) :=
      Nat.mul_le_mul_left _ (pentNat_strictMono.monotone (by omega))
    exact (not_lt_of_ge ((Nat.cast_le.mpr hh).trans hk)) hu
  have hj : (8 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hb (by norm_num [pentNat]; linarith : 
    ((4 * pentNat (2*8) : ℕ) : ℝ) ≤ x)
  have hnum := fourth_count hJ hu
  have hsup : sqrt x ≤ 2.45*((J : ℝ)+1.3) := by
    apply sqrt_layer hu
    · norm_num
      nlinarith only [Nat.cast_nonneg (α := ℝ) J, sq_nonneg (J : ℝ)]
    · positivity
  have fin (k : ℝ) (hk : 0 ≤ k)
      (hc : k*(2.45*((J : ℝ)+1.3))*(2*J+2) ≤ 4*(J : ℝ)^2-(4*J+4)) :
      k * sqrt x ≤ A x := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*(J : ℝ)+2 by positivity)
    calc
      _ ≤ k * (2.45*((J : ℝ)+1.3)) * (2*J+2) := by gcongr
      _ ≤ _ := hc.trans hnum
  constructor
  · apply fin 0.5 (by norm_num)
    nlinarith only [hj,mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) J)]
  · intro hx'
    have hJ' : (256 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hb (by norm_num [pentNat]; linarith :
      ((4 * pentNat (2*256) : ℕ) : ℝ) ≤ x)
    apply fin 0.8 (by norm_num)
    nlinarith only [hJ',mul_le_mul_of_nonneg_right hJ' (Nat.cast_nonneg (α := ℝ) J)]

private def pentHit (n : ℕ) : Bool :=
  (List.range (n+1)).any (fun i => pentNat i == n)

private theorem coeff_E_test (n : ℕ) :
    coeff n E = if pentHit n then 1 else 0 := by
  have h : (∃ i, pentNat i = n) ↔ pentHit n = true := by
    simp only [pentHit, List.any_eq_true, List.mem_range, beq_iff_eq]
    exact ⟨fun ⟨i,hi⟩ => ⟨i, by have := le_pentNat i; omega, hi⟩, fun ⟨i,_,hi⟩ => ⟨i,hi⟩⟩
  by_cases hh : pentHit n = true
  · rw [coeff_E, if_pos (h.mpr hh), if_pos hh]
  · rw [coeff_E, if_neg (mt h.mp hh), if_neg hh]

private def initialValues : List ℕ :=
  [1,1,0,1,1,1,1,1,0,0,0,0,1,1,1,0,1,1,1,0,1,0]

private def initialValue (n : ℕ) : ZMod 2 := (initialValues[n]?.getD 0 : ℕ)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem initial_convolution :
    ∀ n : Fin 22,
      (∑ i ∈ range ((n : ℕ)+1), (if pentHit i then (1 : ZMod 2) else 0) *
        initialValue ((n : ℕ)-i)) = if (n : ℕ) = 0 then 1 else 0 := by
  decide

private theorem initial_correct (n : ℕ) (hn : n < 22) : coeff n P = initialValue n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp : E*P = 1 := (mul_comm E P).trans partition_mul_euler
    have h := congrArg (coeff n) hp
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at h
    simp only [Nat.succ_eq_add_one, coeff_E_test, sum_range_succ'] at h
    have g := initial_convolution ⟨n,hn⟩
    change (∑ i ∈ range (n+1), (if pentHit i then (1 : ZMod 2) else 0) *
      initialValue (n-i)) = if n = 0 then 1 else 0 at g
    rw [sum_range_succ'] at g
    have hi0 : pentHit 0 = true := rfl
    simp only [hi0, if_true, Nat.sub_zero, one_mul] at g h
    have heq : ∀ i ∈ range n, (if pentHit (i+1) then (1 : ZMod 2) else 0) *
        coeff (n-(i+1)) P = (if pentHit (i+1) then 1 else 0) * initialValue (n-(i+1)) := by
      intro i hi
      have hh := mem_range.mp hi
      rw [ih _ (by omega) (by omega)]
    rw [sum_congr rfl heq] at h
    exact add_left_cancel (h.trans g.symm)

private theorem lower_of_finite {x : ℝ} (T : Finset ℕ)
    (h : ∀ n ∈ T, (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)) :
    (T.card : ℝ) ≤ A x := by
  dsimp [A]
  rw [Set.ncard_eq_toFinset_card _ (evenUpTo_finite x)]
  exact_mod_cast card_le_card (fun n hn => (evenUpTo_finite x).mem_toFinset.mpr (h n hn))

private theorem initial_even (n : ℕ) (hn : n < 22) (hv : initialValue n = 0) :
    Even (Nat.partitionNumber n) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  simpa only [P, coeff_mk] using (initial_correct n hn).trans hv

/- The sieve intervals use an integer upper bound for the product of the
surviving proportions. Rounding each factor upward preserves the upper bound. -/

private def smallFactorial : ℕ := 1223197999357777543039696182414435162610342661776910645362569577925778060675941939922804657318461016872678225710031079419068074399622956836014525480673160842019104507525971409411948363857805151832089524581851133663561236028253994656120945974820721313341774246378344189009284130449182211402760687401123968686253210700762476701113615001670113918023270088047555311190619922260507032665601091911774798829093249649834507395385635116543872571259963954229830158661855825843562114049435008591617823342903409063688397484274664421234308633728079583981061102135132953561148816886444448735725968263763093539517567692235766592667672909776471587371794828246801107939820030565802166437410688975365674177748854283880496556408832000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem smallFactorial_eq : smallFactorial = Nat.factorial 375 := by
  rfl

private def selected (p : ℕ) : Bool :=
  if p ≤ 20 then p != 15
  else if p ≤ 375 then p.gcd 2432902008176640000 == 1
  else p.gcd smallFactorial == 1

private def scale : ℕ := 1000000000

private def step (state : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  let p := 4*i+3
  if selected p then
    ((state.1 * (p^2+1-p) + p^2-1)/(p^2), state.2+1)
  else state

private def scan (state : ℕ × ℕ) (a n : ℕ) : ℕ × ℕ :=
  (List.range' a n).foldl step state

private theorem scan_append (state : ℕ × ℕ) (a n m : ℕ) :
    scan state a (n+m) = scan (scan state a n) (a+n) m := by
  simp only [scan, ← List.foldl_append]
  congr 1
  simpa only [one_mul] using (List.range'_append (s := a) (m := n) (n := m) (step := 1)).symm

private theorem scan_to_0 : scan (scale,0) 0 0 = (1000000000,0) := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_300 : scan (scale,0) 0 300 = (396890847,100) := by
  rw [show 300 = 0+300 by rfl, scan_append, scan_to_0]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_1000 : scan (scale,0) 0 1000 = (366880633,280) := by
  rw [show 1000 = 300+700 by rfl, scan_append, scan_to_300]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_1500 : scan (scale,0) 0 1500 = (358130466,399) := by
  rw [show 1500 = 1000+500 by rfl, scan_append, scan_to_1000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_2000 : scan (scale,0) 0 2000 = (352584367,507) := by
  rw [show 2000 = 1500+500 by rfl, scan_append, scan_to_1500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_2500 : scan (scale,0) 0 2500 = (348216123,619) := by
  rw [show 2500 = 2000+500 by rfl, scan_append, scan_to_2000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_3000 : scan (scale,0) 0 3000 = (344707798,730) := by
  rw [show 3000 = 2500+500 by rfl, scan_append, scan_to_2500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_3500 : scan (scale,0) 0 3500 = (341986647,833) := by
  rw [show 3500 = 3000+500 by rfl, scan_append, scan_to_3000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_4000 : scan (scale,0) 0 4000 = (339536143,941) := by
  rw [show 4000 = 3500+500 by rfl, scan_append, scan_to_3500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_4500 : scan (scale,0) 0 4500 = (337448235,1046) := by
  rw [show 4500 = 4000+500 by rfl, scan_append, scan_to_4000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_5000 : scan (scale,0) 0 5000 = (335854359,1136) := by
  rw [show 5000 = 4500+500 by rfl, scan_append, scan_to_4500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_5500 : scan (scale,0) 0 5500 = (334193885,1240) := by
  rw [show 5500 = 5000+500 by rfl, scan_append, scan_to_5000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_6000 : scan (scale,0) 0 6000 = (332739259,1340) := by
  rw [show 6000 = 5500+500 by rfl, scan_append, scan_to_5500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_6500 : scan (scale,0) 0 6500 = (331463341,1436) := by
  rw [show 6500 = 6000+500 by rfl, scan_append, scan_to_6000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_7000 : scan (scale,0) 0 7000 = (330288458,1532) := by
  rw [show 7000 = 6500+500 by rfl, scan_append, scan_to_6500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_7500 : scan (scale,0) 0 7500 = (329138413,1633) := by
  rw [show 7500 = 7000+500 by rfl, scan_append, scan_to_7000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_8000 : scan (scale,0) 0 8000 = (328152305,1726) := by
  rw [show 8000 = 7500+500 by rfl, scan_append, scan_to_7500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_8500 : scan (scale,0) 0 8500 = (327148232,1827) := by
  rw [show 8500 = 8000+500 by rfl, scan_append, scan_to_8000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_9000 : scan (scale,0) 0 9000 = (326214486,1927) := by
  rw [show 9000 = 8500+500 by rfl, scan_append, scan_to_8500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_9500 : scan (scale,0) 0 9500 = (325387255,2021) := by
  rw [show 9500 = 9000+500 by rfl, scan_append, scan_to_9000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_10000 : scan (scale,0) 0 10000 = (324588463,2117) := by
  rw [show 10000 = 9500+500 by rfl, scan_append, scan_to_9500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_10500 : scan (scale,0) 0 10500 = (323821958,2214) := by
  rw [show 10500 = 10000+500 by rfl, scan_append, scan_to_10000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_11000 : scan (scale,0) 0 11000 = (323143944,2304) := by
  rw [show 11000 = 10500+500 by rfl, scan_append, scan_to_10500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_11500 : scan (scale,0) 0 11500 = (322504923,2393) := by
  rw [show 11500 = 11000+500 by rfl, scan_append, scan_to_11000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_12000 : scan (scale,0) 0 12000 = (321867131,2486) := by
  rw [show 12000 = 11500+500 by rfl, scan_append, scan_to_11500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_12500 : scan (scale,0) 0 12500 = (321231348,2583) := by
  rw [show 12500 = 12000+500 by rfl, scan_append, scan_to_12000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_13000 : scan (scale,0) 0 13000 = (320633449,2678) := by
  rw [show 13000 = 12500+500 by rfl, scan_append, scan_to_12500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_13500 : scan (scale,0) 0 13500 = (320126203,2762) := by
  rw [show 13500 = 13000+500 by rfl, scan_append, scan_to_13000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_14000 : scan (scale,0) 0 14000 = (319614562,2850) := by
  rw [show 14000 = 13500+500 by rfl, scan_append, scan_to_13500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_14500 : scan (scale,0) 0 14500 = (319082255,2945) := by
  rw [show 14500 = 14000+500 by rfl, scan_append, scan_to_14000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_15000 : scan (scale,0) 0 15000 = (318579657,3038) := by
  rw [show 15000 = 14500+500 by rfl, scan_append, scan_to_14500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_15500 : scan (scale,0) 0 15500 = (318131411,3124) := by
  rw [show 15500 = 15000+500 by rfl, scan_append, scan_to_15000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_16000 : scan (scale,0) 0 16000 = (317661873,3217) := by
  rw [show 16000 = 15500+500 by rfl, scan_append, scan_to_15500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_16500 : scan (scale,0) 0 16500 = (317212853,3309) := by
  rw [show 16500 = 16000+500 by rfl, scan_append, scan_to_16000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_17000 : scan (scale,0) 0 17000 = (316792508,3398) := by
  rw [show 17000 = 16500+500 by rfl, scan_append, scan_to_16500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_17500 : scan (scale,0) 0 17500 = (316393138,3485) := by
  rw [show 17500 = 17000+500 by rfl, scan_append, scan_to_17000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_18000 : scan (scale,0) 0 18000 = (315979074,3578) := by
  rw [show 18000 = 17500+500 by rfl, scan_append, scan_to_17500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_18500 : scan (scale,0) 0 18500 = (315598526,3666) := by
  rw [show 18500 = 18000+500 by rfl, scan_append, scan_to_18000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_19000 : scan (scale,0) 0 19000 = (315236780,3752) := by
  rw [show 19000 = 18500+500 by rfl, scan_append, scan_to_18500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_19500 : scan (scale,0) 0 19500 = (314839932,3849) := by
  rw [show 19500 = 19000+500 by rfl, scan_append, scan_to_19000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_20000 : scan (scale,0) 0 20000 = (314505456,3933) := by
  rw [show 20000 = 19500+500 by rfl, scan_append, scan_to_19500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_20500 : scan (scale,0) 0 20500 = (314163989,4021) := by
  rw [show 20500 = 20000+500 by rfl, scan_append, scan_to_20000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_21000 : scan (scale,0) 0 21000 = (313842100,4106) := by
  rw [show 21000 = 20500+500 by rfl, scan_append, scan_to_20500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_21500 : scan (scale,0) 0 21500 = (313517208,4194) := by
  rw [show 21500 = 21000+500 by rfl, scan_append, scan_to_21000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_22000 : scan (scale,0) 0 22000 = (313196826,4283) := by
  rw [show 22000 = 21500+500 by rfl, scan_append, scan_to_21500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_22500 : scan (scale,0) 0 22500 = (312912222,4364) := by
  rw [show 22500 = 22000+500 by rfl, scan_append, scan_to_22000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_23000 : scan (scale,0) 0 23000 = (312602592,4454) := by
  rw [show 23000 = 22500+500 by rfl, scan_append, scan_to_22500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_23500 : scan (scale,0) 0 23500 = (312276781,4551) := by
  rw [show 23500 = 23000+500 by rfl, scan_append, scan_to_23000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_24000 : scan (scale,0) 0 24000 = (311981205,4641) := by
  rw [show 24000 = 23500+500 by rfl, scan_append, scan_to_23500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_24500 : scan (scale,0) 0 24500 = (311711386,4725) := by
  rw [show 24500 = 24000+500 by rfl, scan_append, scan_to_24000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_25000 : scan (scale,0) 0 25000 = (311450281,4808) := by
  rw [show 25000 = 24500+500 by rfl, scan_append, scan_to_24500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_25500 : scan (scale,0) 0 25500 = (311191472,4892) := by
  rw [show 25500 = 25000+500 by rfl, scan_append, scan_to_25000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_26000 : scan (scale,0) 0 26000 = (310931744,4978) := by
  rw [show 26000 = 25500+500 by rfl, scan_append, scan_to_25500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_26500 : scan (scale,0) 0 26500 = (310650485,5073) := by
  rw [show 26500 = 26000+500 by rfl, scan_append, scan_to_26000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_27000 : scan (scale,0) 0 27000 = (310412470,5155) := by
  rw [show 27000 = 26500+500 by rfl, scan_append, scan_to_26500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_27500 : scan (scale,0) 0 27500 = (310150576,5247) := by
  rw [show 27500 = 27000+500 by rfl, scan_append, scan_to_27000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_28000 : scan (scale,0) 0 28000 = (309921556,5329) := by
  rw [show 28000 = 27500+500 by rfl, scan_append, scan_to_27500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_28500 : scan (scale,0) 0 28500 = (309677542,5418) := by
  rw [show 28500 = 28000+500 by rfl, scan_append, scan_to_28000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_29000 : scan (scale,0) 0 29000 = (309454311,5501) := by
  rw [show 29000 = 28500+500 by rfl, scan_append, scan_to_28500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_29500 : scan (scale,0) 0 29500 = (309216484,5591) := by
  rw [show 29500 = 29000+500 by rfl, scan_append, scan_to_29000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_30000 : scan (scale,0) 0 30000 = (308998442,5675) := by
  rw [show 30000 = 29500+500 by rfl, scan_append, scan_to_29500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_30500 : scan (scale,0) 0 30500 = (308763614,5767) := by
  rw [show 30500 = 30000+500 by rfl, scan_append, scan_to_30000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_31000 : scan (scale,0) 0 31000 = (308545314,5854) := by
  rw [show 31000 = 30500+500 by rfl, scan_append, scan_to_30500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_31500 : scan (scale,0) 0 31500 = (308333210,5940) := by
  rw [show 31500 = 31000+500 by rfl, scan_append, scan_to_31000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_32000 : scan (scale,0) 0 32000 = (308119626,6028) := by
  rw [show 32000 = 31500+500 by rfl, scan_append, scan_to_31500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_32500 : scan (scale,0) 0 32500 = (307940518,6103) := by
  rw [show 32500 = 32000+500 by rfl, scan_append, scan_to_32000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_33000 : scan (scale,0) 0 33000 = (307726627,6194) := by
  rw [show 33000 = 32500+500 by rfl, scan_append, scan_to_32500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_33500 : scan (scale,0) 0 33500 = (307534636,6277) := by
  rw [show 33500 = 33000+500 by rfl, scan_append, scan_to_33000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_34000 : scan (scale,0) 0 34000 = (307354767,6356) := by
  rw [show 34000 = 33500+500 by rfl, scan_append, scan_to_33500]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_34500 : scan (scale,0) 0 34500 = (307150738,6447) := by
  rw [show 34500 = 34000+500 by rfl, scan_append, scan_to_34000]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem scan_to_35000 : scan (scale,0) 0 35000 = (306965231,6531) := by
  rw [show 35000 = 34500+500 by rfl, scan_append, scan_to_34500]
  rfl

private theorem prime_of_factorial_coprime {p t : ℕ} (hp : 2 ≤ p) (h : p < (t+1)^2)
    (hc : p.Coprime (Nat.factorial t)) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp,?_⟩
  intro m hm hmp hd
  have ht : Nat.sqrt p ≤ t := by
    have := Nat.sqrt_lt.mpr (show p < (t+1)*(t+1) by simpa [pow_two] using h)
    omega
  have hdiv := Nat.dvd_factorial (show 0 < m by omega) (hmp.trans ht)
  have he := Nat.dvd_gcd hd hdiv
  change Nat.gcd p (Nat.factorial t) = 1 at hc
  rw [hc] at he
  exact (show m ≠ 1 by omega) (Nat.dvd_one.mp he)

private theorem selected_prime {i : ℕ} (hi : i < 35000)
    (h : selected (4*i+3) = true) : (4*i+3).Prime := by
  unfold selected at h
  split_ifs at h with h₁ h₂
  · have hh : i ≤ 4 := by omega
    interval_cases i
    · norm_num
    · norm_num
    · norm_num
    · exact (Bool.false_ne_true (show false = true from h)).elim
    · norm_num
  · apply prime_of_factorial_coprime (t := 20) (by omega) (by norm_num; omega)
    rw [Nat.Coprime, show Nat.factorial 20 = 2432902008176640000 by rfl]
    simpa using h
  · apply prime_of_factorial_coprime (t := 375) (by omega) (by norm_num; omega)
    rw [Nat.Coprime, ← smallFactorial_eq]
    simpa using h

private def sievePrimes (b : ℕ) : Finset ℕ :=
  ((range b).filter (fun i => selected (4*i+3))).image (fun i => 4*i+3)

private theorem sievePrimes_spec {b : ℕ} (hb : b ≤ 35000) :
    ∀ p ∈ sievePrimes b, p.Prime ∧ p%4 = 3 := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,hs⟩ := mem_filter.mp hi
  exact ⟨selected_prime ((mem_range.mp hr).trans_le hb) hs, by omega⟩

private theorem scale_upper (r a : ℕ) (ha : 0 < a) :
    r ≤ ((r+a-1)/a)*a := by
  have h := Nat.mod_add_div (r+a-1) a
  have hm := Nat.mod_lt (r+a-1) ha
  rw [Nat.mul_comm a] at h
  omega

private theorem sievePrimes_succ (b : ℕ) :
    sievePrimes (b+1) =
      if selected (4*b+3) then insert (4*b+3) (sievePrimes b) else sievePrimes b := by
  by_cases hb : selected (4*b+3) = true <;>
    simp [sievePrimes, range_add_one, filter_insert, hb, image_insert]

private theorem new_prime (b : ℕ) : 4*b+3 ∉ sievePrimes b := by
  intro h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have := mem_range.mp (mem_filter.mp hi).1
  omega

private theorem scan_correct (b : ℕ) :
    scale * survivors (sievePrimes b) ≤ (scan (scale,0) 0 b).1 * modulus (sievePrimes b) ∧
      (sievePrimes b).card = (scan (scale,0) 0 b).2 := by
  induction b with
  | zero => simp [sievePrimes,modulus,survivors,scan]
  | succ b ih =>
    rw [scan_append (scale,0) 0 b 1, zero_add]
    change _ ≤ (step (scan (scale,0) 0 b) b).1 * _ ∧
      _ = (step (scan (scale,0) 0 b) b).2
    rw [sievePrimes_succ]
    let p := 4*b+3
    let V := sievePrimes b
    let u := (scan (scale,0) 0 b).1
    have hp : 4*b+3 ∉ sievePrimes b := new_prime b
    by_cases h : selected (4*b+3) = true
    · rw [if_pos h]
      have hstep : step (scan (scale,0) 0 b) b =
          ((u*(p^2+1-p)+p^2-1)/(p^2), (scan (scale,0) 0 b).2+1) := by
        unfold step
        rw [if_pos h]
      rw [hstep]
      simp only [modulus, survivors, prod_insert hp, card_insert_of_notMem hp]
      change scale * ((p^2+1-p) * survivors V) ≤
          ((u*(p^2+1-p)+p^2-1)/(p^2)) * (p^2 * modulus V) ∧
        V.card + 1 = (scan (scale,0) 0 b).2 + 1
      refine ⟨?_,congrArg (· + 1) ih.2⟩
      calc
        _ = (scale * survivors V) * (p^2+1-p) := by ring
        _ ≤ (u * modulus V) * (p^2+1-p) := Nat.mul_le_mul_right _ ih.1
        _ = (u*(p^2+1-p)) * modulus V := by ring
        _ ≤ (((u*(p^2+1-p)+p^2-1)/(p^2)) * p^2) * modulus V :=
          Nat.mul_le_mul_right _ (scale_upper _ _ (by dsimp [p]; positivity))
        _ = _ := by ring
    · rw [if_neg h]
      simpa [step,h] using ih

private theorem survivors_real {b a c : ℕ} {δ : ℝ} (hc : scan (scale,0) 0 b = (a,c))
    (hδ : (a : ℝ) ≤ δ * (scale : ℝ)) :
    (survivors (sievePrimes b) : ℝ) ≤ δ * (modulus (sievePrimes b) : ℝ) := by
  have hn := (scan_correct b).1
  rw [hc] at hn
  have hr : (scale : ℝ) * (survivors (sievePrimes b) : ℝ) ≤
    (a : ℝ) * (modulus (sievePrimes b) : ℝ) := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) (modulus (sievePrimes b)))
  have hp : 0 < (scale : ℝ) := by norm_num [scale]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hr,h]

private theorem sieve_modulus_bound {b a c : ℕ} (hc : scan (scale,0) 0 b = (a,c)) :
    modulus (sievePrimes b) ≤ (4*b)^(2*c) := by
  have hn := (scan_correct b).2.trans (congrArg Prod.snd hc)
  calc
    _ ≤ ∏ _p ∈ sievePrimes b, (4*b)^2 := by
      apply Finset.prod_le_prod'
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      have hh := mem_range.mp (mem_filter.mp hi).1
      exact Nat.pow_le_pow_left (by omega) _
    _ = _ := by rw [prod_const,hn,← pow_mul]
open Real

private theorem exp_nat_lower (n : ℕ) : (2.718:ℝ)^n ≤ exp n := by
  calc
    _ ≤ (exp 1)^n := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = _ := by rw [← exp_nat_mul, mul_one]

private theorem loglog_upper {x : ℝ} (hx : 1 < x) {u v : ℝ}
    (hu : x ≤ exp u) (hv : u ≤ exp v) : log (log x) ≤ v := by
  apply (log_le_iff_le_exp (log_pos hx)).mpr
  exact ((log_le_iff_le_exp (by linarith)).mpr hu).trans hv

private theorem loglog_small {x : ℝ} (hx : 3 ≤ x) (hu : x ≤ 400) :
    log (log x) ≤ 2 := by
  apply loglog_upper (by linarith) (u := 6)
  · apply hu.trans
    have := exp_nat_lower 6
    norm_num at this ⊢
    linarith
  · have := exp_nat_lower 2
    norm_num at this ⊢
    linarith

private theorem initial_bound {x : ℝ} (hx : 3 ≤ x) (hu : x ≤ 400) :
    0.28 * sqrt x * sqrt (log (log x)) ≤ A x := by
  have hL : sqrt (log (log x)) ≤ 1.42 :=
    (sqrt_le_left (by norm_num)).mpr ((loglog_small hx hu).trans (by norm_num))
  by_cases h8 : x < 8
  · have hL' : log (log x) ≤ 1 := by
      apply loglog_upper (by linarith) (u := 2.5)
      · have h20 := exp_nat_lower 2
        norm_num at h20
        have h05 : 1.5 ≤ exp 0.5 := by linarith [add_one_le_exp (0.5:ℝ)]
        have hh := mul_le_mul h20 h05 (by norm_num) (exp_pos _).le
        rw [← exp_add] at hh
        norm_num at hh
        linarith
      · linarith [exp_one_gt_d9]
    have hs := (sqrt_le_left (by norm_num : (0:ℝ) ≤ 3)).mpr (by linarith : x ≤ 3^2)
    have ht := sqrt_le_one.mpr hL'
    have h1 : (1:ℝ) ≤ A x := by
      have h := lower_of_finite ({2} : Finset ℕ) (x := x)
        (by intro n hn; simp only [mem_singleton] at hn; subst n
            exact ⟨by norm_num; linarith, initial_even _ (by decide) (by decide)⟩)
      simpa using h
    calc
      _ ≤ (0.28 : ℝ) * 3 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) ht (sqrt_nonneg _) (by norm_num)
      _ ≤ A x := (by norm_num : (0.28 : ℝ) * 3 * 1 ≤ 1).trans h1
  · by_cases h21 : x < 21
    · have h2 : (2:ℝ) ≤ A x := by
        have h := lower_of_finite ({2,8} : Finset ℕ) (x := x)
          (by
            intro n hn
            simp only [mem_insert, mem_singleton] at hn
            rcases hn with rfl | rfl <;>
              exact ⟨by push_cast; linarith [le_of_not_gt h8], initial_even _ (by decide) (by decide)⟩)
        simpa using h
      have hs := (sqrt_le_left (by norm_num : (0:ℝ) ≤ 4.6)).mpr (by linarith : x ≤ 4.6^2)
      calc
        _ ≤ (0.28 : ℝ) * 4.6 * 1.42 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hL (sqrt_nonneg _) (by norm_num)
        _ ≤ A x := (by norm_num : (0.28 : ℝ) * 4.6 * 1.42 ≤ 2).trans h2
    · have hcount : (8:ℝ) ≤ A x := by
        have h := lower_of_finite ({2,8,9,10,11,15,19,21} : Finset ℕ) (x := x)
          (by
            intro n hn
            simp only [mem_insert,mem_singleton] at hn
            rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨by push_cast; linarith [le_of_not_gt h21], initial_even _ (by decide) (by decide)⟩)
        convert h using 1
        have hh : ({2,8,9,10,11,15,19,21} : Finset ℕ).card = 8 := by decide
        rw [hh]
        norm_num
      have hs := (sqrt_le_left (by norm_num : (0:ℝ) ≤ 20)).mpr (by linarith : x ≤ 20^2)
      calc
        _ ≤ (0.28 : ℝ) * 20 * 1.42 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hL (sqrt_nonneg _) (by norm_num)
        _ ≤ A x := (by norm_num : (0.28 : ℝ) * 20 * 1.42 ≤ 8).trans hcount

private theorem sieve_size {b a c : ℕ} (h : scan (scale,0) 0 b = (a,c))
    {x v l : ℝ} (hx : 1 < x) (hle : l ≤ log (log x))
    (hv : ((4*b : ℕ) : ℝ) ≤ exp v) (hexp : 2*(10+v*((2*c : ℕ) : ℝ)) ≤ exp l) :
    10000 * (modulus (sievePrimes b) : ℝ) ≤ sqrt x := by
  have hx0 : 0 < x := by linarith
  have hm : (modulus (sievePrimes b) : ℝ) ≤ (((4*b : ℕ) : ℝ))^(2*c) := by
    exact_mod_cast sieve_modulus_bound h
  have hm' : (modulus (sievePrimes b) : ℝ) ≤ exp (v*((2*c : ℕ) : ℝ)) := by
    apply hm.trans
    rw [mul_comm v,exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hv _
  have h10 : (10000:ℝ) ≤ exp 10 := by
    have := exp_nat_lower 10
    norm_num at this ⊢
    linarith
  have hl : exp l ≤ log x := by
    have hh := exp_le_exp.mpr hle
    rwa [exp_log (log_pos hx)] at hh
  calc
    _ ≤ exp 10 * exp (v*((2*c : ℕ) : ℝ)) := by gcongr
    _ = exp (10+v*((2*c : ℕ) : ℝ)) := (exp_add _ _).symm
    _ ≤ sqrt x := by
      apply le_sqrt_of_sq_le
      rw [← exp_nat_mul]
      norm_num
      exact (le_log_iff_exp_le hx0).mp (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hexp.trans hl)

private theorem compare_weight {x L c : ℝ} (hl : log (log x) ≤ L)
    (hc : 0 ≤ c) (hL : (0.28:ℝ)^2*L ≤ c^2) :
    0.28 * sqrt x * sqrt (log (log x)) ≤ c * sqrt x := by
  have h : (0.28:ℝ) * sqrt (log (log x)) ≤ c := by
    rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 0.28)]
    apply (sqrt_le_left (by positivity)).mpr
    apply hl.trans
    have he : (0.28 : ℝ)^2 * (c / 0.28)^2 = c^2 := by ring
    apply le_of_mul_le_mul_left _ (by norm_num : 0 < (0.28 : ℝ)^2)
    rwa [he]
  calc
    _ = (0.28 * sqrt (log (log x))) * sqrt x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sqrt_nonneg _)

private theorem middle_bound {x : ℝ} (hx : 3 ≤ x) (hc : log (log x) ≤ 16.2) :
    0.28 * sqrt x * sqrt (log (log x)) ≤ A x := by
  by_cases hs : x < 400
  · exact initial_bound hx hs.le
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 < x := by linarith
  by_cases hsmall : x < 400000
  · have hlog : log (log x) ≤ 3 := by
      apply loglog_upper hx1 (u := 16)
      · have := exp_nat_lower 16
        norm_num at this ⊢
        linarith
      · have := exp_nat_lower 3
        norm_num at this ⊢
        linarith
    exact (compare_weight hlog (by norm_num : (0:ℝ) ≤ 0.5) (by norm_num)).trans
      (fourth_bounds (le_of_not_gt hs)).1
  by_cases h8 : log (log x) ≤ 8
  · exact (compare_weight h8 (by norm_num : (0:ℝ) ≤ 0.8) (by norm_num)).trans
      ((fourth_bounds (le_of_not_gt hs)).2 (le_of_not_gt hsmall))
  by_cases h12 : log (log x) ≤ 12
  · have hd := survivors_real scan_to_300 (δ := 0.398) (by norm_num [scale])
    have hm := sieve_size scan_to_300 hx1 (le_of_not_ge h8) (v := 7.2)
      (by
        have h7 := exp_nat_lower 7
        norm_num at h7
        have h02 : 1.2 ≤ exp 0.2 := by linarith [add_one_le_exp (0.2:ℝ)]
        have h := mul_le_mul h7 h02 (by norm_num) (exp_pos _).le
        rw [← exp_add] at h
        norm_num at h ⊢
        linarith)
      (by have := exp_nat_lower 8; norm_num at this ⊢; linarith)
    apply le_trans (compare_weight h12 (c := (1-0.398)*1.63) (by norm_num) (by norm_num))
    exact sieve_windows (sievePrimes_spec (by decide)) hd (by norm_num) hx0 hm
  by_cases h15 : log (log x) ≤ 15
  · have hd := survivors_real scan_to_10000 (δ := 0.325) (by norm_num [scale])
    have hm := sieve_size scan_to_10000 hx1 (le_of_not_ge h12) (v := 11)
      (by have := exp_nat_lower 11; norm_num at this ⊢; linarith)
      (by have := exp_nat_lower 12; norm_num at this ⊢; linarith)
    apply le_trans (compare_weight h15 (c := (1-0.325)*1.63) (by norm_num) (by norm_num))
    exact sieve_windows (sievePrimes_spec (by decide)) hd (by norm_num) hx0 hm
  · have hd := survivors_real scan_to_35000 (δ := 0.307) (by norm_num [scale])
    have hm := sieve_size scan_to_35000 hx1 (le_of_not_ge h15) (v := 12)
      (by have := exp_nat_lower 12; norm_num at this ⊢; linarith)
      (by have := exp_nat_lower 15; norm_num at this ⊢; linarith)
    apply le_trans (compare_weight hc (c := (1-0.307)*1.63) (by norm_num) (by norm_num))
    exact sieve_windows (sievePrimes_spec (by decide)) hd (by norm_num) hx0 hm

end

end PartitionParityMiddle

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_R1_H1_R1.H1 := by
  intro x hx hcut
  exact PartitionParityMiddle.middle_bound hx hcut
