import OMAStatements.S_oeis_a125790
import Mathlib

/-! Direct finite differences of the shifted rows replace rational polynomial
antidifferentiation. OpenAI Codex formalized this argument for @follperson.
Mikhail Kurkov proposed the generating function. The coefficient extraction and generating-function assembly
are reused from @xor2k's original proof (PR #40708); the statement is PR #40697. -/
namespace OMA.P_oeis_a125790
open Finset OMA.S_oeis_a125790

/-- Sampling every other value preserves any finite-difference degree bound. -/
lemma difference_double (n : ℕ) (f : ℕ → ℤ) (a : ℕ)
    (h : (fwdDiff 1)^[n] f = 0) :
    (fwdDiff 1)^[n] (fun k => f (2*k+a)) = 0 := by
  induction n generalizing f a with
  | zero =>
    change f = 0 at h
    ext k
    exact congrFun h (2*k+a)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    have step : fwdDiff 1 (fun k => f (2*k+a)) =
        (fun k => fwdDiff 1 f (2*k+a)) + (fun k => fwdDiff 1 f (2*k+(a+1))) := by
      ext k
      simp only [fwdDiff,Pi.add_apply]
      rw [show 2*(k+1)+a = (2*k+(a+1))+1 by omega,
        show (2*k+a)+1 = 2*k+(a+1) by omega]
      abel
    rw [step,fwdDiff_iter_add,ih _ a h,ih _ (a+1) h]
    simp

/-- The extra zero at the start makes the recurrence valid even at k=0. -/
def F : ℕ → ℕ → ℤ
  | 0, _ => 1
  | _+1, 0 => 0
  | n+1, k+1 => T (n+1) k

lemma F_succ (n k : ℕ) : F n (k+1) = (T n k : ℤ) := by cases n <;> simp [F,T]

lemma difference_F (n : ℕ) : fwdDiff 1 (F (n+1)) = fun k => F n (2*k+1) := by
  ext k
  cases k with
  | zero => cases n <;> simp [fwdDiff,F,T]
  | succ k => simp [fwdDiff,F_succ,T]

lemma differences_zero (n : ℕ) : (fwdDiff 1)^[n+1] (F n) = 0 := by
  induction n with
  | zero => ext k; simp [fwdDiff,F]
  | succ n ih =>
    rw [Function.iterate_succ_apply,difference_F]
    exact difference_double (n+1) (F n) 1 ih

/-- Coefficients of (1 - X)^m. -/
lemma coeff_one_sub_pow (m j : ℕ) :
    PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries ℤ) ^ m) = (-1) ^ j * (m.choose j : ℤ) := by
  induction m generalizing j with
  | zero => cases j <;> simp [PowerSeries.coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub]
    cases j with
    | zero => simp [ih]
    | succ j =>
      rw [PowerSeries.coeff_succ_mul_X, ih, ih, Nat.choose_succ_succ]
      push_cast
      ring

/-- Coefficients of a series times (1 - X)^m. -/
lemma coeff_mk_mul (f : ℕ → ℤ) (m i : ℕ) :
    PowerSeries.coeff i (PowerSeries.mk f * (1 - PowerSeries.X) ^ m) =
      ∑ j ∈ range (i + 1), (m.choose j : ℤ) * f (i - j) * (-1) ^ j := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_one_sub_pow, PowerSeries.coeff_mk]
  ring

/-- From index n onward the numerator coefficients vanish. -/
lemma alt_sum_zero (n i : ℕ) (hn : 0 < n) (hi : n ≤ i) :
    ∑ j ∈ range (i+1), ((n+1).choose j : ℤ) * (T n (i-j) : ℤ) * (-1)^j = 0 := by
  have hz := congrFun (differences_zero n) (i-n)
  rw [fwdDiff_iter_eq_sum_shift,←sum_range_reflect] at hz
  simp only [Pi.zero_apply] at hz
  have key : ∑ j ∈ range (n+2), ((n+1).choose j : ℤ) * F n (i+1-j) * (-1)^j = 0 := by
    rw [←hz]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n+1 := by have := mem_range.mp hj; omega
    rw [show n+1+1-1-j = n+1-j by omega,Nat.sub_sub_self hj',Nat.choose_symm hj']
    have ix : i-n+(n+1-j) • (1:ℕ) = i+1-j := by simp only [nsmul_eq_mul,Nat.cast_id,mul_one]; omega
    rw [ix]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rcases hi.eq_or_lt with h | h
  · subst i
    rw [sum_range_succ] at key
    have f0 : F n 0 = 0 := by cases n <;> simp_all [F]
    simp only [Nat.sub_self,f0,mul_zero,zero_mul,add_zero] at key
    rw [←key]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by have := mem_range.mp hj; omega
    rw [show n+1-j = (n-j)+1 by omega,F_succ]
  · have hs : (∑ j ∈ range (i+1), ((n+1).choose j : ℤ) * (T n (i-j) : ℤ) * (-1)^j) =
        ∑ j ∈ range (n+2), ((n+1).choose j : ℤ) * (T n (i-j) : ℤ) * (-1)^j := by
      symm
      apply sum_subset (range_subset_range.mpr (by omega))
      intro j _ hj
      have : n+1 < j := by simp only [mem_range,not_lt] at hj; omega
      simp [Nat.choose_eq_zero_of_lt this]
    rw [hs,←key]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ i := by have := mem_range.mp hj; omega
    rw [show i+1-j = (i-j)+1 by omega,F_succ]

end OMA.P_oeis_a125790

theorem OMA.solution : type_of% @OMA.S_oeis_a125790.main := by
  intro n hn
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℤ, s = fun i' => ∑ j ∈ Finset.range (i' + 1),
      ((n + 1).choose j : ℤ) * (OMA.S_oeis_a125790.T n (i' - j) : ℤ) * (-1) ^ j := ⟨_, rfl⟩
  have hR : ∀ i' : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ i' *
      ∑ j ∈ Finset.range (i' + 1),
        ((n + 1).choose j : PowerSeries ℤ) * (OMA.S_oeis_a125790.T n (i' - j) : PowerSeries ℤ)
          * (-1) ^ j =
      PowerSeries.C (s i') * PowerSeries.X ^ i' := by
    intro i'
    rw [mul_comm, hs]
    congr 1
    simp [map_sum]
  ext i
  rw [OMA.P_oeis_a125790.coeff_mk_mul]
  simp only [hR, map_sum, PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range n) i]
  by_cases h : i < n
  · simp [h, hs]
  · simp only [Finset.mem_range, h, if_false]
    exact OMA.P_oeis_a125790.alt_sum_zero n i hn (by omega)

