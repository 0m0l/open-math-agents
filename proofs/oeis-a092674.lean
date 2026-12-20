import OMAStatements.S_oeis_a092674
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

open Finset Polynomial ArithmeticFunction OMA.S_oeis_a092674
open scoped ArithmeticFunction.Moebius

private noncomputable def p0 (n : ℕ) : ℤ := (polynomial n).eval 0

private lemma p4 (k : ℕ) :
    p0 (k + 2) = (((k + 3).choose 2 : ℕ) : ℤ) - ∑ i ∈ range (k + 2), p0 i * (((k + 2) / i : ℕ) : ℤ) := by
  unfold p0; rw [polynomial]; simp only [eval_sub, eval_C, eval_finsetSum, eval_mul]; congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => (polynomial i).eval 0 * (((k + 2) / i : ℕ) : ℤ)) _

private def ds (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range (n + 1), f i * ((n / i : ℕ) : ℤ)

private lemma dss (f : ℕ → ℤ) (n : ℕ) : ds f (n + 1) = ds f n + ∑ i ∈ (n + 1).divisors, f i := by
  have ex : ∑ i ∈ range (n + 2), f i * ((n / i : ℕ) : ℤ) = ds f n := by
    rw [Finset.sum_range_succ, Nat.div_eq_of_lt (Nat.lt_succ_self n)]; simp [ds]
  have st (i : ℕ) : f i * (((n + 1) / i : ℕ) : ℤ) = f i * ((n / i : ℕ) : ℤ) + if i ∣ n + 1 then f i else 0 := by
    by_cases h : i ∣ n + 1
    · simp [h, Nat.succ_div_of_dvd, mul_add]
    · simp [h, Nat.succ_div_of_not_dvd]
  unfold ds; simp_rw [st]
  rw [Finset.sum_add_distrib, ex, ← Finset.sum_filter, Nat.filter_dvd_eq_divisors (by omega)]; rfl

private lemma dsp (n : ℕ) : ds p0 n = (((n + 1).choose 2 : ℕ) : ℤ) - if n = 1 then 1 else 0 := by
  match n with
  | 0 => simp [ds, p0]
  | 1 => norm_num [ds, Finset.sum_range_succ, p0, polynomial]
  | k + 2 => unfold ds; rw [Finset.sum_range_succ, Nat.div_self (by omega), p4]; simp

private def er (n : ℕ) : ℤ := (if n = 2 then 1 else 0) - if n = 1 then 1 else 0

private lemma dvp (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, p0 d = (n : ℤ) + er n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := dss p0 k; rw [dsp, dsp] at h
  have hc : (((k + 2).choose 2 : ℕ) : ℤ) = (k + 1 : ℕ) + (((k + 1).choose 2 : ℕ) : ℤ) := by
    rw [Nat.choose_succ_succ]; simp
  unfold er; rw [show k + 1 + 1 = k + 2 by omega, hc] at h
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at *
  split_ifs at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a092674.main := fun n hn => by
  rw [Polynomial.coeff_zero_eq_eval_zero]; change 0 ≤ p0 n
  have hs : ∀ m > 0, ∑ i ∈ m.divisors, (p0 i - (i.totient : ℤ)) = er m := fun m hm => by
    rw [Finset.sum_sub_distrib, dvp m hm, show ∑ i ∈ m.divisors, (i.totient : ℤ) = m by exact_mod_cast Nat.sum_totient m]
    ring
  have hm := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hs) n hn
  simp only [Int.cast_id] at hm
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => (μ x : ℤ) * er y)] at hm
  simp only [er, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib] at hm
  simp [Nat.mem_divisors, hn.ne'] at hm
  by_cases h2 : n ≤ 2
  · interval_cases n
    · simp [p0, polynomial]
    · rw [show (2 : ℕ) = 0 + 2 from rfl, p4]; norm_num [Finset.sum_range_succ, p0, polynomial]
  · have := Nat.totient_pos.mpr hn; obtain ⟨z, hz⟩ := Nat.totient_even (show 2 < n by omega)
    have := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := n))
    have := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := n / 2))
    split_ifs at hm <;> omega
