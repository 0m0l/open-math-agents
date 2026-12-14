import OMAReductions.R_oeis_a393331_R1
import Mathlib

/-!
# oeis-a393331.R1.H1: the digit proportions of 2^k are never exactly uniform

If `dist k = 0`, every digit 0..9 occurs in `2^k` exactly `L/10` times, where `L` is the
number of digits. Then the digit sum is `45 * (L/10)`, a multiple of 9, so `9 ∣ 2^k` by the
casting-out-nines congruence `Nat.modEq_nine_digits_sum`, which is impossible.
-/

open OMA.S_oeis_a393331

/-- For a list of decimal digits, the sum equals the count-weighted sum over the ten digits. -/
lemma sum_eq_count_sum (l : List ℕ) (hl : ∀ x ∈ l, x < 10) :
    l.sum = ∑ d ∈ Finset.range 10, d * l.count d := by
  rw [Finset.sum_list_count]
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl (fun d _ => Nat.mul_comm d (l.count d))]
  apply Finset.sum_subset
  · intro x hx
    exact Finset.mem_range.mpr (hl x (List.mem_toFinset.mp hx))
  · intro x _ hx
    rw [List.count_eq_zero_of_not_mem (fun h => hx (List.mem_toFinset.mpr h))]
    simp

theorem OMA.solution : OMA.R_oeis_a393331_R1.H1 := by
  intro k hk
  set l := Nat.digits 10 (2 ^ k) with hldef
  have hS : ∑ d ∈ Finset.range 10, (proportion k d - 1 / 10) ^ 2 = 0 := by
    have h0 : Real.sqrt (∑ d ∈ Finset.range 10, (proportion k d - 1 / 10) ^ 2) = 0 := hk
    have hnn : 0 ≤ ∑ d ∈ Finset.range 10, (proportion k d - 1 / 10) ^ 2 :=
      Finset.sum_nonneg (fun d _ => sq_nonneg _)
    have := (Real.sqrt_eq_zero hnn).mp h0
    exact this
  have hterm : ∀ d ∈ Finset.range 10, (proportion k d - 1 / 10) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => sq_nonneg _)).mp hS
  have hLpos : 0 < l.length := by
    rw [hldef, Nat.length_digits 10 (2 ^ k) (by norm_num) (by positivity)]
    omega
  have hcount : ∀ d < 10, 10 * l.count d = l.length := by
    intro d hd
    have h := hterm d (Finset.mem_range.mpr hd)
    have h1 : proportion k d = 1 / 10 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
    unfold proportion at h1
    rw [← hldef] at h1
    have hL : (l.length : ℝ) ≠ 0 := by exact_mod_cast hLpos.ne'
    rw [div_eq_iff hL] at h1
    have : ((10 * l.count d : ℕ) : ℝ) = (l.length : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hsum : l.sum = ∑ d ∈ Finset.range 10, d * l.count d :=
    sum_eq_count_sum l (fun x hx => Nat.digits_lt_base (by norm_num) hx)
  have h10 : 10 * l.sum = 45 * l.length := by
    rw [hsum, Finset.mul_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have := hcount 0 (by norm_num)
    have := hcount 1 (by norm_num)
    have := hcount 2 (by norm_num)
    have := hcount 3 (by norm_num)
    have := hcount 4 (by norm_num)
    have := hcount 5 (by norm_num)
    have := hcount 6 (by norm_num)
    have := hcount 7 (by norm_num)
    have := hcount 8 (by norm_num)
    have := hcount 9 (by norm_num)
    nlinarith
  have h0 := hcount 0 (by norm_num)
  have h9 : 9 ∣ l.sum := by omega
  have hmod : 2 ^ k ≡ l.sum [MOD 9] := Nat.modEq_nine_digits_sum (2 ^ k)
  have h92 : 9 ∣ 2 ^ k := (Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr h9)))
  have h32 : 3 ∣ 2 ^ k := (by norm_num : (3:ℕ) ∣ 9).trans h92
  have := (Nat.prime_three.dvd_of_dvd_pow h32)
  omega
