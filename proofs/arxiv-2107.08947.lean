import OMAStatements.S_arxiv_2107_08947
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08947.main := by
  intro K _ _ _ p q a x hqp haq _ hx hroot
  set N := p - q with hN
  set b : ℕ → K := fun i => a (q + i) / a q with hb
  have hb0 : b 0 = 1 := by simp [hb, haq]
  have hroot' : ∑ i ∈ range (N + 1), b i * x ^ i = 0 := by
    have hxq : a q * x ^ q ≠ 0 := mul_ne_zero haq (pow_ne_zero _ hx)
    have : ∑ i ∈ range (N + 1), b i * x ^ i = (a q * x ^ q)⁻¹ *
        ∑ i ∈ range (N + 1), a (q + i) * x ^ (q + i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hb]
      field_simp
      ring
    rw [this, hroot, mul_zero]
  rw [Finset.sum_range_succ', hb0, pow_zero, one_mul] at hroot'
  set T := ∑ i ∈ range (N + 1), b i ^ 2 with hT
  have hT1 : 1 + ∑ i ∈ range N, b (i + 1) ^ 2 = T := by
    rw [hT, Finset.sum_range_succ', hb0]; ring
  have hTge : 1 ≤ T := by
    rw [← hT1]; have := Finset.sum_nonneg (fun i (_ : i ∈ range N) => sq_nonneg (b (i + 1)))
    linarith
  have hp : (N : K) ≤ p := by exact_mod_cast Nat.sub_le p q
  have hS : 0 < (p + 1 : K) * T := by positivity
  by_contra hcon
  push Not at hcon
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hS1 : 1 ≤ (p + 1 : K) * T := by nlinarith
  have hx1 : |x| ≤ 1 := hcon.trans (inv_le_one_of_one_le₀ hS1)
  have habs : ∑ i ∈ range N, |b (i + 1)| ≤ N + (T - 1) := by
    have h1 : ∀ i ∈ range N, |b (i + 1)| ≤ 1 + b (i + 1) ^ 2 := by
      intro i _
      nlinarith [sq_abs (b (i + 1)), abs_nonneg (b (i + 1)), sq_nonneg (|b (i + 1)| - 1)]
    calc ∑ i ∈ range N, |b (i + 1)| ≤ ∑ i ∈ range N, (1 + b (i + 1) ^ 2) := Finset.sum_le_sum h1
      _ = N + (T - 1) := by rw [Finset.sum_add_distrib, ← hT1]; simp
  have hbound : |∑ i ∈ range N, b (i + 1) * x ^ (i + 1)| ≤ |x| * ∑ i ∈ range N, |b (i + 1)| := by
    calc |∑ i ∈ range N, b (i + 1) * x ^ (i + 1)| ≤ ∑ i ∈ range N, |b (i + 1) * x ^ (i + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range N, |x| * |b (i + 1)| := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_pow, mul_comm]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          calc |x| ^ (i + 1) = |x| * |x| ^ i := by ring
            _ ≤ |x| * 1 := by
                apply mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx1) (abs_nonneg x)
            _ = |x| := mul_one _
      _ = |x| * ∑ i ∈ range N, |b (i + 1)| := by rw [Finset.mul_sum]
  have hsum : ∑ i ∈ range N, b (i + 1) * x ^ (i + 1) = -1 := by linarith
  rw [hsum, abs_neg, abs_one] at hbound
  have hlt : (N : K) + (T - 1) < (p + 1) * T := by nlinarith
  have := mul_le_mul_of_nonneg_left habs (abs_nonneg x)
  have h2 : |x| * (N + (T - 1)) < |x| * ((p + 1) * T) := mul_lt_mul_of_pos_left hlt hxpos
  have h3 : |x| * ((p + 1) * T) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hcon hS.le
    rwa [inv_mul_cancel₀ hS.ne'] at this
  linarith
