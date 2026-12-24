import OMAStatements.S_arxiv_1904_12523
import Mathlib

-- ID: arxiv-1904.12523
-- UTC: 2026-12-22T14:47:02Z
-- SHA: 35d2f617f2c6c6a9601e2a680c9cf45875048a71
-- Model: GPT-6

open OMA.S_arxiv_1904_12523

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_12523.main := by
  intro u k hk hs
  have pos (m : ℤ) (hm : 0 ≤ m) : (m.natAbs : ℂ) = (m : ℂ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm]
  have neg (m : ℤ) (hm : m ≤ 0) : (m.natAbs : ℂ) = -(m : ℂ) := by
    rw [← Int.cast_neg, ← pos (-m) (by omega), Int.natAbs_neg]
  let e := Equiv.subLeft k
  have he : Summable (fun n => term u k (e n)) := e.summable_iff.mpr hs
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  calc
    _ = (∑' n, (term u k n + term u k (e n))) := by
      rw [hs.tsum_add he, e.tsum_eq, two_mul]
    _ = ∑ n ∈ Finset.Ioo 0 k, (term u k n + term u k (e n)) := by
      apply tsum_eq_sum
      intro n hn
      simp only [Finset.mem_Ioo] at hn
      simp only [term, e, Equiv.subLeft_apply, sub_sub_cancel]
      by_cases h : n ≤ 0
      · rw [neg n h, pos (k - n) (by omega)]
        ring
      · rw [pos n (by omega), neg (k - n) (by omega)]
        ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.mem_Ioo] at hn
      simp only [term, e, Equiv.subLeft_apply, sub_sub_cancel]
      rw [pos n (by omega), pos (k - n) (by omega)]
      ring
