import OMAStatements.S_arxiv_1904_12523

open OMA.S_arxiv_1904_12523

namespace OMA.P_arxiv_1904_12523

lemma cast_abs_nonneg (n : ℤ) (h : 0 ≤ n) : (n.natAbs : ℂ) = (n : ℂ) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]

lemma cast_abs_nonpos (n : ℤ) (h : n ≤ 0) : (n.natAbs : ℂ) = -(n : ℂ) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h, Int.cast_neg]

end OMA.P_arxiv_1904_12523

open OMA.P_arxiv_1904_12523

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_12523.main := by
  intro u k hk hs
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => k - n
      invFun := fun n => k - n
      left_inv := fun n => sub_sub_cancel k n
      right_inv := fun n => sub_sub_cancel k n }
  let f := term u k
  let g := f ∘ e
  have hg : Summable g := e.summable_iff.mpr hs
  have htotal : (∑' n, (f n + g n)) = (∑' n, f n) + ∑' n, f n := by
    rw [hs.tsum_add hg]
    exact congrArg ((∑' n, f n) + ·) (e.tsum_eq f)
  have hpoint (n : ℤ) :
      f n + g n = (n.natAbs : ℂ) * ((k - n : ℤ) : ℂ) * u (k - n) * u n +
        ((k - n).natAbs : ℂ) * (n : ℂ) * u n * u (k - n) := by
    change term u k n + term u k (k - n) = _
    simp only [term, sub_sub_cancel]
  have hoff (n : ℤ) (hn : n ∉ Finset.Ioo 0 k) : f n + g n = 0 := by
    rw [Finset.mem_Ioo] at hn
    rw [hpoint]
    by_cases hn0 : n ≤ 0
    · rw [cast_abs_nonpos _ hn0, cast_abs_nonneg _ (by omega)]
      ring
    · rw [cast_abs_nonneg _ (by omega), cast_abs_nonpos _ (by omega)]
      ring
  have hin (n : ℤ) (hn : n ∈ Finset.Ioo 0 k) :
      f n + g n = 2 * ((n : ℂ) * ((k - n : ℤ) : ℂ) * u n * u (k - n)) := by
    rw [Finset.mem_Ioo] at hn
    rw [hpoint, cast_abs_nonneg _ (by omega), cast_abs_nonneg _ (by omega)]
    ring
  have hsum : (∑' n, (f n + g n)) =
      2 * ∑ n ∈ Finset.Ioo 0 k, (n : ℂ) * ((k - n : ℤ) : ℂ) * u n * u (k - n) := by
    rw [tsum_eq_sum hoff, Finset.mul_sum]
    exact Finset.sum_congr rfl hin
  change (∑' n, f n) = _
  rw [htotal] at hsum
  linear_combination hsum / 2
