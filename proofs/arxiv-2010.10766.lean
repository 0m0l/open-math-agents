import OMAStatements.S_arxiv_2010_10766

open OMA.S_arxiv_2010_10766
open Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_10766.main := by
  intro k hk
  have hk0 : 0 < k := by linarith
  let c := cosh (2 * k)
  let s := sinh (2 * k)
  have hc : 0 < c := cosh_pos _
  have hs : 0 < s := sinh_pos_iff.mpr (by positivity)
  have hx : k ≤ sinh k := self_le_sinh_iff.mpr hk0.le
  have hcx : 2 * k ^ 2 + 1 ≤ c := by
    dsimp [c]
    rw [cosh_two_mul, cosh_sq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ sinh k + k by linarith)]
  have hc8 : 8 ≤ c := by
    nlinarith only [hcx, mul_nonneg (show 0 ≤ k - 2 by linarith)
      (show 0 ≤ k + 2 by linarith)]
  have hcs : c - s ≤ 1 := by
    dsimp [c, s]
    rw [cosh_sub_sinh, ← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have hA := mul_nonneg (show 0 ≤ 8 * s - 7 * c by linarith) (show 0 ≤ k * c ^ 3 by positivity)
  have hB := mul_nonneg (show 0 ≤ k - 2 by linarith) (show 0 ≤ c ^ 4 by positivity)
  have hC := mul_nonneg (show 0 ≤ c - 8 by linarith) (show 0 ≤ c ^ 3 by positivity)
  have hD := mul_nonneg (show 0 ≤ c - 2 * k ^ 2 by linarith) (show 0 ≤ c ^ 2 by positivity)
  have hE := mul_nonneg (show 0 ≤ c - 1 by linarith) hc.le
  have hF : 0 < sinh (4 * k) := sinh_pos_iff.mpr (by positivity)
  have hG : 0 ≤ 24 * k * s := by positivity
  have hH : 0 ≤ 2 * k * sinh (4 * k) := by positivity
  unfold ind1
  change 0 < 8 * c + 24 * k * s + 2 * k * sinh (4 * k) + 19 * c ^ 2 -
    8 * c ^ 3 - 10 * c ^ 4 - 8 * k ^ 2 * c ^ 2 - 28 * k ^ 2 +
    8 * k * c ^ 3 * s - 9
  nlinarith only [hA, hB, hC, hD, hE, hG, hH, hcx, hc8, show 0 ≤ c ^ 4 by positivity]
