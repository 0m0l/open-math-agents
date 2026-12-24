import OMAStatements.S_arxiv_2106_06668
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2106_06668

private lemma no_common_point {j k : ℤ} (hjk : j ≠ k)
    {x y u v a b : ℝ} (hu : 0 ≤ u) (hyv : (y - v) ^ 2 = 4 / 3)
    (hab : a - b = 4 * ((k : ℝ) - (j : ℝ)) * v)
    (hj : ((x + 2 * (j : ℝ)) ^ 2 + y ^ 2 + u) ^ 2 + a ^ 2 = 16 / 9)
    (hk : ((x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + u) ^ 2 + b ^ 2 = 16 / 9) :
    False := by
  have hd : 1 ≤ ((k : ℝ) - (j : ℝ)) ^ 2 := by
    apply (one_le_sq_iff_one_le_abs _).2
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hjk.symm)
  let A := (x + 2 * (j : ℝ)) ^ 2 + y ^ 2 + u
  let B := (x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + u
  change A ^ 2 + a ^ 2 = 16 / 9 at hj
  change B ^ 2 + b ^ 2 = 16 / 9 at hk
  have hmean : 1 + y ^ 2 ≤ (A + B) / 2 := by
    dsimp [A, B]
    nlinarith only [hu, hd, sq_nonneg (x + (j : ℝ) + (k : ℝ))]
  have hhorizontal : 1 + 2 * y ^ 2 ≤ (A ^ 2 + B ^ 2) / 2 := by
    nlinarith only [hmean, sq_nonneg (A - B), sq_nonneg ((A + B) / 2 - 1)]
  have hvertical : 4 * v ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
    have habSq := congrArg (fun r : ℝ => r ^ 2) hab
    nlinarith only [habSq, sq_nonneg (a + b), mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg v)]
  -- The two lower bounds sum to at least 1 + (y - v) ^ 2.
  nlinarith only [hj, hk, hhorizontal, hvertical, hyv, sq_nonneg (y + v), sq_nonneg v]

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06668.main := by
  have hshift : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ hj hk
    obtain ⟨hu, hj⟩ := hj
    obtain ⟨_, hk⟩ := hk
    refine no_common_point hjk hu (v := y + 2 / Real.sqrt 3) ?_ ?_ hj hk
    · convert hshift using 1
      ring
    · ring
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ hj hk
    obtain ⟨hu, hj⟩ := hj
    obtain ⟨_, hk⟩ := hk
    refine no_common_point hjk hu (v := y) ?_ ?_ hj hk
    · convert hshift using 1
      ring
    · ring
