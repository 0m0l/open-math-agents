import OMAReductions.R_oeis_a386885_R1_H3_R1

/-!
Credit: @kimihiro64
Refines the residue-class reduction of @EtienneLefranc for OEIS A386885.
The explicit affine certificates descend for both signs of the parameter.
-/

namespace OMA.R_oeis_a386885_R1_H3_R1_H2_R1

open OMA.S_oeis_a386885 (step)

private def run : ℕ → ℤ → ℤ → Option (ℤ × ℤ)
  | 0, a, b => some (a, b)
  | k + 1, a, b =>
      if a % 2 ≠ 0 then none
      else if b % 2 = 0 then run k (-(a / 2)) (-(b / 2))
      else run k (3 * a) (3 * b + 1)

private theorem affine_parity (a b t : ℤ) (ha : a % 2 = 0) :
    (a * t + b) % 2 = b % 2 := by
  have h : a = 2 * (a / 2) := by omega
  calc
    (a * t + b) % 2 = (2 * ((a / 2) * t) + b) % 2 := by
      congr 1
      calc
        a * t + b = (2 * (a / 2)) * t + b := congrArg (fun w : ℤ => w * t + b) h
        _ = _ := by ring
    _ = b % 2 := by omega

private theorem affine_even (a b t : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    step (a * t + b) = (-(a / 2)) * t + (-(b / 2)) := by
  have hp := affine_parity a b t ha
  have h : a = 2 * (a / 2) := by omega
  have hsum : a * t + b = 2 * ((a / 2) * t) + b := by
    calc
      a * t + b = (2 * (a / 2)) * t + b := congrArg (fun w : ℤ => w * t + b) h
      _ = _ := by ring
  have hd : (a * t + b) / 2 = (a / 2) * t + b / 2 := by rw [hsum]; omega
  unfold step
  rw [if_pos (hp.trans hb), hd]
  ring

private theorem affine_odd (a b t : ℤ) (ha : a % 2 = 0) (hb : b % 2 ≠ 0) :
    step (a * t + b) = (3 * a) * t + (3 * b + 1) := by
  unfold step
  rw [if_neg (by rw [affine_parity a b t ha]; exact hb)]
  ring

private theorem run_sound (k : ℕ) (a b c d t : ℤ)
    (h : run k a b = some (c, d)) :
    (step^[k]) (a * t + b) = c * t + d := by
  induction k generalizing a b with
  | zero =>
      change some (a, b) = some (c, d) at h
      cases h
      rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      by_cases ha : a % 2 = 0
      · by_cases hb : b % 2 = 0
        · rw [affine_even a b t ha hb]
          exact ih _ _ (by simpa [run, ha, hb] using h)
        · rw [affine_odd a b t ha hb]
          exact ih _ _ (by simpa [run, ha, hb] using h)
      · simp [run, ha] at h

private theorem endpoint_descent (m r a b t : ℤ)
    (hma : -m ≤ a) (ham : a ≤ m) (hbl : -r < b) (hbr : b < r)
    (hal : -(m - r) < b - a) (har : b - a < m - r) :
    (a * t + b).natAbs < (m * t + r).natAbs := by
  by_cases ht : 0 ≤ t
  · have l : -(m * t + r) < a * t + b := by
      nlinarith only [mul_nonneg (show 0 ≤ m + a by omega) ht, hbl]
    have u : a * t + b < m * t + r := by
      nlinarith only [mul_nonneg (show 0 ≤ m - a by omega) ht, hbr]
    omega
  · have ht' : 0 ≤ -1 - t := by omega
    have l : m * t + r < a * t + b := by
      nlinarith only [mul_nonneg (show 0 ≤ m - a by omega) ht', hal]
    have u : a * t + b < -(m * t + r) := by
      nlinarith only [mul_nonneg (show 0 ≤ m + a by omega) ht', har]
    omega

private theorem checked (x r : ℤ) (k : ℕ) (a b : ℤ) (hr : x % 65536 = r)
    (hc : run k 65536 r = some (a, b))
    (ha : -65536 ≤ a) (ha' : a ≤ 65536) (hb : -r < b) (hb' : b < r)
    (hd : -(65536 - r) < b - a) (hd' : b - a < 65536 - r) (_hr' : r < 65536) :
    ∃ j : ℕ, (step^[j] x).natAbs < x.natAbs := by
  let t := x / 65536
  have hx : x = 65536 * t + r := by dsimp [t]; omega
  refine ⟨k, ?_⟩
  rw [hx, run_sound k 65536 r a b t hc]
  exact endpoint_descent 65536 r a b t ha ha' hb hb' hd hd'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- These 173 lifts of previously unresolved classes all have uniform descent. -/
theorem new_descent (x : ℤ) (hm : x % 65536 ∈ ([623, 1263, 1327, 1551, 1583, 2031, 3055, 3087, 3311, 3375, 3439, 3567, 3599, 4079, 4399, 4623, 4975, 5135, 5487, 6511, 6927, 7023, 7215, 8751, 8815, 9263, 9743, 10223, 10287, 10479, 10799, 10991, 11631, 11791, 12047, 12271, 12527, 12591, 13679, 13935, 14095, 14831, 15407, 15983, 16399, 16879, 17455, 17711, 18287, 18927, 19183, 19439, 19471, 19759, 19951, 20495, 21007, 21359, 21487, 21519, 22063, 22383, 22895, 23407, 23791, 25135, 25839, 26159, 26671, 26863, 27183, 27663, 27887, 28143, 28431, 29551, 29711, 30319, 30479, 31503, 31599, 32271, 32367, 32751, 33263, 33327, 33391, 34095, 34159, 34319, 34799, 35055, 35311, 35375, 35823, 36143, 36207, 36367, 36623, 36847, 36879, 37167, 37391, 37935, 38255, 38511, 38671, 38767, 38927, 39279, 39663, 39983, 40559, 40815, 42031, 42223, 42287, 42543, 43055, 43759, 44015, 44271, 44335, 44591, 45583, 47471, 47887, 49647, 49775, 50191, 50703, 50927, 51183, 51247, 51695, 52079, 52239, 52591, 52719, 52751, 53231, 53263, 53551, 54127, 54287, 54639, 55151, 55535, 55855, 56175, 56367, 57839, 57903, 58415, 58607, 58927, 59151, 59631, 59887, 59951, 60143, 60655, 61039, 61199, 61455, 62191, 63087, 63247, 63343, 64271, 64495, 64815, 65135] : List ℤ)) :
    ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact checked x 623 24 (-39366) (-374) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 1263 26 59049 1138 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 1327 24 (-39366) (-797) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 1551 24 (-39366) (-932) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 1583 26 59049 1426 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 2031 24 (-39366) (-1220) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3055 24 (-39366) (-1835) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3087 26 59049 2782 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3311 26 59049 2983 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3375 24 (-39366) (-2027) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3439 24 (-39366) (-2066) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3567 26 59049 3214 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3599 24 (-39366) (-2162) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4079 24 (-39366) (-2450) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4399 24 (-39366) (-2642) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4623 24 (-39366) (-2777) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4975 26 59049 4483 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 5135 26 59049 4627 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 5487 24 (-39366) (-3296) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6511 24 (-39366) (-3911) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6927 26 59049 6241 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7023 26 59049 6328 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7215 24 (-39366) (-4334) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8751 26 59049 7885 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8815 26 59049 7942 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9263 24 (-39366) (-5564) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9743 26 59049 8779 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10223 26 59049 9211 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10287 24 (-39366) (-6179) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10479 26 59049 9442 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10799 26 59049 9730 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10991 24 (-39366) (-6602) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 11631 26 59049 10480 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 11791 26 59049 10624 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12047 26 59049 10855 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12271 26 59049 11056 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12527 26 59049 11287 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12591 26 59049 11344 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 13679 26 59049 12325 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 13935 26 59049 12556 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 14095 26 59049 12700 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 14831 26 59049 13363 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 15407 26 59049 13882 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 15983 26 59049 14401 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 16399 26 59049 14776 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 16879 24 (-39366) (-10139) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17455 26 59049 15727 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17711 26 59049 15958 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 18287 26 59049 16477 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 18927 24 (-39366) (-11369) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 19183 26 59049 17284 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 19439 26 59049 17515 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 19471 24 (-39366) (-11696) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 19759 26 59049 17803 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 19951 24 (-39366) (-11984) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 20495 24 (-39366) (-12311) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 21007 26 59049 18928 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 21359 24 (-39366) (-12830) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 21487 26 59049 19360 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 21519 24 (-39366) (-12926) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22063 26 59049 19879 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22383 24 (-39366) (-13445) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22895 26 59049 20629 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 23407 24 (-39366) (-14060) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 23791 26 59049 21436 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25135 24 (-39366) (-15098) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25839 24 (-39366) (-15521) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26159 24 (-39366) (-15713) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26671 26 59049 24031 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26863 24 (-39366) (-16136) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27183 24 (-39366) (-16328) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27663 26 59049 24925 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27887 24 (-39366) (-16751) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 28143 26 59049 25357 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 28431 24 (-39366) (-17078) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29551 26 59049 26626 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29711 26 59049 26770 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 30319 24 (-39366) (-18212) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 30479 24 (-39366) (-18308) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 31503 24 (-39366) (-18923) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 31599 26 59049 28471 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 32271 26 59049 29077 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 32367 24 (-39366) (-19442) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 32751 26 59049 29509 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 33263 26 59049 29971 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 33327 26 59049 30028 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 33391 24 (-39366) (-20057) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 34095 24 (-39366) (-20480) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 34159 26 59049 30778 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 34319 24 (-39366) (-20615) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 34799 24 (-39366) (-20903) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 35055 26 59049 31585 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 35311 26 59049 31816 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 35375 26 59049 31873 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 35823 24 (-39366) (-21518) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36143 24 (-39366) (-21710) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36207 24 (-39366) (-21749) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36367 24 (-39366) (-21845) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36623 26 59049 32998 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36847 24 (-39366) (-22133) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36879 26 59049 33229 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 37167 24 (-39366) (-22325) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 37391 24 (-39366) (-22460) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 37935 26 59049 34180 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38255 24 (-39366) (-22979) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38511 26 59049 34699 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38671 26 59049 34843 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38767 26 59049 34930 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38927 26 59049 35074 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 39279 24 (-39366) (-23594) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 39663 26 59049 35737 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 39983 24 (-39366) (-24017) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 40559 26 59049 36544 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 40815 26 59049 36775 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 42031 24 (-39366) (-25247) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 42223 26 59049 38044 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 42287 26 59049 38101 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 42543 26 59049 38332 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 43055 24 (-39366) (-25862) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 43759 24 (-39366) (-26285) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 44015 26 59049 39658 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 44271 26 59049 39889 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 44335 26 59049 39946 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 44591 26 59049 40177 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 45583 26 59049 41071 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 47471 26 59049 42772 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 47887 26 59049 43147 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 49647 24 (-39366) (-29822) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 49775 26 59049 44848 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 50191 26 59049 45223 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 50703 26 59049 45685 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 50927 26 59049 45886 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 51183 26 59049 46117 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 51247 26 59049 46174 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 51695 24 (-39366) (-31052) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52079 26 59049 46924 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52239 24 (-39366) (-31379) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52591 26 59049 47386 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52719 24 (-39366) (-31667) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52751 26 59049 47530 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 53231 26 59049 47962 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 53263 24 (-39366) (-31994) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 53551 26 59049 48250 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54127 24 (-39366) (-32513) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54287 24 (-39366) (-32609) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54639 26 59049 49231 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 55151 24 (-39366) (-33128) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 55535 26 59049 50038 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 55855 26 59049 50326 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 56175 24 (-39366) (-33743) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 56367 26 59049 50788 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 57839 26 59049 52114 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 57903 24 (-39366) (-34781) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 58415 26 59049 52633 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 58607 24 (-39366) (-35204) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 58927 24 (-39366) (-35396) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 59151 26 59049 53296 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 59631 24 (-39366) (-35819) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 59887 26 59049 53959 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 59951 24 (-39366) (-36011) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 60143 26 59049 54190 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 60655 24 (-39366) (-36434) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 61039 26 59049 54997 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 61199 24 (-39366) (-36761) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 61455 26 59049 55372 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 62191 26 59049 56035 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 63087 24 (-39366) (-37895) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 63247 24 (-39366) (-37991) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 63343 26 59049 57073 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 64271 24 (-39366) (-38606) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 64495 26 59049 58111 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 64815 26 59049 58399 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 65135 24 (-39366) (-39125) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem residue_list_eq : ([19,39,41,48,49,63,95,96,103,105,107,111,112,127,137,144,155,160,171,203,216,219,225,273,275,289,304,319,321,327,337,343,363,368,376,383,391,393,427,435,440,463,481,499,512,527,545,553,571,591,599,607,608,617,623,640,656,667,671,672,689,699,715,731,743,785,807,817,833,839,849,864,871,879,888,923,928,947,952,984,987,1008,1011,1023,1039,1041,1043,1065,1067,1072,1087,1095,1103,1105,1119,1129,1131,1136,1144,1151,1152,1161,1168,1185,1195,1203,1208,1211,1216,1227,1239,1249,1267,1275,1313,1319,1321,1329,1345,1367,1375,1383,1385,1393,1424,1483,1496,1551,1555,1568,1584,1591,1599,1601,1615,1627,1632,1643,1647,1648,1663,1664,1673,1691,1696,1707,1723,1735,1745,1755,1761,1807,1809,1825,1831,1841,1848,1863,1871,1873,1879,1895,1907,1912,1920,1943,1971,1976,1979,2008,2015,2025,2035]: List ℤ).map (fun t => t * 32 + 15) = ([623, 1263, 1327, 1551, 1583, 2031, 3055, 3087, 3311, 3375, 3439, 3567, 3599, 4079, 4399, 4623, 4975, 5135, 5487, 6511, 6927, 7023, 7215, 8751, 8815, 9263, 9743, 10223, 10287, 10479, 10799, 10991, 11631, 11791, 12047, 12271, 12527, 12591, 13679, 13935, 14095, 14831, 15407, 15983, 16399, 16879, 17455, 17711, 18287, 18927, 19183, 19439, 19471, 19759, 19951, 20495, 21007, 21359, 21487, 21519, 22063, 22383, 22895, 23407, 23791, 25135, 25839, 26159, 26671, 26863, 27183, 27663, 27887, 28143, 28431, 29551, 29711, 30319, 30479, 31503, 31599, 32271, 32367, 32751, 33263, 33327, 33391, 34095, 34159, 34319, 34799, 35055, 35311, 35375, 35823, 36143, 36207, 36367, 36623, 36847, 36879, 37167, 37391, 37935, 38255, 38511, 38671, 38767, 38927, 39279, 39663, 39983, 40559, 40815, 42031, 42223, 42287, 42543, 43055, 43759, 44015, 44271, 44335, 44591, 45583, 47471, 47887, 49647, 49775, 50191, 50703, 50927, 51183, 51247, 51695, 52079, 52239, 52591, 52719, 52751, 53231, 53263, 53551, 54127, 54287, 54639, 55151, 55535, 55855, 56175, 56367, 57839, 57903, 58415, 58607, 58927, 59151, 59631, 59887, 59951, 60143, 60655, 61039, 61199, 61455, 62191, 63087, 63247, 63343, 64271, 64495, 64815, 65135] : List ℤ) := by decide

/-- Still-unresolved positive inputs. -/
def H1 : Prop := ∀ x : ℤ,x % 32 = 15 →
  x % 8192 ∉ ([47,79,111,143,175,207,271,303,335,367,399,431,463,527,591,655,687,719,783,815,847,879,911,943,975,1103,1135,1167,1199,1231,1295,1359,1423,1455,1487,1519,1615,1647,1679,1711,1743,1839,1871,1935,1967,1999,2127,2159,2191,2223,2255,2319,2351,2383,2415,2447,2479,2511,2575,2639,2671,2703,2735,2767,2831,2863,2895,2959,2991,3023,3119,3151,3183,3215,3247,3279,3343,3407,3471,3503,3535,3663,3727,3759,3791,3887,3919,3983,4015,4047,4143,4175,4207,4239,4271,4303,4367,4431,4463,4495,4527,4559,4591,4655,4687,4719,4751,4783,4815,4879,4911,4943,5007,5039,5071,5199,5231,5263,5295,5327,5359,5391,5423,5455,5519,5551,5583,5615,5647,5711,5775,5807,5839,5935,5967,6031,6063,6095,6127,6191,6223,6255,6287,6319,6351,6415,6447,6479,6543,6575,6607,6671,6735,6767,6799,6831,6863,6959,6991,7055,7087,7119,7183,7247,7279,7311,7343,7375,7439,7503,7535,7567,7599,7631,7663,7759,7823,7855,7887,7951,7983,8015,8079,8111,8143] : List ℤ) →
  x % 65536 / 32 ∉ ([19,39,41,48,49,63,95,96,103,105,107,111,112,127,137,144,155,160,171,203,216,219,225,273,275,289,304,319,321,327,337,343,363,368,376,383,391,393,427,435,440,463,481,499,512,527,545,553,571,591,599,607,608,617,623,640,656,667,671,672,689,699,715,731,743,785,807,817,833,839,849,864,871,879,888,923,928,947,952,984,987,1008,1011,1023,1039,1041,1043,1065,1067,1072,1087,1095,1103,1105,1119,1129,1131,1136,1144,1151,1152,1161,1168,1185,1195,1203,1208,1211,1216,1227,1239,1249,1267,1275,1313,1319,1321,1329,1345,1367,1375,1383,1385,1393,1424,1483,1496,1551,1555,1568,1584,1591,1599,1601,1615,1627,1632,1643,1647,1648,1663,1664,1673,1691,1696,1707,1723,1735,1745,1755,1761,1807,1809,1825,1831,1841,1848,1863,1871,1873,1879,1895,1907,1912,1920,1943,1971,1976,1979,2008,2015,2025,2035]: List ℤ) →
  0 ≤ x → ∃ k : ℕ,(step^[k] x).natAbs < x.natAbs

/-- Still-unresolved negative inputs. -/
def H2 : Prop := ∀ x : ℤ,x % 32 = 15 →
  x % 8192 ∉ ([47,79,111,143,175,207,271,303,335,367,399,431,463,527,591,655,687,719,783,815,847,879,911,943,975,1103,1135,1167,1199,1231,1295,1359,1423,1455,1487,1519,1615,1647,1679,1711,1743,1839,1871,1935,1967,1999,2127,2159,2191,2223,2255,2319,2351,2383,2415,2447,2479,2511,2575,2639,2671,2703,2735,2767,2831,2863,2895,2959,2991,3023,3119,3151,3183,3215,3247,3279,3343,3407,3471,3503,3535,3663,3727,3759,3791,3887,3919,3983,4015,4047,4143,4175,4207,4239,4271,4303,4367,4431,4463,4495,4527,4559,4591,4655,4687,4719,4751,4783,4815,4879,4911,4943,5007,5039,5071,5199,5231,5263,5295,5327,5359,5391,5423,5455,5519,5551,5583,5615,5647,5711,5775,5807,5839,5935,5967,6031,6063,6095,6127,6191,6223,6255,6287,6319,6351,6415,6447,6479,6543,6575,6607,6671,6735,6767,6799,6831,6863,6959,6991,7055,7087,7119,7183,7247,7279,7311,7343,7375,7439,7503,7535,7567,7599,7631,7663,7759,7823,7855,7887,7951,7983,8015,8079,8111,8143] : List ℤ) →
  x % 65536 / 32 ∉ ([19,39,41,48,49,63,95,96,103,105,107,111,112,127,137,144,155,160,171,203,216,219,225,273,275,289,304,319,321,327,337,343,363,368,376,383,391,393,427,435,440,463,481,499,512,527,545,553,571,591,599,607,608,617,623,640,656,667,671,672,689,699,715,731,743,785,807,817,833,839,849,864,871,879,888,923,928,947,952,984,987,1008,1011,1023,1039,1041,1043,1065,1067,1072,1087,1095,1103,1105,1119,1129,1131,1136,1144,1151,1152,1161,1168,1185,1195,1203,1208,1211,1216,1227,1239,1249,1267,1275,1313,1319,1321,1329,1345,1367,1375,1383,1385,1393,1424,1483,1496,1551,1555,1568,1584,1591,1599,1601,1615,1627,1632,1643,1647,1648,1663,1664,1673,1691,1696,1707,1723,1735,1745,1755,1761,1807,1809,1825,1831,1841,1848,1863,1871,1873,1879,1895,1907,1912,1920,1943,1971,1976,1979,2008,2015,2025,2035]: List ℤ) →
  x < 0 → ∃ k : ℕ,(step^[k] x).natAbs < x.natAbs

theorem main : H1 → H2 → OMA.R_oeis_a386885_R1_H3_R1.H2 := by
  intro hp hn x h32 h8192
  by_cases h : x % 65536 / 32 ∈ ([19,39,41,48,49,63,95,96,103,105,107,111,112,127,137,144,155,160,171,203,216,219,225,273,275,289,304,319,321,327,337,343,363,368,376,383,391,393,427,435,440,463,481,499,512,527,545,553,571,591,599,607,608,617,623,640,656,667,671,672,689,699,715,731,743,785,807,817,833,839,849,864,871,879,888,923,928,947,952,984,987,1008,1011,1023,1039,1041,1043,1065,1067,1072,1087,1095,1103,1105,1119,1129,1131,1136,1144,1151,1152,1161,1168,1185,1195,1203,1208,1211,1216,1227,1239,1249,1267,1275,1313,1319,1321,1329,1345,1367,1375,1383,1385,1393,1424,1483,1496,1551,1555,1568,1584,1591,1599,1601,1615,1627,1632,1643,1647,1648,1663,1664,1673,1691,1696,1707,1723,1735,1745,1755,1761,1807,1809,1825,1831,1841,1848,1863,1871,1873,1879,1895,1907,1912,1920,1943,1971,1976,1979,2008,2015,2025,2035]: List ℤ)
  · have hrem : x % 65536 = (x % 65536 / 32) * 32 + 15 := by omega
    have ha : (x % 65536 / 32) * 32 + 15 ∈ ([19,39,41,48,49,63,95,96,103,105,107,111,112,127,137,144,155,160,171,203,216,219,225,273,275,289,304,319,321,327,337,343,363,368,376,383,391,393,427,435,440,463,481,499,512,527,545,553,571,591,599,607,608,617,623,640,656,667,671,672,689,699,715,731,743,785,807,817,833,839,849,864,871,879,888,923,928,947,952,984,987,1008,1011,1023,1039,1041,1043,1065,1067,1072,1087,1095,1103,1105,1119,1129,1131,1136,1144,1151,1152,1161,1168,1185,1195,1203,1208,1211,1216,1227,1239,1249,1267,1275,1313,1319,1321,1329,1345,1367,1375,1383,1385,1393,1424,1483,1496,1551,1555,1568,1584,1591,1599,1601,1615,1627,1632,1643,1647,1648,1663,1664,1673,1691,1696,1707,1723,1735,1745,1755,1761,1807,1809,1825,1831,1841,1848,1863,1871,1873,1879,1895,1907,1912,1920,1943,1971,1976,1979,2008,2015,2025,2035]: List ℤ).map (fun t => t * 32 + 15) :=
      List.mem_map.mpr ⟨_, h, rfl⟩

    rw [residue_list_eq, ← hrem] at ha
    exact new_descent x ha
  · rcases lt_or_ge x 0 with hx | hx
    · exact hn x h32 h8192 h hx
    · exact hp x h32 h8192 h hx

end OMA.R_oeis_a386885_R1_H3_R1_H2_R1
