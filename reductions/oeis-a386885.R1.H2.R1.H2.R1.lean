import OMAReductions.R_oeis_a386885_R1_H2_R1

/-!
Credit: @kimihiro64
Refines the residue-class reduction of @EtienneLefranc for OEIS A386885.
The explicit affine certificates descend for both signs of the parameter.
-/

namespace OMA.R_oeis_a386885_R1_H2_R1_H2_R1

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
theorem new_descent (x : ℤ) (hm : x % 65536 ∈ ([267, 843, 1419, 1835, 2315, 2891, 3147, 3723, 4363, 4619, 4875, 4907, 5195, 5387, 5931, 6443, 6795, 6923, 6955, 7499, 7819, 8331, 8843, 9227, 10571, 11275, 11595, 12107, 12299, 12619, 13099, 13323, 13579, 13867, 14987, 15147, 15755, 15915, 16939, 17035, 17707, 17803, 18187, 18699, 18763, 18827, 19531, 19595, 19755, 20235, 20491, 20747, 20811, 21259, 21579, 21643, 21803, 22059, 22283, 22315, 22603, 22827, 23371, 23691, 23947, 24107, 24203, 24363, 24715, 25099, 25419, 25995, 26251, 27467, 27659, 27723, 27979, 28491, 29195, 29451, 29707, 29771, 30027, 31019, 32907, 33323, 35083, 35211, 35627, 36139, 36363, 36619, 36683, 37131, 37515, 37675, 38027, 38155, 38187, 38667, 38699, 38987, 39563, 39723, 40075, 40587, 40971, 41291, 41611, 41803, 43275, 43339, 43851, 44043, 44363, 44587, 45067, 45323, 45387, 45579, 46091, 46475, 46635, 46891, 47627, 48523, 48683, 48779, 49707, 49931, 50251, 50571, 51595, 52235, 52299, 52523, 52555, 53003, 54027, 54059, 54283, 54347, 54411, 54539, 54571, 55051, 55371, 55595, 55947, 56107, 56459, 57483, 57899, 57995, 58187, 59723, 59787, 60235, 60715, 61195, 61259, 61451, 61771, 61963, 62603, 62763, 63019, 63243, 63499, 63563, 64651, 64907, 65067] : List ℤ)) :
    ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact checked x 267 26 59049 241 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 843 26 59049 760 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 1419 26 59049 1279 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 1835 26 59049 1654 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 2315 24 (-39366) (-1391) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 2891 26 59049 2605 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3147 26 59049 2836 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3723 26 59049 3355 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4363 24 (-39366) (-2621) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4619 26 59049 4162 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4875 26 59049 4393 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4907 24 (-39366) (-2948) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 5195 26 59049 4681 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 5387 24 (-39366) (-3236) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 5931 24 (-39366) (-3563) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6443 26 59049 5806 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6795 24 (-39366) (-4082) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6923 26 59049 6238 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6955 24 (-39366) (-4178) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7499 26 59049 6757 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7819 24 (-39366) (-4697) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8331 26 59049 7507 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8843 24 (-39366) (-5312) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9227 26 59049 8314 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10571 24 (-39366) (-6350) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 11275 24 (-39366) (-6773) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 11595 24 (-39366) (-6965) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12107 26 59049 10909 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12299 24 (-39366) (-7388) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12619 24 (-39366) (-7580) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 13099 26 59049 11803 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 13323 24 (-39366) (-8003) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 13579 26 59049 12235 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 13867 24 (-39366) (-8330) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 14987 26 59049 13504 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 15147 26 59049 13648 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 15755 24 (-39366) (-9464) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 15915 24 (-39366) (-9560) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 16939 24 (-39366) (-10175) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17035 26 59049 15349 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17707 26 59049 15955 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17803 24 (-39366) (-10694) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 18187 26 59049 16387 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 18699 26 59049 16849 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 18763 26 59049 16906 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 18827 24 (-39366) (-11309) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 19531 24 (-39366) (-11732) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 19595 26 59049 17656 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 19755 24 (-39366) (-11867) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 20235 24 (-39366) (-12155) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 20491 26 59049 18463 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 20747 26 59049 18694 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 20811 26 59049 18751 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 21259 24 (-39366) (-12770) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 21579 24 (-39366) (-12962) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 21643 24 (-39366) (-13001) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 21803 24 (-39366) (-13097) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22059 26 59049 19876 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22283 24 (-39366) (-13385) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22315 26 59049 20107 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22603 24 (-39366) (-13577) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22827 24 (-39366) (-13712) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 23371 26 59049 21058 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 23691 24 (-39366) (-14231) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 23947 26 59049 21577 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24107 26 59049 21721 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24203 26 59049 21808 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24363 26 59049 21952 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24715 24 (-39366) (-14846) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25099 26 59049 22615 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25419 24 (-39366) (-15269) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25995 26 59049 23422 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26251 26 59049 23653 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27467 24 (-39366) (-16499) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27659 26 59049 24922 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27723 26 59049 24979 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27979 26 59049 25210 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 28491 24 (-39366) (-17114) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29195 24 (-39366) (-17537) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29451 26 59049 26536 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29707 26 59049 26767 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29771 26 59049 26824 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 30027 26 59049 27055 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 31019 26 59049 27949 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 32907 26 59049 29650 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 33323 26 59049 30025 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 35083 24 (-39366) (-21074) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 35211 26 59049 31726 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 35627 26 59049 32101 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36139 26 59049 32563 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36363 26 59049 32764 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36619 26 59049 32995 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36683 26 59049 33052 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 37131 24 (-39366) (-22304) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 37515 26 59049 33802 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 37675 24 (-39366) (-22631) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38027 26 59049 34264 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38155 24 (-39366) (-22919) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38187 26 59049 34408 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38667 26 59049 34840 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38699 24 (-39366) (-23246) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38987 26 59049 35128 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 39563 24 (-39366) (-23765) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 39723 24 (-39366) (-23861) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 40075 26 59049 36109 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 40587 24 (-39366) (-24380) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 40971 26 59049 36916 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 41291 26 59049 37204 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 41611 24 (-39366) (-24995) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 41803 26 59049 37666 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 43275 26 59049 38992 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 43339 24 (-39366) (-26033) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 43851 26 59049 39511 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 44043 24 (-39366) (-26456) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 44363 24 (-39366) (-26648) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 44587 26 59049 40174 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 45067 24 (-39366) (-27071) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 45323 26 59049 40837 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 45387 24 (-39366) (-27263) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 45579 26 59049 41068 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 46091 24 (-39366) (-27686) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 46475 26 59049 41875 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 46635 24 (-39366) (-28013) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 46891 26 59049 42250 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 47627 26 59049 42913 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 48523 24 (-39366) (-29147) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 48683 24 (-39366) (-29243) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 48779 26 59049 43951 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 49707 24 (-39366) (-29858) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 49931 26 59049 44989 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 50251 26 59049 45277 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 50571 24 (-39366) (-30377) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 51595 24 (-39366) (-30992) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52235 26 59049 47065 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52299 24 (-39366) (-31415) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52523 24 (-39366) (-31550) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52555 26 59049 47353 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 53003 24 (-39366) (-31838) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54027 24 (-39366) (-32453) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54059 26 59049 48709 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54283 26 59049 48910 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54347 24 (-39366) (-32645) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54411 24 (-39366) (-32684) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54539 26 59049 49141 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54571 24 (-39366) (-32780) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 55051 24 (-39366) (-33068) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 55371 24 (-39366) (-33260) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 55595 24 (-39366) (-33395) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 55947 26 59049 50410 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 56107 26 59049 50554 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 56459 24 (-39366) (-33914) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 57483 24 (-39366) (-34529) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 57899 26 59049 52168 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 57995 26 59049 52255 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 58187 24 (-39366) (-34952) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 59723 26 59049 53812 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 59787 26 59049 53869 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 60235 24 (-39366) (-36182) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 60715 26 59049 54706 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 61195 26 59049 55138 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 61259 24 (-39366) (-36797) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 61451 26 59049 55369 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 61771 26 59049 55657 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 61963 24 (-39366) (-37220) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 62603 26 59049 56407 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 62763 26 59049 56551 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 63019 26 59049 56782 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 63243 26 59049 56983 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 63499 26 59049 57214 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 63563 26 59049 57271 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 64651 26 59049 58252 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 64907 26 59049 58483 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 65067 26 59049 58627 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem residue_list_eq : ([8,26,44,57,72,90,98,116,136,144,152,153,162,168,185,201,212,216,217,234,244,260,276,288,330,352,362,378,384,394,409,416,424,433,468,473,492,497,529,532,553,556,568,584,586,588,610,612,617,632,640,648,650,664,674,676,681,689,696,697,706,713,730,740,748,753,756,761,772,784,794,812,820,858,864,866,874,890,912,920,928,930,938,969,1028,1041,1096,1100,1113,1129,1136,1144,1146,1160,1172,1177,1188,1192,1193,1208,1209,1218,1236,1241,1252,1268,1280,1290,1300,1306,1352,1354,1370,1376,1386,1393,1408,1416,1418,1424,1440,1452,1457,1465,1488,1516,1521,1524,1553,1560,1570,1580,1612,1632,1634,1641,1642,1656,1688,1689,1696,1698,1700,1704,1705,1720,1730,1737,1748,1753,1764,1796,1809,1812,1818,1866,1868,1882,1897,1912,1914,1920,1930,1936,1956,1961,1969,1976,1984,1986,2020,2028,2033]: List ℤ).map (fun t => t * 32 + 11) = ([267, 843, 1419, 1835, 2315, 2891, 3147, 3723, 4363, 4619, 4875, 4907, 5195, 5387, 5931, 6443, 6795, 6923, 6955, 7499, 7819, 8331, 8843, 9227, 10571, 11275, 11595, 12107, 12299, 12619, 13099, 13323, 13579, 13867, 14987, 15147, 15755, 15915, 16939, 17035, 17707, 17803, 18187, 18699, 18763, 18827, 19531, 19595, 19755, 20235, 20491, 20747, 20811, 21259, 21579, 21643, 21803, 22059, 22283, 22315, 22603, 22827, 23371, 23691, 23947, 24107, 24203, 24363, 24715, 25099, 25419, 25995, 26251, 27467, 27659, 27723, 27979, 28491, 29195, 29451, 29707, 29771, 30027, 31019, 32907, 33323, 35083, 35211, 35627, 36139, 36363, 36619, 36683, 37131, 37515, 37675, 38027, 38155, 38187, 38667, 38699, 38987, 39563, 39723, 40075, 40587, 40971, 41291, 41611, 41803, 43275, 43339, 43851, 44043, 44363, 44587, 45067, 45323, 45387, 45579, 46091, 46475, 46635, 46891, 47627, 48523, 48683, 48779, 49707, 49931, 50251, 50571, 51595, 52235, 52299, 52523, 52555, 53003, 54027, 54059, 54283, 54347, 54411, 54539, 54571, 55051, 55371, 55595, 55947, 56107, 56459, 57483, 57899, 57995, 58187, 59723, 59787, 60235, 60715, 61195, 61259, 61451, 61771, 61963, 62603, 62763, 63019, 63243, 63499, 63563, 64651, 64907, 65067] : List ℤ) := by decide

/-- Still-unresolved positive inputs. -/
def H1 : Prop := ∀ x : ℤ,x % 32 = 11 →
  x % 8192 ∉ ([43,75,107,171,203,235,299,363,395,427,459,491,587,619,683,715,747,811,875,907,939,971,1003,1067,1131,1163,1195,1227,1259,1291,1387,1451,1483,1515,1579,1611,1643,1707,1739,1771,1867,1899,1931,1963,1995,2027,2091,2123,2155,2187,2219,2251,2283,2347,2411,2475,2507,2539,2603,2635,2667,2699,2731,2763,2795,2923,2955,2987,3019,3051,3115,3179,3243,3275,3307,3339,3435,3467,3499,3531,3563,3659,3691,3755,3787,3819,3947,3979,4011,4043,4075,4139,4171,4203,4235,4267,4299,4331,4395,4459,4491,4523,4555,4587,4651,4683,4715,4779,4811,4843,4939,4971,5003,5035,5067,5099,5163,5227,5291,5323,5355,5483,5547,5579,5611,5707,5739,5803,5835,5867,5963,5995,6027,6059,6091,6123,6187,6251,6283,6315,6347,6379,6411,6475,6507,6539,6571,6603,6635,6699,6731,6763,6827,6859,6891,7019,7051,7083,7115,7147,7179,7211,7243,7275,7339,7371,7403,7435,7467,7531,7595,7627,7659,7755,7787,7851,7883,7915,7947,8011,8043,8075,8107,8139,8171] : List ℤ) →
  x % 65536 / 32 ∉ ([8,26,44,57,72,90,98,116,136,144,152,153,162,168,185,201,212,216,217,234,244,260,276,288,330,352,362,378,384,394,409,416,424,433,468,473,492,497,529,532,553,556,568,584,586,588,610,612,617,632,640,648,650,664,674,676,681,689,696,697,706,713,730,740,748,753,756,761,772,784,794,812,820,858,864,866,874,890,912,920,928,930,938,969,1028,1041,1096,1100,1113,1129,1136,1144,1146,1160,1172,1177,1188,1192,1193,1208,1209,1218,1236,1241,1252,1268,1280,1290,1300,1306,1352,1354,1370,1376,1386,1393,1408,1416,1418,1424,1440,1452,1457,1465,1488,1516,1521,1524,1553,1560,1570,1580,1612,1632,1634,1641,1642,1656,1688,1689,1696,1698,1700,1704,1705,1720,1730,1737,1748,1753,1764,1796,1809,1812,1818,1866,1868,1882,1897,1912,1914,1920,1930,1936,1956,1961,1969,1976,1984,1986,2020,2028,2033]: List ℤ) →
  0 ≤ x → ∃ k : ℕ,(step^[k] x).natAbs < x.natAbs

/-- Still-unresolved negative inputs. -/
def H2 : Prop := ∀ x : ℤ,x % 32 = 11 →
  x % 8192 ∉ ([43,75,107,171,203,235,299,363,395,427,459,491,587,619,683,715,747,811,875,907,939,971,1003,1067,1131,1163,1195,1227,1259,1291,1387,1451,1483,1515,1579,1611,1643,1707,1739,1771,1867,1899,1931,1963,1995,2027,2091,2123,2155,2187,2219,2251,2283,2347,2411,2475,2507,2539,2603,2635,2667,2699,2731,2763,2795,2923,2955,2987,3019,3051,3115,3179,3243,3275,3307,3339,3435,3467,3499,3531,3563,3659,3691,3755,3787,3819,3947,3979,4011,4043,4075,4139,4171,4203,4235,4267,4299,4331,4395,4459,4491,4523,4555,4587,4651,4683,4715,4779,4811,4843,4939,4971,5003,5035,5067,5099,5163,5227,5291,5323,5355,5483,5547,5579,5611,5707,5739,5803,5835,5867,5963,5995,6027,6059,6091,6123,6187,6251,6283,6315,6347,6379,6411,6475,6507,6539,6571,6603,6635,6699,6731,6763,6827,6859,6891,7019,7051,7083,7115,7147,7179,7211,7243,7275,7339,7371,7403,7435,7467,7531,7595,7627,7659,7755,7787,7851,7883,7915,7947,8011,8043,8075,8107,8139,8171] : List ℤ) →
  x % 65536 / 32 ∉ ([8,26,44,57,72,90,98,116,136,144,152,153,162,168,185,201,212,216,217,234,244,260,276,288,330,352,362,378,384,394,409,416,424,433,468,473,492,497,529,532,553,556,568,584,586,588,610,612,617,632,640,648,650,664,674,676,681,689,696,697,706,713,730,740,748,753,756,761,772,784,794,812,820,858,864,866,874,890,912,920,928,930,938,969,1028,1041,1096,1100,1113,1129,1136,1144,1146,1160,1172,1177,1188,1192,1193,1208,1209,1218,1236,1241,1252,1268,1280,1290,1300,1306,1352,1354,1370,1376,1386,1393,1408,1416,1418,1424,1440,1452,1457,1465,1488,1516,1521,1524,1553,1560,1570,1580,1612,1632,1634,1641,1642,1656,1688,1689,1696,1698,1700,1704,1705,1720,1730,1737,1748,1753,1764,1796,1809,1812,1818,1866,1868,1882,1897,1912,1914,1920,1930,1936,1956,1961,1969,1976,1984,1986,2020,2028,2033]: List ℤ) →
  x < 0 → ∃ k : ℕ,(step^[k] x).natAbs < x.natAbs

theorem main : H1 → H2 → OMA.R_oeis_a386885_R1_H2_R1.H2 := by
  intro hp hn x h32 h8192
  by_cases h : x % 65536 / 32 ∈ ([8,26,44,57,72,90,98,116,136,144,152,153,162,168,185,201,212,216,217,234,244,260,276,288,330,352,362,378,384,394,409,416,424,433,468,473,492,497,529,532,553,556,568,584,586,588,610,612,617,632,640,648,650,664,674,676,681,689,696,697,706,713,730,740,748,753,756,761,772,784,794,812,820,858,864,866,874,890,912,920,928,930,938,969,1028,1041,1096,1100,1113,1129,1136,1144,1146,1160,1172,1177,1188,1192,1193,1208,1209,1218,1236,1241,1252,1268,1280,1290,1300,1306,1352,1354,1370,1376,1386,1393,1408,1416,1418,1424,1440,1452,1457,1465,1488,1516,1521,1524,1553,1560,1570,1580,1612,1632,1634,1641,1642,1656,1688,1689,1696,1698,1700,1704,1705,1720,1730,1737,1748,1753,1764,1796,1809,1812,1818,1866,1868,1882,1897,1912,1914,1920,1930,1936,1956,1961,1969,1976,1984,1986,2020,2028,2033]: List ℤ)
  · have hrem : x % 65536 = (x % 65536 / 32) * 32 + 11 := by omega
    have ha : (x % 65536 / 32) * 32 + 11 ∈ ([8,26,44,57,72,90,98,116,136,144,152,153,162,168,185,201,212,216,217,234,244,260,276,288,330,352,362,378,384,394,409,416,424,433,468,473,492,497,529,532,553,556,568,584,586,588,610,612,617,632,640,648,650,664,674,676,681,689,696,697,706,713,730,740,748,753,756,761,772,784,794,812,820,858,864,866,874,890,912,920,928,930,938,969,1028,1041,1096,1100,1113,1129,1136,1144,1146,1160,1172,1177,1188,1192,1193,1208,1209,1218,1236,1241,1252,1268,1280,1290,1300,1306,1352,1354,1370,1376,1386,1393,1408,1416,1418,1424,1440,1452,1457,1465,1488,1516,1521,1524,1553,1560,1570,1580,1612,1632,1634,1641,1642,1656,1688,1689,1696,1698,1700,1704,1705,1720,1730,1737,1748,1753,1764,1796,1809,1812,1818,1866,1868,1882,1897,1912,1914,1920,1930,1936,1956,1961,1969,1976,1984,1986,2020,2028,2033]: List ℤ).map (fun t => t * 32 + 11) :=
      List.mem_map.mpr ⟨_, h, rfl⟩

    rw [residue_list_eq, ← hrem] at ha
    exact new_descent x ha
  · rcases lt_or_ge x 0 with hx | hx
    · exact hn x h32 h8192 h hx
    · exact hp x h32 h8192 h hx

end OMA.R_oeis_a386885_R1_H2_R1_H2_R1
