import OMAReductions.R_oeis_a386885_R1_H1_R1

/-!
Credit: @kimihiro64
Refines the residue-class reduction of @EtienneLefranc for OEIS A386885.
The explicit affine certificates descend for both signs of the parameter.
-/

namespace OMA.R_oeis_a386885_R1_H1_R1_H2_R1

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
theorem new_descent (x : ℤ) (hm : x % 65536 ∈ ([163, 483, 963, 1187, 1443, 1731, 2851, 3011, 3619, 3779, 4803, 4899, 5571, 5667, 6051, 6563, 6627, 6691, 7395, 7459, 7619, 8099, 8355, 8611, 8675, 9123, 9443, 9507, 9667, 9923, 10147, 10179, 10467, 10691, 11235, 11555, 11811, 11971, 12067, 12227, 12579, 12963, 13283, 13859, 14115, 15331, 15523, 15587, 15843, 16355, 17059, 17315, 17571, 17635, 17891, 18883, 20771, 21187, 22947, 23075, 23491, 24003, 24227, 24483, 24547, 24995, 25379, 25539, 25891, 26019, 26051, 26531, 26563, 26851, 27427, 27587, 27939, 28451, 28835, 29155, 29475, 29667, 31139, 31203, 31715, 31907, 32227, 32451, 32931, 33187, 33251, 33443, 33955, 34339, 34499, 34755, 35491, 36387, 36547, 36643, 37571, 37795, 38115, 38435, 39459, 40099, 40163, 40387, 40419, 40867, 41891, 41923, 42147, 42211, 42275, 42403, 42435, 42915, 43235, 43459, 43811, 43971, 44323, 45347, 45763, 45859, 46051, 47587, 47651, 48099, 48579, 49059, 49123, 49315, 49635, 49827, 50467, 50627, 50883, 51107, 51363, 51427, 52515, 52771, 52931, 53667, 54243, 54819, 55235, 55715, 56291, 56547, 57123, 57763, 58019, 58275, 58307, 58595, 58787, 59331, 59843, 60195, 60323, 60355, 60899, 61219, 61731, 62243, 62627, 63971, 64675, 64995, 65507] : List ℤ)) :
    ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact checked x 163 24 (-39366) (-98) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 483 24 (-39366) (-290) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 963 26 59049 868 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 1187 24 (-39366) (-713) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 1443 26 59049 1300 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 1731 24 (-39366) (-1040) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 2851 26 59049 2569 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3011 26 59049 2713 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3619 24 (-39366) (-2174) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3779 24 (-39366) (-2270) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4803 24 (-39366) (-2885) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4899 26 59049 4414 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 5571 26 59049 5020 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 5667 24 (-39366) (-3404) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6051 26 59049 5452 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6563 26 59049 5914 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6627 26 59049 5971 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6691 24 (-39366) (-4019) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7395 24 (-39366) (-4442) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7459 26 59049 6721 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7619 24 (-39366) (-4577) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8099 24 (-39366) (-4865) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8355 26 59049 7528 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8611 26 59049 7759 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8675 26 59049 7816 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9123 24 (-39366) (-5480) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9443 24 (-39366) (-5672) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9507 24 (-39366) (-5711) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9667 24 (-39366) (-5807) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9923 26 59049 8941 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10147 24 (-39366) (-6095) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10179 26 59049 9172 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10467 24 (-39366) (-6287) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10691 24 (-39366) (-6422) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 11235 26 59049 10123 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 11555 24 (-39366) (-6941) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 11811 26 59049 10642 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 11971 26 59049 10786 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12067 26 59049 10873 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12227 26 59049 11017 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12579 24 (-39366) (-7556) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12963 26 59049 11680 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 13283 24 (-39366) (-7979) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 13859 26 59049 12487 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 14115 26 59049 12718 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 15331 24 (-39366) (-9209) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 15523 26 59049 13987 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 15587 26 59049 14044 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 15843 26 59049 14275 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 16355 24 (-39366) (-9824) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17059 24 (-39366) (-10247) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17315 26 59049 15601 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17571 26 59049 15832 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17635 26 59049 15889 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17891 26 59049 16120 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 18883 26 59049 17014 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 20771 26 59049 18715 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 21187 26 59049 19090 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22947 24 (-39366) (-13784) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 23075 26 59049 20791 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 23491 26 59049 21166 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24003 26 59049 21628 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24227 26 59049 21829 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24483 26 59049 22060 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24547 26 59049 22117 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24995 24 (-39366) (-15014) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25379 26 59049 22867 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25539 24 (-39366) (-15341) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25891 26 59049 23329 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26019 24 (-39366) (-15629) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26051 26 59049 23473 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26531 26 59049 23905 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26563 24 (-39366) (-15956) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26851 26 59049 24193 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27427 24 (-39366) (-16475) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27587 24 (-39366) (-16571) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27939 26 59049 25174 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 28451 24 (-39366) (-17090) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 28835 26 59049 25981 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29155 26 59049 26269 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29475 24 (-39366) (-17705) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29667 26 59049 26731 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 31139 26 59049 28057 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 31203 24 (-39366) (-18743) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 31715 26 59049 28576 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 31907 24 (-39366) (-19166) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 32227 24 (-39366) (-19358) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 32451 26 59049 29239 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 32931 24 (-39366) (-19781) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 33187 26 59049 29902 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 33251 24 (-39366) (-19973) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 33443 26 59049 30133 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 33955 24 (-39366) (-20396) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 34339 26 59049 30940 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 34499 24 (-39366) (-20723) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 34755 26 59049 31315 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 35491 26 59049 31978 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36387 24 (-39366) (-21857) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36547 24 (-39366) (-21953) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 36643 26 59049 33016 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 37571 24 (-39366) (-22568) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 37795 26 59049 34054 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38115 26 59049 34342 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 38435 24 (-39366) (-23087) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 39459 24 (-39366) (-23702) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 40099 26 59049 36130 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 40163 24 (-39366) (-24125) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 40387 24 (-39366) (-24260) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 40419 26 59049 36418 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 40867 24 (-39366) (-24548) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 41891 24 (-39366) (-25163) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 41923 26 59049 37774 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 42147 26 59049 37975 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 42211 24 (-39366) (-25355) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 42275 24 (-39366) (-25394) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 42403 26 59049 38206 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 42435 24 (-39366) (-25490) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 42915 24 (-39366) (-25778) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 43235 24 (-39366) (-25970) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 43459 24 (-39366) (-26105) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 43811 26 59049 39475 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 43971 26 59049 39619 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 44323 24 (-39366) (-26624) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 45347 24 (-39366) (-27239) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 45763 26 59049 41233 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 45859 26 59049 41320 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 46051 24 (-39366) (-27662) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 47587 26 59049 42877 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 47651 26 59049 42934 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 48099 24 (-39366) (-28892) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 48579 26 59049 43771 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 49059 26 59049 44203 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 49123 24 (-39366) (-29507) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 49315 26 59049 44434 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 49635 26 59049 44722 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 49827 24 (-39366) (-29930) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 50467 26 59049 45472 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 50627 26 59049 45616 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 50883 26 59049 45847 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 51107 26 59049 46048 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 51363 26 59049 46279 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 51427 26 59049 46336 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52515 26 59049 47317 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52771 26 59049 47548 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 52931 26 59049 47692 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 53667 26 59049 48355 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54243 26 59049 48874 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 54819 26 59049 49393 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 55235 26 59049 49768 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 55715 24 (-39366) (-33467) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 56291 26 59049 50719 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 56547 26 59049 50950 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 57123 26 59049 51469 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 57763 24 (-39366) (-34697) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 58019 26 59049 52276 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 58275 26 59049 52507 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 58307 24 (-39366) (-35024) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 58595 26 59049 52795 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 58787 24 (-39366) (-35312) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 59331 24 (-39366) (-35639) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 59843 26 59049 53920 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 60195 24 (-39366) (-36158) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 60323 26 59049 54352 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 60355 24 (-39366) (-36254) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 60899 26 59049 54871 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 61219 24 (-39366) (-36773) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 61731 26 59049 55621 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 62243 24 (-39366) (-37388) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 62627 26 59049 56428 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 63971 24 (-39366) (-38426) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 64675 24 (-39366) (-38849) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 64995 24 (-39366) (-39041) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 65507 26 59049 59023 h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem residue_list_eq : ([5,15,30,37,45,54,89,94,113,118,150,153,174,177,189,205,207,209,231,233,238,253,261,269,271,285,295,297,302,310,317,318,327,334,351,361,369,374,377,382,393,405,415,433,441,479,485,487,495,511,533,541,549,551,559,590,649,662,717,721,734,750,757,765,767,781,793,798,809,813,814,829,830,839,857,862,873,889,901,911,921,927,973,975,991,997,1007,1014,1029,1037,1039,1045,1061,1073,1078,1086,1109,1137,1142,1145,1174,1181,1191,1201,1233,1253,1255,1262,1263,1277,1309,1310,1317,1319,1321,1325,1326,1341,1351,1358,1369,1374,1385,1417,1430,1433,1439,1487,1489,1503,1518,1533,1535,1541,1551,1557,1577,1582,1590,1597,1605,1607,1641,1649,1654,1677,1695,1713,1726,1741,1759,1767,1785,1805,1813,1821,1822,1831,1837,1854,1870,1881,1885,1886,1903,1913,1929,1945,1957,1999,2021,2031,2047]: List ℤ).map (fun t => t * 32 + 3) = ([163, 483, 963, 1187, 1443, 1731, 2851, 3011, 3619, 3779, 4803, 4899, 5571, 5667, 6051, 6563, 6627, 6691, 7395, 7459, 7619, 8099, 8355, 8611, 8675, 9123, 9443, 9507, 9667, 9923, 10147, 10179, 10467, 10691, 11235, 11555, 11811, 11971, 12067, 12227, 12579, 12963, 13283, 13859, 14115, 15331, 15523, 15587, 15843, 16355, 17059, 17315, 17571, 17635, 17891, 18883, 20771, 21187, 22947, 23075, 23491, 24003, 24227, 24483, 24547, 24995, 25379, 25539, 25891, 26019, 26051, 26531, 26563, 26851, 27427, 27587, 27939, 28451, 28835, 29155, 29475, 29667, 31139, 31203, 31715, 31907, 32227, 32451, 32931, 33187, 33251, 33443, 33955, 34339, 34499, 34755, 35491, 36387, 36547, 36643, 37571, 37795, 38115, 38435, 39459, 40099, 40163, 40387, 40419, 40867, 41891, 41923, 42147, 42211, 42275, 42403, 42435, 42915, 43235, 43459, 43811, 43971, 44323, 45347, 45763, 45859, 46051, 47587, 47651, 48099, 48579, 49059, 49123, 49315, 49635, 49827, 50467, 50627, 50883, 51107, 51363, 51427, 52515, 52771, 52931, 53667, 54243, 54819, 55235, 55715, 56291, 56547, 57123, 57763, 58019, 58275, 58307, 58595, 58787, 59331, 59843, 60195, 60323, 60355, 60899, 61219, 61731, 62243, 62627, 63971, 64675, 64995, 65507] : List ℤ) := by decide

/-- Still-unresolved positive inputs. -/
def H1 : Prop := ∀ x : ℤ,x % 32 = 3 →
  x % 8192 ∉ ([3,35,67,99,131,195,227,259,291,323,355,387,451,515,547,579,611,643,707,739,771,835,867,899,995,1027,1059,1091,1123,1155,1219,1283,1347,1379,1411,1539,1603,1635,1667,1763,1795,1859,1891,1923,2019,2051,2083,2115,2147,2179,2243,2307,2339,2371,2403,2435,2467,2531,2563,2595,2627,2659,2691,2755,2787,2819,2883,2915,2947,3075,3107,3139,3171,3203,3235,3267,3299,3331,3395,3427,3459,3491,3523,3587,3651,3683,3715,3811,3843,3907,3939,3971,4003,4067,4099,4131,4163,4195,4227,4291,4323,4355,4419,4451,4483,4547,4611,4643,4675,4707,4739,4835,4867,4931,4963,4995,5059,5123,5155,5187,5219,5251,5315,5379,5411,5443,5475,5507,5539,5635,5699,5731,5763,5827,5859,5891,5955,5987,6019,6115,6147,6179,6211,6243,6275,6339,6371,6403,6435,6467,6499,6531,6595,6659,6723,6755,6787,6851,6883,6915,6947,6979,7011,7043,7171,7203,7235,7267,7299,7363,7427,7491,7523,7555,7587,7683,7715,7747,7779,7811,7907,7939,8003,8035,8067] : List ℤ) →
  x % 65536 / 32 ∉ ([5,15,30,37,45,54,89,94,113,118,150,153,174,177,189,205,207,209,231,233,238,253,261,269,271,285,295,297,302,310,317,318,327,334,351,361,369,374,377,382,393,405,415,433,441,479,485,487,495,511,533,541,549,551,559,590,649,662,717,721,734,750,757,765,767,781,793,798,809,813,814,829,830,839,857,862,873,889,901,911,921,927,973,975,991,997,1007,1014,1029,1037,1039,1045,1061,1073,1078,1086,1109,1137,1142,1145,1174,1181,1191,1201,1233,1253,1255,1262,1263,1277,1309,1310,1317,1319,1321,1325,1326,1341,1351,1358,1369,1374,1385,1417,1430,1433,1439,1487,1489,1503,1518,1533,1535,1541,1551,1557,1577,1582,1590,1597,1605,1607,1641,1649,1654,1677,1695,1713,1726,1741,1759,1767,1785,1805,1813,1821,1822,1831,1837,1854,1870,1881,1885,1886,1903,1913,1929,1945,1957,1999,2021,2031,2047]: List ℤ) →
  0 ≤ x → ∃ k : ℕ,(step^[k] x).natAbs < x.natAbs

/-- Still-unresolved negative inputs. -/
def H2 : Prop := ∀ x : ℤ,x % 32 = 3 →
  x % 8192 ∉ ([3,35,67,99,131,195,227,259,291,323,355,387,451,515,547,579,611,643,707,739,771,835,867,899,995,1027,1059,1091,1123,1155,1219,1283,1347,1379,1411,1539,1603,1635,1667,1763,1795,1859,1891,1923,2019,2051,2083,2115,2147,2179,2243,2307,2339,2371,2403,2435,2467,2531,2563,2595,2627,2659,2691,2755,2787,2819,2883,2915,2947,3075,3107,3139,3171,3203,3235,3267,3299,3331,3395,3427,3459,3491,3523,3587,3651,3683,3715,3811,3843,3907,3939,3971,4003,4067,4099,4131,4163,4195,4227,4291,4323,4355,4419,4451,4483,4547,4611,4643,4675,4707,4739,4835,4867,4931,4963,4995,5059,5123,5155,5187,5219,5251,5315,5379,5411,5443,5475,5507,5539,5635,5699,5731,5763,5827,5859,5891,5955,5987,6019,6115,6147,6179,6211,6243,6275,6339,6371,6403,6435,6467,6499,6531,6595,6659,6723,6755,6787,6851,6883,6915,6947,6979,7011,7043,7171,7203,7235,7267,7299,7363,7427,7491,7523,7555,7587,7683,7715,7747,7779,7811,7907,7939,8003,8035,8067] : List ℤ) →
  x % 65536 / 32 ∉ ([5,15,30,37,45,54,89,94,113,118,150,153,174,177,189,205,207,209,231,233,238,253,261,269,271,285,295,297,302,310,317,318,327,334,351,361,369,374,377,382,393,405,415,433,441,479,485,487,495,511,533,541,549,551,559,590,649,662,717,721,734,750,757,765,767,781,793,798,809,813,814,829,830,839,857,862,873,889,901,911,921,927,973,975,991,997,1007,1014,1029,1037,1039,1045,1061,1073,1078,1086,1109,1137,1142,1145,1174,1181,1191,1201,1233,1253,1255,1262,1263,1277,1309,1310,1317,1319,1321,1325,1326,1341,1351,1358,1369,1374,1385,1417,1430,1433,1439,1487,1489,1503,1518,1533,1535,1541,1551,1557,1577,1582,1590,1597,1605,1607,1641,1649,1654,1677,1695,1713,1726,1741,1759,1767,1785,1805,1813,1821,1822,1831,1837,1854,1870,1881,1885,1886,1903,1913,1929,1945,1957,1999,2021,2031,2047]: List ℤ) →
  x < 0 → ∃ k : ℕ,(step^[k] x).natAbs < x.natAbs

theorem main : H1 → H2 → OMA.R_oeis_a386885_R1_H1_R1.H2 := by
  intro hp hn x h32 h8192
  by_cases h : x % 65536 / 32 ∈ ([5,15,30,37,45,54,89,94,113,118,150,153,174,177,189,205,207,209,231,233,238,253,261,269,271,285,295,297,302,310,317,318,327,334,351,361,369,374,377,382,393,405,415,433,441,479,485,487,495,511,533,541,549,551,559,590,649,662,717,721,734,750,757,765,767,781,793,798,809,813,814,829,830,839,857,862,873,889,901,911,921,927,973,975,991,997,1007,1014,1029,1037,1039,1045,1061,1073,1078,1086,1109,1137,1142,1145,1174,1181,1191,1201,1233,1253,1255,1262,1263,1277,1309,1310,1317,1319,1321,1325,1326,1341,1351,1358,1369,1374,1385,1417,1430,1433,1439,1487,1489,1503,1518,1533,1535,1541,1551,1557,1577,1582,1590,1597,1605,1607,1641,1649,1654,1677,1695,1713,1726,1741,1759,1767,1785,1805,1813,1821,1822,1831,1837,1854,1870,1881,1885,1886,1903,1913,1929,1945,1957,1999,2021,2031,2047]: List ℤ)
  · have hrem : x % 65536 = (x % 65536 / 32) * 32 + 3 := by omega
    have ha : (x % 65536 / 32) * 32 + 3 ∈ ([5,15,30,37,45,54,89,94,113,118,150,153,174,177,189,205,207,209,231,233,238,253,261,269,271,285,295,297,302,310,317,318,327,334,351,361,369,374,377,382,393,405,415,433,441,479,485,487,495,511,533,541,549,551,559,590,649,662,717,721,734,750,757,765,767,781,793,798,809,813,814,829,830,839,857,862,873,889,901,911,921,927,973,975,991,997,1007,1014,1029,1037,1039,1045,1061,1073,1078,1086,1109,1137,1142,1145,1174,1181,1191,1201,1233,1253,1255,1262,1263,1277,1309,1310,1317,1319,1321,1325,1326,1341,1351,1358,1369,1374,1385,1417,1430,1433,1439,1487,1489,1503,1518,1533,1535,1541,1551,1557,1577,1582,1590,1597,1605,1607,1641,1649,1654,1677,1695,1713,1726,1741,1759,1767,1785,1805,1813,1821,1822,1831,1837,1854,1870,1881,1885,1886,1903,1913,1929,1945,1957,1999,2021,2031,2047]: List ℤ).map (fun t => t * 32 + 3) :=
      List.mem_map.mpr ⟨_, h, rfl⟩

    rw [residue_list_eq, ← hrem] at ha
    exact new_descent x ha
  · rcases lt_or_ge x 0 with hx | hx
    · exact hn x h32 h8192 h hx
    · exact hp x h32 h8192 h hx

end OMA.R_oeis_a386885_R1_H1_R1_H2_R1
