import OMAReductions.R_oeis_a386885_R1_H4_R1

/-!
Credit: @kimihiro64
Refines the residue-class reduction of @EtienneLefranc for OEIS A386885.
The explicit affine certificates descend for both signs of the parameter.
-/

namespace OMA.R_oeis_a386885_R1_H4_R1_H2_R1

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

private theorem checked (x r : ℤ) (k : ℕ) (a b : ℤ) (hr : x % 32768 = r)
    (hc : run k 32768 r = some (a, b))
    (ha : -32768 ≤ a) (ha' : a ≤ 32768) (hb : -r < b) (hb' : b < r)
    (hd : -(32768 - r) < b - a) (hd' : b - a < 32768 - r) (_hr' : r < 32768) :
    ∃ j : ℕ, (step^[j] x).natAbs < x.natAbs := by
  let t := x / 32768
  have hx : x = 32768 * t + r := by dsimp [t]; omega
  refine ⟨k, ?_⟩
  rw [hx, run_sound k 32768 r a b t hc]
  exact endpoint_descent 32768 r a b t ha ha' hb hb' hd hd'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- These 62 lifts of previously unresolved classes all have uniform descent. -/
theorem new_descent (x : ℤ) (hm : x % 32768 ∈ ([243, 787, 947, 1971, 2675, 2835, 3859, 4563, 4723, 5267, 5427, 5747, 6291, 6611, 6675, 7155, 7315, 7635, 7859, 8179, 8563, 8723, 8883, 9203, 9747, 9907, 10451, 10611, 11635, 12339, 12499, 13363, 13523, 14227, 14387, 16115, 16819, 17843, 18867, 20115, 22003, 22163, 23187, 24051, 24595, 25075, 25619, 25779, 26483, 26643, 27507, 28371, 28531, 29075, 29395, 30099, 30259, 30419, 30963, 31123, 31667, 31987] : List ℤ)) :
    ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact checked x 243 24 (-19683) (-146) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 787 24 (-19683) (-473) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 947 24 (-19683) (-569) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 1971 24 (-19683) (-1184) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 2675 24 (-19683) (-1607) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 2835 24 (-19683) (-1703) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 3859 24 (-19683) (-2318) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4563 24 (-19683) (-2741) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 4723 24 (-19683) (-2837) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 5267 24 (-19683) (-3164) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 5427 24 (-19683) (-3260) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 5747 24 (-19683) (-3452) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6291 24 (-19683) (-3779) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6611 24 (-19683) (-3971) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 6675 24 (-19683) (-4010) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7155 24 (-19683) (-4298) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7315 24 (-19683) (-4394) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7635 24 (-19683) (-4586) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 7859 24 (-19683) (-4721) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8179 24 (-19683) (-4913) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8563 24 (-19683) (-5144) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8723 24 (-19683) (-5240) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 8883 24 (-19683) (-5336) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9203 24 (-19683) (-5528) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9747 24 (-19683) (-5855) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 9907 24 (-19683) (-5951) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10451 24 (-19683) (-6278) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 10611 24 (-19683) (-6374) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 11635 24 (-19683) (-6989) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12339 24 (-19683) (-7412) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 12499 24 (-19683) (-7508) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 13363 24 (-19683) (-8027) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 13523 24 (-19683) (-8123) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 14227 24 (-19683) (-8546) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 14387 24 (-19683) (-8642) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 16115 24 (-19683) (-9680) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 16819 24 (-19683) (-10103) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 17843 24 (-19683) (-10718) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 18867 24 (-19683) (-11333) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 20115 24 (-19683) (-12083) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22003 24 (-19683) (-13217) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 22163 24 (-19683) (-13313) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 23187 24 (-19683) (-13928) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24051 24 (-19683) (-14447) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 24595 24 (-19683) (-14774) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25075 24 (-19683) (-15062) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25619 24 (-19683) (-15389) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 25779 24 (-19683) (-15485) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26483 24 (-19683) (-15908) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 26643 24 (-19683) (-16004) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 27507 24 (-19683) (-16523) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 28371 24 (-19683) (-17042) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 28531 24 (-19683) (-17138) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29075 24 (-19683) (-17465) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 29395 24 (-19683) (-17657) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 30099 24 (-19683) (-18080) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 30259 24 (-19683) (-18176) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 30419 24 (-19683) (-18272) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 30963 24 (-19683) (-18599) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 31123 24 (-19683) (-18695) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 31667 24 (-19683) (-19022) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact checked x 31987 24 (-19683) (-19214) h (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Still-unresolved positive inputs. -/
def H1 : Prop := ∀ x : ℤ, x % 32 = 19 →
  x % 8192 ∉ ([51, 83, 115, 275, 339, 403, 467, 595, 659, 851, 979, 1107, 1139, 1171, 1235, 1299, 1363, 1395, 1491, 1523, 1619, 1651, 1811, 1875, 2003, 2131, 2163, 2291, 2323, 2387, 2547, 2579, 2643, 2707, 2899, 2995, 3027, 3059, 3155, 3187, 3283, 3347, 3411, 3539, 3603, 3667, 3699, 3763, 3923, 4019, 4051, 4115, 4179, 4211, 4371, 4435, 4467, 4531, 4595, 4691, 4755, 4883, 4947, 5075, 5203, 5235, 5395, 5459, 5491, 5587, 5651, 5715, 5907, 5971, 6003, 6067, 6099, 6227, 6259, 6355, 6419, 6483, 6643, 6739, 6771, 6995, 7123, 7251, 7283, 7379, 7443, 7507, 7539, 7699, 7763, 7795, 7827, 7891, 7955, 8019, 8115, 8147] : List ℤ) →
  x % 32768 ∉ ([243, 787, 947, 1971, 2675, 2835, 3859, 4563, 4723, 5267, 5427, 5747, 6291, 6611, 6675, 7155, 7315, 7635, 7859, 8179, 8563, 8723, 8883, 9203, 9747, 9907, 10451, 10611, 11635, 12339, 12499, 13363, 13523, 14227, 14387, 16115, 16819, 17843, 18867, 20115, 22003, 22163, 23187, 24051, 24595, 25075, 25619, 25779, 26483, 26643, 27507, 28371, 28531, 29075, 29395, 30099, 30259, 30419, 30963, 31123, 31667, 31987] : List ℤ) →
  0 ≤ x → ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs

/-- Still-unresolved negative inputs. -/
def H2 : Prop := ∀ x : ℤ, x % 32 = 19 →
  x % 8192 ∉ ([51, 83, 115, 275, 339, 403, 467, 595, 659, 851, 979, 1107, 1139, 1171, 1235, 1299, 1363, 1395, 1491, 1523, 1619, 1651, 1811, 1875, 2003, 2131, 2163, 2291, 2323, 2387, 2547, 2579, 2643, 2707, 2899, 2995, 3027, 3059, 3155, 3187, 3283, 3347, 3411, 3539, 3603, 3667, 3699, 3763, 3923, 4019, 4051, 4115, 4179, 4211, 4371, 4435, 4467, 4531, 4595, 4691, 4755, 4883, 4947, 5075, 5203, 5235, 5395, 5459, 5491, 5587, 5651, 5715, 5907, 5971, 6003, 6067, 6099, 6227, 6259, 6355, 6419, 6483, 6643, 6739, 6771, 6995, 7123, 7251, 7283, 7379, 7443, 7507, 7539, 7699, 7763, 7795, 7827, 7891, 7955, 8019, 8115, 8147] : List ℤ) →
  x % 32768 ∉ ([243, 787, 947, 1971, 2675, 2835, 3859, 4563, 4723, 5267, 5427, 5747, 6291, 6611, 6675, 7155, 7315, 7635, 7859, 8179, 8563, 8723, 8883, 9203, 9747, 9907, 10451, 10611, 11635, 12339, 12499, 13363, 13523, 14227, 14387, 16115, 16819, 17843, 18867, 20115, 22003, 22163, 23187, 24051, 24595, 25075, 25619, 25779, 26483, 26643, 27507, 28371, 28531, 29075, 29395, 30099, 30259, 30419, 30963, 31123, 31667, 31987] : List ℤ) →
  x < 0 → ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs

theorem main : H1 → H2 → OMA.R_oeis_a386885_R1_H4_R1.H2 := by
  intro hp hn x h32 h8192
  by_cases h : x % 32768 ∈ ([243, 787, 947, 1971, 2675, 2835, 3859, 4563, 4723, 5267, 5427, 5747, 6291, 6611, 6675, 7155, 7315, 7635, 7859, 8179, 8563, 8723, 8883, 9203, 9747, 9907, 10451, 10611, 11635, 12339, 12499, 13363, 13523, 14227, 14387, 16115, 16819, 17843, 18867, 20115, 22003, 22163, 23187, 24051, 24595, 25075, 25619, 25779, 26483, 26643, 27507, 28371, 28531, 29075, 29395, 30099, 30259, 30419, 30963, 31123, 31667, 31987] : List ℤ)
  · exact new_descent x h
  · rcases lt_or_ge x 0 with hx | hx
    · exact hn x h32 h8192 h hx
    · exact hp x h32 h8192 h hx

end OMA.R_oeis_a386885_R1_H4_R1_H2_R1
