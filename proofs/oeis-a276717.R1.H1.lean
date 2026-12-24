import OMAReductions.R_oeis_a276717_R1
import Mathlib

/-!
# Proof of oeis-a276717.R1.H1

Verifies for every `2 < n ≤ 300` an explicit prime `p` and `x, k > 1` with
`p + x^k = n^2` via kernel-verified `6k±1` trial division (`by decide +kernel`, zero `native_decide`).
-/

namespace OEIS_A276717_H1

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else
      decide (n % d ≠ 0) &&
      (decide (n % (d + 2) ≠ 0) &&
      (decide (n % (d + 6) ≠ 0) &&
      (decide (n % (d + 8) ≠ 0) &&
      (decide (n % (d + 12) ≠ 0) &&
      (decide (n % (d + 14) ≠ 0) &&
      noDiv6 n (d + 18) fuel)))))

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, h2, h6, h8, h12, h14, hrec⟩
      intro k hdk hk6 hk2 hdkn
      by_cases h18 : d + 18 ≤ k
      · exact ih (d + 18) (by omega) (by omega) hrec k h18 hk6 hk2 hdkn
      · have hmod := Nat.mod_eq_zero_of_dvd hdkn
        have hcases : k = d ∨ k = d + 2 ∨ k = d + 6 ∨ k = d + 8 ∨ k = d + 12 ∨ k = d + 14 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 18)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6_sound n 5 18 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

private def checkWit (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  decide (1 < w.2.1) && decide (1 < w.2.2) && isPrimeBool w.1 && decide (w.1 + w.2.1 ^ w.2.2 = n ^ 2)

private def checkBlk (start : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | w :: ws => checkWit start w && checkBlk (start + 1) ws

private theorem checkBlk_sound (start : ℕ) (ws : List (ℕ × ℕ × ℕ)) (h : checkBlk start ws = true) :
    ∀ i (hi : i < ws.length), checkWit (start + i) ws[i] = true := by
  induction ws generalizing start with
  | nil => intro i hi; simp at hi
  | cons w rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n : ℕ} {w : ℕ × ℕ × ℕ} (h : checkWit n w = true) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hx, hk⟩, hp⟩, heq⟩
  exact ⟨w.1, w.2.1, w.2.2, isPrimeBool_sound hp, hx, hk, heq⟩

private def kC_0 : List (ℕ × ℕ × ℕ) := [(5, 2, 2), (7, 3, 2), (17, 2, 3), (11, 5, 2), (13, 6, 2), (37, 3, 3), (17, 8, 2), (19, 9, 2), (89, 2, 5), (19, 5, 3), (41, 2, 7), (71, 5, 3), (29, 14, 2), (13, 3, 5), (73, 6, 3), (199, 5, 3)]
private theorem checkC_0 : checkBlk 3 kC_0 = true := by decide +kernel
private def kC_1 : List (ℕ × ℕ × ℕ) := [(37, 18, 2), (157, 3, 5), (41, 20, 2), (43, 21, 2), (17, 8, 3), (47, 23, 2), (113, 8, 3), (433, 3, 5), (53, 26, 2), (541, 3, 5), (809, 2, 5), (59, 29, 2), (61, 30, 2), (997, 3, 3), (89, 10, 3), (67, 33, 2)]
private theorem checkC_1 : checkBlk 19 kC_1 = true := by decide +kernel
private def kC_2 : List (ℕ × ℕ × ℕ) := [(1009, 6, 3), (71, 35, 2), (73, 36, 2), (113, 11, 3), (521, 10, 3), (79, 39, 2), (1553, 2, 7), (83, 41, 2), (1721, 2, 7), (1693, 3, 5), (89, 44, 2), (1873, 3, 5), (1697, 8, 3), (107, 13, 3), (97, 48, 2), (313, 3, 7)]
private theorem checkC_2 : checkBlk 35 kC_2 = true := by decide +kernel
private def kC_3 : List (ℕ × ℕ × ℕ) := [(101, 50, 2), (103, 51, 2), (761, 2, 11), (107, 53, 2), (109, 54, 2), (11, 5, 5), (113, 56, 2), (239, 5, 5), (1433, 2, 11), (2269, 11, 3), (977, 14, 3), (719, 5, 5), (2969, 10, 3), (127, 63, 2), (1481, 14, 3), (131, 65, 2)]
private theorem checkC_3 : checkBlk 51 kC_3 = true := by decide +kernel
private def kC_4 : List (ℕ × ℕ × ℕ) := [(2441, 2, 11), (1249, 15, 3), (137, 68, 2), (139, 69, 2), (2297, 14, 3), (271, 17, 3), (4817, 8, 3), (563, 17, 3), (149, 74, 2), (151, 75, 2), (97, 18, 3), (1171, 17, 3), (157, 78, 2), (1487, 17, 3), (4513, 2, 11), (163, 81, 2)]
private theorem checkC_4 : checkBlk 67 kC_4 = true := by decide +kernel
private def kC_5 : List (ℕ × ℕ × ℕ) := [(6673, 6, 3), (167, 83, 2), (4481, 14, 3), (4021, 15, 3), (173, 86, 2), (5557, 3, 7), (2089, 18, 3), (179, 89, 2), (89, 2, 13), (6277, 3, 7), (457, 2, 13), (3923, 17, 3), (1249, 6, 5), (191, 95, 2), (193, 96, 2), (4691, 17, 3)]
private theorem checkC_5 : checkBlk 83 kC_5 = true := by decide +kernel
private def kC_6 : List (ℕ × ℕ × ℕ) := [(197, 98, 2), (199, 99, 2), (7457, 14, 3), (10061, 7, 3), (2417, 2, 13), (5903, 17, 3), (2833, 2, 13), (211, 105, 2), (3257, 2, 13), (8539, 5, 5), (3881, 20, 3), (7187, 17, 3), (4129, 2, 13), (223, 111, 2), (4993, 6, 5), (227, 113, 2)]
private theorem checkC_6 : checkBlk 99 kC_6 = true := by decide +kernel
private def kC_7 : List (ℕ × ℕ × ℕ) := [(229, 114, 2), (1289, 23, 3), (233, 116, 2), (4663, 21, 3), (337, 24, 3), (239, 119, 2), (241, 120, 2), (5623, 21, 3), (4481, 22, 3), (3209, 23, 3), (1801, 24, 3), (251, 125, 2), (7937, 2, 13), (4217, 23, 3), (257, 128, 2), (4733, 23, 3)]
private theorem checkC_7 : checkBlk 115 kC_7 = true := by decide +kernel
private def kC_8 : List (ℕ × ℕ × ℕ) := [(8969, 2, 13), (263, 131, 2), (113, 26, 3), (13043, 17, 3), (269, 134, 2), (271, 135, 2), (1193, 26, 3), (2237, 7, 5), (277, 138, 2), (7433, 23, 3), (281, 140, 2), (283, 141, 2), (18401, 2, 11), (3929, 7, 5), (3449, 26, 3), (18191, 5, 5)]
private theorem checkC_8 : checkBlk 131 kC_8 = true := by decide +kernel
private def kC_9 : List (ℕ × ℕ × ℕ) := [(293, 146, 2), (2221, 27, 3), (8377, 24, 3), (5693, 7, 5), (20753, 2, 11), (10937, 23, 3), (15217, 2, 13), (307, 153, 2), (6449, 26, 3), (311, 155, 2), (313, 156, 2), (5281, 27, 3), (317, 158, 2), (16339, 21, 3), (12097, 24, 3), (9437, 7, 5)]
private theorem checkC_9 : checkBlk 147 kC_9 = true := by decide +kernel
private def kC_10 : List (ℕ × ℕ × ℕ) := [(18793, 6, 5), (7213, 27, 3), (5273, 28, 3), (331, 165, 2), (10313, 26, 3), (16057, 23, 3), (337, 168, 2), (26713, 3, 7), (18593, 22, 3), (9901, 27, 3), (21737, 2, 13), (347, 173, 2), (349, 174, 2), (27851, 5, 5), (353, 176, 2), (28309, 15, 3)]
private theorem checkC_10 : checkBlk 163 kC_10 = true := by decide +kernel
private def kC_11 : List (ℕ × ℕ × ℕ) := [(18217, 24, 3), (359, 179, 2), (30713, 2, 11), (13441, 27, 3), (15913, 26, 3), (367, 183, 2), (16649, 26, 3), (17789, 7, 5), (373, 186, 2), (15661, 27, 3), (2953, 32, 3), (163, 33, 3), (28289, 2, 13), (383, 191, 2), (4481, 32, 3), (1699, 33, 3)]
private theorem checkC_11 : checkBlk 179 kC_11 = true := by decide +kernel
private def kC_12 : List (ℕ × ℕ × ℕ) := [(389, 194, 2), (26249, 23, 3), (30809, 20, 3), (9413, 31, 3), (397, 198, 2), (37813, 3, 7), (401, 200, 2), (21121, 27, 3), (23633, 26, 3), (24809, 7, 5), (409, 204, 2), (18047, 29, 3), (20897, 28, 3), (389, 35, 3), (41953, 12, 3), (419, 209, 2)]
private theorem checkC_12 : checkBlk 195 kC_12 = true := by decide +kernel
private def kC_13 : List (ℕ × ℕ × ℕ) := [(421, 210, 2), (2069, 35, 3), (12601, 32, 3), (9859, 33, 3), (13457, 32, 3), (431, 215, 2), (433, 216, 2), (4649, 35, 3), (15193, 32, 3), (439, 219, 2), (16073, 32, 3), (443, 221, 2), (41729, 20, 3), (30493, 27, 3), (449, 224, 2), (15139, 33, 3)]
private theorem checkC_13 : checkBlk 211 kC_13 = true := by decide +kernel
private def kC_14 : List (ℕ × ℕ × ℕ) := [(43753, 6, 5), (9109, 35, 3), (457, 228, 2), (16963, 33, 3), (461, 230, 2), (463, 231, 2), (21521, 32, 3), (467, 233, 2), (353, 38, 3), (12821, 35, 3), (1297, 38, 3), (20707, 33, 3), (49121, 20, 3), (479, 239, 2), (3209, 38, 3), (55439, 5, 5)]
private theorem checkC_14 : checkBlk 227 kC_14 = true := by decide +kernel
private def kC_15 : List (ℕ × ℕ × ℕ) := [(4177, 38, 3), (487, 243, 2), (5153, 38, 3), (491, 245, 2), (52817, 2, 13), (56591, 17, 3), (7129, 38, 3), (499, 249, 2), (49177, 24, 3), (503, 251, 2), (9137, 38, 3), (5197, 39, 3), (509, 254, 2), (6217, 39, 3), (11177, 38, 3), (23689, 35, 3)]
private theorem checkC_15 : checkBlk 243 kC_15 = true := by decide +kernel
private def kC_16 : List (ℕ × ℕ × ℕ) := [(34313, 32, 3), (31663, 33, 3), (521, 260, 2), (523, 261, 2), (42169, 30, 3), (26821, 35, 3), (56401, 24, 3), (11437, 39, 3), (16417, 38, 3), (2903, 41, 3), (17489, 38, 3), (22247, 37, 3), (541, 270, 2), (38047, 33, 3), (10529, 40, 3), (547, 273, 2)]
private theorem checkC_16 : checkBlk 259 kC_16 = true := by decide +kernel
private def kC_17 : List (ℕ × ℕ × ℕ) := [(20753, 38, 3), (25523, 37, 3), (43961, 32, 3), (8363, 41, 3), (557, 278, 2), (9479, 41, 3), (70769, 2, 13), (17, 43, 3), (53089, 30, 3), (2531, 5, 7), (569, 284, 2), (571, 285, 2), (64793, 26, 3), (66137, 7, 5), (577, 288, 2), (24781, 39, 3)]
private theorem checkC_17 : checkBlk 275 kC_17 = true := by decide +kernel
private def kC_18 : List (ℕ × ℕ × ℕ) := [(20681, 40, 3), (65581, 27, 3), (30977, 38, 3), (587, 293, 2), (84977, 2, 11), (9491, 5, 7), (593, 296, 2), (83891, 17, 3), (4217, 44, 3), (599, 299, 2)]
private theorem checkC_18 : checkBlk 291 kC_18 = true := by decide +kernel

end OEIS_A276717_H1

theorem OMA.solution : OMA.R_oeis_a276717_R1.H1 := by
  intro n hn h2 _
  by_cases h_0_18 : n ≤ 162
  · by_cases h_0_9 : n ≤ 82
    · by_cases h_0_4 : n ≤ 50
      · by_cases h_0_2 : n ≤ 34
        · by_cases h_0_1 : n ≤ 18
          · have hlen : n - 3 < OEIS_A276717_H1.kC_0.length := by
              change n - 3 < 16; omega
            have hchk := OEIS_A276717_H1.checkBlk_sound 3 _ OEIS_A276717_H1.checkC_0 (n - 3) hlen
            rw [show 3 + (n - 3) = n by omega] at hchk
            exact OEIS_A276717_H1.checkWit_sound hchk
          · have hlen : n - 19 < OEIS_A276717_H1.kC_1.length := by
              change n - 19 < 16; omega
            have hchk := OEIS_A276717_H1.checkBlk_sound 19 _ OEIS_A276717_H1.checkC_1 (n - 19) hlen
            rw [show 19 + (n - 19) = n by omega] at hchk
            exact OEIS_A276717_H1.checkWit_sound hchk
        · have hlen : n - 35 < OEIS_A276717_H1.kC_2.length := by
            change n - 35 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 35 _ OEIS_A276717_H1.checkC_2 (n - 35) hlen
          rw [show 35 + (n - 35) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
      · by_cases h_3_4 : n ≤ 66
        · have hlen : n - 51 < OEIS_A276717_H1.kC_3.length := by
            change n - 51 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 51 _ OEIS_A276717_H1.checkC_3 (n - 51) hlen
          rw [show 51 + (n - 51) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
        · have hlen : n - 67 < OEIS_A276717_H1.kC_4.length := by
            change n - 67 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 67 _ OEIS_A276717_H1.checkC_4 (n - 67) hlen
          rw [show 67 + (n - 67) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
    · by_cases h_5_9 : n ≤ 130
      · by_cases h_5_7 : n ≤ 114
        · by_cases h_5_6 : n ≤ 98
          · have hlen : n - 83 < OEIS_A276717_H1.kC_5.length := by
              change n - 83 < 16; omega
            have hchk := OEIS_A276717_H1.checkBlk_sound 83 _ OEIS_A276717_H1.checkC_5 (n - 83) hlen
            rw [show 83 + (n - 83) = n by omega] at hchk
            exact OEIS_A276717_H1.checkWit_sound hchk
          · have hlen : n - 99 < OEIS_A276717_H1.kC_6.length := by
              change n - 99 < 16; omega
            have hchk := OEIS_A276717_H1.checkBlk_sound 99 _ OEIS_A276717_H1.checkC_6 (n - 99) hlen
            rw [show 99 + (n - 99) = n by omega] at hchk
            exact OEIS_A276717_H1.checkWit_sound hchk
        · have hlen : n - 115 < OEIS_A276717_H1.kC_7.length := by
            change n - 115 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 115 _ OEIS_A276717_H1.checkC_7 (n - 115) hlen
          rw [show 115 + (n - 115) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
      · by_cases h_8_9 : n ≤ 146
        · have hlen : n - 131 < OEIS_A276717_H1.kC_8.length := by
            change n - 131 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 131 _ OEIS_A276717_H1.checkC_8 (n - 131) hlen
          rw [show 131 + (n - 131) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
        · have hlen : n - 147 < OEIS_A276717_H1.kC_9.length := by
            change n - 147 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 147 _ OEIS_A276717_H1.checkC_9 (n - 147) hlen
          rw [show 147 + (n - 147) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
  · by_cases h_10_18 : n ≤ 242
    · by_cases h_10_14 : n ≤ 210
      · by_cases h_10_12 : n ≤ 194
        · by_cases h_10_11 : n ≤ 178
          · have hlen : n - 163 < OEIS_A276717_H1.kC_10.length := by
              change n - 163 < 16; omega
            have hchk := OEIS_A276717_H1.checkBlk_sound 163 _ OEIS_A276717_H1.checkC_10 (n - 163) hlen
            rw [show 163 + (n - 163) = n by omega] at hchk
            exact OEIS_A276717_H1.checkWit_sound hchk
          · have hlen : n - 179 < OEIS_A276717_H1.kC_11.length := by
              change n - 179 < 16; omega
            have hchk := OEIS_A276717_H1.checkBlk_sound 179 _ OEIS_A276717_H1.checkC_11 (n - 179) hlen
            rw [show 179 + (n - 179) = n by omega] at hchk
            exact OEIS_A276717_H1.checkWit_sound hchk
        · have hlen : n - 195 < OEIS_A276717_H1.kC_12.length := by
            change n - 195 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 195 _ OEIS_A276717_H1.checkC_12 (n - 195) hlen
          rw [show 195 + (n - 195) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
      · by_cases h_13_14 : n ≤ 226
        · have hlen : n - 211 < OEIS_A276717_H1.kC_13.length := by
            change n - 211 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 211 _ OEIS_A276717_H1.checkC_13 (n - 211) hlen
          rw [show 211 + (n - 211) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
        · have hlen : n - 227 < OEIS_A276717_H1.kC_14.length := by
            change n - 227 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 227 _ OEIS_A276717_H1.checkC_14 (n - 227) hlen
          rw [show 227 + (n - 227) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
    · by_cases h_15_18 : n ≤ 274
      · by_cases h_15_16 : n ≤ 258
        · have hlen : n - 243 < OEIS_A276717_H1.kC_15.length := by
            change n - 243 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 243 _ OEIS_A276717_H1.checkC_15 (n - 243) hlen
          rw [show 243 + (n - 243) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
        · have hlen : n - 259 < OEIS_A276717_H1.kC_16.length := by
            change n - 259 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 259 _ OEIS_A276717_H1.checkC_16 (n - 259) hlen
          rw [show 259 + (n - 259) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
      · by_cases h_17_18 : n ≤ 290
        · have hlen : n - 275 < OEIS_A276717_H1.kC_17.length := by
            change n - 275 < 16; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 275 _ OEIS_A276717_H1.checkC_17 (n - 275) hlen
          rw [show 275 + (n - 275) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
        · have hlen : n - 291 < OEIS_A276717_H1.kC_18.length := by
            change n - 291 < 10; omega
          have hchk := OEIS_A276717_H1.checkBlk_sound 291 _ OEIS_A276717_H1.checkC_18 (n - 291) hlen
          rw [show 291 + (n - 291) = n by omega] at hchk
          exact OEIS_A276717_H1.checkWit_sound hchk
