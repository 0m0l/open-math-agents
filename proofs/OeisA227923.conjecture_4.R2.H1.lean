import OMAReductions.R_OeisA227923_conjecture_4_R2
import Mathlib

-- Step OeisA227923.conjecture_4.R2.H1: hypothesis H1 of reduction OeisA227923.conjecture_4.R2
-- Finite check for 2 <= n < 262144, by bitsets (GMP-accelerated in the kernel). `mask` is the set of m with
-- 6m-1 and 6m+5 prime; `conv` ORs its shifts by every candidate x in `xs` (each checked by `goodx`);
-- every bit n of the result in range must be set.
-- Primality of p < 1256 ^ 2 is certified by 1 < p and gcd p 1255! = 1 (decide +kernel, GMP gcd).

namespace OMA.AOeisA227923_conjecture_4_R2_H1

/-- Primality test: `1 < p` and either `gcd p 1255! = 1` (valid below `1256 ^ 2`) or, for small `p`,
`gcd p (p - 1)! = 1`. -/
def pr (p : ℕ) : Bool := Nat.blt 1 p && (Nat.beq (Nat.gcd p (Nat.factorial 1255)) 1 ||
  (Nat.blt p 1256 && Nat.beq (Nat.gcd p (Nat.factorial (p - 1))) 1))

theorem pr_sound (p : ℕ) (h : pr p = true) (hp : p < 1256 * 1256) : p.Prime := by
  simp only [pr, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨h1, hg⟩ := h
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hm := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rcases hg with hg | ⟨-, hg⟩
  · have hle : p.minFac ≤ 1255 := by
      by_contra hc
      have : 1256 * 1256 ≤ p.minFac ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    have hd1 : p.minFac ∣ Nat.factorial 1255 := Nat.dvd_factorial hm.pos hle
    have hd : p.minFac ∣ Nat.gcd p (Nat.factorial 1255) := Nat.dvd_gcd (Nat.minFac_dvd p) hd1
    rw [hg] at hd
    exact hm.one_lt.ne' (Nat.dvd_one.mp hd)
  · have hlt : p.minFac < p := (Nat.not_prime_iff_minFac_lt (by omega)).mp hnp
    have hd1 : p.minFac ∣ Nat.factorial (p - 1) := Nat.dvd_factorial hm.pos (by omega)
    have hd : p.minFac ∣ Nat.gcd p (Nat.factorial (p - 1)) := Nat.dvd_gcd (Nat.minFac_dvd p) hd1
    rw [hg] at hd
    exact hm.one_lt.ne' (Nat.dvd_one.mp hd)

/-- Candidate witnesses, searched in order. -/
def xs : List ℕ := [
  1, 2, 4, 5, 7, 9, 14, 15, 19, 22, 29, 30, 32, 39, 40, 42, 47, 49, 60, 70, 72, 74, 82, 85, 99, 107,
  109, 110, 114, 120, 124, 127, 135, 152, 159, 169, 170, 172, 175, 184, 204, 205, 215, 235, 240, 242,
  247, 250, 252, 260, 264, 267, 289, 302, 315, 317, 322, 329, 334, 340, 344, 345, 355, 357, 379, 390,
  392, 399, 400, 410, 424, 425, 449, 450, 457, 459, 470, 484, 490, 494, 495, 504, 550, 555, 560, 565,
  569, 575, 582, 590, 599, 604, 627, 630, 634, 637, 642, 644, 652, 670, 679, 702, 712, 725, 729, 732,
  735, 747, 789, 799, 812, 820, 824, 834, 840, 842, 847, 862, 872, 880, 884, 889, 900, 907, 917, 940,
  952, 957, 975, 984, 1009, 1017, 1019, 1022, 1029, 1044, 1045, 1054, 1055, 1075, 1082, 1087, 1092,
  1094, 1097, 1127, 1150, 1164, 1174, 1180, 1184, 1187, 1192, 1199, 1202, 1225, 1239, 1257, 1274,
  1275, 1282, 1304, 1307, 1314, 1317, 1345, 1349, 1352, 1374, 1379, 1419, 1444, 1449, 1457, 1492,
  1495, 1505, 1510, 1537, 1549, 1562, 1570, 1579, 1580, 1590, 1605, 1615, 1632, 1677, 1682, 1694,
  1709, 1712, 1719, 1722, 1755, 1765, 1769, 1782, 1785, 1789, 1797, 1800, 1814, 1862, 1887, 1895,
  1899, 1912, 1920, 1925, 1930, 1950, 1964, 1967, 1969, 1972, 1985, 1990, 2002, 2007, 2017, 2020,
  2034, 2044, 2055, 2109, 2112, 2132, 2137, 2150, 2154, 2160, 2167, 2175, 2205, 2219, 2242, 2244,
  2259, 2270, 2275, 2294, 2314, 2317, 2319, 2335, 2347, 2359, 2360, 2375, 2384, 2387, 2415, 2427,
  2437, 2445, 2450, 2457, 2464, 2472, 2480, 2490, 2517, 2527, 2529, 2539, 2545, 2567, 2595, 2605,
  2629, 2632, 2634, 2654, 2667, 2682, 2709, 2717, 2737, 2749, 2759, 2779, 2802, 2804, 2814, 2822,
  2860, 2864, 2882, 2889, 2892, 2930, 2945, 2947, 2990, 2997, 3007, 3022, 3025, 3032, 3039, 3057,
  3074, 3077, 3122, 3129, 3134, 3150, 3194, 3217, 3220, 3229, 3232, 3239, 3259, 3260, 3277, 3285,
  3292, 3315, 3319, 3320, 3332, 3344, 3375, 3395, 3399, 3402, 3407, 3449, 3459, 3460, 3462, 3465,
  3480, 3487, 3490, 3494, 3502, 3515, 3525, 3530, 3537, 3557, 3564, 3570, 3602, 3617, 3619, 3634,
  3649, 3669, 3680, 3689, 3710, 3712, 3724, 3725, 3735, 3739, 3745, 3747, 3757, 3792, 3809, 3824,
  3850, 3880, 3887, 3890, 3910, 3927, 3934, 3945, 3959, 3970, 3985, 3997, 4034, 4040, 4047, 4079,
  4085, 4092, 4102, 4114, 4125, 4162, 4179, 4205, 4254, 4267, 4274, 4279, 4284, 4300, 4307, 4319,
  4320, 4352, 4365, 4410, 4417, 4429, 4439, 4475, 4480, 4482, 4499, 4524, 4547, 4580, 4590, 4592,
  4597, 4624, 4629, 4635, 4649, 4664, 4667, 4670, 4734, 4750, 4760, 4762, 4774, 4792, 4799, 4810,
  4817, 4825, 4827, 4837, 4839, 4867, 4890, 4894, 4909, 4914, 4922, 4954, 4979, 5045, 5054, 5065,
  5075, 5112, 5115, 5129, 5142, 5164, 5170, 5192, 5209, 5220, 5245, 5275, 5287, 5299, 5300, 5310,
  5334, 5335, 5357]

/-- Every candidate `x` satisfies `1 ≤ x ≤ 6000` and both of its primality conditions. -/
def goodx : List ℕ → Bool
  | [] => true
  | x :: l => Nat.ble 1 x && Nat.ble x 6000 && pr (6 * x - 1) && pr (12 * x - 1) && goodx l

theorem goodx_xs : goodx xs = true := by decide +kernel

theorem goodx_sound : ∀ l, goodx l = true → ∀ x ∈ l,
    1 ≤ x ∧ (6*x-1).Prime ∧ (12*x-1).Prime := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons y l ih =>
    intro h x hx
    simp only [goodx, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, a⟩, b⟩, hl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, pr_sound _ a (by omega), pr_sound _ b (by omega)⟩
    · exact ih hl x hx

def tw (m : ℕ) : Bool := pr (6 * m - 1) && pr (6 * m + 5)

/-- Bit `i` of `mask d a` is set iff `tw (a + i)`, for `i < 2 ^ d`. -/
def mask : ℕ → ℕ → ℕ
  | 0, a => if tw a then 1 else 0
  | d + 1, a => mask d a ||| (mask d (a + 2 ^ d) <<< 2 ^ d)

theorem mask_sound : ∀ d a i, (mask d a).testBit i = true → tw (a + i) = true := by
  intro d
  induction d with
  | zero =>
    intro a i h
    simp only [mask] at h
    split at h
    · rename_i ht
      have hi : i = 0 := by
        rcases i with _ | i
        · rfl
        · simp [Nat.testBit_succ] at h
      subst hi; simpa using ht
    · simp at h
  | succ d ih =>
    intro a i h
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hi, h⟩
    · exact ih a i h
    · have := ih (a + 2 ^ d) (i - 2 ^ d) h
      rwa [show a + 2 ^ d + (i - 2 ^ d) = a + i by omega] at this

def conv (T : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => (T <<< x) ||| conv T l

theorem conv_sound (T : ℕ) : ∀ l j, (conv T l).testBit j = true →
    ∃ x ∈ l, x ≤ j ∧ T.testBit (j - x) = true := by
  intro l
  induction l with
  | nil => intro j h; simp [conv] at h
  | cons y l ih =>
    intro j h
    simp only [conv, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨hj, h⟩ | h
    · exact ⟨y, List.mem_cons_self, hj, h⟩
    · obtain ⟨x, hx, hxj, h⟩ := ih j h
      exact ⟨x, List.mem_cons_of_mem y hx, hxj, h⟩

/-- All bits `lo .. lo + len - 1` of `conv (mask D a0) xs` are set. -/
def blk (D a0 lo len : ℕ) : Bool :=
  Nat.beq ((conv (mask D a0) xs >>> lo) % 2 ^ len) (2 ^ len - 1)

theorem blk_sound (D a0 lo len : ℕ) (h : blk D a0 lo len = true) (n : ℕ) (h1 : a0 + lo ≤ n)
    (h2 : n < a0 + lo + len) (h3 : n < 262144) : ∃ x ∈ Finset.Ico 1 n,
    (6*x-1).Prime ∧ (12*x-1).Prime ∧ (6*(n-x)-1).Prime ∧ (6*(n-x)+5).Prime := by
  simp only [blk, Nat.beq_eq] at h
  have hb := congrArg (fun v => v.testBit (n - a0 - lo)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at hb
  have hlt : n - a0 - lo < len := by omega
  simp only [hlt, decide_true, Bool.true_and] at hb
  rw [show lo + (n - a0 - lo) = n - a0 by omega] at hb
  obtain ⟨x, hx, hxj, hT⟩ := conv_sound _ xs (n - a0) hb
  have ht := mask_sound D a0 _ hT
  rw [show a0 + (n - a0 - x) = n - x by omega] at ht
  obtain ⟨hx1, pa, pb⟩ := goodx_sound xs goodx_xs x hx
  simp only [tw, Bool.and_eq_true] at ht
  obtain ⟨c, d⟩ := ht
  have pc := pr_sound _ c (by omega)
  refine ⟨x, Finset.mem_Ico.mpr ⟨hx1, ?_⟩, pa, pb, pc, pr_sound _ d (by omega)⟩
  have := pc.two_le
  omega

theorem c0 : blk 15 0 2 32766 = true := by decide +kernel

theorem c1 : blk 15 24576 8192 24576 = true := by decide +kernel

theorem c2 : blk 15 49152 8192 24576 = true := by decide +kernel

theorem c3 : blk 15 73728 8192 24576 = true := by decide +kernel

theorem c4 : blk 15 98304 8192 24576 = true := by decide +kernel

theorem c5 : blk 15 122880 8192 24576 = true := by decide +kernel

theorem c6 : blk 15 147456 8192 24576 = true := by decide +kernel

theorem c7 : blk 15 172032 8192 24576 = true := by decide +kernel

theorem c8 : blk 15 196608 8192 24576 = true := by decide +kernel

theorem c9 : blk 15 221184 8192 24576 = true := by decide +kernel

theorem c10 : blk 15 245760 8192 8192 = true := by decide +kernel

end OMA.AOeisA227923_conjecture_4_R2_H1

open OMA.AOeisA227923_conjecture_4_R2_H1 in
theorem OMA.solution : OMA.R_OeisA227923_conjecture_4_R2.H1 := by
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
  by_cases hc0 : n < 32768
  · exact blk_sound _ _ _ _ c0 n (by omega) (by omega) h2
  by_cases hc1 : n < 57344
  · exact blk_sound _ _ _ _ c1 n (by omega) (by omega) h2
  by_cases hc2 : n < 81920
  · exact blk_sound _ _ _ _ c2 n (by omega) (by omega) h2
  by_cases hc3 : n < 106496
  · exact blk_sound _ _ _ _ c3 n (by omega) (by omega) h2
  by_cases hc4 : n < 131072
  · exact blk_sound _ _ _ _ c4 n (by omega) (by omega) h2
  by_cases hc5 : n < 155648
  · exact blk_sound _ _ _ _ c5 n (by omega) (by omega) h2
  by_cases hc6 : n < 180224
  · exact blk_sound _ _ _ _ c6 n (by omega) (by omega) h2
  by_cases hc7 : n < 204800
  · exact blk_sound _ _ _ _ c7 n (by omega) (by omega) h2
  by_cases hc8 : n < 229376
  · exact blk_sound _ _ _ _ c8 n (by omega) (by omega) h2
  by_cases hc9 : n < 253952
  · exact blk_sound _ _ _ _ c9 n (by omega) (by omega) h2
  exact blk_sound _ _ _ _ c10 n (by omega) (by omega) h2
