import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos677.erdos_677.R1.H4.R1.H2.R1.H3.R1.H3: hypothesis H3 of reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H3.R1
-- Credit: @Survex
-- The Chebyshev weight certificate psi(x) <= 1.038 x + 10^9 log x is ported verbatim from the merged
-- proof of mo-487511 (proofs/mo-487511.lean); log lcm(1..n) = psi(n) then gives the bound.

open Finset Real
open scoped ArithmeticFunction

namespace E677Psi

noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

def floorSum (weights : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  (weights.map fun p => p.2 * ((n / p.1 : ℕ) : ℤ)).sum

noncomputable def slope (weights : List (ℕ × ℤ)) : ℝ :=
  -(weights.map fun p => (p.2 : ℝ) / p.1 * Real.log p.1).sum


private def weightsChunk0 : List (ℕ × ℤ) :=
  [(1, 1000), (2, -1000), (3, -1000), (5, -1000), (6, 1000), (7, -1000),
   (10, 1000), (11, -1000), (15, 1000), (18, -1000), (20, -1000), (21, 1000),
   (22, 1000), (24, -1000), (28, 1000), (30, -2000)]

private def weightsChunk1 : List (ℕ × ℤ) :=
  [(32, -1000), (33, 1000), (35, 1000), (36, 1000), (42, -1000), (44, -1000),
   (55, 1000), (60, 1000), (66, -1000), (70, -1000), (84, -1000), (88, 1000),
   (90, 1000), (96, 2000), (99, 1000), (105, -3000)]

private def weightsChunk2 : List (ℕ × ℤ) :=
  [(110, -3000), (120, 1000), (126, 1000), (140, -1000), (144, 1000), (160, 2000),
   (165, -2000), (168, 1000), (176, -2000), (180, -1000), (198, -2245), (210, 4245),
   (220, 4000), (224, -1000), (231, -1000), (252, -2000)]

private def weightsChunk3 : List (ℕ × ℤ) :=
  [(264, 1000), (288, -3000), (308, -750), (315, 750), (330, 4000), (336, 1000),
   (352, 2000), (360, -1000), (385, -3260), (396, 1505), (420, 755), (440, -3000),
   (462, 1000), (480, -4000), (504, 3000), (528, 3000)]

private def weightsChunk4 : List (ℕ × ℤ) :=
  [(560, 3245), (616, -1250), (630, -1995), (660, -5240), (672, -1000), (693, 672),
   (720, 2569), (770, 3260), (792, -1260), (840, -2000), (880, 2000), (924, 3750),
   (990, 1495), (1008, -4000), (1056, -7245), (1120, -3995)]

private def weightsChunk5 : List (ℕ × ℤ) :=
  [(1155, 5750), (1232, 4000), (1260, 245), (1320, -760), (1386, 2574), (1440, 2186),
   (1540, -4250), (1584, -1750), (1680, 436), (1760, -2000), (1848, -926), (1980, 3485),
   (2016, 4000), (2310, -4995), (2464, -2250), (2520, 2495)]

private def weightsChunk6 : List (ℕ × ℤ) :=
  [(2640, 1260), (2772, -7745), (3080, 6721), (3168, 4760), (3360, 6309), (3465, -1912),
   (3696, -13652), (3960, 34), (4620, 2799), (5040, -1431), (5280, 7672), (5544, 426),
   (6160, -15152), (6930, 667), (7392, 13078), (7920, -4039)]

private def weightsChunk7 : List (ℕ × ℤ) :=
  [(9240, -348), (10080, -10647), (11088, 11088), (12320, 5098), (13860, -7299), (15840, -6279),
   (18480, 15142), (22176, -6794), (27720, -1691), (36960, -16000), (55440, -3049), (110880, -16185)]

private def weights : List (ℕ × ℤ) :=
  weightsChunk0 ++ weightsChunk1 ++ weightsChunk2 ++ weightsChunk3 ++
  weightsChunk4 ++ weightsChunk5 ++ weightsChunk6 ++ weightsChunk7

private def stepValueLarge (g : ℕ) : ℤ :=
  if g ≤ 330 then
    if g ≤ 66 then
      if g ≤ 21 then
        if g ≤ 9 then
          if g ≤ 4 then
            if g ≤ 2 then
              if g ≤ 1 then
                1000
              else
                0
            else
              if g ≤ 3 then
                0
              else
                0
          else
            if g ≤ 6 then
              if g ≤ 5 then
                0
              else
                0
            else
              if g ≤ 7 then
                0
              else
                if g ≤ 8 then
                  0
                else
                  0
        else
          if g ≤ 14 then
            if g ≤ 11 then
              if g ≤ 10 then
                0
              else
                0
            else
              if g ≤ 12 then
                0
              else
                -1000
          else
            if g ≤ 16 then
              if g ≤ 15 then
                0
              else
                0
            else
              if g ≤ 18 then
                -1000
              else
                if g ≤ 20 then
                  -1000
                else
                  0
      else
        if g ≤ 40 then
          if g ≤ 30 then
            if g ≤ 24 then
              if g ≤ 22 then
                0
              else
                -1000
            else
              if g ≤ 28 then
                0
              else
                -1000
          else
            if g ≤ 33 then
              if g ≤ 32 then
                -1000
              else
                0
            else
              if g ≤ 35 then
                0
              else
                if g ≤ 36 then
                  0
                else
                  -1000
        else
          if g ≤ 48 then
            if g ≤ 44 then
              if g ≤ 42 then
                -1000
              else
                -1000
            else
              if g ≤ 45 then
                0
              else
                -1000
          else
            if g ≤ 56 then
              if g ≤ 55 then
                0
              else
                0
            else
              if g ≤ 60 then
                -1000
              else
                if g ≤ 63 then
                  0
                else
                  0
    else
      if g ≤ 154 then
        if g ≤ 99 then
          if g ≤ 80 then
            if g ≤ 72 then
              if g ≤ 70 then
                -1000
              else
                -1000
            else
              if g ≤ 77 then
                -1000
              else
                -1000
          else
            if g ≤ 88 then
              if g ≤ 84 then
                -1000
              else
                0
            else
              if g ≤ 90 then
                -1000
              else
                if g ≤ 96 then
                  0
                else
                  1000
        else
          if g ≤ 120 then
            if g ≤ 110 then
              if g ≤ 105 then
                -2000
              else
                -2000
            else
              if g ≤ 112 then
                0
              else
                -1000
          else
            if g ≤ 132 then
              if g ≤ 126 then
                -1000
              else
                -1000
            else
              if g ≤ 140 then
                -2000
              else
                if g ≤ 144 then
                  0
                else
                  -1000
      else
        if g ≤ 224 then
          if g ≤ 176 then
            if g ≤ 165 then
              if g ≤ 160 then
                0
              else
                -1000
            else
              if g ≤ 168 then
                -1000
              else
                -2000
          else
            if g ≤ 198 then
              if g ≤ 180 then
                -1000
              else
                -2245
            else
              if g ≤ 210 then
                -755
              else
                if g ≤ 220 then
                  0
                else
                  -2000
        else
          if g ≤ 264 then
            if g ≤ 240 then
              if g ≤ 231 then
                -1000
              else
                -1000
            else
              if g ≤ 252 then
                -2000
              else
                0
          else
            if g ≤ 288 then
              if g ≤ 280 then
                -2000
              else
                -2000
            else
              if g ≤ 308 then
                -1750
              else
                if g ≤ 315 then
                  -1250
                else
                  -1000
  else
    if g ≤ 1584 then
      if g ≤ 693 then
        if g ≤ 480 then
          if g ≤ 385 then
            if g ≤ 352 then
              if g ≤ 336 then
                0
              else
                -1000
            else
              if g ≤ 360 then
                -2000
              else
                -3260
          else
            if g ≤ 420 then
              if g ≤ 396 then
                -740
              else
                -1000
            else
              if g ≤ 440 then
                -2000
              else
                if g ≤ 462 then
                  -1000
                else
                  -2000
        else
          if g ≤ 560 then
            if g ≤ 504 then
              if g ≤ 495 then
                0
              else
                1000
            else
              if g ≤ 528 then
                1000
              else
                1245
          else
            if g ≤ 630 then
              if g ≤ 616 then
                -2000
              else
                -1000
            else
              if g ≤ 660 then
                -3240
              else
                if g ≤ 672 then
                  -1000
                else
                  672
      else
        if g ≤ 1056 then
          if g ≤ 840 then
            if g ≤ 770 then
              if g ≤ 720 then
                1569
              else
                -3000
            else
              if g ≤ 792 then
                -1000
              else
                -2000
          else
            if g ≤ 924 then
              if g ≤ 880 then
                -2000
              else
                1000
            else
              if g ≤ 990 then
                -750
              else
                if g ≤ 1008 then
                  -1000
                else
                  -3245
        else
          if g ≤ 1260 then
            if g ≤ 1155 then
              if g ≤ 1120 then
                -2750
              else
                -1510
            else
              if g ≤ 1232 then
                0
              else
                -3000
          else
            if g ≤ 1386 then
              if g ≤ 1320 then
                -5000
              else
                1001
            else
              if g ≤ 1440 then
                -245
              else
                if g ≤ 1540 then
                  -6000
                else
                  -750
    else
      if g ≤ 5040 then
        if g ≤ 2640 then
          if g ≤ 1980 then
            if g ≤ 1760 then
              if g ≤ 1680 then
                2681
              else
                -1000
            else
              if g ≤ 1848 then
                824
              else
                2000
          else
            if g ≤ 2310 then
              if g ≤ 2016 then
                -1000
              else
                0
            else
              if g ≤ 2464 then
                -2250
              else
                if g ≤ 2520 then
                  495
                else
                  -740
        else
          if g ≤ 3360 then
            if g ≤ 3080 then
              if g ≤ 2772 then
                -4239
              else
                -2529
            else
              if g ≤ 3168 then
                -3235
              else
                1995
          else
            if g ≤ 3696 then
              if g ≤ 3465 then
                -1000
              else
                -6828
            else
              if g ≤ 3960 then
                -1986
              else
                if g ≤ 4620 then
                  -936
                else
                  3314
      else
        if g ≤ 11088 then
          if g ≤ 6930 then
            if g ≤ 5544 then
              if g ≤ 5280 then
                -1313
              else
                -2249
            else
              if g ≤ 6160 then
                -10436
              else
                2006
          else
            if g ≤ 7920 then
              if g ≤ 7392 then
                -2245
              else
                54
            else
              if g ≤ 9240 then
                501
              else
                if g ≤ 10080 then
                  -4833
                else
                  -3563
        else
          if g ≤ 18480 then
            if g ≤ 13860 then
              if g ≤ 12320 then
                -11583
              else
                -10739
            else
              if g ≤ 15840 then
                -2852
              else
                -220
          else
            if g ≤ 27720 then
              if g ≤ 22176 then
                -14
              else
                -7298
            else
              if g ≤ 36960 then
                -553
              else
                if g ≤ 55440 then
                  -7631
                else
                  -39923


/-- The small gcd values occupy consecutive 17-bit fields. -/
private def packedIncrements : ℕ := 0xbb8000000000000000000000000000000000000000000000000bf6800000000000000000000000000000000005fb400000000000000000000000000bb800000000000000c350000000000000000000000000000000000000003017400000000000000000000000000000000000000000000002ea2c000000000000000000000000000000000000000000000000000000000000000000000000bf680000000000000bb80000000000000000000000000000000bf680000000017ed000000000000000000c3500000000000000000000002fda000000000000000000000000000000000000000c3500000000000000bb80000000000000000000000000000000bf680000000000000000000002fda0000000000000000000000bf68000000000000000000000000000000c35000002ee00000000000000000017700000000000000000000000639c000000000c3500000000000000000000002fda00000c3500000000000000bf680000000000000bf680000000017ed000000000000000000bf6800002fda000000000000030d400000000061a8000000000bf680000000000000c35061a800000000000000000000000000bf6800000000186a0bf6800002fda00000bf680000000000000c35061a80000186a0bf6800002fda00000c3500000000000000bf68000030d4186a0bf6800002fda00000c35061a82fda00000c35061a830d4186a0c35061a830d4186a0c35061a830d418e700000

private def stepValue (g : ℕ) : ℤ :=
  if g < 256 then
    ((packedIncrements.shiftRight (17 * g) % 131072 : ℕ) : ℤ) - 50000
  else
    stepValueLarge g

private theorem weights_dvd : ∀ p ∈ weights, p.1 ∣ 110880 := by
  have h : weights.all (fun p => decide (p.1 ∣ 110880)) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)

private theorem weights_pos : ∀ p ∈ weights, 0 < p.1 := by
  intro p hp
  exact Nat.pos_of_dvd_of_pos (weights_dvd p hp) (by decide)

private def increment (w : List (ℕ × ℤ)) (g : ℕ) : ℤ :=
  (w.map fun p => if p.1 ∣ g then p.2 else 0).sum

private theorem floorSum_succ_of_dvd (w : List (ℕ × ℤ)) (n M : ℕ)
    (h : ∀ p ∈ w, p.1 ∣ M) :
    floorSum w (n + 1) = floorSum w n + increment w ((n + 1).gcd M) := by
  induction w with
  | nil => simp [floorSum, increment]
  | cons p w ih =>
    have hp := h p (List.mem_cons_self ..)
    have htail := ih (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
    simp only [floorSum, increment, List.map_cons, List.sum_cons] at htail ⊢
    rw [Nat.succ_div, htail]
    have hd : p.1 ∣ (n + 1).gcd M ↔ p.1 ∣ n + 1 :=
      ⟨fun h ↦ h.trans (Nat.gcd_dvd_left ..), fun h ↦ Nat.dvd_gcd h hp⟩
    simp only [hd]
    by_cases hn : p.1 ∣ n + 1
    · simp only [if_pos hn]
      push_cast
      ring
    · simp only [if_neg hn, add_zero]
      ring

private def primePowerDivisors (p k : ℕ) : List ℕ :=
  (List.range (k + 1)).map (p ^ ·)

private theorem mem_primePowerDivisors {d p k : ℕ} (hp : p.Prime) (hd : d ∣ p ^ k) :
    d ∈ primePowerDivisors p k := by
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩

private def products (a b : List ℕ) : List ℕ :=
  a.flatMap fun x => b.map fun y => x * y

private theorem mem_products {d m n : ℕ} {a b : List ℕ}
    (ha : ∀ x : ℕ, x ∣ m → x ∈ a) (hb : ∀ y : ℕ, y ∣ n → y ∈ b) (hd : d ∣ m * n) :
    d ∈ products a b := by
  obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hd
  exact List.mem_flatMap.mpr ⟨x, ha x hx, List.mem_map.mpr ⟨y, hb y hy, rfl⟩⟩

private def periodDivisors : List ℕ :=
  products (primePowerDivisors 2 5) (
    products (primePowerDivisors 3 2) (
      products (primePowerDivisors 5 1) (
        products (primePowerDivisors 7 1) (primePowerDivisors 11 1))))

private theorem mem_periodDivisors {d : ℕ} (hd : d ∣ 110880) :
    d ∈ periodDivisors := by
  unfold periodDivisors
  refine mem_products (fun _ ↦ mem_primePowerDivisors (by decide : Nat.Prime 2))
    (fun _ h2 ↦ mem_products (fun _ ↦ mem_primePowerDivisors (by decide : Nat.Prime 3))
      (fun _ h3 ↦ mem_products (fun _ ↦ mem_primePowerDivisors (by decide : Nat.Prime 5))
        (fun _ h5 ↦ mem_products (fun _ ↦ mem_primePowerDivisors (by decide : Nat.Prime 7))
          (fun _ ↦ mem_primePowerDivisors (by decide : Nat.Prime 11)) h5) h3) h2) ?_
  exact hd

private theorem floorSum_add_period_of_dvd (w : List (ℕ × ℤ)) (n M q : ℕ)
    (h : ∀ p ∈ w, p.1 ∣ M ∧ 0 < p.1) :
    floorSum w (n + M * q) = floorSum w n + floorSum w M * (q : ℤ) := by
  induction w with
  | nil => simp [floorSum]
  | cons p w ih =>
    have hp := h p (List.mem_cons_self ..)
    have htail := ih (fun r hr ↦ h r (List.mem_cons_of_mem _ hr))
    have hd : (n + M * q) / p.1 = n / p.1 + M / p.1 * q := by
      have he : M * q = p.1 * (M / p.1 * q) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' hp.1]
      rw [he, Nat.add_mul_div_left _ _ hp.2]
    simp only [floorSum, List.map_cons, List.sum_cons] at htail ⊢
    rw [hd, htail]
    push_cast
    ring



-- The lookup table gives the jump in the floor sum at each possible gcd with the period.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem stepValue_correct {g : ℕ} (hg : g ∣ 110880) :
    stepValue g = increment weights g := by
  have hm := mem_periodDivisors hg

  have hlist : periodDivisors =
    [1, 11, 7, 77, 5, 55, 35, 385, 3, 33, 21, 231, 15, 165, 105, 1155,
     9, 99, 63, 693, 45, 495, 315, 3465, 2, 22, 14, 154, 10, 110, 70, 770,
     6, 66, 42, 462, 30, 330, 210, 2310, 18, 198, 126, 1386, 90, 990, 630, 6930,
     4, 44, 28, 308, 20, 220, 140, 1540, 12, 132, 84, 924, 60, 660, 420, 4620,
     36, 396, 252, 2772, 180, 1980, 1260, 13860, 8, 88, 56, 616, 40, 440, 280, 3080,
     24, 264, 168, 1848, 120, 1320, 840, 9240, 72, 792, 504, 5544, 360, 3960, 2520, 27720,
     16, 176, 112, 1232, 80, 880, 560, 6160, 48, 528, 336, 3696, 240, 2640, 1680, 18480,
     144, 1584, 1008, 11088, 720, 7920, 5040, 55440, 32, 352, 224, 2464, 160, 1760, 1120, 12320,
     96, 1056, 672, 7392, 480, 5280, 3360, 36960, 288, 3168, 2016, 22176, 1440, 15840, 10080, 110880] := by decide +kernel
  rw [hlist] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem floorSum_succ (n : ℕ) :
    floorSum weights (n + 1) =
      floorSum weights n + stepValue ((n + 1).gcd 110880) := by
  rw [stepValue_correct (Nat.gcd_dvd_right _ _)]
  exact floorSum_succ_of_dvd weights n 110880 weights_dvd

private def threshold (n : ℕ) : ℤ := if 1 ≤ n ∧ n < 120 then 1000 else 0

private def inspectInt (value : ℤ) (f : ℤ → Bool) : Bool :=
  match value with
  | .ofNat n => f (.ofNat n)
  | .negSucc n => f (.negSucc n)

private theorem inspectInt_eq (value : ℤ) (f : ℤ → Bool) : inspectInt value f = f value := by
  cases value <;> rfl

private def checkBlock : ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, value, ending => decide (value = ending)
  | len + 1, n, value, ending => inspectInt value fun value =>
    (decide (threshold n ≤ value) && decide (value ≤ 39923)) &&
      checkBlock len (n + 1) (value + stepValue ((n + 1).gcd 110880)) ending

private def BlockBound (start len : ℕ) (initial ending : ℤ) : Prop :=
  floorSum weights start = initial →
    (∀ i : ℕ, i < len → threshold (start + i) ≤ floorSum weights (start + i) ∧
      floorSum weights (start + i) ≤ 39923) ∧
      floorSum weights (start + len) = ending

private theorem checkBlock_sound {len start : ℕ} {initial ending : ℤ}
    (h : checkBlock len start initial ending = true) :
    BlockBound start len initial ending := by
  induction len generalizing start initial with
  | zero =>
    intro hi
    have he : initial = ending := of_decide_eq_true h
    simpa [he] using hi
  | succ len ih =>
    intro hi
    simp only [checkBlock, inspectInt_eq] at h
    obtain ⟨hboth, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hfirst, hupper⟩ := Bool.and_eq_true_iff.mp hboth
    have hnext := ih hrest (by rw [floorSum_succ, hi])
    constructor
    · intro i hilt
      cases i with
      | zero =>
        simp only [Nat.add_zero, hi]
        exact ⟨of_decide_eq_true hfirst, of_decide_eq_true hupper⟩
      | succ i =>
        rw [show start + (i + 1) = start + 1 + i by omega]
        exact hnext.1 i (by omega)
    · rw [show start + (len + 1) = start + 1 + len by omega]
      exact hnext.2

private theorem blockBound_append {start len next : ℕ} {initial middle ending : ℤ}
    (first : BlockBound start len initial middle)
    (second : BlockBound (start + len) next middle ending) :
    BlockBound start (len + next) initial ending := by
  intro hi
  obtain ⟨hfirst, hmiddle⟩ := first hi
  obtain ⟨hsecond, hending⟩ := second hmiddle
  refine ⟨fun i hil ↦ ?_, by simpa [Nat.add_assoc] using hending⟩
  by_cases h : i < len
  · exact hfirst i h
  · have heq : start + len + (i - len) = start + i := by omega
    simpa only [heq] using hsecond (i - len) (by omega)

-- Each block is checked in the kernel with its initial and final floor sums.

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem half_residues : BlockBound 0 55440 0 16146 :=
  (blockBound_append
  (blockBound_append
    (blockBound_append
      (blockBound_append
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 0 128 0 0 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 128 128 0 0 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 256 128 0 4000 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 384 128 4000 3000 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 512 128 3000 1000 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 640 128 1000 2001 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 768 128 2001 1001 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 896 128 1001 1001 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 1024 128 1001 2251 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 1152 128 2251 1001 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 1280 128 1001 2002 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 1408 128 2002 5002 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 1536 128 5002 3002 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 1664 128 3002 4438 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 1792 128 4438 5262 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 1920 128 5262 3002 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 2048 128 3002 5248 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 2176 128 5248 3 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 2304 128 3 2003 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 2432 128 2003 4248 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 2560 128 4248 1263 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 2688 128 1263 3254 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 2816 128 3254 7759 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 2944 128 7759 10009 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 3072 128 10009 6245 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 3200 128 6245 2005 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 3328 128 2005 1005 from checkBlock_sound (by decide +kernel)))))))
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 3456 128 1005 4510 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 3584 128 4510 5251 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 3712 128 5251 1006 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 3840 128 1006 4265 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 3968 128 4265 3510 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 4096 128 3510 8266 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 4224 128 8266 1761 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 4352 128 1761 2271 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 4480 128 2271 4026 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 4608 128 4026 5840 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 4736 128 5840 3007 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 4864 128 3007 2007 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 4992 128 2007 10061 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 5120 128 10061 4571 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 5248 128 4571 2008 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 5376 128 2008 2008 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 5504 128 2008 1009 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 5632 128 1009 5519 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 5760 128 5519 2259 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 5888 128 2259 12009 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 6016 128 12009 13009 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 6144 128 13009 4245 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 6272 128 4245 4010 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 6400 128 4010 7824 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 6528 128 7824 2069 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 6656 128 2069 5324 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 6784 128 5324 6324 from checkBlock_sound (by decide +kernel))))))))
      (blockBound_append
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 6912 128 6324 11330 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 7040 128 11330 7580 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 7168 128 7580 9090 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 7296 128 9090 6585 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 7424 128 6585 5845 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 7552 128 5845 7012 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 7680 128 7012 3012 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 7808 128 3012 3066 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 7936 128 3066 6066 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 8064 128 6066 5311 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 8192 128 5311 1072 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 8320 128 1072 4508 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 8448 128 4508 5013 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 8576 128 5013 2773 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 8704 128 2773 5773 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 8832 128 5773 263 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 8960 128 263 6180 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 9088 128 6180 1190 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 9216 128 1190 2446 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 9344 128 2446 6015 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 9472 128 6015 4275 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 9600 128 4275 8016 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 9728 128 8016 5516 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 9856 128 5516 14761 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 9984 128 14761 8683 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 10112 128 8683 14683 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 10240 128 14683 16928 from checkBlock_sound (by decide +kernel)))))))
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 10368 128 16928 12683 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 10496 128 12683 16370 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 10624 128 16370 16875 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 10752 128 16875 15444 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 10880 128 15444 16694 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 11008 128 16694 10126 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 11136 128 10126 3876 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 11264 128 3876 5631 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 11392 128 5631 3896 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 11520 128 3896 6651 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 11648 128 6651 8837 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 11776 128 8837 5523 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 11904 128 5523 6263 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 12032 128 6263 8018 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 12160 128 8018 14597 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 12288 128 14597 7259 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 12416 128 7259 2020 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 12544 128 2020 4530 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 12672 128 4530 6020 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 12800 128 6020 8510 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 12928 128 8510 16089 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 13056 128 16089 15021 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 13184 128 15021 14286 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 13312 128 14286 17281 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 13440 128 17281 13771 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 13568 128 13771 19340 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 13696 128 19340 17095 from checkBlock_sound (by decide +kernel)))))))))
    (blockBound_append
      (blockBound_append
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 13824 128 17095 5356 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 13952 128 5356 5601 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 14080 128 5601 5351 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 14208 128 5351 9341 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 14336 128 9341 2851 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 14464 128 2851 5023 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 14592 128 5023 2283 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 14720 128 2283 3788 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 14848 128 3788 3283 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 14976 128 3283 1023 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 15104 128 1023 8097 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 15232 128 8097 9343 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 15360 128 9343 7824 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 15488 128 7824 14824 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 15616 128 14824 15829 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 15744 128 15829 10717 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 15872 128 10717 11389 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 16000 128 11389 12894 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 16128 128 12894 21399 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 16256 128 21399 18649 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 16384 128 18649 16164 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 16512 128 16164 18469 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 16640 128 18469 13219 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 16768 128 13219 16219 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 16896 128 16219 11219 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 17024 128 11219 8479 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 17152 128 8479 7739 from checkBlock_sound (by decide +kernel)))))))
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 17280 128 7739 9984 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 17408 128 9984 15479 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 17536 128 15479 18729 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 17664 128 18729 14729 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 17792 128 14729 16224 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 17920 128 16224 17299 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 18048 128 17299 14289 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 18176 128 14289 16289 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 18304 128 16289 9044 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 18432 128 9044 16824 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 18560 128 16824 16834 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 18688 128 16834 19006 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 18816 128 19006 18746 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 18944 128 18746 10761 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 19072 128 10761 9766 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 19200 128 9766 2271 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 19328 128 2271 5601 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 19456 128 5601 13601 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 19584 128 13601 11841 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 19712 128 11841 16855 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 19840 128 16855 11850 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 19968 128 11850 8360 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 20096 128 8360 6459 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 20224 128 6459 9283 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 20352 128 9283 2533 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 20480 128 2533 2783 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 20608 128 2783 1278 from checkBlock_sound (by decide +kernel))))))))
      (blockBound_append
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 20736 128 1278 11284 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 20864 128 11284 16113 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 20992 128 16113 10550 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 21120 128 10550 8290 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 21248 128 8290 7540 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 21376 128 7540 14212 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 21504 128 14212 10438 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 21632 128 10438 15188 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 21760 128 15188 27119 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 21888 128 27119 20364 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 22016 128 20364 21364 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 22144 128 21364 28350 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 22272 128 28350 26674 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 22400 128 26674 23169 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 22528 128 23169 19429 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 22656 128 19429 23914 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 22784 128 23914 27831 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 22912 128 27831 25581 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 23040 128 25581 30400 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 23168 128 30400 23155 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 23296 128 23155 22415 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 23424 128 22415 27150 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 23552 128 27150 25901 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 23680 128 25901 30450 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 23808 128 30450 31450 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 23936 128 31450 33029 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 24064 128 33029 37779 from checkBlock_sound (by decide +kernel)))))))
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 24192 128 37779 32534 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 24320 128 32534 30299 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 24448 128 30299 29054 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 24576 128 29054 21471 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 24704 128 21471 27721 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 24832 128 27721 25232 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 24960 128 25232 18217 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 25088 128 18217 18286 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 25216 128 18286 17051 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 25344 128 17051 20051 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 25472 128 20051 15806 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 25600 128 15806 19478 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 25728 128 19478 23468 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 25856 128 23468 8150 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 25984 128 8150 16150 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 26112 128 16150 12900 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 26240 128 12900 15391 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 26368 128 15391 12078 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 26496 128 12078 11828 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 26624 128 11828 24892 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 26752 128 24892 29637 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 26880 128 29637 24887 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 27008 128 24887 26824 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 27136 128 26824 25824 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 27264 128 25824 24579 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 27392 128 24579 26824 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 27520 128 26824 20579 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 27648 128 20579 18281 from checkBlock_sound (by decide +kernel))))))))))
  (blockBound_append
    (blockBound_append
      (blockBound_append
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 27776 128 18281 16281 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 27904 128 16281 18781 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 28032 128 18781 22100 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 28160 128 22100 19100 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 28288 128 19100 20287 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 28416 128 20287 14052 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 28544 128 14052 22483 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 28672 128 22483 27733 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 28800 128 27733 29483 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 28928 128 29483 31743 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 29056 128 31743 28994 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 29184 128 28994 25989 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 29312 128 25989 24989 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 29440 128 24989 20068 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 29568 128 20068 22053 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 29696 128 22053 23725 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 29824 128 23725 23480 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 29952 128 23480 27480 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 30080 128 27480 27730 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 30208 128 27730 20652 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 30336 128 20652 16637 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 30464 128 16637 13148 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 30592 128 13148 15153 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 30720 128 15153 3717 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 30848 128 3717 7286 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 30976 128 7286 6801 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 31104 128 6801 2051 from checkBlock_sound (by decide +kernel)))))))
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 31232 128 2051 2806 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 31360 128 2806 7385 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 31488 128 7385 5385 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 31616 128 5385 2028 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 31744 128 2028 2778 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 31872 128 2778 13200 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 32000 128 13200 9210 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 32128 128 9210 4210 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 32256 128 4210 12029 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 32384 128 12029 11598 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 32512 128 11598 12515 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 32640 128 12515 6755 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 32768 128 6755 6015 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 32896 128 6015 6510 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 33024 128 6510 4015 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 33152 128 4015 7452 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 33280 128 7452 7452 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 33408 128 7452 4697 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 33536 128 4697 12942 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 33664 128 12942 11447 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 33792 128 11447 13487 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 33920 128 13487 10159 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 34048 128 10159 16404 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 34176 128 16404 16144 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 34304 128 16144 19154 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 34432 128 19154 16919 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 34560 128 16919 23925 from checkBlock_sound (by decide +kernel))))))))
      (blockBound_append
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 34688 128 23925 23425 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 34816 128 23425 23190 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 34944 128 23190 14440 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 35072 128 14440 10264 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 35200 128 10264 20838 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 35328 128 20838 17265 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 35456 128 17265 15510 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 35584 128 15510 17274 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 35712 128 17274 16769 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 35840 128 16769 21524 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 35968 128 21524 17040 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 36096 128 17040 19040 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 36224 128 19040 19550 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 36352 128 19550 18045 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 36480 128 18045 13785 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 36608 128 13785 20526 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 36736 128 20526 20781 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 36864 128 20781 24228 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 36992 128 24228 17983 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 37120 128 17983 18983 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 37248 128 18983 18973 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 37376 128 18973 20479 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 37504 128 20479 29969 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 37632 128 29969 28969 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 37760 128 28969 31219 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 37888 128 31219 31229 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 38016 128 31229 31479 from checkBlock_sound (by decide +kernel)))))))
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 38144 128 31479 37803 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 38272 128 37803 30803 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 38400 128 30803 29063 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 38528 128 29063 32994 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 38656 128 32994 35744 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 38784 128 35744 31235 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 38912 128 31235 29750 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 39040 128 29750 20755 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 39168 128 20755 21265 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 39296 128 21265 20520 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 39424 128 20520 23192 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 39552 128 23192 19986 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 39680 128 19986 19986 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 39808 128 19986 27986 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 39936 128 27986 25467 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 40064 128 25467 23467 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 40192 128 23467 21395 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 40320 128 21395 18135 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 40448 128 18135 24380 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 40576 128 24380 21552 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 40704 128 21552 21812 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 40832 128 21812 19729 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 40960 128 19729 15303 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 41088 128 15303 15808 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 41216 128 15808 11558 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 41344 128 11558 6808 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 41472 128 6808 1069 from checkBlock_sound (by decide +kernel)))))))))
    (blockBound_append
      (blockBound_append
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 41600 128 1069 4069 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 41728 128 4069 4824 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 41856 128 4824 7064 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 41984 128 7064 6745 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 42112 128 6745 6437 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 42240 128 6437 3109 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 42368 128 3109 11938 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 42496 128 11938 13012 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 42624 128 13012 12747 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 42752 128 12747 15742 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 42880 128 15742 13503 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 43008 128 13503 9312 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 43136 128 9312 9077 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 43264 128 9077 11587 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 43392 128 11587 8327 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 43520 128 8327 5341 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 43648 128 5341 2763 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 43776 128 2763 12513 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 43904 128 12513 19342 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 44032 128 19342 11347 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 44160 128 11347 11092 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 44288 128 11092 11073 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 44416 128 11073 15073 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 44544 128 15073 9078 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 44672 128 9078 10588 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 44800 128 10588 13848 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 44928 128 13848 11603 from checkBlock_sound (by decide +kernel)))))))
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 45056 128 11603 13848 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 45184 128 13848 14848 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 45312 128 14848 15672 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 45440 128 15672 15672 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 45568 128 15672 14667 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 45696 128 14667 14408 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 45824 128 14408 16158 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 45952 128 16158 20913 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 46080 128 20913 18169 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 46208 128 18169 19179 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 46336 128 19179 21851 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 46464 128 21851 21336 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 46592 128 21336 18336 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 46720 128 18336 23900 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 46848 128 23900 19165 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 46976 128 19165 28160 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 47104 128 28160 23921 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 47232 128 23921 26166 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 47360 128 26166 24166 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 47488 128 24166 26309 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 47616 128 26309 21309 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 47744 128 21309 23981 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 47872 128 23981 24736 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 48000 128 24736 13648 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 48128 128 13648 16977 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 48256 128 16977 17227 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 48384 128 17227 17233 from checkBlock_sound (by decide +kernel))))))))
      (blockBound_append
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 48512 128 17233 13988 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 48640 128 13988 13929 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 48768 128 13929 12419 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (show BlockBound 48896 128 12419 13174 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 49024 128 13174 17424 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 49152 128 17424 8513 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 49280 128 8513 7513 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 49408 128 7513 5263 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 49536 128 5263 2268 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 49664 128 2268 6082 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 49792 128 6082 2078 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 49920 128 2078 8078 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 50048 128 8078 2843 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 50176 128 2843 6598 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 50304 128 6598 6765 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 50432 128 6765 5755 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 50560 128 5755 3437 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 50688 128 3437 6187 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 50816 128 6187 3006 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 50944 128 3006 8251 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 51072 128 8251 8080 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 51200 128 8080 9821 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 51328 128 9821 8066 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 51456 128 8066 3330 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 51584 128 3330 4085 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 51712 128 4085 4595 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 51840 128 4595 7100 from checkBlock_sound (by decide +kernel)))))))
        (blockBound_append
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 51968 128 7100 12786 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 52096 128 12786 10546 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 52224 128 10546 7796 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 52352 128 7796 8517 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 52480 128 8517 18836 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 52608 128 18836 12092 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 52736 128 12092 9519 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 52864 128 9519 9769 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 52992 128 9769 12769 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 53120 128 12769 18764 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 53248 128 18764 18196 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 53376 128 18196 23196 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 53504 128 23196 22760 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 53632 128 22760 23510 from checkBlock_sound (by decide +kernel))))))
          (blockBound_append
            (blockBound_append
              (blockBound_append
                (show BlockBound 53760 128 23510 20025 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 53888 128 20025 23839 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 54016 128 23839 21840 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 54144 128 21840 17850 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 54272 128 17850 27830 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 54400 128 27830 31830 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 54528 128 31830 37830 from checkBlock_sound (by decide +kernel)))))
            (blockBound_append
              (blockBound_append
                (show BlockBound 54656 128 37830 29017 from checkBlock_sound (by decide +kernel))
                (blockBound_append
                  (show BlockBound 54784 128 29017 26777 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 54912 128 26777 27777 from checkBlock_sound (by decide +kernel))))
              (blockBound_append
                (blockBound_append
                  (show BlockBound 55040 128 27777 23777 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 55168 128 23777 22777 from checkBlock_sound (by decide +kernel)))
                (blockBound_append
                  (show BlockBound 55296 128 22777 22777 from checkBlock_sound (by decide +kernel))
                  (show BlockBound 55424 16 22777 16146 from checkBlock_sound (by decide +kernel)))))))))))

private theorem floorSum_zero : floorSum weights 0 = 0 := by decide +kernel

private theorem floorSum_period : floorSum weights 110880 = 0 := by decide +kernel

private theorem weights_sum : (weights.map Prod.snd).sum = -39923 := by decide +kernel

-- The two reflected residues have complementary quotients for every divisor.
private theorem div_reflect {n d M : ℕ} (hn : n < M) (hd : d ∣ M) (hd0 : 0 < d) :
    n / d + (M - 1 - n) / d + 1 = M / d := by
  let q := n / d
  let r := n % d
  let m := M / d
  have hnq : r + d * q = n := Nat.mod_add_div n d
  have hr : r < d := Nat.mod_lt n hd0
  have hm : d * m = M := Nat.mul_div_cancel' hd
  have hq : q < m := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left d h
    omega
  have he : d * (m - 1 - q) + d * q + d = M := by
    calc
      _ = d * ((m - 1 - q) + q + 1) := by ring
      _ = d * m := by congr 1; omega
      _ = M := hm
  have heq : M - 1 - n = d * (m - 1 - q) + (d - 1 - r) := by omega
  change q + (M - 1 - n) / d + 1 = m
  rw [heq, Nat.add_comm (d * (m - 1 - q)), Nat.add_mul_div_left _ _ hd0,
    Nat.div_eq_of_lt (by omega : d - 1 - r < d), zero_add]
  omega

private theorem floorSum_reflect (w : List (ℕ × ℤ)) {n M : ℕ} (hn : n < M)
    (hw : ∀ p ∈ w, p.1 ∣ M ∧ 0 < p.1) :
    floorSum w n + floorSum w (M - 1 - n) + (w.map Prod.snd).sum = floorSum w M := by
  induction w with
  | nil => simp [floorSum]
  | cons p w ih =>
    have hp := hw p (List.mem_cons_self ..)
    have he : (↑(n / p.1) : ℤ) + ↑((M - 1 - n) / p.1) + 1 = ↑(M / p.1) := by
      exact_mod_cast div_reflect hn hp.1 hp.2
    have hterm :
        p.2 * ((n / p.1 : ℕ) : ℤ) + p.2 * (((M - 1 - n) / p.1 : ℕ) : ℤ) + p.2 =
          p.2 * ((M / p.1 : ℕ) : ℤ) := by
      calc
        _ = p.2 * ((↑(n / p.1) : ℤ) + ↑((M - 1 - n) / p.1) + 1) := by ring
        _ = _ := by rw [he]
    have htail := ih (fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
    simp only [floorSum, List.map_cons, List.sum_cons] at htail ⊢
    omega

private theorem floor_bound_residue (n : ℕ) (hn : n < 110880) :
    threshold n ≤ floorSum weights n := by
  by_cases hf : n < 55440
  · simpa only [Nat.zero_add] using ((half_residues floorSum_zero).1 n hf).1
  · have hnr : 110880 - 1 - n < 55440 := by omega
    have hupper := ((half_residues floorSum_zero).1 _ hnr).2
    simp only [Nat.zero_add] at hupper
    have he := floorSum_reflect weights hn (fun p hp ↦ ⟨weights_dvd p hp, weights_pos p hp⟩)
    rw [floorSum_period, weights_sum] at he
    have hz : threshold n = 0 := by unfold threshold; split <;> omega
    rw [hz]
    omega

private theorem floor_bound (n : ℕ) : threshold n ≤ floorSum weights n := by
  have hsmall := floor_bound_residue (n % 110880) (Nat.mod_lt _ (by decide))
  have hp := floorSum_add_period_of_dvd weights (n % 110880) 110880 (n / 110880)
    (fun p hp ↦ ⟨weights_dvd p hp, weights_pos p hp⟩)
  rw [Nat.mod_add_div, floorSum_period, zero_mul, add_zero] at hp
  rw [← hp] at hsmall
  by_cases hn : n < 110880
  · simpa only [Nat.mod_eq_of_lt hn] using hsmall
  · have hzero : threshold n = 0 := by unfold threshold; split <;> omega
    rw [hzero]
    exact (by unfold threshold; split <;> decide : 0 ≤ threshold (n % 110880)) |>.trans hsmall

private noncomputable def logFactorial (n : ℕ) : ℝ := Real.log (n.factorial : ℝ)

private theorem logFactorial_succ (n : ℕ) :
    logFactorial (n + 1) = Real.log ((n : ℝ) + 1) + logFactorial n := by
  simp only [logFactorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  exact Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero n)

private theorem logFactorial_eq_sum_log (n : ℕ) :
    logFactorial n = ∑ k ∈ Ioc 0 n, Real.log (k : ℝ) := by
  induction n with
  | zero => simp [logFactorial]
  | succ n ih =>
    rw [logFactorial_succ, ih, ← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n),
      sum_insert (by simp)]
    simp

private theorem logFactorial_eq_sum_mangoldt (n : ℕ) :
    logFactorial n = ∑ k ∈ Ioc 0 n, (n / k : ℕ) * Λ k := by
  rw [logFactorial_eq_sum_log]
  calc
    _ = ∑ j ∈ Ioc 0 n, ∑ k ∈ (Ioc 0 n).filter (· ∣ j), Λ k := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' := mem_Ioc.mp hj
      have hd : j.divisors = (Ioc 0 n).filter (· ∣ j) := by
        ext k
        simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
        constructor
        · rintro ⟨h, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h hj'.1, (Nat.le_of_dvd hj'.1 h).trans hj'.2⟩, h⟩
        · rintro ⟨_, h⟩
          exact ⟨h, hj'.1.ne'⟩
      rw [← hd, ArithmeticFunction.vonMangoldt_sum]
    _ = ∑ k ∈ Ioc 0 n, (n / k : ℕ) * Λ k := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]

private theorem logFactorial_div (n d : ℕ) :
    logFactorial (n / d) = ∑ k ∈ Ioc 0 n, ((n / k / d : ℕ) : ℝ) * Λ k := by
  rw [logFactorial_eq_sum_mangoldt]
  refine sum_subset (fun k hk ↦ mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,
    (mem_Ioc.mp hk).2.trans (Nat.div_le_self _ _)⟩) ?_ |>.trans ?_
  · intro k hk hk'
    have h : n / d < k := by
      simpa [(mem_Ioc.mp hk).1] using hk'
    rw [Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.div_eq_of_lt h, Nat.cast_zero, zero_mul]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d k]

private theorem psi_sub_le_logFactorials
    (weights : List (ℕ × ℤ)) {scale cutoff : ℕ}
    (hcutoff : 0 < cutoff)
    (hfloor : ∀ n : ℕ,
      (if 1 ≤ n ∧ n < cutoff then (scale : ℤ) else 0) ≤ floorSum weights n) (n : ℕ) :
    (scale : ℝ) * (psi n - psi (n / cutoff : ℕ)) ≤
      (weights.map fun p => (p.2 : ℝ) * logFactorial (n / p.1)).sum := by
  have hsum (w : List (ℕ × ℤ)) :
      (w.map fun p => (p.2 : ℝ) * logFactorial (n / p.1)).sum =
        ∑ k ∈ Ioc 0 n, (floorSum w (n / k) : ℝ) * Λ k := by
    induction w with
    | nil => simp [floorSum]
    | cons p w ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [logFactorial_div, ih, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [floorSum, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
        Int.cast_natCast]
      ring
  rw [hsum, psi, psi]
  simp only [Nat.floor_natCast]
  have hsubset : Ioc 0 (n / cutoff) ⊆ Ioc 0 n := fun k hk ↦
    mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans (Nat.div_le_self _ _)⟩
  rw [← sum_sdiff hsubset]
  rw [add_sub_cancel_right, mul_sum]
  calc
    _ = ∑ k ∈ Ioc 0 n, (if 1 ≤ n / k ∧ n / k < cutoff then (scale : ℝ) else 0) * Λ k := by
      simp_rw [ite_mul, zero_mul, ← sum_filter]
      congr 1
      ext k
      simp only [mem_sdiff, mem_Ioc, mem_filter]
      constructor
      · rintro ⟨⟨hk, hkn⟩, h⟩
        exact ⟨⟨hk, hkn⟩, (Nat.le_div_iff_mul_le hk).2 (by simpa),
          (Nat.div_lt_iff_lt_mul hk).2 (by
            rw [mul_comm cutoff k, ← Nat.div_lt_iff_lt_mul hcutoff]
            exact lt_of_not_ge (fun hkc ↦ h ⟨hk, hkc⟩))⟩
      · rintro ⟨⟨hk, hkn⟩, _, h⟩
        exact ⟨⟨hk, hkn⟩, fun h' ↦ not_lt_of_ge
          ((Nat.le_div_iff_mul_le hk).2 (by
            simpa [mul_comm] using (Nat.le_div_iff_mul_le hcutoff).1 h'.2)) h⟩
    _ ≤ _ := by
      refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ ArithmeticFunction.vonMangoldt_nonneg
      exact_mod_cast hfloor (n / k)

private noncomputable def mainTerm (x : ℝ) : ℝ := x * Real.log x - x

private theorem mainTerm_sub {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) * Real.log x ≤ mainTerm y - mainTerm x ∧
      mainTerm y - mainTerm x ≤ (y - x) * Real.log y := by
  have hy : 0 < y := hx.trans_le hxy
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne', div_sub_one hy.ne', le_div_iff₀ hy] at h₁
  rw [Real.log_div hy.ne' hx.ne', div_sub_one hx.ne', le_div_iff₀ hx] at h₂
  unfold mainTerm
  constructor <;> nlinarith only [h₁, h₂]

private theorem logFactorial_approx (m : ℕ) (hm : 1 ≤ m) :
    mainTerm m + 1 ≤ logFactorial m ∧ logFactorial m ≤ mainTerm m + 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [mainTerm, logFactorial]
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := mainTerm_sub hn' (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    rw [add_sub_cancel_left, one_mul, one_mul] at h
    rw [logFactorial_succ, Nat.cast_succ]
    constructor <;> linarith only [ih.1, ih.2, h.1, h.2]

private theorem logFactorial_div_approx {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    |logFactorial (n / d) - mainTerm ((n : ℝ) / d)| ≤ 1 + Real.log n := by
  have hm : 1 ≤ n / d := Nat.le_div_iff_mul_le hd |>.2 (by simpa)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn' : 0 < (n : ℝ) := hd'.trans_le (by exact_mod_cast hdn)
  have hm' : 0 < (↑(n / d) : ℝ) := by exact_mod_cast hm
  have hlo : (↑(n / d) : ℝ) ≤ (n : ℝ) / d := by
    rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self n d
  have hhi : (n : ℝ) / d < (↑(n / d) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd']
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self (n / d))
  have hr : (n : ℝ) / d ≤ n := div_le_self hn'.le (by exact_mod_cast hd)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hd.trans_le hdn)
  have hlog₁ : Real.log (↑(n / d) : ℝ) ≤ Real.log n :=
    Real.log_le_log hm' (hlo.trans hr)
  have hlog₂ : Real.log ((n : ℝ) / d) ≤ Real.log n := Real.log_le_log (div_pos hn' hd') hr
  have hlog₀ : 0 ≤ Real.log (↑(n / d) : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  rcases mainTerm_sub hm' hlo with ⟨hle, hge⟩
  rcases logFactorial_approx (n / d) hm with ⟨hf₁, hf₂⟩
  have ha : 0 ≤ ((n : ℝ) / d - (↑(n / d) : ℝ)) * Real.log (↑(n / d) : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hlo) hlog₀
  have hb : ((n : ℝ) / d - (↑(n / d) : ℝ)) * Real.log ((n : ℝ) / d) ≤ Real.log n := by
    calc
      _ ≤ ((n : ℝ) / d - (↑(n / d) : ℝ)) * Real.log n :=
        mul_le_mul_of_nonneg_left hlog₂ (sub_nonneg.mpr hlo)
      _ ≤ 1 * Real.log n := mul_le_mul_of_nonneg_right (by linarith) hlog
      _ = _ := one_mul _
  exact abs_le.mpr ⟨by linarith, by linarith⟩


private noncomputable def totalWeight (w : List (ℕ × ℤ)) : ℝ :=
  (w.map fun p => ((p.2.natAbs : ℕ) : ℝ)).sum

private theorem weighted_logFactorial_le (w : List (ℕ × ℤ)) {n : ℕ} (hn : 0 < n)
    (hw : ∀ p ∈ w, 0 < p.1 ∧ p.1 ≤ n) :
    (w.map fun p => (p.2 : ℝ) * logFactorial (n / p.1)).sum ≤
      (w.map fun p => (p.2 : ℝ) / p.1).sum * mainTerm n +
        slope w * n + totalWeight w * (1 + Real.log n) := by
  induction w with
  | nil => simp [slope, totalWeight]
  | cons p w ih =>
    have hp := hw p (List.mem_cons_self ..)
    have hd : 0 < (p.1 : ℝ) := by exact_mod_cast hp.1
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hdif := logFactorial_div_approx hp.1 hp.2
    have hmul : (p.2 : ℝ) * (logFactorial (n / p.1) - mainTerm ((n : ℝ) / p.1)) ≤
        (p.2.natAbs : ℝ) * (1 + Real.log n) := by
      calc
        _ ≤ |(p.2 : ℝ) * (logFactorial (n / p.1) - mainTerm ((n : ℝ) / p.1))| :=
          le_abs_self _
        _ = (p.2.natAbs : ℝ) * |logFactorial (n / p.1) - mainTerm ((n : ℝ) / p.1)| := by
          rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_left hdif (by positivity)
    have hmain : (p.2 : ℝ) * mainTerm ((n : ℝ) / p.1) =
        (p.2 : ℝ) / p.1 * mainTerm n - ((p.2 : ℝ) / p.1 * Real.log p.1) * n := by
      rw [mainTerm, Real.log_div hn'.ne' hd.ne', mainTerm]
      ring
    have htail := ih (fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
    unfold slope totalWeight at htail ⊢
    simp only [List.map_cons, List.sum_cons]
    linarith only [hmul, hmain, htail]

private theorem log_two_lt : Real.log 2 < 0.69316 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (0.69316 : ℝ)) 14)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem log_three_lt : Real.log 3 < 1.09863 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1.09863 : ℝ)) 14)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem log_five_lt : Real.log 5 < 1.60946 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1.60946 : ℝ)) 14)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem log_seven_lt : Real.log 7 < 1.946 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1.946 : ℝ)) 14)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem log_eleven_lt : Real.log 11 < 2.398 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (2.398 : ℝ)) 14)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem log_two_lower : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at h
  exact h

private theorem psi_le_with_log_error (weights : List (ℕ × ℤ))
    (hw : ∀ p ∈ weights, 0 < p.1 ∧ p.1 ≤ 10000000)
    (hbalance : (weights.map fun p => (p.2 : ℝ) / p.1).sum = 0)
    (hfloor : ∀ n : ℕ,
      (if 1 ≤ n ∧ n < 120 then (1000 : ℤ) else 0) ≤ floorSum weights n)
    (hslope : slope weights < 1028)
    (htotal : totalWeight weights ≤ 373000) :
    ∀ x : ℝ, 1 ≤ x → psi x ≤ 1.038 * x + 1000000000 * Real.log x := by
  have hlog10 : Real.log 10 < 2.31 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt, log_five_lt]
  have hlogT : Real.log 10000000 ≤ 17 := by
    rw [show (10000000 : ℝ) = 10 ^ (7 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith only [hlog10]
  have hlarge : ∀ n : ℕ, 10000000 ≤ n →
      psi n ≤ psi (n / 120 : ℕ) + 1.038 * (1 - 1 / 120) * n := by
    intro n hn
    have hn' : (10000000 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : 0 < (n : ℝ) := by linarith only [hn']
    have hbound := weighted_logFactorial_le weights (by omega : 0 < n)
      (fun p hp ↦ ⟨(hw p hp).1, (hw p hp).2.trans hn⟩)
    rw [hbalance, zero_mul, zero_add] at hbound
    have hstep := psi_sub_le_logFactorials weights (by norm_num : 0 < 120) hfloor n
    push_cast at hstep
    have hlogN := Real.log_le_sub_one_of_pos (div_pos hnpos (by norm_num : (0 : ℝ) < 10000000))
    rw [Real.log_div hnpos.ne' (by norm_num)] at hlogN
    have hlogN' : 1 + Real.log (n : ℝ) ≤ (18 / 10000000 : ℝ) * n := by
      linarith only [hlogN, hlogT, hn']
    have hnonneg : 0 ≤ 1 + Real.log (n : ℝ) := by
      linarith [Real.log_nonneg (show 1 ≤ (n : ℝ) by linarith only [hn'])]
    have herror : totalWeight weights * (1 + Real.log (n : ℝ)) ≤ (0.6714 : ℝ) * n := by
      calc
        _ ≤ 373000 * (1 + Real.log (n : ℝ)) := mul_le_mul_of_nonneg_right htotal hnonneg
        _ ≤ 373000 * ((18 / 10000000 : ℝ) * n) := by gcongr
        _ = (0.6714 : ℝ) * n := by ring
    have hs := mul_le_mul_of_nonneg_right hslope.le hnpos.le
    norm_num at hstep ⊢
    linarith only [hstep, hbound, herror, hs, hnpos]
  have hnat : ∀ n : ℕ, psi n ≤ 1.038 * n + 170000000 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : 10000000 ≤ n
      · have hstep := hlarge n hn
        have hlt : n / 120 < n := Nat.div_lt_self (by omega) (by norm_num)
        have hbelow := ih (n / 120) hlt
        have hdiv : (↑(n / 120) : ℝ) ≤ (n : ℝ) / 120 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 120)]
          exact_mod_cast Nat.div_mul_le_self n 120
        linarith only [hstep, hbelow, hdiv]
      · by_cases hn0 : n = 0
        · subst n
          simp [psi]
        have hn' : (n : ℝ) ≤ 10000000 := by exact_mod_cast (by omega : n ≤ 10000000)
        have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
        have hgn := Real.log_le_log hnpos hn'
        have hf : psi n ≤ logFactorial n := by
          rw [psi, Nat.floor_natCast, logFactorial_eq_sum_mangoldt]
          refine sum_le_sum fun k hk ↦ ?_
          have hk' := mem_Ioc.mp hk
          have hq : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk'.1).2 (by simpa using hk'.2)
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (1 : ℝ) ≤ ↑(n / k))
              (ArithmeticFunction.vonMangoldt_nonneg (n := k))
        have hs : logFactorial n ≤ (n : ℝ) * 17 := by
          rw [logFactorial_eq_sum_log]
          calc
            _ ≤ ∑ _ ∈ Ioc 0 n, (17 : ℝ) := by
              refine sum_le_sum fun k hk ↦ ?_
              have hk' := mem_Ioc.mp hk
              exact (Real.log_le_log (by exact_mod_cast hk'.1)
                (by exact_mod_cast hk'.2)).trans (hgn.trans hlogT)
            _ = _ := by simp
        linarith only [hf, hs, hn', hnpos]
  intro x hx
  by_cases hsmall : x < 2
  · have hfloorx : ⌊x⌋₊ = 1 :=
      (Nat.floor_eq_iff (by positivity : (0 : ℝ) ≤ x)).2 ⟨by simpa using hx, by norm_num; exact hsmall⟩
    have hxpsi : psi x = 0 := by simp [psi, hfloorx]
    rw [hxpsi]
    have := Real.log_nonneg hx
    positivity
  · have hx0 : 0 ≤ x := by linarith only [hx]
    have hf := Nat.floor_le hx0
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (le_of_not_gt hsmall)
    have he : psi x = psi ⌊x⌋₊ := by simp [psi]
    rw [he]
    linarith only [hnat ⌊x⌋₊, hf, hlog, log_two_lower]


private theorem balance_append (u v : List (ℕ × ℤ)) :
    ((u ++ v).map fun p => (p.2 : ℝ) / p.1).sum =
      (u.map fun p => (p.2 : ℝ) / p.1).sum + (v.map fun p => (p.2 : ℝ) / p.1).sum := by
  rw [List.map_append, List.sum_append]

private theorem totalWeight_append (u v : List (ℕ × ℤ)) :
    totalWeight (u ++ v) = totalWeight u + totalWeight v := by
  simp only [totalWeight, List.map_append, List.sum_append]

private theorem slope_append (u v : List (ℕ × ℤ)) :
    slope (u ++ v) = slope u + slope v := by
  simp only [slope, List.map_append, List.sum_append, neg_add]

-- The decimal logarithm bounds above suffice after factoring each divisor.

private theorem log_4 : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_6 : Real.log 6 = 1 * Real.log 2 + 1 * Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_8 : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_4]
  ring

private theorem log_9 : Real.log 9 = 2 * Real.log 3 := by
  rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_10 : Real.log 10 = 1 * Real.log 2 + 1 * Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_12 : Real.log 12 = 2 * Real.log 2 + 1 * Real.log 3 := by
  rw [show (12 : ℝ) = 2 * 6 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_6]
  ring

private theorem log_14 : Real.log 14 = 1 * Real.log 2 + 1 * Real.log 7 := by
  rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_15 : Real.log 15 = 1 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_16 : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 * 8 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_8]
  ring

private theorem log_18 : Real.log 18 = 1 * Real.log 2 + 2 * Real.log 3 := by
  rw [show (18 : ℝ) = 2 * 9 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_9]
  ring

private theorem log_20 : Real.log 20 = 2 * Real.log 2 + 1 * Real.log 5 := by
  rw [show (20 : ℝ) = 2 * 10 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_10]
  ring

private theorem log_21 : Real.log 21 = 1 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_22 : Real.log 22 = 1 * Real.log 2 + 1 * Real.log 11 := by
  rw [show (22 : ℝ) = 2 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_24 : Real.log 24 = 3 * Real.log 2 + 1 * Real.log 3 := by
  rw [show (24 : ℝ) = 2 * 12 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_12]
  ring

private theorem log_28 : Real.log 28 = 2 * Real.log 2 + 1 * Real.log 7 := by
  rw [show (28 : ℝ) = 2 * 14 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_14]
  ring

private theorem log_30 : Real.log 30 = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 15 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_15]
  ring

private theorem log_32 : Real.log 32 = 5 * Real.log 2 := by
  rw [show (32 : ℝ) = 2 * 16 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_16]
  ring

private theorem log_33 : Real.log 33 = 1 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (33 : ℝ) = 3 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_35 : Real.log 35 = 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_36 : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
  rw [show (36 : ℝ) = 2 * 18 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_18]
  ring

private theorem log_40 : Real.log 40 = 3 * Real.log 2 + 1 * Real.log 5 := by
  rw [show (40 : ℝ) = 2 * 20 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_20]
  ring

private theorem log_42 : Real.log 42 = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (42 : ℝ) = 2 * 21 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_21]
  ring

private theorem log_44 : Real.log 44 = 2 * Real.log 2 + 1 * Real.log 11 := by
  rw [show (44 : ℝ) = 2 * 22 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_22]
  ring

private theorem log_45 : Real.log 45 = 2 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (45 : ℝ) = 3 * 15 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_15]
  ring

private theorem log_48 : Real.log 48 = 4 * Real.log 2 + 1 * Real.log 3 := by
  rw [show (48 : ℝ) = 2 * 24 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_24]
  ring

private theorem log_55 : Real.log 55 = 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (55 : ℝ) = 5 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_56 : Real.log 56 = 3 * Real.log 2 + 1 * Real.log 7 := by
  rw [show (56 : ℝ) = 2 * 28 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_28]
  ring

private theorem log_60 : Real.log 60 = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (60 : ℝ) = 2 * 30 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_30]
  ring

private theorem log_63 : Real.log 63 = 2 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (63 : ℝ) = 3 * 21 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_21]
  ring

private theorem log_66 : Real.log 66 = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (66 : ℝ) = 2 * 33 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_33]
  ring

private theorem log_70 : Real.log 70 = 1 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (70 : ℝ) = 2 * 35 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_35]
  ring

private theorem log_72 : Real.log 72 = 3 * Real.log 2 + 2 * Real.log 3 := by
  rw [show (72 : ℝ) = 2 * 36 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_36]
  ring

private theorem log_77 : Real.log 77 = 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (77 : ℝ) = 7 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_80 : Real.log 80 = 4 * Real.log 2 + 1 * Real.log 5 := by
  rw [show (80 : ℝ) = 2 * 40 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_40]
  ring

private theorem log_84 : Real.log 84 = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (84 : ℝ) = 2 * 42 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_42]
  ring

private theorem log_88 : Real.log 88 = 3 * Real.log 2 + 1 * Real.log 11 := by
  rw [show (88 : ℝ) = 2 * 44 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_44]
  ring

private theorem log_90 : Real.log 90 = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (90 : ℝ) = 2 * 45 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_45]
  ring

private theorem log_96 : Real.log 96 = 5 * Real.log 2 + 1 * Real.log 3 := by
  rw [show (96 : ℝ) = 2 * 48 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_48]
  ring

private theorem log_99 : Real.log 99 = 2 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (99 : ℝ) = 3 * 33 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_33]
  ring

private theorem log_105 : Real.log 105 = 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (105 : ℝ) = 3 * 35 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_35]
  ring

private theorem log_110 : Real.log 110 = 1 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (110 : ℝ) = 2 * 55 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_55]
  ring

private theorem log_112 : Real.log 112 = 4 * Real.log 2 + 1 * Real.log 7 := by
  rw [show (112 : ℝ) = 2 * 56 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_56]
  ring

private theorem log_120 : Real.log 120 = 3 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (120 : ℝ) = 2 * 60 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_60]
  ring

private theorem log_126 : Real.log 126 = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (126 : ℝ) = 2 * 63 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_63]
  ring

private theorem log_132 : Real.log 132 = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (132 : ℝ) = 2 * 66 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_66]
  ring

private theorem log_140 : Real.log 140 = 2 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (140 : ℝ) = 2 * 70 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_70]
  ring

private theorem log_144 : Real.log 144 = 4 * Real.log 2 + 2 * Real.log 3 := by
  rw [show (144 : ℝ) = 2 * 72 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_72]
  ring

private theorem log_154 : Real.log 154 = 1 * Real.log 2 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (154 : ℝ) = 2 * 77 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_77]
  ring

private theorem log_160 : Real.log 160 = 5 * Real.log 2 + 1 * Real.log 5 := by
  rw [show (160 : ℝ) = 2 * 80 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_80]
  ring

private theorem log_165 : Real.log 165 = 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (165 : ℝ) = 3 * 55 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_55]
  ring

private theorem log_168 : Real.log 168 = 3 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (168 : ℝ) = 2 * 84 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_84]
  ring

private theorem log_176 : Real.log 176 = 4 * Real.log 2 + 1 * Real.log 11 := by
  rw [show (176 : ℝ) = 2 * 88 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_88]
  ring

private theorem log_180 : Real.log 180 = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (180 : ℝ) = 2 * 90 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_90]
  ring

private theorem log_198 : Real.log 198 = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (198 : ℝ) = 2 * 99 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_99]
  ring

private theorem log_210 : Real.log 210 = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (210 : ℝ) = 2 * 105 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_105]
  ring

private theorem log_220 : Real.log 220 = 2 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (220 : ℝ) = 2 * 110 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_110]
  ring

private theorem log_224 : Real.log 224 = 5 * Real.log 2 + 1 * Real.log 7 := by
  rw [show (224 : ℝ) = 2 * 112 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_112]
  ring

private theorem log_231 : Real.log 231 = 1 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (231 : ℝ) = 3 * 77 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_77]
  ring

private theorem log_240 : Real.log 240 = 4 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (240 : ℝ) = 2 * 120 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_120]
  ring

private theorem log_252 : Real.log 252 = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (252 : ℝ) = 2 * 126 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_126]
  ring

private theorem log_264 : Real.log 264 = 3 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (264 : ℝ) = 2 * 132 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_132]
  ring

private theorem log_280 : Real.log 280 = 3 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (280 : ℝ) = 2 * 140 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_140]
  ring

private theorem log_288 : Real.log 288 = 5 * Real.log 2 + 2 * Real.log 3 := by
  rw [show (288 : ℝ) = 2 * 144 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_144]
  ring

private theorem log_308 : Real.log 308 = 2 * Real.log 2 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (308 : ℝ) = 2 * 154 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_154]
  ring

private theorem log_315 : Real.log 315 = 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (315 : ℝ) = 3 * 105 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_105]
  ring

private theorem log_330 : Real.log 330 = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (330 : ℝ) = 2 * 165 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_165]
  ring

private theorem log_336 : Real.log 336 = 4 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (336 : ℝ) = 2 * 168 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_168]
  ring

private theorem log_352 : Real.log 352 = 5 * Real.log 2 + 1 * Real.log 11 := by
  rw [show (352 : ℝ) = 2 * 176 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_176]
  ring

private theorem log_360 : Real.log 360 = 3 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (360 : ℝ) = 2 * 180 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_180]
  ring

private theorem log_385 : Real.log 385 = 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (385 : ℝ) = 5 * 77 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_77]
  ring

private theorem log_396 : Real.log 396 = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (396 : ℝ) = 2 * 198 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_198]
  ring

private theorem log_420 : Real.log 420 = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (420 : ℝ) = 2 * 210 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_210]
  ring

private theorem log_440 : Real.log 440 = 3 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (440 : ℝ) = 2 * 220 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_220]
  ring

private theorem log_462 : Real.log 462 = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (462 : ℝ) = 2 * 231 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_231]
  ring

private theorem log_480 : Real.log 480 = 5 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (480 : ℝ) = 2 * 240 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_240]
  ring

private theorem log_495 : Real.log 495 = 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (495 : ℝ) = 3 * 165 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_165]
  ring

private theorem log_504 : Real.log 504 = 3 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (504 : ℝ) = 2 * 252 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_252]
  ring

private theorem log_528 : Real.log 528 = 4 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (528 : ℝ) = 2 * 264 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_264]
  ring

private theorem log_560 : Real.log 560 = 4 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (560 : ℝ) = 2 * 280 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_280]
  ring

private theorem log_616 : Real.log 616 = 3 * Real.log 2 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (616 : ℝ) = 2 * 308 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_308]
  ring

private theorem log_630 : Real.log 630 = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (630 : ℝ) = 2 * 315 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_315]
  ring

private theorem log_660 : Real.log 660 = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (660 : ℝ) = 2 * 330 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_330]
  ring

private theorem log_672 : Real.log 672 = 5 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (672 : ℝ) = 2 * 336 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_336]
  ring

private theorem log_693 : Real.log 693 = 2 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (693 : ℝ) = 3 * 231 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_231]
  ring

private theorem log_720 : Real.log 720 = 4 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (720 : ℝ) = 2 * 360 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_360]
  ring

private theorem log_770 : Real.log 770 = 1 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (770 : ℝ) = 2 * 385 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_385]
  ring

private theorem log_792 : Real.log 792 = 3 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (792 : ℝ) = 2 * 396 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_396]
  ring

private theorem log_840 : Real.log 840 = 3 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (840 : ℝ) = 2 * 420 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_420]
  ring

private theorem log_880 : Real.log 880 = 4 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (880 : ℝ) = 2 * 440 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_440]
  ring

private theorem log_924 : Real.log 924 = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (924 : ℝ) = 2 * 462 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_462]
  ring

private theorem log_990 : Real.log 990 = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (990 : ℝ) = 2 * 495 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_495]
  ring

private theorem log_1008 : Real.log 1008 = 4 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (1008 : ℝ) = 2 * 504 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_504]
  ring

private theorem log_1056 : Real.log 1056 = 5 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (1056 : ℝ) = 2 * 528 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_528]
  ring

private theorem log_1120 : Real.log 1120 = 5 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (1120 : ℝ) = 2 * 560 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_560]
  ring

private theorem log_1155 : Real.log 1155 = 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1155 : ℝ) = 3 * 385 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_385]
  ring

private theorem log_1232 : Real.log 1232 = 4 * Real.log 2 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1232 : ℝ) = 2 * 616 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_616]
  ring

private theorem log_1260 : Real.log 1260 = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (1260 : ℝ) = 2 * 630 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_630]
  ring

private theorem log_1320 : Real.log 1320 = 3 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (1320 : ℝ) = 2 * 660 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_660]
  ring

private theorem log_1386 : Real.log 1386 = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1386 : ℝ) = 2 * 693 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_693]
  ring

private theorem log_1440 : Real.log 1440 = 5 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 := by
  rw [show (1440 : ℝ) = 2 * 720 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_720]
  ring

private theorem log_1540 : Real.log 1540 = 2 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1540 : ℝ) = 2 * 770 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_770]
  ring

private theorem log_1584 : Real.log 1584 = 4 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (1584 : ℝ) = 2 * 792 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_792]
  ring

private theorem log_1680 : Real.log 1680 = 4 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (1680 : ℝ) = 2 * 840 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_840]
  ring

private theorem log_1760 : Real.log 1760 = 5 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (1760 : ℝ) = 2 * 880 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_880]
  ring

private theorem log_1848 : Real.log 1848 = 3 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1848 : ℝ) = 2 * 924 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_924]
  ring

private theorem log_1980 : Real.log 1980 = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (1980 : ℝ) = 2 * 990 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_990]
  ring

private theorem log_2016 : Real.log 2016 = 5 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 7 := by
  rw [show (2016 : ℝ) = 2 * 1008 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1008]
  ring

private theorem log_2310 : Real.log 2310 = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2310 : ℝ) = 2 * 1155 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1155]
  ring

private theorem log_2464 : Real.log 2464 = 5 * Real.log 2 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2464 : ℝ) = 2 * 1232 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1232]
  ring

private theorem log_2520 : Real.log 2520 = 3 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (2520 : ℝ) = 2 * 1260 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1260]
  ring

private theorem log_2640 : Real.log 2640 = 4 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (2640 : ℝ) = 2 * 1320 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1320]
  ring

private theorem log_2772 : Real.log 2772 = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2772 : ℝ) = 2 * 1386 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1386]
  ring

private theorem log_3080 : Real.log 3080 = 3 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (3080 : ℝ) = 2 * 1540 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1540]
  ring

private theorem log_3168 : Real.log 3168 = 5 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 11 := by
  rw [show (3168 : ℝ) = 2 * 1584 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1584]
  ring

private theorem log_3360 : Real.log 3360 = 5 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (3360 : ℝ) = 2 * 1680 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1680]
  ring

private theorem log_3465 : Real.log 3465 = 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (3465 : ℝ) = 3 * 1155 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1155]
  ring

private theorem log_3696 : Real.log 3696 = 4 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (3696 : ℝ) = 2 * 1848 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1848]
  ring

private theorem log_3960 : Real.log 3960 = 3 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (3960 : ℝ) = 2 * 1980 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_1980]
  ring

private theorem log_4620 : Real.log 4620 = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (4620 : ℝ) = 2 * 2310 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_2310]
  ring

private theorem log_5040 : Real.log 5040 = 4 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (5040 : ℝ) = 2 * 2520 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_2520]
  ring

private theorem log_5280 : Real.log 5280 = 5 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (5280 : ℝ) = 2 * 2640 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_2640]
  ring

private theorem log_5544 : Real.log 5544 = 3 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (5544 : ℝ) = 2 * 2772 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_2772]
  ring

private theorem log_6160 : Real.log 6160 = 4 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (6160 : ℝ) = 2 * 3080 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_3080]
  ring

private theorem log_6930 : Real.log 6930 = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (6930 : ℝ) = 2 * 3465 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_3465]
  ring

private theorem log_7392 : Real.log 7392 = 5 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (7392 : ℝ) = 2 * 3696 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_3696]
  ring

private theorem log_7920 : Real.log 7920 = 4 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (7920 : ℝ) = 2 * 3960 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_3960]
  ring

private theorem log_9240 : Real.log 9240 = 3 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (9240 : ℝ) = 2 * 4620 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_4620]
  ring

private theorem log_10080 : Real.log 10080 = 5 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 := by
  rw [show (10080 : ℝ) = 2 * 5040 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_5040]
  ring

private theorem log_11088 : Real.log 11088 = 4 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (11088 : ℝ) = 2 * 5544 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_5544]
  ring

private theorem log_12320 : Real.log 12320 = 5 * Real.log 2 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (12320 : ℝ) = 2 * 6160 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_6160]
  ring

private theorem log_13860 : Real.log 13860 = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (13860 : ℝ) = 2 * 6930 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_6930]
  ring

private theorem log_15840 : Real.log 15840 = 5 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 11 := by
  rw [show (15840 : ℝ) = 2 * 7920 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_7920]
  ring

private theorem log_18480 : Real.log 18480 = 4 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (18480 : ℝ) = 2 * 9240 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_9240]
  ring

private theorem log_22176 : Real.log 22176 = 5 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (22176 : ℝ) = 2 * 11088 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_11088]
  ring

private theorem log_27720 : Real.log 27720 = 3 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (27720 : ℝ) = 2 * 13860 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_13860]
  ring

private theorem log_36960 : Real.log 36960 = 5 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (36960 : ℝ) = 2 * 18480 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_18480]
  ring

private theorem log_55440 : Real.log 55440 = 4 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (55440 : ℝ) = 2 * 27720 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_27720]
  ring

private theorem log_110880 : Real.log 110880 = 5 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (110880 : ℝ) = 2 * 55440 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_55440]
  ring

private theorem weight_total_0 : totalWeight weightsChunk0 = 17000 := by
  norm_num [totalWeight, weightsChunk0]

private theorem weight_balance_0 :
    (weightsChunk0.map fun p => (p.2 : ℝ) / p.1).sum = (-2092000 : ℝ) / 110880 := by
  norm_num [weightsChunk0]

private theorem slope_chunk_0 :
    slope weightsChunk0 = (51412000 * Real.log 2 + 30140000 * Real.log 3 + 16632000 * Real.log 5 + 6600000 * Real.log 7 + 5040000 * Real.log 11) / 110880 := by
  simp only [slope, weightsChunk0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_ofNat, Nat.cast_one, Real.log_one, mul_zero,
    log_6, log_10, log_15, log_18, log_20, log_21, log_22, log_24, log_28, log_30]
  ring

private theorem weight_total_1 : totalWeight weightsChunk1 = 19000 := by
  norm_num [totalWeight, weightsChunk1]

private theorem weight_balance_1 :
    (weightsChunk1.map fun p => (p.2 : ℝ) / p.1).sum = (3017000 : ℝ) / 110880 := by
  norm_num [weightsChunk1]

private theorem slope_chunk_1 :
    slope weightsChunk1 = (4491000 * Real.log 2 - 9574000 * Real.log 3 - 3512000 * Real.log 5 + 5544000 * Real.log 7 - 3556000 * Real.log 11) / 110880 := by
  simp only [slope, weightsChunk1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_ofNat,
    log_32, log_33, log_35, log_36, log_42, log_44, log_55, log_60, log_66, log_70,
    log_84, log_88, log_90, log_96, log_99, log_105]
  ring

private theorem weight_total_2 : totalWeight weightsChunk2 = 29490 := by
  norm_num [totalWeight, weightsChunk2]

private theorem weight_balance_2 :
    (weightsChunk2.map fun p => (p.2 : ℝ) / p.1).sum = (-1270840 : ℝ) / 110880 := by
  norm_num [weightsChunk2]

private theorem slope_chunk_2 :
    slope weightsChunk2 = (-5543160 * Real.log 2 + 205040 * Real.log 3 - 791360 * Real.log 5 - 1134360 * Real.log 7 + 5349200 * Real.log 11) / 110880 := by
  simp only [slope, weightsChunk2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_ofNat,
    log_110, log_120, log_126, log_140, log_144, log_160, log_165, log_168, log_176, log_180,
    log_198, log_210, log_220, log_224, log_231, log_252]
  ring

private theorem weight_total_3 : totalWeight weightsChunk3 = 33020 := by
  norm_num [totalWeight, weightsChunk3]

private theorem weight_balance_3 :
    (weightsChunk3.map fun p => (p.2 : ℝ) / p.1).sum = (786840 : ℝ) / 110880 := by
  norm_num [weightsChunk3]

private theorem slope_chunk_3 :
    slope weightsChunk3 = (1071560 * Real.log 2 - 2004120 * Real.log 3 + 1119560 * Real.log 5 - 484440 * Real.log 7 - 1720520 * Real.log 11) / 110880 := by
  simp only [slope, weightsChunk3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_ofNat,
    log_264, log_288, log_308, log_315, log_330, log_336, log_352, log_360, log_385, log_396,
    log_420, log_440, log_462, log_480, log_504, log_528]
  ring

private theorem weight_total_4 : totalWeight weightsChunk4 = 44976 := by
  norm_num [totalWeight, weightsChunk4]

private theorem weight_balance_4 :
    (weightsChunk4.map fun p => (p.2 : ℝ) / p.1).sum = (-1173534 : ℝ) / 110880 := by
  norm_num [weightsChunk4]

private theorem slope_chunk_4 :
    slope weightsChunk4 = (5776686 * Real.log 2 + 2213913 * Real.log 3 - 36071 * Real.log 5 + 171155 * Real.log 7 + 596045 * Real.log 11) / 110880 := by
  simp only [slope, weightsChunk4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_ofNat,
    log_560, log_616, log_630, log_660, log_672, log_693, log_720, log_770, log_792, log_840,
    log_880, log_924, log_990, log_1008, log_1056, log_1120]
  ring

private theorem weight_total_5 : totalWeight weightsChunk5 = 42102 := by
  norm_num [totalWeight, weightsChunk5]

private theorem weight_balance_5 :
    (weightsChunk5.map fun p => (p.2 : ℝ) / p.1).sum = (846608 : ℝ) / 110880 := by
  norm_num [weightsChunk5]

private theorem slope_chunk_5 :
    slope weightsChunk5 = (-1629204 * Real.log 2 - 1818100 * Real.log 3 - 339998 * Real.log 5 - 795466 * Real.log 7 - 298170 * Real.log 11) / 110880 := by
  simp only [slope, weightsChunk5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_ofNat,
    log_1155, log_1232, log_1260, log_1320, log_1386, log_1440, log_1540, log_1584, log_1680, log_1760,
    log_1848, log_1980, log_2016, log_2310, log_2464, log_2520]
  ring

private theorem weight_total_6 : totalWeight weightsChunk6 = 87657 := by
  norm_num [totalWeight, weightsChunk6]

private theorem weight_balance_6 :
    (weightsChunk6.map fun p => (p.2 : ℝ) / p.1).sum = (-27033 : ℝ) / 110880 := by
  norm_num [weightsChunk6]

private theorem slope_chunk_6 :
    slope weightsChunk6 = (-1070487 * Real.log 2 + 268521 * Real.log 3 - 321037 * Real.log 5 + 352071 * Real.log 7 + 203748 * Real.log 11) / 110880 := by
  simp only [slope, weightsChunk6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_ofNat,
    log_2640, log_2772, log_3080, log_3168, log_3360, log_3465, log_3696, log_3960, log_4620, log_5040,
    log_5280, log_5544, log_6160, log_6930, log_7392, log_7920]
  ring

private theorem weight_total_7 : totalWeight weightsChunk7 = 99620 := by
  norm_num [totalWeight, weightsChunk7]

private theorem weight_balance_7 :
    (weightsChunk7.map fun p => (p.2 : ℝ) / p.1).sum = (-87041 : ℝ) / 110880 := by
  norm_num [weightsChunk7]

private theorem slope_chunk_7 :
    slope weightsChunk7 = (433783 * Real.log 2 + 304522 * Real.log 3 + 163951 * Real.log 5 + 43088 * Real.log 7 - 30076 * Real.log 11) / 110880 := by
  simp only [slope, weightsChunk7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_ofNat,
    log_9240, log_10080, log_11088, log_12320, log_13860, log_15840, log_18480, log_22176, log_27720, log_36960,
    log_55440, log_110880]
  ring

private theorem weights_balance :
    (weights.map fun p => (p.2 : ℝ) / p.1).sum = 0 := by
  simp only [weights, balance_append,
    weight_balance_0, weight_balance_1, weight_balance_2, weight_balance_3,
    weight_balance_4, weight_balance_5, weight_balance_6, weight_balance_7]
  norm_num

private theorem weights_total :
    totalWeight weights ≤ 373000 := by
  simp only [weights, totalWeight_append,
    weight_total_0, weight_total_1, weight_total_2, weight_total_3,
    weight_total_4, weight_total_5, weight_total_6, weight_total_7]
  norm_num

private theorem weights_slope_eq :
    slope weights = (54942178 * Real.log 2 + 19735776 * Real.log 3 + 12915045 * Real.log 5 + 10296048 * Real.log 7 + 5584227 * Real.log 11) / 110880 := by
  simp only [weights, slope_append,
    slope_chunk_0, slope_chunk_1, slope_chunk_2, slope_chunk_3,
    slope_chunk_4, slope_chunk_5, slope_chunk_6, slope_chunk_7]
  ring


private theorem weights_slope : slope weights < 1028 := by
  rw [weights_slope_eq]
  linarith only [log_seven_lt, log_eleven_lt, log_two_lt,
    log_three_lt, log_five_lt]


end E677Psi


theorem E677Psi.lcm_log_eq (n : ℕ) :
    Real.log ((Finset.lcmInterval 0 n : ℕ) : ℝ) = E677Psi.psi n := by
  have h1 : Finset.lcmInterval 0 n = Nat.lcmUpto n := by
    have hI : Finset.Ioc 0 n = Finset.Icc 1 n := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    simp only [Finset.lcmInterval, Nat.lcmUpto, zero_add, hI]
  rw [h1, ← Chebyshev.psi_eq_log_lcmUpto]
  rfl

theorem E677Psi.small_log (x : ℝ) (hx : 4 ^ 106 ≤ x) :
    1000000000 * Real.log x ≤ 0.002 * x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hs : (2 : ℝ) ^ 106 ≤ Real.sqrt x := by
    rw [show (4 : ℝ) ^ 106 = ((2 : ℝ) ^ 106) ^ 2 by norm_num] at hx
    exact Real.le_sqrt_of_sq_le hx
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx0.le]
    ring
  have hl := Real.log_le_sub_one_of_pos hs0
  have hbig : (1000000000000 : ℝ) ≤ Real.sqrt x :=
    le_trans (by norm_num) hs
  have hm : (1000000000000 : ℝ) * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
    mul_le_mul_of_nonneg_right hbig hs0.le
  rw [hlog]
  linarith

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1.H3 := by
  have hbound := E677Psi.psi_le_with_log_error E677Psi.weights
      (fun p hp ↦ ⟨E677Psi.weights_pos p hp,
        (Nat.le_of_dvd (by decide : 0 < 110880) (E677Psi.weights_dvd p hp)).trans (by decide)⟩)
      E677Psi.weights_balance E677Psi.floor_bound E677Psi.weights_slope E677Psi.weights_total
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1.H3
  intro k hk
  rw [E677Psi.lcm_log_eq]
  have hx : (4 : ℝ) ^ 106 ≤ ((2 * k : ℕ) : ℝ) := by
    have h2 : (4 : ℕ) ^ 106 ≤ 2 * k := by
      have : (4 : ℕ) ^ 106 = 2 * 2 ^ 211 := by norm_num
      rw [this]
      exact Nat.mul_le_mul_left 2 hk
    exact_mod_cast h2
  have h1 : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := le_trans (by norm_num) hx
  have hb := hbound _ h1
  have hs := E677Psi.small_log _ hx
  norm_num at hb hs ⊢
  linarith
