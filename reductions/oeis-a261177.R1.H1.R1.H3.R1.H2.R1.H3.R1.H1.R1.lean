import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-! Corner-placement reduction for the antipodal 8×8 Delacorte subcase
`q 59 = 0`, `q 29 = 63`, `q 47 = 7` (target `550468 = 4 * 137617`).

An exact rearrangement price certificate on the 61 remaining labels and sites gives
`∑ U + ∑ V = 552192` (excess `1724` above `550468`). Keeping eight pairwise-disjoint
divisor centroid bounds (`d ∈ {20, 23, 24, 25, 26, 27, 29, 31}`, total `624`),
plus `d = 15` (`32`), the parity bound for `d = 16, 32` (`32` whenever `q 15 ≠ 56`),
and divisor bounds for `d = 21` (`q 62 = 56`), `d = 28` (`q 27 = 56`), `d = 15`
(`q 44 = 56`), and `d = 20` (`q 19 = 56`), eliminates 55 of the 61 candidate labels
for the fourth corner `56`. Only `{24, 36, 40, 42, 54, 56}` (0-based indices
`{23, 35, 39, 41, 53, 55}`) remain, split into `H1` (`q 41 = 56`) and `H2` (the other five).
-/

open scoped BigOperators
open Finset
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1

private def W (k : Fin 64) : ℤ := match k.val with
  | 0 => 64
  | 1 => 96
  | 2 => 106
  | 3 => 128
  | 4 => 112
  | 5 => 158
  | 6 => 118
  | 7 => 160
  | 8 => 148
  | 9 => 168
  | 10 => 114
  | 11 => 210
  | 12 => 112
  | 13 => 174
  | 14 => 186
  | 15 => 192
  | 16 => 112
  | 17 => 218
  | 18 => 118
  | 19 => 224
  | 20 => 196
  | 21 => 166
  | 22 => 108
  | 23 => 258
  | 24 => 152
  | 25 => 168
  | 26 => 184
  | 27 => 230
  | 28 => 120
  | 29 => 278
  | 30 => 124
  | 31 => 224
  | 32 => 156
  | 33 => 144
  | 34 => 166
  | 35 => 270
  | 36 => 64
  | 37 => 150
  | 38 => 154
  | 39 => 256
  | 40 => 64
  | 41 => 272
  | 42 => 64
  | 43 => 198
  | 44 => 228
  | 45 => 140
  | 46 => 64
  | 47 => 290
  | 48 => 118
  | 49 => 208
  | 50 => 154
  | 51 => 200
  | 52 => 64
  | 53 => 254
  | 54 => 162
  | 55 => 262
  | 56 => 160
  | 57 => 152
  | 58 => 64
  | 59 => 354
  | 60 => 64
  | 61 => 156
  | 62 => 238
  | _ => 224

private def U (k : Fin 64) : ℤ := match k.val with
  | 0 => 0
  | 1 => 320
  | 2 => 420
  | 3 => 848
  | 4 => 480
  | 5 => 1692
  | 6 => 588
  | 7 => 1760
  | 8 => 1368
  | 9 => 2160
  | 10 => 516
  | 11 => 4356
  | 12 => 480
  | 13 => 2460
  | 14 => 3060
  | 15 => 3360
  | 16 => 480
  | 17 => 4820
  | 18 => 588
  | 19 => 5168
  | 20 => 3560
  | 21 => 2060
  | 22 => 440
  | 23 => 7620
  | 24 => 1488
  | 25 => 2160
  | 26 => 2960
  | 27 => 5548
  | 28 => 640
  | 29 => 0
  | 30 => 744
  | 31 => 5168
  | 32 => 1624
  | 33 => 1264
  | 34 => 2060
  | 35 => 8508
  | 36 => 0
  | 37 => 1420
  | 38 => 1556
  | 39 => 7472
  | 40 => 0
  | 41 => 8656
  | 42 => 0
  | 43 => 3660
  | 44 => 5400
  | 45 => 1160
  | 46 => 0
  | 47 => 0
  | 48 => 588
  | 49 => 4240
  | 50 => 1556
  | 51 => 3776
  | 52 => 0
  | 53 => 7324
  | 54 => 1860
  | 55 => 7916
  | 56 => 1760
  | 57 => 1488
  | 58 => 0
  | 59 => 0
  | 60 => 0
  | 61 => 1624
  | 62 => 6140
  | _ => 5168

private def V (k : Fin 64) : ℤ := match k.val with
  | 0 => 34692
  | 1 => 11472
  | 2 => 7824
  | 3 => 6240
  | 4 => 6240
  | 5 => 7824
  | 6 => 11472
  | 7 => 28420
  | 8 => 11472
  | 9 => 6240
  | 10 => 3680
  | 11 => 2480
  | 12 => 2480
  | 13 => 3680
  | 14 => 6240
  | 15 => 11472
  | 16 => 7824
  | 17 => 3680
  | 18 => 1536
  | 19 => 640
  | 20 => 640
  | 21 => 1536
  | 22 => 3680
  | 23 => 7824
  | 24 => 6240
  | 25 => 2480
  | 26 => 640
  | 27 => 128
  | 28 => 128
  | 29 => 640
  | 30 => 2480
  | 31 => 6240
  | 32 => 6240
  | 33 => 2480
  | 34 => 640
  | 35 => 128
  | 36 => 128
  | 37 => 640
  | 38 => 2480
  | 39 => 6240
  | 40 => 7824
  | 41 => 3680
  | 42 => 1536
  | 43 => 640
  | 44 => 640
  | 45 => 1536
  | 46 => 3680
  | 47 => 7824
  | 48 => 11472
  | 49 => 6240
  | 50 => 3680
  | 51 => 2480
  | 52 => 2480
  | 53 => 3680
  | 54 => 6240
  | 55 => 11472
  | 56 => 18000
  | 57 => 11472
  | 58 => 7824
  | 59 => 6240
  | 60 => 6240
  | 61 => 7824
  | 62 => 11472
  | _ => 27244

private def baseDrop (k : Fin 64) : ℤ := match k.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 272
  | 20 => 0
  | 21 => 0
  | 22 => 88
  | 23 => 32
  | 24 => 80
  | 25 => 16
  | 26 => 72
  | 27 => 0
  | 28 => 16
  | 29 => 0
  | 30 => 48
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 272
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 88
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 80
  | 50 => 0
  | 51 => 16
  | 52 => 0
  | 53 => 72
  | 54 => 0
  | 55 => 0
  | 56 => 0
  | 57 => 16
  | 58 => 0
  | 59 => 0
  | 60 => 0
  | 61 => 48
  | 62 => 0
  | _ => 0

private def X (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
private def Y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
private def R (s : Fin 64) : ℤ := (X s) ^ 2 + (Y s) ^ 2
private def gap (i s : Fin 64) : ℤ := U i + V s - W i * R s
private def phiFast (d : ℕ) : ℤ := match d with
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 2 | 7 => 6 | 8 => 4
  | 9 => 6 | 10 => 4 | 11 => 10 | 12 => 4 | 13 => 12 | 14 => 6 | 15 => 8 | 16 => 8
  | 17 => 16 | 18 => 6 | 19 => 18 | 20 => 8 | 21 => 12 | 22 => 10 | 23 => 22 | 24 => 8
  | 25 => 20 | 26 => 12 | 27 => 18 | 28 => 12 | 29 => 28 | 30 => 8 | 31 => 30 | 32 => 16
  | _ => 0

private lemma phiFast_eq : ∀ d ∈ Icc 1 32, (d.totient : ℤ) = phiFast d := by
  decide +kernel

private lemma card_labels_eq : ∀ d ∈ Icc 1 32,
    ((univ.filter (fun i : Fin 64 => d ∣ i.val + 1)).card : ℤ) = (64 / d : ℕ) := by
  decide +kernel

private lemma W_eq (i : Fin 64) :
    (∑ d ∈ Icc 1 32, if d ∣ i.val + 1 then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 64 => d ∣ j.val + 1)).card : ℤ) else 0) = W i := by
  have hrew : (∑ d ∈ Icc 1 32, if d ∣ i.val + 1 then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 64 => d ∣ j.val + 1)).card : ℤ) else 0) =
    ∑ d ∈ Icc 1 32, if d ∣ i.val + 1 then phiFast d * ((64 / d : ℕ) : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs
    · rw [phiFast_eq d hd, card_labels_eq d hd]
    · rfl
  rw [hrew]
  revert i
  decide +kernel

private lemma sum_UV : (∑ i : Fin 64, U i) + (∑ s : Fin 64, V s) = 552192 := by
  decide +kernel

private lemma gap_nonneg : ∀ i s : Fin 64,
    i = 59 ∨ i = 29 ∨ i = 47 ∨ s = 0 ∨ s = 63 ∨ s = 7 ∨ 0 ≤ gap i s := by
  decide +kernel

private lemma gap_59_0 : gap 59 0 = 0 := by decide +kernel
private lemma gap_29_63 : gap 29 63 = 0 := by decide +kernel
private lemma gap_47_7 : gap 47 7 = 0 := by decide +kernel

private lemma X_odd (s : Fin 64) : X s % 2 = 1 := by
  unfold X; omega

private lemma Y_odd (s : Fin 64) : Y s % 2 = 1 := by
  unfold Y; omega

private lemma even_sq_ge_four {z : ℤ} (he : z % 2 = 0) (hne : z ≠ 0) : 4 ≤ z ^ 2 := by
  have h1 : 2 ≤ z ∨ z ≤ -2 := by omega
  rcases h1 with h | h <;> nlinarith

private lemma Y_le_seven (s : Fin 64) : Y s ≤ 7 := by
  unfold Y; omega

private lemma pure_corner_bound : ∀ i : Fin 64,
    i = 59 ∨ i = 29 ∨ i = 47 ∨ i = 23 ∨ i = 35 ∨ i = 39 ∨ i = 41 ∨ i = 53 ∨ i = 55 ∨
    i = 19 ∨ i = 27 ∨ i = 44 ∨ i = 62 ∨ 1100 ≤ gap i 56 - baseDrop i := by
  decide +kernel

private lemma d20_pair_bound : ∀ a ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 19 s < 272),
    ∀ b ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 39 s < 272),
    a = b ∨ 272 ≤ gap 19 a + gap 39 b + 8 * ((X a + X b - 7) ^ 2 + (Y a + Y b - 7) ^ 2) := by
  decide +kernel

private lemma d24_bound : ∀ a : Fin 64,
    a = 0 ∨ a = 63 ∨ a = 7 ∨ 32 ≤ gap 23 a + 8 * ((X a - 7) ^ 2 + (Y a + 7) ^ 2) := by
  decide +kernel

private lemma d23_pair_bound : ∀ a ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 22 s < 88),
    ∀ b ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 45 s < 88),
    a = b ∨ 88 ≤ gap 22 a + gap 45 b + 22 * ((X a + X b) ^ 2 + (Y a + Y b) ^ 2) := by
  decide +kernel

private lemma d25_pair_bound : ∀ a ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 24 s < 80),
    ∀ b ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 49 s < 80),
    a = b ∨ 80 ≤ gap 24 a + gap 49 b + 20 * ((X a + X b) ^ 2 + (Y a + Y b) ^ 2) := by
  decide +kernel

private lemma d26_pair_bound : ∀ a ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 25 s < 16),
    ∀ b ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 51 s < 16),
    a = b ∨ 16 ≤ gap 25 a + gap 51 b + 12 * ((X a + X b) ^ 2 + (Y a + Y b) ^ 2) := by
  decide +kernel

private lemma d27_pair_bound : ∀ a ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 26 s < 72),
    ∀ b ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 53 s < 72),
    a = b ∨ 72 ≤ gap 26 a + gap 53 b + 18 * ((X a + X b) ^ 2 + (Y a + Y b) ^ 2) := by
  decide +kernel

private lemma d29_pair_bound : ∀ a ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 28 s < 16),
    ∀ b ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 57 s < 16),
    a = b ∨ 16 ≤ gap 28 a + gap 57 b + 28 * ((X a + X b) ^ 2 + (Y a + Y b) ^ 2) := by
  decide +kernel

private lemma d31_pair_bound : ∀ a ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 30 s < 48),
    ∀ b ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 61 s < 48),
    a = b ∨ 48 ≤ gap 30 a + gap 61 b + 30 * ((X a + X b) ^ 2 + (Y a + Y b) ^ 2) := by
  decide +kernel

private lemma d15_antipodal : ∀ a ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 14 s < 32),
    ∀ b ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 44 s < 32),
    a = b ∨ X a + X b ≠ 0 ∨ Y a + Y b ≠ 0 := by
  decide +kernel

private lemma d15_q44 : ∀ a ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 14 s < 64),
    a = 56 ∨ 64 ≤ gap 14 a + 8 * ((X a + 7) ^ 2 + (Y a - 7) ^ 2) := by
  decide +kernel

private lemma d28_q27 : ∀ b ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 55 s < 48),
    b = 56 ∨ 48 ≤ gap 55 b + 12 * ((7 + X b) ^ 2 + (-7 + Y b) ^ 2) := by
  decide +kernel

private lemma d21_q62 : ∀ a ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 20 s < 312),
    ∀ b ∈ univ.filter (fun s : Fin 64 =>
    s ≠ 0 ∧ s ≠ 63 ∧ s ≠ 7 ∧ gap 41 s < 312),
    a = b ∨ a = 56 ∨ b = 56 ∨
    312 ≤ gap 20 a + gap 41 b + 12 * ((X a + X b + 7) ^ 2 + (Y a + Y b - 7) ^ 2) := by
  decide +kernel

private lemma gap_19_56 : gap 19 56 = 1216 := by decide +kernel
private lemma gap_27_56 : gap 27 56 = 1008 := by decide +kernel
private lemma gap_44_56 : gap 44 56 = 1056 := by decide +kernel
private lemma gap_62_56 : gap 62 56 = 816 := by decide +kernel

private lemma labels_15 : univ.filter (fun i : Fin 64 => 15 ∣ i.val + 1) = {14, 29, 44, 59} := by decide +kernel
private lemma labels_16 : univ.filter (fun i : Fin 64 => 16 ∣ i.val + 1) = {15, 31, 47, 63} := by decide +kernel
private lemma labels_20 : univ.filter (fun i : Fin 64 => 20 ∣ i.val + 1) = {19, 39, 59} := by decide +kernel
private lemma labels_21 : univ.filter (fun i : Fin 64 => 21 ∣ i.val + 1) = {20, 41, 62} := by decide +kernel
private lemma labels_23 : univ.filter (fun i : Fin 64 => 23 ∣ i.val + 1) = {22, 45} := by decide +kernel
private lemma labels_24 : univ.filter (fun i : Fin 64 => 24 ∣ i.val + 1) = {23, 47} := by decide +kernel
private lemma labels_25 : univ.filter (fun i : Fin 64 => 25 ∣ i.val + 1) = {24, 49} := by decide +kernel
private lemma labels_26 : univ.filter (fun i : Fin 64 => 26 ∣ i.val + 1) = {25, 51} := by decide +kernel
private lemma labels_27 : univ.filter (fun i : Fin 64 => 27 ∣ i.val + 1) = {26, 53} := by decide +kernel
private lemma labels_28 : univ.filter (fun i : Fin 64 => 28 ∣ i.val + 1) = {27, 55} := by decide +kernel
private lemma labels_29 : univ.filter (fun i : Fin 64 => 29 ∣ i.val + 1) = {28, 57} := by decide +kernel
private lemma labels_31 : univ.filter (fun i : Fin 64 => 31 ∣ i.val + 1) = {30, 61} := by decide +kernel
private lemma labels_32 : univ.filter (fun i : Fin 64 => 32 ∣ i.val + 1) = {31, 63} := by decide +kernel

private lemma X_0 : X 0 = -7 := by decide +kernel
private lemma Y_0 : Y 0 = -7 := by decide +kernel
private lemma X_7 : X 7 = -7 := by decide +kernel
private lemma Y_7 : Y 7 = 7 := by decide +kernel
private lemma X_56 : X 56 = 7 := by decide +kernel
private lemma Y_56 : Y 56 = -7 := by decide +kernel
private lemma X_63 : X 63 = 7 := by decide +kernel
private lemma Y_63 : Y 63 = 7 := by decide +kernel


/-- The fourth corner carries label 42 (0-based index 41). -/
def H1 : Prop := ∀ q : Equiv.Perm (Fin 64), q 59 = 0 → q 29 = 63 → q 47 = 7 → q 41 = 56 →
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)) ≤ 550468

/-- The fourth corner carries one of the five remaining labels {24, 36, 40, 54, 56}. -/
def H2 : Prop := ∀ q : Equiv.Perm (Fin 64), q 59 = 0 → q 29 = 63 → q 47 = 7 →
  (q 23 = 56 ∨ q 35 = 56 ∨ q 39 = 56 ∨ q 53 = 56 ∨ q 55 = 56) →
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)) ≤ 550468

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 q h59 h29 h47
  by_cases h41 : q 41 = 56
  · exact h1 q h59 h29 h47 h41
  by_cases hrest : q 23 = 56 ∨ q 35 = 56 ∨ q 39 = 56 ∨ q 53 = 56 ∨ q 55 = 56
  · exact h2 q h59 h29 h47 hrest
  dsimp only
  change (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1)
      then (d.totient : ℤ) * ((univ.filter (fun j : Fin 64 => d ∣ j.val + 1)).card : ℤ) else 0) *
      R (q i)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) *
      ((∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), X (q i)) ^ 2 +
       (∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), Y (q i)) ^ 2)) ≤ 550468
  let fine (d : ℕ) : ℤ := (d.totient : ℤ) *
    ((∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), X (q i)) ^ 2 +
     (∑ i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1), Y (q i)) ^ 2)
  have hfine_nonneg : ∀ d : ℕ, 0 ≤ fine d := fun d => by
    unfold fine; positivity
  have hLHS :
      (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ univ.filter (fun j : Fin 64 => d ∣ j.val + 1)
        then (d.totient : ℤ) * ((univ.filter (fun j : Fin 64 => d ∣ j.val + 1)).card : ℤ) else 0) *
        R (q i)) = ∑ i : Fin 64, W i * R (q i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using W_eq i
  rw [hLHS]
  have hsum_V : ∑ i : Fin 64, V (q i) = ∑ s : Fin 64, V s := Equiv.sum_comp q V
  have hsum_gap : ∑ i : Fin 64, gap i (q i) = 552192 - ∑ i : Fin 64, W i * R (q i) := by
    have h1' : ∑ i : Fin 64, gap i (q i) =
        (∑ i : Fin 64, U i) + (∑ i : Fin 64, V (q i)) - ∑ i : Fin 64, W i * R (q i) := by
      simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1', hsum_V, sum_UV]
  suffices hgoal : 1724 ≤ (∑ i : Fin 64, gap i (q i)) + ∑ d ∈ Icc 1 32, fine d by
    change (∑ i : Fin 64, W i * R (q i)) - ∑ d ∈ Icc 1 32, fine d ≤ 550468
    linarith only [hsum_gap, hgoal]
  have hgap_nn : ∀ k : Fin 64, 0 ≤ gap k (q k) := by
    intro k
    rcases gap_nonneg k (q k) with h | h | h | h | h | h | h
    · subst h; rw [h59, gap_59_0]
    · subst h; rw [h29, gap_29_63]
    · subst h; rw [h47, gap_47_7]
    · have : k = 59 := q.injective (h.trans h59.symm); subst this; rw [h, gap_59_0]
    · have : k = 29 := q.injective (h.trans h29.symm); subst this; rw [h, gap_29_63]
    · have : k = 47 := q.injective (h.trans h47.symm); subst this; rw [h, gap_47_7]
    · exact h
  have hne : ∀ k : Fin 64, k ≠ 59 → k ≠ 29 → k ≠ 47 →
      q k ≠ 0 ∧ q k ≠ 63 ∧ q k ≠ 7 := by
    intro k h1' h2' h3'
    refine ⟨?_, ?_, ?_⟩
    · intro e; exact h1' (q.injective (e.trans h59.symm))
    · intro e; exact h2' (q.injective (e.trans h29.symm))
    · intro e; exact h3' (q.injective (e.trans h47.symm))
  have hne_pair : ∀ a b : Fin 64, a ≠ b → q a ≠ q b := fun _ _ h e => h (q.injective e)
  have hf20_eq : fine 20 = 8 * ((X (q 19) + X (q 39) - 7) ^ 2 + (Y (q 19) + Y (q 39) - 7) ^ 2) := by
    have hp : ((20 : ℕ).totient : ℤ) = 8 := by rw [phiFast_eq 20 (by decide)]; rfl
    simp only [fine, labels_20, hp, Finset.sum_insert (by decide : (19 : Fin 64) ∉ ({39, 59} : Finset (Fin 64))),
      Finset.sum_insert (by decide : (39 : Fin 64) ∉ ({59} : Finset (Fin 64))), Finset.sum_singleton, h59, X_0, Y_0]
    ring
  have hf23_eq : fine 23 = 22 * ((X (q 22) + X (q 45)) ^ 2 + (Y (q 22) + Y (q 45)) ^ 2) := by
    have hp : ((23 : ℕ).totient : ℤ) = 22 := by rw [phiFast_eq 23 (by decide)]; rfl
    simp only [fine, labels_23, hp, Finset.sum_insert (by decide : (22 : Fin 64) ∉ ({45} : Finset (Fin 64))),
      Finset.sum_singleton]
  have hf24_eq : fine 24 = 8 * ((X (q 23) - 7) ^ 2 + (Y (q 23) + 7) ^ 2) := by
    have hp : ((24 : ℕ).totient : ℤ) = 8 := by rw [phiFast_eq 24 (by decide)]; rfl
    simp only [fine, labels_24, hp, Finset.sum_insert (by decide : (23 : Fin 64) ∉ ({47} : Finset (Fin 64))),
      Finset.sum_singleton, h47, X_7, Y_7]
    ring
  have hf25_eq : fine 25 = 20 * ((X (q 24) + X (q 49)) ^ 2 + (Y (q 24) + Y (q 49)) ^ 2) := by
    have hp : ((25 : ℕ).totient : ℤ) = 20 := by rw [phiFast_eq 25 (by decide)]; rfl
    simp only [fine, labels_25, hp, Finset.sum_insert (by decide : (24 : Fin 64) ∉ ({49} : Finset (Fin 64))),
      Finset.sum_singleton]
  have hf26_eq : fine 26 = 12 * ((X (q 25) + X (q 51)) ^ 2 + (Y (q 25) + Y (q 51)) ^ 2) := by
    have hp : ((26 : ℕ).totient : ℤ) = 12 := by rw [phiFast_eq 26 (by decide)]; rfl
    simp only [fine, labels_26, hp, Finset.sum_insert (by decide : (25 : Fin 64) ∉ ({51} : Finset (Fin 64))),
      Finset.sum_singleton]
  have hf27_eq : fine 27 = 18 * ((X (q 26) + X (q 53)) ^ 2 + (Y (q 26) + Y (q 53)) ^ 2) := by
    have hp : ((27 : ℕ).totient : ℤ) = 18 := by rw [phiFast_eq 27 (by decide)]; rfl
    simp only [fine, labels_27, hp, Finset.sum_insert (by decide : (26 : Fin 64) ∉ ({53} : Finset (Fin 64))),
      Finset.sum_singleton]
  have hf28_eq : fine 28 = 12 * ((X (q 27) + X (q 55)) ^ 2 + (Y (q 27) + Y (q 55)) ^ 2) := by
    have hp : ((28 : ℕ).totient : ℤ) = 12 := by rw [phiFast_eq 28 (by decide)]; rfl
    simp only [fine, labels_28, hp, Finset.sum_insert (by decide : (27 : Fin 64) ∉ ({55} : Finset (Fin 64))),
      Finset.sum_singleton]
  have hf29_eq : fine 29 = 28 * ((X (q 28) + X (q 57)) ^ 2 + (Y (q 28) + Y (q 57)) ^ 2) := by
    have hp : ((29 : ℕ).totient : ℤ) = 28 := by rw [phiFast_eq 29 (by decide)]; rfl
    simp only [fine, labels_29, hp, Finset.sum_insert (by decide : (28 : Fin 64) ∉ ({57} : Finset (Fin 64))),
      Finset.sum_singleton]
  have hf31_eq : fine 31 = 30 * ((X (q 30) + X (q 61)) ^ 2 + (Y (q 30) + Y (q 61)) ^ 2) := by
    have hp : ((31 : ℕ).totient : ℤ) = 30 := by rw [phiFast_eq 31 (by decide)]; rfl
    simp only [fine, labels_31, hp, Finset.sum_insert (by decide : (30 : Fin 64) ∉ ({61} : Finset (Fin 64))),
      Finset.sum_singleton]
  have hf15_eq : fine 15 = 8 * ((X (q 14) + X (q 44)) ^ 2 + (Y (q 14) + Y (q 44)) ^ 2) := by
    have hp : ((15 : ℕ).totient : ℤ) = 8 := by rw [phiFast_eq 15 (by decide)]; rfl
    simp only [fine, labels_15, hp,
      Finset.sum_insert (by decide : (14 : Fin 64) ∉ ({29, 44, 59} : Finset (Fin 64))),
      Finset.sum_insert (by decide : (29 : Fin 64) ∉ ({44, 59} : Finset (Fin 64))),
      Finset.sum_insert (by decide : (44 : Fin 64) ∉ ({59} : Finset (Fin 64))),
      Finset.sum_singleton, h29, h59, X_63, Y_63, X_0, Y_0]
    ring
  have hf16_eq : fine 16 = 8 * ((X (q 15) + X (q 31) + X (q 63) - 7) ^ 2 + (Y (q 15) + Y (q 31) + Y (q 63) + 7) ^ 2) := by
    have hp : ((16 : ℕ).totient : ℤ) = 8 := by rw [phiFast_eq 16 (by decide)]; rfl
    simp only [fine, labels_16, hp,
      Finset.sum_insert (by decide : (15 : Fin 64) ∉ ({31, 47, 63} : Finset (Fin 64))),
      Finset.sum_insert (by decide : (31 : Fin 64) ∉ ({47, 63} : Finset (Fin 64))),
      Finset.sum_insert (by decide : (47 : Fin 64) ∉ ({63} : Finset (Fin 64))),
      Finset.sum_singleton, h47, X_7, Y_7]
    ring
  have hf32_eq : fine 32 = 16 * ((X (q 31) + X (q 63)) ^ 2 + (Y (q 31) + Y (q 63)) ^ 2) := by
    have hp : ((32 : ℕ).totient : ℤ) = 16 := by rw [phiFast_eq 32 (by decide)]; rfl
    simp only [fine, labels_32, hp, Finset.sum_insert (by decide : (31 : Fin 64) ∉ ({63} : Finset (Fin 64))),
      Finset.sum_singleton]
  have hf21_eq : fine 21 = 12 * ((X (q 20) + X (q 41) + X (q 62)) ^ 2 + (Y (q 20) + Y (q 41) + Y (q 62)) ^ 2) := by
    have hp : ((21 : ℕ).totient : ℤ) = 12 := by rw [phiFast_eq 21 (by decide)]; rfl
    simp only [fine, labels_21, hp,
      Finset.sum_insert (by decide : (20 : Fin 64) ∉ ({41, 62} : Finset (Fin 64))),
      Finset.sum_insert (by decide : (41 : Fin 64) ∉ ({62} : Finset (Fin 64))),
      Finset.sum_singleton]
    ring
  have hb20 : 272 ≤ gap 19 (q 19) + gap 39 (q 39) + fine 20 := by
    rw [hf20_eq]
    by_cases h1' : gap 19 (q 19) < 272
    · by_cases h2' : gap 39 (q 39) < 272
      · have := d20_pair_bound (q 19) (by simp [hne 19 (by decide) (by decide) (by decide), h1'])
          (q 39) (by simp [hne 39 (by decide) (by decide) (by decide), h2'])
        rcases this with e | h; · exact absurd e (hne_pair 19 39 (by decide))
        · exact h
      · linarith only [hgap_nn 19, h2', sq_nonneg (X (q 19) + X (q 39) - 7), sq_nonneg (Y (q 19) + Y (q 39) - 7)]
    · linarith only [hgap_nn 39, h1', sq_nonneg (X (q 19) + X (q 39) - 7), sq_nonneg (Y (q 19) + Y (q 39) - 7)]

  have hb23 : 88 ≤ gap 22 (q 22) + gap 45 (q 45) + fine 23 := by
    rw [hf23_eq]
    by_cases h1' : gap 22 (q 22) < 88
    · by_cases h2' : gap 45 (q 45) < 88
      · rcases d23_pair_bound (q 22) (by simp [hne 22 (by decide) (by decide) (by decide), h1'])
          (q 45) (by simp [hne 45 (by decide) (by decide) (by decide), h2']) with e | h
        · exact absurd e (hne_pair 22 45 (by decide))
        · exact h
      · linarith only [hgap_nn 22, h2', sq_nonneg (X (q 22) + X (q 45)), sq_nonneg (Y (q 22) + Y (q 45))]
    · linarith only [hgap_nn 45, h1', sq_nonneg (X (q 22) + X (q 45)), sq_nonneg (Y (q 22) + Y (q 45))]
  have hb24 : 32 ≤ gap 23 (q 23) + fine 24 := by
    rw [hf24_eq]
    rcases d24_bound (q 23) with e | e | e | h
    · exact absurd e (hne 23 (by decide) (by decide) (by decide)).1
    · exact absurd e (hne 23 (by decide) (by decide) (by decide)).2.1
    · exact absurd e (hne 23 (by decide) (by decide) (by decide)).2.2
    · exact h
  have hb25 : 80 ≤ gap 24 (q 24) + gap 49 (q 49) + fine 25 := by
    rw [hf25_eq]
    by_cases h1' : gap 24 (q 24) < 80
    · by_cases h2' : gap 49 (q 49) < 80
      · rcases d25_pair_bound (q 24) (by simp [hne 24 (by decide) (by decide) (by decide), h1'])
          (q 49) (by simp [hne 49 (by decide) (by decide) (by decide), h2']) with e | h
        · exact absurd e (hne_pair 24 49 (by decide))
        · exact h
      · linarith only [hgap_nn 24, h2', sq_nonneg (X (q 24) + X (q 49)), sq_nonneg (Y (q 24) + Y (q 49))]
    · linarith only [hgap_nn 49, h1', sq_nonneg (X (q 24) + X (q 49)), sq_nonneg (Y (q 24) + Y (q 49))]
  have hb26 : 16 ≤ gap 25 (q 25) + gap 51 (q 51) + fine 26 := by
    rw [hf26_eq]
    by_cases h1' : gap 25 (q 25) < 16
    · by_cases h2' : gap 51 (q 51) < 16
      · rcases d26_pair_bound (q 25) (by simp [hne 25 (by decide) (by decide) (by decide), h1'])
          (q 51) (by simp [hne 51 (by decide) (by decide) (by decide), h2']) with e | h
        · exact absurd e (hne_pair 25 51 (by decide))
        · exact h
      · linarith only [hgap_nn 25, h2', sq_nonneg (X (q 25) + X (q 51)), sq_nonneg (Y (q 25) + Y (q 51))]
    · linarith only [hgap_nn 51, h1', sq_nonneg (X (q 25) + X (q 51)), sq_nonneg (Y (q 25) + Y (q 51))]
  have hb27 : 72 ≤ gap 26 (q 26) + gap 53 (q 53) + fine 27 := by
    rw [hf27_eq]
    by_cases h1' : gap 26 (q 26) < 72
    · by_cases h2' : gap 53 (q 53) < 72
      · rcases d27_pair_bound (q 26) (by simp [hne 26 (by decide) (by decide) (by decide), h1'])
          (q 53) (by simp [hne 53 (by decide) (by decide) (by decide), h2']) with e | h
        · exact absurd e (hne_pair 26 53 (by decide))
        · exact h
      · linarith only [hgap_nn 26, h2', sq_nonneg (X (q 26) + X (q 53)), sq_nonneg (Y (q 26) + Y (q 53))]
    · linarith only [hgap_nn 53, h1', sq_nonneg (X (q 26) + X (q 53)), sq_nonneg (Y (q 26) + Y (q 53))]
  have hb29 : 16 ≤ gap 28 (q 28) + gap 57 (q 57) + fine 29 := by
    rw [hf29_eq]
    by_cases h1' : gap 28 (q 28) < 16
    · by_cases h2' : gap 57 (q 57) < 16
      · rcases d29_pair_bound (q 28) (by simp [hne 28 (by decide) (by decide) (by decide), h1'])
          (q 57) (by simp [hne 57 (by decide) (by decide) (by decide), h2']) with e | h
        · exact absurd e (hne_pair 28 57 (by decide))
        · exact h
      · linarith only [hgap_nn 28, h2', sq_nonneg (X (q 28) + X (q 57)), sq_nonneg (Y (q 28) + Y (q 57))]
    · linarith only [hgap_nn 57, h1', sq_nonneg (X (q 28) + X (q 57)), sq_nonneg (Y (q 28) + Y (q 57))]
  have hb31 : 48 ≤ gap 30 (q 30) + gap 61 (q 61) + fine 31 := by
    rw [hf31_eq]
    by_cases h1' : gap 30 (q 30) < 48
    · by_cases h2' : gap 61 (q 61) < 48
      · rcases d31_pair_bound (q 30) (by simp [hne 30 (by decide) (by decide) (by decide), h1'])
          (q 61) (by simp [hne 61 (by decide) (by decide) (by decide), h2']) with e | h
        · exact absurd e (hne_pair 30 61 (by decide))
        · exact h
      · linarith only [hgap_nn 30, h2', sq_nonneg (X (q 30) + X (q 61)), sq_nonneg (Y (q 30) + Y (q 61))]
    · linarith only [hgap_nn 61, h1', sq_nonneg (X (q 30) + X (q 61)), sq_nonneg (Y (q 30) + Y (q 61))]
  have hb15 : 32 ≤ gap 14 (q 14) + gap 44 (q 44) + fine 15 := by
    rw [hf15_eq]
    have hxodd : (X (q 14) + X (q 44)) % 2 = 0 := by have := X_odd (q 14); have := X_odd (q 44); omega
    have hyodd : (Y (q 14) + Y (q 44)) % 2 = 0 := by have := Y_odd (q 14); have := Y_odd (q 44); omega
    by_cases hxz : X (q 14) + X (q 44) = 0
    · by_cases hyz : Y (q 14) + Y (q 44) = 0
      · by_cases h1' : gap 14 (q 14) < 32
        · by_cases h2' : gap 44 (q 44) < 32
          · rcases d15_antipodal (q 14) (by simp [hne 14 (by decide) (by decide) (by decide), h1'])
              (q 44) (by simp [hne 44 (by decide) (by decide) (by decide), h2']) with e | hxne | hyne
            · exact absurd e (hne_pair 14 44 (by decide))
            · exact absurd hxz hxne
            · exact absurd hyz hyne
          · linarith only [hgap_nn 14, h2', sq_nonneg (X (q 14) + X (q 44)), sq_nonneg (Y (q 14) + Y (q 44))]
        · linarith only [hgap_nn 44, h1', sq_nonneg (X (q 14) + X (q 44)), sq_nonneg (Y (q 14) + Y (q 44))]
      · linarith only [even_sq_ge_four hyodd hyz, hgap_nn 14, hgap_nn 44, sq_nonneg (X (q 14) + X (q 44))]
    · linarith only [even_sq_ge_four hxodd hxz, hgap_nn 14, hgap_nn 44, sq_nonneg (Y (q 14) + Y (q 44))]
  have hb1632 : q 15 ≠ 56 → 32 ≤ fine 16 + fine 32 := by
    intro h15
    rw [hf16_eq, hf32_eq]
    have hxodd : (X (q 31) + X (q 63)) % 2 = 0 := by have := X_odd (q 31); have := X_odd (q 63); omega
    have hyodd : (Y (q 31) + Y (q 63)) % 2 = 0 := by have := Y_odd (q 31); have := Y_odd (q 63); omega
    by_cases hxz : X (q 31) + X (q 63) = 0
    · by_cases hyz : Y (q 31) + Y (q 63) = 0
      · have hxa : X (q 15) + X (q 31) + X (q 63) - 7 = X (q 15) - 7 := by linarith only [hxz]
        have hya : Y (q 15) + Y (q 31) + Y (q 63) + 7 = Y (q 15) + 7 := by linarith only [hyz]
        rw [hxz, hyz, hxa, hya]
        have hxy15 : X (q 15) ≠ 7 ∨ Y (q 15) ≠ -7 := by
          by_contra hc
          push Not at hc
          have hv : (q 15).val = 56 := by
            have hx := hc.1; have hy := hc.2; unfold X at hx; unfold Y at hy; omega
          exact h15 (Fin.ext hv)
        rcases hxy15 with hxn | hyn
        · have he : (X (q 15) - 7) % 2 = 0 := by have := X_odd (q 15); omega
          have h4 := even_sq_ge_four he (sub_ne_zero.mpr hxn)
          linarith only [h4, sq_nonneg (Y (q 15) + 7)]
        · have he : (Y (q 15) + 7) % 2 = 0 := by have := Y_odd (q 15); omega
          have h4 := even_sq_ge_four he (by omega)
          linarith only [h4, sq_nonneg (X (q 15) - 7)]
      · have h4 := even_sq_ge_four hyodd hyz
        linarith only [h4, sq_nonneg (X (q 31) + X (q 63)), sq_nonneg (X (q 15) + X (q 31) + X (q 63) - 7), sq_nonneg (Y (q 15) + Y (q 31) + Y (q 63) + 7)]
    · have h4 := even_sq_ge_four hxodd hxz
      linarith only [h4, sq_nonneg (Y (q 31) + Y (q 63)), sq_nonneg (X (q 15) + X (q 31) + X (q 63) - 7), sq_nonneg (Y (q 15) + Y (q 31) + Y (q 63) + 7)]
  have hdisj_fine :
      fine 15 + fine 16 + fine 20 + fine 21 + fine 23 + fine 24 + fine 25 +
      fine 26 + fine 27 + fine 28 + fine 29 + fine 31 + fine 32 ≤ ∑ d ∈ Icc 1 32, fine d := by
    let S : Finset ℕ := {15, 16, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32}
    have hsub : S ⊆ Icc 1 32 := by decide
    calc fine 15 + fine 16 + fine 20 + fine 21 + fine 23 + fine 24 + fine 25 +
          fine 26 + fine 27 + fine 28 + fine 29 + fine 31 + fine 32
        = ∑ d ∈ S, fine d := by
          dsimp only [S]
          repeat rw [Finset.sum_insert (by decide)]
          rw [Finset.sum_singleton]
          ring
      _ ≤ ∑ d ∈ Icc 1 32, fine d := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hfine_nonneg d)
  let G : Finset (Fin 64) :=
    {14, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 39, 41, 44, 45, 49, 51, 53, 55, 57, 61, 62}
  have hdisj_gap : ∀ extra : Fin 64, extra ∉ G →
      gap extra (q extra) +
        (gap 14 (q 14) + gap 19 (q 19) + gap 20 (q 20) + gap 22 (q 22) + gap 23 (q 23) +
         gap 24 (q 24) + gap 25 (q 25) + gap 26 (q 26) + gap 27 (q 27) + gap 28 (q 28) +
         gap 30 (q 30) + gap 39 (q 39) + gap 41 (q 41) + gap 44 (q 44) + gap 45 (q 45) +
         gap 49 (q 49) + gap 51 (q 51) + gap 53 (q 53) + gap 55 (q 55) + gap 57 (q 57) +
         gap 61 (q 61) + gap 62 (q 62)) ≤ ∑ k : Fin 64, gap k (q k) := by
    intro extra hex
    have hsumG : ∑ k ∈ G, gap k (q k) =
        gap 14 (q 14) + gap 19 (q 19) + gap 20 (q 20) + gap 22 (q 22) + gap 23 (q 23) +
        gap 24 (q 24) + gap 25 (q 25) + gap 26 (q 26) + gap 27 (q 27) + gap 28 (q 28) +
        gap 30 (q 30) + gap 39 (q 39) + gap 41 (q 41) + gap 44 (q 44) + gap 45 (q 45) +
        gap 49 (q 49) + gap 51 (q 51) + gap 53 (q 53) + gap 55 (q 55) + gap 57 (q 57) +
        gap 61 (q 61) + gap 62 (q 62) := by
      dsimp only [G]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      ring
    rw [← hsumG, ← Finset.sum_insert (f := fun k => gap k (q k)) hex]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hgap_nn k)
  have hsumG_le :
      gap 14 (q 14) + gap 19 (q 19) + gap 20 (q 20) + gap 22 (q 22) + gap 23 (q 23) +
      gap 24 (q 24) + gap 25 (q 25) + gap 26 (q 26) + gap 27 (q 27) + gap 28 (q 28) +
      gap 30 (q 30) + gap 39 (q 39) + gap 41 (q 41) + gap 44 (q 44) + gap 45 (q 45) +
      gap 49 (q 49) + gap 51 (q 51) + gap 53 (q 53) + gap 55 (q 55) + gap 57 (q 57) +
      gap 61 (q 61) + gap 62 (q 62) ≤ ∑ k : Fin 64, gap k (q k) := by
    linarith only [hdisj_gap 0 (by decide), hgap_nn 0]
  let i : Fin 64 := q.symm 56
  have hi : q i = 56 := Equiv.apply_symm_apply q 56
  have hi59 : i ≠ 59 := fun e => by rw [e, h59] at hi; exact (by decide : (0 : Fin 64) ≠ 56) hi
  have hi29 : i ≠ 29 := fun e => by rw [e, h29] at hi; exact (by decide : (63 : Fin 64) ≠ 56) hi
  have hi47 : i ≠ 47 := fun e => by rw [e, h47] at hi; exact (by decide : (7 : Fin 64) ≠ 56) hi
  have hi41 : i ≠ 41 := fun e => h41 (by rwa [← e])
  have hi23 : i ≠ 23 := fun e => hrest (Or.inl (by rwa [← e]))
  have hi35 : i ≠ 35 := fun e => hrest (Or.inr (Or.inl (by rwa [← e])))
  have hi39 : i ≠ 39 := fun e => hrest (Or.inr (Or.inr (Or.inl (by rwa [← e]))))
  have hi53 : i ≠ 53 := fun e => hrest (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [← e])))))
  have hi55 : i ≠ 55 := fun e => hrest (Or.inr (Or.inr (Or.inr (Or.inr (by rwa [← e])))))
  by_cases hi19 : i = 19
  · have hq19 : q 19 = 56 := by rwa [← hi19]
    have h15ne : q 15 ≠ 56 := fun e => (by decide : (15 : Fin 64) ≠ 19) (q.injective (e.trans hq19.symm))
    have h1632 := hb1632 h15ne
    have hf20_lb : 392 ≤ fine 20 := by
      rw [hf20_eq, hq19, X_56, Y_56]
      have hy := Y_le_seven (q 39)
      have hy2 : 49 ≤ (Y (q 39) - 14) ^ 2 := by nlinarith only [hy]
      linarith only [hy2, sq_nonneg (X (q 39))]
    have hg19 : gap 19 (q 19) = 1216 := by rw [hq19, gap_19_56]
    linarith only [hsumG_le, hdisj_fine, hb15, h1632, hf20_lb, hg19, hb23, hb24, hb25, hb26, hb27, hb29, hb31, hfine_nonneg 21, hfine_nonneg 28, hgap_nn 20, hgap_nn 41, hgap_nn 62, hgap_nn 27, hgap_nn 55, hgap_nn 39]
  by_cases hi27 : i = 27
  · have hq27 : q 27 = 56 := by rwa [← hi27]
    have h15ne : q 15 ≠ 56 := fun e => (by decide : (15 : Fin 64) ≠ 27) (q.injective (e.trans hq27.symm))
    have h1632 := hb1632 h15ne
    have hb28 : 1056 ≤ gap 27 (q 27) + gap 55 (q 55) + fine 28 := by
      rw [hf28_eq, hq27, X_56, Y_56, gap_27_56]
      by_cases h1' : gap 55 (q 55) < 48
      · rcases d28_q27 (q 55) (by simp [hne 55 (by decide) (by decide) (by decide), h1']) with e | h
        · exact absurd (e.trans hq27.symm) (hne_pair 55 27 (by decide))
        · linarith only [h]
      · linarith only [h1', sq_nonneg (7 + X (q 55)), sq_nonneg (-7 + Y (q 55))]
    linarith only [hsumG_le, hdisj_fine, hb15, h1632, hb20, hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb31, hfine_nonneg 21, hgap_nn 20, hgap_nn 41, hgap_nn 62]
  by_cases hi44 : i = 44
  · have hq44 : q 44 = 56 := by rwa [← hi44]
    have hb15_44 : 1120 ≤ gap 14 (q 14) + gap 44 (q 44) + fine 15 := by
      rw [hf15_eq, hq44, X_56, Y_56, gap_44_56]
      by_cases h1' : gap 14 (q 14) < 64
      · rcases d15_q44 (q 14) (by simp [hne 14 (by decide) (by decide) (by decide), h1']) with e | h
        · exact absurd (e.trans hq44.symm) (hne_pair 14 44 (by decide))
        · linarith only [h]
      · linarith only [h1', sq_nonneg (X (q 14) + 7), sq_nonneg (Y (q 14) - 7)]
    linarith only [hsumG_le, hdisj_fine, hb15_44, hb20, hb23, hb24, hb25, hb26, hb27, hb29, hb31, hfine_nonneg 16, hfine_nonneg 32, hfine_nonneg 21, hfine_nonneg 28, hgap_nn 20, hgap_nn 41, hgap_nn 62, hgap_nn 27, hgap_nn 55]
  by_cases hi62 : i = 62
  · have hq62 : q 62 = 56 := by rwa [← hi62]
    have h15ne : q 15 ≠ 56 := fun e => (by decide : (15 : Fin 64) ≠ 62) (q.injective (e.trans hq62.symm))
    have h1632 := hb1632 h15ne
    have hb21_62 : 1128 ≤ gap 20 (q 20) + gap 41 (q 41) + gap 62 (q 62) + fine 21 := by
      rw [hf21_eq, hq62, X_56, Y_56, gap_62_56]
      by_cases h1' : gap 20 (q 20) < 312
      · by_cases h2' : gap 41 (q 41) < 312
        · rcases d21_q62 (q 20) (by simp [hne 20 (by decide) (by decide) (by decide), h1'])
            (q 41) (by simp [hne 41 (by decide) (by decide) (by decide), h2']) with e | e | e | h
          · exact absurd e (hne_pair 20 41 (by decide))
          · exact absurd (e.trans hq62.symm) (hne_pair 20 62 (by decide))
          · exact absurd (e.trans hq62.symm) (hne_pair 41 62 (by decide))
          · linarith only [h]
        · linarith only [hgap_nn 20, h2', sq_nonneg (X (q 20) + X (q 41) + 7), sq_nonneg (Y (q 20) + Y (q 41) - 7)]
      · linarith only [hgap_nn 41, h1', sq_nonneg (X (q 20) + X (q 41) + 7), sq_nonneg (Y (q 20) + Y (q 41) - 7)]
    linarith only [hsumG_le, hdisj_fine, hb15, h1632, hb20, hb21_62, hb23, hb24, hb25, hb26, hb27, hb29, hb31, hfine_nonneg 28, hgap_nn 27, hgap_nn 55]
  -- All remaining 51 candidate labels: pure gap - baseDrop ≥ 1100!
  have hpure : 1100 ≤ gap i 56 - baseDrop i := by
    have hp := pure_corner_bound i
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact absurd h hi59
    · exact absurd h hi29
    · exact absurd h hi47
    · exact absurd h hi23
    · exact absurd h hi35
    · exact absurd h hi39
    · exact absurd h hi41
    · exact absurd h hi53
    · exact absurd h hi55
    · exact absurd h hi19
    · exact absurd h hi27
    · exact absurd h hi44
    · exact absurd h hi62
    · exact h
  rw [← hi] at hpure
  have hkeep : 624 - baseDrop i + gap i (q i) ≤ (∑ k : Fin 64, gap k (q k)) + ∑ d ∈ Icc 1 32, fine d := by
    have hdrop_eq : baseDrop i =
        (if i = 22 ∨ i = 45 then 88 else 0) +
        (if i = 24 ∨ i = 49 then 80 else 0) +
        (if i = 25 ∨ i = 51 then 16 else 0) +
        (if i = 26 ∨ i = 53 then 72 else 0) +
        (if i = 28 ∨ i = 57 then 16 else 0) +
        (if i = 30 ∨ i = 61 then 48 else 0) := by
      have : ∀ j : Fin 64, j = 19 ∨ j = 23 ∨ j = 39 ∨ j = 53 ∨
          baseDrop j =
            (if j = 22 ∨ j = 45 then 88 else 0) +
            (if j = 24 ∨ j = 49 then 80 else 0) +
            (if j = 25 ∨ j = 51 then 16 else 0) +
            (if j = 26 ∨ j = 53 then 72 else 0) +
            (if j = 28 ∨ j = 57 then 16 else 0) +
            (if j = 30 ∨ j = 61 then 48 else 0) := by
        decide +kernel
      rcases this i with h | h | h | h | h
      · exact absurd h hi19
      · exact absurd h hi23
      · exact absurd h hi39
      · exact absurd h hi53
      · exact h
    have hkept_val :
        gap i (q i) +
        (gap 19 (q 19) + gap 39 (q 39) + fine 20) +
        (gap 23 (q 23) + fine 24) +
        (if i = 22 ∨ i = 45 then 0 else gap 22 (q 22) + gap 45 (q 45) + fine 23) +
        (if i = 24 ∨ i = 49 then 0 else gap 24 (q 24) + gap 49 (q 49) + fine 25) +
        (if i = 25 ∨ i = 51 then 0 else gap 25 (q 25) + gap 51 (q 51) + fine 26) +
        (if i = 26 ∨ i = 53 then 0 else gap 26 (q 26) + gap 53 (q 53) + fine 27) +
        (if i = 28 ∨ i = 57 then 0 else gap 28 (q 28) + gap 57 (q 57) + fine 29) +
        (if i = 30 ∨ i = 61 then 0 else gap 30 (q 30) + gap 61 (q 61) + fine 31) ≤
        (∑ k : Fin 64, gap k (q k)) + ∑ d ∈ Icc 1 32, fine d := by
      have hsub_gap :
          gap i (q i) + gap 19 (q 19) + gap 39 (q 39) + gap 23 (q 23) +
          (if i = 22 ∨ i = 45 then 0 else gap 22 (q 22) + gap 45 (q 45)) +
          (if i = 24 ∨ i = 49 then 0 else gap 24 (q 24) + gap 49 (q 49)) +
          (if i = 25 ∨ i = 51 then 0 else gap 25 (q 25) + gap 51 (q 51)) +
          (if i = 26 ∨ i = 53 then 0 else gap 26 (q 26) + gap 53 (q 53)) +
          (if i = 28 ∨ i = 57 then 0 else gap 28 (q 28) + gap 57 (q 57)) +
          (if i = 30 ∨ i = 61 then 0 else gap 30 (q 30) + gap 61 (q 61)) ≤
          ∑ k : Fin 64, gap k (q k) := by
        let G2 : Finset (Fin 64) :=
          {19, 39, 23, 22, 45, 24, 49, 25, 51, 26, 53, 28, 57, 30, 61}
        by_cases hiG2 : i ∈ G2
        · simp only [G2, Finset.mem_insert, Finset.mem_singleton] at hiG2
          have hsumG2 : gap 19 (q 19) + gap 39 (q 39) + gap 23 (q 23) +
              gap 22 (q 22) + gap 45 (q 45) + gap 24 (q 24) + gap 49 (q 49) +
              gap 25 (q 25) + gap 51 (q 51) + gap 26 (q 26) + gap 53 (q 53) +
              gap 28 (q 28) + gap 57 (q 57) + gap 30 (q 30) + gap 61 (q 61) ≤
              ∑ k : Fin 64, gap k (q k) := by
            linarith only [hsumG_le, hgap_nn 14, hgap_nn 20, hgap_nn 27, hgap_nn 41, hgap_nn 44, hgap_nn 55, hgap_nn 62]
          rcases hiG2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
          · exact absurd h hi19
          · exact absurd h hi39
          · exact absurd h hi23
          · rw [h, if_pos (by decide : (22 : Fin 64) = 22 ∨ (22 : Fin 64) = 45), if_neg (by decide : ¬((22 : Fin 64) = 24 ∨ (22 : Fin 64) = 49)), if_neg (by decide : ¬((22 : Fin 64) = 25 ∨ (22 : Fin 64) = 51)), if_neg (by decide : ¬((22 : Fin 64) = 26 ∨ (22 : Fin 64) = 53)), if_neg (by decide : ¬((22 : Fin 64) = 28 ∨ (22 : Fin 64) = 57)), if_neg (by decide : ¬((22 : Fin 64) = 30 ∨ (22 : Fin 64) = 61))]; linarith only [hsumG2, hgap_nn 22, hgap_nn 45]
          · rw [h, if_pos (by decide : (45 : Fin 64) = 22 ∨ (45 : Fin 64) = 45), if_neg (by decide : ¬((45 : Fin 64) = 24 ∨ (45 : Fin 64) = 49)), if_neg (by decide : ¬((45 : Fin 64) = 25 ∨ (45 : Fin 64) = 51)), if_neg (by decide : ¬((45 : Fin 64) = 26 ∨ (45 : Fin 64) = 53)), if_neg (by decide : ¬((45 : Fin 64) = 28 ∨ (45 : Fin 64) = 57)), if_neg (by decide : ¬((45 : Fin 64) = 30 ∨ (45 : Fin 64) = 61))]; linarith only [hsumG2, hgap_nn 22, hgap_nn 45]
          · rw [h, if_neg (by decide : ¬((24 : Fin 64) = 22 ∨ (24 : Fin 64) = 45)), if_pos (by decide : (24 : Fin 64) = 24 ∨ (24 : Fin 64) = 49), if_neg (by decide : ¬((24 : Fin 64) = 25 ∨ (24 : Fin 64) = 51)), if_neg (by decide : ¬((24 : Fin 64) = 26 ∨ (24 : Fin 64) = 53)), if_neg (by decide : ¬((24 : Fin 64) = 28 ∨ (24 : Fin 64) = 57)), if_neg (by decide : ¬((24 : Fin 64) = 30 ∨ (24 : Fin 64) = 61))]; linarith only [hsumG2, hgap_nn 24, hgap_nn 49]
          · rw [h, if_neg (by decide : ¬((49 : Fin 64) = 22 ∨ (49 : Fin 64) = 45)), if_pos (by decide : (49 : Fin 64) = 24 ∨ (49 : Fin 64) = 49), if_neg (by decide : ¬((49 : Fin 64) = 25 ∨ (49 : Fin 64) = 51)), if_neg (by decide : ¬((49 : Fin 64) = 26 ∨ (49 : Fin 64) = 53)), if_neg (by decide : ¬((49 : Fin 64) = 28 ∨ (49 : Fin 64) = 57)), if_neg (by decide : ¬((49 : Fin 64) = 30 ∨ (49 : Fin 64) = 61))]; linarith only [hsumG2, hgap_nn 24, hgap_nn 49]
          · rw [h, if_neg (by decide : ¬((25 : Fin 64) = 22 ∨ (25 : Fin 64) = 45)), if_neg (by decide : ¬((25 : Fin 64) = 24 ∨ (25 : Fin 64) = 49)), if_pos (by decide : (25 : Fin 64) = 25 ∨ (25 : Fin 64) = 51), if_neg (by decide : ¬((25 : Fin 64) = 26 ∨ (25 : Fin 64) = 53)), if_neg (by decide : ¬((25 : Fin 64) = 28 ∨ (25 : Fin 64) = 57)), if_neg (by decide : ¬((25 : Fin 64) = 30 ∨ (25 : Fin 64) = 61))]; linarith only [hsumG2, hgap_nn 25, hgap_nn 51]
          · rw [h, if_neg (by decide : ¬((51 : Fin 64) = 22 ∨ (51 : Fin 64) = 45)), if_neg (by decide : ¬((51 : Fin 64) = 24 ∨ (51 : Fin 64) = 49)), if_pos (by decide : (51 : Fin 64) = 25 ∨ (51 : Fin 64) = 51), if_neg (by decide : ¬((51 : Fin 64) = 26 ∨ (51 : Fin 64) = 53)), if_neg (by decide : ¬((51 : Fin 64) = 28 ∨ (51 : Fin 64) = 57)), if_neg (by decide : ¬((51 : Fin 64) = 30 ∨ (51 : Fin 64) = 61))]; linarith only [hsumG2, hgap_nn 25, hgap_nn 51]
          · rw [h, if_neg (by decide : ¬((26 : Fin 64) = 22 ∨ (26 : Fin 64) = 45)), if_neg (by decide : ¬((26 : Fin 64) = 24 ∨ (26 : Fin 64) = 49)), if_neg (by decide : ¬((26 : Fin 64) = 25 ∨ (26 : Fin 64) = 51)), if_pos (by decide : (26 : Fin 64) = 26 ∨ (26 : Fin 64) = 53), if_neg (by decide : ¬((26 : Fin 64) = 28 ∨ (26 : Fin 64) = 57)), if_neg (by decide : ¬((26 : Fin 64) = 30 ∨ (26 : Fin 64) = 61))]; linarith only [hsumG2, hgap_nn 26, hgap_nn 53]
          · exact absurd h hi53
          · rw [h, if_neg (by decide : ¬((28 : Fin 64) = 22 ∨ (28 : Fin 64) = 45)), if_neg (by decide : ¬((28 : Fin 64) = 24 ∨ (28 : Fin 64) = 49)), if_neg (by decide : ¬((28 : Fin 64) = 25 ∨ (28 : Fin 64) = 51)), if_neg (by decide : ¬((28 : Fin 64) = 26 ∨ (28 : Fin 64) = 53)), if_pos (by decide : (28 : Fin 64) = 28 ∨ (28 : Fin 64) = 57), if_neg (by decide : ¬((28 : Fin 64) = 30 ∨ (28 : Fin 64) = 61))]; linarith only [hsumG2, hgap_nn 28, hgap_nn 57]
          · rw [h, if_neg (by decide : ¬((57 : Fin 64) = 22 ∨ (57 : Fin 64) = 45)), if_neg (by decide : ¬((57 : Fin 64) = 24 ∨ (57 : Fin 64) = 49)), if_neg (by decide : ¬((57 : Fin 64) = 25 ∨ (57 : Fin 64) = 51)), if_neg (by decide : ¬((57 : Fin 64) = 26 ∨ (57 : Fin 64) = 53)), if_pos (by decide : (57 : Fin 64) = 28 ∨ (57 : Fin 64) = 57), if_neg (by decide : ¬((57 : Fin 64) = 30 ∨ (57 : Fin 64) = 61))]; linarith only [hsumG2, hgap_nn 28, hgap_nn 57]
          · rw [h, if_neg (by decide : ¬((30 : Fin 64) = 22 ∨ (30 : Fin 64) = 45)), if_neg (by decide : ¬((30 : Fin 64) = 24 ∨ (30 : Fin 64) = 49)), if_neg (by decide : ¬((30 : Fin 64) = 25 ∨ (30 : Fin 64) = 51)), if_neg (by decide : ¬((30 : Fin 64) = 26 ∨ (30 : Fin 64) = 53)), if_neg (by decide : ¬((30 : Fin 64) = 28 ∨ (30 : Fin 64) = 57)), if_pos (by decide : (30 : Fin 64) = 30 ∨ (30 : Fin 64) = 61)]; linarith only [hsumG2, hgap_nn 30, hgap_nn 61]
          · rw [h, if_neg (by decide : ¬((61 : Fin 64) = 22 ∨ (61 : Fin 64) = 45)), if_neg (by decide : ¬((61 : Fin 64) = 24 ∨ (61 : Fin 64) = 49)), if_neg (by decide : ¬((61 : Fin 64) = 25 ∨ (61 : Fin 64) = 51)), if_neg (by decide : ¬((61 : Fin 64) = 26 ∨ (61 : Fin 64) = 53)), if_neg (by decide : ¬((61 : Fin 64) = 28 ∨ (61 : Fin 64) = 57)), if_pos (by decide : (61 : Fin 64) = 30 ∨ (61 : Fin 64) = 61)]; linarith only [hsumG2, hgap_nn 30, hgap_nn 61]
        · have hnot : i ≠ 22 ∧ i ≠ 45 ∧ i ≠ 24 ∧ i ≠ 49 ∧ i ≠ 25 ∧ i ≠ 51 ∧ i ≠ 26 ∧ i ≠ 53 ∧
              i ≠ 28 ∧ i ≠ 57 ∧ i ≠ 30 ∧ i ≠ 61 := by
            simp only [G2, Finset.mem_insert, Finset.mem_singleton, not_or] at hiG2
            tauto
          simp only [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1,
            hnot.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2.1,
            hnot.2.2.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2.2.2, or_self, ↓reduceIte]
          have hsub : insert i G2 ⊆ univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hgap_nn k)
          rw [Finset.sum_insert hiG2] at hs
          have hG2val : ∑ k ∈ G2, gap k (q k) =
              gap 19 (q 19) + gap 39 (q 39) + gap 23 (q 23) +
              gap 22 (q 22) + gap 45 (q 45) + gap 24 (q 24) + gap 49 (q 49) +
              gap 25 (q 25) + gap 51 (q 51) + gap 26 (q 26) + gap 53 (q 53) +
              gap 28 (q 28) + gap 57 (q 57) + gap 30 (q 30) + gap 61 (q 61) := by
            dsimp only [G2]
            repeat rw [Finset.sum_insert (by decide)]
            rw [Finset.sum_singleton]
            ring
          linarith only [hs, hG2val]
      have hf23_i : (if i = 22 ∨ i = 45 then (0 : ℤ) else fine 23) ≤ fine 23 := by split_ifs <;> linarith only [hfine_nonneg 23]
      have hf25_i : (if i = 24 ∨ i = 49 then (0 : ℤ) else fine 25) ≤ fine 25 := by split_ifs <;> linarith only [hfine_nonneg 25]
      have hf26_i : (if i = 25 ∨ i = 51 then (0 : ℤ) else fine 26) ≤ fine 26 := by split_ifs <;> linarith only [hfine_nonneg 26]
      have hf27_i : (if i = 26 ∨ i = 53 then (0 : ℤ) else fine 27) ≤ fine 27 := by split_ifs <;> linarith only [hfine_nonneg 27]
      have hf29_i : (if i = 28 ∨ i = 57 then (0 : ℤ) else fine 29) ≤ fine 29 := by split_ifs <;> linarith only [hfine_nonneg 29]
      have hf31_i : (if i = 30 ∨ i = 61 then (0 : ℤ) else fine 31) ≤ fine 31 := by split_ifs <;> linarith only [hfine_nonneg 31]
      have hif : ∀ (p : Prop) [Decidable p] (x y : ℤ),
          (if p then (0 : ℤ) else x + y) = (if p then 0 else x) + (if p then 0 else y) := by
        intro p _ x y; split_ifs <;> omega
      simp only [hif] at hsub_gap ⊢
      linarith only [hsub_gap, hdisj_fine, hfine_nonneg 15, hfine_nonneg 16, hfine_nonneg 21, hfine_nonneg 28, hfine_nonneg 32, hf23_i, hf25_i, hf26_i, hf27_i, hf29_i, hf31_i]
    have hb23_i : (if i = 22 ∨ i = 45 then (0 : ℤ) else 88) ≤
        (if i = 22 ∨ i = 45 then 0 else gap 22 (q 22) + gap 45 (q 45) + fine 23) := by split_ifs <;> linarith only [hb23]
    have hb25_i : (if i = 24 ∨ i = 49 then (0 : ℤ) else 80) ≤
        (if i = 24 ∨ i = 49 then 0 else gap 24 (q 24) + gap 49 (q 49) + fine 25) := by split_ifs <;> linarith only [hb25]
    have hb26_i : (if i = 25 ∨ i = 51 then (0 : ℤ) else 16) ≤
        (if i = 25 ∨ i = 51 then 0 else gap 25 (q 25) + gap 51 (q 51) + fine 26) := by split_ifs <;> linarith only [hb26]
    have hb27_i : (if i = 26 ∨ i = 53 then (0 : ℤ) else 72) ≤
        (if i = 26 ∨ i = 53 then 0 else gap 26 (q 26) + gap 53 (q 53) + fine 27) := by split_ifs <;> linarith only [hb27]
    have hb29_i : (if i = 28 ∨ i = 57 then (0 : ℤ) else 16) ≤
        (if i = 28 ∨ i = 57 then 0 else gap 28 (q 28) + gap 57 (q 57) + fine 29) := by split_ifs <;> linarith only [hb29]
    have hb31_i : (if i = 30 ∨ i = 61 then (0 : ℤ) else 48) ≤
        (if i = 30 ∨ i = 61 then 0 else gap 30 (q 30) + gap 61 (q 61) + fine 31) := by split_ifs <;> linarith only [hb31]
    have hsplit : ∀ (p : Prop) [Decidable p] (c : ℤ), (if p then (0 : ℤ) else c) + (if p then c else 0) = c := by
      intro p _ c; split_ifs <;> omega
    linarith only [hkept_val, hdrop_eq, hb20, hb24, hb23_i, hb25_i, hb26_i, hb27_i, hb29_i, hb31_i, hsplit (i = 22 ∨ i = 45) 88, hsplit (i = 24 ∨ i = 49) 80, hsplit (i = 25 ∨ i = 51) 16, hsplit (i = 26 ∨ i = 53) 72, hsplit (i = 28 ∨ i = 57) 16, hsplit (i = 30 ∨ i = 61) 48]
  linarith only [hpure, hkeep]

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
