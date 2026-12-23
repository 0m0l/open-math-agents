import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1 of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @sbkoth

/-! # Delacorte 7×7 antipodal-corner case: classify the remaining two corners

In `H1` of `R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1`, label 48 sits at a corner and label 24 sits
at its antipode. By `D₄` reflection symmetry we normalize `g 47 = (0, 0)` and `g 23 = (6, 6)`.

Using the radial price certificate (`∑ U + ∑ V = 229952`, excess `1184` over `4 * 57192 = 228768`),
the seven disjoint divisor pairs `d = 17..23` contribute `472` and the divisor triple `d = 16`
(`{15, 31, 47}`) contributes `64`, leaving slack `648`.

1. **Both remaining corners lie in `{30, 36, 40, 42}`** (indices `{29, 35, 39, 41}`). If either
   remaining corner holds any other label `i`, then `gap i s - base_drop i ≥ 328` and at least two
   of `{30, 36, 42}` lie off the corners, contributing pure gaps summing to at least `504` (with
   no overlap with kept pair bases ≥ `280`), forcing total penalty `≥ 1216 ≥ 1184`.
2. **Label 40 cannot share the remaining corners with 30, 42, or 36:**
   - `{30, 40}`: pairs `17..23` + triple `16` + non-corner `36` (`+288`) & `42` (`+272`) + triple
     `15` (`≥ 160`) give `1256 ≥ 1184`.
   - `{40, 42}`: pairs `17..23` + triple `16` + non-corner `36` (`+288`) + triple `15` with `30`
     off-corner (`≥ 256`) + triple `14` with `42` at a corner (`≥ 88`) + parity triple `13`
     (`≥ 16`) give `1184 ≥ 1184`.
   - `{36, 40}` (normalizing `g 39 = (6, 0)` by `Prod.swap` if needed): pairs `17,19,20,22,23`
     (`320`) + combined `d = 16, 8` box bound (`≥ 128`) + parity triple `13` (`≥ 16`) + combined
     `d = 18, 12` (`≥ 40`) + triple `15` with `30` off-corner (`≥ 256`) + combined `d = 21, 14`
     with `42` off-corner (`≥ 448`) give `1208 ≥ 1184`.

Only `{36, 42}` (`H1`) and `{30, 36} ∪ {30, 42}` (`H2`) survive. -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

private abbrev X (s : Fin 7 × Fin 7) : ℤ := 2 * (s.1.val : ℤ) - 6
private abbrev Y (s : Fin 7 × Fin 7) : ℤ := 2 * (s.2.val : ℤ) - 6
private abbrev R (s : Fin 7 × Fin 7) : ℤ := (X s)^2 + (Y s)^2

private abbrev labels (d : ℕ) : Finset (Fin 49) := univ.filter (fun i => d ∣ i.val + 1)

private def W (i : Fin 49) : ℤ :=
  (#[49,73,81,97,85,121,91,121,111,125,89,161,85,133,141,145,81,163,85,165,147,133,93,201,85,109,111,157,49,197,49,145,121,105,127,203,49,109,117,189,49,205,49,157,171,117,49,225,91] : Array ℤ)[i.val]?.getD 0

private def U (i : Fin 49) : ℤ :=
  (#[0,192,256,544,320,1272,424,1272,920,1432,384,2960,320,1752,2072,2232,256,3064,320,3168,2312,1752,464,5312,320,856,920,2752,0,5024,0,2232,1272,728,1512,5456,0,856,1128,4448,0,5600,0,2752,3480,1128,0,7040,424] : Array ℤ)[i.val]?.getD 0

private def V (s : Fin 7 × Fin 7) : ℤ :=
  (#[9160,5412,3568,3084,3568,5412,9160,5412,2632,1396,1040,1396,2632,5412,3568,1396,392,196,392,1396,3568,3084,1040,196,0,196,1040,3084,3568,1396,392,196,392,1396,3568,5412,2632,1396,1040,1396,2632,5412,9160,5412,3568,3084,3568,5412,9160] : Array ℤ)[7 * s.1.val + s.2.val]?.getD 0

private def gap (i : Fin 49) (s : Fin 7 × Fin 7) : ℤ := U i + V s - W i * R s

private def baseDrop (i : Fin 49) : ℤ :=
  if i = 16 ∨ i = 33 then 56
  else if i = 17 ∨ i = 35 then 24
  else if i = 18 ∨ i = 37 then 88
  else if i = 19 ∨ i = 39 then 32
  else if i = 20 ∨ i = 41 then 128
  else if i = 21 ∨ i = 43 then 40
  else if i = 22 ∨ i = 45 then 104
  else if i = 15 ∨ i = 31 then 64
  else 0

private def obj (g : Fin 49 → Fin 7 × Fin 7) : ℤ :=
  ∑ d ∈ Icc 1 (49/2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((X (g i))^2 + (Y (g i))^2)) -
       (∑ i ∈ s, X (g i))^2 - (∑ i ∈ s, Y (g i))^2)

private lemma obj_flip_x (g : Fin 49 → Fin 7 × Fin 7) :
    obj (fun i => ((g i).1.rev, (g i).2)) = obj g := by
  unfold obj
  apply Finset.sum_congr rfl
  intro d _
  have hX (i : Fin 49) : X ((g i).1.rev, (g i).2) = -X (g i) := by
    simp only [X, Fin.val_rev]; omega
  simp only [hX, neg_sq, Finset.sum_neg_distrib]

private lemma obj_flip_y (g : Fin 49 → Fin 7 × Fin 7) :
    obj (fun i => ((g i).1, (g i).2.rev)) = obj g := by
  unfold obj
  apply Finset.sum_congr rfl
  intro d _
  have hY (i : Fin 49) : Y ((g i).1, (g i).2.rev) = -Y (g i) := by
    simp only [Y, Fin.val_rev]; omega
  simp only [hY, neg_sq, Finset.sum_neg_distrib]

private lemma obj_swap (g : Fin 49 → Fin 7 × Fin 7) :
    obj (fun i => Prod.swap (g i)) = obj g := by
  unfold obj
  apply Finset.sum_congr rfl
  intro d _
  simp only [X, Y, Prod.swap]
  have hs : ∀ s : Finset (Fin 49),
      (∑ i ∈ s, ((2 * ((g i).2.val : ℤ) - 6)^2 + (2 * ((g i).1.val : ℤ) - 6)^2)) =
      ∑ i ∈ s, ((2 * ((g i).1.val : ℤ) - 6)^2 + (2 * ((g i).2.val : ℤ) - 6)^2) :=
    fun s => Finset.sum_congr rfl fun _ _ => add_comm _ _
  rw [hs]
  ring

private lemma R_flip_x (s : Fin 7 × Fin 7) : R (s.1.rev, s.2) = R s := by
  have h : ((s.1.rev : ℕ) : ℤ) = 6 - (s.1.val : ℤ) := by simp only [Fin.val_rev]; omega
  simp only [R, X, Y, h]; ring

private lemma R_flip_y (s : Fin 7 × Fin 7) : R (s.1, s.2.rev) = R s := by
  have h : ((s.2.rev : ℕ) : ℤ) = 6 - (s.2.val : ℤ) := by simp only [Fin.val_rev]; omega
  simp only [R, X, Y, h]; ring

private lemma R_swap (s : Fin 7 × Fin 7) : R (Prod.swap s) = R s := by
  simp only [R, X, Y, Prod.swap]; ring

private lemma minSqToBox_le (u : ℤ) (t : Fin 7) :
    (if u > 6 then (u - 6)^2 else if u < -6 then (u + 6)^2 else 0) ≤ (u + (2 * (t.val : ℤ) - 6))^2 := by
  have ht0 : (0 : ℤ) ≤ t.val := Int.natCast_nonneg _
  have ht6 : (t.val : ℤ) ≤ 6 := by omega
  split_ifs with h1 h2
  · nlinarith
  · nlinarith
  · positivity

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma weight_eq : ∀ i : Fin 49,
    (∑ d ∈ Icc 1 24, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) = W i := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma allowed : ∀ (i : Fin 49) (s : Fin 7 × Fin 7), 0 ≤ gap i s := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma money : (∑ i : Fin 49, U i) + (∑ s : Fin 7 × Fin 7, V s) = (229952 : ℤ) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma corner_drop_lb : ∀ (i : Fin 49) (s : Fin 7 × Fin 7),
    R s = 72 → i ≠ 47 → i ≠ 23 → i ≠ 29 → i ≠ 35 → i ≠ 39 → i ≠ 41 →
    328 ≤ gap i s - baseDrop i := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma corner_classify : ∀ s : Fin 7 × Fin 7, R s = 72 →
    s = (0, 0) ∨ s = (6, 6) ∨ s = (0, 6) ∨ s = (6, 0) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap41_nc : ∀ s : Fin 7 × Fin 7, R s ≠ 72 → 352 ≤ gap 41 s := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap35_nc : ∀ s : Fin 7 × Fin 7, R s ≠ 72 → 312 ≤ gap 35 s := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap29_nc : ∀ s : Fin 7 × Fin 7, R s ≠ 72 → 192 ≤ gap 29 s := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap41_not52 : ∀ s : Fin 7 × Fin 7, R s ≠ 72 → R s ≠ 52 → 968 ≤ gap 41 s := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap29_not52 : ∀ s : Fin 7 × Fin 7, R s ≠ 72 → R s ≠ 52 → 712 ≤ gap 29 s := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap12_par : ∀ s : Fin 7 × Fin 7, 16 ≤ gap 12 s ∨ (X s % 4 = 0 ∧ Y s % 4 = 0) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap25_par : ∀ s : Fin 7 × Fin 7, 16 ≤ gap 25 s ∨ (X s % 4 = 0 ∧ Y s % 4 = 0) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap38_par : ∀ s : Fin 7 × Fin 7, 16 ≤ gap 38 s ∨ (X s + Y s) % 4 = 2 := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair17_lb : ∀ (a b : Fin 7 × Fin 7),
    56 ≤ gap 16 a + gap 33 b + 16 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair18_lb : ∀ (a b : Fin 7 × Fin 7),
    24 ≤ gap 17 a + gap 35 b + 6 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair18_nc_lb : ∀ (a b : Fin 7 × Fin 7), R b ≠ 72 →
    312 ≤ gap 17 a + gap 35 b + 6 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair19_lb : ∀ (a b : Fin 7 × Fin 7),
    88 ≤ gap 18 a + gap 37 b + 18 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair20_lb : ∀ (a b : Fin 7 × Fin 7),
    32 ≤ gap 19 a + gap 39 b + 8 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair21_lb : ∀ (a b : Fin 7 × Fin 7),
    128 ≤ gap 20 a + gap 41 b + 12 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair21_nc_lb : ∀ (a b : Fin 7 × Fin 7), R b ≠ 72 →
    400 ≤ gap 20 a + gap 41 b + 12 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair21_52_lb : ∀ (a b : Fin 7 × Fin 7), R b = 52 →
    400 ≤ gap 20 a + gap 41 b + 12 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair22_lb : ∀ (a b : Fin 7 × Fin 7),
    40 ≤ gap 21 a + gap 43 b + 10 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair23_lb : ∀ (a b : Fin 7 × Fin 7),
    104 ≤ gap 22 a + gap 45 b + 22 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma t16_lb : ∀ (a b : Fin 7 × Fin 7),
    a ≠ b → a ≠ (0, 0) → a ≠ (6, 6) → b ≠ (0, 0) → b ≠ (6, 6) →
    64 ≤ gap 15 a + gap 31 b + 8 * ((X a + X b - 6)^2 + (Y a + Y b - 6)^2) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma t16_8_box_lb : ∀ (a b : Fin 7 × Fin 7),
    a ≠ b → a ≠ (0, 0) → a ≠ (6, 6) → a ≠ (0, 6) → a ≠ (6, 0) →
    b ≠ (0, 0) → b ≠ (6, 6) → b ≠ (0, 6) → b ≠ (6, 0) →
    128 ≤ gap 15 a + gap 31 b + 8 * ((X a + X b - 6)^2 + (Y a + Y b - 6)^2) +
      4 * ((if X a + X b + 6 > 6 then (X a + X b)^2 else if X a + X b + 6 < -6 then (X a + X b + 12)^2 else 0) +
           (if Y a + Y b - 6 > 6 then (Y a + Y b - 12)^2 else if Y a + Y b - 6 < -6 then (Y a + Y b)^2 else 0)) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma p18_12_lb : ∀ (a b c : Fin 7 × Fin 7),
    (b = (0, 6) ∨ b = (6, 0)) →
    gap 17 a = 0 → gap 11 c = 0 → a ≠ c →
    40 ≤ 6 * ((X a + X b)^2 + (Y a + Y b)^2) + 4 * ((X c + X b)^2 + (Y c + Y b)^2) := by
  have hsub : ∀ b ∈ ({(0, 6), (6, 0)} : Finset (Fin 7 × Fin 7)),
      ∀ a ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 17 s = 0),
      ∀ c ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 11 s = 0),
      a ≠ c →
      40 ≤ 6 * ((X a + X b)^2 + (Y a + Y b)^2) + 4 * ((X c + X b)^2 + (Y c + Y b)^2) := by
    decide +kernel
  intro a b c hb ha hc hac
  apply hsub b (by rcases hb with rfl | rfl <;> simp) a (by simp [ha]) c (by simp [hc]) hac

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap35_pos_ge40 : ∀ s : Fin 7 × Fin 7, s ≠ (0, 0) → s ≠ (6, 6) → gap 35 s = 0 ∨ 40 ≤ gap 35 s := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap35_zero_corner : ∀ s : Fin 7 × Fin 7, s ≠ (0, 0) → s ≠ (6, 6) → gap 35 s = 0 → s = (0, 6) ∨ s = (6, 0) := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap17_pos_ge40 : ∀ s : Fin 7 × Fin 7, gap 17 s = 0 ∨ 40 ≤ gap 17 s := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma gap11_pos_ge40 : ∀ s : Fin 7 × Fin 7, gap 11 s = 0 ∨ 40 ≤ gap 11 s := by
  decide +kernel

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma t15_corner_lb : ∀ (a b e : Fin 7 × Fin 7),
    (b = (0, 6) ∨ b = (6, 0)) → a ≠ e → a ≠ b → e ≠ b →
    160 ≤ gap 14 a + gap 44 e + 8 * ((X a + X b + X e)^2 + (Y a + Y b + Y e)^2) := by
  have hsub : ∀ b ∈ ({(0, 6), (6, 0)} : Finset (Fin 7 × Fin 7)),
      ∀ a ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 14 s < 160),
      ∀ e ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 44 s < 160),
      a = e ∨ a = b ∨ e = b ∨
      160 ≤ gap 14 a + gap 44 e + 8 * ((X a + X b + X e)^2 + (Y a + Y b + Y e)^2) := by
    decide +kernel
  intro a b e hb hae hab heb
  by_cases ha : 160 ≤ gap 14 a
  · have := allowed 44 e; nlinarith
  by_cases he : 160 ≤ gap 44 e
  · have := allowed 14 a; nlinarith
  rcases hsub b (by rcases hb with rfl | rfl <;> simp) a (by simp; omega) e (by simp; omega) with h | h | h | h
  · exact absurd h hae
  · exact absurd h hab
  · exact absurd h heb
  · exact h

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma t15_52_lb : ∀ (a b e : Fin 7 × Fin 7),
    R b = 52 → a ≠ e →
    64 ≤ gap 14 a + gap 44 e + 8 * ((X a + X b + X e)^2 + (Y a + Y b + Y e)^2) := by
  have hsub : ∀ b ∈ univ.filter (fun s : Fin 7 × Fin 7 => R s = 52),
      ∀ a ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 14 s < 64),
      ∀ e ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 44 s < 64),
      a ≠ e →
      64 ≤ gap 14 a + gap 44 e + 8 * ((X a + X b + X e)^2 + (Y a + Y b + Y e)^2) := by
    decide +kernel
  intro a b e hb hae
  by_cases ha : 64 ≤ gap 14 a
  · have := allowed 44 e; nlinarith
  by_cases he : 64 ≤ gap 44 e
  · have := allowed 14 a; nlinarith
  exact hsub b (by simp [hb]) a (by simp; omega) e (by simp; omega) hae

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma t14_corner_lb : ∀ (b c d : Fin 7 × Fin 7),
    (b = (0, 6) ∨ b = (6, 0)) → c ≠ d → c ≠ b → d ≠ b →
    88 ≤ gap 13 c + gap 27 d + 6 * ((X c + X d + X b)^2 + (Y c + Y d + Y b)^2) := by
  have hsub : ∀ b ∈ ({(0, 6), (6, 0)} : Finset (Fin 7 × Fin 7)),
      ∀ c ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 13 s < 88),
      ∀ d ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 27 s < 88),
      c = d ∨ c = b ∨ d = b ∨
      88 ≤ gap 13 c + gap 27 d + 6 * ((X c + X d + X b)^2 + (Y c + Y d + Y b)^2) := by
    decide +kernel
  intro b c d hb hcd hcb hdb
  by_cases hc : 88 ≤ gap 13 c
  · have := allowed 27 d; nlinarith
  by_cases hd : 88 ≤ gap 27 d
  · have := allowed 13 c; nlinarith
  rcases hsub b (by rcases hb with rfl | rfl <;> simp) c (by simp; omega) d (by simp; omega) with h | h | h | h
  · exact absurd h hcd
  · exact absurd h hcb
  · exact absurd h hdb
  · exact h

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma t14_52_lb : ∀ (b c d : Fin 7 × Fin 7),
    R b = 52 → c ≠ d → c ≠ b → d ≠ b →
    48 ≤ gap 13 c + gap 27 d + 6 * ((X c + X d + X b)^2 + (Y c + Y d + Y b)^2) := by
  have hsub : ∀ b ∈ univ.filter (fun s : Fin 7 × Fin 7 => R s = 52),
      ∀ c ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 13 s < 48),
      ∀ d ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 27 s < 48),
      c = d ∨ c = b ∨ d = b ∨
      48 ≤ gap 13 c + gap 27 d + 6 * ((X c + X d + X b)^2 + (Y c + Y d + Y b)^2) := by
    decide +kernel
  intro b c d hb hcd hcb hdb
  by_cases hc : 48 ≤ gap 13 c
  · have := allowed 27 d; nlinarith
  by_cases hd : 48 ≤ gap 27 d
  · have := allowed 13 c; nlinarith
  rcases hsub b (by simp [hb]) c (by simp; omega) d (by simp; omega) with h | h | h | h
  · exact absurd h hcd
  · exact absurd h hcb
  · exact absurd h hdb
  · exact h

private lemma t13_lb (a b c : Fin 7 × Fin 7) :
    16 ≤ gap 12 a + gap 25 b + gap 38 c + 12 * ((X a + X b + X c)^2 + (Y a + Y b + Y c)^2) := by
  rcases gap12_par a with ha | ⟨hax, hay⟩
  · have := allowed 25 b; have := allowed 38 c; nlinarith
  rcases gap25_par b with hb | ⟨hbx, hby⟩
  · have := allowed 12 a; have := allowed 38 c; nlinarith
  rcases gap38_par c with hc | hcs
  · have := allowed 12 a; have := allowed 25 b; nlinarith
  have hne : X a + X b + X c ≠ 0 ∨ Y a + Y b + Y c ≠ 0 := by omega
  have hsq : 4 ≤ (X a + X b + X c)^2 + (Y a + Y b + Y c)^2 := by
    rcases hne with hx | hy
    · have hd : (2 : ℤ) ∣ X a + X b + X c := by simp only [X]; omega
      rcases hd with ⟨k, hk⟩
      have hk' : k ≠ 0 := by omega
      have hk1 : 1 ≤ k^2 := by rcases lt_or_gt_of_ne hk' with h | h <;> nlinarith
      have hy0 : 0 ≤ (Y a + Y b + Y c)^2 := sq_nonneg _
      have hx4 : 4 ≤ (X a + X b + X c)^2 := by rw [hk]; nlinarith
      linarith
    · have hd : (2 : ℤ) ∣ Y a + Y b + Y c := by simp only [Y]; omega
      rcases hd with ⟨k, hk⟩
      have hk' : k ≠ 0 := by omega
      have hk1 : 1 ≤ k^2 := by rcases lt_or_gt_of_ne hk' with h | h <;> nlinarith
      have hx0 : 0 ≤ (X a + X b + X c)^2 := sq_nonneg _
      have hy4 : 4 ≤ (Y a + Y b + Y c)^2 := by rw [hk]; nlinarith
      linarith
  have := allowed 12 a; have := allowed 25 b; have := allowed 38 c; nlinarith

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma members_eq :
    labels 8 = ({7, 15, 23, 31, 39, 47} : Finset (Fin 49)) ∧
    labels 12 = ({11, 23, 35, 47} : Finset (Fin 49)) ∧
    labels 13 = ({12, 25, 38} : Finset (Fin 49)) ∧
    labels 14 = ({13, 27, 41} : Finset (Fin 49)) ∧
    labels 15 = ({14, 29, 44} : Finset (Fin 49)) ∧
    labels 16 = ({15, 31, 47} : Finset (Fin 49)) ∧
    labels 17 = ({16, 33} : Finset (Fin 49)) ∧
    labels 18 = ({17, 35} : Finset (Fin 49)) ∧
    labels 19 = ({18, 37} : Finset (Fin 49)) ∧
    labels 20 = ({19, 39} : Finset (Fin 49)) ∧
    labels 21 = ({20, 41} : Finset (Fin 49)) ∧
    labels 22 = ({21, 43} : Finset (Fin 49)) ∧
    labels 23 = ({22, 45} : Finset (Fin 49)) := by
  decide +kernel

private lemma totients_eq :
    Nat.totient 8 = 4 ∧ Nat.totient 12 = 4 ∧ Nat.totient 13 = 12 ∧ Nat.totient 14 = 6 ∧
    Nat.totient 15 = 8 ∧ Nat.totient 16 = 8 ∧ Nat.totient 17 = 16 ∧ Nat.totient 18 = 6 ∧
    Nat.totient 19 = 18 ∧ Nat.totient 20 = 8 ∧ Nat.totient 21 = 12 ∧ Nat.totient 22 = 10 ∧
    Nat.totient 23 = 22 := by
  decide

private lemma ledger_eq (g : Fin 49 → Fin 7 × Fin 7) (inj : Function.Injective g) :
    obj g = 229952 - ((∑ i : Fin 49, gap i (g i)) +
      ∑ d ∈ Icc 1 24, (d.totient : ℤ) * ((∑ i ∈ labels d, X (g i))^2 + (∑ i ∈ labels d, Y (g i))^2)) := by
  have dissection : (∑ i : Fin 49, W i * R (g i)) =
      ∑ d ∈ Icc 1 24, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, R (g i)) := by
    simp only [← weight_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    rw [show labels d = univ.filter (fun i => i ∈ labels d) by ext; simp]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ labels d <;> simp [h]
  let e : Fin 49 ≃ Fin 7 × Fin 7 := Equiv.ofBijective g
    ⟨inj, (Finite.injective_iff_surjective_of_equiv finProdFinEquiv.symm).mp inj⟩
  have site : (∑ i : Fin 49, V (g i)) = ∑ s : Fin 7 × Fin 7, V s := e.sum_comp V
  have ledger : (∑ i : Fin 49, gap i (g i)) = 229952 - (∑ i : Fin 49, W i * R (g i)) := by
    simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, site, money]
  have hsplit : obj g =
      (∑ d ∈ Icc 1 24, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, R (g i))) -
      ∑ d ∈ Icc 1 24, (d.totient : ℤ) * ((∑ i ∈ labels d, X (g i))^2 + (∑ i ∈ labels d, Y (g i))^2) := by
    unfold obj
    rw [show (49 / 2 : ℕ) = 24 by norm_num, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [labels, R]
    ring
  linarith [dissection, ledger]

private def fine (g : Fin 49 → Fin 7 × Fin 7) (d : ℕ) : ℤ := (d.totient : ℤ) *
  ((∑ i ∈ labels d, X (g i))^2 + (∑ i ∈ labels d, Y (g i))^2)

private lemma fine_expand (g : Fin 49 → Fin 7 × Fin 7) (hg47 : g 47 = (0, 0)) (hg23 : g 23 = (6, 6)) :
    fine g 8 = 4 * ((X (g 7) + X (g 15) + X (g 31) + X (g 39))^2 + (Y (g 7) + Y (g 15) + Y (g 31) + Y (g 39))^2) ∧
    fine g 12 = 4 * ((X (g 11) + X (g 35))^2 + (Y (g 11) + Y (g 35))^2) ∧
    fine g 13 = 12 * ((X (g 12) + X (g 25) + X (g 38))^2 + (Y (g 12) + Y (g 25) + Y (g 38))^2) ∧
    fine g 14 = 6 * ((X (g 13) + X (g 27) + X (g 41))^2 + (Y (g 13) + Y (g 27) + Y (g 41))^2) ∧
    fine g 15 = 8 * ((X (g 14) + X (g 29) + X (g 44))^2 + (Y (g 14) + Y (g 29) + Y (g 44))^2) ∧
    fine g 16 = 8 * ((X (g 15) + X (g 31) - 6)^2 + (Y (g 15) + Y (g 31) - 6)^2) ∧
    fine g 17 = 16 * ((X (g 16) + X (g 33))^2 + (Y (g 16) + Y (g 33))^2) ∧
    fine g 18 = 6 * ((X (g 17) + X (g 35))^2 + (Y (g 17) + Y (g 35))^2) ∧
    fine g 19 = 18 * ((X (g 18) + X (g 37))^2 + (Y (g 18) + Y (g 37))^2) ∧
    fine g 20 = 8 * ((X (g 19) + X (g 39))^2 + (Y (g 19) + Y (g 39))^2) ∧
    fine g 21 = 12 * ((X (g 20) + X (g 41))^2 + (Y (g 20) + Y (g 41))^2) ∧
    fine g 22 = 10 * ((X (g 21) + X (g 43))^2 + (Y (g 21) + Y (g 43))^2) ∧
    fine g 23 = 22 * ((X (g 22) + X (g 45))^2 + (Y (g 22) + Y (g 45))^2) := by
  obtain ⟨m8, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23⟩ := members_eq
  obtain ⟨t8, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23⟩ := totients_eq
  have hX47 : X (g 47) = -6 := by simp [hg47, X]
  have hY47 : Y (g 47) = -6 := by simp [hg47, Y]
  have hX23 : X (g 23) = 6 := by simp [hg23, X]
  have hY23 : Y (g 23) = 6 := by simp [hg23, Y]
  have sum6 (f : Fin 49 → ℤ) (a b c d e k : Fin 49)
      (ha : a ∉ ({b,c,d,e,k} : Finset (Fin 49))) (hb : b ∉ ({c,d,e,k} : Finset (Fin 49)))
      (hc : c ∉ ({d,e,k} : Finset (Fin 49))) (hd : d ∉ ({e,k} : Finset (Fin 49))) (he : e ≠ k) :
      ∑ i ∈ ({a,b,c,d,e,k} : Finset (Fin 49)), f i = f a + f b + f c + f d + f e + f k := by
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_insert hd, Finset.sum_pair he]; ring
  have sum4 (f : Fin 49 → ℤ) (a b c d : Fin 49)
      (ha : a ∉ ({b,c,d} : Finset (Fin 49))) (hb : b ∉ ({c,d} : Finset (Fin 49))) (hc : c ≠ d) :
      ∑ i ∈ ({a,b,c,d} : Finset (Fin 49)), f i = f a + f b + f c + f d := by
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_pair hc]; ring
  have sum3 (f : Fin 49 → ℤ) (a b c : Fin 49)
      (ha : a ∉ ({b,c} : Finset (Fin 49))) (hb : b ≠ c) :
      ∑ i ∈ ({a,b,c} : Finset (Fin 49)), f i = f a + f b + f c := by
    rw [Finset.sum_insert ha, Finset.sum_pair hb]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [fine]; rw [m8, t8, sum6 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide), sum6 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide), hX47, hY47, hX23, hY23]; ring
  · dsimp only [fine]; rw [m12, t12, sum4 _ _ _ _ _ (by decide) (by decide) (by decide), sum4 _ _ _ _ _ (by decide) (by decide) (by decide), hX47, hY47, hX23, hY23]; ring
  · dsimp only [fine]; rw [m13, t13, sum3 _ _ _ _ (by decide) (by decide), sum3 _ _ _ _ (by decide) (by decide)]; ring
  · dsimp only [fine]; rw [m14, t14, sum3 _ _ _ _ (by decide) (by decide), sum3 _ _ _ _ (by decide) (by decide)]; ring
  · dsimp only [fine]; rw [m15, t15, sum3 _ _ _ _ (by decide) (by decide), sum3 _ _ _ _ (by decide) (by decide)]; ring
  · dsimp only [fine]; rw [m16, t16, sum3 _ _ _ _ (by decide) (by decide), sum3 _ _ _ _ (by decide) (by decide), hX47, hY47]; ring
  · dsimp only [fine]; rw [m17, t17, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
  · dsimp only [fine]; rw [m18, t18, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
  · dsimp only [fine]; rw [m19, t19, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
  · dsimp only [fine]; rw [m20, t20, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
  · dsimp only [fine]; rw [m21, t21, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
  · dsimp only [fine]; rw [m22, t22, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
  · dsimp only [fine]; rw [m23, t23, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring

set_option maxHeartbeats 400000 in
private lemma close_36_40_norm (g : Fin 49 → Fin 7 × Fin 7) (inj : Function.Injective g)
    (hg47 : g 47 = (0, 0)) (hg23 : g 23 = (6, 6))
    (hg39 : g 39 = (6, 0)) (hg35 : g 35 = (0, 6)) :
    obj g ≤ 4 * (57192 : ℤ) := by
  have fine_nonneg (d : ℕ) : 0 ≤ fine g d := by dsimp only [fine]; positivity
  have nonneg (i : Fin 49) : 0 ≤ gap i (g i) := allowed i (g i)
  have obj_eq := ledger_eq g inj
  suffices hpen : 1184 ≤ (∑ i : Fin 49, gap i (g i)) + ∑ d ∈ Icc 1 24, fine g d by
    change obj g = 229952 - ((∑ i : Fin 49, gap i (g i)) + ∑ d ∈ Icc 1 24, fine g d) at obj_eq
    linarith
  obtain ⟨hf8, hf12, hf13, hf14, hf15, hf16, hf17, hf18, hf19, hf20, hf21, hf22, hf23⟩ := fine_expand g hg47 hg23
  have p17 : 56 ≤ gap 16 (g 16) + gap 33 (g 33) + fine g 17 := by rw [hf17]; exact pair17_lb _ _
  have p19 : 88 ≤ gap 18 (g 18) + gap 37 (g 37) + fine g 19 := by rw [hf19]; exact pair19_lb _ _
  have p20 : 32 ≤ gap 19 (g 19) + gap 39 (g 39) + fine g 20 := by rw [hf20]; exact pair20_lb _ _
  have p22 : 40 ≤ gap 21 (g 21) + gap 43 (g 43) + fine g 22 := by rw [hf22]; exact pair22_lb _ _
  have p23 : 104 ≤ gap 22 (g 22) + gap 45 (g 45) + fine g 23 := by rw [hf23]; exact pair23_lb _ _
  have pt13 : 16 ≤ gap 12 (g 12) + gap 25 (g 25) + gap 38 (g 38) + fine g 13 := by rw [hf13]; exact t13_lb _ _ _
  have hne_c (k : Fin 49) (h47 : k ≠ 47) (h23 : k ≠ 23) (h39 : k ≠ 39) (h35 : k ≠ 35) :
      g k ≠ (0, 0) ∧ g k ≠ (6, 6) ∧ g k ≠ (0, 6) ∧ g k ≠ (6, 0) :=
    ⟨fun h => h47 (inj (h.trans hg47.symm)), fun h => h23 (inj (h.trans hg23.symm)),
     fun h => h35 (inj (h.trans hg35.symm)), fun h => h39 (inj (h.trans hg39.symm))⟩
  have h16_8 : 128 ≤ gap 7 (g 7) + gap 15 (g 15) + gap 31 (g 31) + fine g 16 + fine g 8 := by
    have h15 := hne_c 15 (by decide) (by decide) (by decide) (by decide)
    have h31 := hne_c 31 (by decide) (by decide) (by decide) (by decide)
    have hbox := t16_8_box_lb (g 15) (g 31) (fun h => by have := inj h; omega)
      h15.1 h15.2.1 h15.2.2.1 h15.2.2.2 h31.1 h31.2.1 h31.2.2.1 h31.2.2.2
    have hX39 : X (g 39) = 6 := by simp [hg39, X]
    have hY39 : Y (g 39) = -6 := by simp [hg39, Y]
    have hbx := minSqToBox_le (X (g 15) + X (g 31) + 6) (g 7).1
    have hby := minSqToBox_le (Y (g 15) + Y (g 31) - 6) (g 7).2
    have hx_eq : (if X (g 15) + X (g 31) + 6 > 6 then (X (g 15) + X (g 31))^2
                  else if X (g 15) + X (g 31) + 6 < -6 then (X (g 15) + X (g 31) + 12)^2 else 0) =
                 (if X (g 15) + X (g 31) + 6 > 6 then (X (g 15) + X (g 31) + 6 - 6)^2
                  else if X (g 15) + X (g 31) + 6 < -6 then (X (g 15) + X (g 31) + 6 + 6)^2 else 0) := by ring_nf
    have hy_eq : (if Y (g 15) + Y (g 31) - 6 > 6 then (Y (g 15) + Y (g 31) - 12)^2
                  else if Y (g 15) + Y (g 31) - 6 < -6 then (Y (g 15) + Y (g 31))^2 else 0) =
                 (if Y (g 15) + Y (g 31) - 6 > 6 then (Y (g 15) + Y (g 31) - 6 - 6)^2
                  else if Y (g 15) + Y (g 31) - 6 < -6 then (Y (g 15) + Y (g 31) - 6 + 6)^2 else 0) := by ring_nf
    have hg7 := allowed 7 (g 7)
    rw [hf16, hf8, hX39, hY39]
    have hbx' : (if X (g 15) + X (g 31) + 6 > 6 then (X (g 15) + X (g 31))^2
                 else if X (g 15) + X (g 31) + 6 < -6 then (X (g 15) + X (g 31) + 12)^2 else 0) ≤
                (X (g 7) + X (g 15) + X (g 31) + 6)^2 := by
      rw [hx_eq]; dsimp only [X] at hbx ⊢; linarith
    have hby' : (if Y (g 15) + Y (g 31) - 6 > 6 then (Y (g 15) + Y (g 31) - 12)^2
                 else if Y (g 15) + Y (g 31) - 6 < -6 then (Y (g 15) + Y (g 31))^2 else 0) ≤
                (Y (g 7) + Y (g 15) + Y (g 31) - 6)^2 := by
      rw [hy_eq]; dsimp only [Y] at hby ⊢; linarith
    linarith
  have h18_12 : 40 ≤ gap 11 (g 11) + gap 17 (g 17) + gap 35 (g 35) + fine g 18 + fine g 12 := by
    have h17p := gap17_pos_ge40 (g 17)
    have h11p := gap11_pos_ge40 (g 11)
    have h35p := nonneg 35; have h17n := nonneg 17; have h11n := nonneg 11
    have hf18n := fine_nonneg 18; have hf12n := fine_nonneg 12
    rcases h17p with h17z | h17g
    · rcases h11p with h11z | h11g
      · rw [hf18, hf12]
        have := p18_12_lb (g 17) (g 35) (g 11) (Or.inl hg35) h17z h11z (fun h => by have := inj h; omega)
        linarith
      · linarith
    · linarith
  have h15_nc : 256 ≤ gap 14 (g 14) + gap 29 (g 29) + gap 44 (g 44) + fine g 15 := by
    have h29nc : R (g 29) ≠ 72 := by
      intro hR
      have := corner_classify (g 29) hR
      rcases this with h | h | h | h
      · have := inj (h.trans hg47.symm); omega
      · have := inj (h.trans hg23.symm); omega
      · have := inj (h.trans hg35.symm); omega
      · have := inj (h.trans hg39.symm); omega
    by_cases h52 : R (g 29) = 52
    · have hg29 : 192 ≤ gap 29 (g 29) := gap29_nc (g 29) h29nc
      have ht := t15_52_lb (g 14) (g 29) (g 44) h52 (fun h => by have := inj h; omega)
      rw [hf15]; linarith
    · have hg29 : 712 ≤ gap 29 (g 29) := gap29_not52 (g 29) h29nc h52
      have := nonneg 14; have := nonneg 44; have := fine_nonneg 15; linarith
  have h21_14_nc : 448 ≤ gap 13 (g 13) + gap 20 (g 20) + gap 27 (g 27) + gap 41 (g 41) + fine g 21 + fine g 14 := by
    have h41nc : R (g 41) ≠ 72 := by
      intro hR
      have := corner_classify (g 41) hR
      rcases this with h | h | h | h
      · have := inj (h.trans hg47.symm); omega
      · have := inj (h.trans hg23.symm); omega
      · have := inj (h.trans hg35.symm); omega
      · have := inj (h.trans hg39.symm); omega
    by_cases h52 : R (g 41) = 52
    · have hp21 : 400 ≤ gap 20 (g 20) + gap 41 (g 41) + fine g 21 := by
        rw [hf21]; exact pair21_52_lb (g 20) (g 41) h52
      have ht14 : 48 ≤ gap 13 (g 13) + gap 27 (g 27) + fine g 14 := by
        rw [hf14]
        exact t14_52_lb (g 41) (g 13) (g 27) h52
          (fun h => by have := inj h; omega)
          (fun h => by have := inj h; omega)
          (fun h => by have := inj h; omega)
      linarith
    · have hg41 : 968 ≤ gap 41 (g 41) := gap41_not52 (g 41) h41nc h52
      have := nonneg 13; have := nonneg 20; have := nonneg 27
      have := fine_nonneg 21; have := fine_nonneg 14; linarith
  -- Sum all 27 distinct labels and 13 distinct divisors
  have hG : (gap 16 (g 16) + gap 33 (g 33)) + (gap 18 (g 18) + gap 37 (g 37)) +
      (gap 19 (g 19) + gap 39 (g 39)) + (gap 21 (g 21) + gap 43 (g 43)) +
      (gap 22 (g 22) + gap 45 (g 45)) + (gap 7 (g 7) + gap 15 (g 15) + gap 31 (g 31)) +
      (gap 12 (g 12) + gap 25 (g 25) + gap 38 (g 38)) +
      (gap 11 (g 11) + gap 17 (g 17) + gap 35 (g 35)) +
      (gap 14 (g 14) + gap 29 (g 29) + gap 44 (g 44)) +
      (gap 13 (g 13) + gap 20 (g 20) + gap 27 (g 27) + gap 41 (g 41)) ≤
      ∑ i : Fin 49, gap i (g i) := by
    let S : Finset (Fin 49) :=
      {7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 29, 31, 33, 35, 37, 38, 39, 41, 43, 44, 45}
    have hle : ∑ i ∈ S, gap i (g i) ≤ ∑ i : Fin 49, gap i (g i) :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => nonneg i)
    have hS : ∑ i ∈ S, gap i (g i) =
        gap 7 (g 7) + gap 11 (g 11) + gap 12 (g 12) + gap 13 (g 13) + gap 14 (g 14) + gap 15 (g 15) +
        gap 16 (g 16) + gap 17 (g 17) + gap 18 (g 18) + gap 19 (g 19) + gap 20 (g 20) + gap 21 (g 21) +
        gap 22 (g 22) + gap 25 (g 25) + gap 27 (g 27) + gap 29 (g 29) + gap 31 (g 31) + gap 33 (g 33) +
        gap 35 (g 35) + gap 37 (g 37) + gap 38 (g 38) + gap 39 (g 39) + gap 41 (g 41) + gap 43 (g 43) +
        gap 44 (g 44) + gap 45 (g 45) := by
      dsimp only [S]
      repeat' rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; ring
    linarith
  have hF : fine g 8 + fine g 12 + fine g 13 + fine g 14 + fine g 15 + fine g 16 + fine g 17 +
      fine g 18 + fine g 19 + fine g 20 + fine g 21 + fine g 22 + fine g 23 ≤ ∑ d ∈ Icc 1 24, fine g d := by
    let T : Finset ℕ := {8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23}
    have hle : ∑ d ∈ T, fine g d ≤ ∑ d ∈ Icc 1 24, fine g d :=
      Finset.sum_le_sum_of_subset_of_nonneg (by decide) (fun d _ _ => fine_nonneg d)
    have hT : ∑ d ∈ T, fine g d =
        fine g 8 + fine g 12 + fine g 13 + fine g 14 + fine g 15 + fine g 16 + fine g 17 +
        fine g 18 + fine g 19 + fine g 20 + fine g 21 + fine g 22 + fine g 23 := by
      dsimp only [T]
      repeat' rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; ring
    linarith
  linarith [p17, p19, p20, p22, p23, pt13, h16_8, h18_12, h15_nc, h21_14_nc, hG, hF]

set_option maxHeartbeats 400000 in
private lemma core_obj_le (g : Fin 49 → Fin 7 × Fin 7) (inj : Function.Injective g)
    (hg47 : g 47 = (0, 0)) (hg23 : g 23 = (6, 6))
    (h_not_keep : ¬ ((R (g 35) = 72 ∧ R (g 41) = 72) ∨ (R (g 29) = 72 ∧ (R (g 35) = 72 ∨ R (g 41) = 72)))) :
    obj g ≤ 4 * (57192 : ℤ) := by
  have fine_nonneg (d : ℕ) : 0 ≤ fine g d := by dsimp only [fine]; positivity
  have nonneg (i : Fin 49) : 0 ≤ gap i (g i) := allowed i (g i)
  have obj_eq := ledger_eq g inj
  by_contra h_obj_gt
  push Not at h_obj_gt
  have hobj_lt : (∑ i : Fin 49, gap i (g i)) + ∑ d ∈ Icc 1 24, fine g d < 1184 := by
    change obj g = 229952 - ((∑ i : Fin 49, gap i (g i)) + ∑ d ∈ Icc 1 24, fine g d) at obj_eq
    linarith
  suffices hpen : 1184 ≤ (∑ i : Fin 49, gap i (g i)) + ∑ d ∈ Icc 1 24, fine g d by linarith
  obtain ⟨_, _, hf13, hf14, hf15, hf16, hf17, hf18, hf19, hf20, hf21, hf22, hf23⟩ := fine_expand g hg47 hg23
  have p17 : 56 ≤ gap 16 (g 16) + gap 33 (g 33) + fine g 17 := by rw [hf17]; exact pair17_lb _ _
  have p18 : 24 ≤ gap 17 (g 17) + gap 35 (g 35) + fine g 18 := by rw [hf18]; exact pair18_lb _ _
  have p19 : 88 ≤ gap 18 (g 18) + gap 37 (g 37) + fine g 19 := by rw [hf19]; exact pair19_lb _ _
  have p20 : 32 ≤ gap 19 (g 19) + gap 39 (g 39) + fine g 20 := by rw [hf20]; exact pair20_lb _ _
  have p21 : 128 ≤ gap 20 (g 20) + gap 41 (g 41) + fine g 21 := by rw [hf21]; exact pair21_lb _ _
  have p22 : 40 ≤ gap 21 (g 21) + gap 43 (g 43) + fine g 22 := by rw [hf22]; exact pair22_lb _ _
  have p23 : 104 ≤ gap 22 (g 22) + gap 45 (g 45) + fine g 23 := by rw [hf23]; exact pair23_lb _ _
  have pt16 : 64 ≤ gap 15 (g 15) + gap 31 (g 31) + fine g 16 := by
    rw [hf16]
    exact t16_lb _ _ (fun h => by have := inj h; omega)
      (fun h => by have := inj (h.trans hg47.symm); omega)
      (fun h => by have := inj (h.trans hg23.symm); omega)
      (fun h => by have := inj (h.trans hg47.symm); omega)
      (fun h => by have := inj (h.trans hg23.symm); omega)
  have pt13 : 16 ≤ gap 12 (g 12) + gap 25 (g 25) + gap 38 (g 38) + fine g 13 := by rw [hf13]; exact t13_lb _ _ _
  let e : Fin 49 ≃ Fin 7 × Fin 7 := Equiv.ofBijective g
    ⟨inj, (Finite.injective_iff_surjective_of_equiv finProdFinEquiv.symm).mp inj⟩
  have hgap_sum (S : Finset (Fin 49)) : ∑ i ∈ S, gap i (g i) ≤ ∑ i : Fin 49, gap i (g i) :=
    Finset.sum_le_univ_sum_of_nonneg (fun i => nonneg i)
  have hfine_sum (T : Finset ℕ) (hT : T ⊆ Icc 1 24) : ∑ d ∈ T, fine g d ≤ ∑ d ∈ Icc 1 24, fine g d :=
    Finset.sum_le_sum_of_subset_of_nonneg hT (fun d _ _ => fine_nonneg d)
  -- Case 1: either remaining corner (0,6) or (6,0) holds a label outside {29, 35, 39, 41}
  by_cases hcorners : e.symm (0, 6) ∈ ({29, 35, 39, 41} : Finset (Fin 49)) ∧
                      e.symm (6, 0) ∈ ({29, 35, 39, 41} : Finset (Fin 49))
  · -- Case 2: both remaining corners lie in {29, 35, 39, 41}
    set c1 := e.symm (0, 6)
    set c2 := e.symm (6, 0)
    have hc1 : g c1 = (0, 6) := e.apply_symm_apply (0, 6)
    have hc2 : g c2 = (6, 0) := e.apply_symm_apply (6, 0)
    have hne : c1 ≠ c2 := fun h => by have := congrArg g h; simp [hc1, hc2] at this
    have hR_iff (k : Fin 49) (hk47 : k ≠ 47) (hk23 : k ≠ 23) :
        R (g k) = 72 ↔ k = c1 ∨ k = c2 := by
      constructor
      · intro hR
        rcases corner_classify (g k) hR with h | h | h | h
        · exfalso; exact hk47 (inj (h.trans hg47.symm))
        · exfalso; exact hk23 (inj (h.trans hg23.symm))
        · left; exact inj (h.trans hc1.symm)
        · right; exact inj (h.trans hc2.symm)
      · rintro (rfl | rfl) <;> simp [hc1, hc2, R, X, Y]
    have hG_base :
        (gap 15 (g 15) + gap 31 (g 31)) + (gap 16 (g 16) + gap 33 (g 33)) +
        (gap 17 (g 17) + gap 35 (g 35)) + (gap 18 (g 18) + gap 37 (g 37)) +
        (gap 19 (g 19) + gap 39 (g 39)) + (gap 20 (g 20) + gap 41 (g 41)) +
        (gap 21 (g 21) + gap 43 (g 43)) + (gap 22 (g 22) + gap 45 (g 45)) +
        (gap 14 (g 14) + gap 29 (g 29) + gap 44 (g 44)) +
        (gap 12 (g 12) + gap 25 (g 25) + gap 38 (g 38)) +
        (gap 13 (g 13) + gap 27 (g 27)) ≤ ∑ i : Fin 49, gap i (g i) := by
      let S : Finset (Fin 49) :=
        {12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 29, 31, 33, 35, 37, 38, 39, 41, 43, 44, 45}
      have hle := hgap_sum S
      have hS : ∑ i ∈ S, gap i (g i) =
          gap 12 (g 12) + gap 13 (g 13) + gap 14 (g 14) + gap 15 (g 15) + gap 16 (g 16) +
          gap 17 (g 17) + gap 18 (g 18) + gap 19 (g 19) + gap 20 (g 20) + gap 21 (g 21) +
          gap 22 (g 22) + gap 25 (g 25) + gap 27 (g 27) + gap 29 (g 29) + gap 31 (g 31) +
          gap 33 (g 33) + gap 35 (g 35) + gap 37 (g 37) + gap 38 (g 38) + gap 39 (g 39) +
          gap 41 (g 41) + gap 43 (g 43) + gap 44 (g 44) + gap 45 (g 45) := by
        dsimp only [S]
        repeat' rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]; ring
      linarith
    have hF_base : fine g 13 + fine g 14 + fine g 15 + fine g 16 + fine g 17 + fine g 18 +
        fine g 19 + fine g 20 + fine g 21 + fine g 22 + fine g 23 ≤ ∑ d ∈ Icc 1 24, fine g d := by
      let T : Finset ℕ := {13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23}
      have hle := hfine_sum T (by decide)
      have hT : ∑ d ∈ T, fine g d = fine g 13 + fine g 14 + fine g 15 + fine g 16 + fine g 17 + fine g 18 +
          fine g 19 + fine g 20 + fine g 21 + fine g 22 + fine g 23 := by
        dsimp only [T]
        repeat' rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]; ring
      linarith
    have h_30_40 (h29c : g 29 = (0, 6) ∨ g 29 = (6, 0))
        (h35nc : R (g 35) ≠ 72) (h41nc : R (g 41) ≠ 72) :
        1184 ≤ (∑ i : Fin 49, gap i (g i)) + ∑ d ∈ Icc 1 24, fine g d := by
      have p18nc : 312 ≤ gap 17 (g 17) + gap 35 (g 35) + fine g 18 := by rw [hf18]; exact pair18_nc_lb _ _ h35nc
      have p21nc : 400 ≤ gap 20 (g 20) + gap 41 (g 41) + fine g 21 := by rw [hf21]; exact pair21_nc_lb _ _ h41nc
      have pt15 : 160 ≤ gap 14 (g 14) + gap 29 (g 29) + gap 44 (g 44) + fine g 15 := by
        have := nonneg 29
        have := t15_corner_lb (g 14) (g 29) (g 44) h29c
          (fun h => by have := inj h; omega) (fun h => by have := inj h; omega) (fun h => by have := inj h; omega)
        rw [hf15]; linarith
      have := nonneg 13; have := nonneg 27; have := fine_nonneg 14
      linarith
    have h_40_42 (h41c : g 41 = (0, 6) ∨ g 41 = (6, 0))
        (h35nc : R (g 35) ≠ 72) (h29nc : R (g 29) ≠ 72) :
        1184 ≤ (∑ i : Fin 49, gap i (g i)) + ∑ d ∈ Icc 1 24, fine g d := by
      have p18nc : 312 ≤ gap 17 (g 17) + gap 35 (g 35) + fine g 18 := by rw [hf18]; exact pair18_nc_lb _ _ h35nc
      have pt14 : 88 ≤ gap 13 (g 13) + gap 27 (g 27) + fine g 14 := by
        rw [hf14]
        exact t14_corner_lb (g 41) (g 13) (g 27) h41c
          (fun h => by have := inj h; omega) (fun h => by have := inj h; omega) (fun h => by have := inj h; omega)
      have pt15 : 256 ≤ gap 14 (g 14) + gap 29 (g 29) + gap 44 (g 44) + fine g 15 := by
        by_cases h52 : R (g 29) = 52
        · have := gap29_nc (g 29) h29nc
          have := t15_52_lb (g 14) (g 29) (g 44) h52 (fun h => by have := inj h; omega)
          rw [hf15]; linarith
        · have := gap29_not52 (g 29) h29nc h52
          have := nonneg 14; have := nonneg 44; have := fine_nonneg 15; linarith
      linarith
    have h_36_40 (h35_39 : (g 35 = (0, 6) ∧ g 39 = (6, 0)) ∨ (g 35 = (6, 0) ∧ g 39 = (0, 6))) :
        obj g ≤ 4 * (57192 : ℤ) := by
      rcases h35_39 with ⟨h35, h39⟩ | ⟨h35, h39⟩
      · exact close_36_40_norm g inj hg47 hg23 h39 h35
      · have hsw := close_36_40_norm (fun i => Prod.swap (g i)) (Prod.swap_injective.comp inj)
          (by simp [hg47]) (by simp [hg23]) (by simp [h39]) (by simp [h35])
        rwa [obj_swap] at hsw
    rcases hcorners with ⟨hc1m, hc2m⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc1m hc2m
    have hobj_eq : obj g = 229952 - ((∑ i : Fin 49, gap i (g i)) + ∑ d ∈ Icc 1 24, fine g d) := obj_eq
    have hnotR (k : Fin 49) (hk47 : k ≠ 47) (hk23 : k ≠ 23) (hk1 : k ≠ c1) (hk2 : k ≠ c2) : R (g k) ≠ 72 := by
      intro h; rw [hR_iff k hk47 hk23] at h; rcases h with h | h <;> contradiction
    rcases hc1m with h1 | h1 | h1 | h1 <;> rcases hc2m with h2 | h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exfalso; exact h_not_keep (Or.inr ⟨(hR_iff 29 (by decide) (by decide)).mpr (Or.inl h1.symm),
        Or.inl ((hR_iff 35 (by decide) (by decide)).mpr (Or.inr h2.symm))⟩)
    · apply h_30_40 (Or.inl (h1 ▸ hc1))
        (hnotR 35 (by decide) (by decide) (by rw [h1]; decide) (by rw [h2]; decide))
        (hnotR 41 (by decide) (by decide) (by rw [h1]; decide) (by rw [h2]; decide))
    · exfalso; exact h_not_keep (Or.inr ⟨(hR_iff 29 (by decide) (by decide)).mpr (Or.inl h1.symm),
        Or.inr ((hR_iff 41 (by decide) (by decide)).mpr (Or.inr h2.symm))⟩)
    · exfalso; exact h_not_keep (Or.inr ⟨(hR_iff 29 (by decide) (by decide)).mpr (Or.inr h2.symm),
        Or.inl ((hR_iff 35 (by decide) (by decide)).mpr (Or.inl h1.symm))⟩)
    · exact absurd (h1.trans h2.symm) hne
    · exfalso; have := h_36_40 (Or.inl ⟨h1 ▸ hc1, h2 ▸ hc2⟩); exact absurd this (by linarith [hobj_eq, h_obj_gt])
    · exfalso; exact h_not_keep (Or.inl ⟨(hR_iff 35 (by decide) (by decide)).mpr (Or.inl h1.symm),
        (hR_iff 41 (by decide) (by decide)).mpr (Or.inr h2.symm)⟩)
    · apply h_30_40 (Or.inr (h2 ▸ hc2))
        (hnotR 35 (by decide) (by decide) (by rw [h1]; decide) (by rw [h2]; decide))
        (hnotR 41 (by decide) (by decide) (by rw [h1]; decide) (by rw [h2]; decide))
    · exfalso; have := h_36_40 (Or.inr ⟨h2 ▸ hc2, h1 ▸ hc1⟩); exact absurd this (by linarith [hobj_eq, h_obj_gt])
    · exact absurd (h1.trans h2.symm) hne
    · apply h_40_42 (Or.inr (h2 ▸ hc2))
        (hnotR 35 (by decide) (by decide) (by rw [h1]; decide) (by rw [h2]; decide))
        (hnotR 29 (by decide) (by decide) (by rw [h1]; decide) (by rw [h2]; decide))
    · exfalso; exact h_not_keep (Or.inr ⟨(hR_iff 29 (by decide) (by decide)).mpr (Or.inr h2.symm),
        Or.inr ((hR_iff 41 (by decide) (by decide)).mpr (Or.inl h1.symm))⟩)
    · exfalso; exact h_not_keep (Or.inl ⟨(hR_iff 35 (by decide) (by decide)).mpr (Or.inr h2.symm),
        (hR_iff 41 (by decide) (by decide)).mpr (Or.inl h1.symm)⟩)
    · apply h_40_42 (Or.inl (h1 ▸ hc1))
        (hnotR 35 (by decide) (by decide) (by rw [h1]; decide) (by rw [h2]; decide))
        (hnotR 29 (by decide) (by decide) (by rw [h1]; decide) (by rw [h2]; decide))
    · exact absurd (h1.trans h2.symm) hne
  · -- Case 1: some corner s ∈ {(0,6), (6,0)} holds a label i ∉ {29, 35, 39, 41}
    have hex : ∃ s : Fin 7 × Fin 7, (s = (0, 6) ∨ s = (6, 0)) ∧
        e.symm s ∉ ({29, 35, 39, 41} : Finset (Fin 49)) := by
      by_cases h1 : e.symm (0, 6) ∈ ({29, 35, 39, 41} : Finset (Fin 49))
      · exact ⟨(6, 0), Or.inr rfl, fun h2 => hcorners ⟨h1, h2⟩⟩
      · exact ⟨(0, 6), Or.inl rfl, h1⟩
    obtain ⟨s, hs, hnot⟩ := hex
    set i := e.symm s
    have hgi : g i = s := e.apply_symm_apply s
    have hRs : R s = 72 := by rcases hs with rfl | rfl <;> decide
    have hRi : R (g i) = 72 := by rw [hgi, hRs]
    have hi47 : i ≠ 47 := fun h => by rw [h, hg47] at hgi; rcases hs with rfl | rfl <;> simp at hgi
    have hi23 : i ≠ 23 := fun h => by rw [h, hg23] at hgi; rcases hs with rfl | rfl <;> simp at hgi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨hi29, hi35, hi39, hi41⟩ := hnot
    have hcd : 328 ≤ gap i (g i) - baseDrop i := corner_drop_lb i (g i) hRi hi47 hi23 hi29 hi35 hi39 hi41
    have hnot2 (a b : Fin 49) (hab : a ≠ b) (ha : a ≠ i) (hb : b ≠ i)
        (ha47 : a ≠ 47) (ha23 : a ≠ 23) (hb47 : b ≠ 47) (hb23 : b ≠ 23) :
        R (g a) ≠ 72 ∨ R (g b) ≠ 72 := by
      by_contra hh
      push Not at hh
      have hca := corner_classify (g a) hh.1
      have hcb := corner_classify (g b) hh.2
      have ha' : g a = (0, 6) ∨ g a = (6, 0) := by
        rcases hca with h | h | h | h
        · exfalso; exact ha47 (inj (h.trans hg47.symm))
        · exfalso; exact ha23 (inj (h.trans hg23.symm))
        · left; exact h
        · right; exact h
      have hb' : g b = (0, 6) ∨ g b = (6, 0) := by
        rcases hcb with h | h | h | h
        · exfalso; exact hb47 (inj (h.trans hg47.symm))
        · exfalso; exact hb23 (inj (h.trans hg23.symm))
        · left; exact h
        · right; exact h
      rcases hs with rfl | rfl <;> rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
      · exact ha (inj (h1.trans hgi.symm))
      · exact ha (inj (h1.trans hgi.symm))
      · exact hb (inj (h2.trans hgi.symm))
      · exact hab (inj (h1.trans h2.symm))
      · exact hab (inj (h1.trans h2.symm))
      · exact hb (inj (h2.trans hgi.symm))
      · exact ha (inj (h1.trans hgi.symm))
      · exact ha (inj (h1.trans hgi.symm))
    have h2nc : 504 ≤ gap 29 (g 29) + gap 35 (g 35) + gap 41 (g 41) := by
      have h12 := hnot2 29 35 (by decide) (Ne.symm hi29) (Ne.symm hi35) (by decide) (by decide) (by decide) (by decide)
      have h13 := hnot2 29 41 (by decide) (Ne.symm hi29) (Ne.symm hi41) (by decide) (by decide) (by decide) (by decide)
      have h23 := hnot2 35 41 (by decide) (Ne.symm hi35) (Ne.symm hi41) (by decide) (by decide) (by decide) (by decide)
      have := nonneg 29; have := nonneg 35; have := nonneg 41
      rcases h12 with h29 | h35
      · have := gap29_nc (g 29) h29
        rcases h23 with h35' | h41'
        · have := gap35_nc (g 35) h35'; omega
        · have := gap41_nc (g 41) h41'; omega
      · have := gap35_nc (g 35) h35
        rcases h13 with h29' | h41'
        · have := gap29_nc (g 29) h29'; omega
        · have := gap41_nc (g 41) h41'; omega
    let S_all : Finset (Fin 49) := {15, 16, 18, 19, 21, 22, 31, 33, 37, 39, 43, 45}
    let T_all : Finset ℕ := {16, 17, 19, 20, 22, 23}
    have hS_sum : ∑ j ∈ S_all, gap j (g j) =
        (gap 16 (g 16) + gap 33 (g 33)) + (gap 18 (g 18) + gap 37 (g 37)) +
        (gap 19 (g 19) + gap 39 (g 39)) + (gap 21 (g 21) + gap 43 (g 43)) +
        (gap 22 (g 22) + gap 45 (g 45)) + (gap 15 (g 15) + gap 31 (g 31)) := by
      dsimp only [S_all]
      repeat' rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; ring
    have hT_sum : ∑ d ∈ T_all, fine g d =
        fine g 17 + fine g 19 + fine g 20 + fine g 22 + fine g 23 + fine g 16 := by
      dsimp only [T_all]
      repeat' rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; ring
    have h384 : 384 ≤ (∑ j ∈ S_all, gap j (g j)) + ∑ d ∈ T_all, fine g d := by
      linarith [p17, p19, p20, p22, p23, pt16, hS_sum, hT_sum]
    have hT_le : ∑ d ∈ T_all, fine g d ≤ ∑ d ∈ Icc 1 24, fine g d := hfine_sum T_all (by decide)
    -- If i ∈ S_all, drop i's pair/triple (baseDrop i ≤ 104) and keep the rest; else keep all of S_all!
    have hS_disj : Disjoint S_all ({29, 35, 41} : Finset (Fin 49)) := by decide
    have h293541 : ∑ j ∈ ({29, 35, 41} : Finset (Fin 49)), gap j (g j) =
        gap 29 (g 29) + gap 35 (g 35) + gap 41 (g 41) := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    by_cases hiS : i ∈ S_all
    · have hG_le : ∑ j ∈ S_all, gap j (g j) + gap 29 (g 29) + gap 35 (g 35) + gap 41 (g 41) ≤
          ∑ j : Fin 49, gap j (g j) := by
        have hu := hgap_sum (S_all ∪ {29, 35, 41})
        rw [Finset.sum_union hS_disj, h293541] at hu; linarith
      -- Since i ∈ S_all, replace i's pair/triple bound with gap i (g i) ≥ 328 + baseDrop i!
      have hb_i : 384 + 328 ≤ (∑ j ∈ S_all, gap j (g j)) + ∑ d ∈ T_all, fine g d := by
        have h16n := nonneg 16; have h33n := nonneg 33; have h18n := nonneg 18; have h37n := nonneg 37
        have h19n := nonneg 19; have h39n := nonneg 39; have h21n := nonneg 21; have h43n := nonneg 43
        have h22n := nonneg 22; have h45n := nonneg 45; have h15n := nonneg 15; have h31n := nonneg 31
        have hf17n := fine_nonneg 17; have hf19n := fine_nonneg 19; have hf20n := fine_nonneg 20
        have hf22n := fine_nonneg 22; have hf23n := fine_nonneg 23; have hf16n := fine_nonneg 16
        dsimp only [S_all] at hiS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiS
        rcases hiS with h|h|h|h|h|h|h|h|h|h|h|h
        · rw [h, show baseDrop 15 = 64 by decide] at hcd; linarith [p17, p19, p20, p22, p23, hS_sum, hT_sum]
        · rw [h, show baseDrop 16 = 56 by decide] at hcd; linarith [p19, p20, p22, p23, pt16, hS_sum, hT_sum]
        · rw [h, show baseDrop 18 = 88 by decide] at hcd; linarith [p17, p20, p22, p23, pt16, hS_sum, hT_sum]
        · rw [h, show baseDrop 19 = 32 by decide] at hcd; linarith [p17, p19, p22, p23, pt16, hS_sum, hT_sum]
        · rw [h, show baseDrop 21 = 40 by decide] at hcd; linarith [p17, p19, p20, p23, pt16, hS_sum, hT_sum]
        · rw [h, show baseDrop 22 = 104 by decide] at hcd; linarith [p17, p19, p20, p22, pt16, hS_sum, hT_sum]
        · rw [h, show baseDrop 31 = 64 by decide] at hcd; linarith [p17, p19, p20, p22, p23, hS_sum, hT_sum]
        · rw [h, show baseDrop 33 = 56 by decide] at hcd; linarith [p19, p20, p22, p23, pt16, hS_sum, hT_sum]
        · rw [h, show baseDrop 37 = 88 by decide] at hcd; linarith [p17, p20, p22, p23, pt16, hS_sum, hT_sum]
        · rw [h, show baseDrop 39 = 32 by decide] at hcd; linarith [p17, p19, p22, p23, pt16, hS_sum, hT_sum]
        · rw [h, show baseDrop 43 = 40 by decide] at hcd; linarith [p17, p19, p20, p23, pt16, hS_sum, hT_sum]
        · rw [h, show baseDrop 45 = 104 by decide] at hcd; linarith [p17, p19, p20, p22, pt16, hS_sum, hT_sum]
      linarith
    · have hG_le : ∑ j ∈ S_all, gap j (g j) + gap i (g i) + gap 29 (g 29) + gap 35 (g 35) + gap 41 (g 41) ≤
          ∑ j : Fin 49, gap j (g j) := by
        have hdisj : Disjoint S_all ({i, 29, 35, 41} : Finset (Fin 49)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj2
          rcases hj2 with rfl | rfl | rfl | rfl
          · exact hiS hj1
          · exact Finset.disjoint_left.mp hS_disj hj1 (by decide)
          · exact Finset.disjoint_left.mp hS_disj hj1 (by decide)
          · exact Finset.disjoint_left.mp hS_disj hj1 (by decide)
        have hu := hgap_sum (S_all ∪ {i, 29, 35, 41})
        have hnot_i : i ∉ ({29, 35, 41} : Finset (Fin 49)) := by simp [hi29, hi35, hi41]
        rw [Finset.sum_union hdisj, Finset.sum_insert hnot_i, h293541] at hu
        linarith
      have hb0 : 0 ≤ baseDrop i := by dsimp only [baseDrop]; split_ifs <;> norm_num
      linarith

/-- Antipodal corners (48, 24) with labels 36 and 42 occupying the other two corners. -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  ((2 * ((g 47).1.val:ℤ) - 6)^2 + (2 * ((g 47).2.val:ℤ) - 6)^2 = 72) →
  ((g 47).1.val + (g 23).1.val = 6 ∧ (g 47).2.val + (g 23).2.val = 6) →
  ((2 * ((g 35).1.val:ℤ) - 6)^2 + (2 * ((g 35).2.val:ℤ) - 6)^2 = 72 ∧
   (2 * ((g 41).1.val:ℤ) - 6)^2 + (2 * ((g 41).2.val:ℤ) - 6)^2 = 72) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7:ℤ)-1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7:ℤ)-1)
  (∑ d ∈ Icc 1 (49/2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient:ℤ) * ((s.card:ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
       (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)) ≤ 4*(57192:ℤ)

/-- Antipodal corners (48, 24) with label 30 and one of {36, 42} occupying the other two corners. -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  ((2 * ((g 47).1.val:ℤ) - 6)^2 + (2 * ((g 47).2.val:ℤ) - 6)^2 = 72) →
  ((g 47).1.val + (g 23).1.val = 6 ∧ (g 47).2.val + (g 23).2.val = 6) →
  ((2 * ((g 29).1.val:ℤ) - 6)^2 + (2 * ((g 29).2.val:ℤ) - 6)^2 = 72 ∧
   ((2 * ((g 35).1.val:ℤ) - 6)^2 + (2 * ((g 35).2.val:ℤ) - 6)^2 = 72 ∨
    (2 * ((g 41).1.val:ℤ) - 6)^2 + (2 * ((g 41).2.val:ℤ) - 6)^2 = 72)) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7:ℤ)-1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7:ℤ)-1)
  (∑ d ∈ Icc 1 (49/2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient:ℤ) * ((s.card:ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
       (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)) ≤ 4*(57192:ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 g inj corner antipode
  by_cases c1 : (2 * ((g 35).1.val:ℤ) - 6)^2 + (2 * ((g 35).2.val:ℤ) - 6)^2 = 72 ∧
                (2 * ((g 41).1.val:ℤ) - 6)^2 + (2 * ((g 41).2.val:ℤ) - 6)^2 = 72
  · exact h1 g inj corner antipode c1
  by_cases c2 : (2 * ((g 29).1.val:ℤ) - 6)^2 + (2 * ((g 29).2.val:ℤ) - 6)^2 = 72 ∧
                ((2 * ((g 35).1.val:ℤ) - 6)^2 + (2 * ((g 35).2.val:ℤ) - 6)^2 = 72 ∨
                 (2 * ((g 41).1.val:ℤ) - 6)^2 + (2 * ((g 41).2.val:ℤ) - 6)^2 = 72)
  · exact h2 g inj corner antipode c2
  change obj g ≤ 4 * (57192 : ℤ)
  have hcl : g 47 = (0, 0) ∨ g 47 = (6, 6) ∨ g 47 = (0, 6) ∨ g 47 = (6, 0) :=
    corner_classify (g 47) corner
  have hnot_keep : ¬ ((R (g 35) = 72 ∧ R (g 41) = 72) ∨ (R (g 29) = 72 ∧ (R (g 35) = 72 ∨ R (g 41) = 72))) := by
    intro h; rcases h with h | h
    · exact c1 h
    · exact c2 h
  rcases hcl with h47 | h47 | h47 | h47
  · have h23 : g 23 = (6, 6) := by simp [h47] at antipode; ext <;> simp <;> omega
    exact core_obj_le g inj h47 h23 hnot_keep
  · let g' (i : Fin 49) := ((g i).1.rev, (g i).2.rev)
    have hinj' : Function.Injective g' := fun a b h => inj (by
      simp only [g', Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    have h47' : g' 47 = (0, 0) := by simp [g', h47]
    have h23' : g' 23 = (6, 6) := by
      have : g 23 = (0, 0) := by simp [h47] at antipode; ext <;> simp <;> omega
      simp [g', this]
    have hR' (i : Fin 49) : R (g' i) = R (g i) := by
      dsimp only [g']; rw [R_flip_x ((g i).1, (g i).2.rev), R_flip_y]
    have hk' : ¬ ((R (g' 35) = 72 ∧ R (g' 41) = 72) ∨ (R (g' 29) = 72 ∧ (R (g' 35) = 72 ∨ R (g' 41) = 72))) := by
      simp only [hR']; exact hnot_keep
    have hres := core_obj_le g' hinj' h47' h23' hk'
    have hobj : obj g' = obj g := by
      dsimp only [g']
      rw [obj_flip_x (fun i => ((g i).1, (g i).2.rev)), obj_flip_y]
    rwa [hobj] at hres
  · let g' (i : Fin 49) := ((g i).1, (g i).2.rev)
    have hinj' : Function.Injective g' := fun a b h => inj (by
      simp only [g', Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    have h47' : g' 47 = (0, 0) := by simp [g', h47]
    have h23' : g' 23 = (6, 6) := by
      have : g 23 = (6, 0) := by simp [h47] at antipode; ext <;> simp <;> omega
      simp [g', this]
    have hR' (i : Fin 49) : R (g' i) = R (g i) := R_flip_y (g i)
    have hk' : ¬ ((R (g' 35) = 72 ∧ R (g' 41) = 72) ∨ (R (g' 29) = 72 ∧ (R (g' 35) = 72 ∨ R (g' 41) = 72))) := by
      simp only [hR']; exact hnot_keep
    have hres := core_obj_le g' hinj' h47' h23' hk'
    rwa [obj_flip_y] at hres
  · let g' (i : Fin 49) := ((g i).1.rev, (g i).2)
    have hinj' : Function.Injective g' := fun a b h => inj (by
      simp only [g', Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    have h47' : g' 47 = (0, 0) := by simp [g', h47]
    have h23' : g' 23 = (6, 6) := by
      have : g 23 = (0, 6) := by simp [h47] at antipode; ext <;> simp <;> omega
      simp [g', this]
    have hR' (i : Fin 49) : R (g' i) = R (g i) := R_flip_x (g i)
    have hk' : ¬ ((R (g' 35) = 72 ∧ R (g' 41) = 72) ∨ (R (g' 29) = 72 ∧ (R (g' 35) = 72 ∨ R (g' 41) = 72))) := by
      simp only [hR']; exact hnot_keep
    have hres := core_obj_le g' hinj' h47' h23' hk'
    rwa [obj_flip_x] at hres

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
