import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1 of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @sbkoth

/-! # Delacorte 7×7 corners (48, 24, 36, 42): force near-corner placements and split on {12, 18}

Starting from `H1` of `R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1`, the four corners hold
labels 48, 24 (antipodal), 36, and 42. By `D₄` symmetry (reflections and `Prod.swap`) we normalize
`g 47 = (0, 0)`, `g 23 = (6, 6)`, `g 35 = (0, 6)`, and `g 41 = (6, 0)`.

Using the radial price certificate (`∑ U + ∑ V = 229952`, excess budget `1184` over
`4 * 57192 = 228768`), the 11 pairwise-disjoint non-corner divisor groups
`d ∈ {12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23}` sum to at least `896` (slack `288`):
- `d = 12` (`{11}`, corner `35`): `≥ 16`; `d = 14` (`{13, 27}`, corner `41`): `≥ 88`;
- `d = 15` (`{14, 29, 44}`): `≥ 256`; `d = 16` (`{15, 31}`, corner `47`): `≥ 64`;
- `d = 17` (`{16, 33}`): `≥ 56`; `d = 18` (`{17}`, corner `35`): `≥ 24`;
- `d = 19` (`{18, 37}`): `≥ 88`; `d = 20` (`{19, 39}`): `≥ 32`;
- `d = 21` (`{20}`, corner `41`): `≥ 128`; `d = 22` (`{21, 43}`): `≥ 40`; `d = 23` (`{22, 45}`): `≥ 104`.

This forces `R (g 29) = 52` (`≥ 1352`), `R (g 39) = 52` (`≥ 1320`), `40 ≤ R (g 19)` (`≥ 1208`),
`40 ≤ R (g 44)` (`≥ 1240`), `g 11 ∈ {(5,0),(6,1),(4,0),(6,2)}` (`≥ 1224`),
`g 17 ∈ {(5,0),(6,1),(4,0),(6,2)}` (`≥ 1368`), and `g 20 ∈ {(0,5),(1,6),(0,4),(2,6),(1,5)}` (`≥ 1304`).

Splitting on `{g 11, g 17} = {(5,0), (6,1)}`:
- `H1`: `{g 11, g 17} = {(5,0), (6,1)}` with the forced bounds above.
- `H2`: `¬ ({g 11, g 17} = {(5,0), (6,1)})`, raising `d = 12 + d = 18` from `40` to `≥ 176`
  (baseline `1032`, slack `152`), which further forces `R (g 19) = 52` (`≥ 1200`),
  `R (g 44) = 52` (`≥ 1208`), `g 20 ∈ {(0,5),(1,6),(0,4),(2,6)}` (`≥ 1240`), and
  `g 39 ∉ {(5,6),(6,5)}` (replacing disjoint `d = 16, 20` by `d = 16 + d = 8 ≥ 248`, giving `≥ 1184`). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1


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

private lemma corner_classify : ∀ s : Fin 7 × Fin 7, R s = 72 →
    s = (0, 0) ∨ s = (6, 6) ∨ s = (0, 6) ∨ s = (6, 0) := by
  decide +kernel

private lemma gap29_not52 : ∀ s : Fin 7 × Fin 7, R s ≠ 72 → R s ≠ 52 → 712 ≤ gap 29 s := by
  decide +kernel


private lemma gap39_not52 : ∀ s : Fin 7 × Fin 7, R s ≠ 72 → R s ≠ 52 → 456 ≤ gap 39 s := by
  decide +kernel

private lemma gap29_52 : ∀ s : Fin 7 × Fin 7, R s = 52 → 192 ≤ gap 29 s := by
  decide +kernel

private lemma gap39_52 : ∀ s : Fin 7 × Fin 7, R s = 52 → 32 ≤ gap 39 s := by
  decide +kernel

private lemma gap19_le36 : ∀ s : Fin 7 × Fin 7, R s ≤ 36 → 312 ≤ gap 19 s := by
  decide +kernel

private lemma gap44_le36 : ∀ s : Fin 7 × Fin 7, R s ≤ 36 → 408 ≤ gap 44 s := by
  decide +kernel

private lemma gap44_not52 : ∀ s : Fin 7 × Fin 7, R s ≠ 72 → R s ≠ 52 → 208 ≤ gap 44 s := by
  decide +kernel

private lemma R_lt40_le36 : ∀ s : Fin 7 × Fin 7, R s < 40 → R s ≤ 36 := by
  decide +kernel

private lemma R_not72_52_40_le36 : ∀ s : Fin 7 × Fin 7, R s ≠ 72 → R s ≠ 52 → R s ≠ 40 → R s ≤ 36 := by
  decide +kernel


set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma pair17_lb : ∀ (a b : Fin 7 × Fin 7),
    56 ≤ gap 16 a + gap 33 b + 16 * ((X a + X b)^2 + (Y a + Y b)^2) := by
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


private lemma d12_base : ∀ a : Fin 7 × Fin 7, R a ≠ 72 →
    16 ≤ gap 11 a + 4 * ((X a - 6)^2 + (Y a + 6)^2) := by
  decide +kernel

private lemma d12_out : ∀ a : Fin 7 × Fin 7, R a ≠ 72 →
    a ≠ (5, 0) → a ≠ (6, 1) → a ≠ (4, 0) → a ≠ (6, 2) →
    344 ≤ gap 11 a + 4 * ((X a - 6)^2 + (Y a + 6)^2) := by
  decide +kernel

private lemma d18_base : ∀ a : Fin 7 × Fin 7, R a ≠ 72 →
    24 ≤ gap 17 a + 6 * ((X a - 6)^2 + (Y a + 6)^2) := by
  decide +kernel

private lemma d18_out : ∀ a : Fin 7 × Fin 7, R a ≠ 72 →
    a ≠ (5, 0) → a ≠ (6, 1) → a ≠ (4, 0) → a ≠ (6, 2) →
    496 ≤ gap 17 a + 6 * ((X a - 6)^2 + (Y a + 6)^2) := by
  decide +kernel

private lemma d12_18_notT : ∀ a b : Fin 7 × Fin 7, a ≠ b →
    (a = (5, 0) ∨ a = (6, 1) ∨ a = (4, 0) ∨ a = (6, 2)) →
    (b = (5, 0) ∨ b = (6, 1) ∨ b = (4, 0) ∨ b = (6, 2)) →
    ¬ ((a = (5, 0) ∧ b = (6, 1)) ∨ (a = (6, 1) ∧ b = (5, 0))) →
    176 ≤ (gap 11 a + 4 * ((X a - 6)^2 + (Y a + 6)^2)) +
          (gap 17 b + 6 * ((X b - 6)^2 + (Y b + 6)^2)) := by
  decide +kernel

private lemma d21_base : ∀ a : Fin 7 × Fin 7, R a ≠ 72 →
    128 ≤ gap 20 a + 12 * ((X a + 6)^2 + (Y a - 6)^2) := by
  decide +kernel

private lemma d21_out5 : ∀ a : Fin 7 × Fin 7, R a ≠ 72 →
    a ≠ (0, 5) → a ≠ (1, 6) → a ≠ (0, 4) → a ≠ (2, 6) → a ≠ (1, 5) →
    536 ≤ gap 20 a + 12 * ((X a + 6)^2 + (Y a - 6)^2) := by
  decide +kernel

private lemma d21_out4 : ∀ a : Fin 7 × Fin 7, R a ≠ 72 →
    a ≠ (0, 5) → a ≠ (1, 6) → a ≠ (0, 4) → a ≠ (2, 6) →
    336 ≤ gap 20 a + 12 * ((X a + 6)^2 + (Y a - 6)^2) := by
  decide +kernel

private lemma d20_19_not52 : ∀ a b : Fin 7 × Fin 7, R a ≠ 72 → R a ≠ 52 → R b = 52 →
    200 ≤ gap 19 a + gap 39 b + 8 * ((X a + X b)^2 + (Y a + Y b)^2) := by
  decide +kernel

private lemma t15_base_lb (a b c : Fin 7 × Fin 7) (hb : R b = 52) :
    256 ≤ gap 14 a + gap 29 b + gap 44 c +
      8 * ((X a + X b + X c)^2 + (Y a + Y b + Y c)^2) := by
  have hsub : ∀ b ∈ univ.filter (fun s : Fin 7 × Fin 7 => R s = 52),
      ∀ a ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 14 s < 64),
      ∀ c ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 44 s < 64),
      256 ≤ gap 14 a + gap 29 b + gap 44 c +
        8 * ((X a + X b + X c)^2 + (Y a + Y b + Y c)^2) := by
    decide +kernel
  have hgb : 192 ≤ gap 29 b := gap29_52 b hb
  by_cases ha : 64 ≤ gap 14 a
  · have := allowed 44 c; nlinarith
  by_cases hc : 64 ≤ gap 44 c
  · have := allowed 14 a; nlinarith
  exact hsub b (by simp [hb]) a (by simp; omega) c (by simp; omega)

private lemma t15_44_not52 (a b c : Fin 7 × Fin 7)
    (hb : R b = 52) (hc_nc : R c ≠ 72) (hc_n52 : R c ≠ 52) :
    408 ≤ gap 14 a + gap 29 b + gap 44 c +
      8 * ((X a + X b + X c)^2 + (Y a + Y b + Y c)^2) := by
  have hsub : ∀ b ∈ univ.filter (fun s : Fin 7 × Fin 7 => R s = 52),
      ∀ a ∈ univ.filter (fun s : Fin 7 × Fin 7 => gap 14 s < 8),
      ∀ c ∈ univ.filter (fun s : Fin 7 × Fin 7 => R s = 40),
      408 ≤ gap 14 a + gap 29 b + gap 44 c +
        8 * ((X a + X b + X c)^2 + (Y a + Y b + Y c)^2) := by
    decide +kernel
  have hgb : 192 ≤ gap 29 b := gap29_52 b hb
  have hgc : 208 ≤ gap 44 c := gap44_not52 c hc_nc hc_n52
  by_cases ha : 8 ≤ gap 14 a
  · nlinarith
  by_cases hc40 : R c = 40
  · exact hsub b (by simp [hb]) a (by simp; omega) c (by simp [hc40])
  have hc_ge : 408 ≤ gap 44 c := gap44_le36 c (R_not72_52_40_le36 c hc_nc hc_n52 hc40)
  have := allowed 14 a; nlinarith

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma d16_8_bad39 (a b c d : Fin 7 × Fin 7)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha_nc : R a ≠ 72) (hb_nc : R b ≠ 72) (hc_nc : R c ≠ 72)
    (hd : d = (5, 6) ∨ d = (6, 5)) :
    248 ≤ gap 15 a + gap 31 b + gap 7 c + gap 39 d +
      8 * ((X a + X b - 6)^2 + (Y a + Y b - 6)^2) +
      4 * ((X c + X a + X b + X d)^2 + (Y c + Y a + Y b + Y d)^2) := by
  have hsub : ∀ d ∈ ({(5, 6), (6, 5)} : Finset (Fin 7 × Fin 7)),
      ∀ a ∈ univ.filter (fun s : Fin 7 × Fin 7 => R s ≠ 72 ∧ gap 15 s < 216),
      ∀ b ∈ univ.filter (fun s : Fin 7 × Fin 7 => R s ≠ 72 ∧ gap 31 s < 216),
      a = b ∨ a = d ∨ b = d ∨
      248 ≤ gap 15 a + gap 31 b + gap 39 d + 8 * ((X a + X b - 6)^2 + (Y a + Y b - 6)^2) ∨
      (∀ c ∈ univ.filter (fun s : Fin 7 × Fin 7 => R s ≠ 72 ∧ gap 7 s < 216),
        c = a ∨ c = b ∨ c = d ∨
        248 ≤ gap 15 a + gap 31 b + gap 7 c + gap 39 d +
          8 * ((X a + X b - 6)^2 + (Y a + Y b - 6)^2) +
          4 * ((X c + X a + X b + X d)^2 + (Y c + Y a + Y b + Y d)^2)) := by
    decide +kernel
  have hgd : 32 ≤ gap 39 d := by rcases hd with rfl | rfl <;> decide
  by_cases ha : 216 ≤ gap 15 a
  · have := allowed 31 b; have := allowed 7 c; nlinarith
  by_cases hb : 216 ≤ gap 31 b
  · have := allowed 15 a; have := allowed 7 c; nlinarith
  by_cases hc : 216 ≤ gap 7 c
  · have := allowed 15 a; have := allowed 31 b; nlinarith
  have hd_mem : d ∈ ({(5, 6), (6, 5)} : Finset (Fin 7 × Fin 7)) := by rcases hd with rfl | rfl <;> simp
  rcases hsub d hd_mem a (by simp [ha_nc]; omega) b (by simp [hb_nc]; omega) with h | h | h | h | h
  · exact absurd h hab
  · exact absurd h had
  · exact absurd h hbd
  · have := allowed 7 c; nlinarith
  · rcases h c (by simp [hc_nc]; omega) with h2 | h2 | h2 | h2
    · exact absurd h2 hac.symm
    · exact absurd h2 hbc.symm
    · exact absurd h2 hcd
    · exact h2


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


private lemma nc_of_corners (g : Fin 49 → Fin 7 × Fin 7) (inj : Function.Injective g)
    (h47 : g 47 = (0, 0)) (h23 : g 23 = (6, 6)) (h35 : g 35 = (0, 6)) (h41 : g 41 = (6, 0))
    (i : Fin 49) (hi47 : i ≠ 47) (hi23 : i ≠ 23) (hi35 : i ≠ 35) (hi41 : i ≠ 41) :
    R (g i) ≠ 72 := by
  intro hR
  rcases corner_classify (g i) hR with h | h | h | h
  · exact hi47 (inj (h.trans h47.symm))
  · exact hi23 (inj (h.trans h23.symm))
  · exact hi35 (inj (h.trans h35.symm))
  · exact hi41 (inj (h.trans h41.symm))

private lemma obj_le_of_sum_ge (g : Fin 49 → Fin 7 × Fin 7) (inj : Function.Injective g)
    (h : 1184 ≤ (∑ i : Fin 49, gap i (g i)) + ∑ d ∈ Icc 1 24, fine g d) :
    obj g ≤ 4 * (57192 : ℤ) := by
  have hl := ledger_eq g inj
  dsimp only [fine] at h
  linarith

private lemma gap_sum_ge_11 (g : Fin 49 → Fin 7 × Fin 7) :
    gap 11 (g 11) + (gap 13 (g 13) + gap 27 (g 27)) +
    (gap 14 (g 14) + gap 29 (g 29) + gap 44 (g 44)) +
    (gap 15 (g 15) + gap 31 (g 31)) +
    (gap 16 (g 16) + gap 33 (g 33)) +
    gap 17 (g 17) +
    (gap 18 (g 18) + gap 37 (g 37)) +
    (gap 19 (g 19) + gap 39 (g 39)) +
    gap 20 (g 20) +
    (gap 21 (g 21) + gap 43 (g 43)) +
    (gap 22 (g 22) + gap 45 (g 45)) ≤ ∑ i : Fin 49, gap i (g i) := by
  let S : Finset (Fin 49) :=
    {11, 13, 27, 14, 29, 44, 15, 31, 16, 33, 17, 18, 37, 19, 39, 20, 21, 43, 22, 45}
  have hsub : ∑ i ∈ S, gap i (g i) ≤ ∑ i : Fin 49, gap i (g i) :=
    Finset.sum_le_univ_sum_of_nonneg (fun i => allowed i (g i))
  have hS : ∑ i ∈ S, gap i (g i) =
    gap 11 (g 11) + (gap 13 (g 13) + gap 27 (g 27)) +
    (gap 14 (g 14) + gap 29 (g 29) + gap 44 (g 44)) +
    (gap 15 (g 15) + gap 31 (g 31)) +
    (gap 16 (g 16) + gap 33 (g 33)) +
    gap 17 (g 17) +
    (gap 18 (g 18) + gap 37 (g 37)) +
    (gap 19 (g 19) + gap 39 (g 39)) +
    gap 20 (g 20) +
    (gap 21 (g 21) + gap 43 (g 43)) +
    (gap 22 (g 22) + gap 45 (g 45)) := by
    dsimp only [S]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; ring
  linarith

private lemma gap_sum_ge_d8 (g : Fin 49 → Fin 7 × Fin 7) :
    gap 11 (g 11) + (gap 13 (g 13) + gap 27 (g 27)) +
    (gap 14 (g 14) + gap 29 (g 29) + gap 44 (g 44)) +
    (gap 15 (g 15) + gap 31 (g 31) + gap 7 (g 7) + gap 39 (g 39)) +
    (gap 16 (g 16) + gap 33 (g 33)) +
    gap 17 (g 17) +
    (gap 18 (g 18) + gap 37 (g 37)) +
    gap 20 (g 20) +
    (gap 21 (g 21) + gap 43 (g 43)) +
    (gap 22 (g 22) + gap 45 (g 45)) ≤ ∑ i : Fin 49, gap i (g i) := by
  let S : Finset (Fin 49) :=
    {11, 13, 27, 14, 29, 44, 15, 31, 7, 39, 16, 33, 17, 18, 37, 20, 21, 43, 22, 45}
  have hsub : ∑ i ∈ S, gap i (g i) ≤ ∑ i : Fin 49, gap i (g i) :=
    Finset.sum_le_univ_sum_of_nonneg (fun i => allowed i (g i))
  have hS : ∑ i ∈ S, gap i (g i) =
    gap 11 (g 11) + (gap 13 (g 13) + gap 27 (g 27)) +
    (gap 14 (g 14) + gap 29 (g 29) + gap 44 (g 44)) +
    (gap 15 (g 15) + gap 31 (g 31) + gap 7 (g 7) + gap 39 (g 39)) +
    (gap 16 (g 16) + gap 33 (g 33)) +
    gap 17 (g 17) +
    (gap 18 (g 18) + gap 37 (g 37)) +
    gap 20 (g 20) +
    (gap 21 (g 21) + gap 43 (g 43)) +
    (gap 22 (g 22) + gap 45 (g 45)) := by
    dsimp only [S]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; ring
  linarith

private lemma fine_sum_ge_11 (g : Fin 49 → Fin 7 × Fin 7) :
    fine g 12 + fine g 14 + fine g 15 + fine g 16 + fine g 17 +
    fine g 18 + fine g 19 + fine g 20 + fine g 21 + fine g 22 + fine g 23 ≤
    ∑ d ∈ Icc 1 24, fine g d := by
  let D : Finset ℕ := {12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23}
  have hsub : D ⊆ Icc 1 24 := by decide
  have hnn : ∀ d ∈ Icc 1 24, d ∉ D → 0 ≤ fine g d := fun d _ _ => by
    dsimp only [fine]; positivity
  have hle : ∑ d ∈ D, fine g d ≤ ∑ d ∈ Icc 1 24, fine g d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  have hD : ∑ d ∈ D, fine g d =
    fine g 12 + fine g 14 + fine g 15 + fine g 16 + fine g 17 +
    fine g 18 + fine g 19 + fine g 20 + fine g 21 + fine g 22 + fine g 23 := by
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; ring
  linarith

private lemma fine_sum_ge_d8 (g : Fin 49 → Fin 7 × Fin 7) :
    fine g 8 + fine g 12 + fine g 14 + fine g 15 + fine g 16 + fine g 17 +
    fine g 18 + fine g 19 + fine g 21 + fine g 22 + fine g 23 ≤
    ∑ d ∈ Icc 1 24, fine g d := by
  let D : Finset ℕ := {8, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23}
  have hsub : D ⊆ Icc 1 24 := by decide
  have hnn : ∀ d ∈ Icc 1 24, d ∉ D → 0 ≤ fine g d := fun d _ _ => by
    dsimp only [fine]; positivity
  have hle : ∑ d ∈ D, fine g d ≤ ∑ d ∈ Icc 1 24, fine g d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  have hD : ∑ d ∈ D, fine g d =
    fine g 8 + fine g 12 + fine g 14 + fine g 15 + fine g 16 + fine g 17 +
    fine g 18 + fine g 19 + fine g 21 + fine g 22 + fine g 23 := by
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; ring
  linarith

set_option maxHeartbeats 1600000 in
private lemma core_obj_le (g : Fin 49 → Fin 7 × Fin 7) (inj : Function.Injective g)
    (h47 : g 47 = (0, 0)) (h23 : g 23 = (6, 6)) (h35 : g 35 = (0, 6)) (h41 : g 41 = (6, 0))
    (hnot1 : ¬ (R (g 29) = 52 ∧ R (g 39) = 52 ∧ 40 ≤ R (g 19) ∧ 40 ≤ R (g 44) ∧
      (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) ∧
      ((g 11 = (5, 0) ∧ g 17 = (6, 1)) ∨ (g 11 = (6, 1) ∧ g 17 = (5, 0)))))
    (hnot2 : ¬ (R (g 29) = 52 ∧ R (g 39) = 52 ∧ R (g 19) = 52 ∧ R (g 44) = 52 ∧
      (g 11 = (5, 0) ∨ g 11 = (6, 1) ∨ g 11 = (4, 0) ∨ g 11 = (6, 2)) ∧
      (g 17 = (5, 0) ∨ g 17 = (6, 1) ∨ g 17 = (4, 0) ∨ g 17 = (6, 2)) ∧
      ¬ ((g 11 = (5, 0) ∧ g 17 = (6, 1)) ∨ (g 11 = (6, 1) ∧ g 17 = (5, 0))) ∧
      (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6)) ∧
      (g 39 ≠ (5, 6) ∧ g 39 ≠ (6, 5)))) :
    obj g ≤ 4 * (57192 : ℤ) := by
  have nc := nc_of_corners g inj h47 h23 h35 h41
  have hnc11 : R (g 11) ≠ 72 := nc 11 (by decide) (by decide) (by decide) (by decide)
  have hnc17 : R (g 17) ≠ 72 := nc 17 (by decide) (by decide) (by decide) (by decide)
  have hnc19 : R (g 19) ≠ 72 := nc 19 (by decide) (by decide) (by decide) (by decide)
  have hnc20 : R (g 20) ≠ 72 := nc 20 (by decide) (by decide) (by decide) (by decide)
  have hnc29 : R (g 29) ≠ 72 := nc 29 (by decide) (by decide) (by decide) (by decide)
  have hnc39 : R (g 39) ≠ 72 := nc 39 (by decide) (by decide) (by decide) (by decide)
  have hnc44 : R (g 44) ≠ 72 := nc 44 (by decide) (by decide) (by decide) (by decide)
  have hnc15 : R (g 15) ≠ 72 := nc 15 (by decide) (by decide) (by decide) (by decide)
  have hnc31 : R (g 31) ≠ 72 := nc 31 (by decide) (by decide) (by decide) (by decide)
  have hnc7  : R (g 7)  ≠ 72 := nc 7  (by decide) (by decide) (by decide) (by decide)
  obtain ⟨f8, f12, _, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23⟩ := fine_expand g h47 h23
  have hX35 : X (g 35) = -6 := by simp [h35, X]
  have hY35 : Y (g 35) = 6 := by simp [h35, Y]
  have hX41 : X (g 41) = 6 := by simp [h41, X]
  have hY41 : Y (g 41) = -6 := by simp [h41, Y]
  have hb12 := d12_base (g 11) hnc11
  have hb14 := t14_corner_lb (g 41) (g 13) (g 27) (Or.inr h41)
    (fun h => absurd (inj h) (by decide)) (fun h => absurd (inj h) (by decide)) (fun h => absurd (inj h) (by decide))
  have hb16 := t16_lb (g 15) (g 31)
    (fun h => absurd (inj h) (by decide))
    (fun h => absurd (inj (h.trans h47.symm)) (by decide))
    (fun h => absurd (inj (h.trans h23.symm)) (by decide))
    (fun h => absurd (inj (h.trans h47.symm)) (by decide))
    (fun h => absurd (inj (h.trans h23.symm)) (by decide))
  have hb17 := pair17_lb (g 16) (g 33)
  have hb18 := d18_base (g 17) hnc17
  have hb19 := pair19_lb (g 18) (g 37)
  have hb20 := pair20_lb (g 19) (g 39)
  have hb21 := d21_base (g 20) hnc20
  have hb22 := pair22_lb (g 21) (g 43)
  have hb23 := pair23_lb (g 22) (g 45)
  have hg_sum := gap_sum_ge_11 g
  have hf_sum := fine_sum_ge_11 g
  have h12e : fine g 12 = 4 * ((X (g 11) - 6)^2 + (Y (g 11) + 6)^2) := by rw [f12, hX35, hY35]; ring
  have h18e : fine g 18 = 6 * ((X (g 17) - 6)^2 + (Y (g 17) + 6)^2) := by rw [f18, hX35, hY35]; ring
  have h21e : fine g 21 = 12 * ((X (g 20) + 6)^2 + (Y (g 20) - 6)^2) := by rw [f21, hX41, hY41]; ring
  have h15_nn : 0 ≤ fine g 15 := by dsimp only [fine]; positivity
  have h20_nn : 0 ≤ fine g 20 := by dsimp only [fine]; positivity
  by_cases hR29 : R (g 29) = 52
  swap
  · have := gap29_not52 (g 29) hnc29 hR29
    have := allowed 14 (g 14); have := allowed 44 (g 44)
    apply obj_le_of_sum_ge g inj; linarith
  have hb15 := t15_base_lb (g 14) (g 29) (g 44) hR29
  by_cases hR39 : R (g 39) = 52
  swap
  · have := gap39_not52 (g 39) hnc39 hR39
    have := allowed 19 (g 19)
    apply obj_le_of_sum_ge g inj; linarith
  by_cases hR19 : 40 ≤ R (g 19)
  swap
  · have := gap19_le36 (g 19) (R_lt40_le36 (g 19) (by omega))
    have := gap39_52 (g 39) hR39
    apply obj_le_of_sum_ge g inj; linarith
  by_cases hR44 : 40 ≤ R (g 44)
  swap
  · have := gap44_le36 (g 44) (R_lt40_le36 (g 44) (by omega))
    have := gap29_52 (g 29) hR29
    have := allowed 14 (g 14)
    apply obj_le_of_sum_ge g inj; linarith
  by_cases h11 : g 11 = (5, 0) ∨ g 11 = (6, 1) ∨ g 11 = (4, 0) ∨ g 11 = (6, 2)
  swap
  · push Not at h11
    have := d12_out (g 11) hnc11 h11.1 h11.2.1 h11.2.2.1 h11.2.2.2
    apply obj_le_of_sum_ge g inj; linarith
  by_cases h17 : g 17 = (5, 0) ∨ g 17 = (6, 1) ∨ g 17 = (4, 0) ∨ g 17 = (6, 2)
  swap
  · push Not at h17
    have := d18_out (g 17) hnc17 h17.1 h17.2.1 h17.2.2.1 h17.2.2.2
    apply obj_le_of_sum_ge g inj; linarith
  by_cases h20s : g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)
  swap
  · push Not at h20s
    have := d21_out5 (g 20) hnc20 h20s.1 h20s.2.1 h20s.2.2.1 h20s.2.2.2.1 h20s.2.2.2.2
    apply obj_le_of_sum_ge g inj; linarith
  by_cases hT : (g 11 = (5, 0) ∧ g 17 = (6, 1)) ∨ (g 11 = (6, 1) ∧ g 17 = (5, 0))
  · exact absurd ⟨hR29, hR39, hR19, hR44, h20s, hT⟩ hnot1
  have h1218 := d12_18_notT (g 11) (g 17) (fun h => absurd (inj h) (by decide)) h11 h17 hT
  by_cases hR19_52 : R (g 19) = 52
  swap
  · have := d20_19_not52 (g 19) (g 39) hnc19 hR19_52 hR39
    apply obj_le_of_sum_ge g inj; linarith
  by_cases hR44_52 : R (g 44) = 52
  swap
  · have ht15 := t15_44_not52 (g 14) (g 29) (g 44) hR29 hnc44 hR44_52
    apply obj_le_of_sum_ge g inj
    linarith only [hg_sum, hf_sum, h12e, h18e, h21e, f14, f15, f16, f17, f19, f20, f22, f23, h1218, hb14, ht15, hb16, hb17, hb19, hb20, hb21, hb22, hb23]
  by_cases h20_4 : g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6)
  swap
  · push Not at h20_4
    have := d21_out4 (g 20) hnc20 h20_4.1 h20_4.2.1 h20_4.2.2.1 h20_4.2.2.2
    apply obj_le_of_sum_ge g inj; linarith
  by_cases h39_ok : g 39 ≠ (5, 6) ∧ g 39 ≠ (6, 5)
  · exact absurd ⟨hR29, hR39, hR19_52, hR44_52, h11, h17, hT, h20_4, h39_ok⟩ hnot2
  have h39_bad : g 39 = (5, 6) ∨ g 39 = (6, 5) := by
    by_contra hc; push Not at hc; exact h39_ok hc
  have h168 := d16_8_bad39 (g 15) (g 31) (g 7) (g 39)
    (fun h => absurd (inj h) (by decide))
    (fun h => absurd (inj h) (by decide))
    (fun h => absurd (inj h) (by decide))
    (fun h => absurd (inj h) (by decide))
    (fun h => absurd (inj h) (by decide))
    (fun h => absurd (inj h) (by decide))
    hnc15 hnc31 hnc7 h39_bad
  have hg_d8 := gap_sum_ge_d8 g
  have hf_d8 := fine_sum_ge_d8 g
  apply obj_le_of_sum_ge g inj
  linarith only [hg_d8, hf_d8, h12e, h18e, h21e, f8, f14, f15, f16, f17, f19, f22, f23, h1218, hb14, hb15, h168, hb17, hb19, hb21, hb22, hb23]

/-- Normalized corners `(48, 24, 36, 42) = ((0,0), (6,6), (0,6), (6,0))` with all forced
    near-corner/radial restrictions and `{g 11, g 17} = {(5,0), (6,1)}`. -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  (2 * ((g 29).1.val:ℤ) - 6)^2 + (2 * ((g 29).2.val:ℤ) - 6)^2 = 52 →
  (2 * ((g 39).1.val:ℤ) - 6)^2 + (2 * ((g 39).2.val:ℤ) - 6)^2 = 52 →
  40 ≤ (2 * ((g 19).1.val:ℤ) - 6)^2 + (2 * ((g 19).2.val:ℤ) - 6)^2 →
  40 ≤ (2 * ((g 44).1.val:ℤ) - 6)^2 + (2 * ((g 44).2.val:ℤ) - 6)^2 →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6) ∨ g 20 = (1, 5)) →
  ((g 11 = (5, 0) ∧ g 17 = (6, 1)) ∨ (g 11 = (6, 1) ∧ g 17 = (5, 0))) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7:ℤ)-1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7:ℤ)-1)
  (∑ d ∈ Icc 1 (49/2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient:ℤ) * ((s.card:ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
       (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)) ≤ 4*(57192:ℤ)

/-- Normalized corners `(48, 24, 36, 42) = ((0,0), (6,6), (0,6), (6,0))` with
    `{g 11, g 17} ≠ {(5,0), (6,1)}`, forcing tighter bounds on labels `20, 45, 21, 40`. -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  (2 * ((g 29).1.val:ℤ) - 6)^2 + (2 * ((g 29).2.val:ℤ) - 6)^2 = 52 →
  (2 * ((g 39).1.val:ℤ) - 6)^2 + (2 * ((g 39).2.val:ℤ) - 6)^2 = 52 →
  (2 * ((g 19).1.val:ℤ) - 6)^2 + (2 * ((g 19).2.val:ℤ) - 6)^2 = 52 →
  (2 * ((g 44).1.val:ℤ) - 6)^2 + (2 * ((g 44).2.val:ℤ) - 6)^2 = 52 →
  (g 11 = (5, 0) ∨ g 11 = (6, 1) ∨ g 11 = (4, 0) ∨ g 11 = (6, 2)) →
  (g 17 = (5, 0) ∨ g 17 = (6, 1) ∨ g 17 = (4, 0) ∨ g 17 = (6, 2)) →
  ¬ ((g 11 = (5, 0) ∧ g 17 = (6, 1)) ∨ (g 11 = (6, 1) ∧ g 17 = (5, 0))) →
  (g 20 = (0, 5) ∨ g 20 = (1, 6) ∨ g 20 = (0, 4) ∨ g 20 = (2, 6)) →
  (g 39 ≠ (5, 6) ∧ g 39 ≠ (6, 5)) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7:ℤ)-1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7:ℤ)-1)
  (∑ d ∈ Icc 1 (49/2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient:ℤ) * ((s.card:ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
       (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)) ≤ 4*(57192:ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 g inj corner antipode hc
  change obj g ≤ 4 * (57192 : ℤ)
  have close (f : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective f)
      (h47 : f 47 = (0, 0)) (h23 : f 23 = (6, 6)) (h35 : f 35 = (0, 6)) (h41 : f 41 = (6, 0)) :
      obj f ≤ 4 * (57192 : ℤ) := by
    by_cases c1 : R (f 29) = 52 ∧ R (f 39) = 52 ∧ 40 ≤ R (f 19) ∧ 40 ≤ R (f 44) ∧
        (f 20 = (0, 5) ∨ f 20 = (1, 6) ∨ f 20 = (0, 4) ∨ f 20 = (2, 6) ∨ f 20 = (1, 5)) ∧
        ((f 11 = (5, 0) ∧ f 17 = (6, 1)) ∨ (f 11 = (6, 1) ∧ f 17 = (5, 0)))
    · exact h1 f hinj h47 h23 h35 h41 c1.1 c1.2.1 c1.2.2.1 c1.2.2.2.1 c1.2.2.2.2.1 c1.2.2.2.2.2
    by_cases c2 : R (f 29) = 52 ∧ R (f 39) = 52 ∧ R (f 19) = 52 ∧ R (f 44) = 52 ∧
        (f 11 = (5, 0) ∨ f 11 = (6, 1) ∨ f 11 = (4, 0) ∨ f 11 = (6, 2)) ∧
        (f 17 = (5, 0) ∨ f 17 = (6, 1) ∨ f 17 = (4, 0) ∨ f 17 = (6, 2)) ∧
        ¬ ((f 11 = (5, 0) ∧ f 17 = (6, 1)) ∨ (f 11 = (6, 1) ∧ f 17 = (5, 0))) ∧
        (f 20 = (0, 5) ∨ f 20 = (1, 6) ∨ f 20 = (0, 4) ∨ f 20 = (2, 6)) ∧
        (f 39 ≠ (5, 6) ∧ f 39 ≠ (6, 5))
    · exact h2 f hinj h47 h23 h35 h41 c2.1 c2.2.1 c2.2.2.1 c2.2.2.2.1
        c2.2.2.2.2.1 c2.2.2.2.2.2.1 c2.2.2.2.2.2.2.1 c2.2.2.2.2.2.2.2.1 c2.2.2.2.2.2.2.2.2
    exact core_obj_le f hinj h47 h23 h35 h41 c1 c2
  have close_swap (f : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective f)
      (h47 : f 47 = (0, 0)) (h23 : f 23 = (6, 6)) (h35R : R (f 35) = 72) (h41R : R (f 41) = 72) :
      obj f ≤ 4 * (57192 : ℤ) := by
    have h35c : f 35 = (0, 6) ∨ f 35 = (6, 0) := by
      rcases corner_classify (f 35) h35R with h | h | h | h
      · exact absurd (hinj (h.trans h47.symm)) (by decide)
      · exact absurd (hinj (h.trans h23.symm)) (by decide)
      · exact Or.inl h
      · exact Or.inr h
    have h41c : f 41 = (0, 6) ∨ f 41 = (6, 0) := by
      rcases corner_classify (f 41) h41R with h | h | h | h
      · exact absurd (hinj (h.trans h47.symm)) (by decide)
      · exact absurd (hinj (h.trans h23.symm)) (by decide)
      · exact Or.inl h
      · exact Or.inr h
    rcases h35c with h35 | h35
    · rcases h41c with h41 | h41
      · exact absurd (hinj (h35.trans h41.symm)) (by decide)
      · exact close f hinj h47 h23 h35 h41
    · rcases h41c with h41 | h41
      · let f' (i : Fin 49) := Prod.swap (f i)
        have hinj' : Function.Injective f' := fun a b h => hinj (Prod.swap_injective h)
        have hres := close f' hinj'
          (by simp [f', h47]) (by simp [f', h23]) (by simp [f', h35]) (by simp [f', h41])
        rwa [show obj f' = obj f from obj_swap f] at hres
      · exact absurd (hinj (h35.trans h41.symm)) (by decide)
  rcases corner_classify (g 47) corner with h47 | h47 | h47 | h47
  · have h23 : g 23 = (6, 6) := by simp [h47] at antipode; ext <;> simp <;> omega
    exact close_swap g inj h47 h23 hc.1 hc.2
  · let g' (i : Fin 49) := ((g i).1.rev, (g i).2.rev)
    have hinj' : Function.Injective g' := fun a b h => inj (by
      simp only [g', Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    have h23 : g 23 = (0, 0) := by simp [h47] at antipode; ext <;> simp <;> omega
    have hR' (i : Fin 49) : R (g' i) = R (g i) := by
      dsimp only [g']; rw [R_flip_x ((g i).1, (g i).2.rev), R_flip_y]
    have hres := close_swap g' hinj'
      (by simp [g', h47]) (by simp [g', h23]) (by rw [hR']; exact hc.1) (by rw [hR']; exact hc.2)
    have hobj : obj g' = obj g := by
      dsimp only [g']; rw [obj_flip_x (fun i => ((g i).1, (g i).2.rev)), obj_flip_y]
    rwa [hobj] at hres
  · let g' (i : Fin 49) := ((g i).1, (g i).2.rev)
    have hinj' : Function.Injective g' := fun a b h => inj (by
      simp only [g', Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    have h23 : g 23 = (6, 0) := by simp [h47] at antipode; ext <;> simp <;> omega
    have hR' (i : Fin 49) : R (g' i) = R (g i) := R_flip_y (g i)
    have hres := close_swap g' hinj'
      (by simp [g', h47]) (by simp [g', h23]) (by rw [hR']; exact hc.1) (by rw [hR']; exact hc.2)
    rwa [obj_flip_y] at hres
  · let g' (i : Fin 49) := ((g i).1.rev, (g i).2)
    have hinj' : Function.Injective g' := fun a b h => inj (by
      simp only [g', Prod.mk.injEq, Fin.rev_inj] at h; exact Prod.ext h.1 h.2)
    have h23 : g 23 = (0, 6) := by simp [h47] at antipode; ext <;> simp <;> omega
    have hR' (i : Fin 49) : R (g' i) = R (g i) := R_flip_x (g i)
    have hres := close_swap g' hinj'
      (by simp [g', h47]) (by simp [g', h23]) (by rw [hR']; exact hc.1) (by rw [hR']; exact hc.2)
    rwa [obj_flip_x] at hres

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
