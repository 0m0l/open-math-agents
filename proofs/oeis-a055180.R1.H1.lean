import OMAReductions.R_oeis_a055180_R1

-- Step oeis-a055180.R1.H1: hypothesis H1 of reduction oeis-a055180.R1
-- Credit: @treybeathard-jpg

namespace CumulativeCounts

open OMA.S_oeis_a055180

/-- The distinct values in first-occurrence order, together with their frequencies. -/
private def summarize (xs : List ℕ) : List (ℕ × ℕ) :=
  xs.eraseDups.map fun x => (x, xs.count x)

private def segment (table : List (ℕ × ℕ)) : List ℕ :=
  table.flatMap fun p => [p.1, p.2]

private def nextTable (table : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let writes := segment table
  let previous := table.map Prod.fst
  let keys := previous ++ (writes.removeAll previous).eraseDups
  keys.map fun v => (v, (table.lookup v).getD 0 + writes.count v)

private theorem keys_summary (xs : List ℕ) : (summarize xs).map Prod.fst = xs.eraseDups := by
  simp [summarize, List.map_map, Function.comp_def]

private theorem lookup_summary (xs : List ℕ) (v : ℕ) :
    ((summarize xs).lookup v).getD 0 = xs.count v := by
  by_cases hv : v ∈ xs
  · have h := List.lookup_graph (fun x => xs.count x) (List.mem_eraseDups.mpr hv)
    simp [summarize, h]
  · have h : (summarize xs).lookup v = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      have hkv : k ≠ v := by
        rintro rfl
        exact hv (List.mem_eraseDups.mp hk)
      simpa using hkv.symm
    simp [h, List.count_eq_zero_of_not_mem hv]

private theorem next_correct (xs : List ℕ) :
    nextTable (summarize xs) = summarize (xs ++ nextSegment xs) := by
  have hseg : segment (summarize xs) = nextSegment xs := by
    simp [segment, summarize, nextSegment, List.flatMap_map]
  have hremove : (nextSegment xs).removeAll xs.eraseDups = (nextSegment xs).removeAll xs := by
    simp [List.removeAll]
  simp only [nextTable, keys_summary, hseg, hremove, lookup_summary]
  simp only [summarize, List.eraseDups_append, List.count_append]

private def table : ℕ → List (ℕ × ℕ)
  | 0 => [(4, 1)]
  | n+1 => nextTable (table n)

private theorem table_eq (n : ℕ) : table n = summarize (stage n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [table, ih, next_correct, stage]

private theorem member {n m : ℕ} (h : m ∈ (table n).map Prod.fst) : m ∈ stage n := by
  simpa only [table_eq, keys_summary, List.mem_eraseDups] using h


/-- The keys at every stage form a prefix of one list, since a stage only
appends entries. Store the keys once. Each certificate checks the entire
next table, including the newly encountered keys and all frequencies. -/
private def keys : List ℕ :=
  [
    4, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 14, 13, 17, 11, 15, 19, 16, 22, 25, 27, 20, 24, 29,
    21, 18, 26, 32, 23, 36, 28, 40, 31, 30, 43, 34, 46, 35, 49, 37, 52, 42, 38, 33, 55, 45, 44, 41,
    39, 58, 50, 63, 53, 66, 57, 54, 48, 69, 59, 74, 62, 60, 51, 77, 67, 61, 47, 82, 70, 65, 56, 87,
    73, 64, 91, 79, 94, 68, 97, 85, 83, 76, 100, 86, 105, 90, 88, 84, 75, 78, 72, 81, 108, 92, 80, 116,
    96, 121, 103, 124, 107, 127, 110, 109, 99, 71, 130, 113, 111, 101, 98, 135, 117, 114, 93, 141, 122, 118, 102, 106,
    145, 129, 89, 151, 133, 128, 155, 137, 112, 95, 159, 136, 119, 132, 164, 144, 126, 168, 148, 131, 115, 140, 173, 152,
    149, 125, 143, 178, 157, 153, 138, 147, 184, 161, 139, 134, 154, 190, 166, 163, 142, 123, 120, 158, 196, 172, 167, 204,
    177, 104, 169, 209, 160, 176, 213, 189, 183, 146, 179, 217, 193, 188, 174, 165, 223, 197, 192, 170, 171, 187, 230, 203,
    195, 182, 175, 191, 236, 201, 185, 150, 243, 215, 207, 156, 162]

private def row0 : List (ℕ × ℕ) :=
  keys.zip [
    1]

private theorem cert0 : table 0 = row0 := rfl

private def row1 : List (ℕ × ℕ) :=
  keys.zip [
    2, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert1 : table 1 = row1 :=
  (congrArg nextTable cert0).trans (by decide +kernel : nextTable row0 = row1)

private def row2 : List (ℕ × ℕ) :=
  keys.zip [
    3, 3, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert2 : table 2 = row2 :=
  (congrArg nextTable cert1).trans (by decide +kernel : nextTable row1 = row2)

private def row3 : List (ℕ × ℕ) :=
  keys.zip [
    4, 5, 2, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert3 : table 3 = row3 :=
  (congrArg nextTable cert2).trans (by decide +kernel : nextTable row2 = row3)

private def row4 : List (ℕ × ℕ) :=
  keys.zip [
    6, 6, 5, 3, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert4 : table 4 = row4 :=
  (congrArg nextTable cert3).trans (by decide +kernel : nextTable row3 = row4)

private def row5 : List (ℕ × ℕ) :=
  keys.zip [
    7, 8, 6, 5, 3, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert5 : table 5 = row5 :=
  (congrArg nextTable cert4).trans (by decide +kernel : nextTable row4 = row5)

private def row6 : List (ℕ × ℕ) :=
  keys.zip [
    8, 9, 8, 7, 5, 4, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert6 : table 6 = row6 :=
  (congrArg nextTable cert5).trans (by decide +kernel : nextTable row5 = row6)

private def row7 : List (ℕ × ℕ) :=
  keys.zip [
    10, 12, 9, 8, 7, 5, 3, 4, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert7 : table 7 = row7 :=
  (congrArg nextTable cert6).trans (by decide +kernel : nextTable row6 = row7)

private def row8 : List (ℕ × ℕ) :=
  keys.zip [
    12, 14, 10, 10, 9, 6, 5, 6, 3, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert8 : table 8 = row8 :=
  (congrArg nextTable cert7).trans (by decide +kernel : nextTable row7 = row8)

private def row9 : List (ℕ × ℕ) :=
  keys.zip [
    13, 17, 11, 12, 11, 9, 6, 7, 5, 4, 3, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert9 : table 9 = row9 :=
  (congrArg nextTable cert8).trans (by decide +kernel : nextTable row8 = row9)

private def row10 : List (ℕ × ℕ) :=
  keys.zip [
    15, 19, 12, 14, 13, 11, 8, 8, 7, 5, 5, 2, 1, 1, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert10 : table 10 = row10 :=
  (congrArg nextTable cert9).trans (by decide +kernel : nextTable row9 = row10)

private def row11 : List (ℕ × ℕ) :=
  keys.zip [
    16, 22, 15, 15, 16, 12, 10, 11, 8, 6, 7, 4, 3, 2, 4, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert11 : table 11 = row11 :=
  (congrArg nextTable cert10).trans (by decide +kernel : nextTable row10 = row11)

private def row12 : List (ℕ × ℕ) :=
  keys.zip [
    19, 25, 17, 17, 17, 14, 12, 13, 9, 8, 9, 5, 4, 3, 6, 4, 2, 2, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert12 : table 12 = row12 :=
  (congrArg nextTable cert11).trans (by decide +kernel : nextTable row11 = row12)

private def row13 : List (ℕ × ℕ) :=
  keys.zip [
    22, 27, 20, 19, 19, 16, 13, 15, 12, 9, 11, 7, 6, 7, 7, 5, 4, 3, 2, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert13 : table 13 = row13 :=
  (congrArg nextTable cert12).trans (by decide +kernel : nextTable row12 = row13)

private def row14 : List (ℕ × ℕ) :=
  keys.zip [
    24, 29, 22, 21, 21, 18, 17, 16, 14, 10, 13, 8, 8, 8, 9, 7, 7, 5, 4, 2, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert14 : table 14 = row14 :=
  (congrArg nextTable cert13).trans (by decide +kernel : nextTable row13 = row14)

private def row15 : List (ℕ × ℕ) :=
  keys.zip [
    26, 32, 24, 22, 23, 19, 20, 20, 16, 12, 14, 10, 10, 10, 10, 8, 8, 7, 6, 3, 2, 2, 1, 1,
    2, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert15 : table 15 = row15 :=
  (congrArg nextTable cert14).trans (by decide +kernel : nextTable row14 = row15)

private def row16 : List (ℕ × ℕ) :=
  keys.zip [
    27, 36, 28, 24, 24, 21, 22, 23, 17, 17, 16, 12, 11, 11, 11, 9, 10, 9, 8, 4, 3, 5, 3, 2,
    3, 2, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert16 : table 16 = row16 :=
  (congrArg nextTable cert15).trans (by decide +kernel : nextTable row15 = row16)

private def row17 : List (ℕ × ℕ) :=
  keys.zip [
    29, 40, 31, 28, 26, 22, 23, 25, 20, 19, 18, 13, 12, 14, 15, 10, 11, 11, 10, 5, 5, 6, 6, 3,
    5, 3, 2, 2, 3, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert17 : table 17 = row17 :=
  (congrArg nextTable cert16).trans (by decide +kernel : nextTable row16 = row17)

private def row18 : List (ℕ × ℕ) :=
  keys.zip [
    30, 43, 34, 32, 30, 25, 24, 26, 21, 22, 20, 15, 14, 15, 18, 12, 13, 12, 12, 7, 6, 8, 7, 5,
    6, 5, 4, 3, 5, 2, 3, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert18 : table 18 = row18 :=
  (congrArg nextTable cert17).trans (by decide +kernel : nextTable row17 = row18)

private def row19 : List (ℕ × ℕ) :=
  keys.zip [
    32, 46, 36, 35, 34, 28, 27, 28, 22, 23, 24, 17, 16, 16, 19, 15, 14, 13, 14, 9, 7, 10, 9, 6,
    8, 7, 6, 5, 6, 3, 4, 2, 2, 2, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert19 : table 19 = row19 :=
  (congrArg nextTable cert18).trans (by decide +kernel : nextTable row18 = row19)

private def row20 : List (ℕ × ℕ) :=
  keys.zip [
    34, 49, 40, 37, 36, 32, 30, 30, 25, 25, 25, 20, 18, 18, 20, 17, 16, 16, 16, 10, 9, 11, 11, 7,
    9, 8, 7, 7, 8, 5, 7, 3, 3, 3, 2, 3, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert20 : table 20 = row20 :=
  (congrArg nextTable cert19).trans (by decide +kernel : nextTable row19 = row20)

private def row21 : List (ℕ × ℕ) :=
  keys.zip [
    35, 52, 42, 42, 38, 33, 35, 33, 28, 27, 26, 21, 19, 20, 23, 18, 17, 20, 17, 14, 10, 14, 12, 8,
    10, 11, 8, 9, 9, 7, 8, 5, 4, 6, 3, 5, 2, 2, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert21 : table 21 = row21 :=
  (congrArg nextTable cert20).trans (by decide +kernel : nextTable row20 = row21)

private def row22 : List (ℕ × ℕ) :=
  keys.zip [
    37, 55, 45, 44, 41, 35, 37, 37, 31, 30, 28, 24, 20, 23, 25, 19, 19, 21, 18, 15, 12, 17, 13, 9,
    12, 13, 10, 10, 11, 8, 10, 6, 5, 7, 4, 6, 3, 5, 2, 2, 1, 2, 1, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert22 : table 22 = row22 :=
  (congrArg nextTable cert21).trans (by decide +kernel : nextTable row21 = row22)

private def row23 : List (ℕ × ℕ) :=
  keys.zip [
    39, 58, 50, 46, 44, 38, 39, 39, 33, 34, 31, 25, 23, 25, 27, 21, 22, 22, 19, 17, 13, 19, 15, 10,
    14, 15, 11, 11, 13, 9, 12, 7, 7, 9, 5, 7, 4, 7, 3, 6, 2, 3, 2, 3, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert23 : table 23 = row23 :=
  (congrArg nextTable cert22).trans (by decide +kernel : nextTable row22 = row23)

private def row24 : List (ℕ × ℕ) :=
  keys.zip [
    41, 63, 53, 50, 46, 40, 44, 40, 36, 36, 33, 27, 26, 27, 30, 24, 25, 23, 22, 20, 15, 20, 16, 11,
    16, 16, 12, 12, 15, 10, 13, 8, 9, 10, 6, 9, 6, 8, 4, 7, 3, 4, 4, 5, 2, 2, 3, 2,
    3, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert24 : table 24 = row24 :=
  (congrArg nextTable cert23).trans (by decide +kernel : nextTable row23 = row24)

private def row25 : List (ℕ × ℕ) :=
  keys.zip [
    45, 66, 57, 54, 48, 43, 46, 43, 39, 39, 36, 28, 28, 28, 32, 27, 26, 27, 24, 22, 18, 23, 18, 12,
    17, 17, 14, 13, 17, 13, 14, 11, 10, 12, 7, 10, 8, 9, 5, 8, 4, 5, 5, 7, 3, 3, 5, 4,
    4, 2, 3, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert25 : table 25 = row25 :=
  (congrArg nextTable cert24).trans (by decide +kernel : nextTable row24 = row25)

private def row26 : List (ℕ × ℕ) :=
  keys.zip [
    49, 69, 59, 58, 53, 44, 49, 46, 41, 42, 39, 31, 31, 32, 34, 28, 27, 28, 26, 23, 21, 24, 20, 13,
    18, 20, 16, 15, 19, 15, 18, 12, 11, 13, 10, 11, 10, 10, 6, 9, 5, 6, 6, 8, 4, 5, 6, 5,
    7, 3, 4, 2, 2, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert26 : table 26 = row26 :=
  (congrArg nextTable cert25).trans (by decide +kernel : nextTable row25 = row26)

private def row27 : List (ℕ × ℕ) :=
  keys.zip [
    52, 74, 62, 60, 57, 49, 51, 48, 43, 46, 41, 32, 34, 33, 37, 31, 29, 30, 27, 24, 23, 27, 22, 14,
    20, 23, 18, 17, 21, 16, 21, 13, 14, 14, 11, 13, 12, 11, 9, 10, 6, 8, 7, 9, 5, 6, 8, 7,
    9, 5, 5, 3, 4, 2, 2, 2, 2, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert27 : table 27 = row27 :=
  (congrArg nextTable cert26).trans (by decide +kernel : nextTable row26 = row27)

private def row28 : List (ℕ × ℕ) :=
  keys.zip [
    54, 77, 67, 62, 61, 52, 54, 51, 47, 48, 43, 36, 37, 35, 40, 32, 30, 32, 29, 25, 26, 29, 24, 16,
    23, 25, 19, 19, 24, 17, 22, 14, 16, 16, 13, 15, 14, 12, 11, 12, 8, 9, 8, 11, 6, 7, 9, 9,
    10, 6, 6, 4, 5, 3, 4, 3, 4, 2, 2, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert28 : table 28 = row28 :=
  (congrArg nextTable cert27).trans (by decide +kernel : nextTable row27 = row28)

private def row29 : List (ℕ × ℕ) :=
  keys.zip [
    58, 82, 70, 65, 63, 56, 56, 54, 51, 50, 46, 39, 39, 37, 43, 34, 33, 36, 31, 28, 27, 30, 27, 19,
    24, 26, 21, 22, 26, 19, 23, 16, 17, 18, 15, 16, 15, 14, 12, 14, 10, 10, 9, 12, 7, 8, 10, 10,
    11, 7, 7, 5, 6, 4, 5, 6, 6, 3, 3, 2, 3, 2, 3, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert29 : table 29 = row29 :=
  (congrArg nextTable cert28).trans (by decide +kernel : nextTable row28 = row29)

private def row30 : List (ℕ × ℕ) :=
  keys.zip [
    60, 87, 73, 70, 66, 60, 60, 56, 53, 55, 49, 42, 40, 39, 45, 37, 36, 39, 33, 29, 30, 31, 29, 20,
    26, 28, 24, 23, 28, 21, 25, 17, 19, 20, 17, 18, 17, 15, 13, 16, 11, 11, 10, 14, 8, 9, 11, 11,
    14, 9, 9, 7, 7, 5, 6, 8, 7, 4, 4, 3, 4, 3, 5, 2, 2, 2, 2, 1, 1, 1, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert30 : table 30 = row30 :=
  (congrArg nextTable cert29).trans (by decide +kernel : nextTable row29 = row30)

private def row31 : List (ℕ × ℕ) :=
  keys.zip [
    64, 91, 79, 73, 69, 62, 64, 59, 57, 57, 50, 45, 42, 43, 50, 39, 38, 41, 34, 31, 31, 34, 31, 23,
    28, 30, 26, 24, 30, 23, 28, 19, 21, 22, 18, 19, 18, 16, 15, 18, 12, 13, 11, 16, 10, 11, 12, 12,
    17, 10, 10, 8, 9, 7, 7, 9, 8, 5, 5, 4, 5, 7, 6, 3, 3, 3, 3, 2, 3, 2, 4, 1,
    1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert31 : table 31 = row31 :=
  (congrArg nextTable cert30).trans (by decide +kernel : nextTable row30 = row31)

private def row32 : List (ℕ × ℕ) :=
  keys.zip [
    67, 94, 82, 79, 73, 64, 68, 62, 60, 61, 54, 46, 44, 45, 53, 41, 41, 44, 36, 32, 32, 35, 33, 24,
    30, 34, 28, 25, 33, 24, 31, 20, 25, 25, 20, 22, 19, 17, 16, 19, 13, 15, 13, 17, 11, 13, 13, 14,
    19, 11, 13, 9, 10, 8, 10, 10, 9, 7, 7, 5, 7, 8, 7, 4, 4, 4, 4, 3, 4, 3, 5, 2,
    3, 2, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert32 : table 32 = row32 :=
  (congrArg nextTable cert31).trans (by decide +kernel : nextTable row31 = row32)

private def row33 : List (ℕ × ℕ) :=
  keys.zip [
    73, 97, 85, 83, 76, 65, 73, 65, 63, 65, 55, 48, 50, 48, 56, 43, 45, 46, 38, 36, 33, 38, 36, 25,
    31, 35, 29, 28, 34, 26, 33, 21, 27, 27, 21, 24, 21, 19, 17, 20, 14, 16, 14, 20, 12, 15, 16, 17,
    20, 12, 14, 10, 12, 9, 11, 12, 10, 8, 8, 6, 9, 10, 8, 5, 6, 6, 5, 5, 5, 4, 6, 3,
    5, 4, 2, 3, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert33 : table 33 = row33 :=
  (congrArg nextTable cert32).trans (by decide +kernel : nextTable row32 = row33)

private def row34 : List (ℕ × ℕ) :=
  keys.zip [
    76, 100, 87, 86, 82, 70, 74, 69, 66, 69, 60, 52, 51, 51, 58, 45, 47, 49, 39, 38, 36, 42, 38, 27,
    35, 36, 31, 29, 35, 29, 35, 22, 29, 28, 23, 26, 23, 21, 18, 21, 15, 17, 17, 23, 14, 17, 17, 18,
    21, 13, 16, 12, 13, 10, 12, 13, 13, 9, 9, 7, 10, 11, 9, 6, 7, 7, 6, 6, 6, 8, 8, 4,
    8, 5, 3, 4, 2, 2, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert34 : table 34 = row34 :=
  (congrArg nextTable cert33).trans (by decide +kernel : nextTable row33 = row34)

private def row35 : List (ℕ × ℕ) :=
  keys.zip [
    79, 105, 90, 88, 84, 75, 78, 73, 70, 72, 63, 54, 56, 56, 60, 47, 48, 51, 41, 39, 38, 43, 39, 31,
    39, 39, 33, 30, 39, 32, 37, 23, 31, 29, 24, 27, 24, 25, 20, 22, 17, 19, 20, 24, 15, 19, 18, 19,
    23, 15, 17, 13, 14, 12, 13, 14, 14, 12, 10, 9, 11, 13, 12, 7, 8, 8, 8, 8, 8, 9, 9, 6,
    9, 6, 4, 5, 3, 3, 2, 2, 2, 3, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert35 : table 35 = row35 :=
  (congrArg nextTable cert34).trans (by decide +kernel : nextTable row34 = row35)

private def row36 : List (ℕ × ℕ) :=
  keys.zip [
    81, 108, 94, 92, 86, 78, 80, 79, 75, 74, 67, 58, 60, 59, 62, 50, 52, 52, 43, 41, 40, 46, 43, 33,
    40, 41, 34, 32, 42, 33, 38, 24, 34, 31, 26, 28, 25, 26, 21, 24, 18, 20, 22, 26, 16, 20, 19, 21,
    29, 16, 18, 15, 15, 13, 14, 16, 16, 13, 11, 10, 12, 15, 14, 8, 9, 9, 10, 9, 10, 10, 12, 7,
    11, 7, 5, 7, 4, 4, 3, 3, 3, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert36 : table 36 = row36 :=
  (congrArg nextTable cert35).trans (by decide +kernel : nextTable row35 = row36)

private def row37 : List (ℕ × ℕ) :=
  keys.zip [
    85, 116, 97, 96, 88, 79, 84, 81, 79, 79, 70, 61, 63, 60, 65, 54, 54, 57, 45, 43, 41, 49, 46, 35,
    43, 44, 38, 34, 43, 34, 40, 27, 36, 32, 29, 31, 27, 27, 22, 25, 21, 22, 24, 29, 17, 21, 20, 24,
    30, 18, 20, 16, 16, 14, 15, 17, 17, 14, 13, 12, 14, 17, 15, 9, 11, 10, 11, 10, 11, 11, 13, 8,
    12, 8, 6, 9, 6, 5, 4, 4, 4, 5, 3, 4, 2, 2, 2, 2, 3, 3, 2, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert37 : table 37 = row37 :=
  (congrArg nextTable cert36).trans (by decide +kernel : nextTable row36 = row37)

private def row38 : List (ℕ × ℕ) :=
  keys.zip [
    90, 121, 103, 100, 91, 82, 85, 84, 82, 82, 73, 65, 66, 65, 70, 57, 55, 60, 48, 45, 45, 52, 49, 38,
    46, 46, 39, 36, 44, 36, 41, 29, 38, 34, 33, 34, 29, 29, 24, 26, 22, 23, 26, 30, 18, 23, 22, 26,
    31, 19, 21, 18, 17, 15, 17, 20, 18, 15, 14, 13, 15, 19, 16, 10, 12, 12, 12, 11, 13, 13, 14, 9,
    13, 9, 7, 13, 7, 6, 6, 6, 5, 6, 4, 5, 3, 3, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1,
    1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert38 : table 38 = row38 :=
  (congrArg nextTable cert37).trans (by decide +kernel : nextTable row37 = row38)

private def row39 : List (ℕ × ℕ) :=
  keys.zip [
    96, 124, 107, 105, 94, 87, 88, 85, 85, 84, 77, 68, 72, 68, 72, 61, 58, 62, 51, 46, 46, 54, 51, 42,
    48, 50, 43, 37, 47, 39, 42, 30, 40, 36, 34, 37, 32, 30, 26, 27, 24, 24, 29, 32, 20, 26, 24, 28,
    33, 20, 22, 19, 18, 17, 19, 21, 20, 16, 15, 14, 16, 21, 17, 11, 13, 13, 13, 15, 15, 16, 15, 10,
    15, 10, 9, 14, 8, 7, 7, 8, 6, 7, 6, 6, 4, 5, 5, 6, 5, 5, 4, 4, 3, 3, 3, 2,
    2, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert39 : table 39 = row39 :=
  (congrArg nextTable cert38).trans (by decide +kernel : nextTable row38 = row39)

private def row40 : List (ℕ × ℕ) :=
  keys.zip [
    100, 127, 110, 109, 99, 92, 92, 88, 87, 87, 78, 71, 76, 71, 74, 67, 61, 66, 53, 47, 48, 58, 55, 44,
    51, 52, 46, 40, 48, 41, 44, 32, 41, 39, 36, 39, 35, 31, 27, 30, 25, 27, 30, 34, 21, 27, 25, 29,
    35, 22, 24, 20, 19, 18, 20, 23, 22, 17, 16, 15, 18, 22, 20, 13, 14, 15, 15, 16, 16, 17, 16, 12,
    16, 11, 10, 15, 10, 10, 8, 11, 7, 8, 7, 7, 6, 6, 7, 8, 6, 6, 7, 5, 4, 4, 4, 3,
    4, 2, 2, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert40 : table 40 = row40 :=
  (congrArg nextTable cert39).trans (by decide +kernel : nextTable row39 = row40)

private def row41 : List (ℕ × ℕ) :=
  keys.zip [
    105, 130, 113, 111, 101, 97, 98, 92, 88, 91, 80, 73, 78, 74, 77, 72, 63, 72, 57, 50, 52, 62, 57, 46,
    53, 55, 47, 42, 50, 43, 45, 34, 43, 42, 37, 41, 37, 34, 28, 31, 27, 28, 31, 35, 23, 28, 28, 32,
    38, 24, 25, 21, 21, 20, 21, 24, 25, 18, 17, 17, 19, 23, 22, 14, 16, 17, 17, 17, 17, 18, 17, 15,
    17, 12, 11, 16, 11, 11, 9, 12, 8, 10, 9, 8, 7, 7, 9, 9, 7, 8, 8, 6, 5, 7, 5, 4,
    5, 3, 3, 2, 2, 1, 1, 1, 1, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert41 : table 41 = row41 :=
  (congrArg nextTable cert40).trans (by decide +kernel : nextTable row40 = row41)

private def row42 : List (ℕ × ℕ) :=
  keys.zip [
    107, 135, 117, 114, 105, 99, 103, 97, 93, 93, 83, 75, 79, 83, 81, 74, 65, 75, 59, 53, 54, 64, 60, 47,
    57, 58, 48, 44, 53, 44, 50, 35, 46, 43, 40, 44, 39, 36, 29, 34, 29, 31, 33, 36, 25, 30, 29, 34,
    39, 25, 28, 23, 23, 21, 24, 25, 26, 19, 18, 19, 21, 24, 23, 16, 17, 18, 19, 18, 18, 19, 18, 16,
    19, 13, 13, 17, 12, 12, 11, 13, 9, 11, 10, 9, 9, 8, 11, 10, 8, 10, 11, 7, 6, 9, 7, 5,
    6, 4, 4, 3, 3, 2, 2, 2, 2, 3, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert42 : table 42 = row42 :=
  (congrArg nextTable cert41).trans (by decide +kernel : nextTable row41 = row42)

private def row43 : List (ℕ × ℕ) :=
  keys.zip [
    110, 141, 122, 118, 107, 102, 106, 100, 98, 97, 86, 76, 83, 86, 86, 75, 71, 78, 60, 57, 55, 65, 63, 51,
    60, 64, 50, 45, 57, 47, 52, 37, 48, 45, 42, 47, 41, 38, 30, 35, 30, 32, 34, 38, 26, 31, 33, 35,
    42, 27, 30, 24, 26, 22, 26, 27, 28, 20, 20, 21, 22, 26, 24, 17, 18, 19, 21, 19, 19, 21, 19, 17,
    20, 15, 14, 19, 13, 13, 13, 14, 12, 12, 11, 10, 11, 9, 12, 11, 11, 11, 12, 9, 7, 10, 8, 6,
    7, 5, 6, 4, 5, 3, 3, 3, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert43 : table 43 = row43 :=
  (congrArg nextTable cert42).trans (by decide +kernel : nextTable row42 = row43)

private def row44 : List (ℕ × ℕ) :=
  keys.zip [
    114, 145, 129, 122, 110, 105, 109, 102, 101, 100, 91, 79, 87, 89, 92, 77, 77, 79, 63, 58, 58, 69, 66, 52,
    64, 66, 55, 47, 58, 48, 54, 38, 50, 49, 43, 49, 42, 41, 31, 37, 32, 35, 37, 40, 28, 34, 34, 37,
    43, 28, 32, 26, 27, 23, 29, 28, 30, 21, 21, 22, 23, 29, 26, 18, 19, 20, 24, 20, 20, 23, 20, 18,
    21, 17, 15, 20, 14, 14, 15, 15, 14, 14, 13, 14, 12, 10, 13, 12, 13, 13, 13, 10, 8, 11, 9, 7,
    8, 6, 7, 5, 7, 4, 5, 4, 5, 6, 3, 3, 3, 3, 4, 2, 2, 2, 3, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert44 : table 44 = row44 :=
  (congrArg nextTable cert43).trans (by decide +kernel : nextTable row43 = row44)

private def row45 : List (ℕ × ℕ) :=
  keys.zip [
    118, 151, 133, 128, 114, 108, 113, 105, 103, 103, 94, 85, 93, 91, 94, 81, 79, 80, 65, 59, 60, 75, 68, 55,
    68, 69, 58, 50, 62, 49, 58, 40, 52, 51, 46, 52, 43, 43, 34, 41, 34, 37, 39, 41, 30, 35, 35, 39,
    44, 32, 34, 28, 28, 26, 30, 30, 32, 23, 22, 23, 24, 30, 27, 21, 20, 21, 26, 21, 21, 24, 21, 20,
    22, 19, 17, 23, 15, 15, 16, 16, 15, 15, 15, 15, 14, 11, 14, 13, 14, 14, 14, 11, 9, 13, 10, 8,
    9, 7, 8, 6, 8, 5, 7, 6, 6, 7, 4, 4, 4, 5, 5, 3, 3, 4, 4, 2, 3, 2, 3, 2,
    1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert45 : table 45 = row45 :=
  (congrArg nextTable cert44).trans (by decide +kernel : nextTable row44 = row45)

private def row46 : List (ℕ × ℕ) :=
  keys.zip [
    124, 155, 137, 133, 118, 112, 117, 109, 106, 105, 95, 91, 96, 93, 97, 88, 81, 83, 68, 60, 62, 78, 71, 56,
    74, 70, 61, 53, 66, 50, 61, 42, 53, 56, 49, 56, 45, 46, 36, 43, 37, 38, 40, 42, 32, 36, 37, 42,
    47, 35, 36, 29, 29, 27, 31, 31, 33, 25, 24, 24, 26, 32, 29, 22, 21, 22, 27, 22, 22, 26, 22, 21,
    23, 20, 19, 25, 18, 18, 17, 18, 16, 16, 16, 16, 16, 12, 15, 14, 16, 15, 15, 13, 11, 14, 12, 9,
    10, 8, 11, 7, 9, 6, 8, 7, 7, 8, 5, 6, 5, 6, 6, 4, 4, 6, 6, 3, 4, 4, 4, 3,
    2, 2, 2, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert46 : table 46 = row46 :=
  (congrArg nextTable cert45).trans (by decide +kernel : nextTable row45 = row46)

private def row47 : List (ℕ × ℕ) :=
  keys.zip [
    130, 159, 141, 136, 121, 119, 121, 113, 109, 107, 98, 94, 98, 95, 100, 92, 83, 90, 74, 63, 65, 80, 74, 60,
    77, 74, 64, 56, 68, 54, 62, 44, 56, 57, 51, 57, 47, 48, 38, 46, 38, 42, 42, 44, 33, 38, 38, 43,
    48, 36, 38, 30, 32, 29, 32, 32, 34, 26, 25, 26, 28, 34, 30, 23, 22, 25, 29, 23, 24, 27, 26, 22,
    24, 21, 21, 26, 19, 20, 19, 19, 18, 17, 17, 17, 18, 13, 17, 15, 17, 17, 16, 15, 12, 15, 13, 10,
    12, 9, 12, 9, 10, 7, 9, 9, 8, 10, 6, 7, 6, 7, 7, 5, 6, 7, 8, 4, 5, 6, 5, 5,
    3, 3, 3, 2, 3, 2, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert47 : table 47 = row47 :=
  (congrArg nextTable cert46).trans (by decide +kernel : nextTable row46 = row47)

private def row48 : List (ℕ × ℕ) :=
  keys.zip [
    132, 164, 144, 141, 126, 124, 127, 116, 114, 111, 102, 95, 101, 102, 101, 96, 87, 92, 77, 66, 67, 82, 77, 63,
    80, 77, 69, 60, 71, 56, 64, 45, 57, 60, 53, 60, 49, 49, 39, 47, 39, 45, 48, 46, 34, 39, 41, 44,
    49, 37, 39, 32, 33, 30, 35, 34, 37, 27, 26, 30, 30, 36, 32, 25, 23, 26, 31, 24, 25, 29, 29, 23,
    25, 23, 22, 27, 21, 22, 20, 20, 20, 18, 19, 18, 19, 15, 18, 16, 18, 18, 17, 16, 13, 17, 15, 11,
    13, 12, 13, 10, 12, 8, 10, 11, 9, 11, 8, 9, 7, 8, 10, 6, 7, 8, 9, 6, 6, 7, 6, 6,
    4, 4, 4, 3, 4, 3, 2, 2, 2, 3, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert48 : table 48 = row48 :=
  (congrArg nextTable cert47).trans (by decide +kernel : nextTable row47 = row48)

private def row49 : List (ℕ × ℕ) :=
  keys.zip [
    137, 168, 148, 145, 127, 130, 131, 121, 118, 115, 105, 96, 105, 105, 105, 99, 90, 95, 80, 70, 70, 86, 79, 66,
    82, 83, 72, 63, 75, 58, 65, 46, 59, 64, 54, 63, 51, 51, 43, 50, 40, 46, 49, 48, 35, 42, 43, 46,
    54, 38, 40, 34, 35, 32, 37, 35, 39, 29, 27, 31, 31, 40, 33, 29, 25, 27, 33, 26, 26, 30, 31, 25,
    26, 25, 23, 28, 22, 23, 21, 21, 21, 19, 20, 19, 20, 16, 19, 17, 19, 19, 18, 17, 14, 19, 17, 13,
    15, 13, 14, 12, 13, 10, 11, 12, 10, 13, 9, 10, 9, 11, 11, 7, 8, 10, 10, 8, 7, 8, 9, 7,
    5, 5, 5, 4, 5, 4, 3, 3, 3, 5, 2, 2, 2, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert49 : table 49 = row49 :=
  (congrArg nextTable cert48).trans (by decide +kernel : nextTable row48 = row49)

private def row50 : List (ℕ × ℕ) :=
  keys.zip [
    140, 173, 152, 149, 133, 131, 135, 125, 122, 121, 108, 99, 110, 109, 109, 101, 97, 97, 82, 74, 73, 89, 80, 69,
    86, 85, 76, 65, 78, 59, 67, 50, 63, 66, 57, 65, 55, 55, 45, 52, 41, 48, 51, 51, 36, 43, 44, 47,
    56, 40, 42, 37, 36, 34, 38, 38, 41, 30, 29, 32, 32, 41, 36, 30, 26, 28, 34, 28, 29, 32, 32, 26,
    27, 27, 24, 30, 23, 24, 22, 22, 23, 20, 21, 21, 25, 18, 20, 18, 21, 20, 20, 18, 15, 20, 19, 14,
    17, 15, 15, 13, 14, 12, 12, 13, 12, 14, 11, 11, 10, 12, 12, 8, 9, 11, 11, 9, 8, 10, 10, 8,
    7, 6, 6, 5, 6, 5, 4, 5, 4, 7, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert50 : table 50 = row50 :=
  (congrArg nextTable cert49).trans (by decide +kernel : nextTable row49 = row50)

private def row51 : List (ℕ × ℕ) :=
  keys.zip [
    143, 178, 157, 153, 137, 135, 138, 129, 125, 125, 114, 103, 113, 111, 114, 105, 99, 98, 85, 76, 76, 95, 83, 72,
    90, 89, 79, 70, 81, 63, 70, 52, 64, 70, 59, 68, 56, 56, 46, 54, 43, 50, 54, 52, 39, 45, 46, 51,
    57, 41, 44, 39, 37, 36, 40, 39, 43, 32, 31, 34, 33, 42, 39, 31, 28, 29, 36, 30, 30, 35, 34, 27,
    29, 28, 25, 31, 24, 25, 25, 24, 24, 22, 22, 23, 26, 19, 21, 19, 22, 22, 21, 19, 17, 21, 21, 15,
    18, 17, 16, 14, 15, 13, 14, 16, 14, 15, 12, 12, 11, 14, 13, 10, 10, 12, 12, 10, 10, 11, 11, 9,
    8, 7, 8, 6, 8, 6, 5, 6, 5, 8, 4, 4, 4, 3, 3, 3, 3, 2, 2, 3, 2, 1, 1, 1,
    1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert51 : table 51 = row51 :=
  (congrArg nextTable cert50).trans (by decide +kernel : nextTable row50 = row51)

private def row52 : List (ℕ × ℕ) :=
  keys.zip [
    147, 184, 161, 159, 140, 139, 140, 134, 127, 130, 119, 108, 116, 114, 118, 109, 103, 101, 90, 80, 78, 96, 87, 75,
    95, 91, 81, 72, 83, 66, 73, 54, 68, 73, 62, 71, 59, 58, 47, 56, 46, 52, 55, 54, 40, 47, 48, 53,
    62, 42, 46, 41, 38, 37, 42, 42, 44, 33, 33, 35, 34, 43, 41, 32, 29, 30, 37, 31, 34, 36, 37, 28,
    30, 30, 26, 33, 25, 27, 26, 26, 26, 25, 23, 24, 28, 21, 22, 20, 23, 23, 23, 21, 18, 22, 22, 16,
    19, 18, 18, 15, 16, 14, 15, 17, 16, 16, 13, 14, 13, 15, 15, 12, 11, 15, 13, 11, 11, 12, 12, 10,
    9, 9, 10, 7, 9, 7, 6, 8, 6, 10, 5, 5, 5, 4, 4, 4, 4, 3, 3, 4, 3, 2, 2, 2,
    2, 4, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert52 : table 52 = row52 :=
  (congrArg nextTable cert51).trans (by decide +kernel : nextTable row51 = row52)

private def row53 : List (ℕ × ℕ) :=
  keys.zip [
    154, 190, 166, 163, 144, 142, 143, 136, 131, 134, 123, 111, 120, 116, 122, 115, 105, 106, 94, 83, 80, 98, 89, 77,
    98, 95, 86, 74, 88, 68, 76, 56, 70, 77, 64, 74, 62, 60, 48, 60, 48, 56, 57, 58, 42, 48, 50, 56,
    63, 44, 47, 42, 40, 39, 43, 45, 46, 34, 35, 36, 37, 44, 42, 33, 30, 31, 40, 32, 35, 37, 39, 30,
    33, 31, 28, 34, 26, 29, 27, 27, 28, 26, 24, 25, 29, 23, 23, 21, 25, 25, 25, 23, 20, 23, 24, 18,
    21, 19, 20, 16, 17, 16, 16, 19, 17, 18, 15, 15, 14, 17, 16, 13, 12, 17, 14, 12, 12, 14, 13, 11,
    10, 10, 11, 8, 10, 8, 7, 9, 7, 12, 7, 6, 7, 5, 5, 5, 5, 4, 4, 5, 4, 5, 3, 3,
    3, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert53 : table 53 = row53 :=
  (congrArg nextTable cert52).trans (by decide +kernel : nextTable row52 = row53)

private def row54 : List (ℕ × ℕ) :=
  keys.zip [
    158, 196, 172, 167, 152, 144, 148, 139, 133, 138, 128, 115, 123, 121, 125, 118, 108, 111, 95, 88, 83, 101, 92, 80,
    101, 98, 89, 76, 93, 70, 79, 59, 73, 80, 66, 77, 64, 63, 49, 63, 49, 60, 58, 61, 43, 50, 53, 57,
    66, 46, 49, 44, 41, 40, 45, 46, 50, 35, 36, 39, 39, 47, 43, 36, 31, 32, 42, 33, 37, 38, 43, 31,
    34, 33, 29, 35, 28, 31, 28, 28, 30, 28, 25, 27, 31, 24, 25, 22, 26, 26, 26, 24, 21, 24, 26, 20,
    22, 20, 21, 17, 18, 17, 17, 20, 18, 19, 16, 16, 16, 18, 19, 14, 13, 18, 15, 13, 14, 15, 14, 13,
    11, 11, 13, 9, 11, 9, 8, 10, 8, 14, 8, 8, 8, 6, 6, 7, 6, 5, 5, 7, 6, 6, 4, 4,
    4, 6, 4, 3, 3, 3, 3, 2, 2, 2, 2, 3, 1, 1, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert54 : table 54 = row54 :=
  (congrArg nextTable cert53).trans (by decide +kernel : nextTable row53 = row54)

private def row55 : List (ℕ × ℕ) :=
  keys.zip [
    163, 204, 177, 173, 155, 151, 151, 145, 136, 140, 129, 120, 128, 125, 129, 121, 111, 115, 98, 91, 85, 105, 96, 82,
    104, 103, 94, 78, 94, 73, 84, 61, 78, 82, 70, 79, 67, 66, 53, 65, 50, 62, 60, 64, 44, 52, 55, 59,
    69, 48, 52, 47, 43, 43, 47, 47, 51, 36, 38, 40, 40, 49, 44, 38, 32, 34, 44, 34, 39, 39, 44, 32,
    36, 35, 30, 37, 29, 32, 29, 29, 32, 30, 26, 28, 32, 25, 27, 23, 27, 27, 27, 25, 23, 26, 29, 21,
    23, 22, 22, 18, 19, 18, 18, 21, 19, 20, 17, 17, 18, 21, 21, 15, 14, 19, 17, 14, 15, 17, 15, 14,
    12, 12, 15, 10, 13, 11, 9, 11, 9, 16, 9, 9, 9, 7, 7, 9, 7, 6, 7, 8, 8, 7, 5, 6,
    5, 8, 5, 4, 4, 4, 5, 3, 3, 3, 4, 4, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert55 : table 55 = row55 :=
  (congrArg nextTable cert54).trans (by decide +kernel : nextTable row54 = row55)

private def row56 : List (ℕ × ℕ) :=
  keys.zip [
    169, 209, 184, 178, 160, 154, 157, 149, 143, 142, 132, 124, 130, 130, 132, 126, 115, 117, 101, 94, 90, 107, 97, 87,
    109, 108, 97, 84, 98, 76, 86, 64, 79, 85, 73, 82, 68, 68, 55, 67, 53, 63, 63, 65, 46, 53, 60, 60,
    72, 49, 54, 48, 45, 45, 48, 48, 53, 38, 40, 41, 42, 51, 46, 39, 34, 36, 48, 37, 41, 41, 45, 33,
    38, 37, 32, 39, 32, 33, 30, 31, 33, 31, 27, 29, 34, 26, 28, 25, 28, 30, 28, 26, 24, 27, 30, 22,
    25, 24, 24, 19, 20, 19, 19, 22, 20, 21, 18, 18, 20, 22, 23, 16, 15, 20, 18, 15, 16, 18, 16, 15,
    14, 15, 16, 13, 14, 13, 11, 12, 10, 17, 10, 11, 10, 8, 8, 10, 8, 7, 8, 9, 10, 9, 7, 7,
    6, 10, 6, 5, 5, 5, 6, 4, 4, 4, 5, 5, 3, 3, 3, 4, 3, 4, 4, 2, 2, 2, 2, 1,
    1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert56 : table 56 = row56 :=
  (congrArg nextTable cert55).trans (by decide +kernel : nextTable row55 = row56)

private def row57 : List (ℕ × ℕ) :=
  keys.zip [
    176, 213, 189, 183, 166, 158, 161, 154, 146, 149, 134, 127, 133, 132, 135, 131, 119, 122, 105, 97, 93, 112, 101, 89,
    111, 113, 100, 87, 100, 78, 90, 66, 82, 89, 74, 85, 71, 69, 57, 70, 54, 65, 66, 69, 48, 57, 61, 64,
    75, 50, 55, 51, 49, 46, 49, 50, 58, 39, 41, 42, 43, 54, 48, 40, 36, 37, 49, 39, 42, 43, 46, 35,
    40, 39, 33, 41, 34, 36, 33, 33, 34, 33, 28, 31, 35, 28, 29, 27, 29, 31, 30, 27, 26, 28, 31, 23,
    26, 25, 25, 21, 22, 20, 20, 24, 21, 22, 21, 19, 21, 24, 25, 17, 17, 21, 19, 16, 17, 19, 17, 16,
    15, 16, 17, 14, 15, 14, 12, 13, 11, 18, 11, 12, 11, 11, 9, 11, 10, 8, 9, 10, 12, 10, 8, 8,
    8, 11, 8, 7, 7, 6, 7, 5, 6, 5, 6, 6, 5, 4, 4, 5, 5, 5, 5, 3, 3, 3, 3, 2,
    2, 2, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert57 : table 57 = row57 :=
  (congrArg nextTable cert56).trans (by decide +kernel : nextTable row56 = row57)

private def row58 : List (ℕ × ℕ) :=
  keys.zip [
    179, 217, 193, 188, 174, 163, 165, 160, 149, 153, 138, 130, 135, 138, 142, 134, 123, 126, 108, 101, 96, 115, 104, 92,
    117, 115, 103, 88, 102, 81, 94, 69, 86, 91, 77, 88, 74, 72, 61, 72, 55, 68, 67, 74, 50, 58, 62, 67,
    79, 52, 58, 52, 50, 49, 52, 53, 61, 42, 42, 44, 44, 55, 50, 41, 37, 39, 50, 41, 44, 45, 47, 37,
    41, 41, 34, 42, 35, 37, 35, 35, 35, 34, 31, 32, 37, 30, 30, 28, 31, 33, 31, 28, 27, 29, 32, 24,
    27, 26, 26, 22, 23, 22, 21, 25, 22, 24, 22, 21, 23, 26, 26, 19, 18, 22, 21, 17, 19, 20, 18, 17,
    16, 17, 20, 15, 17, 15, 13, 14, 13, 19, 12, 13, 13, 13, 10, 12, 11, 9, 10, 12, 13, 11, 9, 9,
    10, 12, 9, 8, 8, 7, 8, 6, 7, 7, 7, 8, 7, 5, 6, 6, 6, 6, 6, 5, 4, 4, 4, 3,
    3, 3, 2, 2, 2, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert58 : table 58 = row58 :=
  (congrArg nextTable cert57).trans (by decide +kernel : nextTable row57 = row58)

private def row59 : List (ℕ × ℕ) :=
  keys.zip [
    183, 223, 197, 192, 177, 170, 171, 165, 154, 157, 143, 132, 142, 143, 145, 137, 127, 128, 114, 103, 99, 118, 107, 94,
    121, 118, 108, 91, 105, 82, 97, 70, 90, 94, 78, 91, 75, 77, 63, 77, 59, 72, 68, 76, 53, 60, 66, 72,
    81, 55, 63, 53, 52, 50, 53, 54, 62, 44, 43, 47, 46, 56, 51, 43, 40, 42, 52, 42, 45, 46, 48, 38,
    42, 42, 36, 44, 37, 39, 36, 36, 36, 35, 32, 34, 38, 31, 33, 29, 32, 34, 34, 30, 29, 31, 33, 25,
    29, 27, 28, 23, 24, 23, 22, 26, 23, 25, 24, 22, 24, 28, 27, 21, 20, 23, 22, 18, 20, 21, 20, 18,
    17, 18, 21, 16, 18, 16, 14, 15, 14, 20, 13, 14, 14, 14, 11, 13, 13, 10, 11, 13, 16, 12, 10, 10,
    12, 13, 10, 9, 9, 9, 11, 7, 8, 8, 8, 10, 8, 6, 7, 8, 8, 8, 7, 6, 5, 5, 5, 4,
    4, 5, 3, 3, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert59 : table 59 = row59 :=
  (congrArg nextTable cert58).trans (by decide +kernel : nextTable row58 = row59)

private def row60 : List (ℕ × ℕ) :=
  keys.zip [
    187, 230, 203, 195, 182, 173, 175, 173, 158, 163, 146, 138, 148, 145, 149, 139, 128, 132, 118, 106, 102, 123, 111, 98,
    125, 123, 110, 94, 110, 87, 100, 72, 93, 96, 81, 95, 78, 79, 64, 79, 62, 77, 71, 79, 55, 62, 69, 73,
    83, 56, 65, 56, 56, 52, 54, 56, 64, 45, 45, 48, 48, 58, 53, 46, 41, 43, 54, 44, 47, 47, 50, 39,
    43, 43, 39, 45, 40, 41, 38, 37, 37, 37, 33, 35, 40, 33, 34, 30, 34, 36, 37, 32, 31, 32, 34, 26,
    30, 29, 30, 24, 26, 25, 23, 27, 25, 26, 25, 23, 25, 29, 28, 22, 21, 25, 23, 19, 21, 24, 21, 19,
    19, 19, 22, 17, 19, 18, 15, 17, 15, 21, 14, 15, 15, 16, 12, 14, 14, 11, 12, 14, 17, 13, 11, 11,
    13, 14, 13, 10, 11, 10, 12, 8, 9, 9, 9, 11, 10, 7, 8, 9, 10, 9, 8, 7, 6, 6, 6, 5,
    6, 6, 4, 4, 5, 3, 3, 3, 4, 3, 2, 2, 2, 2, 2, 3, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert60 : table 60 = row60 :=
  (congrArg nextTable cert59).trans (by decide +kernel : nextTable row59 = row60)

private def row61 : List (ℕ × ℕ) :=
  keys.zip [
    191, 236, 209, 201, 185, 179, 178, 177, 164, 168, 150, 144, 152, 149, 155, 144, 134, 134, 121, 112, 104, 124, 114, 101,
    130, 125, 114, 97, 114, 89, 102, 75, 95, 100, 85, 99, 80, 81, 65, 84, 64, 78, 73, 82, 57, 66, 71, 76,
    86, 58, 67, 57, 58, 53, 55, 59, 67, 47, 46, 49, 51, 59, 54, 48, 42, 44, 57, 45, 48, 49, 55, 41,
    45, 46, 40, 49, 42, 42, 39, 38, 39, 38, 35, 36, 41, 34, 35, 31, 35, 38, 39, 34, 32, 33, 35, 27,
    32, 30, 31, 25, 27, 26, 26, 28, 26, 28, 26, 24, 27, 30, 30, 23, 22, 26, 25, 20, 22, 26, 23, 21,
    21, 20, 23, 18, 20, 20, 16, 18, 16, 23, 15, 16, 16, 18, 13, 15, 15, 12, 14, 15, 18, 14, 14, 12,
    15, 16, 14, 11, 12, 11, 14, 9, 10, 10, 11, 12, 11, 8, 9, 11, 11, 12, 9, 9, 7, 7, 7, 6,
    7, 7, 5, 5, 6, 4, 4, 4, 5, 5, 3, 3, 3, 3, 3, 4, 2, 2, 2, 2, 2, 1, 1, 1,
    1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert61 : table 61 = row61 :=
  (congrArg nextTable cert60).trans (by decide +kernel : nextTable row60 = row61)

private def row62 : List (ℕ × ℕ) :=
  keys.zip [
    196, 243, 215, 207, 190, 182, 184, 179, 169, 171, 156, 150, 154, 150, 162, 150, 135, 140, 124, 115, 108, 129, 116, 102,
    133, 130, 121, 100, 119, 91, 105, 77, 98, 104, 86, 102, 83, 86, 69, 85, 65, 82, 77, 84, 60, 69, 73, 79,
    90, 61, 68, 58, 60, 55, 59, 61, 70, 48, 49, 50, 52, 60, 56, 49, 45, 45, 59, 47, 49, 51, 56, 42,
    47, 48, 41, 50, 43, 43, 41, 40, 40, 40, 37, 38, 42, 35, 36, 33, 37, 40, 40, 36, 33, 34, 37, 28,
    33, 32, 32, 27, 28, 27, 27, 29, 28, 30, 28, 25, 28, 32, 31, 24, 23, 30, 26, 21, 23, 27, 25, 22,
    22, 21, 25, 19, 21, 21, 18, 19, 18, 25, 16, 17, 17, 19, 15, 18, 16, 14, 15, 16, 19, 15, 15, 14,
    17, 18, 15, 13, 13, 12, 15, 10, 11, 11, 12, 15, 12, 9, 10, 12, 12, 13, 10, 10, 8, 8, 8, 7,
    9, 9, 6, 7, 7, 5, 5, 5, 6, 6, 5, 4, 4, 4, 4, 5, 3, 3, 3, 3, 3, 2, 2, 2,
    2, 2, 2, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert62 : table 62 = row62 :=
  (congrArg nextTable cert61).trans (by decide +kernel : nextTable row61 = row62)

private def row63 : List (ℕ × ℕ) :=
  keys.zip [
    201, 249, 222, 213, 196, 186, 188, 183, 173, 176, 162, 153, 158, 154, 165, 158, 140, 144, 127, 120, 113, 130, 118, 104,
    138, 135, 123, 104, 122, 94, 111, 83, 100, 107, 89, 104, 84, 88, 73, 89, 67, 85, 79, 88, 62, 72, 74, 82,
    91, 63, 71, 59, 61, 56, 60, 62, 73, 51, 52, 51, 53, 64, 58, 52, 46, 48, 62, 49, 51, 53, 59, 43,
    49, 49, 43, 52, 44, 45, 42, 42, 42, 41, 39, 41, 44, 37, 37, 35, 38, 41, 41, 37, 35, 35, 38, 30,
    34, 34, 33, 29, 29, 28, 28, 30, 29, 31, 30, 26, 29, 33, 33, 26, 24, 31, 27, 22, 24, 28, 28, 23,
    23, 23, 26, 20, 23, 22, 19, 20, 19, 26, 17, 18, 19, 20, 16, 19, 17, 15, 16, 17, 21, 17, 16, 15,
    18, 19, 16, 14, 14, 13, 16, 11, 13, 12, 13, 16, 14, 11, 11, 13, 13, 14, 11, 11, 10, 9, 9, 8,
    10, 11, 8, 8, 8, 6, 6, 6, 7, 7, 7, 5, 5, 5, 5, 6, 4, 4, 4, 4, 5, 3, 3, 3,
    3, 4, 3, 2, 2, 2, 2, 5, 1, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert63 : table 63 = row63 :=
  (congrArg nextTable cert62).trans (by decide +kernel : nextTable row62 = row63)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Stage 63 contains every positive integer up through 179. Stage 62 still misses 162. -/
theorem firstComplete : (∀ m : ℕ, 0 < m → m ≤ 179 → m ∈ stage 63) ∧ 162 ∉ stage 62 := by
  have allHit : ∀ i : Fin 180, (i : ℕ) = 0 ∨ (i : ℕ) ∈ row63.map Prod.fst := by decide +kernel
  have missing : 162 ∉ row62.map Prod.fst := by decide +kernel
  rw [← cert62, table_eq, keys_summary, List.mem_eraseDups] at missing
  refine ⟨?_, missing⟩
  intro m hm hb
  apply member
  rw [cert63]
  exact (allHit ⟨m, by omega⟩).resolve_left (by change m ≠ 0; omega)

end CumulativeCounts

theorem OMA.solution : OMA.R_oeis_a055180_R1.H1 := by
  intro m hm hb
  exact ⟨63, CumulativeCounts.firstComplete.1 m hm hb⟩
