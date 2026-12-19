import OMAReductions.R_oeis_a034878_R1_H1_R1
import Mathlib

/-!
# Lehmer's Table A, split into a tail bound and a finite census

The remaining count hypothesis says that a finite set of positive integers
`n` for which `n(n+1)` is 19-smooth has cardinality at most 167. Lehmer's
1964 table (On a problem of Størmer, Illinois J. Math. 8, Table A) supplies
167 such neighbours, the last of which is 11859210. Completeness of that
table splits into two classical statements:

* `H1` (effective Størmer bound): there is no 19-smooth consecutive pair
  beyond the last table entry.
* `H2` (finite census): every 19-smooth consecutive pair at most that
  entry already appears in the table.

The kernel checks that the table has 167 distinct elements, so the two
hypotheses recover the count.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a034878_R1_H1_R1_H1_R1

open OMA.R_oeis_a034878_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ 19) →
    n ≤ 11859210

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 11859210 →
    (∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ 19) →
    n ∈ ([
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26,
    27, 32, 33, 34, 35, 38, 39, 44, 48, 49, 50, 51,
    54, 55, 56, 63, 64, 65, 75, 76, 77, 80, 84, 90,
    95, 98, 99, 104, 119, 120, 125, 132, 135, 143, 152, 153,
    168, 169, 170, 175, 189, 195, 208, 209, 220, 224, 242, 255,
    272, 285, 288, 323, 324, 342, 350, 351, 360, 363, 374, 384,
    399, 440, 441, 455, 475, 494, 512, 539, 560, 594, 624, 675,
    714, 728, 832, 935, 968, 1000, 1088, 1155, 1215, 1224, 1274, 1330,
    1444, 1520, 1539, 1700, 1715, 1728, 2057, 2079, 2375, 2400, 2430, 2431,
    2499, 2600, 2925, 3024, 3135, 3249, 4095, 4199, 4224, 4374, 4913, 5775,
    5831, 5928, 5984, 6174, 6655, 6859, 9800, 10240, 10647, 10829, 12375, 12635,
    13376, 14079, 14364, 14399, 23408, 27455, 28560, 28899, 31212, 37179, 43680, 89375,
    104975, 123200, 165375, 194480, 228095, 336140, 601425, 633555, 709631, 5909760, 11859210] : List ℕ)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a034878_R1_H1_R1.H1 := by
  intro hbound hcensus F hF
  let L : List ℕ := [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26,
    27, 32, 33, 34, 35, 38, 39, 44, 48, 49, 50, 51,
    54, 55, 56, 63, 64, 65, 75, 76, 77, 80, 84, 90,
    95, 98, 99, 104, 119, 120, 125, 132, 135, 143, 152, 153,
    168, 169, 170, 175, 189, 195, 208, 209, 220, 224, 242, 255,
    272, 285, 288, 323, 324, 342, 350, 351, 360, 363, 374, 384,
    399, 440, 441, 455, 475, 494, 512, 539, 560, 594, 624, 675,
    714, 728, 832, 935, 968, 1000, 1088, 1155, 1215, 1224, 1274, 1330,
    1444, 1520, 1539, 1700, 1715, 1728, 2057, 2079, 2375, 2400, 2430, 2431,
    2499, 2600, 2925, 3024, 3135, 3249, 4095, 4199, 4224, 4374, 4913, 5775,
    5831, 5928, 5984, 6174, 6655, 6859, 9800, 10240, 10647, 10829, 12375, 12635,
    13376, 14079, 14364, 14399, 23408, 27455, 28560, 28899, 31212, 37179, 43680, 89375,
    104975, 123200, 165375, 194480, 228095, 336140, 601425, 633555, 709631, 5909760, 11859210]
  have hcard : L.toFinset.card = 167 := by decide +kernel
  have hsub : F ⊆ L.toFinset := by
    intro n hn
    obtain ⟨hpos, hsmooth⟩ := hF n hn
    exact List.mem_toFinset.mpr (hcensus n hpos (hbound n hpos hsmooth) hsmooth)
  exact (Finset.card_le_card hsub).trans hcard.le

end OMA.R_oeis_a034878_R1_H1_R1_H1_R1
