import OMAReductions.R_oeis_a228430_R1

namespace OMA.A228430Finite

private def Represents (p n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ p + y * (y + 1) / 2).Prime

/- Each block lists explicit witnesses. Lean verifies the arithmetic and primality.
   The exceptional values are omitted via the hypothesis on each block. -/
private theorem quartic_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact (hex (by decide)).elim
  · exact ⟨1, 1, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 1, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 3, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, rfl, by norm_num⟩
  · exact (hex (by decide)).elim
  · exact ⟨2, 5, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 7, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 8, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 7, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 9, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 11, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 12, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 10, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 13, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 11, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 16, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 11, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨14, 5, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 19, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨1, 20, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 19, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 13, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 22, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 21, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 22, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 5, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 26, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 21, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 26, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 28, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 22, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 29, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 31, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 33, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 35, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 32, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 31, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 37, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 38, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨1, 40, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 38, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 41, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 42, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 44, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 39, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 45, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 46, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 45, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 43, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 44, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 50, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 49, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 50, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 53, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 51, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 56, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 55, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 57, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨17, 43, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨1, 60, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 54, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 61, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 63, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 64, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 58, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 65, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨14, 54, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 68, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 66, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 64, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 71, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 69, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 70, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨47, 28, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 74, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 76, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 71, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 77, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 67, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨4, 77, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 74, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨26, 57, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 62, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 84, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 82, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 85, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 83, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 85, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 82, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 89, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 90, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 89, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 87, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 88, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 94, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 96, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 94, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 92, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 99, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨4, 97, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 98, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 101, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨38, 66, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 101, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 103, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 105, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 107, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 105, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 106, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 109, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 110, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 112, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 110, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 108, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 114, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 109, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨12, 106, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨74, 45, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨14, 106, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨4, 117, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 114, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 116, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 118, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨29, 96, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 122, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 121, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 126, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨17, 112, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 127, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 124, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 131, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 129, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 127, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 128, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 135, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 132, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 131, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 136, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨26, 114, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨1, 140, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 139, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 136, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 142, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 141, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 138, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 145, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 126, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 148, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 146, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 144, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 147, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 140, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 146, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 133, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 151, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 153, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 151, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 152, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 158, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨4, 157, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 143, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨15, 148, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 162, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 161, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 159, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 165, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 166, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 168, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 163, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 161, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 170, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 169, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 166, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 169, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 174, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 173, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 171, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 168, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 179, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨16, 165, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 178, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 181, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨9, 175, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 184, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 170, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 180, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 187, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨37, 152, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 187, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 189, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨14, 178, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 189, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 190, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 176, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 190, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 189, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 182, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 196, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 198, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨4, 197, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 194, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 184, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 203, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 197, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 202, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 200, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 207, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 208, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 206, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 208, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 207, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 200, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 211, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 213, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 214, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 212, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 211, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 217, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 218, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨4, 217, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 215, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 220, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 223, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 217, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 223, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 220, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 223, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 228, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨31, 199, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 212, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 226, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 229, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 230, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 232, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨26, 210, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 232, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 234, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 237, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨14, 226, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨5, 236, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 238, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 236, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 222, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 237, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 239, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 240, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 243, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 245, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 246, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 241, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 247, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 245, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 247, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 244, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 251, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 252, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨80, 178, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 253, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 258, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨4, 257, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 259, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 253, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 262, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 264, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 258, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 245, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 266, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 261, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 263, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 265, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 271, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 269, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 266, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 268, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 274, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 273, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 262, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 260, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 274, by decide, by decide, rfl, by norm_num⟩

private theorem quartic_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  interval_cases n
  · exact ⟨5, 276, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 275, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 277, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨17, 267, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 281, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨12, 274, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 285, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 286, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 285, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 271, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨14, 277, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 287, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 285, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 290, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 292, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 295, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 292, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 291, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 297, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 299, by decide, by decide, rfl, by norm_num⟩

private theorem quartic (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 300)
    (hex : n ∉ ({1, 6} : Finset ℕ)) : Represents 4 n := by
  by_cases h20 : n ≤ 20
  · exact quartic_1_20 n (by omega) h20 hex
  by_cases h40 : n ≤ 40
  · exact quartic_21_40 n (by omega) h40 hex
  by_cases h60 : n ≤ 60
  · exact quartic_41_60 n (by omega) h60 hex
  by_cases h80 : n ≤ 80
  · exact quartic_61_80 n (by omega) h80 hex
  by_cases h100 : n ≤ 100
  · exact quartic_81_100 n (by omega) h100 hex
  by_cases h120 : n ≤ 120
  · exact quartic_101_120 n (by omega) h120 hex
  by_cases h140 : n ≤ 140
  · exact quartic_121_140 n (by omega) h140 hex
  by_cases h160 : n ≤ 160
  · exact quartic_141_160 n (by omega) h160 hex
  by_cases h180 : n ≤ 180
  · exact quartic_161_180 n (by omega) h180 hex
  by_cases h200 : n ≤ 200
  · exact quartic_181_200 n (by omega) h200 hex
  by_cases h220 : n ≤ 220
  · exact quartic_201_220 n (by omega) h220 hex
  by_cases h240 : n ≤ 240
  · exact quartic_221_240 n (by omega) h240 hex
  by_cases h260 : n ≤ 260
  · exact quartic_241_260 n (by omega) h260 hex
  by_cases h280 : n ≤ 280
  · exact quartic_261_280 n (by omega) h280 hex
  exact quartic_281_300 n (by omega) hhi hex

private theorem cubic_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact (hex (by decide)).elim
  · exact ⟨1, 1, by decide, by decide, rfl, by norm_num⟩
  · exact (hex (by decide)).elim
  · exact ⟨1, 3, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 2, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 5, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 7, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 8, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 3, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 9, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 11, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 12, by decide, by decide, rfl, by norm_num⟩
  · exact (hex (by decide)).elim
  · exact ⟨7, 8, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 14, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 16, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 11, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 16, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 18, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨1, 20, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 15, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 21, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 23, by decide, by decide, rfl, by norm_num⟩
  · exact (hex (by decide)).elim
  · exact ⟨4, 22, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 17, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 26, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 25, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 23, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 28, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 27, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 29, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 31, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 33, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 35, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 32, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 34, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 20, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 34, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨1, 40, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 26, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 37, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 42, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 44, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 42, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 40, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 47, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 41, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 43, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 41, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 50, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 49, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 47, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 53, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 51, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 56, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 54, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 52, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨37, 23, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨5, 56, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 54, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨31, 32, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 63, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 64, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 62, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 65, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 63, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 68, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 54, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 69, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 71, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 65, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 70, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 68, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 75, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 72, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 59, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 73, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 78, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨4, 77, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 79, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 81, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 62, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 84, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 82, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 80, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨9, 79, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 85, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 74, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 88, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨25, 67, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 80, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 90, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 88, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 95, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 89, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 82, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 92, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 99, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨4, 97, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 95, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 97, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 102, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 89, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨15, 91, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 100, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 107, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨9, 100, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨52, 58, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 101, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 107, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 108, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 107, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 109, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 114, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨40, 77, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 114, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 117, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨37, 83, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨5, 116, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 115, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 116, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 118, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 109, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 107, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 120, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 126, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨28, 101, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 114, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 124, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 131, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 125, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 126, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 128, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 130, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨28, 109, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 134, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 133, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨17, 123, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨1, 140, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨12, 130, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨23, 120, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨37, 107, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨12, 133, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 138, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 137, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 142, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 148, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 143, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨14, 137, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 147, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 149, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 146, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 148, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 146, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 144, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 142, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 152, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 158, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨37, 124, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 155, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 156, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 163, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 149, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 159, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 156, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 167, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 161, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 163, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 164, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 167, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 165, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 158, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨26, 149, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 171, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 164, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 174, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 168, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 179, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨9, 172, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 174, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 176, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 182, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 184, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 179, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 180, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 178, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨52, 137, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨12, 178, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 181, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 179, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨9, 184, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 186, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨31, 164, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨9, 187, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨20, 177, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 191, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨3, 196, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 198, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨13, 188, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 194, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 184, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 191, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 189, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 195, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 200, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 202, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 205, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 194, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨14, 197, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 202, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 197, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 207, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 208, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨25, 191, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨17, 200, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 211, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 212, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 218, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨5, 216, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 215, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 217, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 223, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 209, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 215, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 216, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨46, 182, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 216, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨52, 178, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 212, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 226, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 229, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 218, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 228, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 231, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 224, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 230, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 228, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 218, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨8, 233, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨35, 207, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 236, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨6, 238, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 229, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 239, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 236, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 235, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 233, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 243, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 241, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 242, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 249, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 246, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 248, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨9, 247, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 252, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨55, 203, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨2, 257, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 238, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨13, 248, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 251, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 244, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨49, 215, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 264, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 258, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 260, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 263, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 261, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 263, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 264, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 271, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨100, 173, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 258, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 268, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 263, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨12, 265, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 270, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 257, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨22, 258, by decide, by decide, rfl, by norm_num⟩

private theorem cubic_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  interval_cases n
  · exact ⟨5, 276, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨16, 266, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 272, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨37, 247, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 284, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨8, 278, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 277, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨25, 263, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨12, 277, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 283, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 284, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨10, 282, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨4, 289, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨19, 275, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨11, 284, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨5, 291, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨13, 284, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨7, 291, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨14, 285, by decide, by decide, rfl, by norm_num⟩
  · exact ⟨1, 299, by decide, by decide, rfl, by norm_num⟩

private theorem cubic (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 300)
    (hex : n ∉ ({1, 3, 14, 25} : Finset ℕ)) : Represents 3 n := by
  by_cases h20 : n ≤ 20
  · exact cubic_1_20 n (by omega) h20 hex
  by_cases h40 : n ≤ 40
  · exact cubic_21_40 n (by omega) h40 hex
  by_cases h60 : n ≤ 60
  · exact cubic_41_60 n (by omega) h60 hex
  by_cases h80 : n ≤ 80
  · exact cubic_61_80 n (by omega) h80 hex
  by_cases h100 : n ≤ 100
  · exact cubic_81_100 n (by omega) h100 hex
  by_cases h120 : n ≤ 120
  · exact cubic_101_120 n (by omega) h120 hex
  by_cases h140 : n ≤ 140
  · exact cubic_121_140 n (by omega) h140 hex
  by_cases h160 : n ≤ 160
  · exact cubic_141_160 n (by omega) h160 hex
  by_cases h180 : n ≤ 180
  · exact cubic_161_180 n (by omega) h180 hex
  by_cases h200 : n ≤ 200
  · exact cubic_181_200 n (by omega) h200 hex
  by_cases h220 : n ≤ 220
  · exact cubic_201_220 n (by omega) h220 hex
  by_cases h240 : n ≤ 240
  · exact cubic_221_240 n (by omega) h240 hex
  by_cases h260 : n ≤ 260
  · exact cubic_241_260 n (by omega) h260 hex
  by_cases h280 : n ≤ 280
  · exact cubic_261_280 n (by omega) h280 hex
  exact cubic_281_300 n (by omega) hhi hex

set_option maxRecDepth 4096 in
private theorem notSix {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 6) :
    ¬ (x ^ 4 + y * (y + 1) / 2).Prime := by
  have h : y = 6 - x := by omega
  subst y
  have hx' : x ≤ 5 := by omega
  interval_cases x <;> decide

end OMA.A228430Finite

open OMA.A228430Finite

theorem OMA.solution : OMA.R_oeis_a228430_R1.H1 := by
  constructor
  · intro n hn hb
    constructor
    · rintro ⟨x, y, hx, hy, hs, hp⟩
      exact ⟨by omega, fun hn6 => notSix hx hy (hs.trans hn6) hp⟩
    · rintro ⟨h1, h6⟩
      exact quartic n hn hb (by simp [h1, h6])
  · exact cubic
