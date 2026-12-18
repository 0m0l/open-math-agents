import OMAStatements.S_oeis_a336351
import Mathlib

/-!
# OEIS A336351: a cyclic arrangement of {1, ..., 240}

The statement says that for every positive `k` divisible by `6` there is no cyclic arrangement of
`{1, ..., k}` in which every three neighbors can be reordered into an arithmetic progression.
This file refutes it with an explicit arrangement for `k = 240`, checked below by the kernel:
`arr` lists the arrangement and `pos` lists the position of each value.

Remark (not verified in Lean): a computer search found no such arrangement for
`k = 6, 12, ..., 234`.
-/

namespace A336351K240

/-- The arrangement, read cyclically: position `i` holds `arr[i % 240]`. -/
def arr : List ℕ :=
  [1, 5, 9, 13, 11, 15, 7, 23, 39, 31, 35, 27, 43, 59, 75, 67, 71, 69, 73, 65, 57, 49, 53, 51,
   55, 47, 63, 79, 95, 87, 91, 83, 99, 115, 107, 111, 103, 119, 135, 151, 143, 159, 175, 167,
   183, 199, 191, 195, 187, 179, 171, 163, 155, 147, 139, 131, 123, 127, 125, 126, 124, 128,
   120, 112, 104, 96, 88, 80, 84, 76, 92, 108, 100, 116, 132, 148, 164, 156, 160, 158, 162,
   154, 170, 186, 178, 194, 210, 202, 218, 234, 226, 230, 222, 238, 206, 174, 190, 182, 198,
   166, 134, 150, 118, 86, 102, 94, 110, 78, 46, 62, 54, 58, 50, 42, 34, 38, 30, 22, 26, 24,
   28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 70, 74, 66, 82, 98, 90, 106, 122, 114, 130,
   146, 138, 142, 140, 144, 136, 152, 168, 184, 176, 180, 172, 188, 204, 196, 200, 192, 208,
   224, 240, 232, 236, 228, 220, 212, 216, 214, 215, 213, 217, 221, 225, 229, 233, 237, 235,
   239, 231, 223, 227, 219, 211, 203, 207, 205, 209, 201, 193, 197, 189, 181, 185, 177, 169,
   173, 165, 157, 161, 153, 145, 149, 141, 133, 137, 129, 121, 113, 117, 109, 101, 105, 97, 89,
   81, 85, 77, 93, 61, 29, 45, 37, 41, 33, 25, 17, 21, 19, 20, 18, 16, 14, 12, 10, 8, 6, 4, 2,
   3]

/-- The `240`-periodic function encoding the arrangement. -/
def f (i : ℕ) : ℕ := arr.getD (i % 240) 0

set_option maxRecDepth 100000 in
private theorem arr_ap : ∀ r < 240,
    OMA.S_oeis_a336351.IsAPTriple (f r) (f (r+1)) (f (r+2)) := by
  unfold OMA.S_oeis_a336351.IsAPTriple
  decide +kernel

lemma f_ap (i : ℕ) : OMA.S_oeis_a336351.IsAPTriple (f i) (f (i+1)) (f (i+2)) := by
  simpa only [f, Nat.mod_mod, Nat.mod_add_mod] using
    arr_ap (i % 240) (Nat.mod_lt _ (by decide))

lemma good : OMA.S_oeis_a336351.GoodArrangement 240 f :=
  ⟨fun i => by simp [f], by decide +kernel, f_ap⟩

end A336351K240

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336351.main) := by
  intro h
  exact h 240 (by norm_num) (by norm_num) ⟨A336351K240.f, A336351K240.good⟩
