import FormalConjectures.Mathoverflow.«34145»

/-!
A first-fit guillotine packing handles the first 499 rectangles. The next
500 fit in a single column to the right of the unit square. The remaining
rectangles fit on dyadic shelves above the square: their heights sum to
1/500. Both strips belong to the square of side 501/500.

The integer grid, real-rectangle estimates and conversion to a configuration are adapted
from @steveDOTdigital's PRs #322, #402 and #437. The two-strip construction
uses both exposed sides of the finite packing.
-/

namespace OMA.FinitePacking

open Mathoverflow34145 Set

private structure Box where
  index : ℕ
  x : ℕ
  y : ℕ

-- All coordinates use this integer grid. The cell dimensions round the
-- exact side lengths up, and the verifier checks these bounds independently.
private def D : ℕ := 720720000000
private def Box.w (b : Box) := (D+b.index)/(b.index+1)
private def Box.h (b : Box) := (D+b.index+1)/(b.index+2)
private def Box.right (b : Box) := b.x+b.w
private def Box.top (b : Box) := b.y+b.h
private def Fits (b : Box) : Prop :=
  b.right ≤ D ∧ b.top ≤ D ∧ D ≤ b.w*(b.index+1) ∧ D ≤ b.h*(b.index+2)
private def Apart (a b : Box) : Prop :=
  (a.right ≤ b.x ∨ b.right ≤ a.x) ∨ (a.top ≤ b.y ∨ b.top ≤ a.y)

private instance : Std.Symm Apart where
  symm a b h := by
    rcases h with (h|h)|(h|h)
    exacts [Or.inl (Or.inr h), Or.inl (Or.inl h), Or.inr (Or.inr h), Or.inr (Or.inl h)]

-- A slicing tree lays out two subpackings next to or above each other.
-- Its bounding box is computed recursively and no pair of boxes crosses a cut.
private inductive Shape where
  | tile (i : ℕ)
  | beside (left right : Shape)
  | above (lower upper : Shape)
open Shape


private def size : Shape → ℕ × ℕ
  | tile i => let b : Box := ⟨i, 0, 0⟩; (b.w, b.h)
  | beside l r => ((size l).1 + (size r).1, max (size l).2 (size r).2)
  | above l r => (max (size l).1 (size r).1, (size l).2 + (size r).2)

private def cells : Shape → ℕ → ℕ → List Box
  | tile i, x, y => [⟨i, x, y⟩]
  | beside l r, x, y => cells l x y ++ cells r (x+(size l).1) y
  | above l r, x, y => cells l x y ++ cells r x (y+(size l).2)

private def mask : Shape → ℕ
  | tile i => 2^i
  | beside l r | above l r => mask l ||| mask r

private def inside (x y : ℕ) (wh : ℕ × ℕ) (b : Box) : Prop :=
  x ≤ b.x ∧ b.right ≤ x+wh.1 ∧ y ≤ b.y ∧ b.top ≤ y+wh.2

private theorem geometry (p : Shape) (x y : ℕ) :
    (∀ b ∈ cells p x y, inside x y (size p) b) ∧ (cells p x y).Pairwise Apart := by
  induction p generalizing x y with
  | tile i => simp [cells, size, inside, Box.right, Box.top, Box.w, Box.h]
  | beside l r hl hr =>
    obtain ⟨al, pl⟩ := hl x y
    obtain ⟨ar, pr⟩ := hr (x+(size l).1) y
    constructor
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · have := al b hb; simp only [inside, size] at *; omega
      · have := ar b hb; simp only [inside, size] at *; omega
    · apply List.pairwise_append.mpr
      refine ⟨pl, pr, ?_⟩
      intro a ha b hb
      exact Or.inl (Or.inl ((al a ha).2.1.trans (ar b hb).1))
  | above l r hl hr =>
    obtain ⟨al, pl⟩ := hl x y
    obtain ⟨ar, pr⟩ := hr x (y+(size l).2)
    constructor
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · have := al b hb; simp only [inside, size] at *; omega
      · have := ar b hb; simp only [inside, size] at *; omega
    · apply List.pairwise_append.mpr
      refine ⟨pl, pr, ?_⟩
      intro a ha b hb
      exact Or.inr (Or.inl ((al a ha).2.2.2.trans (ar b hb).2.2.1))

private def indices : List Box → ℕ
  | [] => 0
  | b :: bs => 2^b.index ||| indices bs

private lemma covered {xs : List Box} {n : ℕ} (h : (indices xs).testBit n = true) :
    ∃ b ∈ xs, b.index = n := by
  induction xs with
  | nil => simp [indices] at h
  | cons b bs ih =>
    simp only [indices, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨b, by simp, h⟩
    · obtain ⟨v,hv,eq⟩ := ih h
      exact ⟨v, List.mem_cons_of_mem _ hv, eq⟩

private theorem indices_append (xs ys : List Box) :
    indices (xs ++ ys) = indices xs ||| indices ys := by
  induction xs with
  | nil => simp [indices]
  | cons b bs ih => simp [indices, ih, Nat.or_assoc]

private theorem indices_cells (p : Shape) (x y : ℕ) : indices (cells p x y) = mask p := by
  induction p generalizing x y <;> simp_all [cells, mask, indices, indices_append]

private theorem rounded (d k : ℕ) : d ≤ ((d+k)/(k+1))*(k+1) := by
  rw [Nat.div_mul_self_eq_mod_sub_self]
  have h : (d+k)%(k+1) < k+1 := Nat.mod_lt _ (by omega)
  omega

private noncomputable def scaled (u : ℕ) : ℝ := u / D

private lemma scaled_mono {u v : ℕ} (h : u ≤ v) : scaled u ≤ scaled v :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

private lemma scaled_add (u v : ℕ) : scaled (u+v) = scaled u + scaled v := by
  simp [scaled, Nat.cast_add, add_div]

private lemma from_certificate (p : Shape) (bounds : (size p).1 ≤ D ∧ (size p).2 ≤ D)
    (coverage : mask p = 2^499-1) :
    ∃ f : Configuration, (∀ n < 499, (f.rect n).toSet ⊆ Icc 0 1 ×ˢ Icc 0 1) ∧
      ∀ m < 499, ∀ n < 499, m ≠ n →
        interior (f.rect m).toSet ∩ interior (f.rect n).toSet = ∅ := by
  classical
  let xs := cells p 0 0
  obtain ⟨boundsOf, pair⟩ := geometry p 0 0
  have ids : indices xs = 2^499-1 := (indices_cells p 0 0).trans coverage
  have all (b : Box) (hb : b ∈ xs) : Fits b := by
    have h := boundsOf b hb
    obtain ⟨_, hx, _, hy⟩ := h
    refine ⟨by omega, by omega, rounded D b.index, ?_⟩
    simpa [Box.h, Nat.add_assoc] using rounded D (b.index+1)
  have has (n : ℕ) (hn : n < 499) : ∃ b ∈ xs, b.index = n := by
    apply covered
    simpa only [ids, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hn
  let pick (n : ℕ) : Box := if hn : n < 499 then (has n hn).choose else ⟨n,0,0⟩
  have spec (n : ℕ) (hn : n < 499) : pick n ∈ xs ∧ (pick n).index = n := by
    simpa only [pick, dif_pos hn] using (has n hn).choose_spec
  let f : Configuration := {
    rect n := ⟨1/(n+1), 1/(n+2), (scaled (pick n).x, scaled (pick n).y), 0⟩
    rect_width _ := rfl
    rect_height _ := rfl }
  have cell (n : ℕ) (hn : n < 499) : (f.rect n).toSet ⊆
      Icc (scaled (pick n).x) (scaled (pick n).right) ×ˢ
      Icc (scaled (pick n).y) (scaled (pick n).top) := by
    obtain ⟨hb,hi⟩ := spec n hn
    obtain ⟨_, _, hw, hh⟩ := all _ hb
    rw [hi] at hw hh
    have Dpos : 0 < (D : ℝ) := by norm_num [D]
    have coord {k a t : ℝ} {v : ℕ} (hk : 0 < k) (size : (D : ℝ) ≤ v*k)
        (ht : t ∈ Icc 0 1) : a + (1/k)*t ∈ Icc a (a+scaled v) := by
      have hk' : 1/k ≤ scaled v := (div_le_div_iff₀ hk Dpos).2 (by simpa using size)
      exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) ht.1),
        add_le_add_right ((mul_le_of_le_one_right (by positivity) ht.2).trans hk') a⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 at hp
    simp only [f, rigidMotion, scale, Real.Angle.cos_zero, Real.Angle.sin_zero, mul_one,
      mul_zero, sub_zero, add_zero, Box.right, Box.top, scaled_add]
    have hw' : (D : ℝ) ≤ ((pick n).w : ℝ) * ((n : ℝ)+1) := by exact_mod_cast hw
    have hh' : (D : ℝ) ≤ ((pick n).h : ℝ) * ((n : ℝ)+2) := by exact_mod_cast hh
    exact ⟨coord (k := (n : ℝ)+1) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) hw' ⟨hp.1,hp.2.1⟩,
      coord (k := (n : ℝ)+2) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) < 2)) hh' hp.2.2⟩
  refine ⟨f, ?_, ?_⟩
  · intro n hn p hp
    obtain ⟨hx, hy⟩ := cell n hn hp
    obtain ⟨xr,yt,_,_⟩ := all _ (spec n hn).1
    have one : scaled D = 1 := by norm_num [scaled,D]
    have nonneg (u : ℕ) : 0 ≤ scaled u := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact ⟨⟨(nonneg _).trans hx.1, one ▸ hx.2.trans (scaled_mono xr)⟩,
      ⟨(nonneg _).trans hy.1, one ▸ hy.2.trans (scaled_mono yt)⟩⟩
  · intro m hm n hn hmn
    have different : pick m ≠ pick n := fun e =>
      hmn ((spec m hm).2.symm.trans ((congrArg Box.index e).trans (spec n hn).2))
    have sep := pair.forall (spec m hm).1 (spec n hn).1 different
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    have hm' := interior_mono (cell m hm) hp.1
    have hn' := interior_mono (cell n hn) hp.2
    simp only [interior_prod_eq, interior_Icc] at hm' hn'
    rcases sep with (h|h)|(h|h)
    · exact (scaled_mono h).not_gt (hn'.1.1.trans hm'.1.2)
    · exact (scaled_mono h).not_gt (hm'.1.1.trans hn'.1.2)
    · exact (scaled_mono h).not_gt (hn'.2.1.trans hm'.2.2)
    · exact (scaled_mono h).not_gt (hm'.2.1.trans hn'.2.2)

-- Postfix encoding of a slicing floorplan. Tokens 0 and 1 join the two
-- preceding subpackings beside and above respectively. Token n+2 places tile n.
-- The bounding box and index mask below verify the decoded tree independently.
private def cuts : List ℕ := [
  2, 3, 6, 7, 42, 43, 44, 45, 46, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 47, 395, 396, 397, 398, 399, 400, 401, 402, 0, 0, 0, 0, 0, 0,
  0, 1, 48, 336, 337, 338, 339, 340, 341, 342, 0, 0, 0, 0, 0, 0, 1, 140, 141, 142, 403, 404,
  441, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 9, 121, 122, 123, 124, 125, 126, 127,
  128, 129, 130, 131, 132, 133, 134, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 18,
  19, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 54, 55, 56, 1, 1,
  0, 0, 1, 0, 0, 1, 4, 8, 49, 362, 363, 364, 365, 366, 367, 368, 1, 1, 1, 1, 1, 1,
  0, 50, 296, 297, 298, 299, 300, 311, 1, 1, 1, 1, 1, 0, 51, 264, 265, 266, 267, 268, 1, 1,
  1, 1, 0, 52, 240, 241, 242, 243, 375, 1, 1, 1, 1, 0, 53, 220, 221, 222, 223, 1, 1, 1,
  0, 57, 169, 170, 175, 1, 1, 0, 108, 109, 194, 239, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0,
  10, 40, 41, 58, 135, 136, 376, 377, 409, 1, 1, 0, 0, 1, 59, 137, 138, 388, 389, 390, 1, 1,
  0, 0, 1, 60, 120, 139, 0, 1, 116, 117, 143, 1, 1, 0, 0, 0, 0, 0, 1, 20, 369, 370,
  371, 372, 373, 374, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 391, 392, 393, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 21, 181, 182, 183, 184, 185, 186, 187,
  188, 236, 1, 1, 1, 1, 1, 1, 1, 1, 0, 37, 38, 0, 1, 1, 0, 1, 0, 5, 22, 224,
  225, 226, 227, 228, 229, 230, 231, 232, 233, 275, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 23,
  154, 155, 156, 157, 158, 159, 160, 0, 0, 0, 0, 0, 0, 1, 24, 144, 145, 146, 147, 148, 149, 449,
  450, 451, 1, 1, 0, 0, 0, 0, 0, 0, 1, 25, 100, 101, 102, 103, 0, 0, 0, 1, 26, 87,
  88, 89, 189, 190, 1, 0, 0, 0, 1, 33, 61, 303, 304, 305, 306, 307, 0, 0, 0, 0, 1, 68,
  201, 202, 203, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 11, 12, 150, 151, 152, 153, 161, 162,
  163, 164, 165, 166, 167, 168, 171, 172, 276, 277, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 27, 62, 238, 244, 245, 269, 1, 1, 1, 0, 63, 234, 235, 237, 321, 1, 1, 1,
  0, 199, 200, 204, 205, 0, 0, 0, 1, 1, 0, 28, 64, 405, 406, 407, 408, 410, 411, 0, 0, 0,
  0, 0, 1, 65, 394, 412, 413, 414, 415, 416, 0, 0, 0, 0, 0, 1, 191, 192, 193, 417, 418, 0,
  1, 1, 1, 0, 0, 1, 66, 173, 174, 278, 328, 0, 1, 1, 0, 67, 176, 177, 279, 308, 0, 1,
  1, 0, 69, 178, 179, 309, 310, 0, 1, 1, 0, 110, 111, 270, 271, 1, 0, 0, 1, 1, 1, 0,
  1, 0, 0, 13, 14, 180, 195, 196, 197, 198, 206, 207, 208, 209, 210, 211, 212, 213, 214, 419, 420, 0,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 94, 95, 96, 97, 98, 99, 104,
  105, 0, 0, 0, 0, 0, 0, 0, 1, 1, 15, 16, 215, 216, 217, 218, 219, 246, 247, 248, 249, 250,
  251, 252, 253, 254, 290, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 34, 35,
  90, 91, 255, 257, 1, 256, 261, 0, 258, 259, 0, 1, 0, 1, 1, 0, 0, 1, 1, 17, 32, 39,
  260, 421, 0, 262, 422, 0, 263, 423, 0, 272, 424, 0, 273, 425, 0, 274, 426, 0, 280, 427, 428, 1,
  0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 29, 30, 70, 106, 281, 282, 294, 0, 0, 1, 0, 71,
  283, 429, 1, 284, 430, 1, 285, 431, 1, 286, 432, 1, 0, 0, 0, 1, 107, 112, 1, 0, 1, 0,
  0, 31, 36, 287, 288, 289, 291, 292, 293, 295, 301, 1, 1, 1, 1, 1, 1, 1, 0, 302, 433, 1,
  312, 434, 1, 313, 435, 1, 314, 436, 1, 315, 437, 1, 316, 438, 1, 317, 439, 1, 318, 440, 1, 319,
  442, 1, 320, 443, 444, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 72, 73, 74, 75,
  322, 323, 0, 324, 325, 0, 326, 327, 0, 329, 330, 0, 1, 1, 1, 0, 0, 0, 0, 76, 77, 78,
  79, 1, 1, 1, 80, 81, 82, 92, 0, 0, 0, 83, 84, 85, 331, 332, 333, 334, 0, 0, 0, 1,
  1, 1, 86, 93, 113, 445, 446, 447, 459, 0, 0, 0, 1, 335, 448, 452, 0, 453, 454, 0, 455, 499,
  1, 456, 498, 1, 0, 1, 1, 1, 0, 0, 0, 114, 115, 118, 1, 1, 119, 457, 458, 460, 1, 1,
  461, 462, 463, 1, 1, 464, 465, 466, 1, 1, 467, 468, 469, 1, 1, 470, 471, 472, 494, 1, 1, 1,
  473, 474, 475, 0, 0, 476, 477, 479, 1, 1, 478, 480, 0, 481, 482, 1, 483, 495, 496, 0, 1, 0,
  1, 0, 1, 0, 0, 0, 0, 0, 0, 497, 500, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1,
  0, 0, 1, 0, 1, 0, 1
]

private def readCut : Option (List Shape) → ℕ → Option (List Shape)
  | some (b :: a :: rest), 0 => some (beside a b :: rest)
  | some (b :: a :: rest), 1 => some (above a b :: rest)
  | some rest, n+2 => some (tile n :: rest)
  | _, _ => none

private def plan : Shape :=
  match cuts.foldl readCut (some []) with
  | some [p] => p
  | _ => tile 0

set_option maxRecDepth 20000 in
private theorem extent_ok : (size plan).1 ≤ D ∧ (size plan).2 ≤ D := by decide +kernel
set_option maxRecDepth 20000 in
private theorem complete : mask plan = 2^499-1 := by decide +kernel

end OMA.FinitePacking

namespace OMA.Shelves

open Mathoverflow34145 Set

private def level (n : ℕ) := ((n+1)/500).log2
private def base (n : ℕ) : ℝ := 500 * 2 ^ level n
private noncomputable def left (n : ℕ) : ℝ := ((n : ℝ) + 1 - base n) / base n
private noncomputable def bottom (n : ℕ) : ℝ := 1 + 1/500 - 2/base n

private theorem pos (n : ℕ) : 0 < base n := by unfold base; positivity

private theorem extent (n : ℕ) (hn : 499 ≤ n) :
    base n ≤ (n : ℝ)+1 ∧ (n : ℝ)+2 ≤ 2*base n := by
  have hn' : (n+1)/500 ≠ 0 := by omega
  have lo := Nat.log2_self_le hn'
  have hi := Nat.lt_log2_self (n := (n+1)/500)
  rw [pow_succ] at hi
  change 2 ^ level n ≤ (n+1)/500 at lo
  change (n+1)/500 < 2 ^ level n * 2 at hi
  have lo' : 500 * 2 ^ level n ≤ n+1 := by omega
  have hi' : n+2 ≤ 2 * (500 * 2 ^ level n) := by omega
  unfold base
  exact ⟨by exact_mod_cast lo', by exact_mod_cast hi'⟩

-- Level zero is the column on the right. Positive levels are rows above.
private noncomputable def origin (n : ℕ) : ℝ × ℝ :=
  if level n = 0 then (1, left n) else (left n, bottom n)

private noncomputable def cfg : Configuration where
  rect n := ⟨1/(n+1), 1/(n+2), origin n, 0⟩
  rect_width _ := rfl
  rect_height _ := rfl

-- Every rectangle in a shelf fits inside its own square cell.
private theorem cell (n : ℕ) (hn : 499 ≤ n) : (cfg.rect n).toSet ⊆
    Icc (origin n).1 ((origin n).1 + 1/base n) ×ˢ
    Icc (origin n).2 ((origin n).2 + 1/base n) := by
  have coord {z w t : ℝ} (w0 : 0 ≤ w) (hw : w ≤ 1/base n) (ht : t ∈ Icc 0 1) :
      z + w*t ∈ Icc z (z+1/base n) :=
    ⟨le_add_of_nonneg_right (mul_nonneg w0 ht.1),
      add_le_add_right ((mul_le_of_le_one_right w0 ht.2).trans hw) z⟩
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  change 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 at hp
  simp only [cfg, rigidMotion, scale, Real.Angle.cos_zero, Real.Angle.sin_zero,
    mul_one, mul_zero, sub_zero, add_zero]
  exact ⟨coord (by positivity) (one_div_le_one_div_of_le (pos n) (extent n hn).1) ⟨hp.1,hp.2.1⟩,
    coord (by positivity) (one_div_le_one_div_of_le (pos n) (by linarith [(extent n hn).1])) hp.2.2⟩

private theorem whole (n : ℕ) (hn : 499 ≤ n) : (cfg.rect n).toSet ⊆
    if level n = 0 then Icc 1 (501/500) ×ˢ Icc 0 1 else Icc 0 1 ×ˢ Icc 1 (501/500) := by
  have bpos := pos n
  have x0 : 0 ≤ left n := div_nonneg (sub_nonneg.2 (extent n hn).1) bpos.le
  have x1 : left n + 1/base n ≤ 1 := by
    rw [left, ← add_div, div_le_one bpos]
    linarith [(extent n hn).2]
  intro p hp
  obtain ⟨hx,hy⟩ := cell n hn hp
  by_cases hz : level n = 0
  · simp only [origin, if_pos hz] at hx hy ⊢
    have hb : base n = 500 := by simp [base,hz]
    exact ⟨⟨hx.1,hx.2.trans (by norm_num [hb])⟩,⟨x0.trans hy.1,hy.2.trans x1⟩⟩
  · simp only [origin, if_neg hz] at hx hy ⊢
    have pow : (2 : ℝ) ≤ 2 ^ level n := calc
      2 = (2:ℝ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have y0 : 1 ≤ bottom n := by
      have big : (1000 : ℝ) ≤ base n := by unfold base; linarith
      have : 2/base n ≤ 1/500 := (div_le_iff₀ bpos).2 (by linarith)
      unfold bottom
      linarith
    have y1 : bottom n + 1/base n ≤ 501/500 := by
      unfold bottom
      linarith [show 0 < 1/base n from one_div_pos.2 bpos, show 2/base n = 2*(1/base n) by ring]
    exact ⟨⟨x0.trans hx.1,hx.2.trans x1⟩,⟨y0.trans hy.1,hy.2.trans y1⟩⟩

private theorem separate {m n : ℕ} (start : 499 ≤ m) (hmn : m < n) :
    interior (cfg.rect m).toSet ∩ interior (cfg.rect n).toSet = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro p hp
  have hm := interior_mono (cell m start) hp.1
  have hn := interior_mono (cell n (by omega)) hp.2
  simp only [interior_prod_eq, interior_Icc] at hm hn
  have order : level m ≤ level n :=
    (Nat.le_log2 (by omega : (n+1)/500 ≠ 0)).2
      ((Nat.log2_self_le (by omega : (m+1)/500 ≠ 0)).trans (by omega))
  rcases order.eq_or_lt with eq | lt
  · have same : base m = base n := by simp [base,eq]
    have dx : (m : ℝ)+1 ≤ n := by exact_mod_cast hmn
    have sep : left m + 1/base m ≤ left n := by
      rw [left, left, same, ← add_div]
      apply div_le_div_of_nonneg_right _ (pos n).le
      linarith
    by_cases hz : level n = 0
    · have hm0 := eq.trans hz
      simp only [origin, if_pos hm0, if_pos hz] at hm hn
      exact hn.2.1.not_ge (hm.2.2.le.trans sep)
    · have hm0 : level m ≠ 0 := fun h => hz (eq.symm.trans h)
      simp only [origin, if_neg hm0, if_neg hz] at hm hn
      exact hn.1.1.not_ge (hm.1.2.le.trans sep)
  · have twice : 2*base m ≤ base n := calc
      2*base m = 500 * 2^(level m + 1) := by simp only [base,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) lt) (by norm_num)
    have inv : 2/base n ≤ 1/base m := (div_le_div_iff₀ (pos n) (pos m)).2 (by linarith)
    have sep : bottom m + 1/base m ≤ bottom n := by
      unfold bottom
      linarith [show 2/base m = 2*(1/base m) by ring]
    have nz : level n ≠ 0 := by omega
    by_cases mz : level m = 0
    · have fm := interior_mono (whole m start) hp.1
      have fn := interior_mono (whole n (by omega)) hp.2
      simp only [if_pos mz, if_neg nz, interior_prod_eq, interior_Icc] at fm fn
      exact fm.2.2.not_gt fn.2.1
    · simp only [origin, if_neg mz, if_neg nz] at hm hn
      exact hn.2.1.not_ge (hm.2.2.le.trans sep)



end OMA.Shelves

open Mathoverflow34145 Set

namespace OMA

private theorem in_square (p : ℝ × ℝ) (hx : p.1 ∈ Icc 0 (501/500))
    (hy : p.2 ∈ Icc 0 (501/500)) :
    p ∈ Rectangle.toSet ⟨501/500, 501/500, (0, 0), 0⟩ := by
  let s : ℝ := 501/500
  have hs : 0 < s := by norm_num [s]
  refine ⟨scale s s (p.1/s, p.2/s), ⟨(p.1/s, p.2/s), ?_, rfl⟩, ?_⟩
  · exact ⟨div_nonneg hx.1 hs.le, (div_le_one hs).2 hx.2,
      div_nonneg hy.1 hs.le, (div_le_one hs).2 hy.2⟩
  · ext <;> simp [rigidMotion, scale, s] <;> ring

end OMA

theorem OMA.solution : type_of% @Mathoverflow34145.rectangles_pack_square_501_div_500 := by
  obtain ⟨f, fbox, fdis⟩ := OMA.FinitePacking.from_certificate _
    OMA.FinitePacking.extent_ok OMA.FinitePacking.complete
  let t := OMA.Shelves.cfg
  let c : Configuration := {
    rect := fun n => if n < 499 then f.rect n else t.rect n
    rect_width := fun n => by split <;> simp [Configuration.rect_width]
    rect_height := fun n => by split <;> simp [Configuration.rect_height] }
  have apart {m n : ℕ} (hm : m < 499) (hn : 499 ≤ n) :
      interior (f.rect m).toSet ∩ interior (t.rect n).toSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    have hf := interior_mono (fbox m hm) hp.1
    have ht := interior_mono (OMA.Shelves.whole n hn) hp.2
    simp only [interior_prod_eq, interior_Icc] at hf
    by_cases hz : OMA.Shelves.level n = 0
    · simp only [if_pos hz, interior_prod_eq, interior_Icc] at ht
      exact hf.1.2.not_gt ht.1.1
    · simp only [if_neg hz, interior_prod_eq, interior_Icc] at ht
      exact hf.2.2.not_gt ht.2.1
  have hside : (1 : ℝ) ≤ 501/500 := by norm_num
  refine ⟨c, ?_, ?_⟩
  · intro n p hp
    change p ∈ (if n < 499 then f.rect n else t.rect n).toSet at hp
    split at hp
    · rename_i hn
      obtain ⟨hx, hy⟩ := fbox n hn hp
      exact OMA.in_square p ⟨hx.1, hx.2.trans hside⟩ ⟨hy.1, hy.2.trans hside⟩
    · rename_i hn
      have h := OMA.Shelves.whole n (by omega) hp
      by_cases hz : OMA.Shelves.level n = 0
      · simp only [if_pos hz] at h
        exact OMA.in_square p ⟨by linarith [h.1.1],h.1.2⟩ ⟨h.2.1,h.2.2.trans hside⟩
      · simp only [if_neg hz] at h
        exact OMA.in_square p ⟨h.1.1,h.1.2.trans hside⟩ ⟨by linarith [h.2.1],h.2.2⟩
  · intro m n hmn
    by_cases hm : m < 499 <;> by_cases hn : n < 499 <;> simp only [c, hm, hn, if_true, if_false]
    · exact fdis m hm n hn hmn
    · exact apart hm (by omega)
    · rw [inter_comm]
      exact apart hn (by omega)
    · rcases lt_or_gt_of_ne hmn with h | h
      · exact OMA.Shelves.separate (by omega) h
      · rw [inter_comm]
        exact OMA.Shelves.separate (by omega) h
