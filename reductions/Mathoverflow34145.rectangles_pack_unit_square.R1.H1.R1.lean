import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R1

/-!
# Axis-Aligned Coordinate Bridge and Explicit Base Packing for MathOverflow 34145 (`R1.H1`)

Unconditionally proves:
1. **Axis-aligned rectangle characterization** (`rect_toSet_zero`, `rect_interior_zero`):
   for `rotation = 0` and positive width and height, `r.toSet = Icc x (x + w) ×ˢ Icc y (y + h)`
   and `interior r.toSet = Ioo x (x + w) ×ˢ Ioo y (y + h)`.
2. **Half-square reduction and topology elimination** (`pack_of_upper_half_coords`):
   placing rectangle `0` (`1 × 1/2`) at `(0, 0)` covers `[0, 1] × [0, 1/2]` and reduces packing
   `{0, ..., N - 1}` inside `unitSquare` to purely algebraic box-separation inequalities for
   `{1, ..., N - 1}` inside `[0, 1] × [1/2, 1]` (completely eliminating `rigidMotion`, `Angle`,
   `scale`, and `interior`).
3. **Explicit finite packing for all `N ≤ 15`** (`pack_le_fifteen`):
   packs the first 15 rectangles (`1 × 1/2` through `1/15 × 1/16`) into `[0, 1] × [0, 1]`
   using six disjoint sub-boxes of `[0, 1] × [1/2, 1]` with exact rational coordinates.

Splits the remaining purely coordinate-based finite packings (`N ≥ 16`) into:
- `H1`: finite regime `16 ≤ N ≤ 64`, and
- `H2`: asymptotic regime `65 ≤ N`.
-/

namespace OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1

open Mathoverflow34145

/-- Finite coordinate packing of rectangles `1 ≤ n < N` inside `[0, 1] × [1/2, 1]` for `16 ≤ N ≤ 64`. -/
def H1 : Prop :=
  ∀ N : ℕ, 16 ≤ N → N ≤ 64 →
    ∃ (x y : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → n < N →
        0 ≤ x n ∧ x n + 1 / (n + 1 : ℝ) ≤ 1 ∧
        (1 / 2 : ℝ) ≤ y n ∧ y n + 1 / (n + 2 : ℝ) ≤ 1) ∧
      (∀ m n : ℕ, 1 ≤ m → m < N → 1 ≤ n → n < N → m ≠ n →
        x m + 1 / (m + 1 : ℝ) ≤ x n ∨ x n + 1 / (n + 1 : ℝ) ≤ x m ∨
        y m + 1 / (m + 2 : ℝ) ≤ y n ∨ y n + 1 / (n + 2 : ℝ) ≤ y m)

/-- Coordinate packing of rectangles `1 ≤ n < N` inside `[0, 1] × [1/2, 1]` for `65 ≤ N`. -/
def H2 : Prop :=
  ∀ N : ℕ, 65 ≤ N →
    ∃ (x y : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → n < N →
        0 ≤ x n ∧ x n + 1 / (n + 1 : ℝ) ≤ 1 ∧
        (1 / 2 : ℝ) ≤ y n ∧ y n + 1 / (n + 2 : ℝ) ≤ 1) ∧
      (∀ m n : ℕ, 1 ≤ m → m < N → 1 ≤ n → n < N → m ≠ n →
        x m + 1 / (m + 1 : ℝ) ≤ x n ∨ x n + 1 / (n + 1 : ℝ) ≤ x m ∨
        y m + 1 / (m + 2 : ℝ) ≤ y n ∨ y n + 1 / (n + 2 : ℝ) ≤ y m)

lemma rect_toSet_zero (w h x y : ℝ) (hw : 0 < w) (hh : 0 < h) :
    (Rectangle.mk w h (x, y) 0).toSet = Set.Icc x (x + w) ×ˢ Set.Icc y (y + h) := by
  ext p
  simp only [Rectangle.toSet, Set.mem_image, rigidMotion, scale, unitSquare,
    Real.Angle.cos_zero, Real.Angle.sin_zero, mul_one, mul_zero, sub_zero, add_zero,
    Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨u, ⟨hu0, hu1, hv0, hv1⟩, rfl⟩, rfl⟩
    constructor <;> constructor <;> nlinarith
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    refine ⟨(p.1 - x, p.2 - y), ⟨((p.1 - x) / w, (p.2 - y) / h), ?_, ?_⟩, ?_⟩
    · refine ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith),
        div_nonneg (by linarith) hh.le, (div_le_one hh).mpr (by linarith)⟩
    · ext
      · exact mul_div_cancel₀ (p.1 - x) hw.ne'
      · exact mul_div_cancel₀ (p.2 - y) hh.ne'
    · ext <;> dsimp <;> ring

lemma rect_interior_zero (w h x y : ℝ) (hw : 0 < w) (hh : 0 < h) :
    interior (Rectangle.mk w h (x, y) 0).toSet = Set.Ioo x (x + w) ×ˢ Set.Ioo y (y + h) := by
  rw [rect_toSet_zero w h x y hw hh, interior_prod_eq, interior_Icc, interior_Icc]

lemma disjoint_interiors_of_sep {w1 h1 x1 y1 w2 h2 x2 y2 : ℝ}
    (hw1 : 0 < w1) (hh1 : 0 < h1) (hw2 : 0 < w2) (hh2 : 0 < h2)
    (hsep : x1 + w1 ≤ x2 ∨ x2 + w2 ≤ x1 ∨ y1 + h1 ≤ y2 ∨ y2 + h2 ≤ y1) :
    interior (Rectangle.mk w1 h1 (x1, y1) 0).toSet ∩
      interior (Rectangle.mk w2 h2 (x2, y2) 0).toSet = ∅ := by
  rw [rect_interior_zero w1 h1 x1 y1 hw1 hh1, rect_interior_zero w2 h2 x2 y2 hw2 hh2]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨hx1l, hx1u⟩, ⟨hy1l, hy1u⟩⟩, ⟨⟨hx2l, hx2u⟩, ⟨hy2l, hy2u⟩⟩⟩
  rcases hsep with h | h | h | h <;> linarith

lemma pack_of_upper_half_coords (N : ℕ) (x y : ℕ → ℝ)
    (hbound : ∀ n : ℕ, 1 ≤ n → n < N →
      0 ≤ x n ∧ x n + 1 / (n + 1 : ℝ) ≤ 1 ∧
      (1 / 2 : ℝ) ≤ y n ∧ y n + 1 / (n + 2 : ℝ) ≤ 1)
    (hsep : ∀ m n : ℕ, 1 ≤ m → m < N → 1 ≤ n → n < N → m ≠ n →
      x m + 1 / (m + 1 : ℝ) ≤ x n ∨ x n + 1 / (n + 1 : ℝ) ≤ x m ∨
      y m + 1 / (m + 2 : ℝ) ≤ y n ∨ y n + 1 / (n + 2 : ℝ) ≤ y m) :
    ∃ c : Configuration,
      (∀ n : ℕ, n < N → (c.rect n).toSet ⊆ unitSquare) ∧
      ∀ m n : ℕ, m < N → n < N → m ≠ n →
        interior (c.rect m).toSet ∩ interior (c.rect n).toSet = ∅ := by
  let c : Configuration :=
    { rect := fun n =>
        if n = 0 then ⟨1 / (0 + 1 : ℝ), 1 / (0 + 2 : ℝ), (0, 0), 0⟩
        else ⟨1 / (n + 1 : ℝ), 1 / (n + 2 : ℝ), (x n, y n), 0⟩
      rect_width := fun n => by split_ifs with h <;> simp [h]
      rect_height := fun n => by split_ifs with h <;> simp [h] }
  refine ⟨c, ?_, ?_⟩
  · intro n hn
    have hw : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hh : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    by_cases h0 : n = 0
    · subst h0
      change (Rectangle.mk (1 / (0 + 1 : ℝ)) (1 / (0 + 2 : ℝ)) (0, 0) 0).toSet ⊆ unitSquare
      rw [rect_toSet_zero _ _ _ _ (by positivity) (by positivity)]
      intro p hp
      simp only [Set.mem_prod, Set.mem_Icc] at hp
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have h1 : 1 ≤ n := Nat.pos_of_ne_zero h0
      obtain ⟨hx0, hx1, hy0, hy1⟩ := hbound n h1 hn
      have hrect : c.rect n = Rectangle.mk (1 / (n + 1 : ℝ)) (1 / (n + 2 : ℝ)) (x n, y n) 0 := by
        simp [c, h0]
      rw [hrect, rect_toSet_zero _ _ _ _ hw hh]
      intro p hp
      simp only [Set.mem_prod, Set.mem_Icc] at hp
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro m n hm hn hne
    have hwm : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have hhm : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
    have hwn : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hhn : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    by_cases hm0 : m = 0
    · subst hm0
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (Ne.symm hne)
      obtain ⟨_, _, hy0, _⟩ := hbound n hn1 hn
      have hrm : c.rect 0 = Rectangle.mk (1 / (0 + 1 : ℝ)) (1 / (0 + 2 : ℝ)) (0, 0) 0 := by
        simp [c]
      have hrn : c.rect n = Rectangle.mk (1 / (n + 1 : ℝ)) (1 / (n + 2 : ℝ)) (x n, y n) 0 := by
        simp [c, Ne.symm hne]
      rw [hrm, hrn]
      exact disjoint_interiors_of_sep (by positivity) (by positivity) hwn hhn
        (Or.inr (Or.inr (Or.inl (by linarith))))
    · by_cases hn0 : n = 0
      · subst hn0
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        obtain ⟨_, _, hy0, _⟩ := hbound m hm1 hm
        have hrm : c.rect m = Rectangle.mk (1 / (m + 1 : ℝ)) (1 / (m + 2 : ℝ)) (x m, y m) 0 := by
          simp [c, hm0]
        have hrn : c.rect 0 = Rectangle.mk (1 / (0 + 1 : ℝ)) (1 / (0 + 2 : ℝ)) (0, 0) 0 := by
          simp [c]
        rw [hrm, hrn]
        exact disjoint_interiors_of_sep hwm hhm (by positivity) (by positivity)
          (Or.inr (Or.inr (Or.inr (by linarith))))
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hrm : c.rect m = Rectangle.mk (1 / (m + 1 : ℝ)) (1 / (m + 2 : ℝ)) (x m, y m) 0 := by
          simp [c, hm0]
        have hrn : c.rect n = Rectangle.mk (1 / (n + 1 : ℝ)) (1 / (n + 2 : ℝ)) (x n, y n) 0 := by
          simp [c, hn0]
        rw [hrm, hrn]
        exact disjoint_interiors_of_sep hwm hhm hwn hhn (hsep m n hm1 hm hn1 hn hne)

lemma pack_le_fifteen (N : ℕ) (hN : N ≤ 15) :
    ∃ (x y : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → n < N →
        0 ≤ x n ∧ x n + 1 / (n + 1 : ℝ) ≤ 1 ∧
        (1 / 2 : ℝ) ≤ y n ∧ y n + 1 / (n + 2 : ℝ) ≤ 1) ∧
      (∀ m n : ℕ, 1 ≤ m → m < N → 1 ≤ n → n < N → m ≠ n →
        x m + 1 / (m + 1 : ℝ) ≤ x n ∨ x n + 1 / (n + 1 : ℝ) ≤ x m ∨
        y m + 1 / (m + 2 : ℝ) ≤ y n ∨ y n + 1 / (n + 2 : ℝ) ≤ y m) := by
  let x : ℕ → ℝ := fun n =>
    match n with
    | 1 => 0
    | 2 => 1 / 2
    | 3 => 1 / 2
    | 4 => 0
    | 5 => 1 / 5
    | 6 => 5 / 6
    | 7 => 5 / 6
    | 8 => 5 / 6
    | 9 => 5 / 6
    | 10 => 11 / 30
    | 11 => 3 / 4
    | 12 => 3 / 4
    | 13 => 3 / 4
    | 14 => 5 / 6
    | _ => 0
  let y : ℕ → ℝ := fun n =>
    match n with
    | 1 => 1 / 2
    | 2 => 1 / 2
    | 3 => 3 / 4
    | 4 => 5 / 6
    | 5 => 5 / 6
    | 6 => 1 / 2
    | 7 => 5 / 8
    | 8 => 53 / 72
    | 9 => 301 / 360
    | 10 => 5 / 6
    | 11 => 3 / 4
    | 12 => 43 / 52
    | 13 => 327 / 364
    | 14 => 3671 / 3960
    | _ => 1 / 2
  refine ⟨x, y, ?_, ?_⟩
  · intro n hn1 hnN
    have hn14 : n ≤ 14 := by omega
    interval_cases n <;> dsimp [x, y] <;> norm_num
  · intro m n hm1 hmN hn1 hnN hne
    have hlt : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 14 →
        x a + 1 / (a + 1 : ℝ) ≤ x b ∨ x b + 1 / (b + 1 : ℝ) ≤ x a ∨
        y a + 1 / (a + 2 : ℝ) ≤ y b ∨ y b + 1 / (b + 2 : ℝ) ≤ y a := by
      intro a b ha hab hb
      have ha13 : a ≤ 13 := by omega
      interval_cases a <;> interval_cases b <;> dsimp [x, y] <;> norm_num
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt m n hm1 h (by omega)
    · have h' := hlt n m hn1 h (by omega)
      rcases h' with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))

theorem main : H1 → H2 → OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1.H1 := by
  intro h1 h2 N
  by_cases h15 : N ≤ 15
  · obtain ⟨x, y, hb, hs⟩ := pack_le_fifteen N h15
    exact pack_of_upper_half_coords N x y hb hs
  · by_cases h64 : N ≤ 64
    · obtain ⟨x, y, hb, hs⟩ := h1 N (by omega) h64
      exact pack_of_upper_half_coords N x y hb hs
    · obtain ⟨x, y, hb, hs⟩ := h2 N (by omega)
      exact pack_of_upper_half_coords N x y hb hs

end OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1
