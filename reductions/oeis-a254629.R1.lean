import OMAStatements.S_oeis_a254629
import Mathlib

/-!
Reduction of oeis-a254629: positivity is settled for every n ≤ 20 by a range-bound
rewrite and kernel decision. The leftovers are positivity for n > 20, the claim
that a n > 1 for n > 338, and the six auxiliary polynomial representations.
-/
namespace OMA.R_oeis_a254629_R1

open OMA.S_oeis_a254629

private theorem mid_mono {y y' : ℕ} (h : y ≤ y') :
    y * (y + 1) ≤ y' * (y' + 1) := by nlinarith

private theorem right_mono {z z' : ℕ} (h : z ≤ z') :
    z * (4 * z + 1) ≤ z' * (4 * z' + 1) := by nlinarith

private theorem sum_term_le_left (a b c n : ℕ) (hp : a + b + c = n) : a ≤ n := by
  have : a ≤ a + b := Nat.le_add_right a b
  have : a ≤ a + b + c := this.trans (Nat.le_add_right (a + b) c)
  simpa [hp] using this

private theorem sum_term_le_mid (a b c n : ℕ) (hp : a + b + c = n) : b ≤ n := by
  have : b ≤ a + b := Nat.le_add_left b a
  have : b ≤ a + b + c := this.trans (Nat.le_add_right (a + b) c)
  simpa [hp] using this

private theorem sum_term_le_right (a b c n : ℕ) (hp : a + b + c = n) : c ≤ n := by
  have : c ≤ a + b + c := Nat.le_add_left c (a + b)
  simpa [hp] using this

private theorem a_eq_box (n X Y Z : ℕ)
    (hXle : X ≤ n + 1) (hYle : Y ≤ n + 1) (hZle : Z ≤ n + 1)
    (hX : ∀ x, X ≤ x → n < x ^ 2)
    (hY : ∀ y, Y ≤ y → n < y * (y + 1))
    (hZ : ∀ z, Z ≤ z → n < z * (4 * z + 1)) :
    a n = ((Finset.range X ×ˢ Finset.range Y ×ˢ Finset.range Z).filter fun t =>
      t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = n).card := by
  unfold a
  let pred : ℕ × ℕ × ℕ → Prop := fun t =>
    t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = n
  change ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter pred).card =
    ((Finset.range X ×ˢ Finset.range Y ×ˢ Finset.range Z).filter pred).card
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, pred]
  constructor
  · intro ⟨⟨hx, hy, hz⟩, hp⟩
    refine ⟨⟨?_, ?_, ?_⟩, hp⟩
    · by_contra h
      have hlt : n < t.1 ^ 2 := hX t.1 (Nat.le_of_not_lt h)
      exact Nat.lt_irrefl n (hlt.trans_le (sum_term_le_left _ _ _ _ hp))
    · by_contra h
      have hlt : n < t.2.1 * (t.2.1 + 1) := hY t.2.1 (Nat.le_of_not_lt h)
      exact Nat.lt_irrefl n (hlt.trans_le (sum_term_le_mid _ _ _ _ hp))
    · by_contra h
      have hlt : n < t.2.2 * (4 * t.2.2 + 1) := hZ t.2.2 (Nat.le_of_not_lt h)
      exact Nat.lt_irrefl n (hlt.trans_le (sum_term_le_right _ _ _ _ hp))
  · intro ⟨⟨hx, hy, hz⟩, hp⟩
    exact ⟨⟨hx.trans_le hXle, hy.trans_le hYle, hz.trans_le hZle⟩, hp⟩

private theorem a_pos_0 : 0 < a 0 := by
  have hbox : a 0 =
      ((Finset.range 1 ×ˢ Finset.range 1 ×ˢ Finset.range 1).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 0).card := by
    refine a_eq_box 0 1 1 1 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 1 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 0 < 1 ^ 2 := by decide
      omega
    · intro y hy
      have : 1 * (1 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 0 < 1 * (1 + 1) := by decide
      omega
    · intro z hz
      have : 1 * (4 * 1 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 0 < 1 * (4 * 1 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 1 ×ˢ Finset.range 1 ×ˢ Finset.range 1).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 0).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_1 : 0 < a 1 := by
  have hbox : a 1 =
      ((Finset.range 2 ×ˢ Finset.range 1 ×ˢ Finset.range 1).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 1).card := by
    refine a_eq_box 1 2 1 1 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 2 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 1 < 2 ^ 2 := by decide
      omega
    · intro y hy
      have : 1 * (1 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 1 < 1 * (1 + 1) := by decide
      omega
    · intro z hz
      have : 1 * (4 * 1 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 1 < 1 * (4 * 1 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 2 ×ˢ Finset.range 1 ×ˢ Finset.range 1).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 1).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_2 : 0 < a 2 := by
  have hbox : a 2 =
      ((Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 1).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 2).card := by
    refine a_eq_box 2 2 2 1 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 2 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 2 < 2 ^ 2 := by decide
      omega
    · intro y hy
      have : 2 * (2 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 2 < 2 * (2 + 1) := by decide
      omega
    · intro z hz
      have : 1 * (4 * 1 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 2 < 1 * (4 * 1 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 1).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 2).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_3 : 0 < a 3 := by
  have hbox : a 3 =
      ((Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 1).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 3).card := by
    refine a_eq_box 3 2 2 1 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 2 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 3 < 2 ^ 2 := by decide
      omega
    · intro y hy
      have : 2 * (2 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 3 < 2 * (2 + 1) := by decide
      omega
    · intro z hz
      have : 1 * (4 * 1 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 3 < 1 * (4 * 1 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 1).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 3).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_4 : 0 < a 4 := by
  have hbox : a 4 =
      ((Finset.range 3 ×ˢ Finset.range 2 ×ˢ Finset.range 1).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 4).card := by
    refine a_eq_box 4 3 2 1 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 3 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 4 < 3 ^ 2 := by decide
      omega
    · intro y hy
      have : 2 * (2 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 4 < 2 * (2 + 1) := by decide
      omega
    · intro z hz
      have : 1 * (4 * 1 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 4 < 1 * (4 * 1 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 3 ×ˢ Finset.range 2 ×ˢ Finset.range 1).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 4).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_5 : 0 < a 5 := by
  have hbox : a 5 =
      ((Finset.range 3 ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 5).card := by
    refine a_eq_box 5 3 2 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 3 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 5 < 3 ^ 2 := by decide
      omega
    · intro y hy
      have : 2 * (2 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 5 < 2 * (2 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 5 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 3 ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 5).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_6 : 0 < a 6 := by
  have hbox : a 6 =
      ((Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 6).card := by
    refine a_eq_box 6 3 3 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 3 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 6 < 3 ^ 2 := by decide
      omega
    · intro y hy
      have : 3 * (3 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 6 < 3 * (3 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 6 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 6).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_7 : 0 < a 7 := by
  have hbox : a 7 =
      ((Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 7).card := by
    refine a_eq_box 7 3 3 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 3 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 7 < 3 ^ 2 := by decide
      omega
    · intro y hy
      have : 3 * (3 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 7 < 3 * (3 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 7 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 7).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_8 : 0 < a 8 := by
  have hbox : a 8 =
      ((Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 8).card := by
    refine a_eq_box 8 3 3 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 3 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 8 < 3 ^ 2 := by decide
      omega
    · intro y hy
      have : 3 * (3 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 8 < 3 * (3 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 8 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 8).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_9 : 0 < a 9 := by
  have hbox : a 9 =
      ((Finset.range 4 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 9).card := by
    refine a_eq_box 9 4 3 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 4 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 9 < 4 ^ 2 := by decide
      omega
    · intro y hy
      have : 3 * (3 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 9 < 3 * (3 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 9 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 4 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 9).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_10 : 0 < a 10 := by
  have hbox : a 10 =
      ((Finset.range 4 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 10).card := by
    refine a_eq_box 10 4 3 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 4 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 10 < 4 ^ 2 := by decide
      omega
    · intro y hy
      have : 3 * (3 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 10 < 3 * (3 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 10 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 4 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 10).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_11 : 0 < a 11 := by
  have hbox : a 11 =
      ((Finset.range 4 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 11).card := by
    refine a_eq_box 11 4 3 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 4 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 11 < 4 ^ 2 := by decide
      omega
    · intro y hy
      have : 3 * (3 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 11 < 3 * (3 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 11 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 4 ×ˢ Finset.range 3 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 11).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_12 : 0 < a 12 := by
  have hbox : a 12 =
      ((Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 12).card := by
    refine a_eq_box 12 4 4 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 4 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 12 < 4 ^ 2 := by decide
      omega
    · intro y hy
      have : 4 * (4 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 12 < 4 * (4 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 12 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 12).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_13 : 0 < a 13 := by
  have hbox : a 13 =
      ((Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 13).card := by
    refine a_eq_box 13 4 4 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 4 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 13 < 4 ^ 2 := by decide
      omega
    · intro y hy
      have : 4 * (4 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 13 < 4 * (4 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 13 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 13).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_14 : 0 < a 14 := by
  have hbox : a 14 =
      ((Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 14).card := by
    refine a_eq_box 14 4 4 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 4 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 14 < 4 ^ 2 := by decide
      omega
    · intro y hy
      have : 4 * (4 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 14 < 4 * (4 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 14 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 14).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_15 : 0 < a 15 := by
  have hbox : a 15 =
      ((Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 15).card := by
    refine a_eq_box 15 4 4 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 4 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 15 < 4 ^ 2 := by decide
      omega
    · intro y hy
      have : 4 * (4 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 15 < 4 * (4 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 15 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 15).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_16 : 0 < a 16 := by
  have hbox : a 16 =
      ((Finset.range 5 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 16).card := by
    refine a_eq_box 16 5 4 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 5 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 16 < 5 ^ 2 := by decide
      omega
    · intro y hy
      have : 4 * (4 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 16 < 4 * (4 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 16 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 5 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 16).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_17 : 0 < a 17 := by
  have hbox : a 17 =
      ((Finset.range 5 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 17).card := by
    refine a_eq_box 17 5 4 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 5 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 17 < 5 ^ 2 := by decide
      omega
    · intro y hy
      have : 4 * (4 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 17 < 4 * (4 + 1) := by decide
      omega
    · intro z hz
      have : 2 * (4 * 2 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 17 < 2 * (4 * 2 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 5 ×ˢ Finset.range 4 ×ˢ Finset.range 2).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 17).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_18 : 0 < a 18 := by
  have hbox : a 18 =
      ((Finset.range 5 ×ˢ Finset.range 4 ×ˢ Finset.range 3).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 18).card := by
    refine a_eq_box 18 5 4 3 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 5 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 18 < 5 ^ 2 := by decide
      omega
    · intro y hy
      have : 4 * (4 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 18 < 4 * (4 + 1) := by decide
      omega
    · intro z hz
      have : 3 * (4 * 3 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 18 < 3 * (4 * 3 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 5 ×ˢ Finset.range 4 ×ˢ Finset.range 3).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 18).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_19 : 0 < a 19 := by
  have hbox : a 19 =
      ((Finset.range 5 ×ˢ Finset.range 4 ×ˢ Finset.range 3).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 19).card := by
    refine a_eq_box 19 5 4 3 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 5 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 19 < 5 ^ 2 := by decide
      omega
    · intro y hy
      have : 4 * (4 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 19 < 4 * (4 + 1) := by decide
      omega
    · intro z hz
      have : 3 * (4 * 3 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 19 < 3 * (4 * 3 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 5 ×ˢ Finset.range 4 ×ˢ Finset.range 3).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 19).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem a_pos_20 : 0 < a 20 := by
  have hbox : a 20 =
      ((Finset.range 5 ×ˢ Finset.range 5 ×ˢ Finset.range 3).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 20).card := by
    refine a_eq_box 20 5 5 3 (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx
      have : 5 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      have : 20 < 5 ^ 2 := by decide
      omega
    · intro y hy
      have : 5 * (5 + 1) ≤ y * (y + 1) := mid_mono hy
      have : 20 < 5 * (5 + 1) := by decide
      omega
    · intro z hz
      have : 3 * (4 * 3 + 1) ≤ z * (4 * z + 1) := right_mono hz
      have : 20 < 3 * (4 * 3 + 1) := by decide
      omega
  have hcard : 0 <
      ((Finset.range 5 ×ˢ Finset.range 5 ×ˢ Finset.range 3).filter fun t =>
        t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (4 * t.2.2 + 1) = 20).card := by
    set_option maxRecDepth 1000000 in
    decide +kernel
  exact hbox.symm ▸ hcard

private theorem positivity_le_20 : ∀ n : ℕ, n ≤ 20 → 0 < a n := by
  intro n hn
  interval_cases n
  · exact a_pos_0
  · exact a_pos_1
  · exact a_pos_2
  · exact a_pos_3
  · exact a_pos_4
  · exact a_pos_5
  · exact a_pos_6
  · exact a_pos_7
  · exact a_pos_8
  · exact a_pos_9
  · exact a_pos_10
  · exact a_pos_11
  · exact a_pos_12
  · exact a_pos_13
  · exact a_pos_14
  · exact a_pos_15
  · exact a_pos_16
  · exact a_pos_17
  · exact a_pos_18
  · exact a_pos_19
  · exact a_pos_20

/-- Positivity for every n > 20. -/
def H1 : Prop := ∀ n : ℕ, 20 < n → 0 < a n

/-- Multiplicity for every n > 338. -/
def H2 : Prop := ∀ n : ℕ, 338 < n → 1 < a n

/-- The six auxiliary representations of part (ii). -/
def H3 : Prop := ∀ f ∈ polys, ∀ n : ℕ, ∃ x y z : ℕ, n = x ^ 2 + y * (y + 1) + f z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a254629.main := by
  intro hpos hmul hpoly
  refine ⟨?_, hmul, hpoly⟩
  intro n
  rcases Nat.lt_or_ge 20 n with h | h
  · exact hpos n h
  · exact positivity_le_20 n h

end OMA.R_oeis_a254629_R1
