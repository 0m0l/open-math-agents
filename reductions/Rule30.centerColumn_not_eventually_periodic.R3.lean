import FormalConjectures.Other.Rule30
import Mathlib

/-!
# Opposite biases on coprime sampling grids

The two tests may use unrelated starting times and spacings, with up to
k - 1 errors in a sample of size k squared. Packing disjoint blocks gives
a clean block of length k. If the sequence has an eventual period, one
such block forces a whole tail of a residue class to have the same color.
The odd and dyadic grids force incompatible colors on a common time.

The distinction between the grids matters. An alternating sequence passes
the white test, while the indicator of multiples of three passes the black
test. Neither test requires any monochromatic run at unit spacing.
-/

namespace OMA.R_Rule30_centerColumn_not_eventually_periodic_R3

open Finset Rule30

/-- Sparse white errors on some odd grid at each scale. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ a d : ℕ, Odd d ∧
    ((range (k * k)).filter fun i => centerColumn (a + d * i) ≠ true).card < k

/-- Sparse black errors on some dyadic grid at each scale. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ b e : ℕ,
    ((range (k * k)).filter fun i => centerColumn (b + 2 ^ e * i) ≠ false).card < k

lemma clean_block (x : ℕ → Bool) (c : Bool) (a d k : ℕ)
    (h : ((range (k * k)).filter fun i => x (a + d * i) ≠ c).card < k) :
    ∃ b : ℕ, ∀ j < k, x (b + d * j) = c := by
  by_contra! bad
  choose j hj wrong using fun i : ℕ => bad (a + d * (k * i))
  let f := fun i => k * i + j i
  have upper (i : ℕ) : f i < k * (i + 1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left (hj i) _
  have inc : StrictMono f := by
    intro i l hil
    exact (upper i).trans_le ((Nat.mul_le_mul_left k hil).trans (Nat.le_add_right _ _))
  have sub : (range k).image f ⊆
      (range (k * k)).filter fun i => x (a + d * i) ≠ c := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    refine mem_filter.mpr ⟨mem_range.mpr ((upper i).trans_le
      (Nat.mul_le_mul_left k (mem_range.mp hi))), ?_⟩
    simpa only [f, Nat.mul_add, Nat.add_assoc] using wrong i
  have hcard := card_le_card sub
  rw [card_image_of_injective _ inc.injective, card_range] at hcard
  exact h.not_ge hcard

lemma residue_tail (x : ℕ → Bool) {N p a d : ℕ} {c : Bool}
    (hp : 0 < p) (hd : 0 < d) (per : ∀ t, N ≤ t → x (t + p) = x t)
    (block : ∀ j < N + p, x (a + d * j) = c) :
    ∀ i : ℕ, N ≤ i → x (a + d * i) = c := by
  have repeat_step (t : ℕ) (ht : N ≤ t) (m : ℕ) : x (t + p * m) = x t := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases short : i < N + p
    · exact block i short
    have ht : N ≤ a + d * (i - p) := by
      have : i - p ≤ d * (i - p) := Nat.le_mul_of_pos_left _ hd
      omega
    have heq : a + d * i = a + d * (i - p) + p * d := by
      rw [Nat.mul_comm p d, Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    rw [heq, repeat_step _ ht]
    exact ih (i - p) (by omega) (by omega)

lemma common_sample {a b d e N : ℕ} (hd : 0 < d) (he : 0 < e) (h : d.Coprime e) :
    ∃ i j : ℕ, N ≤ i ∧ N ≤ j ∧ a + d * i = b + e * j := by
  obtain ⟨t, ha, hb⟩ := Nat.chineseRemainder h a b
  let L := a + d * N + (b + e * N)
  let T := t + d * e * L
  have large : L ≤ T := (Nat.le_mul_of_pos_left L (Nat.mul_pos hd he)).trans
    (Nat.le_add_left _ _)
  have ha' : a ≡ T [MOD d] := by
    unfold T Nat.ModEq
    rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
    exact ha.symm
  have hb' : b ≡ T [MOD e] := by
    unfold T Nat.ModEq
    rw [Nat.mul_comm d e, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    exact hb.symm
  unfold L at large
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' (by omega : a ≤ T)).mp ha'
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' (by omega : b ≤ T)).mp hb'
  refine ⟨i, j, ?_, ?_, by omega⟩
  · exact le_of_mul_le_mul_left (by omega : d * N ≤ d * i) hd
  · exact le_of_mul_le_mul_left (by omega : e * N ≤ e * j) he

theorem main : H1 → H2 → type_of% @Rule30.centerColumn_not_eventually_periodic := by
  rintro black white ⟨p, hp, N, per⟩
  obtain ⟨a, d, odd, ha⟩ := black (N + p) (by omega)
  obtain ⟨b, e, hb⟩ := white (N + p) (by omega)
  have hd : 0 < d := by obtain ⟨k, hk⟩ := odd; omega
  have he : 0 < (2 : ℕ) ^ e := by positivity
  obtain ⟨a', ba⟩ := clean_block centerColumn true a d (N + p) ha
  obtain ⟨b', bb⟩ := clean_block centerColumn false b (2 ^ e) (N + p) hb
  obtain ⟨i, j, hi, hj, h⟩ := common_sample (a := a') (b := b') (N := N)
    hd he ((Nat.coprime_two_right.mpr odd).pow_right e)
  have one := residue_tail centerColumn hp hd per ba i hi
  rw [h, residue_tail centerColumn hp he per bb j hj] at one
  contradiction

end OMA.R_Rule30_centerColumn_not_eventually_periodic_R3
