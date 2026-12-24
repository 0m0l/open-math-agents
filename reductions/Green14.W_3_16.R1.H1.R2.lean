import OMAReductions.R_Green14_W_3_16_R1
import Mathlib

/-!
A failed red extension gives a 238-point avoiding coloring with a red endpoint.
Extend its red set to a maximal one. If both endpoints are red, use reflection
to order their neighbors. The remaining cases retain the local red-count
bounds and the two directional asymmetry constraints around every red center.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R1_H1_R2

private abbrev Board := Fin 238 → Bool

private def color (c : Board) (x : Nat) : Bool := c (Fin.ofNat 238 x)

private def AvoidsRed (c : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 2 * d < n →
    ¬ ∀ t : Fin 3, c (a + t.val * d) = true

private def RedSafe (c : Board) : Prop := AvoidsRed (color c) 238

private def BlueSafe (c : Board) : Prop :=
  ∀ a d : Nat, 0 < d → a + 15 * d < 238 →
    ¬ ∀ t : Fin 16, color c (a + t.val * d) = false

private def Good (c : Board) : Prop := color c 237 = true ∧ RedSafe c ∧ BlueSafe c

private def turnRed (c : Board) (i : Fin 238) : Board := Function.update c i true

private def Maximal (c : Board) : Prop :=
  ∀ i : Fin 238, c i = false → ¬ RedSafe (turnRed c i)

private def redCount (g : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if g a then 1 else 0) + redCount g (a + 1) k

private def LocalCap (c : Board) : Prop :=
  (∀ a d : Nat, 0 < d → a + 22 * d < 238 →
    redCount (fun t => color c (a + t * d)) 0 23 ≤ 9) ∧
  (∀ a d : Nat, 0 < d → a + 7 * d < 238 →
    redCount (fun t => color c (a + t * d)) 0 8 ≤ 4) ∧
  redCount (color c) 0 238 ≤ 94

/-- A red center forces a mismatch in each direction on two adjacent arms. -/
private def Asymmetry (c : Board) : Prop :=
  ∀ x d : Nat, 0 < d → 16 * d ≤ x → x + 16 * d < 238 → color c x = true →
    (∃ t : Fin 16, color c (x - (t.val + 1) * d) = true ∧
      color c (x + (t.val + 1) * d) = false) ∧
    (∃ t : Fin 16, color c (x - (t.val + 1) * d) = false ∧
      color c (x + (t.val + 1) * d) = true)

/-- A red anchor rules out a blue 15-term overlap between two 16-term progressions. -/
private def Bridge (c : Board) : Prop :=
  ∀ a d : Nat, 0 < d → a + 16*d < 238 →
    ((16*d ≤ a ∧ color c (a - 16*d) = true) ∨
      (a + 32*d < 238 ∧ color c (a + 32*d) = true)) →
    ¬ ∀ t : Fin 15, color c (a + (t.val + 1)*d) = false

private def reds (c : Board) : Finset (Fin 238) := Finset.univ.filter fun i => c i = true

private theorem maximal_good {c : Board} (hc : Good c) :
    ∃ m : Board, Good m ∧ Maximal m := by
  classical
  let pool : Set Board := {b | Good b}
  have poolNonempty : pool.Nonempty := ⟨c, hc⟩
  obtain ⟨m, good, best⟩ := Set.exists_max_image pool (fun b => (reds b).card)
    pool.toFinite poolNonempty
  refine ⟨m, good, fun i hi hred => ?_⟩
  have added : ∀ j, m j = true → turnRed m i j = true := by
    intro j hj
    by_cases h : j = i <;> simp [turnRed, h, hj]
  have hg : Good (turnRed m i) := by
    refine ⟨added _ good.1, hred, ?_⟩
    intro a d hd he hmono
    apply good.2.2 a d hd he
    intro t
    cases h : color m (a + t.val * d)
    · rfl
    · have ht : color (turnRed m i) (a + t.val * d) = true := added _ h
      have hb := hmono t
      rw [ht] at hb
      cases hb
  have hcards : (reds m).card < (reds (turnRed m i)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro j hj
      simp only [reds, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact added j hj
    · intro h
      have him : i ∈ reds (turnRed m i) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [turnRed]⟩
      rw [← h] at him
      have hx := (Finset.mem_filter.mp him).2
      rw [hi] at hx
      cases hx
  exact (not_le_of_gt hcards) (best _ hg)

private def reflect (c : Board) : Board := fun i => c i.rev

private theorem value_fin (x : Nat) (hx : x < 238) : (Fin.ofNat 238 x).val = x :=
  Nat.mod_eq_of_lt hx

private theorem reflect_color (c : Board) (x : Nat) (hx : x < 238) :
    color (reflect c) x = color c (237 - x) := by
  unfold color reflect
  congr 1
  apply Fin.ext
  rw [Fin.val_rev, value_fin x hx, value_fin _ (by omega)]
  omega

private theorem reflect_red (c : Board) (h : RedSafe c) : RedSafe (reflect c) := by
  intro a d hd he hm
  apply h (237 - (a + 2*d)) d hd (by omega)
  intro t
  have ht : t.val ≤ 2 := by omega
  have hmul := Nat.mul_le_mul_right d ht
  have hrev := hm t.rev
  have heq : 237 - (a + t.rev.val * d) = 237 - (a + 2*d) + t.val*d := by
    rw [show t.rev.val = 2 - t.val by
      rw [Fin.val_rev]
      omega, Nat.sub_mul]
    omega
  rw [reflect_color _ _ (by
    have ht' : t.rev.val ≤ 2 := by have := t.rev.isLt; omega
    have := Nat.mul_le_mul_right d ht'
    omega), heq] at hrev
  exact hrev

private theorem reflect_blue (c : Board) (h : BlueSafe c) : BlueSafe (reflect c) := by
  intro a d hd he hm
  apply h (237 - (a + 15*d)) d hd (by omega)
  intro t
  have ht : t.val ≤ 15 := by omega
  have hmul := Nat.mul_le_mul_right d ht
  have hrev := hm t.rev
  have heq : 237 - (a + t.rev.val * d) = 237 - (a + 15*d) + t.val*d := by
    rw [show t.rev.val = 15 - t.val by
      rw [Fin.val_rev]
      omega, Nat.sub_mul]
    omega
  rw [reflect_color _ _ (by
    have ht' : t.rev.val ≤ 15 := by have := t.rev.isLt; omega
    have := Nat.mul_le_mul_right d ht'
    omega), heq] at hrev
  exact hrev

private theorem reflect_maximal (c : Board) (h : Maximal c) : Maximal (reflect c) := by
  intro i hi hred
  apply h i.rev hi
  have hr := reflect_red (turnRed (reflect c) i) hred
  have eq : reflect (turnRed (reflect c) i) = turnRed c i.rev := by
    funext j
    unfold reflect turnRed
    by_cases e : j = i.rev
    · subst j
      simp
    · have en : j.rev ≠ i := by
        intro eq
        apply e
        simpa using congrArg Fin.rev eq
      simp [e, en]
  rwa [eq] at hr

private def extend (r : Fin 237 → Bool) : Board :=
  fun i => if i.val < 237 then r (Fin.ofNat 237 i.val) else true

private theorem extend_color (r : Fin 237 → Bool) (x : Nat) (hx : x < 237) :
    color (extend r) x = r (Fin.ofNat 237 x) := by
  unfold color extend
  rw [value_fin x (by omega)]
  simp [hx]

private theorem extend_last (r : Fin 237 → Bool) : color (extend r) 237 = true := by
  rfl

/-- The two short interval bounds used on every arithmetic subsequence. -/
def H1 : Prop := ∀ c : Board, RedSafe c → LocalCap c

def H2 : Prop := ∀ c : Board, RedSafe c → BlueSafe c → Asymmetry c ∧ Bridge c

/-- With both endpoints red, reflection orders the two neighbors of the endpoints. -/
def H3 : Prop := ∀ c : Board, Good c → Maximal c → LocalCap c → Asymmetry c → Bridge c →
  color c 0 = true → (color c 1 = true → color c 236 = true) → False

/-- The first endpoint is blue. The orientation is fixed by the red endpoint. -/
def H4 : Prop := ∀ c : Board, Good c → Maximal c → LocalCap c → Asymmetry c → Bridge c →
  color c 0 = false → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1.H1 := by
  intro cap asym firstRed firstBlue r hred hblue
  classical
  by_contra blocked
  have red : RedSafe (extend r) := by
    intro a d hd ha hm
    by_cases he : a + 2*d < 237
    · apply hred ⟨a, by omega⟩ ⟨d, by omega⟩ hd he
      intro t
      change r (Fin.ofNat 237 (a + t.val * d)) = true
      have ht : t.val ≤ 2 := by omega
      have := Nat.mul_le_mul_right d ht
      rw [← extend_color r _ (by omega)]
      exact hm t
    · apply blocked
      refine ⟨⟨d, by omega⟩, hd, fun t => ?_⟩
      have ht : t.val < 2 := t.isLt
      have hmul := Nat.mul_lt_mul_of_pos_right ht hd
      have idx : 237 - (2 - t.val) * d = a + t.val*d := by
        rw [Nat.sub_mul]
        omega
      change r (Fin.ofNat 237 (237 - (2 - t.val) * d)) = true
      rw [idx, ← extend_color r _ (by omega)]
      exact hm ⟨t.val, by omega⟩
  have blue : BlueSafe (extend r) := by
    intro a d hd ha hm
    by_cases he : a + 15*d < 237
    · apply hblue ⟨a, by omega⟩ ⟨d, by omega⟩ hd he
      intro t
      change r (Fin.ofNat 237 (a + t.val*d)) = false
      have ht : t.val ≤ 15 := by omega
      have := Nat.mul_le_mul_right d ht
      rw [← extend_color r _ (by omega)]
      exact hm t
    · have last := hm (15 : Fin 16)
      change color (extend r) (a + 15*d) = false at last
      rw [show a + 15*d = 237 by omega, extend_last] at last
      cases last
  obtain ⟨c, good, maximal⟩ := maximal_good ⟨extend_last r, red, blue⟩
  obtain ⟨ac, bc⟩ := asym c good.2.1 good.2.2
  cases h0 : color c 0
  · exact firstBlue c good maximal (cap c good.2.1) ac bc h0
  · by_cases order : color c 1 = true → color c 236 = true
    · exact firstRed c good maximal (cap c good.2.1) ac bc h0 order
    · have rcGood : Good (reflect c) := by
        refine ⟨?_, reflect_red c good.2.1, reflect_blue c good.2.2⟩
        simpa [reflect_color] using h0
      obtain ⟨ar, br⟩ := asym _ rcGood.2.1 rcGood.2.2
      apply firstRed (reflect c) rcGood (reflect_maximal c maximal)
        (cap _ rcGood.2.1) ar br
      · simpa [reflect_color] using good.1
      · intro h
        exfalso
        apply order
        intro _
        simpa [reflect_color] using h

end OMA.R_Green14_W_3_16_R1_H1_R2
