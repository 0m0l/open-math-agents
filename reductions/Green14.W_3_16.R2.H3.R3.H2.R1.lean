import OMAReductions.R_Green14_W_3_16_R2_H3_R3
import Mathlib

/-!
Split the first blue agreement by its preceding color word.
Check short unit propagation traces separately from the remaining cases.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1

/-- Preceding left-hand colors, with the first color in the least significant bit. -/
private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110+i) = false ∧ c (127-i) = false ∧
  (∀ j < i, c (110+j) ≠ c (127-j)) ∧
  (∀ j < i, c (110+j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b

private def Windows (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (n o : Nat), n = 233 ∨ n = 238 → o+n ≤ 238 →
    ∃ a d : Fin 238, 0 < d.val ∧ 2*a.val+(if b then 2 else 15)*d.val < n ∧
      ∀ t ≤ (if b then 2 else 15),
        c (o+(a.val+t*d.val)) = b ∨ c (o+(n-1-(a.val+t*d.val))) = b

/-- Words that survive unit propagation with the monochromatic progression clauses. -/
private def survivors : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2, 3]
  | 3 => [1, 2, 3, 4, 5, 6]
  | 4 => [2, 3, 4, 5, 6, 9, 10, 11, 12, 13]
  | 5 => [4, 5, 6, 9, 11, 12, 13, 18, 19, 20, 22, 25, 26, 27]
  | 6 => [9, 11, 12, 13, 18, 19, 22, 25, 26, 27, 36, 37, 38, 41, 44, 45, 50, 51, 52, 54]
  | 7 => [19, 25, 26, 27, 37, 45, 51, 76, 82, 90, 100, 101, 102, 108]
  | _ => []

/-- Exclude the words eliminated by unit propagation. -/
def H1 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 8) (w : Nat), w < 2^i.val →
    w ∉ survivors i.val → Central c i.val w → Avoids c → False

/-- Exclude the remaining words at indices zero through two. -/
def H2 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 8) (w : Nat), i.val < 3 →
    w ∈ survivors i.val → Central c i.val w → Avoids c → Windows c → False

/-- Exclude the remaining words at indices three through five. -/
def H3 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 8) (w : Nat), 3 ≤ i.val → i.val < 6 →
    w ∈ survivors i.val → Central c i.val w → Avoids c → Windows c → False

/-- Exclude the remaining words at indices six and seven using avoidance alone. -/
def H4 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 8) (w : Nat), 6 ≤ i.val →
    w ∈ survivors i.val → Central c i.val w → Avoids c → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3.H2 := by
  intro h1 h2 h3 h4 c i hl hr earlier avoid windows
  let bs := List.ofFn (fun j : Fin i.val => c (110+j.val))
  let packed := BitVec.ofBoolListLE bs
  let w := packed.toNat
  have hSize : bs.length = i.val := List.length_ofFn
  have hw : w < 2^i.val := by
    rw [← hSize]
    exact packed.isLt
  have bits (j : Nat) (hj : j < i.val) : c (110+j) = w.testBit j := by
    have hj' : j < bs.length := hSize.symm ▸ hj
    simp [w, packed, bs, BitVec.testBit_toNat, List.getElem?_eq_getElem (l := bs) hj']
  have central : Central c i.val w := ⟨hl, hr, earlier, bits⟩
  by_cases hm : w ∈ survivors i.val
  · by_cases he : i.val < 3
    · exact h2 c i w he hm central avoid windows
    · by_cases hm' : i.val < 6
      · exact h3 c i w (by omega) hm' hm central avoid windows
      · exact h4 c i w (by omega) hm central avoid
  · exact h1 c i w hw hm central avoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1
