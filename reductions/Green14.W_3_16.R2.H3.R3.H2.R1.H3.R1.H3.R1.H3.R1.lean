import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1

/-!
Split `i = 4, w = 5` into two balanced sub-hypotheses along cells `97` and `99`
(`~29.5k` and `~38.7k` leaves, both `≤ 200 KiB`):
* `H1`: `c 97 = true ∨ (c 97 = false ∧ c 99 = true)`
* `H2`: `c 97 = false ∧ c 99 = false`
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude `i = 4, w = 5` when `c 97 = true` or `c 97 = false ∧ c 99 = true`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 4 5 →
    (c 97 = true ∨ (c 97 = false ∧ c 99 = true)) → Avoids c → False

/-- Exclude `i = 4, w = 5` when `c 97 = false` and `c 99 = false`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 4 5 → c 97 = false → c 99 = false → Avoids c → False

theorem main : H1 → H2 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 c hcent havoid
  cases h97 : c 97 with
  | true => exact h1 c hcent (Or.inl h97) havoid
  | false =>
    cases h99 : c 99 with
    | true => exact h1 c hcent (Or.inr ⟨h97, h99⟩) havoid
    | false => exact h2 c hcent h97 h99 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1
