import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1

/-!
Split `i = 4, w = 2, c 70 = true` into two balanced sub-hypotheses along cells `74, 78, 82`
(`~34.1k` and `~42.6k` leaves, both `≤ 215 KiB`):
* `H1`: `c 74 = true ∨ (c 74 = false ∧ c 78 = true) ∨ (c 74 = false ∧ c 78 = false ∧ c 82 = true)`
* `H2`: `c 74 = false ∧ c 78 = false ∧ c 82 = false`
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude `i = 4, w = 2, c 70 = true` when at least one of `{74, 78, 82}` is red. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 4 2 → c 70 = true →
    (c 74 = true ∨ (c 74 = false ∧ c 78 = true) ∨
      (c 74 = false ∧ c 78 = false ∧ c 82 = true)) → Avoids c → False

/-- Exclude `i = 4, w = 2, c 70 = true` with `c 74 = c 78 = c 82 = false`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 4 2 → c 70 = true →
    c 74 = false → c 78 = false → c 82 = false → Avoids c → False

theorem main : H1 → H2 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 c hcent h70 havoid
  cases h74 : c 74 with
  | true => exact h1 c hcent h70 (Or.inl h74) havoid
  | false =>
    cases h78 : c 78 with
    | true => exact h1 c hcent h70 (Or.inr (Or.inl ⟨h74, h78⟩)) havoid
    | false =>
      cases h82 : c 82 with
      | true => exact h1 c hcent h70 (Or.inr (Or.inr ⟨h74, h78, h82⟩)) havoid
      | false => exact h2 c hcent h70 h74 h78 h82 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
