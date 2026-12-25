import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1

/-!
Partition `i = 3, w = 3, c 94 = true` into four balanced sub-hypotheses along cells
`100, 103, 106, 115, 121, 130, 133`:
* `H1`: `c 100 = true ∨ (c 100 = false ∧ c 103 = true) ∨ (c 100 = false ∧ c 103 = false ∧ c 106 = true)`
* `H2`: `c 100,103,106 = false` and `(c 115 = true ∨ (c 115 = false ∧ c 121 = true) ∨ (c 115 = false ∧ c 121 = false ∧ c 130 = true))`
* `H3`: `c 100,103,106,115,121,130 = false` and `c 133 = true`
* `H4`: `c 100,103,106,115,121,130,133 = false`
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude `i = 3, w = 3, c 94 = true` when first red among `{100, 103, 106}` occurs. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = true →
    (c 100 = true ∨ (c 100 = false ∧ c 103 = true) ∨
      (c 100 = false ∧ c 103 = false ∧ c 106 = true)) → Avoids c → False

/-- Exclude `i = 3, w = 3, c 94 = true, c 100,103,106 = false` when first red among `{115, 121, 130}` occurs. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = true →
    c 100 = false → c 103 = false → c 106 = false →
    (c 115 = true ∨ (c 115 = false ∧ c 121 = true) ∨
      (c 115 = false ∧ c 121 = false ∧ c 130 = true)) → Avoids c → False

/-- Exclude `i = 3, w = 3, c 94 = true, c 100,103,106,115,121,130 = false, c 133 = true`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = true →
    c 100 = false → c 103 = false → c 106 = false →
    c 115 = false → c 121 = false → c 130 = false → c 133 = true → Avoids c → False

/-- Exclude `i = 3, w = 3, c 94 = true, c 100,103,106,115,121,130,133 = false`. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = true →
    c 100 = false → c 103 = false → c 106 = false →
    c 115 = false → c 121 = false → c 130 = false → c 133 = false → Avoids c → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 c hcent h94 havoid _hwin
  cases h100 : c 100 with
  | true => exact h1 c hcent h94 (Or.inl h100) havoid
  | false =>
    cases h103 : c 103 with
    | true => exact h1 c hcent h94 (Or.inr (Or.inl ⟨h100, h103⟩)) havoid
    | false =>
      cases h106 : c 106 with
      | true => exact h1 c hcent h94 (Or.inr (Or.inr ⟨h100, h103, h106⟩)) havoid
      | false =>
        cases h115 : c 115 with
        | true => exact h2 c hcent h94 h100 h103 h106 (Or.inl h115) havoid
        | false =>
          cases h121 : c 121 with
          | true => exact h2 c hcent h94 h100 h103 h106 (Or.inr (Or.inl ⟨h115, h121⟩)) havoid
          | false =>
            cases h130 : c 130 with
            | true => exact h2 c hcent h94 h100 h103 h106 (Or.inr (Or.inr ⟨h115, h121, h130⟩)) havoid
            | false =>
              cases h133 : c 133 with
              | true => exact h3 c hcent h94 h100 h103 h106 h115 h121 h130 h133 havoid
              | false => exact h4 c hcent h94 h100 h103 h106 h115 h121 h130 h133 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1
