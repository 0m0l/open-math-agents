import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1

/-!
Partition `i = 3, w = 3, c 94 = false` into four balanced sub-hypotheses along cells
`100, 103, 106, 115`:
* `H1`: `c 100 = true`
* `H2`: `c 100 = false ∧ c 103 = true`
* `H3`: `c 100 = false ∧ c 103 = false ∧ (c 106 = true ∨ (c 106 = false ∧ c 115 = true))`
* `H4`: `c 100 = false ∧ c 103 = false ∧ c 106 = false ∧ c 115 = false`
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude `i = 3, w = 3, c 94 = false, c 100 = true`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = true → Avoids c → False

/-- Exclude `i = 3, w = 3, c 94 = false, c 100 = false, c 103 = true`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = false → c 103 = true →
    Avoids c → False

/-- Exclude `i = 3, w = 3, c 94,100,103 = false` when `c 106 = true` or `c 106 = false ∧ c 115 = true`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = false → c 103 = false →
    (c 106 = true ∨ (c 106 = false ∧ c 115 = true)) → Avoids c → False

/-- Exclude `i = 3, w = 3, c 94,100,103,106,115 = false`. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = false → c 103 = false →
    c 106 = false → c 115 = false → Avoids c → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 c hcent h94 havoid _hwin
  cases h100 : c 100 with
  | true => exact h1 c hcent h94 h100 havoid
  | false =>
    cases h103 : c 103 with
    | true => exact h2 c hcent h94 h100 h103 havoid
    | false =>
      cases h106 : c 106 with
      | true => exact h3 c hcent h94 h100 h103 (Or.inl h106) havoid
      | false =>
        cases h115 : c 115 with
        | true => exact h3 c hcent h94 h100 h103 (Or.inr ⟨h106, h115⟩) havoid
        | false => exact h4 c hcent h94 h100 h103 h106 h115 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1
