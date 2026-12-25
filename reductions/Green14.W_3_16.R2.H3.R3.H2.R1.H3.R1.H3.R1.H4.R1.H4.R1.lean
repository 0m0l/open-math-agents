import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1

/-!
Partition `i = 4, w = 2, c 70 = false` into four balanced sub-hypotheses along cells
`74, 78, 82, 86`:
* `H1`: `c 74 = true`
* `H2`: `c 74 = false ∧ (c 78 = true ∨ (c 78 = false ∧ c 82 = true))`
* `H3`: `c 74 = false ∧ c 78 = false ∧ c 82 = false ∧ c 86 = true`
* `H4`: `c 74 = false ∧ c 78 = false ∧ c 82 = false ∧ c 86 = false`
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude `i = 4, w = 2, c 70 = false` with `c 74 = true`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 4 2 → c 70 = false → c 74 = true → Avoids c → False

/-- Exclude `i = 4, w = 2, c 70 = false, c 74 = false` when `c 78 = true` or `c 78 = false ∧ c 82 = true`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 4 2 → c 70 = false → c 74 = false →
    (c 78 = true ∨ (c 78 = false ∧ c 82 = true)) → Avoids c → False

/-- Exclude `i = 4, w = 2, c 70 = c 74 = c 78 = c 82 = false` with `c 86 = true`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 4 2 → c 70 = false → c 74 = false → c 78 = false →
    c 82 = false → c 86 = true → Avoids c → False

/-- Exclude `i = 4, w = 2, c 70 = c 74 = c 78 = c 82 = c 86 = false`. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, Central c 4 2 → c 70 = false → c 74 = false → c 78 = false →
    c 82 = false → c 86 = false → Avoids c → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 c hcent h70 havoid
  cases h74 : c 74 with
  | true => exact h1 c hcent h70 h74 havoid
  | false =>
    cases h78 : c 78 with
    | true => exact h2 c hcent h70 h74 (Or.inl h78) havoid
    | false =>
      cases h82 : c 82 with
      | true => exact h2 c hcent h70 h74 (Or.inr ⟨h78, h82⟩) havoid
      | false =>
        cases h86 : c 86 with
        | true => exact h3 c hcent h70 h74 h78 h82 h86 havoid
        | false => exact h4 c hcent h70 h74 h78 h82 h86 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
