import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1

/-!
Partition `i = 4, w = 3, c 128 = false` into four balanced sub-hypotheses along cells
`129, 130, 131, 132, 133`:
* `H1`: `c 129 = true ∨ (c 129 = false ∧ c 130 = true)`
* `H2`: `c 129 = false ∧ c 130 = false ∧ (c 131 = true ∨ (c 131 = false ∧ c 132 = true))`
* `H3`: `c 129..132 = false` and `c 133 = true`
* `H4`: `c 129..133 = false`
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude `i = 4, w = 3, c 128 = false` when `c 129 = true` or `c 129 = false ∧ c 130 = true`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 4 3 → c 128 = false →
    (c 129 = true ∨ (c 129 = false ∧ c 130 = true)) → Avoids c → False

/-- Exclude `i = 4, w = 3, c 128..130 = false` when `c 131 = true` or `c 131 = false ∧ c 132 = true`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 4 3 → c 128 = false → c 129 = false → c 130 = false →
    (c 131 = true ∨ (c 131 = false ∧ c 132 = true)) → Avoids c → False

/-- Exclude `i = 4, w = 3, c 128..132 = false` with `c 133 = true`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 4 3 → c 128 = false → c 129 = false → c 130 = false →
    c 131 = false → c 132 = false → c 133 = true → Avoids c → False

/-- Exclude `i = 4, w = 3, c 128..133 = false`. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, Central c 4 3 → c 128 = false → c 129 = false → c 130 = false →
    c 131 = false → c 132 = false → c 133 = false → Avoids c → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c hcent h128 havoid
  cases h129 : c 129 with
  | true => exact h1 c hcent h128 (Or.inl h129) havoid
  | false =>
    cases h130 : c 130 with
    | true => exact h1 c hcent h128 (Or.inr ⟨h129, h130⟩) havoid
    | false =>
      cases h131 : c 131 with
      | true => exact h2 c hcent h128 h129 h130 (Or.inl h131) havoid
      | false =>
        cases h132 : c 132 with
        | true => exact h2 c hcent h128 h129 h130 (Or.inr ⟨h131, h132⟩) havoid
        | false =>
          cases h133 : c 133 with
          | true => exact h3 c hcent h128 h129 h130 h131 h132 h133 havoid
          | false => exact h4 c hcent h128 h129 h130 h131 h132 h133 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
