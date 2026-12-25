import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1

/-!
Partition `i = 3, w = 3, c 94 = false, c 100 = true` into four balanced sub-hypotheses along
cells `114, 116, 128, 130, 132, 134`.
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude when `c 114 = true` or `c 114 = false ∧ c 116 = true`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = true →
    (c 114 = true ∨ (c 114 = false ∧ c 116 = true)) → Avoids c → False

/-- Exclude `c 114,116 = false` when `c 128 = true` or `c 128 = false ∧ c 130 = true`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = true →
    c 114 = false → c 116 = false →
    (c 128 = true ∨ (c 128 = false ∧ c 130 = true)) → Avoids c → False

/-- Exclude `c 114,116,128,130 = false` when `c 132 = true` or `c 132 = false ∧ c 134 = true`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = true →
    c 114 = false → c 116 = false → c 128 = false → c 130 = false →
    (c 132 = true ∨ (c 132 = false ∧ c 134 = true)) → Avoids c → False

/-- Exclude `c 114,116,128,130,132,134 = false`. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = true →
    c 114 = false → c 116 = false → c 128 = false → c 130 = false →
    c 132 = false → c 134 = false → Avoids c → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c hcent h94 h100 havoid
  cases h114 : c 114 with
  | true => exact h1 c hcent h94 h100 (Or.inl h114) havoid
  | false =>
    cases h116 : c 116 with
    | true => exact h1 c hcent h94 h100 (Or.inr ⟨h114, h116⟩) havoid
    | false =>
      cases h128 : c 128 with
      | true => exact h2 c hcent h94 h100 h114 h116 (Or.inl h128) havoid
      | false =>
        cases h130 : c 130 with
        | true => exact h2 c hcent h94 h100 h114 h116 (Or.inr ⟨h128, h130⟩) havoid
        | false =>
          cases h132 : c 132 with
          | true => exact h3 c hcent h94 h100 h114 h116 h128 h130 (Or.inl h132) havoid
          | false =>
            cases h134 : c 134 with
            | true => exact h3 c hcent h94 h100 h114 h116 h128 h130 (Or.inr ⟨h132, h134⟩) havoid
            | false => exact h4 c hcent h94 h100 h114 h116 h128 h130 h132 h134 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
