import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1

/-!
Partition `i = 3, w = 3, c 94 = false, c 100 = false, c 103 = true` into four balanced
sub-hypotheses along cells `116, 120, 122, 128, 130, 132`.
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude when `c 116 = true` or `c 116 = false ∧ c 120 = true`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = false → c 103 = true →
    (c 116 = true ∨ (c 116 = false ∧ c 120 = true)) → Avoids c → False

/-- Exclude `c 116,120 = false` when `c 122 = true` or `c 122 = false ∧ c 128 = true`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = false → c 103 = true →
    c 116 = false → c 120 = false →
    (c 122 = true ∨ (c 122 = false ∧ c 128 = true)) → Avoids c → False

/-- Exclude `c 116,120,122,128 = false` when `c 130 = true` or `c 130 = false ∧ c 132 = true`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = false → c 103 = true →
    c 116 = false → c 120 = false → c 122 = false → c 128 = false →
    (c 130 = true ∨ (c 130 = false ∧ c 132 = true)) → Avoids c → False

/-- Exclude `c 116,120,122,128,130,132 = false`. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = false → c 103 = true →
    c 116 = false → c 120 = false → c 122 = false → c 128 = false →
    c 130 = false → c 132 = false → Avoids c → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c hcent h94 h100 h103 havoid
  cases h116 : c 116 with
  | true => exact h1 c hcent h94 h100 h103 (Or.inl h116) havoid
  | false =>
    cases h120 : c 120 with
    | true => exact h1 c hcent h94 h100 h103 (Or.inr ⟨h116, h120⟩) havoid
    | false =>
      cases h122 : c 122 with
      | true => exact h2 c hcent h94 h100 h103 h116 h120 (Or.inl h122) havoid
      | false =>
        cases h128 : c 128 with
        | true => exact h2 c hcent h94 h100 h103 h116 h120 (Or.inr ⟨h122, h128⟩) havoid
        | false =>
          cases h130 : c 130 with
          | true => exact h3 c hcent h94 h100 h103 h116 h120 h122 h128 (Or.inl h130) havoid
          | false =>
            cases h132 : c 132 with
            | true => exact h3 c hcent h94 h100 h103 h116 h120 h122 h128 (Or.inr ⟨h130, h132⟩) havoid
            | false => exact h4 c hcent h94 h100 h103 h116 h120 h122 h128 h130 h132 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
