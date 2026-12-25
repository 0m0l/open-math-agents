import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1

/-!
# Reduction of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1` (`i = 3, w = 1`)

Split oriented central word `w = 1` at index `i = 3` into four balanced subcases
by branching on `c 94`, `c 82`, `c 85`, `c 52`, and `c 58`.
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude `i = 3, w = 1` with `c 94 = true ∨ (c 94 = false ∧ c 82 = true)`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 3 1 →
    (c 94 = true ∨ (c 94 = false ∧ c 82 = true)) → Avoids c → False

/-- Exclude `i = 3, w = 1` with `c 94, 82 = false, c 85 = true` and `c 52 = true ∨ (c 52 = false ∧ c 58 = true)`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 3 1 → c 94 = false → c 82 = false → c 85 = true →
    (c 52 = true ∨ (c 52 = false ∧ c 58 = true)) → Avoids c → False

/-- Exclude `i = 3, w = 1` with `c 94, 82, 52, 58 = false, c 85 = true`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 3 1 → c 94 = false → c 82 = false → c 85 = true →
    c 52 = false → c 58 = false → Avoids c → False

/-- Exclude `i = 3, w = 1` with `c 94, 82, 85 = false`. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, Central c 3 1 → c 94 = false → c 82 = false → c 85 = false →
    Avoids c → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c hcent havoid _hwin
  cases h94 : c 94 with
  | true => exact h1 c hcent (Or.inl h94) havoid
  | false =>
    cases h82 : c 82 with
    | true => exact h1 c hcent (Or.inr ⟨h94, h82⟩) havoid
    | false =>
      cases h85 : c 85 with
      | true =>
        cases h52 : c 52 with
        | true => exact h2 c hcent h94 h82 h85 (Or.inl h52) havoid
        | false =>
          cases h58 : c 58 with
          | true => exact h2 c hcent h94 h82 h85 (Or.inr ⟨h52, h58⟩) havoid
          | false => exact h3 c hcent h94 h82 h85 h52 h58 havoid
      | false => exact h4 c hcent h94 h82 h85 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1
