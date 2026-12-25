import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1

/-!
# Reduction of `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H2` (`i = 3, w = 2`)

Split oriented central word `w = 2` at index `i = 3` into four balanced subcases
by branching on `c 94`, `c 96`, and `c 98`.
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H2_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude `i = 3, w = 2` with `c 94 = true`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 3 2 → c 94 = true → Avoids c → False

/-- Exclude `i = 3, w = 2` with `c 94 = false, c 96 = true`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 3 2 → c 94 = false → c 96 = true → Avoids c → False

/-- Exclude `i = 3, w = 2` with `c 94 = false, c 96 = false, c 98 = true`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 3 2 → c 94 = false → c 96 = false → c 98 = true → Avoids c → False

/-- Exclude `i = 3, w = 2` with `c 94 = false, c 96 = false, c 98 = false`. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, Central c 3 2 → c 94 = false → c 96 = false → c 98 = false → Avoids c → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c hcent havoid _hwin
  cases h94 : c 94 with
  | true => exact h1 c hcent h94 havoid
  | false =>
    cases h96 : c 96 with
    | true => exact h2 c hcent h94 h96 havoid
    | false =>
      cases h98 : c 98 with
      | true => exact h3 c hcent h94 h96 h98 havoid
      | false => exact h4 c hcent h94 h96 h98 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H2_R1
