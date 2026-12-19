import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H4_R1

/-! Split the red-at-144 certificate branch from @n1stal’s PR #175617. -/

namespace OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = false → w 194 = false → w 134 = false → w 214 = false →
    w 144 = true →
    w 182 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H2 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = false → w 194 = false → w 134 = false → w 214 = false →
    w 144 = true →
    w 182 = false →
    w 166 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H3 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = false → w 194 = false → w 134 = false → w 214 = false →
    w 144 = true →
    w 182 = false →
    w 166 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 w first last support blue154 blue194 blue134 blue214 red144
  cases h182 : w 182 with
  | true => exact h1 w first last support blue154 blue194 blue134 blue214 red144 h182
  | false =>
    cases h166 : w 166 with
    | true => exact h2 w first last support blue154 blue194 blue134 blue214 red144 h182 h166
    | false => exact h3 w first last support blue154 blue194 blue134 blue214 red144 h182 h166

end OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1
