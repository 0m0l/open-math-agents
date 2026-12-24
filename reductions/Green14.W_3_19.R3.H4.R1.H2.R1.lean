import OMAReductions.R_Green14_W_3_19_R3_H4_R1

/-! Case split following @n1stal’s class 2 certificate in PR #175617. -/

namespace OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1

def H1 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = false →
    w 248 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H2 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = false →
    w 248 = false →
    w 212 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H3 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = false →
    w 248 = false →
    w 212 = false →
    w 224 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H4 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = false →
    w 248 = false →
    w 212 = false →
    w 224 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_19_R3_H4_R1.H2 := by
  intro h1 h2 h3 h4 w first last support red154 blue230
  cases h248 : w 248 with
  | true => exact h1 w first last support red154 blue230 h248
  | false =>
    cases h212 : w 212 with
    | true => exact h2 w first last support red154 blue230 h248 h212
    | false =>
      cases h224 : w 224 with
      | true => exact h3 w first last support red154 blue230 h248 h212 h224
      | false => exact h4 w first last support red154 blue230 h248 h212 h224

end OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1
