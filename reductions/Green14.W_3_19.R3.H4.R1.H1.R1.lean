import OMAReductions.R_Green14_W_3_19_R3_H4_R1

/-! Case split following @n1stal’s class 1 certificate in PR #175617. -/

namespace OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1

def H1 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = true →
    w 210 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H2 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = true →
    w 210 = false →
    w 186 = true →
    w 155 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H3 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = true →
    w 210 = false →
    w 186 = true →
    w 155 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H4 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = true →
    w 210 = false →
    w 186 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_19_R3_H4_R1.H1 := by
  intro h1 h2 h3 h4 w first last support red154 red230
  cases h210 : w 210 with
  | true => exact h1 w first last support red154 red230 h210
  | false =>
    cases h186 : w 186 with
    | true =>
      cases h155 : w 155 with
      | true => exact h2 w first last support red154 red230 h210 h186 h155
      | false => exact h3 w first last support red154 red230 h210 h186 h155
    | false => exact h4 w first last support red154 red230 h210 h186

end OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1
