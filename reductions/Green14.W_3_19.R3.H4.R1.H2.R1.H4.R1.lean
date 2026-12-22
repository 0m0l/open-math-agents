import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H2_R1

/-! Split the next branch of @n1stal's Green 14 certificate in PR #175617. -/
namespace OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = false →
    w 248 = false →
    w 212 = false →
    w 224 = false →
    w 242 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H2 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = false →
    w 248 = false →
    w 212 = false →
    w 224 = false →
    w 242 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1.H4 := by
  intro red blue w first last support red154 blue230 h248 h212 h224
  cases color : w 242 with
  | true => exact red w first last support red154 blue230 h248 h212 h224 color
  | false => exact blue w first last support red154 blue230 h248 h212 h224 color

end OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1_H4_R1
