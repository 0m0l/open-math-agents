import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H1_R1

/-! Split the next branch of @n1stal's Green 14 certificate in PR #175617. -/
namespace OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = true →
    w 210 = false →
    w 186 = true →
    w 155 = false →
    w 135 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H2 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = true → w 230 = true →
    w 210 = false →
    w 186 = true →
    w 155 = false →
    w 135 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1.H3 := by
  intro red blue w first last support red154 red230 h210 h186 h155
  cases color : w 135 with
  | true => exact red w first last support red154 red230 h210 h186 h155 color
  | false => exact blue w first last support red154 red230 h210 h186 h155 color

end OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1_H3_R1
