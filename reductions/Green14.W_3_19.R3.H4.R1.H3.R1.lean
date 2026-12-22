import OMAReductions.R_Green14_W_3_19_R3_H4_R1

/-! Split on site 210, the first branching site in @n1stal's certificate in PR #175617. -/
namespace OMA.R_Green14_W_3_19_R3_H4_R1_H3_R1

def H1 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 134 = true → w 154 = false → w 194 = false →
    w 210 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H2 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 134 = true → w 154 = false → w 194 = false →
    w 210 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_19_R3_H4_R1.H3 := by
  intro red blue w h0 h348 hr h134 h154 h194
  cases h210 : w 210
  · exact blue w h0 h348 hr h134 h154 h194 h210
  · exact red w h0 h348 hr h134 h154 h194 h210

end OMA.R_Green14_W_3_19_R3_H4_R1_H3_R1
