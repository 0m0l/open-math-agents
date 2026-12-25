import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x48034000000000000000000000000000, 0x10000b40ca108020000000000000000000000), (0x80000048034008000000000000000000000000, 0xb40c8000000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x48034008000000000000000000000000, 0x20800000b40c8000000000000000000000000000), (0x48034100080000000000000000000000, 0xb40ca008000000000000000000000000), (0x48034000020000000000000000000000, 0xb40ca108000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact h1 c hr hb (0x48034000000000000000000000000000, 0x10000b40ca108020000000000000000000000) (by simp) hR hB
  · exact h2 c hr hb (0x48034008000000000000000000000000, 0x20800000b40c8000000000000000000000000000) (by simp) hR hB
  · exact h2 c hr hb (0x48034100080000000000000000000000, 0xb40ca008000000000000000000000000) (by simp) hR hB
  · exact h1 c hr hb (0x80000048034008000000000000000000000000, 0xb40c8000000000000000000000000000) (by simp) hR hB
  · exact h2 c hr hb (0x48034000020000000000000000000000, 0xb40ca108000000000000000000000000) (by simp) hR hB

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1
