import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x204002000c010000000000000000000000000, 0x174d20b0484080000000000000000000000), (0x1000302000c010000000000000000000000000, 0x44d20b0488102000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x200002000c010000000000000000000000000, 0x574d20b0480000000000000000000000000), (0x200402000c010000000000000000000000000, 0x134d20b0480000000000000000000000000), (0x302000c010002000000000000000000000, 0x44d20b0488000000000000000000000000), (0x302000c010100000000000000000000000, 0x44d20b0488002000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x2000c010080000000000000000000000, 0x20120124d20b0480400000000000000000000000), (0x302000c018000000000000000000000000, 0x44d20b0480000000000000000000000000), (0x204002000c010080000000000000000000000, 0x174d20b0480000000000000000000000000), (0x2000c010480000000000000000000000, 0x20120124d20b0480000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x302000c010000000000000000000000000, 0x100044d20b0488102000000000000000000000), (0x1002080c010000000000000000000000000, 0x24d20b0480080000000000000000000000), (0x200000002000c010080000000000000000000000, 0x120124d20b0480000000000000000000000000), (0x204002000c014000000000000000000000000, 0x174d20b0480080000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

private theorem splitCell {c : Nat → Bool} {r b : Nat} (p : Nat)
    (hy : (∀ x < 238, (r ||| (1 <<< p)).testBit x = true → c x = true) →
      (∀ x < 238, b.testBit x = true → c x = false) → False)
    (hn : (∀ x < 238, r.testBit x = true → c x = true) →
      (∀ x < 238, (b ||| (1 <<< p)).testBit x = true → c x = false) → False)
    (hr : ∀ x < 238, r.testBit x = true → c x = true)
    (hb : ∀ x < 238, b.testBit x = true → c x = false) : False := by
  have single {x : Nat} (h : (1 <<< p).testBit x = true) : x = p := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
    exact (of_decide_eq_true h).symm
  cases hp : c p
  · refine hn hr (fun x hx h => ?_)
    rcases Bool.or_eq_true_iff.mp (by simpa only [Nat.testBit_or] using h) with h | h
    · exact hb x hx h
    · rwa [single h]
  · refine hy (fun x hx h => ?_) hb
    rcases Bool.or_eq_true_iff.mp (by simpa only [Nat.testBit_or] using h) with h | h
    · exact hr x hx h
    · rwa [single h]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · refine splitCell 134 ?_ ?_ hR hB
    · intro hR hB
      exact h2 c hr hb (0x200402000c010000000000000000000000000, 0x134d20b0480000000000000000000000000) (by decide) hR hB
    · intro hR hB
      refine splitCell 138 ?_ ?_ hR hB
      · intro hR hB
        refine splitCell 91 ?_ ?_ hR hB
        · intro hR hB
          exact h3 c hr hb (0x204002000c010080000000000000000000000, 0x174d20b0480000000000000000000000000) (by decide) hR hB
        · intro hR hB
          refine splitCell 98 ?_ ?_ hR hB
          · intro hR hB
            exact h4 c hr hb (0x204002000c014000000000000000000000000, 0x174d20b0480080000000000000000000000) (by decide) hR hB
          · intro hR hB
            exact h1 c hr hb (0x204002000c010000000000000000000000000, 0x174d20b0484080000000000000000000000) (by decide) hR hB
      · intro hR hB
        exact h2 c hr hb (0x200002000c010000000000000000000000000, 0x574d20b0480000000000000000000000000) (by decide) hR hB
  · refine splitCell 99 ?_ ?_ hR hB
    · intro hR hB
      exact h3 c hr hb (0x302000c018000000000000000000000000, 0x44d20b0480000000000000000000000000) (by decide) hR hB
    · intro hR hB
      refine splitCell 85 ?_ ?_ hR hB
      · intro hR hB
        exact h2 c hr hb (0x302000c010002000000000000000000000, 0x44d20b0488000000000000000000000000) (by decide) hR hB
      · intro hR hB
        refine splitCell 92 ?_ ?_ hR hB
        · intro hR hB
          exact h2 c hr hb (0x302000c010100000000000000000000000, 0x44d20b0488002000000000000000000000) (by decide) hR hB
        · intro hR hB
          refine splitCell 148 ?_ ?_ hR hB
          · intro hR hB
            exact h1 c hr hb (0x1000302000c010000000000000000000000000, 0x44d20b0488102000000000000000000000) (by decide) hR hB
          · intro hR hB
            exact h4 c hr hb (0x302000c010000000000000000000000000, 0x100044d20b0488102000000000000000000000) (by decide) hR hB
  · refine splitCell 157 ?_ ?_ hR hB
    · intro hR hB
      exact h4 c hr hb (0x200000002000c010080000000000000000000000, 0x120124d20b0480000000000000000000000000) (by decide) hR hB
    · intro hR hB
      refine splitCell 94 ?_ ?_ hR hB
      · intro hR hB
        exact h3 c hr hb (0x2000c010480000000000000000000000, 0x20120124d20b0480000000000000000000000000) (by decide) hR hB
      · intro hR hB
        exact h3 c hr hb (0x2000c010080000000000000000000000, 0x20120124d20b0480400000000000000000000000) (by decide) hR hB
  · exact h4 c hr hb (0x1002080c010000000000000000000000000, 0x24d20b0480080000000000000000000000) (by decide) hR hB

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
