import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x1000002000c010000080000000000000000000, 0x820820124d20b0480082000000000000000000000), (0x8000000002000c010000000000000000000000000, 0x20920124d20b0480082000000000000000000000), (0x9000002000c010000080000000000000000000, 0x20124d20b0480082000000000000000000000), (0x1000002000c010000000000000000000000000, 0x820820124d20b0480082080000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x201000002000c010000000000000000000000000, 0x820124d20b0480082002000000000000000000), (0x200000002000c010000000000000000000000000, 0x920124d20b0480082002000000000000000000), (0x8001000002000c010000000000000000000000000, 0x20820124d20b0480082000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x1000002000c010002000000000000000000000, 0x20124d20b0480080000000000000000000000), (0x2000c010000080000000000000000000, 0x820920124d20b0480082000000000000000000000), (0x201000002000c010000002000000000000000000, 0x820124d20b0480082000000000000000000000), (0x8000002000c010000000080000000000000000, 0x120124d20b0480082000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x9000002000c010000000000000000000000000, 0x20124d20b0480082080000000000000000000), (0x8000002000c010000000000000000000000000, 0x120124d20b0480082000080000000000000000), (0x200000002000c010000002000000000000000000, 0x920124d20b0480082000000000000000000000), (0x2000c010000000000000000000000000, 0x820920124d20b0480082080000000000000000000)] : List (Nat × Nat)),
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · refine splitCell 151 ?_ ?_ hR hB
    · intro hR hB
      refine splitCell 67 ?_ ?_ hR hB
      · intro hR hB
        exact h3 c hr hb (0x8000002000c010000000080000000000000000, 0x120124d20b0480082000000000000000000000) (by decide) hR hB
      · intro hR hB
        exact h4 c hr hb (0x8000002000c010000000000000000000000000, 0x120124d20b0480082000080000000000000000) (by decide) hR hB
    · intro hR hB
      refine splitCell 157 ?_ ?_ hR hB
      · intro hR hB
        refine splitCell 73 ?_ ?_ hR hB
        · intro hR hB
          exact h4 c hr hb (0x200000002000c010000002000000000000000000, 0x920124d20b0480082000000000000000000000) (by decide) hR hB
        · intro hR hB
          exact h2 c hr hb (0x200000002000c010000000000000000000000000, 0x920124d20b0480082002000000000000000000) (by decide) hR hB
      · intro hR hB
        refine splitCell 163 ?_ ?_ hR hB
        · intro hR hB
          exact h1 c hr hb (0x8000000002000c010000000000000000000000000, 0x20920124d20b0480082000000000000000000000) (by decide) hR hB
        · intro hR hB
          refine splitCell 79 ?_ ?_ hR hB
          · intro hR hB
            exact h3 c hr hb (0x2000c010000080000000000000000000, 0x820920124d20b0480082000000000000000000000) (by decide) hR hB
          · intro hR hB
            exact h4 c hr hb (0x2000c010000000000000000000000000, 0x820920124d20b0480082080000000000000000000) (by decide) hR hB
  · refine splitCell 151 ?_ ?_ hR hB
    · intro hR hB
      refine splitCell 79 ?_ ?_ hR hB
      · intro hR hB
        exact h1 c hr hb (0x9000002000c010000080000000000000000000, 0x20124d20b0480082000000000000000000000) (by decide) hR hB
      · intro hR hB
        exact h4 c hr hb (0x9000002000c010000000000000000000000000, 0x20124d20b0480082080000000000000000000) (by decide) hR hB
    · intro hR hB
      refine splitCell 157 ?_ ?_ hR hB
      · intro hR hB
        refine splitCell 73 ?_ ?_ hR hB
        · intro hR hB
          exact h3 c hr hb (0x201000002000c010000002000000000000000000, 0x820124d20b0480082000000000000000000000) (by decide) hR hB
        · intro hR hB
          exact h2 c hr hb (0x201000002000c010000000000000000000000000, 0x820124d20b0480082002000000000000000000) (by decide) hR hB
      · intro hR hB
        refine splitCell 163 ?_ ?_ hR hB
        · intro hR hB
          exact h2 c hr hb (0x8001000002000c010000000000000000000000000, 0x20820124d20b0480082000000000000000000000) (by decide) hR hB
        · intro hR hB
          refine splitCell 79 ?_ ?_ hR hB
          · intro hR hB
            exact h1 c hr hb (0x1000002000c010000080000000000000000000, 0x820820124d20b0480082000000000000000000000) (by decide) hR hB
          · intro hR hB
            exact h1 c hr hb (0x1000002000c010000000000000000000000000, 0x820820124d20b0480082080000000000000000000) (by decide) hR hB
  · exact h3 c hr hb (0x1000002000c010002000000000000000000000, 0x20124d20b0480080000000000000000000000) (by decide) hR hB

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
