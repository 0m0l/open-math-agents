import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x202000c010000000000000000000000000, 0x54d20b0480000000000000000000000000), (0x2000c010002000000000000000000000, 0x120124d20b0480080000000000000000000000), (0x1002000c010080000000000000000000000, 0x24d20b0480000000000000000000000000), (0x602000c010000000000000000000000000, 0x4d20b0480000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x1002000c010000000000000000000000000, 0x24d28b0480080000000000000000000000), (0x200102000c010000000000000000000000000, 0x124d20b0480000000000000000000000000), (0x1000002000c010080000000000000000000000, 0x20124d20b0480000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x200002000c010000000000000000000000000, 0x134d20b0480000000000000000000000000), (0x302000c010000000000000000000000000, 0x44d20b0480000000000000000000000000), (0x2000c010080000000000000000000000, 0x120124d20b0480000000000000000000000000), (0x1002080c010000000000000000000000000, 0x24d20b0480080000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x2000c010000000000000000000000000, 0x120124d20b0480082000000000000000000000), (0x1000002000c010000000000000000000000000, 0x20124d20b0480082000000000000000000000), (0x1000002000c010002000000000000000000000, 0x20124d20b0480080000000000000000000000)] : List (Nat × Nat)),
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 c hr hb s hm fr fb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst s
  have c2 := h1 c hr hb (0x202000c010000000000000000000000000, 0x54d20b0480000000000000000000000000) (by decide)
  have c12 := h1 c hr hb (0x2000c010002000000000000000000000, 0x120124d20b0480080000000000000000000000) (by decide)
  have c3 := h1 c hr hb (0x1002000c010080000000000000000000000, 0x24d20b0480000000000000000000000000) (by decide)
  have c0 := h1 c hr hb (0x602000c010000000000000000000000000, 0x4d20b0480000000000000000000000000) (by decide)
  have c5 := h2 c hr hb (0x1002000c010000000000000000000000000, 0x24d28b0480080000000000000000000000) (by decide)
  have c6 := h2 c hr hb (0x200102000c010000000000000000000000000, 0x124d20b0480000000000000000000000000) (by decide)
  have c8 := h2 c hr hb (0x1000002000c010080000000000000000000000, 0x20124d20b0480000000000000000000000000) (by decide)
  have c7 := h3 c hr hb (0x200002000c010000000000000000000000000, 0x134d20b0480000000000000000000000000) (by decide)
  have c1 := h3 c hr hb (0x302000c010000000000000000000000000, 0x44d20b0480000000000000000000000000) (by decide)
  have c11 := h3 c hr hb (0x2000c010080000000000000000000000, 0x120124d20b0480000000000000000000000000) (by decide)
  have c4 := h3 c hr hb (0x1002080c010000000000000000000000000, 0x24d20b0480080000000000000000000000) (by decide)
  have c13 := h4 c hr hb (0x2000c010000000000000000000000000, 0x120124d20b0480082000000000000000000000) (by decide)
  have c10 := h4 c hr hb (0x1000002000c010000000000000000000000000, 0x20124d20b0480082000000000000000000000) (by decide)
  have c9 := h4 c hr hb (0x1000002000c010002000000000000000000000, 0x20124d20b0480080000000000000000000000) (by decide)
  exact (splitCell 133
(splitCell 134
c0
(splitCell 132
c1
c2))
(splitCell 136
(splitCell 91
c3
(splitCell 119
c4
c5))
(splitCell 145
(splitCell 132
c6
c7)
(splitCell 148
(splitCell 91
c8
(splitCell 85
c9
c10))
(splitCell 91
c11
(splitCell 85
c12
c13)))))) fr fb

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
