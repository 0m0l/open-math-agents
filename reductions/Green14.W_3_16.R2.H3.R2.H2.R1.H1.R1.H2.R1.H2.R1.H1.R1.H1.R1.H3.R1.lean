import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x4002200c000000000000000000000000000, 0x1c5d10b1010000000000000000000000000), (0x2200c000000000000000000000000000, 0x25e5d00b0000000000000000000000000000), (0x1002280c000000000000000000000000000, 0x100c5d00b0100000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x42200c000000000000000000000000000, 0xc1d00b1100000000000000000000000000), (0x20002200c000000000000000000000000000, 0x5e5d00b0000000000000000000000000000), (0x4002300c000000000000000000000000000, 0x1c5d00b1000000000000000000000000000), (0x1002200c100000000000000000000000000, 0x100c5d00b0000000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x1002200c000000000000000000000000000, 0x100c5d08b0100400000000000000000000000), (0x202200c000000000000000000000000000, 0x5c5d00b0000000000000000000000000000), (0x42200c100000000000000000000000000, 0xc1d00b0000000000000000000000000000), (0x1002200c000400000000000000000000000, 0x100c5d08b0100000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x101002200c000000000000000000000000000, 0xc5d00b0000000000000000000000000000), (0x4002200d000000000000000000000000000, 0x1c5d00b0000000000000000000000000000), (0x42200d000000000000000000000000000, 0xc1d00b0100000000000000000000000000), (0x4002200c010000000000000000000000000, 0x1c5d10b1000000000000000000000000000)] : List (Nat × Nat)),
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 c hr hb s hm fr fb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst s
  have c11 := h1 c hr hb (0x4002200c000000000000000000000000000, 0x1c5d10b1010000000000000000000000000) (by decide)
  have c14 := h1 c hr hb (0x2200c000000000000000000000000000, 0x25e5d00b0000000000000000000000000000) (by decide)
  have c5 := h1 c hr hb (0x1002280c000000000000000000000000000, 0x100c5d00b0100000000000000000000000000) (by decide)
  have c2 := h2 c hr hb (0x42200c000000000000000000000000000, 0xc1d00b1100000000000000000000000000) (by decide)
  have c13 := h2 c hr hb (0x20002200c000000000000000000000000000, 0x5e5d00b0000000000000000000000000000) (by decide)
  have c9 := h2 c hr hb (0x4002300c000000000000000000000000000, 0x1c5d00b1000000000000000000000000000) (by decide)
  have c4 := h2 c hr hb (0x1002200c100000000000000000000000000, 0x100c5d00b0000000000000000000000000000) (by decide)
  have c7 := h3 c hr hb (0x1002200c000000000000000000000000000, 0x100c5d08b0100400000000000000000000000) (by decide)
  have c12 := h3 c hr hb (0x202200c000000000000000000000000000, 0x5c5d00b0000000000000000000000000000) (by decide)
  have c0 := h3 c hr hb (0x42200c100000000000000000000000000, 0xc1d00b0000000000000000000000000000) (by decide)
  have c6 := h3 c hr hb (0x1002200c000400000000000000000000000, 0x100c5d08b0100000000000000000000000000) (by decide)
  have c3 := h4 c hr hb (0x101002200c000000000000000000000000000, 0xc5d00b0000000000000000000000000000) (by decide)
  have c8 := h4 c hr hb (0x4002200d000000000000000000000000000, 0x1c5d00b0000000000000000000000000000) (by decide)
  have c1 := h4 c hr hb (0x42200d000000000000000000000000000, 0xc1d00b0100000000000000000000000000) (by decide)
  have c10 := h4 c hr hb (0x4002200c010000000000000000000000000, 0x1c5d10b1000000000000000000000000000) (by decide)
  exact (splitCell 130
(splitCell 104
c0
(splitCell 108
c1
c2))
(splitCell 136
(splitCell 144
c3
(splitCell 104
c4
(splitCell 119
c5
(splitCell 94
c6
c7))))
(splitCell 138
(splitCell 108
c8
(splitCell 120
c9
(splitCell 100
c10
c11)))
(splitCell 133
c12
(splitCell 141
c13
c14))))) fr fb

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
