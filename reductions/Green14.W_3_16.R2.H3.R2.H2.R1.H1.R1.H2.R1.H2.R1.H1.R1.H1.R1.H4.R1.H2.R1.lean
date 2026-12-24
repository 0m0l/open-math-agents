import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x1000002000c010080000000000000000000000, 0x4000020028124d20b0480000000000000000000000000), (0x40001002000c010002000000000000000000000, 0x24d28b0484080000000000000000000000), (0x200102000c010000000080000000000000000, 0x124d20b0480082000002002000000000000), (0x200102000c010000000002000000000000000, 0x124d20b0480082000000002000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x1002000c010000020000000000000000000, 0x4000024d28b0484080000000000000000000000), (0x1002000c010000000000000000000000000, 0x4000024d28b0484080020400000000000000000), (0x200102000c010000000000002000000000000, 0x124d20b0480080000000000000000000000), (0x1080002000c010080000000000000000000000, 0x20020124d20b0480000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x1002000c014000000000000000000000000, 0x24d28b0480080000000000000000000000), (0x40000001000002000c010080000000000000000000000, 0x20028124d20b0480000000000000000000000000), (0x200102000c010000000000000000000000000, 0x124d20b0480082000082002000000000000), (0x200102000c010002000000000000000000000, 0x124d20b0480080000000002000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x1002000c010000000400000000000000000, 0x4000024d28b0484080020000000000000000000), (0x40001002000c010000000000000000000000000, 0x24d28b0484082000000000000000000000), (0x201000002000c010080000000000000000000000, 0x20124d20b0480000000000000000000000000), (0x200102000c010080000000000000000000000, 0x124d20b0480000000000000000000000000)] : List (Nat × Nat)),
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb s hm fr fb
  have part15 := h1 c hr hb (0x1000002000c010080000000000000000000000, 0x4000020028124d20b0480000000000000000000000000) (by decide)
  have part1 := h1 c hr hb (0x40001002000c010002000000000000000000000, 0x24d28b0484080000000000000000000000) (by decide)
  have part10 := h1 c hr hb (0x200102000c010000000080000000000000000, 0x124d20b0480082000002002000000000000) (by decide)
  have part9 := h1 c hr hb (0x200102000c010000000002000000000000000, 0x124d20b0480082000000002000000000000) (by decide)
  have part3 := h2 c hr hb (0x1002000c010000020000000000000000000, 0x4000024d28b0484080000000000000000000000) (by decide)
  have part5 := h2 c hr hb (0x1002000c010000000000000000000000000, 0x4000024d28b0484080020400000000000000000) (by decide)
  have part7 := h2 c hr hb (0x200102000c010000000000002000000000000, 0x124d20b0480080000000000000000000000) (by decide)
  have part13 := h2 c hr hb (0x1080002000c010080000000000000000000000, 0x20020124d20b0480000000000000000000000000) (by decide)
  have part0 := h3 c hr hb (0x1002000c014000000000000000000000000, 0x24d28b0480080000000000000000000000) (by decide)
  have part14 := h3 c hr hb (0x40000001000002000c010080000000000000000000000, 0x20028124d20b0480000000000000000000000000) (by decide)
  have part11 := h3 c hr hb (0x200102000c010000000000000000000000000, 0x124d20b0480082000082002000000000000) (by decide)
  have part8 := h3 c hr hb (0x200102000c010002000000000000000000000, 0x124d20b0480080000000002000000000000) (by decide)
  have part4 := h4 c hr hb (0x1002000c010000000400000000000000000, 0x4000024d28b0484080020000000000000000000) (by decide)
  have part2 := h4 c hr hb (0x40001002000c010000000000000000000000000, 0x24d28b0484082000000000000000000000) (by decide)
  have part12 := h4 c hr hb (0x201000002000c010080000000000000000000000, 0x20124d20b0480000000000000000000000000) (by decide)
  have part6 := h4 c hr hb (0x200102000c010080000000000000000000000, 0x124d20b0480000000000000000000000000) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (splitCell 98
part0
(splitCell 154
(splitCell 85
part1
part2)
(splitCell 77
part3
(splitCell 70
part4
part5)))) fr fb
  · exact (splitCell 91
part6
(splitCell 49
part7
(splitCell 85
part8
(splitCell 61
part9
(splitCell 67
part10
part11))))) fr fb
  · exact (splitCell 157
part12
(splitCell 143
part13
(splitCell 178
part14
part15))) fr fb

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
