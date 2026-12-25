import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1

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

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x58014000000000000000000000000000, 0x1020408000a40e8000008100000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x100000000058014000000000000000000000000000, 0x20408000a40e8000008100000000000000000000), (0x2000000048034008000000000000000000000000, 0x800000b40c8000000000000000000000000000), (0x48034100020000000000000000000000, 0xb40ca008080000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact splitCell 164
      (fun hR' hB' => h2 c hr hb (0x100000000058014000000000000000000000000000, 0x20408000a40e8000008100000000000000000000) (by simp) (by simpa [show 0x58014000000000000000000000000000 ||| (1 <<< 164) = 0x100000000058014000000000000000000000000000 by decide] using hR') hB')
      (fun hR' hB' => h1 c hr hb (0x58014000000000000000000000000000, 0x1020408000a40e8000008100000000000000000000) (by simp) hR' (by simpa [show 0x20408000a40e8000008100000000000000000000 ||| (1 <<< 164) = 0x1020408000a40e8000008100000000000000000000 by decide] using hB'))
      hR hB
  · exact h2 c hr hb (0x2000000048034008000000000000000000000000, 0x800000b40c8000000000000000000000000000) (by simp) hR hB
  · exact h2 c hr hb (0x48034100020000000000000000000000, 0xb40ca008080000000000000000000000) (by simp) hR hB

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1
