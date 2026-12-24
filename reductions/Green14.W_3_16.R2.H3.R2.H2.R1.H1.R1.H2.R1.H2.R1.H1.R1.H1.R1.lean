import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x202100c000010000000000000000000000, 0x4d20b0490400000000000000000000000), (0x212000c000010000000000000000000000, 0x4d30b0490400000000000000000000000), (0x1202000c000010000000000000000000000, 0x5d30b0490400000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x202000c000010000000000000000000000, 0x105d30b0490400000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x2200c000000000000000000000000000, 0xc1d00b0000000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x2000c010000000000000000000000000, 0x4d20b0480000000000000000000000000)] : List (Nat × Nat)),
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

private theorem fromCells {c : Nat → Bool} (F : List (Nat × Bool)) (r b : Nat)
    (hR : ∀ i : Fin 238, r.testBit i.val = true → (i.val, true) ∈ F)
    (hB : ∀ i : Fin 238, b.testBit i.val = true → (i.val, false) ∈ F)
    (hn : (∀ x < 238, r.testBit x = true → c x = true) →
      (∀ x < 238, b.testBit x = true → c x = false) → False)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False :=
  hn (fun x hx h => hF (x, true) (hR ⟨x, hx⟩ h))
    (fun x hx h => hF (x, false) (hB ⟨x, hx⟩ h))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have closed0 := h3 c hr hb (0x2200c000000000000000000000000000, 0xc1d00b0000000000000000000000000000) (by decide)
  have closed1 := h4 c hr hb (0x2000c010000000000000000000000000, 0x4d20b0480000000000000000000000000) (by decide)
  have closed2 :
      (∀ x < 238, 0x202000c000010000000000000000000000.testBit x = true → c x = true) →
      (∀ x < 238, 0x4d20b0490400000000000000000000000.testBit x = true → c x = false) → False :=
    splitCell 120 (h1 c hr hb (0x202100c000010000000000000000000000, 0x4d20b0490400000000000000000000000) (by decide))
      (splitCell 128 (h1 c hr hb (0x212000c000010000000000000000000000, 0x4d30b0490400000000000000000000000) (by decide))
        (splitCell 136 (h1 c hr hb (0x1202000c000010000000000000000000000, 0x5d30b0490400000000000000000000000) (by decide)) (h2 c hr hb (0x202000c000010000000000000000000000, 0x105d30b0490400000000000000000000000) (by decide))))
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine fromCells ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, true), (135, false), (134, false), (128, false)]) 0x2200c000000000000000000000000000 0xc1d00b0000000000000000000000000000 (by decide +kernel) (by decide +kernel) closed0 ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine fromCells ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, false), (130, false), (106, false), (103, false), (100, true)]) 0x2000c010000000000000000000000000 0x4d20b0480000000000000000000000000 (by decide +kernel) (by decide +kernel) closed1 ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine fromCells ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, false), (130, false), (106, false), (103, false), (100, false), (133, true), (94, false), (88, true)]) 0x202000c000010000000000000000000000 0x4d20b0490400000000000000000000000 (by decide +kernel) (by decide +kernel) closed2 ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm



end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
