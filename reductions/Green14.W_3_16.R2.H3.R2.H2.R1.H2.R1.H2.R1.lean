import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x3004c000400000000000000000000000, 0xcc0b0010000000000000000000000000), (0x3004c008000000000000000000000000, 0xcc0b0010400000000000000000000000), (0x3004c020000000000000000000000000, 0xcc0b0018400000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x202006c000000000000000000000000000, 0x4de090000000000000000000000000000), (0x3004c040000000000000000000000000, 0xcc0b0038400000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x3004c000000000000000000000000000, 0xcc0b0078400000000000000000000000), (0x2006c000000000000000000000000000, 0x24de090000000000000000000000000000), (0x2206c000000000000000000000000000, 0x4dc090000000000000000000000000000)] : List (Nat × Nat)),
      (∀ x < 238, s.1.testBit x = true → c x = true) →
      (∀ x < 238, s.2.testBit x = true → c x = false) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ s ∈ ([(0x3004c010000000000000000000000000, 0xcc0b0000000000000000000000000000), (0x42006c000000000000000000000000000, 0xdc090000000000000000000000000000)] : List (Nat × Nat)),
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  intro c w hwmem hw h115 h122 _h110 hne havoid
  have hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true := by
    intro a d hd hlt h
    exact havoid true ⟨a, by omega⟩ ⟨d, by omega⟩ hd (by simpa using hlt) (fun t ht => h ⟨t, by simp at ht; omega⟩)
  have hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false := by
    intro a d hd hlt h
    exact havoid false ⟨a, by omega⟩ ⟨d, by omega⟩ hd (by simpa using hlt) (fun t ht => h ⟨t, by simp at ht; omega⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwmem
  rcases hwmem with rfl | rfl
  · have hR : ∀ x < 238, (0x3004c000000000000000000000000000 : ℕ).testBit x = true → c x = true := by
      intro x hx hbit
      have hmem : x ∈ ([110, 111, 114, 124, 125] : List ℕ) := by
        have h : ∀ k < 238, (0x3004c000000000000000000000000000 : ℕ).testBit k = true → k ∈ ([110, 111, 114, 124, 125] : List ℕ) := by decide +kernel
        exact h x hx hbit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact (hw 0 (by decide)).trans (by decide)
      · exact (hw 1 (by decide)).trans (by decide)
      · exact (hw 4 (by decide)).trans (by decide)
      · have h1 : c 113 = false := (hw 3 (by decide)).trans (by decide)
        have h2 : c 113 ≠ c 124 := hne 3 (by decide)
        rw [h1] at h2
        cases hc : c 124 with
        | true => rfl
        | false => exact False.elim (h2 hc.symm)
      · have h1 : c 112 = false := (hw 2 (by decide)).trans (by decide)
        have h2 : c 112 ≠ c 125 := hne 2 (by decide)
        rw [h1] at h2
        cases hc : c 125 with
        | true => rfl
        | false => exact False.elim (h2 hc.symm)
    have hB : ∀ x < 238, (0xcc0b0000000000000000000000000000 : ℕ).testBit x = true → c x = false := by
      intro x hx hbit
      have hmem : x ∈ ([112, 113, 115, 122, 123, 126, 127] : List ℕ) := by
        have h : ∀ k < 238, (0xcc0b0000000000000000000000000000 : ℕ).testBit k = true → k ∈ ([112, 113, 115, 122, 123, 126, 127] : List ℕ) := by decide +kernel
        exact h x hx hbit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hw 2 (by decide)).trans (by decide)
      · exact (hw 3 (by decide)).trans (by decide)
      · exact h115
      · exact h122
      · have h1 : c 114 = true := (hw 4 (by decide)).trans (by decide)
        have h2 : c 114 ≠ c 123 := hne 4 (by decide)
        rw [h1] at h2
        cases hc : c 123 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
      · have h1 : c 111 = true := (hw 1 (by decide)).trans (by decide)
        have h2 : c 111 ≠ c 126 := hne 1 (by decide)
        rw [h1] at h2
        cases hc : c 126 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
      · have h1 : c 110 = true := (hw 0 (by decide)).trans (by decide)
        have h2 : c 110 ≠ c 127 := hne 0 (by decide)
        rw [h1] at h2
        cases hc : c 127 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
    refine splitCell 100 ?_ ?_ hR hB
    · intro hR hB
      exact h4 c hr hb (0x3004c010000000000000000000000000, 0xcc0b0000000000000000000000000000) (by decide) hR hB
    · intro hR hB
      refine splitCell 94 ?_ ?_ hR hB
      · intro hR hB
        exact h1 c hr hb (0x3004c000400000000000000000000000, 0xcc0b0010000000000000000000000000) (by decide) hR hB
      · intro hR hB
        refine splitCell 99 ?_ ?_ hR hB
        · intro hR hB
          exact h1 c hr hb (0x3004c008000000000000000000000000, 0xcc0b0010400000000000000000000000) (by decide) hR hB
        · intro hR hB
          refine splitCell 101 ?_ ?_ hR hB
          · intro hR hB
            exact h1 c hr hb (0x3004c020000000000000000000000000, 0xcc0b0018400000000000000000000000) (by decide) hR hB
          · intro hR hB
            refine splitCell 102 ?_ ?_ hR hB
            · intro hR hB
              exact h2 c hr hb (0x3004c040000000000000000000000000, 0xcc0b0038400000000000000000000000) (by decide) hR hB
            · intro hR hB
              exact h3 c hr hb (0x3004c000000000000000000000000000, 0xcc0b0078400000000000000000000000) (by decide) hR hB
  · have hR : ∀ x < 238, (0x2006c000000000000000000000000000 : ℕ).testBit x = true → c x = true := by
      intro x hx hbit
      have hmem : x ∈ ([110, 111, 113, 114, 125] : List ℕ) := by
        have h : ∀ k < 238, (0x2006c000000000000000000000000000 : ℕ).testBit k = true → k ∈ ([110, 111, 113, 114, 125] : List ℕ) := by decide +kernel
        exact h x hx hbit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact (hw 0 (by decide)).trans (by decide)
      · exact (hw 1 (by decide)).trans (by decide)
      · exact (hw 3 (by decide)).trans (by decide)
      · exact (hw 4 (by decide)).trans (by decide)
      · have h1 : c 112 = false := (hw 2 (by decide)).trans (by decide)
        have h2 : c 112 ≠ c 125 := hne 2 (by decide)
        rw [h1] at h2
        cases hc : c 125 with
        | true => rfl
        | false => exact False.elim (h2 hc.symm)
    have hB : ∀ x < 238, (0xdc090000000000000000000000000000 : ℕ).testBit x = true → c x = false := by
      intro x hx hbit
      have hmem : x ∈ ([112, 115, 122, 123, 124, 126, 127] : List ℕ) := by
        have h : ∀ k < 238, (0xdc090000000000000000000000000000 : ℕ).testBit k = true → k ∈ ([112, 115, 122, 123, 124, 126, 127] : List ℕ) := by decide +kernel
        exact h x hx hbit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hw 2 (by decide)).trans (by decide)
      · exact h115
      · exact h122
      · have h1 : c 114 = true := (hw 4 (by decide)).trans (by decide)
        have h2 : c 114 ≠ c 123 := hne 4 (by decide)
        rw [h1] at h2
        cases hc : c 123 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
      · have h1 : c 113 = true := (hw 3 (by decide)).trans (by decide)
        have h2 : c 113 ≠ c 124 := hne 3 (by decide)
        rw [h1] at h2
        cases hc : c 124 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
      · have h1 : c 111 = true := (hw 1 (by decide)).trans (by decide)
        have h2 : c 111 ≠ c 126 := hne 1 (by decide)
        rw [h1] at h2
        cases hc : c 126 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
      · have h1 : c 110 = true := (hw 0 (by decide)).trans (by decide)
        have h2 : c 110 ≠ c 127 := hne 0 (by decide)
        rw [h1] at h2
        cases hc : c 127 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
    refine splitCell 130 ?_ ?_ hR hB
    · intro hR hB
      exact h4 c hr hb (0x42006c000000000000000000000000000, 0xdc090000000000000000000000000000) (by decide) hR hB
    · intro hR hB
      refine splitCell 121 ?_ ?_ hR hB
      · intro hR hB
        exact h3 c hr hb (0x2206c000000000000000000000000000, 0x4dc090000000000000000000000000000) (by decide) hR hB
      · intro hR hB
        refine splitCell 133 ?_ ?_ hR hB
        · intro hR hB
          exact h2 c hr hb (0x202006c000000000000000000000000000, 0x4de090000000000000000000000000000) (by decide) hR hB
        · intro hR hB
          exact h3 c hr hb (0x2006c000000000000000000000000000, 0x24de090000000000000000000000000000) (by decide) hR hB

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H2_R1
