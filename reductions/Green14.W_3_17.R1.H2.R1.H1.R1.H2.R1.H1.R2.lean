import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2

private theorem emptyMask (c : Nat → Bool) (b : Bool) :
    ∀ x : Nat, x < 279 → (0 : Nat).testBit x = true → c x = b := by
  simp

private theorem insertBit {c : Nat → Bool} {b : Bool} {m p : Nat}
    (h : ∀ x : Nat, x < 279 → m.testBit x = true → c x = b)
    (hp : c p = b) :
    ∀ x : Nat, x < 279 → (m ||| (1 <<< p)).testBit x = true → c x = b := by
  intro x hx hbit
  rw [Nat.testBit_lor, Bool.or_eq_true] at hbit
  rcases hbit with hbit | hbit
  · exact h x hx hbit
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hbit
    have hle : p ≤ x := of_decide_eq_true hbit.1
    have hx0 : x - p = 0 := by
      cases he : x - p with
      | zero => rfl
      | succ n =>
        have hf := hbit.2
        simp [he, Nat.testBit_succ] at hf
    simpa [show x = p by omega] using hp

private theorem opposite {x y b : Bool} (hne : x ≠ y) (hx : x = b) :
    y = !b := by
  subst x
  cases b <;> cases y <;> simp_all

def H1 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x10001b00000000000000000000000000000000, 0x6e002400000000000000000000000000000000),
      (0x214000b00000000000000000000000000000000, 0x6a003400000000000000000000000000000000),
      (0x94000b00000000000000000000000000000000, 0x26a003400000000000000000000000000000000),
      (0x814000b00000000000000000000000000000000, 0x2ea003400000000000000000000000000000000),
      (0x14800b00000000000000000000000000000000, 0xaea003400000000000000000000000000000000),
      (0x14200b00000000000000000000000000000000, 0xaea803400000000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x14000b00000000000000000000000000000000, 0xaeaa03400000000000000000000000000000000),
      (0x18001300000000000000000000000000000000, 0x66002c00000000000000000000000000000000),
      (0x1024000d00000000000000000000000000000000, 0x5a003200000000000000000000000000000000),
      (0x25000d00000000000000000000000000000000, 0x105a003200000000000000000000000000000000),
      (0x224000d00000000000000000000000000000000, 0x105b003200000000000000000000000000000000),
      (0x24200d00000000000000000000000000000000, 0x125b003200000000000000000000000000000000),
      (0x24008d00000000000000000000000000000000, 0x125b203200000000000000000000000000000000),
      (0x8024000d08000000000000000000000000000000, 0x125b20b200000000000000000000000000000000),
      (0x200024000d08000000000000000000000000000000, 0x925b20b200000000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x24000d08000000000000000000000000000000, 0x20925b20b200000000000000000000000000000000),
      (0x24000d00000000000000000000000000000000, 0x125b20b208000000000000000000000000000000),
      (0x4000002c000500000000000000000000000000000000, 0x52003a00000000000000000000000000000000),
      (0x100000002c000500000000000000000000000000000000, 0x40000052003a00000000000000000000000000000000),
      (0x102c000500000000000000000000000000000000, 0x1040000052003a00000000000000000000000000000000),
      (0x2c000500001000000000000000000000000000, 0x1040001052003a00000000000000000000000000000000),
      (0x2d000500000000000000000000000000000000, 0x1040001052003a00001000000000000000000000000000),
      (0x1002c000501000000000000000000000000000000, 0x1040001053003a00001000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x2c000501000000000000000000000000000000, 0x1040011053003a00001000000000000000000000000000),
      (0x2c000500000000000000000000000000000000, 0x1040001053003a01001000000000000000000000000000),
      (0x30001900000000000000000000000000000000, 0x4e002600000000000000000000000000000000),
      (0x34000900000000000000000000000000000000, 0x4a003600000000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

section
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c hl hr h0 hne hav
  have h150 : c 150 = false := opposite (hne 0 (by decide)) h0
  have hr0 := insertBit (emptyMask c true) h0
  have hb1 := insertBit (emptyMask c false) hl
  have hb2 := insertBit hb1 hr
  have hb0 := insertBit hb2 h150
  cases lc1 : c 129 with
  | true =>
    have rc1 : c 149 = false := opposite (hne 1 (by decide)) lc1
    cases lc2 : c 130 with
    | true =>
      have rc2 : c 148 = false := opposite (hne 2 (by decide)) lc2
      cases lc3 : c 131 with
      | true =>
        have rc3 : c 147 = false := opposite (hne 3 (by decide)) lc3
        cases lc4 : c 132 with
        | true =>
          have rc4 : c 146 = false := opposite (hne 4 (by decide)) lc4
          apply hav true 128 1 (by decide) (by decide)
          intro t ht
          have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
          rcases ht' with rfl | rfl | rfl
          · exact h0
          · exact lc1
          · exact lc2
        | false =>
          have rc4 : c 146 = true := opposite (hne 4 (by decide)) lc4
          apply hav true 128 1 (by decide) (by decide)
          intro t ht
          have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
          rcases ht' with rfl | rfl | rfl
          · exact h0
          · exact lc1
          · exact lc2
      | false =>
        have rc3 : c 147 = true := opposite (hne 3 (by decide)) lc3
        cases lc4 : c 132 with
        | true =>
          have rc4 : c 146 = false := opposite (hne 4 (by decide)) lc4
          apply hav true 128 1 (by decide) (by decide)
          intro t ht
          have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
          rcases ht' with rfl | rfl | rfl
          · exact h0
          · exact lc1
          · exact lc2
        | false =>
          have rc4 : c 146 = true := opposite (hne 4 (by decide)) lc4
          apply hav true 128 1 (by decide) (by decide)
          intro t ht
          have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
          rcases ht' with rfl | rfl | rfl
          · exact h0
          · exact lc1
          · exact lc2
    | false =>
      have rc2 : c 148 = true := opposite (hne 2 (by decide)) lc2
      cases lc3 : c 131 with
      | true =>
        have rc3 : c 147 = false := opposite (hne 3 (by decide)) lc3
        cases lc4 : c 132 with
        | true =>
          have rc4 : c 146 = false := opposite (hne 4 (by decide)) lc4
          exact h1 c ⟨(0x10001b00000000000000000000000000000000, 0x6e002400000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit hr0 lc1) rc2) lc3) lc4), (insertBit (insertBit (insertBit (insertBit hb0 rc1) lc2) rc3) rc4)⟩ hav
        | false =>
          have rc4 : c 146 = true := opposite (hne 4 (by decide)) lc4
          cases e0 : c 153 with
          | true =>
            exact h1 c ⟨(0x214000b00000000000000000000000000000000, 0x6a003400000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 lc1) rc2) lc3) rc4) e0), (insertBit (insertBit (insertBit (insertBit hb0 rc1) lc2) rc3) lc4)⟩ hav
          | false =>
            cases e1 : c 151 with
            | true =>
              exact h1 c ⟨(0x94000b00000000000000000000000000000000, 0x26a003400000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 lc1) rc2) lc3) rc4) e1), (insertBit (insertBit (insertBit (insertBit (insertBit hb0 rc1) lc2) rc3) lc4) e0)⟩ hav
            | false =>
              cases e2 : c 155 with
              | true =>
                exact h1 c ⟨(0x814000b00000000000000000000000000000000, 0x2ea003400000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 lc1) rc2) lc3) rc4) e2), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 rc1) lc2) rc3) lc4) e0) e1)⟩ hav
              | false =>
                cases e3 : c 143 with
                | true =>
                  exact h1 c ⟨(0x14800b00000000000000000000000000000000, 0xaea003400000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 lc1) rc2) lc3) rc4) e3), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 rc1) lc2) rc3) lc4) e0) e1) e2)⟩ hav
                | false =>
                  cases e4 : c 141 with
                  | true =>
                    exact h1 c ⟨(0x14200b00000000000000000000000000000000, 0xaea803400000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 lc1) rc2) lc3) rc4) e4), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 rc1) lc2) rc3) lc4) e0) e1) e2) e3)⟩ hav
                  | false =>
                    exact h2 c ⟨(0x14000b00000000000000000000000000000000, 0xaeaa03400000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit hr0 lc1) rc2) lc3) rc4), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 rc1) lc2) rc3) lc4) e0) e1) e2) e3) e4)⟩ hav
      | false =>
        have rc3 : c 147 = true := opposite (hne 3 (by decide)) lc3
        cases lc4 : c 132 with
        | true =>
          have rc4 : c 146 = false := opposite (hne 4 (by decide)) lc4
          exact h2 c ⟨(0x18001300000000000000000000000000000000, 0x66002c00000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit hr0 lc1) rc2) rc3) lc4), (insertBit (insertBit (insertBit (insertBit hb0 rc1) lc2) lc3) rc4)⟩ hav
        | false =>
          have rc4 : c 146 = true := opposite (hne 4 (by decide)) lc4
          apply hav true 146 1 (by decide) (by decide)
          intro t ht
          have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
          rcases ht' with rfl | rfl | rfl
          · exact rc4
          · exact rc3
          · exact rc2
  | false =>
    have rc1 : c 149 = true := opposite (hne 1 (by decide)) lc1
    cases lc2 : c 130 with
    | true =>
      have rc2 : c 148 = false := opposite (hne 2 (by decide)) lc2
      cases lc3 : c 131 with
      | true =>
        have rc3 : c 147 = false := opposite (hne 3 (by decide)) lc3
        cases lc4 : c 132 with
        | true =>
          have rc4 : c 146 = false := opposite (hne 4 (by decide)) lc4
          apply hav true 128 2 (by decide) (by decide)
          intro t ht
          have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
          rcases ht' with rfl | rfl | rfl
          · exact h0
          · exact lc2
          · exact lc4
        | false =>
          have rc4 : c 146 = true := opposite (hne 4 (by decide)) lc4
          cases e0 : c 156 with
          | true =>
            exact h2 c ⟨(0x1024000d00000000000000000000000000000000, 0x5a003200000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) lc3) rc4) e0), (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) rc3) lc4)⟩ hav
          | false =>
            cases e1 : c 144 with
            | true =>
              exact h2 c ⟨(0x25000d00000000000000000000000000000000, 0x105a003200000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) lc3) rc4) e1), (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) rc3) lc4) e0)⟩ hav
            | false =>
              cases e2 : c 153 with
              | true =>
                exact h2 c ⟨(0x224000d00000000000000000000000000000000, 0x105b003200000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) lc3) rc4) e2), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) rc3) lc4) e0) e1)⟩ hav
              | false =>
                cases e3 : c 141 with
                | true =>
                  exact h2 c ⟨(0x24200d00000000000000000000000000000000, 0x125b003200000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) lc3) rc4) e3), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) rc3) lc4) e0) e1) e2)⟩ hav
                | false =>
                  cases e4 : c 135 with
                  | true =>
                    exact h2 c ⟨(0x24008d00000000000000000000000000000000, 0x125b203200000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) lc3) rc4) e4), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) rc3) lc4) e0) e1) e2) e3)⟩ hav
                  | false =>
                    cases e5 : c 123 with
                    | true =>
                      cases e6 : c 159 with
                      | true =>
                        exact h2 c ⟨(0x8024000d08000000000000000000000000000000, 0x125b20b200000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) lc3) rc4) e5) e6), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) rc3) lc4) e0) e1) e2) e3) e4)⟩ hav
                      | false =>
                        cases e7 : c 165 with
                        | true =>
                          exact h2 c ⟨(0x200024000d08000000000000000000000000000000, 0x925b20b200000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) lc3) rc4) e5) e7), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) rc3) lc4) e0) e1) e2) e3) e4) e6)⟩ hav
                        | false =>
                          exact h3 c ⟨(0x24000d08000000000000000000000000000000, 0x20925b20b200000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) lc3) rc4) e5), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) rc3) lc4) e0) e1) e2) e3) e4) e6) e7)⟩ hav
                    | false =>
                      exact h3 c ⟨(0x24000d00000000000000000000000000000000, 0x125b20b208000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) lc3) rc4), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) rc3) lc4) e0) e1) e2) e3) e4) e5)⟩ hav
      | false =>
        have rc3 : c 147 = true := opposite (hne 3 (by decide)) lc3
        cases lc4 : c 132 with
        | true =>
          have rc4 : c 146 = false := opposite (hne 4 (by decide)) lc4
          apply hav true 128 2 (by decide) (by decide)
          intro t ht
          have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
          rcases ht' with rfl | rfl | rfl
          · exact h0
          · exact lc2
          · exact lc4
        | false =>
          have rc4 : c 146 = true := opposite (hne 4 (by decide)) lc4
          cases e0 : c 174 with
          | true =>
            exact h3 c ⟨(0x4000002c000500000000000000000000000000000000, 0x52003a00000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) rc3) rc4) e0), (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) lc3) lc4)⟩ hav
          | false =>
            cases e1 : c 180 with
            | true =>
              exact h3 c ⟨(0x100000002c000500000000000000000000000000000000, 0x40000052003a00000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) rc3) rc4) e1), (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) lc3) lc4) e0)⟩ hav
            | false =>
              cases e2 : c 156 with
              | true =>
                exact h3 c ⟨(0x102c000500000000000000000000000000000000, 0x1040000052003a00000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) rc3) rc4) e2), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) lc3) lc4) e0) e1)⟩ hav
              | false =>
                cases e3 : c 108 with
                | true =>
                  exact h3 c ⟨(0x2c000500001000000000000000000000000000, 0x1040001052003a00000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) rc3) rc4) e3), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) lc3) lc4) e0) e1) e2)⟩ hav
                | false =>
                  cases e4 : c 144 with
                  | true =>
                    exact h3 c ⟨(0x2d000500000000000000000000000000000000, 0x1040001052003a00001000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) rc3) rc4) e4), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) lc3) lc4) e0) e1) e2) e3)⟩ hav
                  | false =>
                    cases e5 : c 120 with
                    | true =>
                      cases e6 : c 160 with
                      | true =>
                        exact h3 c ⟨(0x1002c000501000000000000000000000000000000, 0x1040001053003a00001000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) rc3) rc4) e5) e6), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) lc3) lc4) e0) e1) e2) e3) e4)⟩ hav
                      | false =>
                        exact h4 c ⟨(0x2c000501000000000000000000000000000000, 0x1040011053003a00001000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) rc3) rc4) e5), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) lc3) lc4) e0) e1) e2) e3) e4) e6)⟩ hav
                    | false =>
                      exact h4 c ⟨(0x2c000500000000000000000000000000000000, 0x1040001053003a01001000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit hr0 rc1) lc2) rc3) rc4), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb0 lc1) rc2) lc3) lc4) e0) e1) e2) e3) e4) e5)⟩ hav
    | false =>
      have rc2 : c 148 = true := opposite (hne 2 (by decide)) lc2
      cases lc3 : c 131 with
      | true =>
        have rc3 : c 147 = false := opposite (hne 3 (by decide)) lc3
        cases lc4 : c 132 with
        | true =>
          have rc4 : c 146 = false := opposite (hne 4 (by decide)) lc4
          exact h4 c ⟨(0x30001900000000000000000000000000000000, 0x4e002600000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit hr0 rc1) rc2) lc3) lc4), (insertBit (insertBit (insertBit (insertBit hb0 lc1) lc2) rc3) rc4)⟩ hav
        | false =>
          have rc4 : c 146 = true := opposite (hne 4 (by decide)) lc4
          exact h4 c ⟨(0x34000900000000000000000000000000000000, 0x4a003600000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit (insertBit hr0 rc1) rc2) lc3) rc4), (insertBit (insertBit (insertBit (insertBit hb0 lc1) lc2) rc3) lc4)⟩ hav
      | false =>
        have rc3 : c 147 = true := opposite (hne 3 (by decide)) lc3
        cases lc4 : c 132 with
        | true =>
          have rc4 : c 146 = false := opposite (hne 4 (by decide)) lc4
          apply hav true 147 1 (by decide) (by decide)
          intro t ht
          have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
          rcases ht' with rfl | rfl | rfl
          · exact rc3
          · exact rc2
          · exact rc1
        | false =>
          have rc4 : c 146 = true := opposite (hne 4 (by decide)) lc4
          apply hav true 146 1 (by decide) (by decide)
          intro t ht
          have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
          rcases ht' with rfl | rfl | rfl
          · exact rc4
          · exact rc3
          · exact rc2

end

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2
