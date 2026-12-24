import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1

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
    (∃ s ∈ [(0x24000d08000000000000000000000000000000, 0x20925b20b200000000000000000000000000000000),
      (0x24000d00000000000000000000000000000000, 0x125b20b208000000000000000000000000000000),
      (0x4000002c000500200000000000000000000000000000, 0x52003a00000000000000000000000000000000),
      (0x4000002c000500080000000000000000000000000000, 0x52003a00200000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x4000002c000500000000000000000000000000000000, 0x52003a00280000000000000000000000000000),
      (0x100000402c000500000000000000000000000000000000, 0x40000052003a00000000000000000000000000000000),
      (0x100000002c000500080000000000000000000000000000, 0x40004052003a00000000000000000000000000000000),
      (0x100000002c000500200000000000000000000000000000, 0x40004052003a00080000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x100000002c000500000000000000000000000000000000, 0x40004052003a00280000000000000000000000000000),
      (0x1000102c000500000000000000000000000000000000, 0x1040000052003a00000000000000000000000000000000),
      (0x10000102c000500000000000000000000000000000000, 0x1050000052003a00000000000000000000000000000000),
      (0x40000102c000500000000000000000000000000000000, 0x1150000052003a00000000000000000000000000000000),
      (0x4000000102c000500000000000000000000000000000000, 0x1550000052003a00000000000000000000000000000000),
      (0x10000200102c000500000000000000000000000000000000, 0x41550000052003a00000000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x10000000102c000500000000000000000000000000000000, 0x41552000052003a00000000000000000000000000000000),
      (0x102c000500000000000000000000000000000000, 0x141550000052003a00000000000000000000000000000000),
      (0x2c000500001000000000000000000000000000, 0x1040001052003a00000000000000000000000000000000),
      (0x2d000500000000000000000000000000000000, 0x1040001052003a00001000000000000000000000000000),
      (0x1002c000501000000000000000000000000000000, 0x1040001053003a00001000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

section
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2.H3 := by
  intro h1 h2 h3 h4 c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 c ⟨(0x24000d08000000000000000000000000000000, 0x20925b20b200000000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h1 c ⟨(0x24000d00000000000000000000000000000000, 0x125b20b208000000000000000000000000000000), by decide, hr, hb⟩ hav
  · cases e0 : c 117 with
    | true =>
      exact h1 c ⟨(0x4000002c000500200000000000000000000000000000, 0x52003a00000000000000000000000000000000), by decide, (insertBit hr e0), hb⟩ hav
    | false =>
      cases e1 : c 115 with
      | true =>
        exact h1 c ⟨(0x4000002c000500080000000000000000000000000000, 0x52003a00200000000000000000000000000000), by decide, (insertBit hr e1), (insertBit hb e0)⟩ hav
      | false =>
        exact h2 c ⟨(0x4000002c000500000000000000000000000000000000, 0x52003a00280000000000000000000000000000), by decide, hr, (insertBit (insertBit hb e0) e1)⟩ hav
  · cases e0 : c 158 with
    | true =>
      exact h2 c ⟨(0x100000402c000500000000000000000000000000000000, 0x40000052003a00000000000000000000000000000000), by decide, (insertBit hr e0), hb⟩ hav
    | false =>
      cases e1 : c 115 with
      | true =>
        exact h2 c ⟨(0x100000002c000500080000000000000000000000000000, 0x40004052003a00000000000000000000000000000000), by decide, (insertBit hr e1), (insertBit hb e0)⟩ hav
      | false =>
        cases e2 : c 117 with
        | true =>
          exact h2 c ⟨(0x100000002c000500200000000000000000000000000000, 0x40004052003a00080000000000000000000000000000), by decide, (insertBit hr e2), (insertBit (insertBit hb e0) e1)⟩ hav
        | false =>
          exact h3 c ⟨(0x100000002c000500000000000000000000000000000000, 0x40004052003a00280000000000000000000000000000), by decide, hr, (insertBit (insertBit (insertBit hb e0) e1) e2)⟩ hav
  · cases e0 : c 172 with
    | true =>
      exact h3 c ⟨(0x1000102c000500000000000000000000000000000000, 0x1040000052003a00000000000000000000000000000000), by decide, (insertBit hr e0), hb⟩ hav
    | false =>
      cases e1 : c 176 with
      | true =>
        exact h3 c ⟨(0x10000102c000500000000000000000000000000000000, 0x1050000052003a00000000000000000000000000000000), by decide, (insertBit hr e1), (insertBit hb e0)⟩ hav
      | false =>
        cases e2 : c 178 with
        | true =>
          exact h3 c ⟨(0x40000102c000500000000000000000000000000000000, 0x1150000052003a00000000000000000000000000000000), by decide, (insertBit hr e2), (insertBit (insertBit hb e0) e1)⟩ hav
        | false =>
          cases e3 : c 186 with
          | true =>
            exact h3 c ⟨(0x4000000102c000500000000000000000000000000000000, 0x1550000052003a00000000000000000000000000000000), by decide, (insertBit hr e3), (insertBit (insertBit (insertBit hb e0) e1) e2)⟩ hav
          | false =>
            cases e4 : c 188 with
            | true =>
              cases e5 : c 169 with
              | true =>
                exact h3 c ⟨(0x10000200102c000500000000000000000000000000000000, 0x41550000052003a00000000000000000000000000000000), by decide, (insertBit (insertBit hr e4) e5), (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3)⟩ hav
              | false =>
                exact h4 c ⟨(0x10000000102c000500000000000000000000000000000000, 0x41552000052003a00000000000000000000000000000000), by decide, (insertBit hr e4), (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e5)⟩ hav
            | false =>
              exact h4 c ⟨(0x102c000500000000000000000000000000000000, 0x141550000052003a00000000000000000000000000000000), by decide, hr, (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e4)⟩ hav
  · exact h4 c ⟨(0x2c000500001000000000000000000000000000, 0x1040001052003a00000000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h4 c ⟨(0x2d000500000000000000000000000000000000, 0x1040001052003a00001000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h4 c ⟨(0x1002c000501000000000000000000000000000000, 0x1040001053003a00001000000000000000000000000000), by decide, hr, hb⟩ hav

end

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1
