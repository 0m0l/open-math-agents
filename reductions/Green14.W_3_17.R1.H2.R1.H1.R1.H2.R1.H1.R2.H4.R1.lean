import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1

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
    (∃ s ∈ [(0x2c000501000000000000000000000000000000, 0x1040011053003a00001000000000000000000000000000),
      (0x2c000500000000000000000000000000000000, 0x1040001053003a01001000000000000000000000000000),
      (0x20030001900004000000000000000000000000000, 0x4e002600000000000000000000000000000000),
      (0x800040030001900004000000000000000000000000000, 0x2004e002600000000000000000000000000000000),
      (0x800004030001900004000000000000000000000000000, 0x6004e002600000000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x800000030001900004000000000000000000000000000, 0x6404e002600000000000000000000000000000000),
      (0x30001900004000000000000000000000000000, 0x80002004e002600000000000000000000000000000000),
      (0x830001900000000000000000000000000000000, 0x4e002600004000000000000000000000000000),
      (0x30001901000000000000000000000000000000, 0x84e002600004000000000000000000000000000),
      (0x30009900400000000000000000000000000000, 0x84e002601004000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x30009900000000000000000000000000000000, 0x84e002601404000000000000000000000000000),
      (0x30001900000000000000000000000000000000, 0x84e00a601004000000000000000000000000000),
      (0x34008900200000000000000000000000000000, 0x4a003600000000000000000000000000000000),
      (0x40034008900010000000000000000000000000000, 0x4a003600200000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x34008900010000000000000000000000000000, 0x4004a003600200000000000000000000000000000),
      (0x34008900000000000000000000000000000000, 0x4a003600210000000000000000000000000000),
      (0x34000900000000000000000000000000000000, 0x4a00b600000000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

section
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2.H4 := by
  intro h1 h2 h3 h4 c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact h1 c ⟨(0x2c000501000000000000000000000000000000, 0x1040011053003a00001000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h1 c ⟨(0x2c000500000000000000000000000000000000, 0x1040001053003a01001000000000000000000000000000), by decide, hr, hb⟩ hav
  · cases e0 : c 110 with
    | true =>
      cases e1 : c 161 with
      | true =>
        exact h1 c ⟨(0x20030001900004000000000000000000000000000, 0x4e002600000000000000000000000000000000), by decide, (insertBit (insertBit hr e0) e1), hb⟩ hav
      | false =>
        cases e2 : c 179 with
        | true =>
          cases e3 : c 162 with
          | true =>
            exact h1 c ⟨(0x800040030001900004000000000000000000000000000, 0x2004e002600000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit hr e0) e2) e3), (insertBit hb e1)⟩ hav
          | false =>
            cases e4 : c 158 with
            | true =>
              exact h1 c ⟨(0x800004030001900004000000000000000000000000000, 0x6004e002600000000000000000000000000000000), by decide, (insertBit (insertBit (insertBit hr e0) e2) e4), (insertBit (insertBit hb e1) e3)⟩ hav
            | false =>
              exact h2 c ⟨(0x800000030001900004000000000000000000000000000, 0x6404e002600000000000000000000000000000000), by decide, (insertBit (insertBit hr e0) e2), (insertBit (insertBit (insertBit hb e1) e3) e4)⟩ hav
        | false =>
          exact h2 c ⟨(0x30001900004000000000000000000000000000, 0x80002004e002600000000000000000000000000000000), by decide, (insertBit hr e0), (insertBit (insertBit hb e1) e2)⟩ hav
    | false =>
      cases e1 : c 155 with
      | true =>
        exact h2 c ⟨(0x830001900000000000000000000000000000000, 0x4e002600004000000000000000000000000000), by decide, (insertBit hr e1), (insertBit hb e0)⟩ hav
      | false =>
        cases e2 : c 120 with
        | true =>
          exact h2 c ⟨(0x30001901000000000000000000000000000000, 0x84e002600004000000000000000000000000000), by decide, (insertBit hr e2), (insertBit (insertBit hb e0) e1)⟩ hav
        | false =>
          cases e3 : c 135 with
          | true =>
            cases e4 : c 118 with
            | true =>
              exact h2 c ⟨(0x30009900400000000000000000000000000000, 0x84e002601004000000000000000000000000000), by decide, (insertBit (insertBit hr e3) e4), (insertBit (insertBit (insertBit hb e0) e1) e2)⟩ hav
            | false =>
              exact h3 c ⟨(0x30009900000000000000000000000000000000, 0x84e002601404000000000000000000000000000), by decide, (insertBit hr e3), (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e4)⟩ hav
          | false =>
            exact h3 c ⟨(0x30001900000000000000000000000000000000, 0x84e00a601004000000000000000000000000000), by decide, hr, (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3)⟩ hav
  · cases e0 : c 135 with
    | true =>
      cases e1 : c 117 with
      | true =>
        exact h3 c ⟨(0x34008900200000000000000000000000000000, 0x4a003600000000000000000000000000000000), by decide, (insertBit (insertBit hr e0) e1), hb⟩ hav
      | false =>
        cases e2 : c 112 with
        | true =>
          cases e3 : c 162 with
          | true =>
            exact h3 c ⟨(0x40034008900010000000000000000000000000000, 0x4a003600200000000000000000000000000000), by decide, (insertBit (insertBit (insertBit hr e0) e2) e3), (insertBit hb e1)⟩ hav
          | false =>
            exact h4 c ⟨(0x34008900010000000000000000000000000000, 0x4004a003600200000000000000000000000000000), by decide, (insertBit (insertBit hr e0) e2), (insertBit (insertBit hb e1) e3)⟩ hav
        | false =>
          exact h4 c ⟨(0x34008900000000000000000000000000000000, 0x4a003600210000000000000000000000000000), by decide, (insertBit hr e0), (insertBit (insertBit hb e1) e2)⟩ hav
    | false =>
      exact h4 c ⟨(0x34000900000000000000000000000000000000, 0x4a00b600000000000000000000000000000000), by decide, hr, (insertBit hb e0)⟩ hav

end

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1
