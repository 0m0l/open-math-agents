import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1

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
    (∃ s ∈ [(0x14080b00000000000000000000000000000000, 0xaeaa03400000000000000000000000000000000),
      (0x2014000b00000000000000000000000000000000, 0xaeaa83400000000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x14000b00000000000000000000000000000000, 0x2aeaa83400000000000000000000000000000000),
      (0x4000118001300000000000000000000000000000000, 0x66002c00000000000000000000000000000000),
      (0x1004000018001300000000000000000000000000000000, 0x166002c00000000000000000000000000000000),
      (0x24000018001300000000000000000000000000000000, 0x1000000166002c00000000000000000000000000000000),
      (0x80004000018001300000000000000000000000000000000, 0x1020000166002c00000000000000000000000000000000),
      (0x4000004000018001300000000000000000000000000000000, 0x81020000166002c00000000000000000000000000000000),
      (0x200000004000018001300000000000000000000000000000000, 0x4081020000166002c00000000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x4000018001300000000000000000000000000000000, 0x204081020000166002c00000000000000000000000000000000),
      (0x18001300000000000000000000000000000000, 0x4000066002c00000000000000000000000000000000),
      (0x3024000d00000000000000000000000000000000, 0x5a003200000000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x1024000d00000000000000000000000000000000, 0x205a003200000000000000000000000000000000),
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

section
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4 c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases e0 : c 139 with
    | true =>
      exact h1 c ⟨(0x14080b00000000000000000000000000000000, 0xaeaa03400000000000000000000000000000000), by decide, (insertBit hr e0), hb⟩ hav
    | false =>
      cases e1 : c 157 with
      | true =>
        exact h1 c ⟨(0x2014000b00000000000000000000000000000000, 0xaeaa83400000000000000000000000000000000), by decide, (insertBit hr e1), (insertBit hb e0)⟩ hav
      | false =>
        exact h2 c ⟨(0x14000b00000000000000000000000000000000, 0x2aeaa83400000000000000000000000000000000), by decide, hr, (insertBit (insertBit hb e0) e1)⟩ hav
  · cases e0 : c 170 with
    | true =>
      cases e1 : c 152 with
      | true =>
        exact h2 c ⟨(0x4000118001300000000000000000000000000000000, 0x66002c00000000000000000000000000000000), by decide, (insertBit (insertBit hr e0) e1), hb⟩ hav
      | false =>
        cases e2 : c 180 with
        | true =>
          exact h2 c ⟨(0x1004000018001300000000000000000000000000000000, 0x166002c00000000000000000000000000000000), by decide, (insertBit (insertBit hr e0) e2), (insertBit hb e1)⟩ hav
        | false =>
          cases e3 : c 173 with
          | true =>
            exact h2 c ⟨(0x24000018001300000000000000000000000000000000, 0x1000000166002c00000000000000000000000000000000), by decide, (insertBit (insertBit hr e0) e3), (insertBit (insertBit hb e1) e2)⟩ hav
          | false =>
            cases e4 : c 187 with
            | true =>
              exact h2 c ⟨(0x80004000018001300000000000000000000000000000000, 0x1020000166002c00000000000000000000000000000000), by decide, (insertBit (insertBit hr e0) e4), (insertBit (insertBit (insertBit hb e1) e2) e3)⟩ hav
            | false =>
              cases e5 : c 194 with
              | true =>
                exact h2 c ⟨(0x4000004000018001300000000000000000000000000000000, 0x81020000166002c00000000000000000000000000000000), by decide, (insertBit (insertBit hr e0) e5), (insertBit (insertBit (insertBit (insertBit hb e1) e2) e3) e4)⟩ hav
              | false =>
                cases e6 : c 201 with
                | true =>
                  exact h2 c ⟨(0x200000004000018001300000000000000000000000000000000, 0x4081020000166002c00000000000000000000000000000000), by decide, (insertBit (insertBit hr e0) e6), (insertBit (insertBit (insertBit (insertBit (insertBit hb e1) e2) e3) e4) e5)⟩ hav
                | false =>
                  exact h3 c ⟨(0x4000018001300000000000000000000000000000000, 0x204081020000166002c00000000000000000000000000000000), by decide, (insertBit hr e0), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb e1) e2) e3) e4) e5) e6)⟩ hav
    | false =>
      exact h3 c ⟨(0x18001300000000000000000000000000000000, 0x4000066002c00000000000000000000000000000000), by decide, hr, (insertBit hb e0)⟩ hav
  · cases e0 : c 157 with
    | true =>
      exact h3 c ⟨(0x3024000d00000000000000000000000000000000, 0x5a003200000000000000000000000000000000), by decide, (insertBit hr e0), hb⟩ hav
    | false =>
      exact h4 c ⟨(0x1024000d00000000000000000000000000000000, 0x205a003200000000000000000000000000000000), by decide, hr, (insertBit hb e0)⟩ hav
  · exact h4 c ⟨(0x25000d00000000000000000000000000000000, 0x105a003200000000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h4 c ⟨(0x224000d00000000000000000000000000000000, 0x105b003200000000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h4 c ⟨(0x24200d00000000000000000000000000000000, 0x125b003200000000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h4 c ⟨(0x24008d00000000000000000000000000000000, 0x125b203200000000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h4 c ⟨(0x8024000d08000000000000000000000000000000, 0x125b20b200000000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h4 c ⟨(0x200024000d08000000000000000000000000000000, 0x925b20b200000000000000000000000000000000), by decide, hr, hb⟩ hav

end

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1
