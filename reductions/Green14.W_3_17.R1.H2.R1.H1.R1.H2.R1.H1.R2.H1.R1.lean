import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1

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
    (∃ s ∈ [(0x810001b00000000000000000000000000000000, 0x6e002400000000000000000000000000000000),
      (0x10010001b00000000000000000000000000000000, 0x86e002400000000000000000000000000000000),
      (0x10001b00480000000000000000000000000000, 0x1086e002400000000000000000000000000000000),
      (0x20010401b00080000000000000000000000000000, 0x1086e002400400000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H2 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x10401b00080000000000000000000000000000, 0x3086e002400400000000000000000000000000000),
      (0x10001b00080000000000000000000000000000, 0x1086e402400400000000000000000000000000000),
      (0x10001b01000000000000000000000000000000, 0x1086e002400080000000000000000000000000000),
      (0x10001b00000200000000000000000000000000, 0x1086e002401080000000000000000000000000000),
      (0x4000410001b00000010000000000000000000000000, 0x1086e002401080200000000000000000000000000),
      (0x4000210001b00000010000000000000000000000000, 0x10c6e002401080200000000000000000000000000),
      (0x4002010001b00000010000000000000000000000000, 0x10e6e002401080200000000000000000000000000),
      (0x4020010001b00000010000000000000000000000000, 0x12e6e002401080200000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H3 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x4000010001b00000010000000000000000000000000, 0x32e6e002401080200000000000000000000000000),
      (0x4000010001b00000000000000000000000000000000, 0x1086e002401080210000000000000000000000000),
      (0x10001b00000000000000000000000000000000, 0x401086e002401080200000000000000000000000000),
      (0x214000b00080000000000000000000000000000, 0x6a003400000000000000000000000000000000),
      (0x4000214000b00000000000000000000000000000000, 0x6a003400080000000000000000000000000000),
      (0xa14000b00000000000000000000000000000000, 0x400006a003400080000000000000000000000000000),
      (0x214008b00000000000000000000000000000000, 0x400086a003400080000000000000000000000000000),
      (0x214100b00000000000000000000000000000000, 0x400086a00b400080000000000000000000000000000),
      (0x214000b01000000000000000000000000000000, 0x400086a10b400080000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

def H4 : Prop :=
  ∀ c : Nat → Bool,
    (∃ s ∈ [(0x214000b00000000000000000000000000000000, 0x400086a10b401080000000000000000000000000000),
      (0x94000b00000000000000000000000000000000, 0x26a003400000000000000000000000000000000),
      (0x814000b00000000000000000000000000000000, 0x2ea003400000000000000000000000000000000),
      (0x14800b00000000000000000000000000000000, 0xaea003400000000000000000000000000000000),
      (0x14200b00000000000000000000000000000000, 0xaea803400000000000000000000000000000000)],
      (∀ x : ℕ, x < 279 → s.1.testBit x = true → c x = true) ∧
       (∀ x : ℕ, x < 279 → s.2.testBit x = true → c x = false)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False

section
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4 c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · cases e0 : c 155 with
    | true =>
      exact h1 c ⟨(0x810001b00000000000000000000000000000000, 0x6e002400000000000000000000000000000000), by decide, (insertBit hr e0), hb⟩ hav
    | false =>
      cases e1 : c 160 with
      | true =>
        exact h1 c ⟨(0x10010001b00000000000000000000000000000000, 0x86e002400000000000000000000000000000000), by decide, (insertBit hr e1), (insertBit hb e0)⟩ hav
      | false =>
        cases e2 : c 115 with
        | true =>
          cases e3 : c 118 with
          | true =>
            exact h1 c ⟨(0x10001b00480000000000000000000000000000, 0x1086e002400000000000000000000000000000000), by decide, (insertBit (insertBit hr e2) e3), (insertBit (insertBit hb e0) e1)⟩ hav
          | false =>
            cases e4 : c 142 with
            | true =>
              cases e5 : c 161 with
              | true =>
                exact h1 c ⟨(0x20010401b00080000000000000000000000000000, 0x1086e002400400000000000000000000000000000), by decide, (insertBit (insertBit (insertBit hr e2) e4) e5), (insertBit (insertBit (insertBit hb e0) e1) e3)⟩ hav
              | false =>
                exact h2 c ⟨(0x10401b00080000000000000000000000000000, 0x3086e002400400000000000000000000000000000), by decide, (insertBit (insertBit hr e2) e4), (insertBit (insertBit (insertBit (insertBit hb e0) e1) e3) e5)⟩ hav
            | false =>
              exact h2 c ⟨(0x10001b00080000000000000000000000000000, 0x1086e402400400000000000000000000000000000), by decide, (insertBit hr e2), (insertBit (insertBit (insertBit (insertBit hb e0) e1) e3) e4)⟩ hav
        | false =>
          cases e3 : c 120 with
          | true =>
            exact h2 c ⟨(0x10001b01000000000000000000000000000000, 0x1086e002400080000000000000000000000000000), by decide, (insertBit hr e3), (insertBit (insertBit (insertBit hb e0) e1) e2)⟩ hav
          | false =>
            cases e4 : c 105 with
            | true =>
              exact h2 c ⟨(0x10001b00000200000000000000000000000000, 0x1086e002401080000000000000000000000000000), by decide, (insertBit hr e4), (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3)⟩ hav
            | false =>
              cases e5 : c 170 with
              | true =>
                cases e6 : c 100 with
                | true =>
                  cases e7 : c 154 with
                  | true =>
                    exact h2 c ⟨(0x4000410001b00000010000000000000000000000000, 0x1086e002401080200000000000000000000000000), by decide, (insertBit (insertBit (insertBit hr e5) e6) e7), (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e4)⟩ hav
                  | false =>
                    cases e8 : c 153 with
                    | true =>
                      exact h2 c ⟨(0x4000210001b00000010000000000000000000000000, 0x10c6e002401080200000000000000000000000000), by decide, (insertBit (insertBit (insertBit hr e5) e6) e8), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e4) e7)⟩ hav
                    | false =>
                      cases e9 : c 157 with
                      | true =>
                        exact h2 c ⟨(0x4002010001b00000010000000000000000000000000, 0x10e6e002401080200000000000000000000000000), by decide, (insertBit (insertBit (insertBit hr e5) e6) e9), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e4) e7) e8)⟩ hav
                      | false =>
                        cases e10 : c 161 with
                        | true =>
                          exact h2 c ⟨(0x4020010001b00000010000000000000000000000000, 0x12e6e002401080200000000000000000000000000), by decide, (insertBit (insertBit (insertBit hr e5) e6) e10), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e4) e7) e8) e9)⟩ hav
                        | false =>
                          exact h3 c ⟨(0x4000010001b00000010000000000000000000000000, 0x32e6e002401080200000000000000000000000000), by decide, (insertBit (insertBit hr e5) e6), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e4) e7) e8) e9) e10)⟩ hav
                | false =>
                  exact h3 c ⟨(0x4000010001b00000000000000000000000000000000, 0x1086e002401080210000000000000000000000000), by decide, (insertBit hr e5), (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e4) e6)⟩ hav
              | false =>
                exact h3 c ⟨(0x10001b00000000000000000000000000000000, 0x401086e002401080200000000000000000000000000), by decide, hr, (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e4) e5)⟩ hav
  · cases e0 : c 115 with
    | true =>
      exact h3 c ⟨(0x214000b00080000000000000000000000000000, 0x6a003400000000000000000000000000000000), by decide, (insertBit hr e0), hb⟩ hav
    | false =>
      cases e1 : c 170 with
      | true =>
        exact h3 c ⟨(0x4000214000b00000000000000000000000000000000, 0x6a003400080000000000000000000000000000), by decide, (insertBit hr e1), (insertBit hb e0)⟩ hav
      | false =>
        cases e2 : c 155 with
        | true =>
          exact h3 c ⟨(0xa14000b00000000000000000000000000000000, 0x400006a003400080000000000000000000000000000), by decide, (insertBit hr e2), (insertBit (insertBit hb e0) e1)⟩ hav
        | false =>
          cases e3 : c 135 with
          | true =>
            exact h3 c ⟨(0x214008b00000000000000000000000000000000, 0x400086a003400080000000000000000000000000000), by decide, (insertBit hr e3), (insertBit (insertBit (insertBit hb e0) e1) e2)⟩ hav
          | false =>
            cases e4 : c 140 with
            | true =>
              exact h3 c ⟨(0x214100b00000000000000000000000000000000, 0x400086a00b400080000000000000000000000000000), by decide, (insertBit hr e4), (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3)⟩ hav
            | false =>
              cases e5 : c 120 with
              | true =>
                exact h3 c ⟨(0x214000b01000000000000000000000000000000, 0x400086a10b400080000000000000000000000000000), by decide, (insertBit hr e5), (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e4)⟩ hav
              | false =>
                exact h4 c ⟨(0x214000b00000000000000000000000000000000, 0x400086a10b401080000000000000000000000000000), by decide, hr, (insertBit (insertBit (insertBit (insertBit (insertBit (insertBit hb e0) e1) e2) e3) e4) e5)⟩ hav
  · exact h4 c ⟨(0x94000b00000000000000000000000000000000, 0x26a003400000000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h4 c ⟨(0x814000b00000000000000000000000000000000, 0x2ea003400000000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h4 c ⟨(0x14800b00000000000000000000000000000000, 0xaea003400000000000000000000000000000000), by decide, hr, hb⟩ hav
  · exact h4 c ⟨(0x14200b00000000000000000000000000000000, 0xaea803400000000000000000000000000000000), by decide, hr, hb⟩ hav

end

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1
