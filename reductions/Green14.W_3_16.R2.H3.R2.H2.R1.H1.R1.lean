import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the first blue agreement by its distance `p.1` and the colour word `p.2.1` of the cells
110, 111, ... before it. Reflection of the board makes cell 110 red when `0 < p.1`. Words with a red
progression inside the central window 110..127 are excluded by a finite check. The window conditions
of the parent statement are not needed.
-/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1

private theorem rev_avoids {c : ℕ → Bool} {b : Bool} {k : ℕ}
    (h : ∀ a d : ℕ, 0 < d → a+(k-1)*d < 238 → ¬ ∀ t : Fin k, c (a+t.val*d) = b) :
    ∀ a d : ℕ, 0 < d → a+(k-1)*d < 238 → ¬ ∀ t : Fin k, c (237-(a+t.val*d)) = b := by
  intro a d hd ha mono
  apply h (237-(a+(k-1)*d)) d hd (by omega)
  intro t
  have ht : t.rev.val+t.val = k-1 := by
    have := t.isLt
    rw [Fin.val_rev]
    omega
  have hsum : a+t.rev.val*d+t.val*d = a+(k-1)*d := by
    rw [Nat.add_assoc, ← Nat.add_mul, ht]
  have eq : 237-(a+t.rev.val*d) = 237-(a+(k-1)*d)+t.val*d := by omega
  simpa only [eq] using mono t.rev

set_option maxHeartbeats 4000000 in
/-- Every central word with cell 110 red is listed or contains a red progression. -/
private theorem table : ∀ i : Fin 5, ∀ w : Fin 16, 0 < i.val → w.val < 2 ^ i.val → w.val % 2 = 1 →
    (i.val, w.val, false) ∈ ([(4, 3, false), (4, 5, false), (4, 9, false), (4, 11, false), (4, 13, false)] : List (ℕ × ℕ × Bool)) ∨
    (i.val, w.val, false) ∈ ([(3, 1, false), (3, 3, false), (3, 5, false)] : List (ℕ × ℕ × Bool)) ∨
    (i.val, w.val, false) ∈ ([(2, 1, false), (2, 3, false), (1, 1, false)] : List (ℕ × ℕ × Bool)) ∨
    ∃ a : Fin 18, ∃ d : Fin 9, 0 < d.val ∧ ∀ t : Fin 3,
      (a.val + t.val * d.val < i.val ∧ w.val.testBit (a.val + t.val * d.val) = true) ∨
      (17 - i.val < a.val + t.val * d.val ∧ a.val + t.val * d.val ≤ 17 ∧
        (!(w.val.testBit (17 - (a.val + t.val * d.val)))) = true) := by
  decide +kernel

/-- Blue first agreement at pair four: words of cells 110..113 without a red progression. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(4, 3, false), (4, 5, false), (4, 9, false), (4, 11, false), (4, 13, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- Blue first agreement at pair three. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 1, false), (3, 3, false), (3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- Blue first agreement at pair two or one. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 1, false), (2, 3, false), (1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- Blue agreement at pair zero, cells 110 and 127. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(0, 0, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4
  have oriented : ∀ (c : ℕ → Bool)
      (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
      (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
      (i w : ℕ) (hi : 0 < i) (hi5 : i < 5) (hw : w < 2 ^ i) (odd : w % 2 = 1)
      (hl : c (110 + i) = false) (hrt : c (127 - i) = false)
      (hp : ∀ j < i, c (110 + j) = w.testBit j ∧ c (127 - j) = !(w.testBit j)), False := by
    intro c hr hb i w hi hi5 hw odd hl hrt hp
    have hw16 : w < 16 := lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega : i ≤ 4))
    rcases table ⟨i, hi5⟩ ⟨w, hw16⟩ hi hw odd with h | h | h | ⟨a, d, hd, h⟩
    · exact h1 c hr hb _ h hl hrt hp
    · exact h2 c hr hb _ h hl hrt hp
    · exact h3 c hr hb _ h hl hrt hp
    · have hin : a.val + 2 * d.val ≤ 17 := by
        rcases h 2 with ⟨e, _⟩ | ⟨_, e, _⟩
        · change a.val + 2 * d.val < i at e
          omega
        · exact e
      apply hr (110 + a.val) d.val hd (by omega)
      intro t
      rw [Nat.add_assoc]
      have h' := h t
      generalize a.val + t.val * d.val = x at h' ⊢
      rcases h' with ⟨e, z⟩ | ⟨e, e', z⟩
      · exact (hp x e).1.trans z
      · have hx := (hp (17 - x) (by change 17 - i < x at e; omega)).2
        rw [show 127 - (17 - x) = 110 + x by omega] at hx
        exact hx.trans z
  intro c i5 hi5 hl hrt earlier avoid _
  have hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true := by
    intro a d hd ha h
    exact avoid true ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha
      (fun t ht => h ⟨t, by change t ≤ 2 at ht; omega⟩)
  have hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false := by
    intro a d hd ha h
    exact avoid false ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha
      (fun t ht => h ⟨t, by change t ≤ 15 at ht; omega⟩)
  generalize i5.val = i at hi5 hl hrt earlier
  by_cases hi : i = 0
  · subst hi
    exact h4 c hr hb (0, 0, false) (by decide) hl hrt (fun j hj => absurd hj (Nat.not_lt_zero j))
  have hpos : 0 < i := Nat.pos_of_ne_zero hi
  have hw : Nat.ofBits (fun j : Fin i => c (110 + j.val)) < 2 ^ i := Nat.ofBits_lt_two_pow _
  have hp : ∀ j < i, c (110 + j) = (Nat.ofBits (fun j : Fin i => c (110 + j.val))).testBit j ∧
      c (127 - j) = !((Nat.ofBits (fun j : Fin i => c (110 + j.val))).testBit j) := by
    intro j hj
    rw [Nat.testBit_ofBits_lt _ _ hj]
    refine ⟨rfl, ?_⟩
    have := earlier j hj
    revert this
    cases c (110 + j) <;> cases c (127 - j) <;> simp
  generalize Nat.ofBits (fun j : Fin i => c (110 + j.val)) = w at hw hp
  by_cases odd : w % 2 = 1
  · exact oriented c hr hb i w hpos hi5 hw odd hl hrt hp
  · have bits : ∀ j < i, (2 ^ i - (w + 1)).testBit j = !(w.testBit j) := by
      intro j hj
      rw [Nat.testBit_two_pow_sub_succ hw]
      simp [hj]
    have even : 2 ∣ 2 ^ i := dvd_pow_self 2 hi
    refine oriented (fun x => c (237 - x)) (rev_avoids (k := 3) hr)
      (rev_avoids (k := 16) hb) i (2 ^ i - (w + 1)) hpos hi5 (by omega) (by omega) ?_ ?_ ?_
    · rw [show 237 - (110 + i) = 127 - i by omega]
      exact hrt
    · rw [show 237 - (127 - i) = 110 + i by omega]
      exact hl
    · intro j hj
      rw [bits j hj, Bool.not_not]
      rw [show 237 - (110 + j) = 127 - j by omega, show 237 - (127 - j) = 110 + j by omega]
      exact ⟨(hp j hj).2, (hp j hj).1⟩

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1
