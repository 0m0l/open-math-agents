import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the early central agreements by the distance `p.1` of the first pair `110 + p.1, 127 - p.1`
of equal colours, the word `p.2.1` of the earlier cells and the common colour `p.2.2`.
Reflection of the board makes cell 110 red when `0 < p.1`. Words with a red progression inside the
central window are excluded by a finite check.
-/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1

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

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
/-- Every central word with cell 110 red is listed or contains a red progression. -/
private theorem table : ∀ i : Fin 6, ∀ w : Fin 32, ∀ b : Bool, 0 < i.val → w.val < 2 ^ i.val →
    w.val % 2 = 1 → (b = false ∨ i.val < 4) →
    (i.val, w.val, b) ∈ ([(5, 5, false), (5, 9, false), (5, 11, false), (5, 13, false), (5, 19, false), (5, 25, false), (5, 27, false), (4, 3, false),
       (4, 5, false), (4, 9, false), (4, 11, false), (4, 13, false), (3, 3, true), (3, 5, true), (2, 1, true)] : List (ℕ × ℕ × Bool)) ∨
    (i.val, w.val, b) ∈ ([(1, 1, true)] : List (ℕ × ℕ × Bool)) ∨
    (i.val, w.val, b) ∈ ([(3, 1, false), (3, 3, false), (3, 5, false)] : List (ℕ × ℕ × Bool)) ∨
    (i.val, w.val, b) ∈ ([(2, 1, false), (2, 3, false), (1, 1, false), (0, 0, true), (0, 0, false)] : List (ℕ × ℕ × Bool)) ∨
    ∃ a : Fin 18, ∃ d : Fin 9, 0 < d.val ∧ ∀ t : Fin 3,
      (a.val + t.val * d.val = i.val ∧ b = true) ∨
      (a.val + t.val * d.val = 17 - i.val ∧ b = true) ∨
      (a.val + t.val * d.val < i.val ∧ w.val.testBit (a.val + t.val * d.val) = true) ∨
      (17 - i.val < a.val + t.val * d.val ∧ a.val + t.val * d.val ≤ 17 ∧
        (!(w.val.testBit (17 - (a.val + t.val * d.val)))) = true) := by
  decide +kernel

/-- Blue first agreement at distance 5 or 4, or red first agreement at distance 3 or 2. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(5, 5, false), (5, 9, false), (5, 11, false), (5, 13, false), (5, 19, false), (5, 25, false),
       (5, 27, false), (4, 3, false), (4, 5, false), (4, 9, false), (4, 11, false), (4, 13, false),
       (3, 3, true), (3, 5, true), (2, 1, true)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- Red first agreement at distance 1. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, true)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- Blue first agreement at distance 3. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 1, false), (3, 3, false), (3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- Residual: blue first agreement at distance at most 2, or red agreement of the pair 110, 127.
For distance 0 the board is oriented by the neighbours of its two endpoints. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 1, false), (2, 3, false), (1, 1, false), (0, 0, true), (0, 0, false)] : List (ℕ × ℕ × Bool)),
      (p.1 = 0 → c 1 = true → c 236 = true) →
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1.H4 := by
  intro h1 h2 h3 h4
  have oriented : ∀ (c : ℕ → Bool)
      (c0 : c 0 = true) (c1 : c 237 = true)
      (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
      (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
      (i w : ℕ) (b : Bool) (hi : 0 < i) (hw : w < 2 ^ i) (odd : w % 2 = 1)
      (ht : if b then i < 4 else i < 6) (hl : c (110 + i) = b) (hrt : c (127 - i) = b)
      (hp : ∀ j < i, c (110 + j) = w.testBit j ∧ c (127 - j) = !(w.testBit j)), False := by
    intro c c0 c1 hr hb i w b hi hw odd ht hl hrt hp
    have hi6 : i < 6 := by cases b <;> simp at ht <;> omega
    have hw32 : w < 32 := lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega : i ≤ 5))
    rcases table ⟨i, hi6⟩ ⟨w, hw32⟩ b hi hw odd
        (by cases b <;> simp at ht ⊢; exact ht) with h | h | h | h | ⟨a, d, hd, h⟩
    · exact h1 c c0 c1 hr hb _ h hl hrt hp
    · exact h2 c c0 c1 hr hb _ h hl hrt hp
    · exact h3 c c0 c1 hr hb _ h hl hrt hp
    · exact h4 c c0 c1 hr hb _ h (fun e => absurd e (by change i ≠ 0; omega)) hl hrt hp
    · apply hr (110 + a.val) d.val hd (by omega)
      intro t
      rw [Nat.add_assoc]
      have h' := h t
      generalize a.val + t.val * d.val = x at h' ⊢
      rcases h' with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, z⟩ | ⟨e, e', z⟩
      · rw [e]
        exact hl
      · rw [e, show 110 + (17 - i) = 127 - i by omega]
        exact hrt
      · exact (hp x e).1.trans z
      · have hx := (hp (17 - x) (by change 17 - i < x at e; omega)).2
        rw [show 127 - (17 - x) = 110 + x by omega] at hx
        exact hx.trans z
  intro c ctx _ q hq real i w b _ hw ht pat
  obtain ⟨c0, c1, hr, hb, _, _, _⟩ := ctx
  obtain ⟨r1, r2, r3⟩ := real
  obtain ⟨hl, hrt, hp⟩ := pat
  have key : ∀ q ∈ ([⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨1, 0, false⟩,
   ⟨2, 2, false⟩, ⟨2, 2, true⟩,
   ⟨3, 2, false⟩, ⟨3, 6, false⟩,
   ⟨4, 2, false⟩, ⟨4, 6, false⟩, ⟨4, 6, true⟩,
   ⟨5, 6, false⟩, ⟨5, 18, false⟩, ⟨5, 22, false⟩,
   ⟨6, 22, false⟩, ⟨6, 50, false⟩] : List (ℕ × ℕ × Bool)),
      0 < q.1 → q.2.1.testBit 0 = false := by decide +kernel
  let f : ℕ → Bool := fun x => c (Fin.ofNat 238 x)
  have edge : f 1 = true → f 236 = true := by
    intro e
    by_cases h : 0 < q.1
    · have e1 : f 1 = q.2.1.testBit 0 := (r1 0 h).1
      rw [key q hq h, e] at e1
      cases e1
    · have hz : q.1 = 0 := by omega
      rw [hz] at r2 r3
      have e2 : f 1 = q.2.2 := r2
      have e3 : f 236 = q.2.2 := r3
      rw [e3, ← e2, e]
  by_cases hi : i = 0
  · subst hi
    have hw0 : w = 0 := by simpa using hw
    subst hw0
    refine h4 f c0 c1 hr hb (0, 0, b) ?_ (fun _ => edge) hl hrt (fun j hj => absurd hj (Nat.not_lt_zero j))
    cases b <;> decide
  have hpos : 0 < i := Nat.pos_of_ne_zero hi
  have h16 : i < 6 := by cases b <;> simp at ht <;> omega
  by_cases odd : w % 2 = 1
  · exact oriented f c0 c1 hr hb i w b hpos hw odd ht hl hrt hp
  · have bits : ∀ j < i, (2 ^ i - (w + 1)).testBit j = !(w.testBit j) := by
      intro j hj
      rw [Nat.testBit_two_pow_sub_succ hw]
      simp [hj]
    have even : 2 ∣ 2 ^ i := dvd_pow_self 2 hi
    refine oriented (fun x => f (237 - x)) c1 c0 (rev_avoids (k := 3) hr)
      (rev_avoids (k := 16) hb) i (2 ^ i - (w + 1)) b hpos (by omega) (by omega) ht ?_ ?_ ?_
    · rw [show 237 - (110 + i) = 127 - i by omega]
      exact hrt
    · rw [show 237 - (127 - i) = 110 + i by omega]
      exact hl
    · intro j hj
      rw [bits j hj, Bool.not_not]
      rw [show 237 - (110 + j) = 127 - j by omega, show 237 - (127 - j) = 110 + j by omega]
      exact ⟨(hp j hj).2, (hp j hj).1⟩

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1
