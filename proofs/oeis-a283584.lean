import OMAStatements.S_oeis_a283584

/-! Colin Barker's generating function and recurrence for OEIS A283584 (Rule 646, x-axis from the origin to the
right edge, read in base 2). The automaton part (`q1`, `q7`, `q41`, `q8`) is copied from
the merged proofs/oeis-a283582.lean (same rule and cells, read in base 10); in base 2 the shift identity reads
a(n+8) = 2^(n+1) * (162 if n is even, 182 if n is odd) + a(n) for n >= 2. -/


-- A283584: decimal reading of the Rule 646 x-axis from the origin to the right edge. The
-- description of the cells (Sections 1 and 2) is the one proved by Qwer2077 (PR 32543) for the
-- left reading A283583, merged in open-math-agents as proofs/oeis-a283583.lean; only the final
-- evaluation changes.

open OMA.S_oeis_a283584 PowerSeries

namespace OMA.Proof_oeis_a283584

-- ============================================================================
-- Section 1: Exact two-step decimation of Rule 646 to half-scale Rule 526
-- ============================================================================

private abbrev c6 (t : ℕ) (x y : ℤ) : Bool := cell 646 t x y

private def q45 (cur : Bool) (s : ℕ) : Bool :=
  (646 : ℕ).testBit (cur.toNat + 2 * s)

private lemma q25 (t : ℕ) (x y : ℤ) :
    c6 (t + 1) x y =
      q45 (c6 t x y)
        ((c6 t (x + 1) y).toNat + (c6 t (x - 1) y).toNat +
         (c6 t x (y + 1)).toNat + (c6 t x (y - 1)).toNat) :=
  rfl

private def q35 (cur : Bool) (m : ℕ) : Bool :=
  if cur then decide (m = 0 ∨ m = 1 ∨ m = 4) else decide (m = 1)

private def u : ℕ → ℤ → ℤ → Bool
  | 0 => fun a b => decide (a = 0 ∧ b = 0)
  | k + 1 => fun a b =>
      q35 (u k a b)
        ((u k (a + 1) b).toNat + (u k (a - 1) b).toNat +
         (u k a (b + 1)).toNat + (u k a (b - 1)).toNat)

private lemma q2 (k : ℕ) (a b : ℤ) :
    u (k + 1) a b =
      q35 (u k a b)
        ((u k (a + 1) b).toNat + (u k (a - 1) b).toNat +
         (u k a (b + 1)).toNat + (u k a (b - 1)).toNat) :=
  rfl

private def q9 (k : ℕ) (x y : ℤ) : Bool :=
  if x % 2 = 0 ∧ y % 2 = 0 then u k (x / 2) (y / 2) else false

private def q10 (k : ℕ) (x y : ℤ) : Bool :=
  if x % 2 = 0 ∧ y % 2 = 0 then u k (x / 2) (y / 2)
  else if x % 2 ≠ 0 ∧ y % 2 = 0 then xor (u k ((x - 1) / 2) (y / 2)) (u k ((x + 1) / 2) (y / 2))
  else if x % 2 = 0 ∧ y % 2 ≠ 0 then xor (u k (x / 2) ((y - 1) / 2)) (u k (x / 2) ((y + 1) / 2))
  else false

private lemma q12 (k : ℕ) (a b : ℤ) : q9 k (2 * a) (2 * b) = u k a b := by
  unfold q9
  rw [if_pos (by omega), show (2 * a) / 2 = a by omega, show (2 * b) / 2 = b by omega]

private lemma q11 (k : ℕ) (a b : ℤ) : q9 k (2 * a + 1) (2 * b) = false := by
  unfold q9; rw [if_neg (by omega)]

private lemma q16 (k : ℕ) (a b : ℤ) : q9 k (2 * a) (2 * b + 1) = false := by
  unfold q9; rw [if_neg (by omega)]

private lemma q15 (k : ℕ) (a b : ℤ) : q9 k (2 * a + 1) (2 * b + 1) = false := by
  unfold q9; rw [if_neg (by omega)]

private lemma q14 (k : ℕ) (a b : ℤ) : q10 k (2 * a) (2 * b) = u k a b := by
  unfold q10
  rw [if_pos (by omega), show (2 * a) / 2 = a by omega, show (2 * b) / 2 = b by omega]

private lemma q13 (k : ℕ) (a b : ℤ) :
    q10 k (2 * a + 1) (2 * b) = xor (u k a b) (u k (a + 1) b) := by
  unfold q10
  rw [if_neg (by omega), if_pos (by omega),
      show (2 * a + 1 - 1) / 2 = a by omega,
      show (2 * a + 1 + 1) / 2 = a + 1 by omega,
      show (2 * b) / 2 = b by omega]

private lemma q18 (k : ℕ) (a b : ℤ) :
    q10 k (2 * a) (2 * b + 1) = xor (u k a b) (u k a (b + 1)) := by
  unfold q10
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show (2 * a) / 2 = a by omega,
      show (2 * b + 1 - 1) / 2 = b by omega,
      show (2 * b + 1 + 1) / 2 = b + 1 by omega]

private lemma q17 (k : ℕ) (a b : ℤ) : q10 k (2 * a + 1) (2 * b + 1) = false := by
  unfold q10
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private lemma q32 (t k : ℕ) (hcur : ∀ x y : ℤ, c6 t x y = q9 k x y) (x y : ℤ) :
    c6 (t + 1) x y = q10 k x y := by
  rw [q25, hcur, hcur, hcur, hcur, hcur]
  set a := x / 2
  set b := y / 2
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
  · have hx' : x = 2 * a := by omega
    have hy' : y = 2 * b := by omega
    rw [hx', hy', q14, q12,
        show 2 * a - 1 = 2 * (a - 1) + 1 by ring,
        show 2 * b - 1 = 2 * (b - 1) + 1 by ring,
        q11, q11, q16, q16]
    cases u k a b <;> decide
  · have hx' : x = 2 * a := by omega
    have hy' : y = 2 * b + 1 := by omega
    rw [hx', hy', q18, q16,
        show 2 * a - 1 = 2 * (a - 1) + 1 by ring,
        show 2 * b + 1 + 1 = 2 * (b + 1) by ring,
        show 2 * b + 1 - 1 = 2 * b by ring,
        q15, q15, q12, q12]
    cases u k a b <;> cases u k a (b + 1) <;> decide
  · have hx' : x = 2 * a + 1 := by omega
    have hy' : y = 2 * b := by omega
    rw [hx', hy', q13, q11,
        show 2 * a + 1 + 1 = 2 * (a + 1) by ring,
        show 2 * a + 1 - 1 = 2 * a by ring,
        show 2 * b - 1 = 2 * (b - 1) + 1 by ring,
        q12, q12, q15, q15]
    cases u k a b <;> cases u k (a + 1) b <;> decide
  · have hx' : x = 2 * a + 1 := by omega
    have hy' : y = 2 * b + 1 := by omega
    rw [hx', hy', q17, q15,
        show 2 * a + 1 + 1 = 2 * (a + 1) by ring,
        show 2 * a + 1 - 1 = 2 * a by ring,
        show 2 * b + 1 + 1 = 2 * (b + 1) by ring,
        show 2 * b + 1 - 1 = 2 * b by ring,
        q16, q16, q11, q11]
    decide

private lemma q40 (t k : ℕ) (hcur : ∀ x y : ℤ, c6 t x y = q10 k x y) (x y : ℤ) :
    c6 (t + 1) x y = q9 (k + 1) x y := by
  rw [q25, hcur, hcur, hcur, hcur, hcur]
  set a := x / 2
  set b := y / 2
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
  · have hx' : x = 2 * a := by omega
    have hy' : y = 2 * b := by omega
    rw [hx', hy', q12, q2, q14,
        show 2 * a - 1 = 2 * (a - 1) + 1 by ring,
        show 2 * b - 1 = 2 * (b - 1) + 1 by ring,
        q13, q13, q18, q18,
        show a - 1 + 1 = a by ring, show b - 1 + 1 = b by ring]
    cases u k a b <;> cases u k (a + 1) b <;> cases u k (a - 1) b <;>
      cases u k a (b + 1) <;> cases u k a (b - 1) <;> decide
  · have hx' : x = 2 * a := by omega
    have hy' : y = 2 * b + 1 := by omega
    rw [hx', hy', q16, q18,
        show 2 * a - 1 = 2 * (a - 1) + 1 by ring,
        show 2 * b + 1 + 1 = 2 * (b + 1) by ring,
        show 2 * b + 1 - 1 = 2 * b by ring,
        q17, q17, q14, q14]
    cases u k a b <;> cases u k a (b + 1) <;> decide
  · have hx' : x = 2 * a + 1 := by omega
    have hy' : y = 2 * b := by omega
    rw [hx', hy', q11, q13,
        show 2 * a + 1 + 1 = 2 * (a + 1) by ring,
        show 2 * a + 1 - 1 = 2 * a by ring,
        show 2 * b - 1 = 2 * (b - 1) + 1 by ring,
        q14, q14, q17, q17]
    cases u k a b <;> cases u k (a + 1) b <;> decide
  · have hx' : x = 2 * a + 1 := by omega
    have hy' : y = 2 * b + 1 := by omega
    rw [hx', hy', q15, q17,
        show 2 * a + 1 + 1 = 2 * (a + 1) by ring,
        show 2 * a + 1 - 1 = 2 * a by ring,
        show 2 * b + 1 + 1 = 2 * (b + 1) by ring,
        show 2 * b + 1 - 1 = 2 * b by ring,
        q18, q18, q13, q13]
    cases u k a b <;> cases u k (a + 1) b <;> cases u k a (b + 1) <;>
      cases u k (a + 1) (b + 1) <;> decide

private lemma q36 (k : ℕ) (x y : ℤ) : c6 (2 * k) x y = q9 k x y := by
  induction k generalizing x y with
  | zero =>
    unfold q9
    by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
    · rw [if_pos ⟨hx, hy⟩]; simp only [c6, cell, u]
      apply decide_eq_decide.mpr; omega
    · rw [if_neg (by omega)]; simp only [c6, cell, decide_eq_false_iff_not]; omega
    · rw [if_neg (by omega)]; simp only [c6, cell, decide_eq_false_iff_not]; omega
    · rw [if_neg (by omega)]; simp only [c6, cell, decide_eq_false_iff_not]; omega
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    exact q40 (2 * k + 1) k (q32 (2 * k) k ih) x y

private lemma q47 (k : ℕ) (x y : ℤ) : c6 (2 * k + 1) x y = q10 k x y :=
  q32 (2 * k) k (q36 k) x y

private lemma q21 (k : ℕ) (a b : ℤ) : u k (-a) b = u k a b := by
  induction k generalizing a b with
  | zero => simp [u]
  | succ k ih =>
    rw [q2, q2, show -a + 1 = -(a - 1) by ring, show -a - 1 = -(a + 1) by ring,
        ih a b, ih (a - 1) b, ih (a + 1) b, ih a (b + 1), ih a (b - 1)]
    congr 1; omega

private lemma q28 (k : ℕ) (a b : ℤ) : u k a (-b) = u k a b := by
  induction k generalizing a b with
  | zero => simp [u]
  | succ k ih =>
    rw [q2, q2, show -b + 1 = -(b - 1) by ring, show -b - 1 = -(b + 1) by ring,
        ih a b, ih (a + 1) b, ih (a - 1) b, ih a (b - 1), ih a (b + 1)]
    congr 1; omega

private lemma q46 (k : ℕ) (a b : ℤ) : u k b a = u k a b := by
  induction k generalizing a b with
  | zero =>
    simp only [u]; apply decide_eq_decide.mpr; tauto
  | succ k ih =>
    rw [q2, q2, ih a b, ih (a + 1) b, ih (a - 1) b, ih a (b + 1), ih a (b - 1)]
    congr 1; omega

private lemma q37 (k : ℕ) (a b : ℤ) : u k |a| |b| = u k a b := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
  · rw [abs_of_nonneg ha, abs_of_neg hb, q28]
  · rw [abs_of_neg ha, abs_of_nonneg hb, q21]
  · rw [abs_of_neg ha, abs_of_neg hb, q21, q28]

private lemma q0 (k : ℕ) (a b : ℤ) (h : (k : ℤ) < |a| + |b|) : u k a b = false := by
  induction k generalizing a b with
  | zero =>
    simp only [u, decide_eq_false_iff_not]
    rintro ⟨rfl, rfl⟩; simp at h
  | succ k ih =>
    rw [q2, ih a b (by omega),
        ih (a + 1) b (by simp only [abs_eq_max_neg] at h ⊢; omega),
        ih (a - 1) b (by simp only [abs_eq_max_neg] at h ⊢; omega),
        ih a (b + 1) (by simp only [abs_eq_max_neg] at h ⊢; omega),
        ih a (b - 1) (by simp only [abs_eq_max_neg] at h ⊢; omega)]
    decide

private lemma q33 (k : ℕ) : u k (k : ℤ) 0 = true := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [q2]
    have hC : u k ((k + 1 : ℕ) : ℤ) 0 = false :=
      q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
    have hE : u k (((k + 1 : ℕ) : ℤ) + 1) 0 = false :=
      q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
    have hN : u k ((k + 1 : ℕ) : ℤ) 1 = false :=
      q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
    have hS : u k ((k + 1 : ℕ) : ℤ) (-1) = false :=
      q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
    have hW : u k (((k + 1 : ℕ) : ℤ) - 1) 0 = true := by
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring]; exact ih
    simp only [zero_add, zero_sub]
    rw [hC, hE, hW, hN, hS]; decide

private lemma q27 (k : ℕ) :
    ∀ a b : ℕ, a + b = k → u k (a : ℤ) (b : ℤ) = decide (Nat.choose k b % 2 = 1) := by
  induction k with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; decide
  | succ k ih =>
    intro a b hab
    by_cases hb0 : b = 0
    · subst hb0
      have ha : a = k + 1 := by omega
      subst ha; simp only [Nat.cast_zero]; rw [q33, Nat.choose_zero_right]; decide
    · by_cases ha0 : a = 0
      · subst ha0
        have hb : b = k + 1 := by omega
        subst hb; simp only [Nat.cast_zero]; rw [q46, q33, Nat.choose_self]; decide
      · rw [q2]
        have hC : u k (a : ℤ) (b : ℤ) = false :=
          q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
        have hE : u k ((a : ℤ) + 1) (b : ℤ) = false :=
          q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
        have hN : u k (a : ℤ) ((b : ℤ) + 1) = false :=
          q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
        have hW : u k ((a : ℤ) - 1) (b : ℤ) = decide (Nat.choose k b % 2 = 1) := by
          rw [show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega]
          exact ih (a - 1) b (by omega)
        have hS : u k (a : ℤ) ((b : ℤ) - 1) = decide (Nat.choose k (b - 1) % 2 = 1) := by
          rw [show (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) by omega]
          exact ih a (b - 1) (by omega)
        rw [hC, hE, hW, hN, hS]
        have hch : Nat.choose (k + 1) b = Nat.choose k (b - 1) + Nat.choose k b := by
          have h := Nat.choose_succ_succ k (b - 1)
          rwa [show (b - 1).succ = b by omega] at h
        rw [hch]
        by_cases p1 : Nat.choose k (b - 1) % 2 = 1 <;> by_cases p2 : Nat.choose k b % 2 = 1
        · have h12 : (Nat.choose k (b - 1) + Nat.choose k b) % 2 ≠ 1 := by omega
          simp [p1, p2, h12]; decide
        · have h12 : (Nat.choose k (b - 1) + Nat.choose k b) % 2 = 1 := by omega
          simp [p1, p2, h12]; decide
        · have h12 : (Nat.choose k (b - 1) + Nat.choose k b) % 2 = 1 := by omega
          simp [p1, p2, h12]; decide
        · have h12 : (Nat.choose k (b - 1) + Nat.choose k b) % 2 ≠ 1 := by omega
          simp [p1, p2, h12]; decide

private lemma q30 (k : ℕ) (hk : 1 ≤ k) :
    ∀ a b : ℕ, a + b = k - 1 → u k (a : ℤ) (b : ℤ) = decide (Nat.choose (k - 1) b % 2 = 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro a b hab
    by_cases hk0 : k = 0
    · subst hk0
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb; decide
    · have hk1 : 1 ≤ k := by omega
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hab ⊢
      rw [q2]
      have hC : u k (a : ℤ) (b : ℤ) = decide (Nat.choose k b % 2 = 1) := q27 k a b hab
      have hE : u k ((a : ℤ) + 1) (b : ℤ) = false :=
        q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
      have hN : u k (a : ℤ) ((b : ℤ) + 1) = false :=
        q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
      by_cases hb0 : b = 0
      · subst hb0
        have ha : a = k := by omega
        rw [ha] at hC hE hN ⊢
        have hW : u k ((k : ℤ) - 1) 0 = true := by
          have hW' := ih hk1 (k - 1) 0 (by omega)
          simp only [Nat.cast_zero, Nat.choose_zero_right] at hW'
          rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, hW']; decide
        have hS : u k (k : ℤ) (-1) = false :=
          q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
        simp only [Nat.cast_zero, zero_add, zero_sub] at hC hE hN ⊢
        rw [hC, hE, hW, hN, hS, Nat.choose_zero_right]; decide
      · by_cases ha0 : a = 0
        · subst ha0
          have hb : b = k := by omega
          rw [hb] at hC hE hN ⊢
          have hW : u k (-1) (k : ℤ) = false :=
            q0 k _ _ (by simp only [abs_eq_max_neg]; omega)
          have hS : u k 0 ((k : ℤ) - 1) = true := by
            have hS' := ih hk1 0 (k - 1) (by omega)
            simp only [Nat.cast_zero, Nat.choose_self] at hS'
            rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, hS']; decide
          simp only [Nat.cast_zero, zero_add, zero_sub] at hC hE hN ⊢
          rw [hC, hE, hW, hN, hS, Nat.choose_self]; decide
        · have hW : u k ((a : ℤ) - 1) (b : ℤ) = decide (Nat.choose (k - 1) b % 2 = 1) := by
            rw [show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega]
            exact ih hk1 (a - 1) b (by omega)
          have hS : u k (a : ℤ) ((b : ℤ) - 1) = decide (Nat.choose (k - 1) (b - 1) % 2 = 1) := by
            rw [show (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) by omega]
            exact ih hk1 a (b - 1) (by omega)
          rw [hC, hE, hW, hN, hS]
          have hch : Nat.choose k b = Nat.choose (k - 1) (b - 1) + Nat.choose (k - 1) b := by
            have h := Nat.choose_succ_succ (k - 1) (b - 1)
            rwa [show (k - 1).succ = k by omega, show (b - 1).succ = b by omega] at h
          rw [hch]
          by_cases p1 : Nat.choose (k - 1) (b - 1) % 2 = 1 <;>
            by_cases p2 : Nat.choose (k - 1) b % 2 = 1
          · have h12 : (Nat.choose (k - 1) (b - 1) + Nat.choose (k - 1) b) % 2 ≠ 1 := by omega
            simp [p1, p2, h12]; decide
          · have h12 : (Nat.choose (k - 1) (b - 1) + Nat.choose (k - 1) b) % 2 = 1 := by omega
            simp [p1, p2, h12]; decide
          · have h12 : (Nat.choose (k - 1) (b - 1) + Nat.choose (k - 1) b) % 2 = 1 := by omega
            simp [p1, p2, h12]; decide
          · have h12 : (Nat.choose (k - 1) (b - 1) + Nat.choose (k - 1) b) % 2 ≠ 1 := by omega
            simp [p1, p2, h12]; decide

private lemma q38 (m : ℕ) :
    Nat.choose m 2 % 2 = if m % 4 = 2 ∨ m % 4 = 3 then 1 else 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := Nat.choose_succ_succ m 1
    rw [show Nat.succ 1 = 2 from rfl, Nat.choose_one_right] at h
    rw [h]
    split_ifs at ih ⊢ <;> omega

private lemma q29 (m : ℕ) :
    Nat.choose m 3 % 2 = if m % 4 = 3 then 1 else 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := Nat.choose_succ_succ m 2
    rw [show Nat.succ 2 = 3 from rfl] at h
    rw [h]
    have h2 := q38 m
    split_ifs at h2 ih ⊢ <;> omega

-- ============================================================================
-- Section 3: Exact closed form on the strip b in {0, 1, 2} (firewall at b = 2)
-- ============================================================================

private def g3 (a b : ℤ) : Bool :=
  let x := |a|
  let y := |b|
  decide ((x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨
    (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2))

private def g4 (a b : ℤ) : Bool :=
  let x := |a|
  let y := |b|
  decide ((x = 0 ∧ y = 0) ∨ (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) ∨
    (x = 4 ∧ y = 0) ∨ (x = 0 ∧ y = 4) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2))

private lemma q20 (a b : ℤ) : u 3 a b = g3 a b := by
  by_cases hgt : 3 < |a| + |b|
  · rw [q0 3 a b hgt]
    unfold g3; dsimp only; symm; rw [decide_eq_false_iff_not]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  · rw [← q37 3 a b]
    have hg : g3 a b = g3 |a| |b| := by unfold g3; simp
    rw [hg]
    set x := |a|
    set y := |b|
    have hx1 : 0 ≤ x := abs_nonneg a
    have hx2 : x ≤ 3 := by have := abs_nonneg b; omega
    have hy1 : 0 ≤ y := abs_nonneg b
    have hy2 : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> decide

private lemma q4 (a b : ℤ) : u 4 a b = g4 a b := by
  by_cases hgt : 4 < |a| + |b|
  · rw [q0 4 a b hgt]
    unfold g4; dsimp only; symm; rw [decide_eq_false_iff_not]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  · rw [← q37 4 a b]
    have hg : g4 a b = g4 |a| |b| := by unfold g4; simp
    rw [hg, q2, q20, q20, q20, q20, q20]
    set x := |a|
    set y := |b|
    have hx1 : 0 ≤ x := abs_nonneg a
    have hx2 : x ≤ 4 := by have := abs_nonneg b; omega
    have hy1 : 0 ≤ y := abs_nonneg b
    have hy2 : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> decide

private def f0 (k a : ℕ) : Bool :=
  if k < a then false
  else if a = k ∨ a = k - 1 then true
  else if a = k - 2 then decide (k % 4 = 1 ∨ k % 4 = 2)
  else if a = k - 3 then decide (k % 4 = 2 ∨ k % 4 = 3)
  else decide (a % 4 ≠ 2)

private def f1 (k a : ℕ) : Bool :=
  if k ≤ a then false
  else if a = k - 1 then decide (k % 2 = 1)
  else if a = k - 2 then decide (k % 2 = 0)
  else if a = k - 3 then decide (k % 4 = 1)
  else if a = k - 4 then decide (k % 4 = 2)
  else decide (a % 2 = 0)

private def f2 (k a : ℕ) : Bool :=
  if k - 1 ≤ a then false
  else if a = k - 2 then decide (k % 4 = 2 ∨ k % 4 = 3)
  else if a = k - 3 then decide (k % 4 = 3 ∨ k % 4 = 0)
  else decide (a % 2 = 1)

private lemma q3 (k a : ℕ) (h : a + 4 ≤ k) : f0 k a = decide (a % 4 ≠ 2) := by
  unfold f0; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private lemma q6 (k a : ℕ) (h : a + 5 ≤ k) : f1 k a = decide (a % 2 = 0) := by
  unfold f1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private lemma q5 (k a : ℕ) (h : a + 4 ≤ k) : f2 k a = decide (a % 2 = 1) := by
  unfold f2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private lemma q42 :
    (∀ a : ℕ, u 5 (a : ℤ) 0 = f0 5 a) ∧
    (∀ a : ℕ, u 5 (a : ℤ) 1 = f1 5 a) ∧
    (∀ a : ℕ, u 5 (a : ℤ) 2 = f2 5 a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    by_cases h : 5 < a
    · rw [q0 5 _ _ (by simp; omega)]; unfold f0; rw [if_pos h]
    · rw [q2, q4, q4, q4, q4, q4]
      have ha : a ≤ 5 := by omega
      interval_cases a <;> decide
  · intro a
    by_cases h : 5 ≤ a
    · rw [q0 5 _ _ (by simp; omega)]; unfold f1; rw [if_pos h]
    · rw [q2, q4, q4, q4, q4, q4]
      have ha : a ≤ 4 := by omega
      interval_cases a <;> decide
  · intro a
    by_cases h : 4 ≤ a
    · rw [q0 5 _ _ (by simp; omega)]; unfold f2; rw [if_pos h]
    · rw [q2, q4, q4, q4, q4, q4]
      have ha : a ≤ 3 := by omega
      interval_cases a <;> decide

private lemma q23 (k d : ℕ) (hk : 6 ≤ k) (hd : d ≤ 7) :
    f0 k (k + d - 6) = f0 (8 + k % 4) (8 + k % 4 + d - 6) := by
  have hmod : (8 + k % 4) % 4 = k % 4 := by omega
  interval_cases d
  · rw [q3 k _ (by omega), q3 _ _ (by omega)]; apply decide_eq_decide.mpr; omega
  · rw [q3 k _ (by omega), q3 _ _ (by omega)]; apply decide_eq_decide.mpr; omega
  · rw [q3 k _ (by omega), q3 _ _ (by omega)]; apply decide_eq_decide.mpr; omega
  · unfold f0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hmod]
  · unfold f0
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega), hmod]
  · unfold f0
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  · unfold f0
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  · unfold f0
    rw [if_pos (by omega), if_pos (by omega)]

private lemma q19 (k d : ℕ) (hk : 6 ≤ k) (hd : d ≤ 7) :
    f1 k (k + d - 6) = f1 (8 + k % 4) (8 + k % 4 + d - 6) := by
  have hmod2 : (8 + k % 4) % 2 = k % 2 := by omega
  have hmod4 : (8 + k % 4) % 4 = k % 4 := by omega
  interval_cases d
  · rw [q6 k _ (by omega), q6 _ _ (by omega)]; apply decide_eq_decide.mpr; omega
  · rw [q6 k _ (by omega), q6 _ _ (by omega)]; apply decide_eq_decide.mpr; omega
  · unfold f1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hmod4]
  · unfold f1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hmod4]
  · unfold f1
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega), hmod2]
  · unfold f1
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), hmod2]
  · unfold f1
    rw [if_pos (by omega), if_pos (by omega)]
  · unfold f1
    rw [if_pos (by omega), if_pos (by omega)]

private lemma q22 (k d : ℕ) (hk : 6 ≤ k) (hd : d ≤ 7) :
    f2 k (k + d - 6) = f2 (8 + k % 4) (8 + k % 4 + d - 6) := by
  have hmod4 : (8 + k % 4) % 4 = k % 4 := by omega
  interval_cases d
  · rw [q5 k _ (by omega), q5 _ _ (by omega)]; apply decide_eq_decide.mpr; omega
  · rw [q5 k _ (by omega), q5 _ _ (by omega)]; apply decide_eq_decide.mpr; omega
  · rw [q5 k _ (by omega), q5 _ _ (by omega)]; apply decide_eq_decide.mpr; omega
  · unfold f2
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega), hmod4]
  · unfold f2
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), hmod4]
  · unfold f2
    rw [if_pos (by omega), if_pos (by omega)]
  · unfold f2
    rw [if_pos (by omega), if_pos (by omega)]
  · unfold f2
    rw [if_pos (by omega), if_pos (by omega)]

private lemma q44 (k : ℕ) (hk : 5 ≤ k) :
    (∀ a : ℕ, u k (a : ℤ) 0 = f0 k a) ∧
    (∀ a : ℕ, u k (a : ℤ) 1 = f1 k a) ∧
    (∀ a : ℕ, u k (a : ℤ) 2 = f2 k a) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk4 : k = 4
    · subst hk4; exact q42
    · have hk5 : 5 ≤ k := by omega
      obtain ⟨ih0, ih1, ih2⟩ := ih hk5
      refine ⟨?_, ?_, ?_⟩
      · -- Row b = 0
        intro a
        by_cases hgt : k + 1 < a
        · rw [q0 (k + 1) _ _ (by simp; omega)]; unfold f0; rw [if_pos hgt]
        · rw [q2]
          simp only [zero_add, zero_sub]
          rw [q28 k (a : ℤ) 1]
          by_cases ha0 : a = 0
          · subst ha0
            simp only [Nat.cast_zero, zero_add, zero_sub]
            rw [q21 k 1 0,
                show u k 0 0 = f0 k 0 from by simpa using ih0 0,
                show u k 1 0 = f0 k 1 from by simpa using ih0 1,
                show u k 0 1 = f1 k 0 from by simpa using ih1 0,
                q3 k 0 (by omega), q3 k 1 (by omega),
                q6 k 0 (by omega), q3 (k + 1) 0 (by omega)]
            decide
          · rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
                show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega,
                ih0 a, ih0 (a + 1), ih0 (a - 1), ih1 a]
            by_cases hint : a + 5 ≤ k
            · rw [q3 k a (by omega), q3 k (a + 1) (by omega),
                  q3 k (a - 1) (by omega), q6 k a (by omega),
                  q3 (k + 1) a (by omega)]
              set r := a % 4
              have hr : r < 4 := Nat.mod_lt a (by omega)
              have h1 : (a + 1) % 4 = (r + 1) % 4 := by omega
              have h2 : (a - 1) % 4 = (r + 3) % 4 := by omega
              have h3 : a % 2 = r % 2 := by omega
              rw [h1, h2, h3]
              interval_cases r <;> decide
            · by_cases hk5' : k = 5
              · subst hk5'
                have ha1 : 1 ≤ a := by omega
                have ha2 : a ≤ 6 := by omega
                interval_cases a <;> decide
              · have hk6 : 6 ≤ k := by omega
                set d := a + 6 - k
                have hd1 : 1 ≤ d := by omega
                have hd2 : d ≤ 7 := by omega
                have ha_eq : a = k + d - 6 := by omega
                rw [ha_eq,
                    show k + d - 6 + 1 = k + (d + 1) - 6 by omega,
                    show k + d - 6 - 1 = k + (d - 1) - 6 by omega]
                have hnext_eq : f0 (k + 1) (k + d - 6) =
                    f0 (8 + (k + 1) % 4) (8 + (k + 1) % 4 + (d - 1) - 6) := by
                  conv_lhs => rw [show k + d - 6 = (k + 1) + (d - 1) - 6 by omega]
                  exact q23 (k + 1) (d - 1) (by omega) (by omega)
                rw [hnext_eq, q23 k d hk6 (by omega), q23 k (d - 1) hk6 (by omega),
                    q19 k d hk6 (by omega)]
                have hp1 : f0 k (k + (d + 1) - 6) =
                    if d = 7 then false else f0 (8 + k % 4) (8 + k % 4 + (d + 1) - 6) := by
                  by_cases hd7 : d = 7
                  · rw [hd7, if_pos rfl]; unfold f0; rw [if_pos (by omega)]
                  · rw [if_neg hd7]; exact q23 k (d + 1) hk6 (by omega)
                rw [hp1]
                set rk := k % 4
                have hrk : rk < 4 := Nat.mod_lt k (by omega)
                have hrk1 : (k + 1) % 4 = (rk + 1) % 4 := by omega
                rw [hrk1]
                interval_cases d <;> interval_cases rk <;> decide
      · -- Row b = 1
        intro a
        by_cases hgt : k + 1 ≤ a
        · rw [q0 (k + 1) _ _ (by simp; omega)]; unfold f1; rw [if_pos hgt]
        · rw [q2]
          by_cases ha0 : a = 0
          · subst ha0
            simp only [Nat.cast_zero, zero_add, zero_sub]
            rw [q21 k 1 1, show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
                show u k 0 1 = f1 k 0 from by simpa using ih1 0,
                show u k 1 1 = f1 k 1 from by simpa using ih1 1,
                show u k 0 2 = f2 k 0 from by simpa using ih2 0,
                show u k 0 0 = f0 k 0 from by simpa using ih0 0,
                q6 k 0 (by omega), q5 k 0 (by omega),
                q3 k 0 (by omega), q6 (k + 1) 0 (by omega)]
            by_cases hk5' : k = 5
            · subst hk5'; decide
            · rw [q6 k 1 (by omega)]; decide
          · rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
                show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega,
                show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
                ih1 a, ih1 (a + 1), ih1 (a - 1), ih2 a, ih0 a]
            by_cases hint : a + 6 ≤ k
            · rw [q6 k a (by omega), q6 k (a + 1) (by omega),
                  q6 k (a - 1) (by omega), q5 k a (by omega),
                  q3 k a (by omega), q6 (k + 1) a (by omega)]
              set r := a % 4
              have hr : r < 4 := Nat.mod_lt a (by omega)
              have h1 : (a + 1) % 2 = (r + 1) % 2 := by omega
              have h2 : (a - 1) % 2 = (r + 1) % 2 := by omega
              have h3 : a % 2 = r % 2 := by omega
              rw [h1, h2, h3]
              interval_cases r <;> decide
            · by_cases hk5' : k = 5
              · subst hk5'
                have ha1 : 1 ≤ a := by omega
                have ha2 : a ≤ 5 := by omega
                interval_cases a <;> decide
              · have hk6 : 6 ≤ k := by omega
                set d := a + 6 - k
                have hd1 : 1 ≤ d := by omega
                have hd2 : d ≤ 6 := by omega
                have ha_eq : a = k + d - 6 := by omega
                rw [ha_eq,
                    show k + d - 6 + 1 = k + (d + 1) - 6 by omega,
                    show k + d - 6 - 1 = k + (d - 1) - 6 by omega]
                have hnext_eq : f1 (k + 1) (k + d - 6) =
                    f1 (8 + (k + 1) % 4) (8 + (k + 1) % 4 + (d - 1) - 6) := by
                  conv_lhs => rw [show k + d - 6 = (k + 1) + (d - 1) - 6 by omega]
                  exact q19 (k + 1) (d - 1) (by omega) (by omega)
                rw [hnext_eq, q19 k d hk6 (by omega), q19 k (d + 1) hk6 (by omega),
                    q19 k (d - 1) hk6 (by omega), q22 k d hk6 (by omega),
                    q23 k d hk6 (by omega)]
                set rk := k % 4
                have hrk : rk < 4 := Nat.mod_lt k (by omega)
                have hrk1 : (k + 1) % 4 = (rk + 1) % 4 := by omega
                rw [hrk1]
                interval_cases d <;> interval_cases rk <;> decide
      · -- Row b = 2 (FIREWALL!)
        intro a
        by_cases hgt : k ≤ a
        · rw [q0 (k + 1) _ _ (by simp; omega)]; unfold f2; rw [if_pos (by omega)]
        · rw [q2]
          by_cases ha0 : a = 0
          · subst ha0
            simp only [Nat.cast_zero, zero_add, zero_sub]
            rw [q21 k 1 2, show (2 : ℤ) + 1 = 3 by rfl, show (2 : ℤ) - 1 = 1 by rfl,
                show u k 0 2 = f2 k 0 from by simpa using ih2 0,
                show u k 1 2 = f2 k 1 from by simpa using ih2 1,
                show u k 0 1 = f1 k 0 from by simpa using ih1 0,
                q5 k 0 (by omega), q5 k 1 (by omega),
                q6 k 0 (by omega), q5 (k + 1) 0 (by omega)]
            cases u k 0 3 <;> decide
          · rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
                show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega,
                show (2 : ℤ) + 1 = 3 by rfl, show (2 : ℤ) - 1 = 1 by rfl,
                ih2 a, ih2 (a + 1), ih2 (a - 1), ih1 a]
            by_cases hint : a + 5 ≤ k
            · rw [q5 k a (by omega), q5 k (a + 1) (by omega),
                  q5 k (a - 1) (by omega), q6 k a (by omega),
                  q5 (k + 1) a (by omega)]
              set r := a % 2
              have hr : r < 2 := Nat.mod_lt a (by omega)
              have h1 : (a + 1) % 2 = (r + 1) % 2 := by omega
              have h2 : (a - 1) % 2 = (r + 1) % 2 := by omega
              rw [h1, h2]
              interval_cases r <;> (cases u k (a : ℤ) 3 <;> decide)
            · by_cases hk5' : k = 5
              · subst hk5'
                have ha1 : 1 ≤ a := by omega
                have ha2 : a ≤ 4 := by omega
                have h3 : u 5 (a : ℤ) 3 = false := by
                  by_cases ha1' : a = 1
                  · subst ha1'
                    have := q30 5 (by omega) 1 3 (by omega)
                    simpa using this
                  · by_cases ha2' : a = 2
                    · subst ha2'
                      have h := q27 5 2 3 (by omega)
                      simp only [Nat.cast_ofNat] at h ⊢
                      rw [h]; decide
                    · exact q0 5 _ _ (by simp; omega)
                rw [h3]
                interval_cases a <;> decide
              · have hk6 : 6 ≤ k := by omega
                set d := a + 6 - k
                have hd1 : 2 ≤ d := by omega
                have hd2 : d ≤ 5 := by omega
                have ha_eq : a = k + d - 6 := by omega
                have h3 : u k (a : ℤ) 3 =
                    if d = 2 then decide ((k - 1) % 4 = 3)
                    else if d = 3 then decide (k % 4 = 3)
                    else false := by
                  by_cases hd2' : d = 2
                  · rw [if_pos hd2', show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
                        q30 k (by omega) a 3 (by omega), q29]
                    split_ifs with h <;> simp [h]
                  · rw [if_neg hd2']
                    by_cases hd3' : d = 3
                    · rw [if_pos hd3', show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
                          q27 k a 3 (by omega), q29]
                      split_ifs with h <;> simp [h]
                    · rw [if_neg hd3', q0 k _ _ (by simp; omega)]
                rw [h3, ha_eq,
                    show k + d - 6 + 1 = k + (d + 1) - 6 by omega,
                    show k + d - 6 - 1 = k + (d - 1) - 6 by omega]
                have hnext_eq : f2 (k + 1) (k + d - 6) =
                    f2 (8 + (k + 1) % 4) (8 + (k + 1) % 4 + (d - 1) - 6) := by
                  conv_lhs => rw [show k + d - 6 = (k + 1) + (d - 1) - 6 by omega]
                  exact q22 (k + 1) (d - 1) (by omega) (by omega)
                rw [hnext_eq, q22 k d hk6 (by omega), q22 k (d + 1) hk6 (by omega),
                    q22 k (d - 1) hk6 (by omega), q19 k d hk6 (by omega)]
                set rk := k % 4
                have hrk : rk < 4 := Nat.mod_lt k (by omega)
                have hrk1 : (k + 1) % 4 = (rk + 1) % 4 := by omega
                have hrkm1 : (k - 1) % 4 = (rk + 3) % 4 := by omega
                rw [hrk1, hrkm1]
                interval_cases d <;> interval_cases rk <;> decide

-- ============================================================================
-- Section 4: Fast x-axis representation, recurrence, and generating function
-- ============================================================================

private def q1 (k r : ℕ) : Bool :=
  match k with
  | 0 => decide (r = 0)
  | 1 => decide (r ≤ 1)
  | 2 => decide (r ≤ 2)
  | 3 => decide (r = 0 ∨ r = 2 ∨ r = 3)
  | 4 => decide (r = 0 ∨ r = 3 ∨ r = 4)
  | k => f0 k r

private lemma q24 (k r : ℕ) : u k (r : ℤ) 0 = q1 k r := by
  match k with
  | 0 => simp [u, q1]
  | 1 =>
    by_cases h : 1 < r
    · rw [q0 1 _ _ (by simp; omega)]; unfold q1; simp [show ¬ r ≤ 1 by omega]
    · have hr : r ≤ 1 := by omega
      interval_cases r <;> decide
  | 2 =>
    by_cases h : 2 < r
    · rw [q0 2 _ _ (by simp; omega)]; unfold q1; simp [show ¬ r ≤ 2 by omega]
    · have hr : r ≤ 2 := by omega
      interval_cases r <;> decide
  | 3 =>
    rw [q20]
    unfold g3 q1; dsimp only
    rw [abs_of_nonneg (Int.natCast_nonneg r), abs_zero]
    apply decide_eq_decide.mpr; omega
  | 4 =>
    rw [q4]
    unfold g4 q1; dsimp only
    rw [abs_of_nonneg (Int.natCast_nonneg r), abs_zero]
    apply decide_eq_decide.mpr; omega
  | k + 5 =>
    exact (q44 (k + 5) (by omega)).1 r

private def q7 (n j : ℕ) : Bool :=
  if n % 2 = 0 then
    if j % 2 = 0 then q1 (n / 2) (j / 2) else false
  else
    if j % 2 = 0 then q1 (n / 2) (j / 2)
    else xor (q1 (n / 2) (j / 2)) (q1 (n / 2) (j / 2 + 1))

private lemma q39 (n j : ℕ) : c6 n (j : ℤ) 0 = q7 n j := by
  set k := n / 2
  by_cases hn : n % 2 = 0
  · have hnk : n = 2 * k := by omega
    rw [hnk, q36]
    unfold q7
    rw [if_pos (by omega), show (2 * k) / 2 = k by omega]
    by_cases hj : j % 2 = 0
    · rw [if_pos hj, show (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) by omega,
          show (0 : ℤ) = 2 * 0 by rfl, q12, q24]
    · rw [if_neg hj, show (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) + 1 by omega,
          show (0 : ℤ) = 2 * 0 by rfl, q11]
  · have hnk : n = 2 * k + 1 := by omega
    rw [hnk, q47]
    unfold q7
    rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]
    by_cases hj : j % 2 = 0
    · rw [if_pos hj, show (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) by omega,
          show (0 : ℤ) = 2 * 0 by rfl, q14, q24]
    · rw [if_neg hj, show (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) + 1 by omega,
          show (0 : ℤ) = 2 * 0 by rfl, q13,
          show ((j / 2 : ℕ) : ℤ) + 1 = ((j / 2 + 1 : ℕ) : ℤ) by push_cast; ring,
          q24, q24]

private lemma q31 (k r : ℕ) (hk : 1 ≤ k) : q1 (k + 4) (r + 4) = q1 k r := by
  have hf : q1 (k + 4) (r + 4) = f0 (k + 4) (r + 4) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rfl
  rw [hf]
  match k with
  | 0 => omega
  | 1 =>
    unfold f0 q1
    by_cases h : 1 < r
    · rw [if_pos (by omega)]; simp [show ¬ r ≤ 1 by omega]
    · have hr : r ≤ 1 := by omega
      interval_cases r <;> decide
  | 2 =>
    unfold f0 q1
    by_cases h : 2 < r
    · rw [if_pos (by omega)]; simp [show ¬ r ≤ 2 by omega]
    · have hr : r ≤ 2 := by omega
      interval_cases r <;> decide
  | 3 =>
    unfold f0 q1
    by_cases h : 3 < r
    · rw [if_pos (by omega)]; simp [show ¬ (r = 0 ∨ r = 2 ∨ r = 3) by omega]
    · have hr : r ≤ 3 := by omega
      interval_cases r <;> decide
  | 4 =>
    unfold f0 q1
    by_cases h : 4 < r
    · rw [if_pos (by omega)]; simp [show ¬ (r = 0 ∨ r = 3 ∨ r = 4) by omega]
    · have hr : r ≤ 4 := by omega
      interval_cases r <;> decide
  | m + 5 =>
    show f0 (m + 5 + 4) (r + 4) = f0 (m + 5) r
    unfold f0
    have hm : (m + 5 + 4) % 4 = (m + 5) % 4 := by omega
    have hr : (r + 4) % 4 = r % 4 := by omega
    rw [hm, hr]
    split_ifs <;> first | rfl | omega

private lemma q34 (k r : ℕ) (hk : 5 ≤ k) (hr : r ≤ 4) :
    q1 k r = decide (r ≠ 2) := by
  have hf : q1 k r = f0 k r := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    rfl
  rw [hf]
  by_cases h4 : r ≤ 1
  · rw [q3 k r (by omega)]; interval_cases r <;> decide
  · by_cases hk8 : 8 ≤ k
    · rw [q3 k r (by omega)]; interval_cases r <;> decide
    · have hk1 : 5 ≤ k := hk
      have hk2 : k ≤ 7 := by omega
      interval_cases k <;> interval_cases r <;> decide

private lemma q41 (n i : ℕ) (hn : 2 ≤ n) : q7 (n + 8) (i + 8) = q7 n i := by
  unfold q7
  rw [show (n + 8) % 2 = n % 2 by omega, show (i + 8) % 2 = i % 2 by omega,
      show (n + 8) / 2 = n / 2 + 4 by omega, show (i + 8) / 2 = i / 2 + 4 by omega,
      show i / 2 + 4 + 1 = (i / 2 + 1) + 4 by omega,
      q31 (n / 2) (i / 2) (by omega),
      q31 (n / 2) (i / 2 + 1) (by omega)]

private lemma q8 (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), if q7 n k then (2 : ℤ) ^ (n - k) else 0 := by
  unfold a
  apply Finset.sum_congr rfl
  intro k _
  rw [show cell 646 n (k : ℤ) 0 = c6 n (k : ℤ) 0 from rfl, q39]

private lemma q26 (n : ℕ) (hn : 2 ≤ n) :
    a (n + 8) = 2 ^ (n + 1) * (if n % 2 = 0 then 162 else 182) + a n := by
  rw [q8 (n + 8), q8 n]
  rw [show n + 8 + 1 = 8 + (n + 1) by omega, Finset.sum_range_add]
  have hhi : (∑ x ∈ Finset.range (n + 1),
      if q7 (n + 8) (8 + x) then (2 : ℤ) ^ (n + 8 - (8 + x)) else 0) =
      ∑ j ∈ Finset.range (n + 1), if q7 n j then (2 : ℤ) ^ (n - j) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show 8 + j = j + 8 by omega, q41 n j hn, show n + 8 - (j + 8) = n - j by omega]
  have hlo : (∑ j ∈ Finset.range 8, if q7 (n + 8) j then (2 : ℤ) ^ (n + 8 - j) else 0) =
      2 ^ (n + 1) * (if n % 2 = 0 then 162 else 182) := by
    have hk5 : 5 ≤ (n + 8) / 2 := by omega
    have hx : ∀ j, j < 8 → q7 (n + 8) j =
        if n % 2 = 0 then
          if j % 2 = 0 then decide (j / 2 ≠ 2) else false
        else
          if j % 2 = 0 then decide (j / 2 ≠ 2)
          else xor (decide (j / 2 ≠ 2)) (decide (j / 2 + 1 ≠ 2)) := by
      intro j hj
      unfold q7
      rw [show (n + 8) % 2 = n % 2 by omega,
          q34 ((n + 8) / 2) (j / 2) hk5 (by omega),
          q34 ((n + 8) / 2) (j / 2 + 1) hk5 (by omega)]
    have hterm : ∀ j ∈ Finset.range 8, (if q7 (n + 8) j then (2 : ℤ) ^ (n + 8 - j) else 0) =
        2 ^ (n + 1) * (if q7 (n + 8) j then (2 : ℤ) ^ (7 - j) else 0) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      split_ifs
      · rw [← pow_add]; congr 1; omega
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl (fun j hj => by rw [hx j (Finset.mem_range.mp hj)])]
    by_cases hp : n % 2 = 0
    · simp only [hp, ite_true]; decide
    · simp only [hp, ite_false]; decide
  rw [hhi, hlo]

private lemma q43 (n : ℕ) (hn : 12 ≤ n) :
    a n = 4 * a (n - 2) + a (n - 8) - 4 * a (n - 10) := by
  have h1 := q26 (n - 8) (by omega)
  have h2 := q26 (n - 10) (by omega)
  rw [show n - 8 + 8 = n by omega] at h1
  rw [show n - 10 + 8 = n - 2 by omega] at h2
  have hpar : (n - 8) % 2 = (n - 10) % 2 := by omega
  rw [hpar, show n - 8 + 1 = (n - 10 + 1) + 2 by omega, pow_add] at h1
  linear_combination h1 - 4 * h2

private lemma a_rec (n : ℕ) (hn : 12 ≤ n) :
    (a n : ℚ) = 4 * a (n - 2) + a (n - 8) - 4 * a (n - 10) := by
  exact_mod_cast q43 n hn


open PowerSeries

private lemma v0 : (a 0 : ℚ) = 1 := by exact_mod_cast (show a 0 = 1 by rw [q8]; decide +kernel)
private lemma v1 : (a 1 : ℚ) = 3 := by exact_mod_cast (show a 1 = 3 by rw [q8]; decide +kernel)
private lemma v2 : (a 2 : ℚ) = 5 := by exact_mod_cast (show a 2 = 5 by rw [q8]; decide +kernel)
private lemma v3 : (a 3 : ℚ) = 11 := by exact_mod_cast (show a 3 = 11 by rw [q8]; decide +kernel)
private lemma v4 : (a 4 : ℚ) = 21 := by exact_mod_cast (show a 4 = 21 by rw [q8]; decide +kernel)
private lemma v5 : (a 5 : ℚ) = 43 := by exact_mod_cast (show a 5 = 43 by rw [q8]; decide +kernel)
private lemma v6 : (a 6 : ℚ) = 69 := by exact_mod_cast (show a 6 = 69 by rw [q8]; decide +kernel)
private lemma v7 : (a 7 : ℚ) = 219 := by exact_mod_cast (show a 7 = 219 by rw [q8]; decide +kernel)
private lemma v8 : (a 8 : ℚ) = 261 := by exact_mod_cast (show a 8 = 261 by rw [q8]; decide +kernel)
private lemma v9 : (a 9 : ℚ) = 795 := by exact_mod_cast (show a 9 = 795 by rw [q8]; decide +kernel)
private lemma v10 : (a 10 : ℚ) = 1301 := by exact_mod_cast (show a 10 = 1301 by rw [show (10 : ℕ) = 2 + 8 from rfl, q26 2 (by omega)]; decide +kernel)
private lemma v11 : (a 11 : ℚ) = 2923 := by exact_mod_cast (show a 11 = 2923 by rw [show (11 : ℕ) = 3 + 8 from rfl, q26 3 (by omega)]; decide +kernel)

private lemma q48 (m : ℕ) : (1 : ℚ) * (a (m + 12) : ℚ) + (-4 : ℚ) * (a (m + 10) : ℚ) + (-1 : ℚ) * (a (m + 4) : ℚ) + (4 : ℚ) * (a (m + 2) : ℚ) = 0 := by
  have h := a_rec (m + 12) (by omega)
  rw [show m + 12 - 2 = m + 10 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 10 = m + 2 by omega] at h
  linarith

set_option maxHeartbeats 0 in
private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + X ^ 2) * (1 + X ^ 4) : PowerSeries ℚ) = 1 + 3 * X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 - 15 * X ^ 6 + 47 * X ^ 7 - 16 * X ^ 8 - 84 * X ^ 9 + 256 * X ^ 10 - 256 * X ^ 11 := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + X ^ 2) * (1 + X ^ 4) : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * (S * X ^ 0) + PowerSeries.C (-4 : ℚ) * (S * X ^ 2) + PowerSeries.C (-1 : ℚ) * (S * X ^ 8) + PowerSeries.C (4 : ℚ) * (S * X ^ 10) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + 3 * X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 - 15 * X ^ 6 + 47 * X ^ 7 - 16 * X ^ 8 - 84 * X ^ 9 + 256 * X ^ 10 - 256 * X ^ 11 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * PowerSeries.C (3 : ℚ) + (X ^ 2 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 3 : PowerSeries ℚ) * PowerSeries.C (-1 : ℚ) + (X ^ 4 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 5 : PowerSeries ℚ) * PowerSeries.C (-1 : ℚ) + (X ^ 6 : PowerSeries ℚ) * PowerSeries.C (-15 : ℚ) + (X ^ 7 : PowerSeries ℚ) * PowerSeries.C (47 : ℚ) + (X ^ 8 : PowerSeries ℚ) * PowerSeries.C (-16 : ℚ) + (X ^ 9 : PowerSeries ℚ) * PowerSeries.C (-84 : ℚ) + (X ^ 10 : PowerSeries ℚ) * PowerSeries.C (256 : ℚ) + (X ^ 11 : PowerSeries ℚ) * PowerSeries.C (-256 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have hr := q48 m
    simp
    linarith

end OMA.Proof_oeis_a283584

theorem OMA.solution : type_of% @OMA.S_oeis_a283584.main :=
  ⟨OMA.Proof_oeis_a283584.generating_function, fun n hn => OMA.Proof_oeis_a283584.a_rec n (by omega)⟩
