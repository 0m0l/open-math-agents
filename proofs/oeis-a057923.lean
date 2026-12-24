import OMAStatements.S_oeis_a057923

open OMA.S_oeis_a057923

lemma a (x y : ℕ) :
    y + Nat.ldiff x y = y ||| x ∧ Nat.ldiff x y ≤ x ∧
      y ||| Nat.ldiff x y = y ||| x := by
  induction x using Nat.binaryRec generalizing y with
  | zero => simp [Nat.ldiff]
  | bit a x j =>
    cases y using Nat.bitCasesOn with
    | bit b y =>
      obtain ⟨k, l, m⟩ := j y
      simp only [Nat.ldiff_bit, Nat.lor_bit]
      cases a <;> cases b <;> simp [Nat.bit] <;> omega

-- Minimality rules out overlap with the preceding word. Keep the
-- defining inequality alongside this equality for the next index.
lemma b (y t : ℕ) : y ||| pick y t = y + pick y t ∧ t < y + pick y t := by
  obtain ⟨c,d,e⟩ := a (pick y t) y
  have f := Nat.find_spec (candidate y t)
  have := Nat.find_min' (candidate y t) (e.symm ▸ f)
  unfold pick at *
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a057923.main := by
  intro n
  have h : (pair n).1 ||| (pair n).2 = (pair n).1 + (pair n).2 := by
    cases n with
    | zero => decide
    | succ n => exact (b _ _).1
  have := (b (pair n).2 ((pair n).1 ||| (pair n).2)).2
  change (pair n).1 < pick (pair n).2 ((pair n).1 ||| (pair n).2)
  omega
