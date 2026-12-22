import OMAStatements.S_oeis_a054118

/- The shift relation for T holds even outside the triangle, since both
   subtractions in the induction step truncate together. -/
open OMA.S_oeis_a054118 Finset

def r (n : ℕ) := ∑ k ∈ range (n + 1), T n k

lemma entry (n k : ℕ) :
    T (n + 1) (k + 2) = T (n + 1) (k + 1) + r (n - (k + 1)) := by
  rw [T, Nat.succ_sub_succ, r]

lemma shift (n k : ℕ) :
    T (n + 2) (k + 2) = T (n + 1) (k + 1) + r (n + 1) := by
  induction k with
  | zero =>
    rw [entry (n + 1) 0, Nat.add_sub_cancel, T, T, r, r]
    exact Nat.add_comm _ _
  | succ k ih =>
    rw [entry (n + 1) (k + 1), Nat.succ_sub_succ, ih, entry n k]
    omega

lemma row (n : ℕ) : r (n + 2) = (n + 3) * r (n + 1) := by
  have h : r (n + 1) = ∑ k ∈ range (n + 1), T (n + 1) (k + 1) + 1 := by
    rw [r, sum_range_succ', T]
  rw [r, sum_range_succ', sum_range_succ',
    sum_congr rfl (fun i _ => shift n i), sum_add_distrib, sum_const,
    card_range, smul_eq_mul, show T (n + 2) 1 = r (n + 1) by rw [T, r], T, h]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a054118.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have step (j) : a (j + 5) = a (j + 4) + r (j + 4) := shift (j + 3) j
  simp only [Nat.reduceSubDiff]
  rw [step (m + 1), step m, row (m + 3)]
  push_cast
  ring

