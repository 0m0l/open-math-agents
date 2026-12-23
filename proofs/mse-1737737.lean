import OMAStatements.S_mse_1737737

open OMA.S_mse_1737737 Finset

-- In max-otc's endpoint pairing, the same two-step induction counts the
-- rows and verifies that replacing two summands by one preserves their sum.
private def term {K : Type} [Field K] (b : ℕ → K) (i j : ℕ) :=
  (weight j : K) * (b i * b j)

private theorem paired {K : Type} [Field K] (b : ℕ → K) (a m : ℕ) :
    (pairs a m).length = (m+1)/2 ∧
    eval b (pairs a m) = ∑ j ∈ range m, term b (a+j) (a+(m-1-j)) := by
  induction m using Nat.twoStepInduction generalizing a with
  | zero => simp [pairs, eval]
  | one => simp [pairs, eval, term]
  | more n ih _ =>
    obtain ⟨len, val⟩ := ih (a+1)
    constructor
    · simp only [pairs, List.length_cons, len]
      omega
    · change ((weight a + weight (a+n+1) : ℕ) : K) * (b a * b (a+n+1)) +
          eval b (pairs (a+1) n) = _
      rw [val, sum_range_succ (n := n+1), sum_range_succ' (n := n)]
      have mid j (hj : j ∈ range n) : term b (a+1+j) (a+1+(n-1-j)) =
          term b (a+(j+1)) (a+(n+2-1-(j+1))) := by
        have := mem_range.mp hj
        congr 1 <;> omega
      rw [sum_congr rfl mid, show n+2-1 = n+1 by omega]
      simp only [term, Nat.cast_add, Nat.sub_self, Nat.sub_zero,
        Nat.add_zero, Nat.add_assoc]
      ring

theorem OMA.solution : type_of% @OMA.S_mse_1737737.main := by
  intro K _ _ P _ b hb n hn
  obtain ⟨len, val⟩ := paired b 1 (n+1)
  rw [sum_range_succ] at val
  simp [term, weight, Nat.add_comm 1] at val
  exact ⟨by rw [hb n hn, val]; push_cast; rfl, by omega, by omega⟩
