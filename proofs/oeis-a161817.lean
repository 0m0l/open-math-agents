import OMAStatements.S_oeis_a161817

-- Original Lean proof: @agchua (PR #30660).
-- The alternating state is constant between equality hits.
open OMA.S_oeis_a161817

theorem OMA.solution : type_of% @OMA.S_oeis_a161817.main := by
  intro k hk n m h hn hm H
  let t := A010060
  have P j (h : j % 2 = 0) : t (j+1) + t j = 1 := by
    unfold t A010060
    rcases j with _ | j
    · rfl
    simp only [Nat.digits_add_two_add_one, List.sum_cons, Nat.zero_add]
    rw [show (j+1+1)/2=(j+1)/2 by omega]
    omega
  let s j := if j % 2 = 0 then t (j+k) else t j
  have E : ∀ j, n < j → j ≤ m → s j = s (n+1) := by
    apply Nat.le_induction
    · simp
    · grind
  grind
