import OMAStatements.S_oeis_a068012

namespace Q
open OMA.S_oeis_a068012

def N (r n : ℕ) := ((Finset.Icc 1 n).powerset.filter fun S => (∑ i ∈ S, i + r) % 6 = 0).card

def c (n r : ℕ) : ℤ := if n % 3 = 1 then if r % 3 = 1 then -2 else 1 else if r % 3 = 0 then 2 else -1

theorem A n : a n = N 0 n := rfl

theorem M r n : N r n = N (r % 6) n :=
  congrArg Finset.card (Finset.filter_congr fun _ _ => by omega)

theorem S r n : N r (n + 1) = N r n + N (r + n + 1) n := by
  simp only [N, Finset.card_filter]
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_powerset_insert (by simp)]
  congr 1
  refine Finset.sum_congr rfl fun T h => ?_
  rw [Finset.sum_insert fun e => by simpa using Finset.mem_powerset.1 h e]
  split_ifs <;> omega

theorem F n (hn : 3 ≤ n) : ∀ r, 6 * (N r n : ℤ) = 2 ^ n + c n (r % 6) * 2 ^ (n / 3) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro r
    rw [M]
    have := Nat.mod_lt r (by omega : 6 > 0)
    generalize r % 6 = s at *
    interval_cases s <;> decide
  | succ n _ ih =>
    intro r
    have := ih r
    have := ih (r + n + 1)
    rw [S]
    push_cast
    obtain h | h : (n + 1) / 3 = n / 3 ∨ (n + 1) / 3 = n / 3 + 1 := by omega
    all_goals rw [h]; simp only [c, pow_succ] at *; split_ifs at * <;> omega

end Q

open OMA.S_oeis_a068012 Q

theorem OMA.solution : type_of% @OMA.S_oeis_a068012.main := by
  refine ⟨fun n _ _ => ?_, fun k _ => ?_⟩
  · obtain rfl | h : n = 3 ∨ 4 ≤ n := by omega
    · decide
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := F m (by omega) 0
    have := F m (by omega) (0 + m + 1)
    rw [A, A, Nat.add_sub_cancel, S]
    simp only [c] at *
    split_ifs at * <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := F (3 * j + 3) (by omega) 0
    have := F (3 * j + 3 + 1) (by omega) 0
    rw [A, A, show 3 * (j + 1) = 3 * j + 3 by ring, Nat.add_sub_cancel]
    simp only [c, show (3 * j + 3) / 3 = j + 1 by omega, show (3 * j + 3 + 1) / 3 = j + 1 by omega,
      pow_succ] at *
    split_ifs at * <;> omega
