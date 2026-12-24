import OMAStatements.S_oeis_a068012

-- Source: https://oeis.org/A068012
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572e11ebc6349f1d0ab3fb223f0230b1ab861326/proofs/oeis-a068012.lean
-- Take the difference of the two residue counts before specializing to the index.
namespace Q
open Finset OMA.S_oeis_a068012

def N (r n : ℕ) := ((Icc 1 n).powerset.filter fun S => (∑ i ∈ S, i + r) % 6 = 0).card

def c (n r : ℕ) : ℤ := if n % 3 = 1 then if r % 3 = 1 then -2 else 1 else if r % 3 = 0 then 2 else -1

theorem A n : a n = N 0 n := rfl

theorem M r n : N r n = N (r % 6) n :=
  congrArg card (filter_congr fun _ _ => by omega)

theorem S r n : N r (n + 1) = N r n + N (r + n + 1) n := by
  simp only [N, card_filter]
  rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_powerset_insert (by simp)]
  congr 1
  refine sum_congr rfl fun T h => ?_
  rw [sum_insert fun e => by simpa using mem_powerset.1 h e]
  split_ifs <;> omega

theorem F n (hn : 3 ≤ n) : ∀ r, 6 * (N r n : ℤ) = 2 ^ n + c n (r % 6) * 2 ^ (n / 3) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro r
    rw [M]
    have h : r%6 < 6 := by omega
    generalize r%6=s at *
    interval_cases s <;> decide
  | succ n _ ih =>
    intro r
    have := ih r
    have := ih (r + n + 1)
    rw [S]
    push_cast
    obtain h | h : (n + 1) / 3 = n / 3 ∨ (n + 1) / 3 = n / 3 + 1 := by omega
    all_goals rw [h]; simp only [c, pow_succ] at *; split_ifs at * <;> omega


theorem step (n : ℕ) (hn : 3 ≤ n) :
    (a (n+1) : ℤ) = 2 * a n - if 3 ∣ n then 2^(n/3-1) else 0 := by
  have := F n hn 0
  have := F n hn (0+n+1)
  have e : (2:ℤ)^(n/3) = 2^(n/3-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [A, A, S]
  push_cast
  simp only [c,e] at *
  split_ifs at * <;> omega

end Q

theorem OMA.solution : type_of% @OMA.S_oeis_a068012.main := by
  constructor
  · rintro (_|n) hn hd
    · omega
    rw [Nat.add_sub_cancel] at *
    by_cases g : n=2
    · subst n;decide
    have h := Q.step n (by omega)
    rw [if_neg hd] at h
    omega
  · intro k hk
    simpa [Nat.mul_div_cancel_left] using Q.step (3*k) (by omega)
