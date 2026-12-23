import OMAStatements.S_mo_440463
import Mathlib

open OMA.S_mo_440463

def mo440463_g (m m' n v : ℕ) : ℕ :=
  ((List.range n).find? (fun i => Nat.fib i % m == v)).elim 0 (fun i => Nat.fib i % m')

theorem mo440463_same (m m' n : ℕ) (g h : ℕ → ℕ) (hg : ∀ i < n, Nat.fib i % m' = g (Nat.fib i % m))
    (hh : ∀ i < n, Nat.fib i % m = h (Nat.fib i % m')) : SamePartition m m' n := by
  intro i hi j hj
  constructor
  · intro e; rw [hg i hi, hg j hj, e]
  · intro e; rw [hh i hi, hh j hj, e]

theorem mo440463_pis (m n : ℕ) (h0 : 0 < n) (h1 : Nat.fib n % m = 0) (h2 : Nat.fib (n + 1) % m = 1 % m)
    (hlow : ∀ k < n, ¬ (0 < k ∧ Nat.fib k % m = 0 ∧ Nat.fib (k + 1) % m = 1 % m)) : IsPisano m n := by
  refine ⟨⟨h0, h1, h2⟩, fun k hk => ?_⟩
  by_contra hc
  exact hlow k (by omega) hk

theorem OMA.solution : type_of% @OMA.S_mo_440463.main := by
  refine ⟨⟨mo440463_pis 3 8 (by norm_num) (by decide) (by decide) (by decide), by decide⟩,
    ⟨by norm_num, by norm_num, mo440463_pis 6709 86 (by norm_num) (by decide) (by decide) (by decide),
      mo440463_pis 144481 86 (by norm_num) (by decide) (by decide) (by decide),
      mo440463_same 6709 144481 86 (mo440463_g 6709 144481 86) (mo440463_g 144481 6709 86) (by decide +kernel) (by decide +kernel)⟩,
    ⟨by norm_num, by norm_num, by norm_num,
      mo440463_pis 709 118 (by norm_num) (by decide) (by decide) (by decide),
      mo440463_pis 8969 118 (by norm_num) (by decide) (by decide) (by decide),
      mo440463_pis 336419 118 (by norm_num) (by decide) (by decide) (by decide),
      mo440463_same 8969 336419 118 (mo440463_g 8969 336419 118) (mo440463_g 336419 8969 118) (by decide +kernel) (by decide +kernel), ?_⟩⟩
  intro h
  have := (h 17 (by norm_num) 28 (by norm_num)).mp (by decide)
  revert this
  decide
