import OMAStatements.S_oeis_a154421

/-!
D. S. McNeil's 2009 counterexample to Sun's conjecture (OEIS A154421).
Original Lean disproof in PR #34302, with the later certificate in #54824.
A single base-2 Fermat test suffices for every odd remainder.
The repeated-squaring verification follows the certificate for A109132.R1.H1.
-/

open OMA.S_oeis_a154421

namespace McNeil

private theorem lucas_fib (n : ℕ) : lucas n + Nat.fib n = 2 * Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [lucas, Nat.fib_add_two (n := n), Nat.fib_add_two (n := n+1)]
    omega

private def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f+1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then modPow f (a*a % m) (e/2) m
    else a * modPow f (a*a % m) (e/2) m % m

private theorem modPow_eq (f a e m : ℕ) : modPow f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [modPow]
    split_ifs with h₀ h₂
    · subst e; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
        ← pow_two, ← pow_mul, ← pow_succ']
      congr 2; omega

private abbrev N : ℕ := 36930553345551

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem certificate : ∀ s : Fin 66, ∀ t : Fin 23,
    let j := 3 * t.val
    let r := N - Nat.fib (s.val+1) - (2 * Nat.fib (j+1) - Nat.fib j)
    r % 2 = 1 → modPow 46 2 (r-1) r ≠ 1 := by decide +kernel

private theorem index_bound {i : ℕ} (h : Nat.fib i ≤ N) : i < 67 := by
  by_contra! hi
  have := (Nat.fib_mono hi).trans h
  exact (by decide : ¬ Nat.fib 67 ≤ N) this

end McNeil

open McNeil in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a154421.main) := by
  intro hall
  obtain ⟨p,s,t,hp,ho,hs,he⟩ := hall N (by decide)
  have hl := lucas_fib (3*t)
  have hm := Nat.fib_le_fib_succ (n := 3*t)
  have hb := index_bound (i := s) (by omega)
  have ht := index_bound (i := 3*t) (by omega)
  have bad := certificate ⟨s-1, by omega⟩ ⟨t, by omega⟩
  dsimp only at bad
  rw [show s-1+1 = s by omega,
      show N - Nat.fib s - (2 * Nat.fib (3*t+1) - Nat.fib (3*t)) = p by omega] at bad
  apply bad (Nat.odd_iff.mp ho)
  rw [modPow_eq]
  exact Eq.trans (Nat.ModEq.pow_card_sub_one_eq_one hp ho.coprime_two_left)
    (Nat.mod_eq_of_lt hp.one_lt)
