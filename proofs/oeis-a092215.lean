import OMAStatements.S_oeis_a092215

/-!
The binary reverse-and-add trajectory from 13290909795 contains twelve
palindromes within 48 steps. The initial value counts as step zero, as in
the OEIS convention used by the statement.

Source: https://oeis.org/A092215
Credit: @RiverMint78
-/

open OMA.S_oeis_a092215

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092215.main) := by
  intro h
  let times : Finset ℕ := {0, 2, 18, 20, 22, 26, 28, 38, 40, 42, 46, 48}
  apply (by unfold times; decide : ¬ times.card ≤ 11)
  apply h 13290909795 (by decide)
  unfold IsPalin2 times
  decide +kernel
