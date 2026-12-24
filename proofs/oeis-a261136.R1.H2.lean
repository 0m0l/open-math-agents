-- Credit: @GusEllerm
import OMAReductions.R_oeis_a261136_R1

/-!
# Finiteness of prime-index level sets (`oeis-a261136.R1.H2`)

Since `Nat.nth Nat.Prime` is strictly monotone on `ℕ`, we have `j ≤ Nat.nth Nat.Prime j` for all
`j : ℕ`. Hence every `k` satisfying `Nat.nth Nat.Prime (k - 1) ≤ B` obeys `k ≤ B + 1`, so the
level set is contained in `Set.Iic (B + 1)` and is therefore finite.
-/

theorem OMA.solution : OMA.R_oeis_a261136_R1.H2 := by
  intro B
  refine (Set.finite_Iic (B + 1)).subset ?_
  intro k hk
  change Nat.nth Nat.Prime (k - 1) ≤ B at hk
  have hge : k - 1 ≤ Nat.nth Nat.Prime (k - 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (k - 1)
  change k ≤ B + 1
  omega
