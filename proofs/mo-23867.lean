import OMAStatements.S_mo_23867
import Mathlib

/-!
Each of the ω(N) distinct prime factors is at least k, so k ^ ω(N) is at most
their product, which divides N and hence is at most N.
-/

theorem OMA.solution : type_of% @OMA.S_mo_23867.main := by
  intro N k hN hk
  exact (Finset.pow_card_le_prod N.primeFactors (fun p => p) k hk).trans
    (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
