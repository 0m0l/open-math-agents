import OMAStatements.S_oeis_a193628

/-!
# Reduction oeis-a193628.R1: the indices with three twin pairs, and the quotient 113

A191626 lists the `m` with twin primes around `6m` and `36m` (`Two m`), and A192851 those with twin
primes around `6m`, `36m` and `216m` (`Three m`). The entry conjectures that both lists are infinite
and that the quotient of the n-th member of the latter list by the n-th member of the former is
eventually `113`. As stated, the target is not a conjunction of independent parts: `Three m`
implies `Two m`, so the infinitude of the first list gives that of the second, and the quotient can
only be formed while both enumerations exist. The split separates the two independent contents.

* `H1`: infinitely many `m` satisfy `Three m`.
* `H2`: for some `N` and every `n >= N`, the n-th member of A192851 is `113` times the n-th member
  of A191626.

Neither hypothesis implies the other: both lists could end, which leaves `H2` true and `H1` false,
and `H1` compares no members at all. Given both, the second list is infinite, its n-th member is
positive, and the quotient is the exact division demanded by the target.
-/

namespace OMA.R_oeis_a193628_R1

open OMA.S_oeis_a193628

/-- Infinitely many `m` have twin primes around `6m`, `36m` and `216m`. -/
def H1 : Prop := Set.Infinite {m : ℕ | Three m}

/-- Eventually the n-th member of A192851 is `113` times the n-th member of A191626. -/
def H2 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nat.nth Three n = 113 * Nat.nth Two n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a193628.main := by
  intro h1 h2
  have hTwo : {m : ℕ | Two m}.Infinite := h1.mono (fun m hm => hm.1)
  refine ⟨hTwo, h1, ?_⟩
  obtain ⟨N, hN⟩ := h2
  refine ⟨N, fun n hn => ?_⟩
  have hpos : 0 < Nat.nth Two n := (Nat.nth_mem_of_infinite hTwo n).1
  have hdvd : Nat.nth Two n ∣ Nat.nth Three n := ⟨113, by rw [hN n hn, mul_comm]⟩
  exact (Nat.div_eq_iff_eq_mul_left hpos hdvd).2 (hN n hn)

end OMA.R_oeis_a193628_R1
