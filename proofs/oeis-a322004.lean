import OMAStatements.S_oeis_a322004
import Mathlib

namespace OMA.S_oeis_a322004

private def coverModulus : ℕ := 1647030

private def residueStep (ab : ℕ × ℕ) : ℕ × ℕ :=
  (ab.2, (ab.1 + ab.2) % coverModulus)

private def fibResidues (i : ℕ) : ℕ × ℕ :=
  residueStep^[i] (0, 1)

private theorem fibResidues_spec (i : ℕ) :
    fibResidues i = (Nat.fib i % coverModulus, Nat.fib (i + 1) % coverModulus) := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [fibResidues, Function.iterate_succ_apply']
      change residueStep (fibResidues i) =
        (Nat.fib (i + 1) % coverModulus, Nat.fib (i + 2) % coverModulus)
      rw [ih]
      simp only [residueStep, Nat.fib_add_two (n := i), Nat.mod_add_mod, Nat.add_mod_mod]

private theorem fibResidues_periodic : Function.Periodic fibResidues 240 := by
  apply Function.periodic_iterate_iff.mpr
  change fibResidues 240 = (0, 1)
  decide +kernel

private def coverDivisors : List ℕ := [2, 3, 5, 7, 11, 23, 31]

-- Gerbicz's covering congruence for the shift 14475.
private theorem residueCover : ∀ r : Fin 240,
    coverDivisors.any (fun p => decide (p ∣ (fibResidues r.val).1 + 14475)) = true := by
  decide +kernel

private theorem coverDivisor_spec {p : ℕ} (hp : p ∈ coverDivisors) :
    2 ≤ p ∧ p ≤ 31 ∧ p ∣ coverModulus := by
  have h : coverDivisors.all (fun d => decide (2 ≤ d ∧ d ≤ 31 ∧ d ∣ coverModulus)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem difference_has_small_divisor {i : ℕ} (hi : 1632555 < Nat.fib i) :
    ∃ p : ℕ, 2 ≤ p ∧ p ≤ 31 ∧ p ∣ Nat.fib i - 1632555 := by
  let r : Fin 240 := ⟨i % 240, Nat.mod_lt _ (by decide)⟩
  obtain ⟨p, hp, hcovered⟩ := List.any_eq_true.mp (residueCover r)
  obtain ⟨hpLower, hpUpper, hpModulus⟩ := coverDivisor_spec hp
  have hresidue : Nat.ModEq coverModulus (fibResidues r.val).1 (Nat.fib i) := by
    change Nat.ModEq coverModulus (fibResidues (i % 240)).1 (Nat.fib i)
    rw [fibResidues_periodic.map_mod_nat, fibResidues_spec]
    exact Nat.mod_modEq _ _
  have hdiv : p ∣ (fibResidues r.val).1 + 14475 := of_decide_eq_true hcovered
  have hshift : p ∣ Nat.fib i + 14475 := by
    have hcongr := (hresidue.add_right 14475).of_dvd hpModulus
    exact Nat.modEq_zero_iff_dvd.mp (hcongr.symm.trans hdiv.modEq_zero_nat)
  have hsum : (Nat.fib i - 1632555) + coverModulus = Nat.fib i + 14475 := by
    change (Nat.fib i - 1632555) + (1632555 + 14475) = _
    rw [← Nat.add_assoc, Nat.sub_add_cancel hi.le]
  refine ⟨p, hpLower, hpUpper, (Nat.dvd_add_iff_left hpModulus).mpr ?_⟩
  rwa [hsum]

private theorem counterexample (i : ℕ) : ¬ FibPrimeRep 1632555 i := by
  rintro ⟨hi, hprime⟩
  have h31 : Nat.fib 31 = 1346269 := by decide +kernel
  have h32 : Nat.fib 32 = 2178309 := by decide +kernel
  have hi32 : 32 ≤ i := by
    by_contra! h
    have hle : Nat.fib i ≤ Nat.fib 31 := Nat.fib_mono (by omega)
    omega
  have hle : Nat.fib 32 ≤ Nat.fib i := Nat.fib_mono hi32
  obtain ⟨p, hpLower, hpUpper, hdiv⟩ := difference_has_small_divisor hi
  have heq := (hprime.dvd_iff_eq (show p ≠ 1 by omega)).mp hdiv
  omega

end OMA.S_oeis_a322004

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322004.main) := by
  intro h
  obtain ⟨i, hi⟩ := h 1632555
  exact OMA.S_oeis_a322004.counterexample i hi
