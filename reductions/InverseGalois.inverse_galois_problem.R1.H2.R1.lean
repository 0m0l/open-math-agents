import OMAReductions.R_InverseGalois_inverse_galois_problem_R1
import Mathlib

-- Reduction InverseGalois.inverse_galois_problem.R1.H2.R1 of step InverseGalois.inverse_galois_problem.R1.H2
-- Credit: @Oceanswave

/-!
# Low-Degree (`n ≤ 3`), Small-Order (`|H| ≤ 3`), and Integral Monic Irreducible Reduction for the Inverse Galois Problem

Decomposes `InverseGalois.inverse_galois_problem.R1.H2` into two halves:

1. `H1`: Explicitly realizes every group of order 2 (via `X^2 - 2`), every group of order 3
   (via the cyclic cubic `X^3 - 3 X + 1`), and `S_3` (via `X^3 - 2`), completely discharging the
   `n = 2` and `n = 3` permutation degrees as well as all subgroups of order `≤ 3`, and upgrades
   monic irreducible integer polynomials to separable rational polynomials.
2. `H2`: The remaining core of the Inverse Galois Problem, narrowed to permutation degrees `4 ≤ n`,
   subgroups of order `4 ≤ Nat.card H`, and realizations by monic integer polynomials irreducible
   over `ℚ`.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1

/-- Explicit realization of all subgroups of order 2 and 3, full discharge of degrees `n = 2, 3`,
and reduction from separable rational polynomials to monic irreducible integer polynomials. -/
def H1 : Prop :=
  (∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))),
      4 ≤ n → 4 ≤ Nat.card H →
      ∃ f : Polynomial ℤ, f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
        Nonempty (H ≃* (f.map (Int.castRingHom ℚ)).Gal)) →
    ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), 2 ≤ n → Nontrivial H →
      ∃ f : Polynomial ℚ, f.Separable ∧ Nonempty (H ≃* f.Gal)

/-- Narrowed Inverse Galois core: every subgroup `H ≤ S_n` with `4 ≤ n` and `4 ≤ |H|` arises as
the Galois group of a monic integer polynomial irreducible over `ℚ`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))),
    4 ≤ n → 4 ≤ Nat.card H →
    ∃ f : Polynomial ℤ, f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
      Nonempty (H ≃* (f.map (Int.castRingHom ℚ)).Gal)

theorem main : H1 → H2 → OMA.R_InverseGalois_inverse_galois_problem_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1
