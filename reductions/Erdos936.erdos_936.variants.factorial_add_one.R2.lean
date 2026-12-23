import FormalConjectures.ErdosProblems.«936»
import Mathlib.Data.Nat.Squarefree

/-
Separate the Brown equation from a locally constrained cube-divisor problem.
If n!+1 is powerful, write it as d*b² with d squarefree. Every prime in d
occurs at least twice in the whole number, so d divides b. Consequently
d³ divides n!+1, d is a square modulo n!, and d itself is either 1 or
larger than n. The second hypothesis only concerns these cube divisors.
It makes no square assumption on the remaining cofactor.

For the Brocard–Ramanujan equation see Overholt, The Diophantine equation
n! + 1 = m² (1993). The abc-based reduction on this target uses the
Cushing–Pascoe argument instead. No abc estimate is used here.
-/

namespace OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R2
open Nat Finset Filter

/-- Finiteness of indices in the Brocard–Ramanujan equation. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, n.factorial + 1 ≠ b^2

/-- Exclude large squarefree cube bases that are squares modulo n!. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, n < d → Squarefree d →
    (∃ r : ℕ, r^2 ≡ d [MOD n.factorial]) → ¬ d^3 ∣ n.factorial + 1

theorem cube_of_powerful {x d b : ℕ} (hx : 0 < x) (hp : x.Powerful)
    (hd : Squarefree d) (he : b^2*d = x) : d^3 ∣ x := by
  have hdx : d ∣ x := he ▸ dvd_mul_left d (b^2)
  have dsq : d^2 ∣ x := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hd.ne_zero) hx.ne').mp
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hz : d.factorization p = 0
    · simp [hz]
    have pd : p ∈ d.primeFactors := by
      simpa using (show p ∈ d.factorization.support from Finsupp.mem_support_iff.mpr hz)
    have px := Nat.primeFactors_mono hdx hx.ne' pd
    have h2 := ((prime_of_mem_primeFactors pd).pow_dvd_iff_le_factorization hx.ne').mp (hp p px)
    have := hd.natFactorization_le_one p
    omega
  have hdb : d ∣ b := by
    apply (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hd.ne_zero)
    rw [← sq, he]
    exact dsq
  rw [← he, pow_succ]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hdb 2) (dvd_refl d)

theorem main : H1 → H2 → type_of% @Erdos936.erdos_936.variants.factorial_add_one := by
  intro brown cubes
  change ∀ᶠ n : ℕ in atTop, ¬ (n.factorial + 1).Powerful
  filter_upwards [brown,cubes] with n hn hc hp
  obtain ⟨d,b,hd,_,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.succ_pos n.factorial)
  change b^2*d = n.factorial + 1 at he
  have hdv : d ∣ n.factorial + 1 := he ▸ dvd_mul_left d (b^2)
  have hsize : n < d := by
    by_contra! h
    have h1 := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hd h)).mp hdv)
    exact hn b (by simpa [h1] using he.symm)
  have hlocal : (b*d)^2 ≡ d [MOD n.factorial] := by
    have eq : (b*d)^2 = (n.factorial + 1)*d := by rw [← he]; ring
    have h : n.factorial + 1 ≡ 1 [MOD n.factorial] := by
      simp
    simpa [eq] using h.mul_right d
  exact hc d hsize hs ⟨b*d,hlocal⟩ (cube_of_powerful (Nat.succ_pos _) hp hs he)

end OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R2
