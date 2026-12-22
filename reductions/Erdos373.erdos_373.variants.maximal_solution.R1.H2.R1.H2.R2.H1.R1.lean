import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2
import Mathlib.NumberTheory.Pell

/-! Reduce the smooth-neighbour sieve to an index bound and a finite test of
fundamental Pell units. The latter ranges over squarefree products of primes
below 101, one positive fundamental unit per nonsquare product, and the first
1100 powers. No list of smooth neighbours is assumed complete.

This follows Luca and Najman's smooth-neighbour approach and Katsurado's
preceding reduction using work by DanielZagaynov and jiyongparkphysics.
The squarefree-kernel argument adapts the 19-smooth calculation by joshwhiteley.
The cutoff leaves room for the sum of p+1 over primes below 101 (1085) and
the doubling bound for the remaining indices. -/

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1

open Pell Pell.Solution₁

def H1 : Prop :=
  ∀ (d : ℕ) (u : Solution₁ (d : ℤ)), IsFundamental u → ∀ k : ℕ,
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u^k).y → p < 101) → k ≤ 1100

def H2 : Prop :=
  ∀ (d : ℕ), Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p < 101) →
    ∀ (u : Solution₁ (d : ℤ)), IsFundamental u → ∀ k ≤ 1100,
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u^k).y → p < 101) →
      ∀ n : ℕ, (u^k).x = 2*(n : ℤ)-1 → 225 < n →
        ∃ p : ℕ, p.Prime ∧ p ∣ n*(n-1) ∧ ¬ p.factorial ∣ n*(n-1)

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2.H1 := by
  intro cutoff sieve n hn fac
  by_contra! smooth
  obtain ⟨d,b,hd,_,hfac,hsq⟩ := Nat.sq_mul_squarefree_of_pos
    (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n-1))
  have norm : (2*(n:ℤ)-1)^2 - (d:ℤ)*(2*(b:ℤ))^2 = 1 := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hfac
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h
    linear_combination -4*h
  let v := Solution₁.mk _ _ norm
  have hx : 1 < v.x := by change 1 < 2*(n:ℤ)-1; omega
  have hy : 0 ≤ v.y := by change 0 ≤ 2*(b:ℤ); positivity
  obtain ⟨u,hu⟩ := IsFundamental.exists_of_not_isSquare (by exact_mod_cast hd)
    (d_nonsquare_of_one_lt_x hx)
  obtain ⟨k,hk⟩ := hu.eq_pow_of_nonneg (lt_trans zero_lt_one hx) hy
  have dy : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u^k).y → p < 101 := by
    intro p hp h
    rw [← hk] at h
    change (p:ℤ) ∣ 2*(b:ℤ) at h
    have h' : p ∣ 2*b := by exact_mod_cast h
    rcases hp.dvd_mul.mp h' with h2 | hb
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    · apply smooth p hp
      rw [← hfac, sq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _
  have dd : d ∣ n*(n-1) := hfac ▸ dvd_mul_left ..
  obtain ⟨p,hp,hpn,bad⟩ := sieve d hsq (fun p hp h => smooth p hp (h.trans dd))
    u hu k (cutoff d u hu k dy) dy n (by rw [← hk]; rfl) hn
  exact bad (fac p hp hpn)

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1
