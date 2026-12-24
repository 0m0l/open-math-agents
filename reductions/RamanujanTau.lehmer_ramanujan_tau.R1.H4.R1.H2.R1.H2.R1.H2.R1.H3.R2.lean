import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Reduction RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3.R2 of step RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @Gallium71

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2

/-
A finite polynomial test at the varying modulus p^6.

The first step applies the stronger prime sieve, including the fourteenth binary digit.
For the second step use the level two parameter y = -64 Δ(2z)/Δ(z).
If G has coefficients a, H has coefficients b and S has coefficients d, then
(-1/64)^(p-1) τ(p) is the coefficient at p-1 of S^9 G^10 exp(-p H/G).
All terms after the sixth vanish modulo p^6 in this coefficient.
Hecke's estimate and his recurrence imply |τ(p)| < 2 p^6.
The hypothesis modulo 23 then makes the test exact.

The third step asks only for nondivisibility of the reduced numerator of an
explicit rational number. Each polynomial uses the coefficients from 0 through p-1.
-/

open RamanujanTau

/-- Combined restrictions on a prime zero in the progression of the parent step. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3316799 ≤ p → p % 331680 = 331679 → τ p = 0 →
  1213229187071999 ≤ p ∧ p % 3094972416000 = 3094972415999 ∧
  (p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) ∧ (p % 23)^11 % 23 = 22

/-- An exact six-term polynomial criterion. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 23 < p → (τ p : ZMod 23) = 0 →
  let a : ℕ → ℚ := fun i => ∏ j ∈ Finset.range i, (4*(j:ℚ)+3)^2 / (16*((j:ℚ)+1)^2)
  let b : ℕ → ℚ := fun i => 2*a i*∑ j ∈ Finset.range i, (4/(4*(j:ℚ)+3) - 1/((j:ℚ)+1))
  let d : ℕ → ℚ := fun i => ∏ j ∈ Finset.range i, (2*(j:ℚ)-1)/(2*((j:ℚ)+1))
  let poly := fun f : ℕ → ℚ => ∑ j ∈ Finset.range p, Polynomial.monomial j (f j)
  let w : ℚ := ∑ i ∈ Finset.range 6, (-(p:ℚ))^i / (i.factorial:ℚ) *
    (poly d ^ 9 * poly a ^ (10-i) * poly b ^ i).coeff (p-1)
  (p:ℤ)^6 ∣ w.num ↔ τ p = 0

/-- The remaining arithmetic problem on the primes surviving the sieve. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 1213229187071999 ≤ p → p % 3094972416000 = 3094972415999 →
  (p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) → (p % 23)^11 % 23 = 22 →
  let a : ℕ → ℚ := fun i => ∏ j ∈ Finset.range i, (4*(j:ℚ)+3)^2 / (16*((j:ℚ)+1)^2)
  let b : ℕ → ℚ := fun i => 2*a i*∑ j ∈ Finset.range i, (4/(4*(j:ℚ)+3) - 1/((j:ℚ)+1))
  let d : ℕ → ℚ := fun i => ∏ j ∈ Finset.range i, (2*(j:ℚ)-1)/(2*((j:ℚ)+1))
  let poly := fun f : ℕ → ℚ => ∑ j ∈ Finset.range p, Polynomial.monomial j (f j)
  let w : ℚ := ∑ i ∈ Finset.range 6, (-(p:ℚ))^i / (i.factorial:ℚ) *
    (poly d ^ 9 * poly a ^ (10-i) * poly b ^ i).coeff (p-1)
  ¬ (p:ℤ)^6 ∣ w.num

theorem main : H1 → H2 → H3 → OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro sieve criterion arithmetic p hp lower hr _ h23 hz
  obtain ⟨hl,hres,h7,hn⟩ := sieve p hp lower hr hz
  exact arithmetic p hp hl hres h7 hn ((criterion p hp (by omega) h23).mpr hz)

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2
