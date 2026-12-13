import Mathlib

/-!
# Gaussian primes in coprime residue classes

Source: https://mathoverflow.net/questions/487547
Credit: @romechenko

The Gaussian analogue of Dirichlet's theorem uses congruences in
`ℤ[i]`, hence a translate of a two-dimensional lattice. The prime
number theorem in Gaussian progressions gives divergence of the sum
of reciprocal norms; rational primes that stay prime have square
norm and contribute a convergent sum. The last two conjuncts exhibit
the issues with the proposed cyclic quotient and with inferring a
prime on the line of real part one from a congruence modulo `2i`.
-/

namespace OMA.S_mo_487547

abbrev GI := GaussianInt

def InClass (m a z : GI) : Prop :=
  Prime z ∧ m ∣ z - a

theorem main :
    (∀ m a : GI, m ≠ 0 → IsCoprime m a →
      (¬ Summable (fun z : {z : GI // InClass m a z} => ((z.val.norm : ℤ) : ℝ)⁻¹)) ∧
      {z : GI | InClass m a z ∧ z.norm.natAbs.Prime}.Infinite) ∧
    (let twoI : GI := ⟨0, 2⟩
     IsEmpty ((GI ⧸ Ideal.span ({twoI} : Set GI)) ≃+* ZMod 4)) ∧
    (let twoI : GI := ⟨0, 2⟩
     let p : GI := ⟨3, 0⟩
     InClass twoI 1 p ∧ p.re ≠ 1 ∧ ¬ p.norm.natAbs.Prime) := by
  sorry

end OMA.S_mo_487547
