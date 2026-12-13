import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Density of primes represented by an indefinite binary quadratic form in a box

Source: https://mathoverflow.net/questions/136092
Credit: @neoKMS0

The first question asks whether the two ratios have the same limit for primitive
indefinite integral binary forms of a nonsquare discriminant with one proper
class per genus. A genus here is defined by proper equivalence over the reals
and every ring of p-adic integers. An integral cutoff suffices for the box,
since its coordinates are integers.

The denominator for the box uses the maximum absolute value of the form on
the box, including negative values. The numerator counts positive primes.
-/

namespace OMA.S_mo_136092

open Filter
open scoped Topology

structure BinaryForm where
  a : ℤ
  b : ℤ
  c : ℤ

def BinaryForm.discriminant (Q : BinaryForm) : ℤ := Q.b ^ 2 - 4 * Q.a * Q.c

def BinaryForm.primitive (Q : BinaryForm) : Prop :=
  Nat.gcd Q.a.natAbs (Nat.gcd Q.b.natAbs Q.c.natAbs) = 1

def BinaryForm.value (Q : BinaryForm) {R : Type*} [CommRing R] (x y : R) : R :=
  (Q.a : R) * x ^ 2 + (Q.b : R) * x * y + (Q.c : R) * y ^ 2

def equivalentOver (R : Type*) [CommRing R] (Q Q' : BinaryForm) : Prop :=
  ∃ g : Matrix.SpecialLinearGroup (Fin 2) R,
    ∀ v : Fin 2 → R,
      Q.value (v 0) (v 1) =
        Q'.value (((g : Matrix (Fin 2) (Fin 2) R).mulVec v) 0)
          (((g : Matrix (Fin 2) (Fin 2) R).mulVec v) 1)

def oneClassPerGenus (D : ℤ) : Prop :=
  ∀ Q Q' : BinaryForm, Q.primitive → Q'.primitive →
    Q.discriminant = D → Q'.discriminant = D →
    equivalentOver ℝ Q Q' →
    (∀ (p : ℕ) [Fact p.Prime], equivalentOver (PadicInt p) Q Q') →
    equivalentOver ℤ Q Q'

noncomputable def box (B : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(B : ℤ)) B) ×ˢ (Finset.Icc (-(B : ℤ)) B)

noncomputable def boxMagnitude (Q : BinaryForm) (B : ℕ) : ℕ :=
  (box B).sup fun xy => (Q.value xy.1 xy.2).natAbs

noncomputable def boxPrimes (Q : BinaryForm) (B : ℕ) : Finset ℕ :=
  ((box B).image fun xy => (Q.value xy.1 xy.2).toNat).filter Nat.Prime

noncomputable def representedPrimes (Q : BinaryForm) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter fun p =>
    p.Prime ∧ ∃ x y : ℤ, Q.value x y = (p : ℤ)

theorem main : ∀ Q : BinaryForm, Q.primitive → 0 < Q.discriminant →
    ¬ IsSquare Q.discriminant → oneClassPerGenus Q.discriminant →
    ∃ d : ℝ,
      Tendsto (fun B : ℕ => (boxPrimes Q B).card / (Nat.primeCounting (boxMagnitude Q B) : ℝ))
        atTop (𝓝 d) ∧
      Tendsto (fun N : ℕ => (representedPrimes Q N).card / (Nat.primeCounting N : ℝ))
        atTop (𝓝 d) := by
  sorry

end OMA.S_mo_136092
