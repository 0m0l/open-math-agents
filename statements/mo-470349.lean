import Mathlib

/-!
# Specialization map Chow groups preserves algebraic equivalence

Source: https://mathoverflow.net/questions/470349
Credit: @qadmium
Conventions: Fulton, Intersection Theory §§10.3 and 20.3. Work on integral cycles, with i = dimension
(d − codimension). For algebraic triviality use Achter–Casalaina-Martin–Vial, arXiv:1610.06586v3,
Definition 3.17 and Lemma 3.18. Shrink the smooth parameter curve to an affine neighborhood of the
two rational points. A dominating integral family over it is flat. Rationally trivial cycles are
algebraically trivial, so the test on representatives is equivalent to the one on Chow groups.
In a projective embedding the generic fiber determines its flat closure: contract the homogeneous
ideal and reduce it modulo the maximal ideal. SpecialFiber asks for equality after sheafification
on the standard charts. The two smooth geometric fibers imply smoothness (Stacks 01V8).
Use generic local lengths for both fiber cycles (Stacks 02QV, 0H4H); adjoining the invertible
scaling coordinate of the punctured cone preserves these lengths.
-/

namespace OMA.S_mo_470349

open MvPolynomial

universe u

abbrev Forms (A : Type u) [CommRing A] (N : ℕ) := MvPolynomial (Fin N) A

variable {N : ℕ}

def ConePrime {A : Type u} [CommRing A] (I : Ideal (Forms A N)) : Prop :=
  I.IsPrime ∧ (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ∧
    ∃ j : Fin N, X j ∉ I

variable {K : Type u} [Field K]

def SmoothGeometric (I : Ideal (Forms K N)) (d : ℕ) : Prop :=
  ConePrime I ∧ ringKrullDim (Forms K N ⧸ I) = ↑(d + 1) ∧
  let L := AlgebraicClosure K
  let J := I.map (MvPolynomial.map (algebraMap K L))
  J.IsPrime ∧ ∀ x : Fin N → L, x ≠ 0 → (∀ f ∈ J, eval x f = 0) →
    let gradients := (fun f : Forms L N => fun j => eval x (pderiv j f)) '' (J : Set (Forms L N))
    Module.finrank L (Submodule.span L gradients) + (d + 1) = N

abbrev Component (I : Ideal (Forms K N)) (i : ℕ) :=
  {P : Ideal (Forms K N) // I ≤ P ∧ ConePrime P ∧ ringKrullDim (Forms K N ⧸ P) = ↑(i + 1)}

abbrev Cycles (I : Ideal (Forms K N)) (i : ℕ) := Component I i →₀ ℤ

noncomputable def mult {I : Ideal (Forms K N)} {i : ℕ}
    (P : Component I i) (J : Ideal (Forms K N)) : ℤ :=
  letI : P.val.IsPrime := P.property.2.1.1
  let A := Localization.AtPrime P.val
  let J' := J.map (algebraMap (Forms K N) A)
  ((Module.length A (A ⧸ J')).toNat : ℤ)

def FiberDifference {I : Ideal (Forms K N)} {i : ℕ} (z : Cycles I i) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A),
    Algebra.Smooth K A ∧ ringKrullDim A = 1 ∧
    ∃ (a b : A →ₐ[K] K) (J : Ideal (Forms A N)),
      ConePrime J ∧ I.map (MvPolynomial.map (algebraMap K A)) ≤ J ∧
      (∀ x : A, C x ∈ J → x = 0) ∧ ringKrullDim (Forms A N ⧸ J) = ↑(i + 2) ∧
      ∀ P, z P = mult P (J.map (MvPolynomial.map a.toRingHom)) -
        mult P (J.map (MvPolynomial.map b.toRingHom))

def AlgebraicallyTrivial {I : Ideal (Forms K N)} {i : ℕ} (z : Cycles I i) : Prop :=
  z ∈ AddSubgroup.closure {w : Cycles I i | FiberDifference w}

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

noncomputable def reduction (I : Ideal (Forms (FractionRing R) N)) :
    Ideal (Forms (IsLocalRing.ResidueField R) N) :=
  (I.comap (MvPolynomial.map (algebraMap R (FractionRing R)))).map
    (MvPolynomial.map (IsLocalRing.residue R))

def SpecialFiber (I : Ideal (Forms (FractionRing R) N))
    (J : Ideal (Forms (IsLocalRing.ResidueField R) N)) : Prop :=
  reduction R I ≤ J ∧
    ∀ f ∈ J, ∀ j : Fin N, ∃ m : ℕ, X j ^ m * f ∈ reduction R I

theorem main :
    ∀ (R : Type u) [CommRing R] [IsDomain R] (hR : IsDiscreteValuationRing R),
    letI := hR
    ∀ (N d : ℕ) (I : Ideal (Forms (FractionRing R) N))
      (J : Ideal (Forms (IsLocalRing.ResidueField R) N)),
      SmoothGeometric I d → SmoothGeometric J d → SpecialFiber R I J →
      ∀ (i : ℕ) (z : Cycles I i) (w : Cycles J i),
        (∀ P, w P = ∑ Q ∈ z.support, z Q * mult P (reduction R Q.val)) →
        AlgebraicallyTrivial z → AlgebraicallyTrivial w := by
  sorry

end OMA.S_mo_470349
