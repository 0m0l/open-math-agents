import Mathlib

/-!
# p-divisible groups and Breuil-Kisin modules with coefficients

Source: https://mathoverflow.net/questions/251501

Let `K` be a finite extension of `ℚ_p` with ring of integers `O_K` and residue field `k`. Choose a
uniformizer `π ∈ O_K` and let `E(u)` be the minimal (Eisenstein) polynomial of `π` over `W(k)`.
Let `φ : W(k)⟦u⟧ → W(k)⟦u⟧` be the ring endomorphism given by the Witt vector Frobenius on `W(k)`
and sending `u` to `u ^ p`. Under the Breuil–Kisin classification, `p`-divisible groups over `O_K`
correspond to finite free `W(k)⟦u⟧`-modules `M` equipped with a `φ`-semilinear endomorphism `φ_M`
whose `φ`-linearization has cokernel killed by `E(u)`; when the `p`-divisible group is endowed
with an action of a finite flat `ℤ_p`-algebra `R`, `M` is naturally an `(R ⊗_{ℤ_p} W(k))⟦u⟧`-module
with `R`-linear `φ_M`.

While freeness over `(R ⊗_{ℤ_p} W(k))⟦u⟧` fails for arbitrary finite flat `ℤ_p`-algebras `R`
(as the author notes; e.g. `R = ℤ_p × ℤ_p`), this file formalizes the question of whether `M` is
necessarily free over `(R ⊗_{ℤ_p} W(k))⟦u⟧` whenever `R` is the ring of integers of a finite
extension `F` of `ℚ_p`.
-/

namespace OMA.S_mo_251501

open Polynomial PowerSeries TensorProduct

/-- Ring of integers `O_L` of a `ℚ_[p]`-extension `L`, as the integral closure of `ℤ_[p]` in `L`. -/
abbrev RingOfIntegers (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra ℤ_[p] L] : Type :=
  ↥(integralClosure ℤ_[p] L)

/-- A ring endomorphism `φ : W(k)⟦u⟧ →+* W(k)⟦u⟧` is the Breuil–Kisin Frobenius if it acts as the
Witt vector Frobenius on `W(k)` and sends `u` to `u ^ p`. -/
def IsBKFrobenius (p : ℕ) [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    (φ : PowerSeries (WittVector p k) →+* PowerSeries (WittVector p k)) : Prop :=
  (∀ w : WittVector p k, φ (PowerSeries.C w) = PowerSeries.C (WittVector.frobenius w)) ∧
    φ PowerSeries.X = PowerSeries.X ^ p

/-- Every Breuil–Kisin module `(M, φM)` over `W(k)⟦u⟧` (associated to a `p`-divisible group over
`O_K`, for any prime `p` and any finite extension `K / ℚ_[p]`) endowed with a compatible action of
the ring of integers `R = O_F` of a finite extension `F / ℚ_[p]` is free as a module over
`(R ⊗_{ℤ_[p]} W(k))⟦u⟧`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [Field K] [Algebra ℤ_[p] K] [Algebra ℚ_[p] K]
      [IsScalarTower ℤ_[p] ℚ_[p] K] [FiniteDimensional ℚ_[p] K],
      let OK := RingOfIntegers p K
      ∀ [IsLocalRing OK],
        let k := IsLocalRing.ResidueField OK
        let W := WittVector p k
        ∀ [CharP k p] [Algebra ℤ_[p] W] [Algebra W OK] [IsScalarTower ℤ_[p] W OK]
          (_ : ∀ w : W, IsLocalRing.residue OK (algebraMap W OK w) = WittVector.constantCoeff w)
          (π : OK) (_ : Irreducible π)
          (φ : PowerSeries W →+* PowerSeries W) (_ : IsBKFrobenius p φ)
          (F : Type) [Field F] [Algebra ℤ_[p] F] [Algebra ℚ_[p] F]
          [IsScalarTower ℤ_[p] ℚ_[p] F] [FiniteDimensional ℚ_[p] F],
          let R := RingOfIntegers p F
          let S := PowerSeries W
          let SR := PowerSeries (R ⊗[ℤ_[p]] W)
          letI : Algebra S SR :=
            RingHom.toAlgebra (PowerSeries.map Algebra.TensorProduct.includeRight.toRingHom)
          letI : Algebra R SR :=
            RingHom.toAlgebra
              (PowerSeries.C.comp
                (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[ℤ_[p]] W))
          ∀ (M : Type) [AddCommGroup M] [Module SR M],
            letI : Module S M := Module.compHom M (algebraMap S SR)
            letI : Module R M := Module.compHom M (algebraMap R SR)
            Module.Finite S M →
            Module.Free S M →
            ∀ (φM : M →+ M),
              (∀ (s : S) (m : M), φM (s • m) = φ s • φM m) →
              (∀ (r : R) (m : M), φM (r • m) = r • φM m) →
              (∀ m : M,
                (Polynomial.aeval (PowerSeries.X : S) (minpoly W π)) • m ∈
                  Submodule.span S (Set.range φM)) →
              Module.Free SR M := by
  sorry

end OMA.S_mo_251501
