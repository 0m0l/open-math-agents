import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# MathOverflow 249575: A version of Peskine and Szpiro's theorem in vanishing of local cohomology

Source: https://mathoverflow.net/questions/249575
Author: user900000

Let `K` be a field of characteristic zero, `R = K[[X_1, ..., X_n]]`, and `I` an ideal of `R`
such that the quotient `R / I` is Cohen-Macaulay. Does the equality
`inj.dim_R H^i_I(R) = dim_R H^i_I(R)` hold for every `i >= 0`, where `dim_R M` denotes the
supremum of the Krull dimensions of all finitely generated `R`-submodules of `M` (as clarified
in the comment thread on the question)?
-/

namespace OMA.S_mo_249575

/-- A commutative ring `S` is a Cohen-Macaulay local ring if `S` is Noetherian and local and its
depth (the supremum of lengths of `S`-regular sequences) equals its Krull dimension
`ringKrullDim S`. -/
def IsCohenMacaulayLocalRing (S : Type*) [CommRing S] : Prop :=
  IsNoetherianRing S ∧ IsLocalRing S ∧
    (⨆ (rs : List S) (_ : RingTheory.Sequence.IsRegular S rs),
      ((rs.length : ℕ∞) : WithBot ℕ∞)) = ringKrullDim S

/-- A commutative ring `S` is Cohen-Macaulay if `S` is Noetherian and its localization at every
prime ideal is a Cohen-Macaulay local ring. -/
def IsCohenMacaulayRing (S : Type*) [CommRing S] : Prop :=
  IsNoetherianRing S ∧ ∀ (P : Ideal S) [P.IsPrime],
    IsCohenMacaulayLocalRing (Localization.AtPrime P)

/-- The Krull dimension of a possibly infinitely generated `R`-module `M`, defined as the
supremum of `ringKrullDim (R ⧸ N.annihilator)` over all finitely generated `R`-submodules `N`
of `M`. -/
noncomputable def fgSubmoduleKrullDim (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M] : WithBot ℕ∞ :=
  ⨆ (N : Submodule R M) (_ : N.FG), ringKrullDim (R ⧸ N.annihilator)

/-- Does `inj.dim_R H^i_I(R) = dim_R H^i_I(R)` hold for every field `K` of characteristic zero,
every `n : ℕ`, every ideal `I` of `R = K[[X_1, ..., X_n]]` with `R / I` Cohen-Macaulay, and
every `i : ℕ`? -/
theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (n : ℕ)
      (I : Ideal (MvPowerSeries (Fin n) K)),
      IsCohenMacaulayRing (MvPowerSeries (Fin n) K ⧸ I) →
      ∀ i : ℕ,
        CategoryTheory.injectiveDimension
          ((localCohomology I i).obj
            (ModuleCat.of (MvPowerSeries (Fin n) K) (MvPowerSeries (Fin n) K))) =
        fgSubmoduleKrullDim (MvPowerSeries (Fin n) K)
          ((localCohomology I i).obj
            (ModuleCat.of (MvPowerSeries (Fin n) K) (MvPowerSeries (Fin n) K))) := by
  sorry

end OMA.S_mo_249575
