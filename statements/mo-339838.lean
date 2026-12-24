import Mathlib

/-!
# Modules supported in codimension >= 1 form a Serre subcategory and torsion class

Source: https://mathoverflow.net/questions/339838 (first comment on the
question, noting that coherent sheaves supported in codimension at least `1`
form a Serre subcategory, and even a torsion class, in the category of
coherent sheaves).

We formalize the affine/algebraic version over any commutative ring `R`
(matching sheaves on `Spec R` via modules over `R`). An `R`-module `M` is
supported in codimension at least `1` if its localization at every minimal
prime ideal of `R` vanishes, expressed elementwise as:
`SupportedCodimGe1 R M := ∀ p : Ideal R, p ∈ minimalPrimes R → ∀ x : M, ∃ s : R, s ∉ p ∧ s • x = 0`.

We state:
1. (Localization characterization) `SupportedCodimGe1 R M` holds iff for every
   `p ∈ minimalPrimes R` (with `p.IsPrime`), `LocalizedModule p.primeCompl M` is
   `Subsingleton`.
2. (Domain specialization) If `IsDomain R`, then `SupportedCodimGe1 R M` is
   equivalent to `M` being torsion (`∀ x : M, ∃ s : R, s ≠ 0 ∧ s • x = 0`).
3. (Serre subcategory) For every short exact sequence `0 → A →f→ B →g→ C → 0`
   of `R`-modules (`Function.Injective f`, `Function.Surjective g`,
   `LinearMap.range f = LinearMap.ker g`),
   `SupportedCodimGe1 R B ↔ SupportedCodimGe1 R A ∧ SupportedCodimGe1 R C`.
   (Together with `Subsingleton M → SupportedCodimGe1 R M`, this says
   `SupportedCodimGe1 R` is a Serre subcategory.)
4. (Torsion class) `SupportedCodimGe1 R` is closed under arbitrary direct sums
   `DirectSum ι M`, and every `R`-module `M` admits a unique largest submodule
   `T : Submodule R M` with `SupportedCodimGe1 R T` whose quotient `M ⧸ T` is
   torsion-free with respect to `SupportedCodimGe1 R` (every submodule of
   `M ⧸ T` supported in codimension at least `1` is `⊥`).

What is not stated: the derived-category equivalence question in the body of
the post and the global non-affine scheme/coherent-sheaf formulation.

Credit: @yhay81
-/

namespace OMA.S_mo_339838

open scoped DirectSum

universe u v

def SupportedCodimGe1 (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ p : Ideal R, p ∈ minimalPrimes R → ∀ x : M, ∃ s : R, s ∉ p ∧ s • x = 0

theorem main :
    ∀ (R : Type u) [CommRing R],
      (∀ (M : Type v) [AddCommGroup M] [Module R M],
        SupportedCodimGe1 R M ↔
          ∀ (p : Ideal R), p ∈ minimalPrimes R → ∀ [p.IsPrime],
            Subsingleton (LocalizedModule p.primeCompl M)) ∧
      (IsDomain R →
        ∀ (M : Type v) [AddCommGroup M] [Module R M],
          SupportedCodimGe1 R M ↔ ∀ x : M, ∃ s : R, s ≠ 0 ∧ s • x = 0) ∧
      (∀ (A B C : Type v) [AddCommGroup A] [Module R A]
         [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
         (f : A →ₗ[R] B) (g : B →ₗ[R] C),
         Function.Injective f → Function.Surjective g →
         LinearMap.range f = LinearMap.ker g →
         (SupportedCodimGe1 R B ↔ SupportedCodimGe1 R A ∧ SupportedCodimGe1 R C)) ∧
      (∀ (ι : Type v) (M : ι → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, SupportedCodimGe1 R (M i)) →
        SupportedCodimGe1 R (⨁ i, M i)) ∧
      (∀ (M : Type v) [AddCommGroup M] [Module R M],
        ∃ T : Submodule R M,
          SupportedCodimGe1 R T ∧
          (∀ N : Submodule R M, SupportedCodimGe1 R N → N ≤ T) ∧
          (∀ N : Submodule R (M ⧸ T), SupportedCodimGe1 R N → N = ⊥)) := by
  sorry

end OMA.S_mo_339838
