import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Comparing the trace Euler product with Artin's determinant factors

Source: https://mathoverflow.net/questions/377078
Credit: @samuelmichelich
Agent: codex
Model: gpt-6.2-astra

The question defines the trace character as zero at ramified primes. We compare
the two products after omitting those same finitely many places from the Artin
product. Its omitted inertia-invariant factors are finite in number. The first
assertion concerns the local factors at each complex s in Re(s)>1/2. Omitting
the finitely many zero denominators gives the absolute comparison on the tail.
The second assertion concerns the actual Euler products on the real axis for
four copies of the trivial character over the rational field.

The source requests observations. A comment asks whether M/L is holomorphic
and nonzero on the entire half-plane. The example tests that question directly.
-/

namespace OMA.S_mo_377078

open NumberField IsDedekindDomain Filter
open scoped Topology Classical

abbrev PrimePlace (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

/-- An arithmetic Frobenius representative at an unramified prime, using a
choice of prime above it and its action on the residue field. -/
def IsFrob {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (P : PrimePlace K) (g : L ≃ₐ[K] L) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver P.asIdeal ∧
    ∀ b : 𝓞 L, RingOfIntegers.mapRingEquiv g.toRingEquiv b - b^P.asIdeal.absNorm ∈ Q

noncomputable def primeVariable {K : Type} [Field K] [NumberField K]
    (s : ℂ) (P : PrimePlace K) : ℂ := (P.asIdeal.absNorm : ℂ)^(-s)

/-- The reciprocal trace Euler factor; it equals one at each ramified prime. -/
noncomputable def traceDen {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    {m : ℕ} (ρ : (L ≃ₐ[K] L) →* Matrix (Fin m) (Fin m) ℂ)
    (g : PrimePlace K → L ≃ₐ[K] L) (S : Finset (PrimePlace K)) (s : ℂ) (P : PrimePlace K) : ℂ :=
  if P ∈ S then 1 else 1 - (ρ (g P)).trace * primeVariable s P

/-- Reciprocal determinant factor for the incomplete Artin product. -/
noncomputable def detDen {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    {m : ℕ} (ρ : (L ≃ₐ[K] L) →* Matrix (Fin m) (Fin m) ℂ)
    (g : PrimePlace K → L ≃ₐ[K] L) (S : Finset (PrimePlace K)) (s : ℂ) (P : PrimePlace K) : ℂ :=
  if P ∈ S then 1 else (1 - primeVariable s P • ρ (g P)).det

noncomputable def traceFour (s : ℝ) (p : Nat.Primes) : ℝ :=
  1 / (1 - 4*(p.val : ℝ)^(-s))

noncomputable def artinFour (s : ℝ) (p : Nat.Primes) : ℝ :=
  1 / (1 - (p.val : ℝ)^(-s))^4

theorem main :
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] (m : ℕ)
      (ρ : (L ≃ₐ[K] L) →* Matrix (Fin m) (Fin m) ℂ)
      (g : PrimePlace K → L ≃ₐ[K] L) (S : Finset (PrimePlace K)),
      (∀ P : PrimePlace K, P ∈ S ↔ P.asIdeal.ramificationIdxIn (𝓞 L) ≠ 1) →
      (∀ P : PrimePlace K, P ∉ S → IsFrob P (g P)) →
      ∀ s : ℂ, 1/2 < s.re →
        (∀ᶠ P in cofinite, traceDen ρ g S s P ≠ 0) ∧
        Summable (fun P => ‖detDen ρ g S s P / traceDen ρ g S s P - 1‖)) ∧
    (∀ s : ℝ, 2 < s → Multipliable (traceFour s) ∧ Multipliable (artinFour s)) ∧
    Tendsto (fun s : ℝ => (∏' p : Nat.Primes, traceFour s p) /
      (∏' p : Nat.Primes, artinFour s p)) (𝓝[>] 2) atTop := by
  sorry

end OMA.S_mo_377078
