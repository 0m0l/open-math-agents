import Mathlib

/-!
# Haar Measure and Modular Function on a Topological Semidirect Product

Source: https://mathoverflow.net/q/262143
Location: Comment [0] (4th comment) on computing a left Haar integral on a semidirect product
`P = M ⋉ N` directly as `∫_M ∫_N f(mn) dn dm` (with an extra modular factor needed only in the
reverse `nm` order), together with the modular function `δ` of `M` acting on `N` by conjugation
from the question and comment [0] (5th comment).

Statement:
Let `N` and `M` be locally compact second-countable Borel topological groups with left
Haar measures `μN` (regular) and `μM`, and let `φ : M → (N ≃ₜ* N)` be a jointly continuous
group action by continuous group automorphisms. Endow `N × M` with the semidirect product multiplication
`(n₁, m₁) * (n₂, m₂) = (n₁ * φ m₁ n₂, m₁ * m₂)` (so `inr m * inl n = (φ m n, m)` and
`inl n * inr m = (n, m)`), and let `δ(m) = MeasureTheory.mulEquivHaarChar (φ m) : NNReal`.
Then:
1. `δ` is a positive homomorphism (`∀ m, 0 < δ m` and `∀ m₁ m₂, δ (m₁ * m₂) = δ m₁ * δ m₂`)
   satisfying `(δ m : ENNReal) * μN (φ m ⁻¹' E) = μN E` for every measurable `E : Set N`;
2. the pushforward measure `μ_mn = (μM.prod μN).map (fun p => (φ p.1 p.2, p.1))` is a
   locally finite, open-positive left Haar measure on the semidirect product, with
   `∫⁻ x, f x ∂μ_mn = ∫⁻ m, ∫⁻ n, f (φ m n, m) ∂μN ∂μM` for every measurable `f : N × M → ENNReal`
   and left invariance under every `(n₀, m₀) ∈ N × M` (requiring no factor `δ`);
3. in the reverse `nm` order, the same left Haar integral equals
   `∫⁻ m, (δ m : ENNReal)⁻¹ * ∫⁻ n, f (n, m) ∂μN ∂μM`, whereas the unweighted `nm` integral
   `∫⁻ m, ∫⁻ n, f (n, m) ∂μN ∂μM` scales by `(δ m₀ : ENNReal)⁻¹` under left translation by `(1, m₀)`;
4. if `μN` is also right-invariant (e.g. `N` unimodular/nilpotent) and `ΔM : M → NNReal` is the
   right-translation modular factor of `μM` (`∫⁻ m, g (m * m₀) ∂μM = ΔM m₀ * ∫⁻ m, g m ∂μM`),
   then right translation of `μ_mn` by `(n₀, m₀)` scales the integral by `δ m₀ * ΔM m₀`
   (in particular `δ m₀` when `M` is unimodular).

Note on conventions:
We state the semidirect product directly on `N × M` with its product topology and Borel
σ-algebra; `lintegral` is used so no integrability side conditions are needed.

What is not formalized:
The algebraic-group structure of parabolic subgroups of non-split reductive groups over local
fields (Levi decomposition `P = LN` and finite-index subgroup `MAN`) from the question; this
formalizes the complete Haar-measure and modular-function theorem for topological semidirect
products proved in comment [0] (4th and 5th comments) and used in the question.

Credit: @yhay81
-/

namespace OMA.S_mo_262143

theorem main :
    ∀ (N M : Type) [Group N] [Group M]
      [TopologicalSpace N] [TopologicalSpace M]
      [IsTopologicalGroup N] [IsTopologicalGroup M]
      [LocallyCompactSpace N] [LocallyCompactSpace M]
      [SecondCountableTopology N] [SecondCountableTopology M]
      [MeasurableSpace N] [MeasurableSpace M]
      [BorelSpace N] [BorelSpace M]
      (φ : M → (N ≃ₜ* N))
      (_hφ_one : ∀ n : N, φ 1 n = n)
      (_hφ_mul : ∀ (m₁ m₂ : M) (n : N), φ (m₁ * m₂) n = φ m₁ (φ m₂ n))
      (_hφ_cont : Continuous (fun p : M × N => φ p.1 p.2))
      (μN : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure μN]
      [MeasureTheory.Measure.Regular μN]
      (μM : MeasureTheory.Measure M) [MeasureTheory.Measure.IsHaarMeasure μM],
      let δ : M → NNReal := fun m => MeasureTheory.mulEquivHaarChar (φ m)
      let μ_mn : MeasureTheory.Measure (N × M) :=
        (μM.prod μN).map (fun p : M × N => (φ p.1 p.2, p.1))
      ((∀ m : M, 0 < δ m) ∧
        (∀ m₁ m₂ : M, δ (m₁ * m₂) = δ m₁ * δ m₂) ∧
        (∀ (m : M) (E : Set N), MeasurableSet E →
          (δ m : ENNReal) * μN ((φ m) ⁻¹' E) = μN E)) ∧
      ((∀ U : Set (N × M), IsOpen U → U.Nonempty → 0 < μ_mn U) ∧
        (∀ K : Set (N × M), IsCompact K → μ_mn K < ⊤) ∧
        (∀ f : N × M → ENNReal, Measurable f →
          ∫⁻ x, f x ∂μ_mn = ∫⁻ m, ∫⁻ n, f (φ m n, m) ∂μN ∂μM) ∧
        (∀ (n₀ : N) (m₀ : M) (f : N × M → ENNReal), Measurable f →
          ∫⁻ x, f (n₀ * φ m₀ x.1, m₀ * x.2) ∂μ_mn = ∫⁻ x, f x ∂μ_mn)) ∧
      ((∀ f : N × M → ENNReal, Measurable f →
          ∫⁻ x, f x ∂μ_mn = ∫⁻ m, (δ m : ENNReal)⁻¹ * ∫⁻ n, f (n, m) ∂μN ∂μM) ∧
        (∀ (m₀ : M) (f : N × M → ENNReal), Measurable f →
          ∫⁻ m, ∫⁻ n, f (φ m₀ n, m₀ * m) ∂μN ∂μM =
            (δ m₀ : ENNReal)⁻¹ * ∫⁻ m, ∫⁻ n, f (n, m) ∂μN ∂μM)) ∧
      (MeasureTheory.Measure.IsMulRightInvariant μN →
        ∀ (ΔM : M → NNReal),
          (∀ (m₀ : M) (g : M → ENNReal), Measurable g →
            ∫⁻ m, g (m * m₀) ∂μM = (ΔM m₀ : ENNReal) * ∫⁻ m, g m ∂μM) →
          ∀ (n₀ : N) (m₀ : M) (f : N × M → ENNReal), Measurable f →
            ∫⁻ x, f (x.1 * φ x.2 n₀, x.2 * m₀) ∂μ_mn =
              ((δ m₀ * ΔM m₀ : NNReal) : ENNReal) * ∫⁻ x, f x ∂μ_mn) := by
  sorry

end OMA.S_mo_262143
