import OMAStatements.S_mo_101134

-- Reduction mo-101134.R1 of Convolution Estimates on a Smooth Manifold
-- Credit: @TeranUpchurch
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split by the order r of the C^r norm.
-- H1 (r = 0): the sup-norm commutator estimate on the manifold,
--   sup |(fg) * φ_ℓ - (f * φ_ℓ)(g * φ_ℓ)| ≤ C ℓ^(2a) ‖f‖_a ‖g‖_a.
--   This is the heart of the estimate: the chart-wise mollifications of f and g differ between
--   charts at order ℓ^a, and the cross terms must be paired (using the evenness of φ) to reach ℓ^(2a).
-- H2 (r ≥ 1): the derivative estimates, ‖...‖_{C^r} ≤ C ℓ^(2a-r) ‖f‖_a ‖g‖_a, where every
--   derivative falling on a mollified factor costs a factor ℓ⁻¹.

namespace OMA.R_mo_101134_R1

open MeasureTheory Manifold OMA.S_mo_101134
open scoped ENNReal NNReal ContDiff

/-- The commutator estimate in the sup norm (order `r = 0`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
    (ι : Type) [Fintype ι] (e : ι → OpenPartialHomeomorph M (E n))
    (ψ : SmoothPartitionOfUnity ι (𝓡 n) M),
    (∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) →
    ψ.IsSubordinate (fun i => (e i).source) →
    ∀ φ : E n → ℝ, IsStandardMollifier φ →
    ∀ a : ℝ≥0, 0 < a → a ≤ 1 →
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      ∀ f g : M → ℝ, holderNormM e ψ a f ≠ ⊤ → holderNormM e ψ a g ≠ ⊤ →
        crNormM e ψ 0 (fun p => mollify e ψ φ ℓ (fun q => f q * g q) p -
            mollify e ψ φ ℓ f p * mollify e ψ φ ℓ g p) ≤
          ENNReal.ofReal (C * ℓ ^ (2 * (a : ℝ))) *
            holderNormM e ψ a f * holderNormM e ψ a g

/-- The commutator estimate in the `C^r` norm for every order `r ≥ 1`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
    (ι : Type) [Fintype ι] (e : ι → OpenPartialHomeomorph M (E n))
    (ψ : SmoothPartitionOfUnity ι (𝓡 n) M),
    (∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) →
    ψ.IsSubordinate (fun i => (e i).source) →
    ∀ φ : E n → ℝ, IsStandardMollifier φ →
    ∀ a : ℝ≥0, 0 < a → a ≤ 1 → ∀ r : ℕ, 1 ≤ r →
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      ∀ f g : M → ℝ, holderNormM e ψ a f ≠ ⊤ → holderNormM e ψ a g ≠ ⊤ →
        crNormM e ψ r (fun p => mollify e ψ φ ℓ (fun q => f q * g q) p -
            mollify e ψ φ ℓ f p * mollify e ψ φ ℓ g p) ≤
          ENNReal.ofReal (C * ℓ ^ (2 * (a : ℝ) - r)) *
            holderNormM e ψ a f * holderNormM e ψ a g

theorem main : H1 → H2 → type_of% @OMA.S_mo_101134.main := by
  intro h1 h2 n M _ _ _ _ _ ι _ e ψ he hψ φ hφ a ha0 ha1 r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨ℓ₀, h0, C, hC⟩ := h1 n M ι e ψ he hψ φ hφ a ha0 ha1
    refine ⟨ℓ₀, h0, C, fun ℓ hℓ hℓ' f g hf hg => ?_⟩
    simpa using hC ℓ hℓ hℓ' f g hf hg
  · exact h2 n M ι e ψ he hψ φ hφ a ha0 ha1 r hr

end OMA.R_mo_101134_R1
