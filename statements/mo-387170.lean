import Mathlib

/-!
# Spectral theorem for unbounded operators

Source: https://mathoverflow.net/questions/387170
Credit: @CydeWeys

If `A` is a self-adjoint unbounded operator on a complex Hilbert space `H` with spectral
resolution `E` (a projection-valued Borel measure on `ℝ` representing `A` via
`A.domain = {x | ∫ t ^ 2 dμ_x < ∞}` and `⟪x, A x⟫ = ∫ t dμ_x` on `A.domain`, where
`μ_x(S) = ‖E S x‖ ^ 2`), and `B ∈ B(H)` is a bounded linear operator satisfying `B A ⊆ A B`,
then `B` commutes with every spectral projection `E S` (`S` Borel measurable).

Note: By complex polarization on `A.domain` and density of `A.domain` in `H`, the quadratic
form `⟪x, A x⟫ = ∫ t dμ_x` on `A.domain` uniquely characterizes `A = ∫ t dE(t)` from the
axioms of `E` alone.
-/

namespace OMA.S_mo_387170

open scoped InnerProductSpace

/-- A projection-valued Borel measure on `ℝ` acting on a complex Hilbert space `H`. -/
structure IsSpectralMeasure {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Set ℝ → (H →L[ℂ] H)) : Prop where
  proj : ∀ S : Set ℝ, MeasurableSet S → IsStarProjection (E S)
  empty : E ∅ = 0
  univ : E Set.univ = 1
  inter : ∀ S T : Set ℝ, MeasurableSet S → MeasurableSet T → E (S ∩ T) = E S * E T
  countAdd : ∀ (S : ℕ → Set ℝ), (∀ n, MeasurableSet (S n)) →
    Pairwise (Function.onFun Disjoint S) → ∀ x : H,
      HasSum (fun n => E (S n) x) (E (⋃ n, S n) x)

/-- The scalar spectral measure `S ↦ ‖E S x‖ ^ 2` associated with `E` and `x : H`. -/
noncomputable def spectralMeasure {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E) (x : H) :
    MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.ofMeasurable
    (fun S _ => ENNReal.ofReal (‖E S x‖ ^ 2))
    (by simp [hE.empty])
    (by
      intro f hf hdisj
      have hnorm : ∀ s : Set ℝ, MeasurableSet s → (⟪x, E s x⟫_ℂ).re = ‖E s x‖ ^ 2 := by
        intro s hs
        have hp := hE.proj s hs
        have h1 : E s (E s x) = E s x := by
          have hidem := congrArg (· x) hp.isIdempotentElem
          simpa [ContinuousLinearMap.mul_def] using hidem
        have h2 : (E s).adjoint = E s := hp.isSelfAdjoint
        calc (⟪x, E s x⟫_ℂ).re
            = (⟪x, E s (E s x)⟫_ℂ).re := by rw [h1]
          _ = (⟪(E s).adjoint x, E s x⟫_ℂ).re := by
                rw [ContinuousLinearMap.adjoint_inner_left]
          _ = (⟪E s x, E s x⟫_ℂ).re := by rw [h2]
          _ = ‖E s x‖ ^ 2 := by
                rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
                norm_cast
      have hsum := hE.countAdd f hf hdisj x
      have hre : HasSum (fun n => ‖E (f n) x‖ ^ 2) (‖E (⋃ n, f n) x‖ ^ 2) := by
        have h1 : HasSum (fun n => (⟪x, E (f n) x⟫_ℂ).re) (⟪x, E (⋃ n, f n) x⟫_ℂ).re :=
          Complex.reCLM.hasSum ((innerSL ℂ x).hasSum hsum)
        rw [hnorm (⋃ n, f n) (MeasurableSet.iUnion hf)] at h1
        exact h1.congr_fun (fun n => (hnorm (f n) (hf n)).symm)
      rw [← hre.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hre.summable])

/-- `E` is a spectral resolution of the unbounded operator `A : H →ₗ.[ℂ] H`. -/
structure IsSpectralResolution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Set ℝ → (H →L[ℂ] H)) (A : H →ₗ.[ℂ] H) : Prop where
  measure : IsSpectralMeasure E
  mem_domain_iff : ∀ x : H, x ∈ A.domain ↔
    MeasureTheory.Integrable (fun t : ℝ => t ^ 2) (spectralMeasure measure x)
  inner_apply_eq : ∀ x : A.domain,
    ⟪(x : H), A x⟫_ℂ = ∫ t : ℝ, (t : ℂ) ∂spectralMeasure measure x

/-- If `A` is a self-adjoint operator on a complex Hilbert space `H` with spectral resolution `E`,
and `B ∈ B(H)` satisfies `B A ⊆ A B`, then `B` commutes with every spectral projection `E S`. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →ₗ.[ℂ] H) (E : Set ℝ → (H →L[ℂ] H)) (B : H →L[ℂ] H),
      IsSelfAdjoint A →
      IsSpectralResolution E A →
      (∀ x : A.domain, ∃ hx : B (x : H) ∈ A.domain, B (A x) = A ⟨B (x : H), hx⟩) →
      ∀ S : Set ℝ, MeasurableSet S → B * E S = E S * B := by
  sorry

end OMA.S_mo_387170
