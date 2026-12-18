import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Higher-Dimensional Clifford-Algebraic Hopf Integral Formula (mo-408548)

In dimension `n = 1`, Hopf's isomorphism `[K, S¹] ≃ H¹(K, ℤ)` is represented on smooth
maps `f : K → S¹ ⊂ ℂ` by the normalized winding integral `(1 / (2π i)) ∫ (f' / f)`.

In every dimension `n ≥ 1`, replacing `ℂ` by the real Clifford algebra `Cl_{0, n+1}(ℝ)`
associated to the negative-definite quadratic form `Q_n(x) = -∑ x_i²` on `ℝ^{n+1}` yields
an exact higher-dimensional analogue:
1. Every unit vector `x ∈ Sⁿ ⊂ ℝ^{n+1}` is invertible in `Cl_{0, n+1}(ℝ)` with inverse
   `-ι(x)`, and the pseudoscalar `ω_n = e_0 e_1 ⋯ e_n` is invertible (playing the role
   of `i ∈ ℂ`).
2. For every differentiable map `f : ℝⁿ → Sⁿ ⊂ ℝ^{n+1}`, the Clifford-valued `n`-form
   `f⁻¹ (df)^{∧ n}` satisfies
   `-(1 / n!) • (ω_n⁻¹ * (f⁻¹ (df)^{∧ n})) = (f* vol_{Sⁿ}) · 1`
   pointwise in `Cl_{0, n+1}(ℝ)`, where `f* vol_{Sⁿ}` is the pullback of the round volume
   `n`-form on `Sⁿ`.
3. Dividing by the sphere surface area `Vol(Sⁿ) = 2 π^{(n+1)/2} / Γ((n+1)/2)` normalizes
   the integral over the stereographic chart `ℝⁿ → Sⁿ \ {S}` to `1` in every dimension
   `n ≥ 1`, and for `n = 1` recovers the classical winding-number integral
   `(1 / 2π) ∫_0^1 (f_k* vol_{S¹}) = k` for every `k ∈ ℤ`.
-/

namespace OMA.S_mo_408548

/-- The negative-definite quadratic form `Q_n(x) = -∑_{i} x_i²` on `ℝ^{n+1}`,
defining the real Clifford algebra `Cl_{0, n+1}(ℝ)`. -/
noncomputable def negNormSq (n : ℕ) : QuadraticForm ℝ (Fin (n + 1) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) => (-1 : ℝ))

/-- The pseudoscalar (volume element) `e_0 e_1 ⋯ e_n` in `Cl_{0, n+1}(ℝ)`. -/
noncomputable def cliffordPseudoscalar (n : ℕ) : CliffordAlgebra (negNormSq n) :=
  (List.finRange (n + 1)).foldl
    (fun acc i => acc * CliffordAlgebra.ι (negNormSq n) (Pi.single i 1)) 1

/-- The Clifford-valued Maurer-Cartan / Hopf `n`-form `f⁻¹ (df)^{∧ n}` evaluated on the
standard coordinate frame of `ℝⁿ` at `p`. -/
noncomputable def cliffordHopfForm (n : ℕ) (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (p : Fin n → ℝ) : CliffordAlgebra (negNormSq n) :=
  (- CliffordAlgebra.ι (negNormSq n) (f p)) *
    ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) •
        (List.finRange n).foldl
          (fun acc k => acc * CliffordAlgebra.ι (negNormSq n) (fderiv ℝ f p (Pi.single (σ k) 1))) 1

/-- The pullback `(f* vol_{Sⁿ})_p(e_0, ..., e_{n-1}) = det(f(p), ∂_0 f(p), ..., ∂_{n-1} f(p))`
of the standard round volume `n`-form on `Sⁿ ⊂ ℝ^{n+1}`. -/
noncomputable def sphereVolPullback (n : ℕ) (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (p : Fin n → ℝ) : ℝ :=
  Matrix.det (Fin.cons (f p) (fun k : Fin n => fderiv ℝ f p (Pi.single k 1)))

/-- The `n`-dimensional surface area `Vol(Sⁿ) = 2 π^{(n+1)/2} / Γ((n+1)/2)` of the unit
sphere `Sⁿ ⊂ ℝ^{n+1}`. -/
noncomputable def sphereSurfaceArea (n : ℕ) : ℝ :=
  2 * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)

/-- The orientation-preserving inverse stereographic chart `ℝⁿ → Sⁿ ⊂ ℝ^{n+1}` centered at
`(1, 0, ..., 0)`. -/
noncomputable def stereoParam (n : ℕ) (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons
    ((1 - ∑ i : Fin n, (u i) ^ 2) / (1 + ∑ i : Fin n, (u i) ^ 2))
    (fun k : Fin n => (2 * u k) / (1 + ∑ i : Fin n, (u i) ^ 2))

/-- In every dimension `n ≥ 1`, the Clifford algebra `Cl_{0, n+1}(ℝ)` provides an exact
higher-dimensional analogue of `(1 / (2π i)) ∫ (f' / f)`: the normalized Clifford `n`-form
`-(1 / n!) • (ω_n⁻¹ * (f⁻¹ (df)^{∧ n}))` equals the scalar pullback volume form
`(f* vol_{Sⁿ}) · 1`, integrates to `1` over the stereographic chart after dividing by
`Vol(Sⁿ)`, and for `n = 1` recovers the winding number `k ∈ ℤ`. -/
theorem main :
    (∀ (n : ℕ), 1 ≤ n →
      ∃ ωInv : CliffordAlgebra (negNormSq n),
        ωInv * cliffordPseudoscalar n = 1 ∧
        cliffordPseudoscalar n * ωInv = 1 ∧
        (∀ (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (p : Fin n → ℝ),
          (∀ q, ∑ i : Fin (n + 1), (f q i) ^ 2 = 1) →
          DifferentiableAt ℝ f p →
          (- CliffordAlgebra.ι (negNormSq n) (f p)) * CliffordAlgebra.ι (negNormSq n) (f p) = 1 ∧
          CliffordAlgebra.ι (negNormSq n) (f p) * (- CliffordAlgebra.ι (negNormSq n) (f p)) = 1 ∧
          (-(1 / (Nat.factorial n : ℝ))) • (ωInv * cliffordHopfForm n f p) =
            algebraMap ℝ (CliffordAlgebra (negNormSq n)) (sphereVolPullback n f p)) ∧
        (∫ u : Fin n → ℝ, sphereVolPullback n (stereoParam n) u / sphereSurfaceArea n) = 1) ∧
    (∀ k : ℤ,
      (∫ t in (0 : ℝ)..1,
        sphereVolPullback 1
          (fun u : Fin 1 → ℝ =>
            ![Real.cos (2 * Real.pi * (k : ℝ) * u 0),
              Real.sin (2 * Real.pi * (k : ℝ) * u 0)])
          (fun _ => t)) / (2 * Real.pi) = (k : ℝ)) := by
  sorry

end OMA.S_mo_408548
