import OMAStatements.S_wpc_isometric_immersion_hyperbolic_plane_r4

-- Reduction wpc-isometric-immersion-hyperbolic-plane-r4.R1 of smooth isometric immersion of H^2 into R^4
-- Credit: @zxcipo753

/-!
# Smooth compact-box exhaustion reduction for isometric immersions of `H^2` into `R^4`

Splits existence of a smooth isometric immersion of the upper half-plane into `R^4` into:

* `H1`: existence of a sequence of smooth maps on the upper half-plane with geometrically
  decaying iterated derivative increments on every compact box and pointwise convergence
  of the pullback quadratic form to `(dx^2 + dy^2) / y^2`.
* `H2`: local `C^∞` completeness: any sequence of smooth maps on the upper half-plane with
  geometrically decaying iterated derivative increments on every compact box converges to
  a smooth map whose pullback quadratic form is the pointwise limit along the sequence.
-/

namespace OMA.R_wpc_isometric_immersion_hyperbolic_plane_r4_R1

open OMA.S_wpc_isometric_immersion_hyperbolic_plane_r4

/-- Sequence of smooth maps on the upper half-plane with geometrically decaying iterated
derivative increments on every compact box and asymptotically hyperbolic pullback metric. -/
def H1 : Prop :=
  ∃ F : ℕ → ℝ × ℝ → EuclideanSpace ℝ (Fin 4),
    (∀ k n : ℕ, ContDiffOn ℝ n (F k) upperHalfPlane) ∧
    (∀ m r : ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ p ∈ upperHalfPlane,
      |p.1| ≤ (r : ℝ) + 1 → (1 : ℝ) / ((r : ℝ) + 2) ≤ p.2 → p.2 ≤ (r : ℝ) + 2 →
        ‖iteratedFDeriv ℝ m (fun q => F (k + 1) q - F k q) p‖ ≤ C * (1 / 2 : ℝ) ^ k) ∧
    (∀ p ∈ upperHalfPlane, ∀ v : ℝ × ℝ,
      Filter.Tendsto (fun k => ‖fderiv ℝ (F k) p v‖ ^ 2) Filter.atTop
        (nhds ((v.1 ^ 2 + v.2 ^ 2) / p.2 ^ 2)))

/-- Local `C^∞` completeness on the upper half-plane under geometrically decaying increments
of all iterated derivatives on compact boxes. -/
def H2 : Prop :=
  ∀ F : ℕ → ℝ × ℝ → EuclideanSpace ℝ (Fin 4),
    (∀ k n : ℕ, ContDiffOn ℝ n (F k) upperHalfPlane) →
    (∀ m r : ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ p ∈ upperHalfPlane,
      |p.1| ≤ (r : ℝ) + 1 → (1 : ℝ) / ((r : ℝ) + 2) ≤ p.2 → p.2 ≤ (r : ℝ) + 2 →
        ‖iteratedFDeriv ℝ m (fun q => F (k + 1) q - F k q) p‖ ≤ C * (1 / 2 : ℝ) ^ k) →
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ n : ℕ, ContDiffOn ℝ n f upperHalfPlane) ∧
      ∀ p ∈ upperHalfPlane, ∀ v : ℝ × ℝ,
        Filter.Tendsto (fun k => ‖fderiv ℝ (F k) p v‖ ^ 2) Filter.atTop
          (nhds (‖fderiv ℝ f p v‖ ^ 2))

theorem main : H1 → H2 → type_of% @OMA.S_wpc_isometric_immersion_hyperbolic_plane_r4.main := by
  rintro ⟨F, hsmooth, hcauchy, hlim⟩ hcomp
  obtain ⟨f, hfsmooth, hflim⟩ := hcomp F hsmooth hcauchy
  refine ⟨f, hfsmooth, ?_⟩
  intro p hp v
  exact tendsto_nhds_unique (hflim p hp v) (hlim p hp v)

end OMA.R_wpc_isometric_immersion_hyperbolic_plane_r4_R1
