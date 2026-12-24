import Mathlib

/-!
# Epsilon-regularity for weak solutions of the harmonic map heat flow

Source: https://mathoverflow.net/questions/451013/varepsilon-regularity-harmonic-maps-vs-harmonic-heat-flow
Author: Luis Yanka Annalisc (CC BY-SA 4.0)

Question: For a bounded smooth domain `Ω ⊂ ℝⁿ` (`n ≥ 2`) and a compact smooth Riemannian
submanifold `N ⊂ ℝ^L`, the harmonic map heat flow reads
  `∂_t u - Δ u = Γ(u)(∇u, ∇u)`,
where `Γ(u)` is the second fundamental form of `N` at `u` (equivalently `-D²proj(u)(∇u, ∇u)` in terms
of the nearest-point projection `proj` onto `N`). Does the analogue of Schoen–Uhlenbeck
`ε`-regularity hold for weak `H¹` solutions of the harmonic map heat flow: does there exist
`ε₀ > 0` (depending on `n, Ω, N`) such that whenever a parabolic cylinder
`Q_r(t₀, x₀) = (t₀ - r², t₀] × B_r(x₀) ⊂ (0, T) × Ω` satisfies
  `r^{-n} ∫_{Q_r(t₀, x₀)} |∇u|² dx dt ≤ ε₀`,
`u` agrees almost everywhere with a smooth map on `Q_{r/2}(t₀, x₀)`?

Conventions:
* `N ⊂ ℝ^L` is modeled via a compact nonempty subset equipped with a smooth nearest-point
  projection `proj` on an open neighborhood `U` of `N` whose differential has constant rank `m` on `N`.
  Its second fundamental form satisfies `Γ(y)(v, w) = -D²proj(y)(v, w)` for `v, w ∈ T_y N`.
  On the unit sphere `S^{L-1}` (`proj(y) = y / ‖y‖`), `-D²proj(y)(v, v) = +‖v‖² y`, recovering
  `∂_t u - Δ u = |∇u|² u`.
* `WeakHMHF` encodes a measurable map `u : ℝ × ℝⁿ → ℝ^L` taking values in `N` a.e. on
  `(0, T) × Ω`, with weak derivatives `ut, du_i ∈ L²((0, T) × Ω)` verified by integration by parts
  against all `C_c^∞((0, T) × Ω)` scalar test functions, solving the weak harmonic map heat flow
  equation against all `C_c^∞((0, T) × Ω, ℝ^L)` vector test functions.
* The parabolic scaled energy uses `r ^ (-(n : ℤ))`, which is invariant under parabolic scaling
  `u_λ(t, x) = u(λ² t, λ x)`.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_451013

open MeasureTheory
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace

/-- Spatial domain space `ℝⁿ`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Target ambient Euclidean space `ℝ^L`. -/
abbrev Amb (L : ℕ) := EuclideanSpace ℝ (Fin L)

/-- Smooth compact embedded `m`-submanifold `N ⊂ ℝ^L` with smooth nearest-point projection `proj`. -/
def IsTargetSubmanifold (L m : ℕ) (N U : Set (Amb L)) (proj : Amb L → Amb L) : Prop :=
  1 ≤ m ∧ m < L ∧
  IsCompact N ∧ N.Nonempty ∧ IsOpen U ∧ N ⊆ U ∧
  ContDiffOn ℝ (∞ : WithTop ℕ∞) proj U ∧
  (∀ y ∈ U, proj y ∈ N) ∧
  (∀ y ∈ N, proj y = y) ∧
  (∀ y ∈ U, ∀ z ∈ N, ‖y - proj y‖ ≤ ‖y - z‖) ∧
  (∀ y ∈ N, Module.finrank ℝ (LinearMap.range (fderiv ℝ proj y).toLinearMap) = m)

/-- Open bounded domain `Ω ⊂ ℝⁿ` with smooth boundary. -/
def IsBoundedSmoothDomain (n : ℕ) (Ω : Set (Space n)) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
  ∀ x ∈ frontier Ω, ∃ (V : Set (Space n)) (φ : Space n → ℝ),
    IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) φ V ∧
    Ω ∩ V = {y ∈ V | φ y < 0} ∧
    frontier Ω ∩ V = {y ∈ V | φ y = 0} ∧
    ∀ y ∈ V, φ y = 0 → fderiv ℝ φ y ≠ 0

/-- Time partial derivative `∂_t φ(t, x)`. -/
noncomputable def dt {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ × Space n → E) (z : ℝ × Space n) : E :=
  fderiv ℝ φ z (1, 0)

/-- Spatial partial derivative `∂_i φ(t, x)`. -/
noncomputable def dx {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin n) (φ : ℝ × Space n → E) (z : ℝ × Space n) : E :=
  fderiv ℝ φ z (0, EuclideanSpace.single i 1)

/-- Second Fréchet derivative of `proj` evaluated on `(v, v)`, equal to `-Γ(y)(v, v)` on `N`. -/
noncomputable def negSFF {L : ℕ} (proj : Amb L → Amb L) (y v : Amb L) : Amb L :=
  fderiv ℝ (fun w => fderiv ℝ proj w v) y v

/-- `u` is a weak `H¹` solution of the harmonic map heat flow into `N` on `(0, T) × Ω`. -/
def IsWeakHMHF (n L : ℕ) (Ω : Set (Space n)) (T : ℝ)
    (N : Set (Amb L)) (proj : Amb L → Amb L)
    (u ut : ℝ × Space n → Amb L) (du : ℝ × Space n → Fin n → Amb L) : Prop :=
  let Q := Set.Ioo (0 : ℝ) T ×ˢ Ω
  (∀ᵐ z ∂(volume.restrict Q), u z ∈ N) ∧
  MemLp u 2 (volume.restrict Q) ∧
  MemLp ut 2 (volume.restrict Q) ∧
  (∀ i : Fin n, MemLp (fun z => du z i) 2 (volume.restrict Q)) ∧
  -- Weak time derivative `ut`
  (∀ ψ : ℝ × Space n → ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Q →
    ∫ z in Q, ψ z • ut z = - ∫ z in Q, dt ψ z • u z) ∧
  -- Weak spatial derivatives `du`
  (∀ (i : Fin n) (ψ : ℝ × Space n → ℝ),
    ContDiff ℝ (∞ : WithTop ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Q →
    ∫ z in Q, ψ z • du z i = - ∫ z in Q, dx i ψ z • u z) ∧
  -- Weak harmonic map heat flow equation `∂_t u - Δ u = -∑_i D²proj(u)(∂_i u, ∂_i u)`
  (∀ φ : ℝ × Space n → Amb L,
    ContDiff ℝ (∞ : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
    ∫ z in Q, (inner ℝ (ut z) (φ z) + ∑ i : Fin n, inner ℝ (du z i) (dx i φ z)) =
    ∫ z in Q, inner ℝ (- ∑ i : Fin n, negSFF proj (u z) (du z i)) (φ z))

theorem main :
    ∀ (n L m : ℕ) (Ω : Set (Space n)) (N U : Set (Amb L)) (proj : Amb L → Amb L),
      2 ≤ n →
      IsBoundedSmoothDomain n Ω →
      IsTargetSubmanifold L m N U proj →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (T : ℝ) (u ut : ℝ × Space n → Amb L) (du : ℝ × Space n → Fin n → Amb L)
          (t₀ : ℝ) (x₀ : Space n) (r : ℝ),
          0 < T → 0 < r →
          Set.Ioo (t₀ - r ^ 2) t₀ ⊆ Set.Ioo 0 T →
          Metric.ball x₀ r ⊆ Ω →
          IsWeakHMHF n L Ω T N proj u ut du →
          r ^ (-(n : ℤ)) *
            (∫ z in Set.Ioo (t₀ - r ^ 2) t₀ ×ˢ Metric.ball x₀ r,
              ∑ i : Fin n, ‖du z i‖ ^ 2) ≤ ε₀ →
          ∃ u_reg : ℝ × Space n → Amb L,
            ContDiffOn ℝ (∞ : WithTop ℕ∞) u_reg
              (Set.Ioo (t₀ - (r / 2) ^ 2) t₀ ×ˢ Metric.ball x₀ (r / 2)) ∧
            u_reg =ᵐ[volume.restrict
              (Set.Ioo (t₀ - (r / 2) ^ 2) t₀ ×ˢ Metric.ball x₀ (r / 2))] u := by
  sorry

end OMA.S_mo_451013
