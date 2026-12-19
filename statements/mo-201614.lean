import Mathlib

/-!
# Harmonic Neumann extension and monotone gradient condition

Source: https://mathoverflow.net/questions/201614

Let `Ω ⊆ ℝ^n` be a bounded smooth domain and `Q = Ω × (0, ∞)`. Given `u ∈ H^(1/2)(Ω)` with
nonzero mean `ū`, let `v = E(u - ū) ∈ H^1(Q)` be the harmonic Neumann extension of `u - ū`
(satisfying `Δv = 0` in `Q`, `v(x, 0) = u(x) - ū`, and `∂_ν v = 0` on `∂Ω × [0, ∞)`).
The question asks whether there exists `U ∈ H^1(Q)` with trace `u` at `y = 0`,
`∇v · ∇U ≥ 0` a.e. in `Q`, and `‖U‖_{L^2(Q)} ≤ C ‖u‖_{L^2(Ω)}`.
-/

namespace OMA.S_mo_201614

open MeasureTheory Set

/-- Euclidean dot product on `ℝ^n × ℝ`. -/
def dotProd {n : ℕ} (a b : (Fin n → ℝ) × ℝ) : ℝ :=
  (∑ i : Fin n, a.1 i * b.1 i) + a.2 * b.2

/-- Divergence of a vector field on `ℝ^n × ℝ`. -/
noncomputable def divg {n : ℕ} (F : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ)
    (p : (Fin n → ℝ) × ℝ) : ℝ :=
  (∑ i : Fin n, fderiv ℝ (fun q : (Fin n → ℝ) × ℝ => (F q).1 i) p (Pi.single i 1, 0)) +
    fderiv ℝ (fun q : (Fin n → ℝ) × ℝ => (F q).2) p (0, 1)

/-- A bounded open connected nonempty subset of `ℝ^n` (`n ≥ 1`) with `C^∞` boundary charts. -/
def IsBoundedSmoothDomain {n : ℕ} (hn : 0 < n) (Ω : Set (Fin n → ℝ)) : Prop :=
  Ω.Nonempty ∧ IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω, ∃ (W V : Set (Fin n → ℝ)) (Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ)),
      IsOpen W ∧ IsOpen V ∧ x₀ ∈ W ∧ Φ '' W = V ∧
      (∀ x ∈ W, Ψ (Φ x) = x) ∧ (∀ y ∈ V, Φ (Ψ y) = y) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Φ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ V ∧
      ∀ x ∈ W, (x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩)

/-- Smooth vector fields on `ℝ^n × ℝ` vanishing outside `K × (-∞, R)` for some compact
`K ⊆ Ω` and `R : ℝ`. -/
def TestVecField {n : ℕ} (Ω : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∃ (K : Set (Fin n → ℝ)) (R : ℝ), IsCompact K ∧ K ⊆ Ω ∧
      ∀ x y, (x ∉ K ∨ R ≤ y) → F (x, y) = 0

/-- `U ∈ H^1(Ω × (0, ∞))` has weak gradient `G` and trace `u` at `y = 0`, characterized by
integration by parts against all test vector fields in `C_c^∞(Ω × [0, ∞))`. -/
def HasWeakGradAndTrace {n : ℕ} (Ω : Set (Fin n → ℝ))
    (U : (Fin n → ℝ) × ℝ → ℝ) (G : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ)
    (u : (Fin n → ℝ) → ℝ) : Prop :=
  MemLp U 2 (volume.restrict (Ω ×ˢ Ioi (0 : ℝ))) ∧
    MemLp G 2 (volume.restrict (Ω ×ˢ Ioi (0 : ℝ))) ∧
    MemLp u 2 (volume.restrict Ω) ∧
    ∀ F : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ, TestVecField Ω F →
      (∫ p in Ω ×ˢ Ioi (0 : ℝ), dotProd (F p) (G p)) =
        -(∫ p in Ω ×ˢ Ioi (0 : ℝ), U p * divg F p) -
          ∫ x in Ω, u x * (F (x, 0)).2

/-- Mean value of `u` over `Ω`. -/
noncomputable def meanVal {n : ℕ} (Ω : Set (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ) : ℝ :=
  (∫ x in Ω, u x) / volume.real Ω

/-- `v` is a weak harmonic extension on `Ω × (0, ∞)` with trace `u₀` at `y = 0` and
homogeneous Neumann boundary condition on `∂Ω × [0, ∞)`. -/
def IsHarmonicNeumannExt {n : ℕ} (Ω : Set (Fin n → ℝ))
    (u₀ : (Fin n → ℝ) → ℝ) (v : (Fin n → ℝ) × ℝ → ℝ)
    (Gv : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ) : Prop :=
  HasWeakGradAndTrace Ω v Gv u₀ ∧
    ∀ (φ : (Fin n → ℝ) × ℝ → ℝ) (Gφ : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ),
      HasWeakGradAndTrace Ω φ Gφ (fun _ => 0) →
      (∫ p in Ω ×ˢ Ioi (0 : ℝ), dotProd (Gv p) (Gφ p)) = 0

theorem main :
    ∀ (n : ℕ) (hn : 0 < n) (Ω : Set (Fin n → ℝ)),
      IsBoundedSmoothDomain hn Ω →
      ∀ u : (Fin n → ℝ) → ℝ,
        (∃ W GW, HasWeakGradAndTrace Ω W GW u) →
        meanVal Ω u ≠ 0 →
        ∀ v Gv, IsHarmonicNeumannExt Ω (fun x => u x - meanVal Ω u) v Gv →
        ∃ (C : ℝ) (U : (Fin n → ℝ) × ℝ → ℝ) (GU : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ),
          0 ≤ C ∧
          HasWeakGradAndTrace Ω U GU u ∧
          (∀ᵐ p ∂volume.restrict (Ω ×ˢ Ioi (0 : ℝ)), 0 ≤ dotProd (Gv p) (GU p)) ∧
          (∫ p in Ω ×ˢ Ioi (0 : ℝ), (U p) ^ 2) ≤ C ^ 2 * (∫ x in Ω, (u x) ^ 2) := by
  sorry

end OMA.S_mo_201614
