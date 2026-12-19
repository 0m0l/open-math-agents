import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
MathOverflow 500383: Fadell-Neuwirth fibration for simplicial variant of Fulton-MacPherson
compactification.
https://mathoverflow.net/questions/500383

For a smooth manifold `M` embedded in `ℝ^m`, Sinha's simplicial variant of the
Fulton-MacPherson compactification of the ordered configuration space `C_n(M)` is
  `C_n⟨[M]⟩ := closure (Im (C_n(M) → M^n × (S^{m-1})^{C_2(n)}))`.
Following Fadell-Neuwirth's proof (as in the accepted answer), given a local `C¹` isotopy
around `a ∈ M` on an open neighborhood `U ∋ a` (a continuous family of `C¹` diffeomorphisms
`φ_y` of `ℝ^m` preserving `M` with `φ_y(a) = y`), the projection `pr₁ : C_{n+1}⟨[M]⟩ → M`
is a locally trivial fiber bundle over `U`: there is a homeomorphism
  `U × pr₁⁻¹(a) ≃ₜ pr₁⁻¹(U)`
commuting with the projection to `U`.
-/

namespace OMA.S_mo_500383

/-- Ordered configurations of `n` distinct points in `M ⊆ ℝ^m`. -/
abbrev Conf {m : ℕ} (M : Set (EuclideanSpace ℝ (Fin m))) (n : ℕ) : Type :=
  { x : Fin n → M // Function.Injective x }

/-- Ordered pairs of distinct indices in `Fin n`. -/
abbrev PairIdx (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 ≠ p.2 }

/-- The unit sphere `S^{m-1} ⊆ ℝ^m`. -/
abbrev Sphere (m : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1

/-- Sinha's embedding `C_n(M) → M^n × (S^{m-1})^{C_2(n)}`. -/
noncomputable def sinhaEmbed {m : ℕ} (M : Set (EuclideanSpace ℝ (Fin m))) (n : ℕ)
    (x : Conf M n) : (Fin n → M) × (PairIdx n → Sphere m) :=
  (x.1, fun p =>
    ⟨‖(x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (x.1 p.1.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ •
      ((x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (x.1 p.1.2 : EuclideanSpace ℝ (Fin m))), by
      have hne : (x.1 p.1.1 : EuclideanSpace ℝ (Fin m)) - (x.1 p.1.2 : EuclideanSpace ℝ (Fin m)) ≠ 0 := by
        intro h
        apply p.2
        exact x.2 (Subtype.ext (sub_eq_zero.mp h))
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)⟩)

/-- Sinha's simplicial Fulton-MacPherson compactification `C_n⟨[M]⟩`. -/
abbrev SinhaCompact {m : ℕ} (M : Set (EuclideanSpace ℝ (Fin m))) (n : ℕ) : Type :=
  closure (Set.range (sinhaEmbed M n))

/-- The first-coordinate projection `pr₁ : C_{n+1}⟨[M]⟩ → M`. -/
def pr1 {m n : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} (z : SinhaCompact M (n + 1)) : M :=
  z.1.1 0

/-- A local `C¹` ambient isotopy around `a ∈ M` over an open neighborhood `U ⊆ M`:
a continuous family of `C¹` diffeomorphisms `φ_y` of `ℝ^m` preserving `M` with `φ_y(a) = y`. -/
structure LocalIsotopy {m : ℕ} (M : Set (EuclideanSpace ℝ (Fin m))) (a : M) where
  U : Set M
  isOpen_U : IsOpen U
  mem_U : a ∈ U
  φ : U → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  ψ : U → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  continuous_φ : Continuous (fun p : U × EuclideanSpace ℝ (Fin m) => φ p.1 p.2)
  continuous_ψ : Continuous (fun p : U × EuclideanSpace ℝ (Fin m) => ψ p.1 p.2)
  diff_φ : ∀ y x, DifferentiableAt ℝ (φ y) x
  diff_ψ : ∀ y x, DifferentiableAt ℝ (ψ y) x
  continuous_fderiv_φ : Continuous (fun p : U × EuclideanSpace ℝ (Fin m) => fderiv ℝ (φ p.1) p.2)
  continuous_fderiv_ψ : Continuous (fun p : U × EuclideanSpace ℝ (Fin m) => fderiv ℝ (ψ p.1) p.2)
  φ_ψ : ∀ y x, φ y (ψ y x) = x
  ψ_φ : ∀ y x, ψ y (φ y x) = x
  φ_mem : ∀ y x, x ∈ M → φ y x ∈ M
  ψ_mem : ∀ y x, x ∈ M → ψ y x ∈ M
  φ_base : ∀ y : U, φ y a.1 = y.1.1

/-- For any embedded `M ⊆ ℝ^m`, `a ∈ M`, and local `C¹` isotopy over `U ∋ a`,
the projection `pr₁ : C_{n+1}⟨[M]⟩ → M` admits a local trivialization
`U × pr₁⁻¹(a) ≃ₜ pr₁⁻¹(U)` commuting with the projection to `U`. -/
theorem main :
    ∀ {m n : ℕ} (M : Set (EuclideanSpace ℝ (Fin m))) (a : M) (iso : LocalIsotopy M a),
      ∃ e : (iso.U × { z : SinhaCompact M (n + 1) // pr1 z = a }) ≃ₜ
              { z : SinhaCompact M (n + 1) // pr1 z ∈ iso.U },
        ∀ (y : iso.U) (z : { z : SinhaCompact M (n + 1) // pr1 z = a }),
          pr1 (e (y, z)).1 = y.1 := by
  sorry

end OMA.S_mo_500383
