import Mathlib

/-!
# Curvature characterization of Kodaira-Iitaka dimension

Source: https://mathoverflow.net/questions/503432

Let `X` be a compact complex manifold of dimension `n`, `L` a holomorphic line
bundle on `X`, and `kappa(X, L)` its Kodaira-Iitaka dimension. When `k = n`
(big line bundles), `kappa(X, L) = n` is equivalent to the existence of a
singular Hermitian metric on `L` whose curvature current is strictly positive.
The question asks whether, for `k < n`, carrying a (possibly singular)
Hermitian metric whose curvature current is semipositive and has at least `k`
positive eigenvalues near some point implies `kappa(X, L) >= k`.

We formalize a counterexample for every `1 <= k < n`: on the compact complex
torus `X = C^n / Z[i]^n`, there exist a holomorphic line bundle `L` (defined by
a holomorphic automorphy factor / 1-cocycle on the universal cover `C^n`) and a
smooth Hermitian metric `h` on `L` such that at every point `z in C^n`, the
curvature `(1, 1)`-form matrix `Theta_{L, h}(z) = (d^2 (-log h) / (dz_p d(bar z_q)))`
is positive semidefinite with exact rank / number of positive eigenvalues equal
to `k`, yet for every `m >= 1` the space of global holomorphic sections
`H^0(X, m L)` is trivial (so `kappa(X, L) = -infty < k`).
-/

namespace OMA.S_mo_503432

open scoped ContDiff ComplexOrder

/-- The Gaussian integer lattice `Z[i]^n` inside `C^n`. -/
def gaussianLattice (n : ℕ) : AddSubgroup (Fin n → ℂ) where
  carrier := {v | ∀ i, ∃ a b : ℤ, v i = (a : ℂ) + (b : ℂ) * Complex.I}
  add_mem' := by
    intro u v hu hv i
    rcases hu i with ⟨a1, b1, h1⟩
    rcases hv i with ⟨a2, b2, h2⟩
    refine ⟨a1 + a2, b1 + b2, ?_⟩
    simp only [Pi.add_apply, h1, h2, Int.cast_add]
    ring
  zero_mem' := by
    intro i
    exact ⟨0, 0, by simp⟩
  neg_mem' := by
    intro u hu i
    rcases hu i with ⟨a, b, h⟩
    refine ⟨-a, -b, ?_⟩
    simp only [Pi.neg_apply, h, Int.cast_neg]
    ring

/-- A holomorphic line bundle on a complex torus `C^n / Lambda`, presented via
a nowhere-vanishing holomorphic automorphy factor (1-cocycle) on `Lambda x C^n`. -/
structure TorusLineBundle (n : ℕ) (Λ : AddSubgroup (Fin n → ℂ)) where
  factor : Λ → (Fin n → ℂ) → ℂ
  factor_ne_zero : ∀ (lam : Λ) (z : Fin n → ℂ), factor lam z ≠ 0
  factor_holomorphic : ∀ (lam : Λ), Differentiable ℂ (factor lam)
  cocycle : ∀ (lam mu : Λ) (z : Fin n → ℂ),
    factor (lam + mu) z = factor lam (z + mu.1) * factor mu z

/-- A global holomorphic section of the `m`-th tensor power `m L` on `C^n / Lambda`
is an entire holomorphic function `f : C^n -> C` transforming by `factor^m`. -/
def IsGlobalSection {n : ℕ} {Λ : AddSubgroup (Fin n → ℂ)}
    (L : TorusLineBundle n Λ) (m : ℕ) (f : (Fin n → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧
    ∀ (lam : Λ) (z : Fin n → ℂ), f (z + lam.1) = (L.factor lam z) ^ m * f z

/-- A smooth Hermitian metric on a holomorphic line bundle `L` on `C^n / Lambda`,
represented in the trivialization on `C^n` by a smooth positive weight function
`h : C^n -> (0, infty)` satisfying `h(z + lam) * |factor(lam, z)|^2 = h(z)`. -/
structure SmoothHermitianMetric {n : ℕ} {Λ : AddSubgroup (Fin n → ℂ)}
    (L : TorusLineBundle n Λ) where
  weight : (Fin n → ℂ) → ℝ
  smooth : ContDiff ℝ ∞ weight
  pos : ∀ z, 0 < weight z
  equivariant : ∀ (lam : Λ) (z : Fin n → ℂ),
    weight (z + lam.1) * ‖L.factor lam z‖ ^ 2 = weight z

/-- Partial derivative with respect to the real part `x_p` of coordinate `z_p`. -/
noncomputable def partialRe {n : ℕ} (φ : (Fin n → ℂ) → ℝ) (p : Fin n) (z : Fin n → ℂ) : ℝ :=
  deriv (fun t : ℝ => φ (z + Pi.single p (t : ℂ))) 0

/-- Partial derivative with respect to the imaginary part `y_p` of coordinate `z_p`. -/
noncomputable def partialIm {n : ℕ} (φ : (Fin n → ℂ) → ℝ) (p : Fin n) (z : Fin n → ℂ) : ℝ :=
  deriv (fun t : ℝ => φ (z + Pi.single p ((t : ℂ) * Complex.I))) 0

/-- The curvature `(1, 1)`-form matrix `(d^2 (-log h) / (dz_p d(bar z_q)))_{p, q}`
of a smooth Hermitian metric `h`, computed via real partial derivatives of `-log h`. -/
noncomputable def curvatureMatrix {n : ℕ} {Λ : AddSubgroup (Fin n → ℂ)}
    {L : TorusLineBundle n Λ} (h : SmoothHermitianMetric L) (z : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let φ : (Fin n → ℂ) → ℝ := fun w => -Real.log (h.weight w)
  Matrix.of fun p q =>
    (((partialRe (partialRe φ q) p z + partialIm (partialIm φ q) p z) / 4 : ℝ) : ℂ) +
    (((partialRe (partialIm φ q) p z - partialIm (partialRe φ q) p z) / 4 : ℝ) : ℂ) * Complex.I

theorem main :
    ∀ n k : ℕ, 1 ≤ k → k < n →
      CompactSpace ((Fin n → ℂ) ⧸ gaussianLattice n) ∧
      T2Space ((Fin n → ℂ) ⧸ gaussianLattice n) ∧
      ∃ (L : TorusLineBundle n (gaussianLattice n)) (h : SmoothHermitianMetric L),
        (∀ z : Fin n → ℂ,
          ∃ hpsd : (curvatureMatrix h z).PosSemidef,
            (Finset.univ.filter (fun i : Fin n => 0 < hpsd.isHermitian.eigenvalues i)).card = k) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ f : (Fin n → ℂ) → ℂ, IsGlobalSection L m f → ∀ z, f z = 0) := by
  sorry

end OMA.S_mo_503432
