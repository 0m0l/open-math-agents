import Mathlib

/-!
# Is the Thomas-Fermi kinetic energy a lower bound? (Lieb-Thirring conjecture in 3D)

Source: https://arxiv.org/abs/2203.06051
Problem: https://lefttosolve.com/p/lieb-thirring-semiclassical-gamma-one-three-dimensions
Credit: @nlhoahiep

Question, as the source states it: "For real V∈L^{5/2}(ℝ³) let V_−=max(−V,0) and let E_1≤E_2≤⋯<0 be the negative eigenvalues,
with multiplicity, of the Schrödinger operator −Δ+V on L²(ℝ³). Prove or disprove:
∑_j|E_j| ≤ (1/(15π²))∫V_−(x)^{5/2} dx."

Conventions:
* `H¹(ℝ³)` is defined by weak derivatives: `f ∈ L²` and there are `g_a ∈ L²` (`a = 1, 2, 3`) with
  `∫ f ∂_a φ = -∫ g_a φ` for every real `C¹` test function `φ` of compact support. The weak
  gradient is unique a.e., so `∫ |∇f|² = ∑_a ∫ |g_a|²` is well defined; it is written as the
  infimum (`sInf`) over all weak gradients, all of which give the same value.
* By the variational (Ky Fan) principle for the form of `−Δ + V` on `H¹` (`V ∈ L^{5/2}`, so the
  essential spectrum is `[0, ∞)`), `−∑_j |E_j|` is the infimum of
  `∑_{j<n} (∫ |∇φ_j|² + ∫ V |φ_j|²)` over all `n` and all orthonormal `φ_0, …, φ_{n-1} ∈ H¹`. So
  the bound says that every such sum is at least `−(1/(15π²)) ∫ V_−^{5/2}`.

`main` states the inequality. Its negation (one `V` with a larger sum) disproves it.
-/

namespace OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions

open BigOperators MeasureTheory

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `g` is a weak gradient of `f`: `∫ f ∂_a φ = -∫ g_a φ` for all `C¹` test functions `φ`. -/
def IsWeakGrad (f : E3 → ℂ) (g : Fin 3 → E3 → ℂ) : Prop :=
  ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ a : Fin 3,
    ∫ x, f x * (fderiv ℝ φ x (EuclideanSpace.single a 1) : ℂ) = -∫ x, g a x * (φ x : ℂ)

/-- `f ∈ H¹(ℝ³)`. -/
def H1 (f : E3 → ℂ) : Prop :=
  MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g

/-- `∫ |∇f|²` for `f ∈ H¹(ℝ³)`. -/
noncomputable def dirichlet (f : E3 → ℂ) : ℝ :=
  sInf {e | ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g ∧
    e = ∑ a, ∫ x, ‖g a x‖ ^ 2}

/-- The `L²` inner product `⟨f, g⟩ = ∫ conj f · g`. -/
noncomputable def inner2 (f g : E3 → ℂ) : ℂ :=
  ∫ x, star (f x) * g x


/-- The Lieb–Thirring inequality with the semiclassical constant for `γ = 1` in three dimensions. -/
theorem main :
    ∀ V : E3 → ℝ, MemLp V (5 / 2) → ∀ (n : ℕ) (φ : Fin n → E3 → ℂ), (∀ j, H1 (φ j)) →
      (∀ i j, inner2 (φ i) (φ j) = if i = j then 1 else 0) →
        -(1 / (15 * Real.pi ^ 2)) * ∫ x, max (-V x) 0 ^ (5 / 2 : ℝ) ≤
          ∑ j, (dirichlet (φ j) + ∫ x, V x * ‖φ j x‖ ^ 2) := by
  sorry

end OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions
