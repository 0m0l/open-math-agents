import Mathlib

/-!
# GL_1 Fourier harmonics and Hecke eigenvalues on the Jacobian torus Pic^0(X)

Source: https://arxiv.org/abs/2103.01509
(Hecke operators and analytic Langlands correspondence for curves):
Section on the `GL_1` case (`Pic^0(X) ≃ H^1(X, ℝ)* / H_1(X, ℤ)`):
- Lemma: For any `γ ∈ H^1(X, ℤ)` (represented by a real linear functional `φ_γ = ω_γ + ω̄_γ`
  taking integer values on the period lattice `Λ`), the Fourier harmonic
  `f_γ(x) = exp(2πi φ_γ(x))` is well-defined on the quotient torus `V / Λ`.
- Remark: The Fourier harmonics `{f_γ}` are unit-modulus characters and mutually orthonormal
  with respect to normalized Haar measure on the fundamental cube `[0, 1]^d`.
- Proposition `eig H` and Proposition `Fp1`: Each `f_γ` is an eigenfunction of the Hecke
  translation operator `(H_{p_0, p} f)(x) = f(x + (p - p_0))` with eigenvalue
  `F_γ(p) = exp(2πi ∫_0^1 φ_γ(c'(t)) dt)`, which is independent of the choice of `C^1` path `c`
  from `p_0` to `p` modulo `Λ`, satisfies the multiplicative cocycle law, and solves the
  differential equation `d/ds F_γ(c(s)) = 2πi φ_γ(c'(s)) F_γ(c(s))`.

Conventions mapped to Mathlib:
- `V = Fin d → ℝ` represents `H^1(X, ℝ)*` with standard full lattice `Λ = {v | ∀ i, ∃ k : ℤ, v i = k}`
  (representing `H_1(X, ℤ)` in a chosen integral basis of `H_1(X, ℤ)`).
- Integral cohomology classes `γ ∈ H^1(X, ℤ)` are linear functionals `φ : (Fin d → ℝ) →ₗ[ℝ] ℝ`
  with `∀ i, ∃ k : ℤ, φ (Pi.single i 1) = k`.
- Path integrals are `intervalIntegral` over `[0, 1]` along `C^1` curves `c : ℝ → Fin d → ℝ`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2103_01509

/-- Integer period lattice `Λ = ℤ^d ⊆ ℝ^d` modeling `H_1(X, ℤ) ↪ H^1(X, ℝ)*`. -/
def periodLattice (d : ℕ) : AddSubgroup (Fin d → ℝ) where
  carrier := { v | ∀ i : Fin d, ∃ k : ℤ, v i = (k : ℝ) }
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' {a b} ha hb i := by
    obtain ⟨ka, hka⟩ := ha i; obtain ⟨kb, hkb⟩ := hb i
    exact ⟨ka + kb, by simp [hka, hkb]⟩
  neg_mem' {a} ha i := by
    obtain ⟨ka, hka⟩ := ha i
    exact ⟨-ka, by simp [hka]⟩

/-- Predicate that a real linear functional `φ : ℝ^d → ℝ` lies in `H^1(X, ℤ)` (integer periods
on `periodLattice d`). -/
def IsIntegralFunctional {d : ℕ} (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ v ∈ periodLattice d, ∃ k : ℤ, φ v = (k : ℝ)

/-- Fourier harmonic `f_φ(x) = exp(2πi φ(x))` on `ℝ^d`. -/
noncomputable def fourierHarmonic {d : ℕ} (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * Complex.I) * (φ x : ℂ))

/-- Hecke translation operator `(H_{p_0, p} f)(x) = f(x + (p - p_0))` on `Pic^0(X)`. -/
def heckeOp {d : ℕ} (p₀ p : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  fun x => f (x + (p - p₀))

/-- Hecke eigenvalue `F_φ(c) = exp(2πi ∫_0^1 φ(c'(t)) dt)` along a curve `c : ℝ → ℝ^d`. -/
noncomputable def heckeEig {d : ℕ} (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ → Fin d → ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * Complex.I) * ((∫ t in (0 : ℝ)..1, φ (deriv c t)) : ℂ))

/-- `GL_1` Fourier harmonics descend to `ℝ^d / ℤ^d`, are unit-modulus mutually orthonormal
characters on `[0, 1]^d`, are eigenfunctions of `heckeOp` with path-independent eigenvalue
`heckeEig` (modulo `periodLattice d`), satisfy the cocycle law, and solve `dF = 2πi φ(c') F`. -/
theorem main : ∀ (d : ℕ) (φ ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ), IsIntegralFunctional φ → IsIntegralFunctional ψ → (∀ x : Fin d → ℝ, ∀ v ∈ periodLattice d, fourierHarmonic φ (x + v) = fourierHarmonic φ x) ∧ (∀ x : Fin d → ℝ, ‖fourierHarmonic φ x‖ = 1) ∧ ((φ = ψ → (∫ x in Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1), fourierHarmonic φ x * star (fourierHarmonic ψ x)) = (1 : ℂ)) ∧ (φ ≠ ψ → (∫ x in Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1), fourierHarmonic φ x * star (fourierHarmonic ψ x)) = 0)) ∧ (∀ c : ℝ → Fin d → ℝ, ContDiff ℝ 1 c → ∀ x : Fin d → ℝ, heckeOp (c 0) (c 1) (fourierHarmonic φ) x = heckeEig φ c * fourierHarmonic φ x) ∧ (∀ c₁ c₂ : ℝ → Fin d → ℝ, ContDiff ℝ 1 c₁ → ContDiff ℝ 1 c₂ → c₁ 0 = c₂ 0 → c₁ 1 - c₂ 1 ∈ periodLattice d → heckeEig φ c₁ = heckeEig φ c₂) ∧ (∀ c : ℝ → Fin d → ℝ, ContDiff ℝ 1 c → ∀ s : ℝ, HasDerivAt (fun u => Complex.exp ((2 * Real.pi * Complex.I) * ((∫ t in (0 : ℝ)..u, φ (deriv c t)) : ℂ))) ((2 * Real.pi * Complex.I * (φ (deriv c s) : ℂ)) * Complex.exp ((2 * Real.pi * Complex.I) * ((∫ t in (0 : ℝ)..s, φ (deriv c t)) : ℂ))) s) := by
  sorry

end OMA.S_arxiv_2103_01509
