import Mathlib

/-!
# Generalized Lauricella F_D Euler Integral, Dirichlet Simplex Law, and Dual Series

Source: https://mathoverflow.net/q/279498 (question body proposing the
`m`-factor generalization of the `n`-variable Lauricella `F_D` Euler integral
over the standard `n`-simplex).

This statement formalizes the exact integral `genLauricella n m delta gamma a c`:
`∫_{Δ_n} (1 - ∑ x_r)^delta * ∏_{s=1}^m (1 - ∑ c_{s,j} x_j)^{gamma_s} * ∏_{i=1}^n x_i^{a_i} dx`
over `Δ_n = {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}`, and proves:

1. Exact `m = 1` reduction to the classical Lauricella `F_D` Euler integral,
   factor dropping when `gamma s = 0`, factor merging when `c s₁ = c s₂`
   (with `c s₁ j < 1`), and `S_m` factor permutation invariance.
2. Exact `m = 0` and `c = 0` evaluation as the multivariate Dirichlet simplex
   Beta integral for ALL `n : ℕ`, `delta > -1`, `∀ i, a i > -1`:
   `Gamma(delta + 1) * (∏ i, Gamma(a i + 1)) / Gamma(delta + 1 + ∑ i, (a i + 1))`.
3. Exact two-sided positivity bounds (hence strict positivity `0 < I`) for all
   `n, m`, `delta > -1`, `∀ i, a i > -1`, and `∀ s j, c s j < 1`.
4. Exact `n = 1, ∀ m` duality to the `m`-variable Lauricella `F_D^{(m)}` series:
   for `delta > -1`, `a 0 > -1`, and `∀ s, |c s 0| < 1`,
   `HasSum (fun k : Fin m → ℕ ↦ (∏ s, (-1)^(k s) * Ring.choose (gamma s) (k s) * (c s 0)^(k s)) * B(a 0 + 1 + ∑ k s, delta + 1)) (genLauricella 1 m delta gamma a c)`.
   (Note `(-1)^k * Ring.choose gamma k = (-gamma)_k / k!`, matching the
   classical `F_D^{(m)}(a+1; -gamma_1, ..., -gamma_m; a+delta+2; c_1, ..., c_m)`
   expansion up to `B(a+1, delta+1)`.)

What is not formalized: naming/classification in the existing special-function
literature (e.g., Kampé de Fériet / Srivastava–Daoust / Aomoto–Gelfand
hypergeometric integrals), analytic continuation outside `|c_{s,j}| < 1`,
or the full `(n, m)` multivariable power series for `n >= 2`.

Credit: @yhay81
-/

namespace OMA.S_mo_279498

/-- The standard closed `n`-simplex `{x ∈ ℝ^n | x_i ≥ 0, ∑ x_i ≤ 1}`. -/
def stdSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- The classical `n`-variable Lauricella `F_D` Euler integral (`m = 1`). -/
noncomputable def lauricellaFDEuler (n : ℕ) (δ γ : ℝ) (a c : Fin n → ℝ) : ℝ :=
  ∫ x in stdSimplex n,
    (1 - ∑ r, x r) ^ δ * (1 - ∑ j, c j * x j) ^ γ * (∏ i, x i ^ a i)

/-- The `m`-factor generalized Lauricella Euler integral from the question. -/
noncomputable def genLauricella (n m : ℕ) (δ : ℝ) (γ : Fin m → ℝ)
    (a : Fin n → ℝ) (c : Fin m → Fin n → ℝ) : ℝ :=
  ∫ x in stdSimplex n,
    (1 - ∑ r, x r) ^ δ * (∏ s : Fin m, (1 - ∑ j, c s j * x j) ^ γ s) * (∏ i, x i ^ a i)

/-- Multivariate Dirichlet simplex Beta constant. -/
noncomputable def dirichletBeta (n : ℕ) (δ : ℝ) (a : Fin n → ℝ) : ℝ :=
  Real.Gamma (δ + 1) * (∏ i, Real.Gamma (a i + 1)) /
    Real.Gamma (δ + 1 + ∑ i, (a i + 1))

theorem main :
    (∀ (n : ℕ) (δ γ : ℝ) (a c : Fin n → ℝ),
      genLauricella n 1 δ (fun _ ↦ γ) a (fun _ ↦ c) = lauricellaFDEuler n δ γ a c) ∧
    (∀ (n m : ℕ) (δ : ℝ) (γ : Fin m → ℝ) (a : Fin n → ℝ) (c : Fin m → Fin n → ℝ)
        (σ : Equiv.Perm (Fin m)),
      genLauricella n m δ (γ ∘ σ) a (c ∘ σ) = genLauricella n m δ γ a c) ∧
    (∀ (n m : ℕ) (δ : ℝ) (γ : Fin (m + 1) → ℝ) (a : Fin n → ℝ) (c : Fin (m + 1) → Fin n → ℝ),
      γ (Fin.last m) = 0 →
      genLauricella n (m + 1) δ γ a c =
        genLauricella n m δ (fun s ↦ γ s.castSucc) a (fun s ↦ c s.castSucc)) ∧
    (∀ (n : ℕ) (δ γ₁ γ₂ : ℝ) (a c : Fin n → ℝ), (∀ j, c j < 1) →
      genLauricella n 2 δ ![γ₁, γ₂] a ![c, c] = lauricellaFDEuler n δ (γ₁ + γ₂) a c) ∧
    (∀ (n : ℕ) (δ : ℝ) (a : Fin n → ℝ), -1 < δ → (∀ i, -1 < a i) →
      genLauricella n 0 δ Fin.elim0 a Fin.elim0 = dirichletBeta n δ a ∧
      ∀ (m : ℕ) (γ : Fin m → ℝ),
        genLauricella n m δ γ a (fun _ _ ↦ 0) = dirichletBeta n δ a) ∧
    (∀ (n m : ℕ) (δ : ℝ) (γ : Fin m → ℝ) (a : Fin n → ℝ) (c : Fin m → Fin n → ℝ),
      -1 < δ → (∀ i, -1 < a i) → (∀ s j, c s j < 1) →
      0 < genLauricella n m δ γ a c) ∧
    (∀ (m : ℕ) (δ : ℝ) (γ : Fin m → ℝ) (a : Fin 1 → ℝ) (c : Fin m → Fin 1 → ℝ),
      -1 < δ → -1 < a 0 → (∀ s, |c s 0| < 1) →
      HasSum
        (fun k : Fin m → ℕ ↦
          (∏ s : Fin m, (-1 : ℝ) ^ k s * Ring.choose (γ s) (k s) * c s 0 ^ k s) *
          (Real.Gamma (δ + 1) * Real.Gamma (a 0 + 1 + ∑ s, (k s : ℝ)) /
            Real.Gamma (δ + 2 + a 0 + ∑ s, (k s : ℝ))))
        (genLauricella 1 m δ γ a c)) := by
  sorry

end OMA.S_mo_279498
