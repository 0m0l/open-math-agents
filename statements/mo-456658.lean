import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Statement of `mo-456658`: The Basic Projective Representation of `LU(1)`

This file formalizes the explicit description and structural theory of the basic irreducible
level-1 projective unitary representation of the loop group `LU(1)` (Pressley–Segal),
answering all aspects of MathOverflow 456658:
1. The explicit Pressley–Segal level-1 2-cocycle on `LU(1)` is `U(1)`-valued, normalized,
   satisfies the 2-cocycle identity, and is genuinely non-trivial (not a coboundary).
2. Explicit projective unitary action `basicAction` of `LU(1)` on the Bargmann–Fock
   coherent-state space `CohFock`, obeying the Pressley–Segal projective composition law,
   preserving the Bargmann–Fock Hermitian form, and having a cyclic vacuum vector.
3. The infinitesimal Heisenberg oscillator algebra `(J_0, J_n, J_{-n})` and winding shifts
   `S_w` on the algebraic bosonic Fock space `AlgFock = ℤ →₀ MvPolynomial ℕ ℂ`, together with
   its irreducibility.
4. The exact boson–fermion correspondence: for every charge `k : ℤ` and energy `E : ℕ`, the
   fermionic particle-hole basis of `⋀•(H⁺ ⊕ H̄⁻)` at `(k, E)` is in explicit bijection with
   the bosonic Fock monomials of energy `E - k(k - 1)/2`, explaining the matching characters.
5. Polarization obstruction for the naive exterior-power action: multiplication by a Laurent
   loop `γ` on `H = ℤ →₀ ℂ` preserves the polarization `H⁺ ⊕ H⁻` if and only if `γ` is a
   constant loop.
-/

namespace OMA.S_mo_456658

/-- Polynomial/Fourier loop group `LU(1)` parameterized by `(λ, w, f)` representing the loop
`z ↦ λ · z^w · exp(∑_{n ≥ 0} (f(n) z^{n+1} - conj(f(n)) z^{-(n+1)}))`. -/
abbrev LU1 := Circle × ℤ × (ℕ →₀ ℂ)

/-- Group multiplication in the abelian loop group `LU(1)`. -/
noncomputable def lu1Mul (g₁ g₂ : LU1) : LU1 :=
  (g₁.1 * g₂.1, g₁.2.1 + g₂.2.1, g₁.2.2 + g₂.2.2)

/-- Identity loop in `LU(1)`. -/
noncomputable def lu1One : LU1 := (1, 0, 0)

/-- The Sobolev `H^{1/2}` Hermitian inner product `∑_{n ≥ 0} (n + 1) · conj(f(n)) · g(n)`. -/
def h1Inner (f g : ℕ →₀ ℂ) : ℂ :=
  f.sum fun n a => ((n + 1 : ℕ) : ℂ) * star a * g n

/-- The explicit Pressley–Segal level-1 2-cocycle on `LU(1)`. -/
noncomputable def psCocycle (g₁ g₂ : LU1) : ℂ :=
  ((g₁.1 : ℂ) ^ g₂.2.1) *
    Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2))

/-- Coherent-state Fock space spanned by formal coherent states `|k, α⟩` for `k ∈ ℤ` and
`α : ℕ →₀ ℂ`. -/
abbrev CohFock := (ℤ × (ℕ →₀ ℂ)) →₀ ℂ

/-- The Bargmann–Fock Hermitian form on `CohFock`:
`B(|k₁, α₁⟩, |k₂, α₂⟩) = δ_{k₁, k₂} · exp(h1Inner α₁ α₂)`. -/
noncomputable def bargmannForm (x y : CohFock) : ℂ :=
  x.sum fun p a =>
    y.sum fun q b =>
      if p.1 = q.1 then star a * b * Complex.exp (h1Inner p.2 q.2) else 0

/-- Explicit level-1 projective unitary action of `LU(1)` on `CohFock`:
`π(λ, w, f) |k, α⟩ = λ^k · exp(-1/2 ‖f‖² - ⟨f, α⟩) |k + w, α + f⟩`. -/
noncomputable def basicAction (g : LU1) : CohFock →ₗ[ℂ] CohFock :=
  Finsupp.lsum ℂ fun p : ℤ × (ℕ →₀ ℂ) =>
    let coeff : ℂ :=
      ((g.1 : ℂ) ^ p.1) *
        Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)
    LinearMap.smulRight LinearMap.id (coeff • Finsupp.single (p.1 + g.2.1, p.2 + g.2.2) (1 : ℂ))

/-- Algebraic bosonic Fock space `⨁_{k ∈ ℤ} ℂ[X₀, X₁, ...]`. -/
abbrev AlgFock := ℤ →₀ MvPolynomial ℕ ℂ

/-- Charge operator `J_0 |k, P⟩ = k |k, P⟩` on `AlgFock`. -/
noncomputable def opJ0 : AlgFock →ₗ[ℂ] AlgFock :=
  Finsupp.lsum ℂ fun k : ℤ =>
    (Finsupp.lsingle k).comp ((k : ℂ) • (LinearMap.id : MvPolynomial ℕ ℂ →ₗ[ℂ] MvPolynomial ℕ ℂ))

/-- Creation operator `J_{-(n+1)} |k, P⟩ = |k, X_n · P⟩` on `AlgFock`. -/
noncomputable def opJNeg (n : ℕ) : AlgFock →ₗ[ℂ] AlgFock :=
  Finsupp.lsum ℂ fun k : ℤ =>
    (Finsupp.lsingle k).comp (LinearMap.mulLeft ℂ (MvPolynomial.X n))

/-- Annihilation operator `J_{n+1} |k, P⟩ = |k, (n + 1) · ∂P/∂X_n⟩` on `AlgFock`. -/
noncomputable def opJPos (n : ℕ) : AlgFock →ₗ[ℂ] AlgFock :=
  Finsupp.lsum ℂ fun k : ℤ =>
    (Finsupp.lsingle k).comp (((n + 1 : ℕ) : ℂ) • (MvPolynomial.pderiv n : Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ)).toLinearMap)

/-- Winding shift operator `S_w |k, P⟩ = |k + w, P⟩` on `AlgFock`. -/
noncomputable def opShift (w : ℤ) : AlgFock →ₗ[ℂ] AlgFock :=
  Finsupp.lsum ℂ fun k : ℤ => Finsupp.lsingle (k + w)

/-- Convolution multiplication of a Laurent polynomial loop `γ : ℤ →₀ ℂ` on `H = ℤ →₀ ℂ`. -/
noncomputable def laurentMul (γ v : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  γ.sum fun m a => v.sum fun k b => Finsupp.single (m + k) (a * b)

/-- Main theorem characterizing the explicit basic level-1 projective representation of `LU(1)`. -/
theorem main :
    -- Part 1: Pressley–Segal level-1 2-cocycle is unitary, normalized, satisfies the cocycle
    -- identity, and is genuinely non-trivial (not a coboundary).
    ((∀ g₁ g₂ : LU1, ‖psCocycle g₁ g₂‖ = 1) ∧
     (∀ g : LU1, psCocycle lu1One g = 1 ∧ psCocycle g lu1One = 1) ∧
     (∀ g₁ g₂ g₃ : LU1,
       psCocycle g₁ g₂ * psCocycle (lu1Mul g₁ g₂) g₃ =
         psCocycle g₁ (lu1Mul g₂ g₃) * psCocycle g₂ g₃) ∧
     (¬ ∃ b : LU1 → ℂ, (∀ g, b g ≠ 0) ∧
       ∀ g₁ g₂, psCocycle g₁ g₂ * b (lu1Mul g₁ g₂) = b g₁ * b g₂)) ∧
    -- Part 2: Explicit projective unitary action on the coherent-state Fock space.
    (basicAction lu1One = LinearMap.id ∧
     (∀ g₁ g₂ : LU1,
       (basicAction g₁).comp (basicAction g₂) = psCocycle g₁ g₂ • basicAction (lu1Mul g₁ g₂)) ∧
     (∀ (g : LU1) (x y : CohFock),
       bargmannForm (basicAction g x) (basicAction g y) = bargmannForm x y) ∧
     (∀ (k : ℤ) (α : ℕ →₀ ℂ),
       ∃ c : ℂ, c ≠ 0 ∧
         basicAction (1, k, α) (Finsupp.single (0, 0) 1) = c • Finsupp.single (k, α) 1)) ∧
    -- Part 3: Heisenberg oscillator commutation relations and irreducibility of AlgFock.
    ((∀ m n : ℕ,
       (opJPos m).comp (opJNeg n) - (opJNeg n).comp (opJPos m) =
         (if m = n then ((m + 1 : ℕ) : ℂ) else 0) • LinearMap.id) ∧
     (∀ m n : ℕ, (opJPos m).comp (opJPos n) = (opJPos n).comp (opJPos m)) ∧
     (∀ m n : ℕ, (opJNeg m).comp (opJNeg n) = (opJNeg n).comp (opJNeg m)) ∧
     (∀ w : ℤ, opJ0.comp (opShift w) - (opShift w).comp opJ0 = (w : ℂ) • opShift w) ∧
     (∀ W : Submodule ℂ AlgFock,
       W ≠ ⊥ →
       (∀ x ∈ W, opJ0 x ∈ W) →
       (∀ n : ℕ, ∀ x ∈ W, opJNeg n x ∈ W) →
       (∀ n : ℕ, ∀ x ∈ W, opJPos n x ∈ W) →
       (∀ w : ℤ, ∀ x ∈ W, opShift w x ∈ W) →
       W = ⊤)) ∧
    -- Part 4: Boson–Fermion correspondence (exact basis/character bijection with ⋀•(H⁺ ⊕ H̄⁻)).
    (∀ (k : ℤ) (E : ℕ),
      Nonempty
        ({p : Finset ℕ × Finset ℕ //
          (p.1.card : ℤ) - (p.2.card : ℤ) = k ∧
          (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E} ≃
         {μ : ℕ →₀ ℕ //
          ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) + k * (k - 1) / 2 = (E : ℤ)})) ∧
    -- Part 5: Naive multiplication by a Laurent loop preserves H⁺ ⊕ H⁻ iff the loop is constant.
    (∀ γ : ℤ →₀ ℂ,
      ((∀ v : ℤ →₀ ℂ, (∀ m < 0, v m = 0) → ∀ m < 0, laurentMul γ v m = 0) ∧
       (∀ v : ℤ →₀ ℂ, (∀ m ≥ 0, v m = 0) → ∀ m ≥ 0, laurentMul γ v m = 0)) ↔
      (∀ m : ℤ, m ≠ 0 → γ m = 0)) := by
  sorry

end OMA.S_mo_456658
