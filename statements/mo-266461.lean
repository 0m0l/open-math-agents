import Mathlib

/-!
# Convergence of Bessel (Sturm-Liouville) Expansions at the End Points

Source: https://mathoverflow.net/questions/266461 (Hosein Rahnama, 5 April 2017).

Consider a function `f : [0, a] → ℝ` (`a > 0`) and the two singular Sturm-Liouville systems
for zero- and first-order Bessel functions on `[0, a]`:

- **System A (zero-order Bessel, Neumann BC at `a`)**:
  `(r R')' + λ r R = 0`, `R(0) < ∞`, `R'(a) = 0`.
  Its eigenvalues are `λ₀ = 0` (`R₀(r) = 1`) and `λ_{n+1} = (j_{1,n+1} / a)²`
  (`R_{n+1}(r) = J₀(j_{1,n+1} r / a)`), where `0 < j_{1,1} < j_{1,2} < ⋯` are the positive
  zeros of `J₁ = -J₀'`.
- **System B (first-order Bessel, Dirichlet BC at `a`)**:
  `(r R')' + (λ r - 1/r) R = 0`, `R(0) < ∞`, `R(a) = 0`.
  (Note: the source display has a typographical `+ 1/r` instead of `- 1/r` while explicitly
  specifying first-order Bessel functions.)
  Its eigenvalues are `λ_n = (j_{1,n+1} / a)²` with eigenfunctions `R_n(r) = J₁(j_{1,n+1} r / a)`.

The question asks:
1. What are necessary, sufficient, and necessary-and-sufficient conditions for the Bessel
   expansion `S(r)` to converge to `f(r)` at the endpoints `r = 0` and `r = a`? In particular,
   why does System A converge to `f(r) = I₀(r)` at both endpoints even though `I₀'(a) ≠ 0`
   violates the Neumann boundary condition, whereas System B fails at both endpoints?
2. How does this generalize to other Sturm-Liouville expansions (Fourier, Chebyshev, etc.)?

## Main results formalized in `theorem main`

1. **Spectral structure of Systems A and B**: `besselJ1Zero` strictly increases to `+∞` and
   enumerates all positive zeros of `J₁`; System A and System B eigenfunctions solve their
   respective singular Sturm-Liouville ODEs and boundary conditions, are pairwise orthogonal
   in `L²([0, a], r dr)`, and have explicit positive squared norms.
2. **System B (forced/Dirichlet endpoints) — exact necessary and sufficient condition**:
   For every `a > 0` and every `f : ℝ → ℝ`, the System B series converges to `f(0)` at `r = 0`
   iff `f(0) = 0`, and converges to `f(a)` at `r = a` iff `f(a) = 0`. In particular, for
   `f = I₀`, System B fails to converge to `I₀` at both endpoints.
3. **System A (natural/Neumann endpoint `r = a` and singular endpoint `r = 0`) — sufficient
   conditions without boundary conditions**:
   - For every `f ∈ C¹([0, a])`, the System A expansion at `r = a` converges absolutely to
     `f(a)` (with no requirement that `f'(a) = 0`).
   - For every `f ∈ C²([0, a])`, the System A expansion at `r = 0` converges absolutely to
     `f(0)` (with no requirement that `f'(0) = 0` or `f'(a) = 0`).
4. **Explicit `I₀` benchmark (non-necessity of Neumann BC for System A)**:
   `I₀'(a) = I₁(a) > 0` violates the Neumann BC `R'(a) = 0`, yet the System A coefficients of
   `I₀` match the exact closed form `C₀ = 2 I₁(a) / a` and
   `C_{n+1} = 2 a I₁(a) / (J₀(j_{1,n+1}) (a² + j_{1,n+1}²))`, and `S_A(I₀)` converges to
   `I₀(0)` at `r = 0` and to `I₀(a)` at `r = a`.
5. **Sharpness at the singular endpoint `r = 0`**:
   Continuity on `[0, a]`, even with `f(0) = f(a) = 0`, is NOT sufficient for convergence of
   System A at `r = 0`: there exists `f ∈ C([0, a])` vanishing at both endpoints whose System A
   series at `r = 0` is not summable.
6. **Generalization to Sturm-Liouville, Fourier, and Chebyshev expansions**:
   - **Forced-endpoint principle**: for any weighted orthogonal family `φ` on `[p, q]` vanishing
     at an endpoint `x₀`, the expansion converges to `f(x₀)` iff `f(x₀) = 0`.
   - **Fourier sine series on `[0, a]`**: converges to `f(0)` iff `f(0) = 0`, and to `f(a)` iff
     `f(a) = 0`.
   - **Fourier cosine series on `[0, a]`**: for every `f ∈ C¹([0, a])` (no Neumann BC required),
     converges absolutely to `f(0)` and `f(a)`.
   - **Chebyshev series on `[-1, 1]`**: for every `f ∈ C¹([-1, 1])` (no endpoint derivative
     condition required), converges absolutely to `f(1)` and `f(-1)`.
-/

namespace OMA.S_mo_266461

/-- Zero-order Bessel function of the first kind `J₀(x)`. -/
noncomputable def besselJ0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / ((Nat.factorial k : ℝ) ^ 2) * (x / 2) ^ (2 * k)

/-- First-order Bessel function of the first kind `J₁(x)`. -/
noncomputable def besselJ1 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) *
    (x / 2) ^ (2 * k + 1)

/-- Zero-order modified Bessel function of the first kind `I₀(x)`. -/
noncomputable def besselI0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / ((Nat.factorial k : ℝ) ^ 2) * (x / 2) ^ (2 * k)

/-- First-order modified Bessel function of the first kind `I₁(x)`. -/
noncomputable def besselI1 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) *
    (x / 2) ^ (2 * k + 1)

/-- The set of positive zeros of `J₁`. -/
def besselJ1PosZeros : Set ℝ :=
  {x : ℝ | 0 < x ∧ besselJ1 x = 0}

/-- The `n`-th positive zero `j_{1, n+1}` of `J₁` (0-indexed: `besselJ1Zero 0 = j_{1,1}`). -/
noncomputable def besselJ1Zero : ℕ → ℝ
  | 0 => sInf besselJ1PosZeros
  | n + 1 => sInf {x : ℝ | besselJ1Zero n < x ∧ besselJ1 x = 0}

/-- General weighted expansion coefficient of `f` against `φ n` on `[p, q]` with weight `w`. -/
noncomputable def weightedCoeff (p q : ℝ) (w : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ x in p..q, w x * f x * φ n x) / (∫ x in p..q, w x * (φ n x) ^ 2)

/-- The `n`-th term of the weighted expansion of `f` evaluated at `x`. -/
noncomputable def weightedTerm (p q : ℝ) (w : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (x : ℝ) (n : ℕ) : ℝ :=
  weightedCoeff p q w φ f n * φ n x

/-- Eigenfrequencies `α_n` of System A (`α₀ = 0`, `α_{n+1} = j_{1,n+1} / a`). -/
noncomputable def besselAEig (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => besselJ1Zero n / a

/-- Eigenfunctions `R_n(r) = J₀(α_n r)` of System A on `[0, a]`. -/
noncomputable def besselAEigenfun (a : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  besselJ0 (besselAEig a n * r)

/-- System A Bessel-Dini expansion coefficient `C_n^{(A)}(f)`. -/
noncomputable def besselACoeff (a : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  weightedCoeff 0 a (fun r => r) (besselAEigenfun a) f n

/-- The `n`-th term `C_n^{(A)}(f) J₀(α_n r)` of the System A expansion at `r`. -/
noncomputable def besselATerm (a : ℝ) (f : ℝ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  weightedTerm 0 a (fun r => r) (besselAEigenfun a) f r n

/-- Eigenfrequencies `β_n = j_{1,n+1} / a` of System B on `[0, a]`. -/
noncomputable def besselBEig (a : ℝ) (n : ℕ) : ℝ :=
  besselJ1Zero n / a

/-- Eigenfunctions `R_n(r) = J₁(β_n r)` of System B on `[0, a]`. -/
noncomputable def besselBEigenfun (a : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  besselJ1 (besselBEig a n * r)

/-- System B Fourier-Bessel expansion coefficient `C_n^{(B)}(f)`. -/
noncomputable def besselBCoeff (a : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  weightedCoeff 0 a (fun r => r) (besselBEigenfun a) f n

/-- The `n`-th term `C_n^{(B)}(f) J₁(β_n r)` of the System B expansion at `r`. -/
noncomputable def besselBTerm (a : ℝ) (f : ℝ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  weightedTerm 0 a (fun r => r) (besselBEigenfun a) f r n

/-- Fourier sine eigenfunctions `sin((n+1) π x / a)` on `[0, a]` (Dirichlet BCs). -/
noncomputable def fourierSinEigenfun (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / a)

/-- The `n`-th term of the Fourier sine series of `f` on `[0, a]` at `x`. -/
noncomputable def fourierSinTerm (a : ℝ) (f : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  weightedTerm 0 a (fun _ => 1) (fourierSinEigenfun a) f x n

/-- Fourier cosine eigenfunctions `cos(n π x / a)` on `[0, a]` (Neumann BCs). -/
noncomputable def fourierCosEigenfun (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * Real.pi * x / a)

/-- The `n`-th term of the Fourier cosine series of `f` on `[0, a]` at `x`. -/
noncomputable def fourierCosTerm (a : ℝ) (f : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  weightedTerm 0 a (fun _ => 1) (fourierCosEigenfun a) f x n

/-- Chebyshev polynomials of the first kind `T_n(x)` on `[-1, 1]`. -/
noncomputable def chebyshevEigenfun (n : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x

/-- The `n`-th term of the Chebyshev expansion of `f` on `[-1, 1]` at `x`. -/
noncomputable def chebyshevTerm (f : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  weightedTerm (-1) 1 (fun t => Real.sqrt (1 - t ^ 2)⁻¹) chebyshevEigenfun f x n

theorem main :
    -- (1) Complete enumeration of positive zeros of J₁ and spectral properties of Systems A and B
    (StrictMono besselJ1Zero ∧
      Set.range besselJ1Zero = besselJ1PosZeros ∧
      Filter.Tendsto besselJ1Zero Filter.atTop Filter.atTop) ∧
    (∀ a : ℝ, 0 < a →
      -- System A: ODE, Neumann BC at a, orthogonality, positive norms
      (∀ n : ℕ, ∀ r : ℝ,
        deriv (fun t => t * deriv (besselAEigenfun a n) t) r +
          (besselAEig a n) ^ 2 * r * besselAEigenfun a n r = 0) ∧
      (∀ n : ℕ, deriv (besselAEigenfun a n) a = 0) ∧
      (∀ m n : ℕ, m ≠ n →
        ∫ r in (0 : ℝ)..a, r * besselAEigenfun a m r * besselAEigenfun a n r = 0) ∧
      (∀ n : ℕ, 0 < ∫ r in (0 : ℝ)..a, r * (besselAEigenfun a n r) ^ 2) ∧
      -- System B: ODE on (0, ∞), Dirichlet BCs at 0 and a, orthogonality, positive norms
      (∀ n : ℕ, ∀ r : ℝ, 0 < r →
        deriv (fun t => t * deriv (besselBEigenfun a n) t) r +
          ((besselBEig a n) ^ 2 * r - 1 / r) * besselBEigenfun a n r = 0) ∧
      (∀ n : ℕ, besselBEigenfun a n 0 = 0 ∧ besselBEigenfun a n a = 0) ∧
      (∀ m n : ℕ, m ≠ n →
        ∫ r in (0 : ℝ)..a, r * besselBEigenfun a m r * besselBEigenfun a n r = 0) ∧
      (∀ n : ℕ, 0 < ∫ r in (0 : ℝ)..a, r * (besselBEigenfun a n r) ^ 2)) ∧
    -- (2) System B: exact necessary and sufficient endpoint convergence conditions, and I₀ failure
    (∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ,
      (HasSum (besselBTerm a f 0) (f 0) ↔ f 0 = 0) ∧
      (HasSum (besselBTerm a f a) (f a) ↔ f a = 0)) ∧
    (∀ a : ℝ, 0 < a →
      ¬ HasSum (besselBTerm a besselI0 0) (besselI0 0) ∧
      ¬ HasSum (besselBTerm a besselI0 a) (besselI0 a)) ∧
    -- (3) System A: sufficient conditions at r = a (C¹) and r = 0 (C²), with no boundary conditions
    (∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc 0 a) →
      Summable (fun n => |besselATerm a f a n|) ∧
      HasSum (besselATerm a f a) (f a)) ∧
    (∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Set.Icc 0 a) →
      Summable (fun n => |besselATerm a f 0 n|) ∧
      HasSum (besselATerm a f 0) (f 0)) ∧
    -- (4) Benchmark f = I₀: violates Neumann BC at a, exact coefficients, converges at 0 and a
    (∀ a : ℝ, 0 < a →
      deriv besselI0 a = besselI1 a ∧ 0 < besselI1 a ∧
      besselACoeff a besselI0 0 = 2 * besselI1 a / a ∧
      (∀ n : ℕ, besselACoeff a besselI0 (n + 1) =
        2 * a * besselI1 a / (besselJ0 (besselJ1Zero n) * (a ^ 2 + (besselJ1Zero n) ^ 2))) ∧
      HasSum (besselATerm a besselI0 0) (besselI0 0) ∧
      HasSum (besselATerm a besselI0 a) (besselI0 a)) ∧
    -- (5) Sharpness at r = 0: continuity (even with f(0) = f(a) = 0) does not suffice for System A
    (∀ a : ℝ, 0 < a →
      ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 a) ∧ f 0 = 0 ∧ f a = 0 ∧
        ¬ Summable (besselATerm a f 0)) ∧
    -- (6) Generalization to Sturm-Liouville, Fourier, and Chebyshev expansions
    (∀ (p q x₀ : ℝ) (w : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n : ℕ, φ n x₀ = 0) →
      (HasSum (weightedTerm p q w φ f x₀) (f x₀) ↔ f x₀ = 0)) ∧
    (∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ,
      (HasSum (fourierSinTerm a f 0) (f 0) ↔ f 0 = 0) ∧
      (HasSum (fourierSinTerm a f a) (f a) ↔ f a = 0)) ∧
    (∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc 0 a) →
      Summable (fun n => |fourierCosTerm a f 0 n|) ∧
      HasSum (fourierCosTerm a f 0) (f 0) ∧
      Summable (fun n => |fourierCosTerm a f a n|) ∧
      HasSum (fourierCosTerm a f a) (f a)) ∧
    (∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc (-1) 1) →
      Summable (fun n => |chebyshevTerm f 1 n|) ∧
      HasSum (chebyshevTerm f 1) (f 1) ∧
      Summable (fun n => |chebyshevTerm f (-1) n|) ∧
      HasSum (chebyshevTerm f (-1)) (f (-1))) := by
  sorry

end OMA.S_mo_266461
