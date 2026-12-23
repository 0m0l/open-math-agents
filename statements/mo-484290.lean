import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Moments of Hermite Functions of Centered Gaussian Vectors

Source: https://mathoverflow.net/questions/484290

Let $(N_1, \dots, N_{2n})$ be a centered Gaussian vector in $\mathbb{R}^{2n}$ with symmetric
positive definite covariance matrix $C = (c_{ij})_{1 \le i,j \le 2n}$. For $t \ge 0$, define
$$E_n(C, t) := \mathbb{E}\!\left[\prod_{i=1}^{2n} N_i e^{-t N_i^2 / 2}\right], \qquad
  e_n(C) := \mathbb{E}\!\left[\prod_{i=1}^{2n} N_i\right] = E_n(C, 0),$$
and $E_n(C) := E_n(C, 1) = \mathbb{E}[\prod_{i=1}^{2n} \psi_1(N_i)]$ where
$\psi_1(x) = x e^{-x^2/2}$ is the unnormalized first Hermite function.

We establish four results answering the questions and conjectures posed in MathOverflow #484290:
1. **Exact Gaussian-to-Isserlis reduction**: For every $n \in \mathbb{N}$, positive definite
   covariance matrix $C \in M_{2n}(\mathbb{R})$, and $t \ge 0$, both $I + tC$ and the transformed
   covariance matrix $C_t := C(I + tC)^{-1}$ are positive definite, and
   $$E_n(C, t) = \frac{1}{\sqrt{\det(I + tC)}} \, e_n\!\bigl(C(I + tC)^{-1}\bigr).$$
2. **Exact Isserlis block-decorrelation**: Whenever a subset $S \subseteq \operatorname{Fin}(2n)$
   of odd cardinality is uncorrelated with its complement ($C_{ij} = C_{ji} = 0$ for all
   $i \in S, j \notin S$), the transformed covariance $C_t = C(I + tC)^{-1}$ preserves the same
   block-diagonal decoupling, every perfect matching of $\operatorname{Fin}(2n)$ hits a zero entry
   of $C_t$ (so every term in the Isserlis/Hafnian expansion vanishes), and
   $$E_n(C, t) = 0 \qquad \text{and} \qquad e_n(C) = 0.$$
3. **Small-covariance scaling law**: For every $n \in \mathbb{N}$, positive definite $C$, and
   $\lambda > 0$,
   $$E_n(\lambda C, 1) = \frac{\lambda^n}{\sqrt{\det(I + \lambda C)}} \,
     e_n\!\bigl(C(I + \lambda C)^{-1}\bigr).$$
4. **Disproof of $|E_n| \le |e_n|$ and of monotonicity of $f(t) = E_n(C, t)^2$**: There exists a
   strictly positive definite $4 \times 4$ covariance matrix $C$ with entrywise non-negative
   entries ($C_{ij} \ge 0$ for all $i, j$) such that $e_2(C) = E_2(C, 0) = 0$ while for every
   $t \ge 0$,
   $$E_2(C, t) = \frac{-3t}{(1 + t)^2 (1 + 5t + t^2)^2 \sqrt{1 + 5t + t^2}}.$$
   In particular, $|E_2(C, 1)| > |e_2(C)|$ and $E_2(C, t)^2 > E_2(C, 0)^2$ for every $t > 0$,
   refuting both $|E_n| \le |e_n|$ and the non-increasing conjecture for $f(t)$ (even on arbitrarily
   small intervals $[0, \delta]$ near $t = 0$).
-/

namespace OMA.S_mo_484290

open Matrix MeasureTheory

/-- The Gaussian expectation `E[f(N)]` for `N ~ N(0, C)` with positive definite covariance
`C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ`, defined via the standard Lebesgue density on `ℝ^{2n}`. -/
noncomputable def gaussExpect {n : ℕ} (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (f : (Fin (2 * n) → ℝ) → ℝ) : ℝ :=
  ((2 * Real.pi) ^ n * Real.sqrt C.det)⁻¹ *
    ∫ x : Fin (2 * n) → ℝ, f x * Real.exp (-(1 / 2 : ℝ) * dotProduct x (C⁻¹ *ᵥ x))

/-- The Isserlis moment `e_n(C) = E[∏_{i=1}^{2n} N_i]`. -/
noncomputable def isserlisMoment {n : ℕ} (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : ℝ :=
  gaussExpect C (fun x => ∏ i : Fin (2 * n), x i)

/-- The parameterized Hermite moment `E_n(C, t) = E[∏_{i=1}^{2n} N_i exp(-t N_i^2 / 2)]`. -/
noncomputable def hermiteMoment {n : ℕ} (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (t : ℝ) : ℝ :=
  gaussExpect C (fun x => ∏ i : Fin (2 * n), x i * Real.exp (-(t / 2) * (x i) ^ 2))

/-- The transformed covariance matrix `C_t = C * (I + t C)⁻¹`. -/
noncomputable def transformedCov {n : ℕ} (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (t : ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  C * (1 + t • C)⁻¹

/-- A subset `S ⊆ Fin (2 * n)` is block-uncorrelated with its complement under `C` if all cross
entries vanish. -/
def IsBlockUncorrelated {n : ℕ} (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (S : Finset (Fin (2 * n))) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, C i j = 0 ∧ C j i = 0

/-- A fixed-point-free involution `σ` on `Fin (2 * n)` representing a pairing (perfect matching)
in the Isserlis/Hafnian sum. -/
def IsPerfectMatching {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i)

/-- Main theorem for MathOverflow #484290:
1. Exact reduction `E_n(C, t) = det(I + t C)^(-1/2) * e_n(C (I + t C)⁻¹)` with positivity of
   `I + t C` and `C (I + t C)⁻¹`.
2. Block-decorrelation: if an odd-size block `S` is uncorrelated with `Sᶜ` under `C`, then `C_t`
   remains block-uncorrelated, `E_n(C, t) = 0`, `e_n(C) = 0`, and every perfect matching hits a
   zero entry of `C_t`.
3. Small-covariance scaling: `E_n(λ C, 1) = λ^n * det(I + λ C)^(-1/2) * e_n(C (I + λ C)⁻¹)` for
   all `λ > 0`.
4. Counterexample to `|E_n| ≤ |e_n|` and to monotonicity of `t ↦ E_n(C, t)^2` (even for strictly
   positive definite, entrywise non-negative covariance matrices `C` of size `4 × 4` and arbitrarily
   small `t > 0`). -/
theorem main :
    (∀ (n : ℕ) (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (t : ℝ),
      C.PosDef → 0 ≤ t →
      (1 + t • C).PosDef ∧
      (transformedCov C t).PosDef ∧
      hermiteMoment C t =
        (Real.sqrt (1 + t • C).det)⁻¹ * isserlisMoment (transformedCov C t)) ∧
    (∀ (n : ℕ) (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (t : ℝ)
      (S : Finset (Fin (2 * n))),
      C.PosDef → 0 ≤ t → IsBlockUncorrelated C S → Odd S.card →
      IsBlockUncorrelated (transformedCov C t) S ∧
      hermiteMoment C t = 0 ∧
      isserlisMoment C = 0 ∧
      ∀ (σ : Equiv.Perm (Fin (2 * n))), IsPerfectMatching σ →
        ∃ i, transformedCov C t i (σ i) = 0) ∧
    (∀ (n : ℕ) (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (lam : ℝ),
      C.PosDef → 0 < lam →
      hermiteMoment (lam • C) 1 =
        lam ^ n * (Real.sqrt (1 + lam • C).det)⁻¹ *
          isserlisMoment (C * (1 + lam • C)⁻¹)) ∧
    (∃ C : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ,
      C.PosDef ∧
      (∀ i j, 0 ≤ C i j) ∧
      isserlisMoment C = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        hermiteMoment C t =
          -(3 * t) / ((1 + t) ^ 2 * (1 + 5 * t + t ^ 2) ^ 2 * Real.sqrt (1 + 5 * t + t ^ 2))) ∧
      |hermiteMoment C 1| > |isserlisMoment C| ∧
      (∀ t : ℝ, 0 < t → (hermiteMoment C t) ^ 2 > (hermiteMoment C 0) ^ 2)) := by
  sorry

end OMA.S_mo_484290
