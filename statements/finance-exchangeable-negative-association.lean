import Mathlib

/-!
# Does a negatively associated joint mix always have an exchangeable negatively associated version?

Source: https://arxiv.org/abs/2204.11438
Credit: @SkylerIreland

A random vector `X = (X_1, …, X_n)` is negatively associated if `Cov(f(X_A), g(X_B)) ≤ 0` for all
disjoint nonempty `A, B ⊂ {1, …, n}` and all coordinatewise non-decreasing real functions `f, g`
for which `f(X_A)` and `g(X_B)` have finite second moments; here `X_A = (X_i)_{i ∈ A}`. The vector
is exchangeable if permuting its coordinates does not change its law. Let `n ≥ 4` and let `F` be a
probability law on `ℝ`. Suppose there is a negatively associated vector `(X_1, …, X_n)` with every
`X_i` of law `F` and `X_1 + ⋯ + X_n` almost surely constant. Prove or disprove: there is always a
vector `(Y_1, …, Y_n)` that is exchangeable and negatively associated, with every `Y_i` of law `F`
and `Y_1 + ⋯ + Y_n` almost surely constant.

A random vector is given by its law, a probability measure on `Fin n → ℝ`. Finite second moments
is `MemLp _ 2` (which includes measurability), and the covariance inequality is
`E[f g] ≤ E[f] E[g]`.
-/

namespace OMA.S_finance_exchangeable_negative_association

open MeasureTheory

/-- The law `μ` is negatively associated. -/
def IsNA {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  ∀ A B : Finset (Fin n), A.Nonempty → B.Nonempty → Disjoint A B →
    ∀ (f : (A → ℝ) → ℝ) (g : (B → ℝ) → ℝ), Monotone f → Monotone g →
      MemLp (fun x : Fin n → ℝ => f fun i => x i) 2 μ →
        MemLp (fun x : Fin n → ℝ => g fun i => x i) 2 μ →
          ∫ x, f (fun i => x i) * g (fun i => x i) ∂μ ≤
            (∫ x, f (fun i => x i) ∂μ) * ∫ x, g (fun i => x i) ∂μ

/-- The law `μ` is exchangeable. -/
def IsExchangeable {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), μ.map (fun x => x ∘ σ) = μ

/-- `μ` is a probability law with every marginal `F` and almost surely constant sum. -/
def IsJointMix {n : ℕ} (F : Measure ℝ) (μ : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ i, μ.map (fun x => x i) = F) ∧ ∃ c : ℝ, ∀ᵐ x ∂μ, ∑ i, x i = c

theorem main : ∀ n : ℕ, 4 ≤ n → ∀ F : Measure ℝ, IsProbabilityMeasure F →
    (∃ μ : Measure (Fin n → ℝ), IsJointMix F μ ∧ IsNA μ) →
      ∃ ν : Measure (Fin n → ℝ), IsJointMix F ν ∧ IsNA ν ∧ IsExchangeable ν := by
  sorry

end OMA.S_finance_exchangeable_negative_association
