import Mathlib

/-!
# CLT along subsequences in Banach spaces without cotype 2 (arXiv:2605.01093)

Source: https://arxiv.org/abs/2605.01093
Credit: Sudharsan Rajendiran

For i.i.d. `B`-valued random variables `X_1, X_2, …` with partial sums `S_n`, the paper proves:
if the Banach space `B` has cotype 2, then `S_n / √n` converges weakly iff `S_(m_n) / √(m_n)`
converges weakly for some subsequence `(m_n)` of positive integers. The authors conjecture that
this result is false if `B` is not of cotype 2. We state the conjecture as: for every real
separable Banach space `B` that does not have cotype 2, there are i.i.d. `B`-valued random
variables and a subsequence `(m_n)` such that `S_(m_n) / √(m_n)` converges weakly but `S_n / √n`
does not (the other implication holds in every space).

Conventions: random variables are indexed from `0`, so `S_n = X_0 + ⋯ + X_(n-1)`;
`B` carries its Borel σ-algebra; weak convergence of the laws of `Y_k` means that there is a
probability measure `μ` on `B` with `E[f(Y_k)] → ∫ f dμ` for every bounded continuous
`f : B → ℝ`. Cotype 2 (Rademacher cotype) means: there is `C` with
`∑ ‖x_i‖² ≤ C · 2^(-n) ∑_(ε ∈ {±1}^n) ‖∑ ε_i x_i‖²` for all finite families `x_1, …, x_n`.
-/

namespace OMA.S_arxiv_2605_01093

open MeasureTheory ProbabilityTheory

/-- `B` has (Rademacher) cotype 2. Signs are encoded by `Bool` (`true ↦ 1`, `false ↦ -1`). -/
def HasCotype2 (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → B),
    ∑ i, ‖x i‖ ^ 2 ≤
      C * ((1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        ‖∑ i, (if ε i then (1 : ℝ) else -1) • x i‖ ^ 2)

/-- The laws of the random variables `Y k` converge weakly to some probability measure. -/
def ConvergesWeakly {Ω B : Type} [MeasurableSpace Ω] [TopologicalSpace B] [MeasurableSpace B]
    (P : Measure Ω) (Y : ℕ → Ω → B) : Prop :=
  ∃ μ : ProbabilityMeasure B, ∀ f : BoundedContinuousFunction B ℝ,
    Filter.Tendsto (fun k => ∫ ω, f (Y k ω) ∂P) Filter.atTop (nhds (∫ x, f x ∂(μ : Measure B)))

/-- The normalised partial sum `S_n / √n` with `S_n = X_0 + ⋯ + X_(n-1)`. -/
noncomputable def normSum {Ω B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (X : ℕ → Ω → B) (n : ℕ) (ω : Ω) : B :=
  (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω

theorem main :
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B],
      ¬ HasCotype2 B →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → B) (m : ℕ → ℕ),
        (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
        StrictMono m ∧ 0 < m 0 ∧
        ConvergesWeakly P (fun k => normSum X (m k)) ∧
        ¬ ConvergesWeakly P (fun n => normSum X (n + 1)) := by
  sorry

end OMA.S_arxiv_2605_01093
