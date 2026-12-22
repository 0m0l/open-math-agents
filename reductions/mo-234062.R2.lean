import OMAStatements.S_mo_234062

/-!
# mo-234062: base cases N ≤ 30 + assembly theorem + the outer single-pair lemma

Exponential-weight pair reduction (pins with weights |a_i|^{2(N−1)}): the conclusion for N follows from positivity of every pair
function P(θ) = N cosh(τ(N−1)/2) + 2Σ(N−k) cosh(τY_k) cos kθ. H1: the cases N ≤ 30 (kernel-checked Levinson certificates).
H2: for N ≥ 31, diagonal dominance (pairs of log-length ≥ 2 ln 3), a corner Schur-complement argument and a Schur reduction
(Schoenberg + Carathéodory–Fejér) reduce everything to H3: the outer single-pair inequalities E₁ ≥ 0 and D_N + Q_τ > 0.
-/

namespace OMA.R_mo_234062_R2

/-- Base cases `N ≤ 30`: the statement for every `N ≤ 30`. -/
def H1 : Prop :=
  ∀ N : ℕ, N ≤ 30 → ∀ a : Fin N → ℂ,
    (∀ k : ℕ, 1 ≤ k → k < N → OMA.S_mo_234062.moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
    ∀ k : ℕ, 1 ≤ k → k < N → OMA.S_mo_234062.elementary a k = 0

/-- Assembly for `N ≥ 31`: the outer single-pair statements (`E₁ ≥ 0` and `D_N + Q_τ > 0` on short outer pairs) imply the
statement for `N` (corner: λ⁴ ≤ 0.52 m; long pairs: diagonal dominance; outer: Schur reduction). -/
def H2 : Prop :=
  ∀ N : ℕ, 31 ≤ N →
    let Q : ℕ → ℝ → ℝ := fun k x => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q)
    let Y : ℕ → ℝ → ℝ → ℝ := fun k a b =>
      ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (Q k (Real.exp b)) - Real.log (Q k (Real.exp a))) / (b - a)
    (∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
      (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2) →
      (∀ θ : ℝ, 0 ≤ (N : ℝ) * (((N : ℝ) - 1) / 2) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Y k a b ^ 2 * Real.cos (k * θ)) ∧
        0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
          (N : ℝ) * ((b - a) * (((N : ℝ) - 1) / 2) - 1 + Real.exp (-((b - a) * (((N : ℝ) - 1) / 2)))) / 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) *
            (((b - a) * Y k a b - 1 + Real.exp (-((b - a) * Y k a b))) / 2 * Real.cos (k * θ))) ∨
        2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Y k a b) <
          (N : ℝ) * Real.cosh ((b - a) * (((N : ℝ) - 1) / 2))) →
    ∀ a : Fin N → ℂ,
      (∀ k : ℕ, 1 ≤ k → k < N → OMA.S_mo_234062.moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
      ∀ k : ℕ, 1 ≤ k → k < N → OMA.S_mo_234062.elementary a k = 0

/-- OUTER single pairs (wDH): for `N ≥ 31`, every path `0 ≤ a < b` (log-moduli) of length `b − a < 2 log 3` whose right end
is outer (`L(b) = m / sinh(b/2) ≥ L0(m) = (2/3)(0.52 m)^{1/4}`): [`E₁(θ) ≥ 0` and `D_N(θ) + Q_τ(θ) > 0` for all θ] or diagonal
dominance `2Σ(N−k) cosh(τY_k) < N cosh(τ m/2)`. -/
def H3 : Prop :=
  ∀ N : ℕ, 31 ≤ N →
    let Q : ℕ → ℝ → ℝ := fun k x => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q)
    let Y : ℕ → ℝ → ℝ → ℝ := fun k a b =>
      ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (Q k (Real.exp b)) - Real.log (Q k (Real.exp a))) / (b - a)
    ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
      (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2) →
      (∀ θ : ℝ, 0 ≤ (N : ℝ) * (((N : ℝ) - 1) / 2) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Y k a b ^ 2 * Real.cos (k * θ)) ∧
        0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
          (N : ℝ) * ((b - a) * (((N : ℝ) - 1) / 2) - 1 + Real.exp (-((b - a) * (((N : ℝ) - 1) / 2)))) / 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) *
            (((b - a) * Y k a b - 1 + Real.exp (-((b - a) * Y k a b))) / 2 * Real.cos (k * θ))) ∨
        2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Y k a b) <
          (N : ℝ) * Real.cosh ((b - a) * (((N : ℝ) - 1) / 2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_234062.main := by
  intro h1 h2 h3 N a hyp
  rcases le_or_gt N 30 with hN | hN
  · exact h1 N hN a hyp
  · exact h2 N hN (h3 N hN) a hyp

end OMA.R_mo_234062_R2
