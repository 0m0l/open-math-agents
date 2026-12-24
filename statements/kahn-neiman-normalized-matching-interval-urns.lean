import Mathlib

/-!
# Normalized matching property for competing urns conditioned on interval occupancies

Source: https://arxiv.org/abs/1001.0610 (Question 17, in Section 5, Final remarks, of J. Kahn and
M. Neiman, Conditional negative association for competing urns, Random Structures Algorithms 41
(2012), 262-281)

Drop `m` balls independently into `n` urns, ball `i` landing in urn `j` with probability
`p_ij ≥ 0` (`∑_j p_ij = 1`; the balls need not be identically distributed), and let `B_j` be the
number of balls in urn `j`. Fix `d < n` and integers `0 ≤ ℓ_j ≤ h_j` for `j ≤ d`, and let
`Q = {ℓ_j ≤ B_j ≤ h_j for all j ≤ d}`, with `P(Q) > 0`. Let `ν` be the law of the set
`X = σ⁻¹(n) ⊆ [m]` of balls in urn `n`, given `Q` (`σ` is the random map from balls to urns).

A measure `ν` on `2^[m]` has the normalized matching property if `ν(· | |X| = k)` is
stochastically increasing in `k`: for every increasing family `F ⊆ 2^[m]` and all `l < k` with
`ν(|X| = l) > 0` and `ν(|X| = k) > 0`, `ν(X ∈ F | |X| = l) ≤ ν(X ∈ F | |X| = k)`.

Question (Kahn and Neiman). Does `ν` always have the normalized matching property?

(The urns `d + 1, …, n - 1` are unconstrained; merging them changes nothing.)

The above is the wording of the Left to Solve page. The paper itself asks: is it true that for
any `σ ∈ [n]^[m]` with law `P(σ) ∝ ∏_i γ_{i σ(i)}` (`γ ≥ 0`) and `Q` as in its display (Q), namely
`I ∪ J ∪ K` a partition of `[n]`, cut points `0 = a_0(j) < ⋯ < a_{k_j}(j) = m + 1` and
`Q = {a_{t_j}(j) ≤ |σ⁻¹(j)| < a_{t_j + 1}(j) for all j ∈ K}`, the law of `σ⁻¹(K)` given `Q` has the
normalized matching property? There a measure `μ` has the property if, with `X` chosen according
to `μ` and `ξ = |X|`, `μ(· | ξ = k) ⪰ μ(· | ξ = l)` whenever `k > l`, where `μ ⪰ μ'` means
`μ(A) ≥ μ'(A)` for each increasing `A`. The two forms are equivalent: the property is preserved
by passing to complements `X ↦ [m] \ X`; merging the unconstrained urns `I ∪ J` into urn `n`
turns the paper's form into the case `d = n - 1` of the one above, and conversely giving the
urns `d + 1, …, n - 1` the trivial interval `[0, m]` turns the one above into the paper's form
with `K = {1, …, n - 1}`. Chan (arXiv:2509.06273) reads Question 17 in the same way (the set of
balls in urn `n`, given constraints on urns `1, …, d`) and proves the property when `Q` is
`{B_j ≥ 1 for all j ≤ d}` or `{B_j = a_j for all j ≤ d}`; general intervals are open.

Conventions:
- Balls are `Fin m` and urns are `Fin n`, numbered from `0`: urn `j` of the source
  (`1 ≤ j ≤ n`) is the index `j - 1`. So the constrained urns `1, …, d` are the indices `j`
  with `(j : ℕ) < d`, and urn `n` is the index `n - 1`, tested as `(σ i : ℕ) + 1 = n`
  (no truncated subtraction). As `d < n`, there is at least one urn.
- `m`, `n`, `d` range over `ℕ` (which contains `0`); `m = 0` and `d = 0` (no constraint) are
  allowed, as the source excludes neither.
- `p : Fin m → Fin n → ℝ` with `0 ≤ p i j` and `∑ j, p i j = 1`. An assignment
  `σ : Fin m → Fin n` has probability `∏ i, p i (σ i)` (the balls are independent) and
  `prob p E` is the probability of a finset `E` of assignments. The paper's unnormalized
  weights `γ` give the same laws once each row is normalized.
- `ℓ h : Fin n → ℕ`; only their values at the indices `j < d` matter. Natural numbers give
  `0 ≤ ℓ_j`; `h_j` may exceed `m`. The hypothesis `ℓ j ≤ h j` for `j < d` is the source's.
- A measure on `2^[m]` is given by its point masses `ν : Finset (Fin m) → ℝ`; a family of
  subsets is a `Finset (Finset (Fin m))` (every family is finite) and its measure is the sum of
  the point masses. `ν(|X| = k)` is the sum over `Finset.powersetCard k univ`.
- Increasing family: `IsUpperSet` for the inclusion order of `Finset (Fin m)`.
- The law of `X` given `Q` is `ν S = P({X = S} ∩ Q) / P(Q)`, with `P(Q) > 0` assumed as in the
  source; conditional probabilities given `|X| = k` are ratios, used only for levels of positive
  mass, as in the source. All pairs `l < k` are compared, not only consecutive levels.
- The source asks a yes/no question and conjectures neither answer; `main` states the
  positive answer.

Not stated here: the consequence the paper draws from a positive answer (conditional negative
association of generalized interval urn measures, its Question 13).

Credit: @cenyejinxi
-/

namespace OMA.S_kahn_neiman_normalized_matching_interval_urns

open Finset

/-- `B_j(σ) = |σ⁻¹(j)|`: the number of balls that the assignment `σ` puts in urn `j`. -/
def occupancy {m n : ℕ} (σ : Fin m → Fin n) (j : Fin n) : ℕ :=
  (univ.filter fun i => σ i = j).card

/-- `X(σ) = σ⁻¹(n)`: the set of balls in urn `n` of the source, the index `n - 1` of `Fin n`. -/
def ballsInLastUrn {m n : ℕ} (σ : Fin m → Fin n) : Finset (Fin m) :=
  univ.filter fun i => (σ i : ℕ) + 1 = n

/-- The event `Q = {ℓ_j ≤ B_j ≤ h_j for all j ≤ d}`, as a finset of assignments; the urns
`1, …, d` of the source are the indices `j < d`. -/
def eventQ (m : ℕ) {n : ℕ} (d : ℕ) (ℓ h : Fin n → ℕ) : Finset (Fin m → Fin n) :=
  univ.filter fun σ => ∀ j : Fin n, (j : ℕ) < d → ℓ j ≤ occupancy σ j ∧ occupancy σ j ≤ h j

/-- `P(E)`: the probability of a set `E` of assignments when the balls are thrown
independently, ball `i` into urn `j` with probability `p i j`. -/
noncomputable def prob {m n : ℕ} (p : Fin m → Fin n → ℝ) (E : Finset (Fin m → Fin n)) : ℝ :=
  ∑ σ ∈ E, ∏ i, p i (σ i)

/-- The law `ν` of `X = σ⁻¹(n)` given `Q`, by its point masses:
`ν S = P({X = S} ∩ Q) / P(Q)`. -/
noncomputable def condLaw {m n : ℕ} (p : Fin m → Fin n → ℝ) (d : ℕ) (ℓ h : Fin n → ℕ)
    (S : Finset (Fin m)) : ℝ :=
  prob p ((eventQ m d ℓ h).filter fun σ => ballsInLastUrn σ = S) / prob p (eventQ m d ℓ h)

/-- `ν(|X| = k)`: the mass of the sets of size `k`. -/
noncomputable def levelMass {m : ℕ} (ν : Finset (Fin m) → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ powersetCard k univ, ν S

/-- The normalized matching property of a measure `ν` on `2^[m]` (given by its point masses):
for every increasing family `F` and all `l < k` with `ν(|X| = l) > 0` and `ν(|X| = k) > 0`,
`ν(X ∈ F | |X| = l) ≤ ν(X ∈ F | |X| = k)`. -/
def HasNormalizedMatching {m : ℕ} (ν : Finset (Fin m) → ℝ) : Prop :=
  ∀ F : Finset (Finset (Fin m)), IsUpperSet (F : Set (Finset (Fin m))) →
    ∀ l k : ℕ, l < k → 0 < levelMass ν l → 0 < levelMass ν k →
      (∑ S ∈ F ∩ powersetCard l univ, ν S) / levelMass ν l ≤
        (∑ S ∈ F ∩ powersetCard k univ, ν S) / levelMass ν k

theorem main :
    ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ i j, 0 ≤ p i j) → (∀ i, ∑ j, p i j = 1) →
      ∀ d : ℕ, d < n → ∀ ℓ h : Fin n → ℕ, (∀ j : Fin n, (j : ℕ) < d → ℓ j ≤ h j) →
        0 < prob p (eventQ m d ℓ h) →
        HasNormalizedMatching (condLaw p d ℓ h) := by
  sorry

end OMA.S_kahn_neiman_normalized_matching_interval_urns
