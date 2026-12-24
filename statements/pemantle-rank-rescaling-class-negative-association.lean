import Mathlib

/-!
LeftToSolve pemantle-rank-rescaling-class-negative-association
Source: https://arxiv.org/abs/math/0404095
Credit: @asieke
-/

namespace OMA.S_pemantle_rank_rescaling_class_negative_association

/-- The rank `|x| = ∑ xᵢ` of a configuration, i.e. its number of ones. -/
def rank {n : ℕ} (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- `μ' ∝ w · μ`: the law `μ'` is the normalisation of the density `w` against `μ`.
As `μ'` is a probability law, this forces the normaliser `∑ x, w x * μ x` to be positive. -/
def ProportionalTo {n : ℕ} (μ' μ : PMF (Fin n → Bool)) (w : (Fin n → Bool) → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x, (μ' x).toReal = c * (w x * (μ x).toReal)

/-- `q₀, …, qₙ ≥ 0` is log-concave without internal zeros. (Values beyond `n` are irrelevant.) -/
structure IsLogConcaveSeq (n : ℕ) (q : ℕ → ℝ) : Prop where
  nonneg : ∀ k ≤ n, 0 ≤ q k
  logConcave : ∀ k, k + 2 ≤ n → q k * q (k + 2) ≤ q (k + 1) ^ 2
  noInternalZeros : ∀ i j k, i < j → j < k → k ≤ n → q i ≠ 0 → q k ≠ 0 → q j ≠ 0

/-- The law of the independent juxtaposition `(X, Y)` of `X ∼ μ` and `Y ∼ ν`. -/
noncomputable def juxtapose {m n : ℕ} (μ : PMF (Fin m → Bool)) (ν : PMF (Fin n → Bool)) :
    PMF (Fin (m + n) → Bool) :=
  μ.bind fun x => ν.map fun y => Fin.append x y

/-- The class `𝒮`: the smallest class of laws on the cubes `{0,1}ⁿ` containing the laws of single
Bernoulli variables and closed under products, external fields and rank rescaling.
A Bernoulli law is precisely a probability law on `{0,1}` (any parameter `p ∈ [0,1]`).
The coordinates of a law are labelled, so relabelling them is included explicitly (the leaves of
the corresponding tree can carry any labels). -/
inductive PemantleClass : {n : ℕ} → PMF (Fin n → Bool) → Prop
  | bernoulli (μ : PMF (Fin 1 → Bool)) : PemantleClass μ
  | product {m n : ℕ} {μ : PMF (Fin m → Bool)} {ν : PMF (Fin n → Bool)} :
      PemantleClass μ → PemantleClass ν → PemantleClass (juxtapose μ ν)
  | relabel {n : ℕ} {μ : PMF (Fin n → Bool)} (σ : Equiv.Perm (Fin n)) :
      PemantleClass μ → PemantleClass (μ.map fun x => x ∘ σ)
  | externalField {n : ℕ} {μ μ' : PMF (Fin n → Bool)} (W : Fin n → ℝ) (hW : ∀ i, 0 < W i)
      (h : ProportionalTo μ' μ fun x => ∏ i, if x i = true then W i else 1) :
      PemantleClass μ → PemantleClass μ'
  | rankRescaling {n : ℕ} {μ μ' : PMF (Fin n → Bool)} (q : ℕ → ℝ) (hq : IsLogConcaveSeq n q)
      (h : ProportionalTo μ' μ fun x => q (rank x)) :
      PemantleClass μ → PemantleClass μ'

/-- Expectation of a real function on the cube `{0,1}ⁿ`. -/
noncomputable def expect {n : ℕ} (μ : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x, (μ x).toReal * f x

/-- Negative association of the coordinates: `E[f g] ≤ E[f] E[g]` for all nondecreasing `f, g`
such that `f` depends only on the coordinates in `S` and `g` only on those outside `S`. -/
def NegativelyAssociated {n : ℕ} (μ : PMF (Fin n → Bool)) : Prop :=
  ∀ (S : Set (Fin n)) (f g : (Fin n → Bool) → ℝ), Monotone f → Monotone g →
    DependsOn f S → DependsOn g Sᶜ →
      expect μ (fun x => f x * g x) ≤ expect μ f * expect μ g

/-- Pemantle's question, answered affirmatively: every measure in `𝒮` is negatively associated. -/
theorem main : ∀ (n : ℕ) (μ : PMF (Fin n → Bool)), PemantleClass μ → NegativelyAssociated μ := by
  sorry

end OMA.S_pemantle_rank_rescaling_class_negative_association
