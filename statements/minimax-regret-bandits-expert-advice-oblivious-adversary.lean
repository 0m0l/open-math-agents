import Mathlib

/-!
# Minimax regret lower bound for non-stochastic bandits with expert advice against an oblivious adversary

Source: https://arxiv.org/abs/2511.00257 (Chase, Ito and Mehalel, Section 7)
Problem page: https://lefttosolve.com/p/minimax-regret-bandits-expert-advice-oblivious-adversary
Credit: @nlhoahiep

Before round 1 an oblivious adversary fixes advice `e_t ∈ [K]^N` (`e_t(j)` is the arm recommended by expert `j` in
round `t`) and losses `ℓ_t ∈ {0,1}^K` for `t = 1, …, T`. In round `t` a randomized learner sees `e_t` and its
history `e_1, …, e_(t-1), I_1, ℓ_1(I_1), …, I_(t-1), ℓ_(t-1)(I_(t-1))`, draws an arm `I_t` from a kernel
`π_t(· | h_(t-1), e_t)`, and observes only `ℓ_t(I_t)`. The regret is
`R_T = E[∑_t ℓ_t(I_t)] - min_j ∑_t ℓ_t(e_t(j))`, and `R_T^obl(K, N) = inf_A max_(e, ℓ) R_T`. Question: is there an
absolute constant `c > 0` with `R_T^obl(K, N) ≥ c √(T K ln(N/K))` for all integers `K ≥ 2`, `N ≥ 2K`,
`T ≥ K ln(N/K)`?

Formalisation: rounds are `0, …, T - 1`, arms `Fin K`, experts `Fin N`. A learner is a map `π a h` giving a
probability vector on arms from the list `a` of advice seen so far (current round included) and the list `h` of its
past arms with their observed losses. The probability of the arm sequence `I` is the product of the kernel values
along it, and the expected loss is the sum over all arm sequences. Since there are finitely many instances, the
infimum over learners of the maximum regret is at least `c √(T K ln(N/K))` exactly when every learner has an
instance with at least this regret.
-/

namespace OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary

/-- A learner: a probability vector on arms from the advice seen so far and the past arms with observed losses. -/
def IsLearner {K N : ℕ} (π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ) : Prop :=
  ∀ a h, (∀ k, 0 ≤ π a h k) ∧ ∑ k, π a h k = 1

/-- The loss as a real number. -/
def lossVal (b : Bool) : ℝ := if b then 1 else 0

/-- The probability that the learner plays the arm sequence `I`. -/
noncomputable def prob {K N T : ℕ} (π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ)
    (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool) (I : Fin T → Fin K) : ℝ :=
  ∏ t : Fin T, π (List.ofFn fun s : Fin (t.val + 1) => e s.val)
    (List.ofFn fun s : Fin t.val => (I ⟨s.val, s.isLt.trans t.isLt⟩, ℓ s.val (I ⟨s.val, s.isLt.trans t.isLt⟩))) (I t)

/-- The regret `E[∑_t ℓ_t(I_t)] - min_j ∑_t ℓ_t(e_t(j))`. -/
noncomputable def regret (K N T : ℕ) (π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ)
    (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool) : ℝ :=
  (∑ I : Fin T → Fin K, prob π e ℓ I * ∑ t : Fin T, lossVal (ℓ t.val (I t))) -
    ⨅ j : Fin N, ∑ t : Fin T, lossVal (ℓ t.val (e t.val j))

/-- The oblivious minimax regret is `Ω(√(T K ln(N/K)))`. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ K N T : ℕ, 2 ≤ K → 2 * K ≤ N →
    (K : ℝ) * Real.log ((N : ℝ) / K) ≤ T →
    ∀ π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ, IsLearner π →
      ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool),
        c * Real.sqrt (T * K * Real.log ((N : ℝ) / K)) ≤ regret K N T π e ℓ := by
  sorry

end OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary
