import Mathlib

/-!
# Conjugate Bailey Lemma (MO 226216)

Formalizes the answer to MathOverflow 226216: conjugate Bailey pairs admit a dual
conjugate Bailey lemma analogous to Bailey's lemma for Bailey pairs.

We state both:
1. The analytic conjugate Bailey lemma over `ℂ` (`0 < ‖q‖ < 1`) with unconditional `HasSum`
   convergence (`Summable`) of the transformed sequence `conjBaileyGamma` and preservation of
   `IsConjugateBaileyPair`.
2. The general algebraic conjugate Bailey lemma over any field `K` for finitely supported
   (`N`-bounded) conjugate Bailey pairs together with Bailey-transform duality against any
   Bailey pair `(α, β)` transformed by Bailey's lemma `(baileyAlpha, baileyBeta)`.
-/

namespace OMA.S_mo_226216

universe u

/-- Finite `q`-Pochhammer symbol `(a; q)_n = ∏_{i=0}^{n-1} (1 - a * q^i)`. -/
def qPoch {R : Type*} [CommRing R] (q a : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, (1 - a * q ^ i)

/-- Ordinary Bailey pair `(α, β)` relative to `(q, a)`:
`β n = ∑_{r=0}^n α r / ((q; q)_{n - r} * (a * q; q)_{n + r})`. -/
def IsBaileyPair {K : Type*} [Field K] (q a : K) (α β : ℕ → K) : Prop :=
  ∀ n : ℕ,
    β n = ∑ r ∈ Finset.range (n + 1), α r / (qPoch q q (n - r) * qPoch q (a * q) (n + r))

/-- Analytic conjugate Bailey pair `(γ, δ)` relative to `(q, a)` over `ℂ`:
`δ n = ∑_{k=0}^∞ γ (n + k) / ((q; q)_k * (a * q; q)_{2 * n + k})`. -/
def IsConjugateBaileyPair (q a : ℂ) (γ δ : ℕ → ℂ) : Prop :=
  ∀ n : ℕ,
    HasSum (fun k : ℕ => γ (n + k) / (qPoch q q k * qPoch q (a * q) (2 * n + k))) (δ n)

/-- Bounded (finitely supported in `range N`) conjugate Bailey pair `(γ, δ)` over a field `K`. -/
def IsBoundedConjugateBaileyPair {K : Type*} [Field K] (q a : K) (N : ℕ) (γ δ : ℕ → K) : Prop :=
  (∀ r : ℕ, N ≤ r → γ r = 0) ∧
  (∀ n : ℕ,
    δ n = ∑ r ∈ Finset.Ico n N, γ r / (qPoch q q (r - n) * qPoch q (a * q) (r + n)))

/-- Ordinary Bailey lemma transformation on `α`. -/
def baileyAlpha {K : Type*} [Field K] (q a ρ₁ ρ₂ : K) (α : ℕ → K) (n : ℕ) : K :=
  (qPoch q ρ₁ n * qPoch q ρ₂ n * (a * q / (ρ₁ * ρ₂)) ^ n) /
    (qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) * α n

/-- Ordinary Bailey lemma transformation on `β`. -/
def baileyBeta {K : Type*} [Field K] (q a ρ₁ ρ₂ : K) (β : ℕ → K) (n : ℕ) : K :=
  ∑ r ∈ Finset.range (n + 1),
    (qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (n - r) *
      (a * q / (ρ₁ * ρ₂)) ^ r) /
      (qPoch q q (n - r) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) * β r

/-- Analytic conjugate Bailey lemma transformation on `γ` over `ℂ`. -/
noncomputable def conjBaileyGamma (q a ρ₁ ρ₂ : ℂ) (γ : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑' k : ℕ,
    (qPoch q ρ₁ n * qPoch q ρ₂ n * qPoch q (a * q / (ρ₁ * ρ₂)) k *
      (a * q / (ρ₁ * ρ₂)) ^ n) /
      (qPoch q q k * qPoch q (a * q / ρ₁) (n + k) * qPoch q (a * q / ρ₂) (n + k)) * γ (n + k)

/-- Bounded conjugate Bailey lemma transformation on `γ` over any field `K`. -/
def conjBaileyGammaBounded {K : Type*} [Field K] (q a ρ₁ ρ₂ : K) (N : ℕ)
    (γ : ℕ → K) (n : ℕ) : K :=
  ∑ r ∈ Finset.Ico n N,
    (qPoch q ρ₁ n * qPoch q ρ₂ n * qPoch q (a * q / (ρ₁ * ρ₂)) (r - n) *
      (a * q / (ρ₁ * ρ₂)) ^ n) /
      (qPoch q q (r - n) * qPoch q (a * q / ρ₁) r * qPoch q (a * q / ρ₂) r) * γ r

/-- Conjugate Bailey lemma transformation on `δ` (both analytic and bounded). -/
def conjBaileyDelta {K : Type*} [Field K] (q a ρ₁ ρ₂ : K) (δ : ℕ → K) (n : ℕ) : K :=
  (qPoch q ρ₁ n * qPoch q ρ₂ n * (a * q / (ρ₁ * ρ₂)) ^ n) /
    (qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) * δ n

/--
Conjugate Bailey Lemma (affirmative answer to MO 226216):
1. Over `ℂ` for `0 < ‖q‖ < 1` and nonvanishing denominator `q`-Pochhammer symbols, any conjugate
   Bailey pair `(γ, δ)` transforms via `(conjBaileyGamma, conjBaileyDelta)` into a new conjugate
   Bailey pair relative to `(q, a)`, with the series defining `conjBaileyGamma` summable for
   every `n`.
2. Over any field `K`, any `N`-bounded conjugate Bailey pair `(γ, δ)` transforms via
   `(conjBaileyGammaBounded, conjBaileyDelta)` into a new `N`-bounded conjugate Bailey pair, any
   Bailey pair `(α, β)` transforms via `(baileyAlpha, baileyBeta)` into a new Bailey pair, and
   the Bailey-transform duality identities hold on `Finset.range N`.
-/
theorem main :
    (∀ (q a ρ₁ ρ₂ : ℂ) (_hq0 : q ≠ 0) (_hq1 : ‖q‖ < 1) (_hρ₁ : ρ₁ ≠ 0) (_hρ₂ : ρ₂ ≠ 0)
        (_habs : ‖a * q / (ρ₁ * ρ₂)‖ < 1)
        (_haq : ∀ k : ℕ, qPoch q (a * q) k ≠ 0)
        (_hd₁ : ∀ k : ℕ, qPoch q (a * q / ρ₁) k ≠ 0)
        (_hd₂ : ∀ k : ℕ, qPoch q (a * q / ρ₂) k ≠ 0)
        (γ δ : ℕ → ℂ),
        IsConjugateBaileyPair q a γ δ →
          (∀ n : ℕ, Summable (fun k : ℕ =>
            (qPoch q ρ₁ n * qPoch q ρ₂ n * qPoch q (a * q / (ρ₁ * ρ₂)) k *
              (a * q / (ρ₁ * ρ₂)) ^ n) /
              (qPoch q q k * qPoch q (a * q / ρ₁) (n + k) * qPoch q (a * q / ρ₂) (n + k)) *
              γ (n + k))) ∧
          IsConjugateBaileyPair q a
            (conjBaileyGamma q a ρ₁ ρ₂ γ) (conjBaileyDelta q a ρ₁ ρ₂ δ)) ∧
    (∀ {K : Type u} [Field K] (q a ρ₁ ρ₂ : K)
        (_hq0 : q ≠ 0) (_hρ₁ : ρ₁ ≠ 0) (_hρ₂ : ρ₂ ≠ 0)
        (_hqq : ∀ k : ℕ, qPoch q q k ≠ 0)
        (_haq : ∀ k : ℕ, qPoch q (a * q) k ≠ 0)
        (_hd₁ : ∀ k : ℕ, qPoch q (a * q / ρ₁) k ≠ 0)
        (_hd₂ : ∀ k : ℕ, qPoch q (a * q / ρ₂) k ≠ 0)
        (N : ℕ) (α β γ δ : ℕ → K),
        IsBaileyPair q a α β →
        IsBoundedConjugateBaileyPair q a N γ δ →
          IsBoundedConjugateBaileyPair q a N
            (conjBaileyGammaBounded q a ρ₁ ρ₂ N γ) (conjBaileyDelta q a ρ₁ ρ₂ δ) ∧
          IsBaileyPair q a
            (baileyAlpha q a ρ₁ ρ₂ α) (baileyBeta q a ρ₁ ρ₂ β) ∧
          (∑ n ∈ Finset.range N, α n * conjBaileyDelta q a ρ₁ ρ₂ δ n =
              ∑ n ∈ Finset.range N, baileyAlpha q a ρ₁ ρ₂ α n * δ n) ∧
          (∑ n ∈ Finset.range N, baileyAlpha q a ρ₁ ρ₂ α n * δ n =
              ∑ n ∈ Finset.range N, baileyBeta q a ρ₁ ρ₂ β n * γ n) ∧
          (∑ n ∈ Finset.range N, baileyBeta q a ρ₁ ρ₂ β n * γ n =
              ∑ n ∈ Finset.range N, β n * conjBaileyGammaBounded q a ρ₁ ρ₂ N γ n)) := by
  sorry

end OMA.S_mo_226216
