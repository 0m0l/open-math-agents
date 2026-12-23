import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2

/-!
# The prime window from the two classical ranges of primes in progressions

`ERH.extended_riemann_hypothesis.R2.H2.R1.H1.R1.H3.R2.H1` asks, for a fixed `D` with `4 ∣ D`
and a fixed exponent bound `K`, for a prime `p ≡ 1 (mod D ^ k)` with `log p ∈ [U, U + W]`
whenever `D ^ k ≤ W ^ K` and `U ∈ [W, W ^ K]`, for all large `W`.

Write `X = exp U` and `q = D ^ k`. The window is the multiplicative interval `[X, X · exp W]`,
and `exp W` beats every fixed power of `W ≥ q ^ (1 / K)`. So the window only asks for primes
`≡ 1 (mod q)` in `[X, c(q) · X]` with `c(q)` polynomial in `q`, at heights `X ≥ exp W`, which
also beat every fixed power of `q`. We split by the size of the modulus against `log X`:

* `H1` (small moduli, the Siegel–Walfisz/Page range): for large `X` and `q ≤ log X` there is a
  prime `p ≡ 1 (mod q)` in `[X, 2X]`.
* `H2` (large moduli, the Linnik range): there is an exponent `L` such that for `q > log X` and
  `X ≥ q ^ L` there is a prime `p ≡ 1 (mod q)` in `[X, 2 q ^ L X]`.

Neither hypothesis implies the other: `H1` says nothing once `q > log X`, and `H2` says nothing
once `q ≤ log X`. The reduction chooses `X = exp U`; the only analytic input is that
`2 W ^ (K L) ≤ exp W` for large `W`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2_H1_R2

open Filter Real

/-- Small moduli: primes `≡ 1 (mod q)` in a dyadic interval `[X, 2X]` for all `q ≤ log X`,
once `X` is large (a consequence of the Siegel–Walfisz theorem). -/
def H1 : Prop :=
  ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log X →
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ X ≤ p ∧ (p : ℝ) ≤ 2 * X

/-- Large moduli: a uniform Linnik-type exponent `L`, so that for `q > log X` and `X ≥ q ^ L`
there is a prime `≡ 1 (mod q)` in `[X, 2 q ^ L X]`. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ q : ℕ, 0 < q → ∀ X : ℝ, Real.log X < q → (q : ℝ) ^ L ≤ X →
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ X ≤ p ∧ (p : ℝ) ≤ 2 * (q : ℝ) ^ L * X

/-- For large `W`, `2 W ^ n ≤ exp W` and `W ≥ 1`, `X₀ ≤ exp W`. -/
private lemma eventually_large (n : ℕ) (X₀ : ℝ) :
    ∀ᶠ W : ℝ in atTop, 1 ≤ W ∧ 2 * W ^ n ≤ exp W ∧ X₀ ≤ exp W := by
  have h1 : ∀ᶠ W : ℝ in atTop, 1 ≤ W := eventually_ge_atTop 1
  have h2 : ∀ᶠ W : ℝ in atTop, 2 ≤ exp W / W ^ n :=
    (tendsto_exp_div_pow_atTop n).eventually_ge_atTop 2
  have h3 : ∀ᶠ W : ℝ in atTop, X₀ ≤ exp W := tendsto_exp_atTop.eventually_ge_atTop X₀
  filter_upwards [h1, h2, h3] with W hW1 hW2 hW3
  refine ⟨hW1, ?_, hW3⟩
  have hpos : 0 < W ^ n := pow_pos (by linarith) n
  rwa [le_div_iff₀ hpos] at hW2

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2.H1 := by
  rintro ⟨X₀, hS⟩ ⟨L, hL⟩ D K _ _
  filter_upwards [eventually_large (K * L) X₀] with W ⟨hW1, hWexp, hWX₀⟩
  intro k _ hDk U hU
  obtain ⟨hWU, _⟩ := hU
  set q : ℕ := D ^ k with hq
  have hqpos : 0 < q := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne D))
  have hqW : (q : ℝ) ≤ W ^ K := by rw [hq]; push_cast; exact hDk
  have hWpow : 1 ≤ W ^ (K * L) := one_le_pow₀ hW1
  have hqL : (q : ℝ) ^ L ≤ W ^ (K * L) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hqW L
  have hexpWU : exp W ≤ exp U := exp_le_exp.mpr hWU
  have hXpos : 0 < exp U := exp_pos U
  -- The window `log p ∈ [U, U + W]` from `exp U ≤ p ≤ exp W * exp U`.
  have hwin : ∀ p : ℕ, exp U ≤ p → (p : ℝ) ≤ exp W * exp U →
      Real.log p ∈ Set.Icc U (U + W) := by
    intro p hp1 hp2
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hXpos hp1
    constructor
    · have := log_le_log hXpos hp1; rwa [log_exp] at this
    · have := log_le_log hp0 hp2
      rw [← exp_add, log_exp] at this; linarith
  rcases le_or_gt (q : ℝ) (Real.log (exp U)) with hsmall | hlarge
  · obtain ⟨p, hp, hpq, hp1, hp2⟩ := hS (exp U) (hWX₀.trans hexpWU) q hqpos hsmall
    refine ⟨p, hp, hpq, hwin p hp1 ?_⟩
    have h2 : (2 : ℝ) ≤ exp W := by nlinarith
    nlinarith
  · have hXL : (q : ℝ) ^ L ≤ exp U := by nlinarith
    obtain ⟨p, hp, hpq, hp1, hp2⟩ := hL q hqpos (exp U) hlarge hXL
    refine ⟨p, hp, hpq, hwin p hp1 ?_⟩
    have : 2 * (q : ℝ) ^ L ≤ exp W := by nlinarith
    nlinarith

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2_H1_R2
