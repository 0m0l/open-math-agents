import OMAStatements.S_arxiv_2405_10888

-- Reduction arxiv-2405.10888.R1 of The fourth moment of the Hurwitz zeta function
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 for arxiv-2405.10888 (even moments of the Hurwitz zeta function)

The target is the conjecture of Heap and Sahay: for an irrational shift `α` in `(0, 1]` that is
either algebraic (with the moment order at most its degree) or transcendental of irrationality
exponent at most two, the normalized `2k`-th moment of `ζ(α, 1/2 + it)` over `[T, 2T]` tends to
`k!`. The target splits along the moment order `k` and the class of the shift.

* H1: the low moments `k = 1` and `k = 2`, for both classes of shifts. For these two orders the
  paper proves the order of magnitude of the moments; the exact constant `k!` is part of the
  conjecture for every `k ≥ 1`.
* H2: the higher moments `k ≥ 3` for algebraic shifts, with `k` at most the degree.
* H3: the higher moments `k ≥ 3` for transcendental shifts of irrationality exponent at most two.

The case `k = 0` needs no hypothesis: the integrand is the constant `1`, so the normalized
moment is identically `1 = 0!`, and `main` proves that case itself before dispatching the
others. The two private definitions of the statement (the moment and the exponent condition)
are written out in the hypotheses.
-/

namespace OMA.R_arxiv_2405_10888_R1

open OMA.S_arxiv_2405_10888 Filter MeasureTheory
open scoped Topology

/-- Low moments: for `k = 1` or `k = 2` and a shift of either class the normalized moment
tends to `k!`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ α : ℝ, 0 < α → α ≤ 1 → Irrational α →
    ((IsAlgebraic ℚ α ∧ k ≤ (minpoly ℚ α).natDegree) ∨
      (¬ IsAlgebraic ℚ α ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / q|)) →
    Tendsto (fun T : ℝ =>
      (∫ t in T..(2 * T),
        ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * k)) /
        (T * (Real.log T) ^ k)) atTop (𝓝 (k.factorial : ℝ))

/-- Higher moments, algebraic shift: for `k ≥ 3` at most the degree of the algebraic shift the
normalized moment tends to `k!`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ α : ℝ, 0 < α → α ≤ 1 → Irrational α → IsAlgebraic ℚ α →
    k ≤ (minpoly ℚ α).natDegree →
    Tendsto (fun T : ℝ =>
      (∫ t in T..(2 * T),
        ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * k)) /
        (T * (Real.log T) ^ k)) atTop (𝓝 (k.factorial : ℝ))

/-- Higher moments, transcendental shift of irrationality exponent at most two: for `k ≥ 3` the
normalized moment tends to `k!`. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ α : ℝ, 0 < α → α ≤ 1 → Irrational α → ¬ IsAlgebraic ℚ α →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / q|) →
    Tendsto (fun T : ℝ =>
      (∫ t in T..(2 * T),
        ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * k)) /
        (T * (Real.log T) ^ k)) atTop (𝓝 (k.factorial : ℝ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2405_10888.main := by
  intro h1 h2 h3 k α hα₀ hα₁ hirr hall
  rcases Nat.lt_or_ge k 1 with hk0 | hk1
  · -- the zeroth moment: the integrand is `1`
    have hk00 : k = 0 := by omega
    subst hk00
    show Tendsto (fun T : ℝ =>
      (∫ t in T..(2 * T),
        ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * 0)) /
        (T * (Real.log T) ^ 0)) atTop (𝓝 ((Nat.factorial 0 : ℕ) : ℝ))
    have hint : ∀ T : ℝ,
        (∫ t in T..(2 * T),
          ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * 0)) =
          2 * T - T := by
      intro T
      simp [intervalIntegral.integral_const]
    simp only [hint]
    have heq : (fun T : ℝ => (2 * T - T) / (T * Real.log T ^ 0)) =ᶠ[atTop] fun _ : ℝ => (1 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
      have hT0 : T ≠ 0 := by positivity
      rw [show Real.log T ^ 0 = (1 : ℝ) from pow_zero _]
      field_simp
      ring
    rw [Nat.factorial_zero]
    norm_num at heq ⊢
    exact (tendsto_congr' heq).mpr tendsto_const_nhds
  · rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · exact h1 k hk1 (by omega) α hα₀ hα₁ hirr hall
    · rcases hall with ⟨halg, hk⟩ | ⟨htr, hexp⟩
      · exact h2 k hk3 α hα₀ hα₁ hirr halg hk
      · exact h3 k hk3 α hα₀ hα₁ hirr htr hexp

end OMA.R_arxiv_2405_10888_R1
