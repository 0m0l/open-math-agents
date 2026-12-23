import OMAReductions.R_riemannZeta_simple_prop_lt_R1_H1_R1

-- Reduction riemannZeta.simple_prop_lt.R1.H1.R1.H1.R1 of step riemannZeta.simple_prop_lt.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Closed-Form `sinc` Kernel Evaluation & Compact-Triangle Reduction for `riemannZeta.simple_prop_lt.R1.H1.R1.H1`

Reduces `OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1.H1` (the global non-negative two-variable
integral inequality `1345 / 1000000 ≤ (x + y) / 3000 + w x + w y + 2 * w (x + y)`) by eliminating
all interval integrals and cutting the quadrant `x, y ≥ 0` down to a single bounded symmetric
triangle:

* `H1`: **Closed-Form `sinc` Evaluation & Small-Gap Lower Bound** —
  1. Product-to-sum and the Fundamental Theorem of Calculus evaluate `K x / K 0` identically to
     `(Real.sinc (π * x - 1 / √2) + Real.sinc (π * x + 1 / √2)) / (2 * Real.sinc (1 / √2))`.
  2. For every `0 ≤ x ≤ 1 / 3`, pointwise comparison `cos (2 * π * x * t) ≥ cos (π / 3) = 1 / 2`
     on `[-1 / 2, 1 / 2]` proves `1 / 4 ≤ (K x / K 0) ^ 2`.
* `H2`: **Integral-Free Compact-Triangle `sinc` Core (`1 / 3 < x ≤ y`, `x + y < 4035 / 1000`)** —
  discharges `x + y ≥ 4035 / 1000` (from `(x + y) / 3000 ≥ 1345 / 1000000` and non-negativity of
  squares), discharges `x ≤ 1 / 3` and `y ≤ 1 / 3` (via `H1`), and uses `(x, y)` symmetry to
  restrict to the compact triangle `1 / 3 < x ≤ y`, `x + y < 4035 / 1000`.
-/

namespace OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1

/-- Exact `sinc` closed form of the normalized cosine kernel `K x / K 0` together with the
uniform lower bound `1 / 4 ≤ (K x / K 0) ^ 2` on `[0, 1 / 3]`. -/
def H1 : Prop :=
  let K (x : ℝ) := ∫ t in (-(1 : ℝ) / 2)..(1 / 2),
    Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)
  (∀ x : ℝ, K x / K 0 =
    (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))) ∧
  (∀ x : ℝ, 0 ≤ x → x ≤ 1 / 3 → (1 / 4 : ℝ) ≤ (K x / K 0) ^ 2)

/-- Integral-free closed-form `sinc` inequality restricted to the compact symmetric triangle
`1 / 3 < x ≤ y`, `x + y < 4035 / 1000`. -/
def H2 : Prop :=
  let g (x : ℝ) :=
    (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))
  ∀ x y : ℝ, 1 / 3 < x → x ≤ y → x + y < 4035 / 1000 →
    (1345 / 1000000 : ℝ) ≤ (x + y) / 3000 + g x ^ 2 + g y ^ 2 + 2 * g (x + y) ^ 2

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1.H1 := by
  intro h1 h2 x y hx hy
  dsimp only at h1 ⊢
  obtain ⟨hsinc, hsmall⟩ := h1
  set K : ℝ → ℝ := fun z => ∫ t in (-(1 : ℝ) / 2)..(1 / 2),
    Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * z * t)
  change (1345 / 1000000 : ℝ) ≤
    (x + y) / 3000 + (K x / K 0) ^ 2 + (K y / K 0) ^ 2 + 2 * (K (x + y) / K 0) ^ 2
  by_cases hsum : (4035 / 1000 : ℝ) ≤ x + y
  · have hsq1 : 0 ≤ (K x / K 0) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (K y / K 0) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (K (x + y) / K 0) ^ 2 := sq_nonneg _
    linarith
  · by_cases hx13 : x ≤ 1 / 3
    · have hwx : (1 / 4 : ℝ) ≤ (K x / K 0) ^ 2 := hsmall x hx hx13
      have hsq2 : 0 ≤ (K y / K 0) ^ 2 := sq_nonneg _
      have hsq3 : 0 ≤ (K (x + y) / K 0) ^ 2 := sq_nonneg _
      linarith
    · by_cases hy13 : y ≤ 1 / 3
      · have hwy : (1 / 4 : ℝ) ≤ (K y / K 0) ^ 2 := hsmall y hy hy13
        have hsq1 : 0 ≤ (K x / K 0) ^ 2 := sq_nonneg _
        have hsq3 : 0 ≤ (K (x + y) / K 0) ^ 2 := sq_nonneg _
        linarith
      · have hsum' : x + y < 4035 / 1000 := lt_of_not_ge hsum
        have hx' : 1 / 3 < x := lt_of_not_ge hx13
        have hy' : 1 / 3 < y := lt_of_not_ge hy13
        rw [hsinc x, hsinc y, hsinc (x + y)]
        rcases le_total x y with hxy | hyx
        · exact h2 x y hx' hxy hsum'
        · have htri := h2 y x hy' hyx (by linarith)
          dsimp only at htri
          rw [add_comm y x] at htri
          linarith

end OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1
