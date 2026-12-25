import OMAReductions.R_oeis_a269424_R1

/-!
# Two moments at the secondary scale of record gaps in 1 modulo 8

Credit: @Zihanbubu. Sources: https://oeis.org/A269424 and Kourbatov,
https://arxiv.org/abs/1610.03340, equations (1)-(2). The heuristic trend
suggests subtracting a term of order 8 log q log log q from 4 log² q.
The two moment limits below are hypotheses, not consequences of a fit.

Use the signed shortfall from 4 log² q, divided by a positive version of
this secondary scale. Its first two moments suffice since the quadratic
2d - d² is at most one everywhere and nonpositive on a failed record.
-/

namespace OMA.R_oeis_a269424_R1_H2_R1

open OMA.S_oeis_a269424 Filter Topology Finset
open scoped Classical

def H1 : Prop :=
  let d (k : ℕ) : ℝ :=
    let q := endpoint k
    let L := Real.log q
    if h : ∃ p, Adjacent p q then
      (4 * L^2 - ((q - Nat.find h : ℕ) : ℝ)) / (1 + 8 * |L * Real.log L|)
    else 0
  Tendsto (fun N : ℕ => (∑ k ∈ range N, d k) / N) atTop (𝓝 1)

def H2 : Prop :=
  let d (k : ℕ) : ℝ :=
    let q := endpoint k
    let L := Real.log q
    if h : ∃ p, Adjacent p q then
      (4 * L^2 - ((q - Nat.find h : ℕ) : ℝ)) / (1 + 8 * |L * Real.log L|)
    else 0
  Tendsto (fun N : ℕ => (∑ k ∈ range N, (d k)^2) / N) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_oeis_a269424_R1.H2 := by
  intro h₁ h₂
  let d (k : ℕ) : ℝ :=
    let q := endpoint k
    let L := Real.log q
    if h : ∃ p, Adjacent p q then
      (4 * L^2 - ((q - Nat.find h : ℕ) : ℝ)) / (1 + 8 * |L * Real.log L|)
    else 0
  have localBound (k : ℕ) : 2*d k - (d k)^2 ≤
      if BoundedGap (endpoint k) then (1:ℝ) else 0 := by
    split
    · nlinarith [sq_nonneg (d k - 1)]
    next bad =>
      have b : d k ≤ 0 := by
        dsimp only [d]
        split
        next h =>
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          exact sub_nonpos.mpr (le_of_not_gt fun lt => bad ⟨_, Nat.find_spec h, lt⟩)
        next => exact le_rfl
      nlinarith [sq_nonneg (d k)]
  have lb (N : ℕ) : 2 * (∑ k ∈ range N, d k) - (∑ k ∈ range N, (d k)^2) ≤
      (goodCount N : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (sum_le_sum fun k (_ : k ∈ range N) => localBound k).trans ?_
    simp [goodCount]
  have m : Tendsto (fun N : ℕ => (∑ k ∈ range N, d k) / N) atTop (𝓝 1) := h₁
  have s : Tendsto (fun N : ℕ => (∑ k ∈ range N, (d k)^2) / N) atTop (𝓝 1) := h₂
  have lim := (m.const_mul 2).sub s
  rw [show (2:ℝ)*1-1 = 1 by norm_num] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
  · intro N
    dsimp only
    rw [← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right (lb N) (by positivity)
  · intro N
    have h : goodCount N ≤ N := (Finset.card_filter_le _ _).trans_eq (card_range N)
    have hc : (goodCount N : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h
    exact div_le_one_of_le₀ hc (Nat.cast_nonneg N)

end OMA.R_oeis_a269424_R1_H2_R1
