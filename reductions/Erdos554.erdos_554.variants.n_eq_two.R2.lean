import FormalConjectures.ErdosProblems.«554»

/-!
# Erdős 554 (`C₅` vs `K₃`, `n = 2`): the exact missing triangle strength

For `n = 2` the target `R_k(C₅)/R_k(K₃) → 0` is out of reach of the published bounds for one
concrete reason: the cycle-five upper estimate used here is `R_k(C₅) ≤ 6^k k^{k/2} + 1`
(Axenovich–Cames van Batenburg–Janzer–Michel–Rundström, arXiv:2510.17981, Theorem 1.1 at `ℓ = 2`),
a per-colour base of `6·√k`.  (This is not the sharpest estimate in the literature — Li (2009) and
Huang–Yang–Chen (2026) give sharper cycle-five upper bounds — it is simply the published bound
that this step uses, and any sharper bound only weakens `H1`.)  On the other side, the triangle
lower estimate recorded in this repository is
`R_k(K₃) ≥ (k^{1/3}/(6e³⁸ log k))^k` (Erdős 183, `R_k(3) = k^{Θ(k)}`), a per-colour base of
`k^{1/3}`.  The two bases have quotient `36 e³⁸ k^{1/6} log k → ∞`, so those bounds cannot
separate the ratio.  The existing general reduction `OMAReductions.R_Erdos554_erdos_554_R1`
covers the short cycles `n ≥ 4` through its hypothesis `H2`; the contrast of this file is
therefore with `R1.H2` and NOT with `R1.H1` (which is the general short-cycle comparison).

This file isolates the required strength: it is enough that the triangle base beat `6·√k` by any
*positive improvement of the exponent*, i.e.

* `H1` = the published cycle-five upper estimate (additive `+ 1` absorbed into the base `6 ↦ 7`);
* `H2` = `R_k(K₃) ≥ (c · k^{1/2+δ}/log k)^k` eventually, for some `c > 0` and `δ > 0`.

`H2` is weaker than a factorial bound (`c·k!` has base `k/e`, which is far larger) and weaker than
`R_k(K₃) ≥ (c k^{1/2+δ})^k`; it interpolates between the proven exponent `1/3` and the trivial
upper end `1` (`R_k(K₃) ≤ (e-1/6)k!+1`), so it is the minimal shape the current literature leaves
open for this step.  The implication itself is elementary: the quotient of the two bases is
`6·log k/(c·k^δ)`, which tends to `0`, so the `k`-th powers also tend to `0`.

The strategy of isolating this triangle strength is pre-existing and is credited here: it is the
plan recorded in Wrosoly's 2026-11-30 `PLAN` note and the discussion in flound1129's August 2026
report, §5.  This file contributes only the exact statement and the elementary squeeze, not the
strategy.

-/

open Filter
open scoped Topology

namespace OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2

/-- The published cycle-five upper estimate (`6^k k^{k/2} + 1`, with the additive `1` absorbed
into the exponential base). -/
def H1 : Prop := ∀ᶠ k : ℕ in atTop,
  (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.cycleGraph 5) : ℝ) ≤
    (7 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) * (1 / 2))

/-- Any triangle lower estimate whose per-colour base beats `6·√k` by a power of `k`. -/
def H2 : Prop := ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
  (c * Real.sqrt (k : ℝ) * (k : ℝ) ^ δ / Real.log k) ^ k ≤
    (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.completeGraph (Fin 3)) : ℝ)

/-- `H1 → H2 →` the target. -/
theorem main : H1 → H2 →
    type_of% @Erdos554.erdos_554.variants.n_eq_two := by
  intro h1 h2
  obtain ⟨c, hc, δ, hδ, hlow⟩ := h2
  set u : ℕ → ℝ := fun k => 7 * Real.sqrt (k : ℝ) with hu
  set v : ℕ → ℝ := fun k => c * Real.sqrt (k : ℝ) * (k : ℝ) ^ δ / Real.log k with hv
  -- the ratio of the two bases tends to zero: `u/v = (7/c) * log k / k^δ`
  have hbase : Tendsto (fun k : ℕ => u k / v k) atTop (𝓝 0) := by
    have hlog : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ) ^ δ) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun k : ℕ => (7 / c) * (Real.log (k : ℝ) / (k : ℝ) ^ δ)) atTop (𝓝 0) := by
      simpa using hlog.const_mul (7 / c)
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with k hk
    have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hs : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hlog0 : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hkR)
    have hd : (k : ℝ) ^ δ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by linarith) δ)
    show (7 / c) * (Real.log (k : ℝ) / (k : ℝ) ^ δ) =
      (7 * Real.sqrt (k : ℝ)) / (c * Real.sqrt (k : ℝ) * (k : ℝ) ^ δ / Real.log (k : ℝ))
    field_simp
    -- (closed by field_simp)
  -- `u k ^ k` is exactly the upper estimate
  have hsq : ∀ᶠ k : ℕ in atTop,
      u k ^ k = (7 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) * (1 / 2)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkR : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hu' : u k = 7 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      simp [hu, Real.sqrt_eq_rpow]
    rw [hu', mul_pow, ← Real.rpow_mul_natCast hkR]
    congr 1
    rw [mul_comm]
  have hhalf : ∀ᶠ k : ℕ in atTop, u k / v k ≤ (1 / 2 : ℝ) :=
    hbase.eventually (eventually_le_nhds (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun k => ?_) (g := fun k : ℕ => ((1 : ℝ) / 2) ^ k)
    ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · positivity
  · filter_upwards [h1, hlow, hsq, hhalf, eventually_gt_atTop 1] with k hU hL hsqk hq hk
    have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkpow : 0 < Real.sqrt (k : ℝ) * (k : ℝ) ^ δ := by
      have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hd : 0 < (k : ℝ) ^ δ := Real.rpow_pos_of_pos (by linarith) _
      positivity
    have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos hkR
    have hvpos : 0 < v k := by
      have : 0 < c * Real.sqrt (k : ℝ) * (k : ℝ) ^ δ / Real.log (k : ℝ) := by positivity
      simpa [hv] using this
    have hvk : 0 < v k ^ k := pow_pos hvpos k
    have hfnn : (0 : ℝ) ≤ (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.cycleGraph 5) : ℝ) :=
      Nat.cast_nonneg _
    have hU' : (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.cycleGraph 5) : ℝ) ≤ u k ^ k := by
      rw [hsqk]; exact hU
    calc (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.cycleGraph 5) : ℝ) /
          (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.completeGraph (Fin 3)) : ℝ)
        ≤ (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.cycleGraph 5) : ℝ) / v k ^ k :=
          div_le_div_of_nonneg_left hfnn hvk hL
      _ ≤ u k ^ k / v k ^ k := div_le_div_of_nonneg_right hU' hvk.le
      _ = (u k / v k) ^ k := (div_pow _ _ _).symm
      _ ≤ ((1 : ℝ) / 2) ^ k := by
          apply pow_le_pow_left₀ _ hq
          exact div_nonneg (by positivity) hvpos.le

end OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2
