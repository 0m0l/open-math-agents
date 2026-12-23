import OMAReductions.R_OeisA120424_conjecture1_R2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

-- Reduction OeisA120424.conjecture1.R2.H2.R1 of step OeisA120424.conjecture1.R2.H2
-- Credit: @joce

/-! Geometric tail frequencies and uniform control of large gap excesses imply the required mean. -/

open Filter Finset
open scoped Topology BigOperators

namespace OMA.R_OeisA120424_conjecture1_R2_H2_R1

open OeisA120424 (a f)

private theorem layer_sum (z R : ℕ) :
    (min z R : ℝ) = ∑ r ∈ range R, if r < z then (1 : ℝ) else 0 := by
  rw [← sum_filter]
  have he : (range R).filter (fun r => r < z) = range (min z R) := by
    ext r
    simp [and_comm]
  simp [he]

private theorem geometric_half_sum (R : ℕ) :
    (∑ r ∈ range R, (1 / 2 : ℝ) ^ r) = 2 - 2 * (1 / 2 : ℝ) ^ R := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

private theorem mean_of_geometric_tail_frequencies (z : ℕ → ℕ)
    (hfreq : ∀ r : ℕ, Tendsto
      (fun n : ℕ => (∑ k ∈ range n, if r < z k then (1 : ℝ) else 0) / n)
      atTop (𝓝 ((1 / 2 : ℝ) ^ r)))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ range n, ((z k - R : ℕ) : ℝ)) / n ≤ ε) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, (z k : ℝ)) / n) atTop (𝓝 2) := by
  let truncated (R n : ℕ) : ℝ := (∑ k ∈ range n, (min (z k) R : ℝ)) / n
  let tail (R n : ℕ) : ℝ := (∑ k ∈ range n, ((z k - R : ℕ) : ℝ)) / n
  have htrunc (R : ℕ) : Tendsto (truncated R) atTop (𝓝 (2 - 2 * (1 / 2 : ℝ) ^ R)) := by
    rw [← geometric_half_sum]
    have he : truncated R = fun n =>
        ∑ r ∈ range R, (∑ k ∈ range n, if r < z k then (1 : ℝ) else 0) / n := by
      funext n
      unfold truncated
      simp_rw [layer_sum, ← sum_div]
      rw [sum_comm]
    rw [he]
    exact tendsto_finsetSum _ (fun i _ => hfreq i)
  have hsplit (R n : ℕ) : truncated R n + tail R n = (∑ k ∈ range n, (z k : ℝ)) / n := by
    unfold truncated tail
    rw [← add_div, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro k _
    exact_mod_cast (by omega : min (z k) R + (z k - R) = z k)
  have hpos (R n : ℕ) : 0 ≤ tail R n := by
    unfold tail
    positivity
  have hanti {R S : ℕ} (hRS : R ≤ S) (n : ℕ) : tail S n ≤ tail R n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun k _ => by exact_mod_cast Nat.sub_le_sub_left hRS (z k)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R₀, hcut⟩ := htail (ε / 3) (by linarith)
  have hpow : Tendsto (fun R : ℕ => (1 / 2 : ℝ) ^ R) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ R : ℕ in atTop, (1 / 2 : ℝ) ^ R < ε / 6 :=
    hpow.eventually_lt_const (by linarith)
  obtain ⟨R, hR, hR₀⟩ := (hsmall.and (eventually_ge_atTop R₀)).exists
  have hcap : ∀ᶠ n : ℕ in atTop, |truncated R n - (2 - 2 * (1 / 2 : ℝ) ^ R)| < ε / 3 :=
    (Metric.tendsto_nhds.mp (htrunc R) (ε/3) (by linarith)).mono fun n hn => by
      simpa only [Real.dist_eq] using hn
  filter_upwards [hcap, hcut] with n hcn htn
  rw [Real.dist_eq, ← hsplit R n]
  have htail₁ := (hanti hR₀ n).trans htn
  have hc := abs_lt.mp hcn
  exact abs_lt.mpr ⟨by linarith [hc.1, hc.2, hpos R n],
    by linarith [hc.1, hc.2, (show 0 ≤ (1 / 2 : ℝ) ^ R by positivity)]⟩

/-- Among the long gaps, the frequency of excess strictly above r tends to 2⁻ʳ. -/
def H1 : Prop :=
  let position := Nat.nth (fun n => f (a n) % 2 = 0)
  let long := fun j => 4 ≤ position (j + 1) - position j
  let cost := fun k => position (Nat.nth long k + 1) - position (Nat.nth long k) - 3
  (Set.ofPred long).Infinite ∧
    ∀ r : ℕ, Tendsto
      (fun n : ℕ => (∑ k ∈ range n, if r < cost k then (1 : ℝ) else 0) / n)
      atTop (𝓝 ((1 / 2 : ℝ) ^ r))

/-- The contribution of excess above a truncation level can be made arbitrarily small. -/
def H2 : Prop :=
  let position := Nat.nth (fun n => f (a n) % 2 = 0)
  let long := fun j => 4 ≤ position (j + 1) - position j
  let cost := fun k => position (Nat.nth long k + 1) - position (Nat.nth long k) - 3
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ᶠ n : ℕ in atTop,
    (∑ k ∈ range n, ((cost k - R : ℕ) : ℝ)) / n ≤ ε

theorem main : H1 → H2 → OMA.R_OeisA120424_conjecture1_R2.H2 := by
  intro hfreq htail
  let position := Nat.nth (fun n => f (a n) % 2 = 0)
  let long := fun j => 4 ≤ position (j + 1) - position j
  let cost := fun k => position (Nat.nth long k + 1) - position (Nat.nth long k) - 3
  obtain ⟨hinf, hfreq⟩ := hfreq
  have hlong : (Set.ofPred long).Infinite := hinf
  have hmean := mean_of_geometric_tail_frequencies cost hfreq htail
  have hcast (k : ℕ) :
      (cost k : ℝ) = (position (Nat.nth long k + 1) : ℝ) - position (Nat.nth long k) - 3 := by
    have hg := Nat.nth_mem_of_infinite hlong k
    change 4 ≤ position (Nat.nth long k + 1) - position (Nat.nth long k) at hg
    dsimp only [cost]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  unfold OMA.R_OeisA120424_conjecture1_R2.H2
  simpa only [hcast] using hmean

end OMA.R_OeisA120424_conjecture1_R2_H2_R1