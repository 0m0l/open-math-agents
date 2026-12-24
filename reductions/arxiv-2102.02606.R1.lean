import OMAStatements.S_arxiv_2102_02606
import Mathlib

/-!
For the upper bound split control of the environment into long intervals
with negative drift and the total moment of a family of short traps.
A useful family takes unions of four disjoint intervals within a window
of order log squared. A rightward swap costs at most two disjoint rises
of the potential, so a four-interval bound lets us cut a window in two
and pay half the exponent on each side when both sides have buffers.
The lower bound input is the logarithmic consequence of Lacoin and Yang,
Theorem 2.5 in the published version (arXiv 2102.02606).
-/

namespace OMA.R_arxiv_2102_02606_R1
open OMA.S_arxiv_2102_02606 Filter MeasureTheory
open scoped ENNReal Topology

private theorem combine {X : Type} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (P Q : X → Prop) (f : X → ℝ) (a e : ℝ)
    (h : ∀ x, ¬ P x → ¬ Q x → f x < a + e) :
    1 - ((ν {x | P x} + ν {x | Q x}) + ν {x | f x ≤ a - e}) ≤
      ν {x | |f x - a| < e} := by
  let G := {x | |f x - a| < e}
  apply tsub_le_iff_right.mpr
  rw [← measure_univ (μ := ν)]
  refine (measure_univ_le_add_compl G).trans (add_le_add le_rfl ?_)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  intro x hx
  by_cases hp : P x
  · exact Or.inl (Or.inl hp)
  by_cases hq : Q x
  · exact Or.inl (Or.inr hq)
  right
  change f x ≤ a - e
  have hh := h x hp hq
  by_contra! hlow
  change ¬ |f x - a| < e at hx
  apply hx
  rw [abs_lt]
  constructor <;> linarith

/-- Aggregated trap test, with no independence assumption across the sets. -/
def H1 : Prop := ∀ (μ : Measure ℝ) (α q : ℝ),
    IsProbabilityMeasure μ → 0 < α →
    (∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) →
    (∫ p, Real.log (rateRatio p) ∂μ) < 0 →
    0 < q → (∫ p, Real.rpow (rateRatio p) q ∂μ) = 1 →
    ∀ δ : ℝ, 0 < δ → ∀ (m : ℕ → ℕ) (S : ∀ N, Fin (m N) → Finset (Fin N)),
    Tendsto (fun N : ℕ => (Measure.pi (fun _ : Fin N => μ))
      {ω | ((m N : ℝ) * (N:ℝ) ^ δ <
        ∑ j : Fin (m N), ∏ i ∈ S N j, Real.rpow (rateRatio (ω i)) q)}) atTop (𝓝 0)

/-- Downhill bias on every sufficiently long spatial interval. -/
def H2 : Prop := ∀ (μ : Measure ℝ) (α q : ℝ),
    IsProbabilityMeasure μ → 0 < α →
    (∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) →
    (∫ p, Real.log (rateRatio p) ∂μ) < 0 →
    0 < q → (∫ p, Real.rpow (rateRatio p) q ∂μ) = 1 →
    ∀ A : ℝ, 0 < A →
    Tendsto (fun N : ℕ => (Measure.pi (fun _ : Fin N => μ))
      {ω | ¬ ((∀ i, ω i ∈ Set.Icc α (1-α)) ∧
        ∀ x y : Fin N, Real.log N ^ 2 ≤ ((y.val - x.val : ℕ) : ℝ) →
          (N:ℝ) ^ A * ∏ i ∈ Finset.Ico x y, Real.rpow (rateRatio (ω i)) (q/2) ≤ 1)}) atTop (𝓝 0)

/-- The three lower obstructions, measured on the logarithmic scale. -/
def H3 : Prop := ∀ (μ : Measure ℝ) (α q : ℝ),
    IsProbabilityMeasure μ → 0 < α →
    (∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) →
    (∫ p, Real.log (rateRatio p) ∂μ) < 0 →
    0 < q → (∫ p, Real.rpow (rateRatio p) q ∂μ) = 1 →
    ∀ (k : ℕ → ℕ) (β : ℝ), (∀ᶠ N in atTop, 1 ≤ k N ∧ 2 * k N ≤ N) →
    Tendsto (fun N : ℕ => Real.log (k N) / Real.log N) atTop (𝓝 β) →
    ∀ ε : ℝ, 0 < ε →
    Tendsto (fun N : ℕ => (Measure.pi (fun _ : Fin N => μ))
      {ω | Real.log (mixingTime (k N) ω) / Real.log N ≤
        max 1 (max (1 / q) (β + 1 / (2 * q))) - ε}) atTop (𝓝 0)

/-- Deterministic upper bound from drift and a normalized sum of products.
The index sets are chosen before the environment, e.g. short unions of intervals. -/
def H4 : Prop := ∀ (α q : ℝ), 0 < α → 0 < q →
    ∀ (k : ℕ → ℕ) (β : ℝ), (∀ᶠ N in atTop, 1 ≤ k N ∧ 2 * k N ≤ N) →
    Tendsto (fun N : ℕ => Real.log (k N) / Real.log N) atTop (𝓝 β) →
    ∀ ε : ℝ, 0 < ε →
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∃ (m : ℕ → ℕ) (S : ∀ N, Fin (m N) → Finset (Fin N)),
      ∀ᶠ N in atTop, ∀ ω : Fin N → ℝ,
      ((∀ i, ω i ∈ Set.Icc α (1-α)) ∧
        ∀ x y : Fin N, Real.log N ^ 2 ≤ ((y.val - x.val : ℕ) : ℝ) →
          (N:ℝ) ^ A * ∏ i ∈ Finset.Ico x y, Real.rpow (rateRatio (ω i)) (q/2) ≤ 1) →
      ¬ ((m N : ℝ) * (N:ℝ) ^ δ <
        ∑ j : Fin (m N), ∏ i ∈ S N j, Real.rpow (rateRatio (ω i)) q) →
      Real.log (mixingTime (k N) ω) / Real.log N <
        max 1 (max (1 / q) (β + 1 / (2 * q))) + ε

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2102_02606.main := by
  intro trap drift lower upper μ α q k β hμ ha hs hd hq hm hk hb a e he
  obtain ⟨A,δ,hA,hδ,m,S,h⟩ := upper α q ha hq k β hk hb e he
  have t := trap μ α q hμ ha hs hd hq hm δ hδ m S
  have d := drift μ α q hμ ha hs hd hq hm A hA
  have l := lower μ α q hμ ha hs hd hq hm k β hk hb e he
  have u := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞)))
    ((d.add t).add l) (Or.inl ENNReal.one_ne_top)
  simp only [zero_add, tsub_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => prob_le_one)
  filter_upwards [h] with N hn
  exact combine _ (fun ω => ¬ ((∀ i : Fin N, ω i ∈ Set.Icc α (1-α)) ∧
        ∀ x y : Fin N, Real.log N ^ 2 ≤ ((y.val - x.val : ℕ) : ℝ) →
          (N:ℝ) ^ A * ∏ i ∈ Finset.Ico x y, Real.rpow (rateRatio (ω i)) (q/2) ≤ 1))
    (fun ω => ((m N : ℝ) * (N:ℝ) ^ δ <
        ∑ j : Fin (m N), ∏ i ∈ S N j, Real.rpow (rateRatio (ω i)) q))
    (fun ω => Real.log (mixingTime (k N) ω) / Real.log N) a e
      (fun ω hp => hn ω (not_not.mp hp))

end OMA.R_arxiv_2102_02606_R1
