import OMAStatements.S_arxiv_2010_14320
import Mathlib

/-!
Test near cancellation at a fixed point by solving the affine
coefficient equation for one root. Count distinct exceptional locations,
so repeated atoms cannot create a macroscopic exceptional set.
-/
namespace OMA.R_arxiv_2010_14320_R1
open OMA.S_arxiv_2010_14320
open Filter MeasureTheory Polynomial Finset
open scoped Topology Classical BoundedContinuousFunction

/-- Weak law for one bounded continuous probe. -/
def H1 : Prop :=
  ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] (g : ℂ →ᵇ ℝ) (δ : ℝ), 0 < δ →
    Tendsto (fun n : ℕ => (Measure.infinitePi (fun _ : ℕ => μ))
      {z | δ ≤ |(∑ i ∈ range n, g (z i)) / (n:ℝ) - ∫ w, g w ∂μ|}) atTop (𝓝 0)

/-- If a Taylor coefficient is small compared with its dependence
on a single root, that root is close to a measurable prediction
formed with the coordinate erased. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (w : ℂ),
    let Q := fun z : ℕ → ℂ => (∏ i ∈ range n, (X + C (w-z i))).coeff k
    ∃ c : ℕ → (ℕ → ℂ) → ℂ, (∀ i, Measurable (c i)) ∧
      ∀ (i : ℕ), i < n → ∀ z : ℕ → ℂ,
        ‖Q z‖ < (n+1:ℝ)⁻¹ *
          ‖Q (Function.update z i 0) - Q (Function.update z i 1)‖ →
        dist (z i) (c i (Function.update z i 0)) < (n+1:ℝ)⁻¹

/-- Few distinct locations can be predicted from other coordinates. -/
def H3 : Prop :=
  ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (c : ℕ → ℕ → (ℕ → ℂ) → ℂ), (∀ n i, Measurable (c n i)) →
    ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n : ℕ => (Measure.infinitePi (fun _ : ℕ => μ))
      {z | δ*n ≤ (((range n).filter (fun i =>
        dist (z i) (c n i (Function.update z i 0)) < (n+1:ℝ)⁻¹)).image z).card})
      atTop (𝓝 0)

/-- Deterministic potential problem. Only finitely many empirical tests
and distinct-location counts are required at each output accuracy. -/
def H4 : Prop :=
  ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] (t : ℝ), 0 ≤ t → t < 1 →
    ∃ ν : Measure ℂ, ν Set.univ = ENNReal.ofReal (1-t) ∧
      ∀ (f : ℂ →ᵇ ℝ) (ε : ℝ), 0 < ε →
      ∃ (M N : ℕ) (δ : ℝ) (g : Fin M → ℂ →ᵇ ℝ) (a : Fin M → ℂ),
      0 < δ ∧ ∀ n : ℕ, N ≤ n → ∀ z : ℕ → ℂ,
        (∀ j, |(∑ i ∈ range n, g j (z i)) / (n:ℝ) - ∫ w, g j w ∂μ| < δ) →
        (∀ j, let Q := fun v : ℕ → ℂ =>
                 (∏ i ∈ range n, (X + C (a j-v i))).coeff ⌊t * (n:ℝ)⌋₊
              ((((range n).filter (fun i => ‖Q z‖ < (n+1:ℝ)⁻¹ *
                ‖Q (Function.update z i 0) - Q (Function.update z i 1)‖)).image z).card:ℝ)
                < δ*n) →
        |rootStatistic n t z f - ∫ w, f w ∂ν| < ε

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2010_14320.main := by
  intro law predict rare det μ hμ t ht ht1
  obtain ⟨ν,hν,test⟩ := det μ t ht ht1
  refine ⟨ν,hν,?_⟩
  intro f ε hε
  obtain ⟨M,N,δ,g,a,hδ,good⟩ := test f ε hε
  choose c mc hc using fun (j : Fin M) (n : ℕ) => predict n ⌊t*(n:ℝ)⌋₊ (a j)
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := fun (j : Fin M) (n : ℕ) => {z : ℕ → ℂ |
    δ ≤ |(∑ i ∈ range n, g j (z i)) / (n:ℝ) - ∫ w, g j w ∂μ|}
  let B := fun (j : Fin M) (n : ℕ) => {z : ℕ → ℂ |
    δ*n ≤ (((range n).filter (fun i =>
       dist (z i) (c j n i (Function.update z i 0)) < (n+1:ℝ)⁻¹)).image z).card}
  have small (j : Fin M) : Tendsto (fun n => P (A j n) + P (B j n)) atTop (𝓝 0) := by
    simpa only [zero_add] using (law μ (g j) δ hδ).add (rare μ (c j) (mc j) δ hδ)
  have total : Tendsto (fun n => ∑ j : Fin M, (P (A j n) + P (B j n))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun j _ => small j)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds total
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine le_trans (measure_mono (t := ⋃ j, (A j n ∪ B j n)) ?_) ?_
  · intro z hz
    by_contra he
    have out (j : Fin M) : z ∉ A j n ∧ z ∉ B j n := by
      exact not_or.mp (fun h => he (Set.mem_iUnion.mpr ⟨j,h⟩))
    change ε ≤ |rootStatistic n t z f - ∫ w, f w ∂ν| at hz
    apply not_lt_of_ge hz
    apply good n hn z (fun j => lt_of_not_ge (out j).1)
    intro j
    refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (image_subset_image ?_)))
      (lt_of_not_ge (out j).2)
    intro i hi
    obtain ⟨hin,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hin,hc j n i (mem_range.mp hin) z hh⟩
  · exact (measure_iUnion_fintype_le P _).trans (sum_le_sum fun j _ => measure_union_le _ _)
end OMA.R_arxiv_2010_14320_R1
