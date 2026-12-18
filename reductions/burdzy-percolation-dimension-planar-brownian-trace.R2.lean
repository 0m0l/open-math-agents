import OMAStatements.S_burdzy_percolation_dimension_planar_brownian_trace

/-!
# Unconditional Lower Bound (`1 ≤ percolationDim`) and `4/3`-Frontier to `1 + 1/(n+1)` Decomposition for Percolation Dimension of Planar Brownian Trace

Unconditionally proves:
1. Every Jordan arc `γ` in `Plane = ℝ × ℝ` has Hausdorff dimension at least `1` (since `γ 0 ≠ γ 1`,
   at least one 1-Lipschitz coordinate projection maps the connected image onto a nondegenerate
   real interval of Hausdorff dimension `1`), hence `1 ≤ percolationDim B` for every `B : Set Plane`.
2. Consequently, `percolationDim (Trace X Y ω) = 1` almost surely follows from showing that for
   every `n : ℕ`, almost surely there exists a Jordan arc in `Trace X Y ω` of Hausdorff dimension
   at most `1 + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹` (passing to the countable intersection via `ae_all_iff`
   and taking the limit as `n → ∞`).

Decomposes the problem into:
- `H1`: almost sure `4/3` upper bound `percolationDim (Trace X Y ω) ≤ 4 / 3` (the Lawler–Schramm–Werner
  Brownian frontier benchmark);
- `H2`: improving the `4/3` almost-sure bound to `1 + 1 / (n + 1)` for every `n : ℕ`.
-/

namespace OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R2

open OMA.S_burdzy_percolation_dimension_planar_brownian_trace
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

private lemma one_le_dimH_of_proj {A : Set Plane} (hA : IsPreconnected A)
    {f : Plane → ℝ} (hf : LipschitzWith 1 f) {x y : Plane}
    (hx : x ∈ A) (hy : y ∈ A) (hne : f x ≠ f y) : (1 : ℝ≥0∞) ≤ dimH A := by
  have hconn := (hA.image f hf.continuous.continuousOn).ordConnected
  have hmin : min (f x) (f y) ∈ f '' A := by
    rcases le_total (f x) (f y) with h | h
    · rw [min_eq_left h]; exact mem_image_of_mem f hx
    · rw [min_eq_right h]; exact mem_image_of_mem f hy
  have hmax : max (f x) (f y) ∈ f '' A := by
    rcases le_total (f x) (f y) with h | h
    · rw [max_eq_right h]; exact mem_image_of_mem f hy
    · rw [max_eq_left h]; exact mem_image_of_mem f hx
  have hlt : min (f x) (f y) < max (f x) (f y) := by
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h.le, h]
  have hdim : dimH (Ioo (min (f x) (f y)) (max (f x) (f y))) = 1 := by
    simpa only [isOpen_Ioo.interior_eq, Module.finrank_self, Nat.cast_one] using
      (Real.dimH_of_nonempty_interior (s := Ioo (min (f x) (f y)) (max (f x) (f y)))
        (by simpa only [isOpen_Ioo.interior_eq] using nonempty_Ioo.mpr hlt))
  rw [← hdim]
  exact (dimH_mono (Ioo_subset_Icc_self.trans (hconn.out hmin hmax))).trans (hf.dimH_image_le A)

private lemma one_le_percolationDim (B : Set Plane) : (1 : ℝ≥0∞) ≤ percolationDim B := by
  rw [percolationDim]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let u : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let v : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have huv : u ≠ v := by
    intro h
    have hval := congrArg Subtype.val h
    norm_num [u, v] at hval
  have hne : γ u ≠ γ v := fun h => huv (hγ.2.1 h)
  have hconn : IsPreconnected (range γ) := by
    rw [← image_univ]
    exact isPreconnected_univ.image γ hγ.1.continuousOn
  by_cases h1 : (γ u).1 ≠ (γ v).1
  · exact one_le_dimH_of_proj hconn LipschitzWith.prod_fst (mem_range_self u) (mem_range_self v) h1
  · push Not at h1
    have h2 : (γ u).2 ≠ (γ v).2 := fun h2 => hne (Prod.ext h1 h2)
    exact one_le_dimH_of_proj hconn LipschitzWith.prod_snd (mem_range_self u) (mem_range_self v) h2

private lemma percolationDim_le_one_of_forall {B : Set Plane}
    (h : ∀ n : ℕ, ∃ γ : Icc (0 : ℝ) 1 → Plane,
      IsJordanArcIn B γ ∧ dimH (range γ) ≤ 1 + (1 / 2 : ℝ≥0∞) ^ n) :
    percolationDim B ≤ 1 := by
  have hle : ∀ n : ℕ, percolationDim B ≤ 1 + (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    obtain ⟨γ, hγ, hdim⟩ := h n
    exact (iInf₂_le γ hγ).trans hdim
  have htend : Tendsto (fun n : ℕ => (1 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1 / 2 : ℝ≥0∞) < 1 by norm_num))
  exact ge_of_tendsto htend (Eventually.of_forall hle)

/-- Almost sure `4/3` upper bound on the percolation dimension of the planar Brownian trace
(Lawler–Schramm–Werner Brownian frontier benchmark). -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ᵐ ω ∂P, percolationDim (Trace X Y ω) ≤ (4 : ℝ≥0∞) / 3

/-- Closing the gap from `≤ 4/3` down to `1 + (1/2)^n` for every `n : ℕ`. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    (∀ᵐ ω ∂P, percolationDim (Trace X Y ω) ≤ (4 : ℝ≥0∞) / 3) →
    ∀ n : ℕ, ∀ᵐ ω ∂P, ∃ γ : Icc (0 : ℝ) 1 → Plane,
      IsJordanArcIn (Trace X Y ω) γ ∧ dimH (range γ) ≤ 1 + (1 / 2 : ℝ≥0∞) ^ n

theorem main :
    H1 → H2 → type_of% @OMA.S_burdzy_percolation_dimension_planar_brownian_trace.main := by
  intro h1 h2 Ω _ P _ X Y hX hY hXY
  have h43 := h1 Ω P X Y hX hY hXY
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ γ : Icc (0 : ℝ) 1 → Plane,
      IsJordanArcIn (Trace X Y ω) γ ∧ dimH (range γ) ≤ 1 + (1 / 2 : ℝ≥0∞) ^ n :=
    ae_all_iff.mpr (h2 Ω P X Y hX hY hXY h43)
  filter_upwards [hall] with ω hω
  exact le_antisymm (percolationDim_le_one_of_forall hω) (one_le_percolationDim (Trace X Y ω))

end OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R2
