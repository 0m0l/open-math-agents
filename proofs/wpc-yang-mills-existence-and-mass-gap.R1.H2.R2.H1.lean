import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory Set Function
open scoped MeasureTheory Topology BigOperators Classical Matrix.Norms.L2Operator
open Metric Bornology

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H1: the constructible
-- pillar of reduction R2.  H1 is "a regular Wilson family exists for every
-- simple gauge group"; the proof below constructs one explicitly (constant
-- insertion, probability Haar measure on the compact image group) and proves
-- its `WilsonRegularity`.  Pure constructive / standard measure-theoretic
-- content, no open frontier.
-- Credit: @JingyuanZhao

/-- Heine-Borel compactness of the ambient unitary group `U(n+1)`: closed,
    operator-norm-bounded subset of the proper finite-dimensional space. -/
noncomputable instance unitaryGroupCompact (n : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := by
  let m := n + 1
  let M : Type := Matrix (Fin m) (Fin m) ℂ
  have hProper : ProperSpace M := by infer_instance
  -- (ProperSpace instance is re-inferred where needed; no local instance registration)
  have hEq : (Matrix.unitaryGroup (Fin m) ℂ : Set M) = {A : M | A * star A = 1} :=
    Set.ext fun A => Matrix.mem_unitaryGroup_iff
  have hClosed : IsClosed {A : M | A * star A = 1} :=
    IsClosed.preimage (Continuous.mul continuous_id continuous_star) isClosed_singleton
  have hBounded : IsBounded {A : M | A * star A = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : M)]
    refine ⟨1, fun A hA => ?_⟩
    have hm : A ∈ Matrix.unitaryGroup (Fin m) ℂ := Matrix.mem_unitaryGroup_iff.mpr hA
    have h1 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hm
    have hnorm : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary ⟨h1, hA⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, hnorm]
  have hCompact : IsCompact {A : M | A * star A = 1} :=
    Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  rw [← hEq] at hCompact
  exact isCompact_iff_compactSpace.mp hCompact

/-- `g.image` is a closed subgroup of the compact group `U(n+1)`, hence compact. -/
noncomputable instance imageCompact (g : GaugeGroup) : CompactSpace ↥g.image :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact g.imageClosed)

/-- The positive compact `K0 = univ` used to normalize the Haar measure. -/
noncomputable def probHaarK0 (g : GaugeGroup) : TopologicalSpace.PositiveCompacts ↥g.image :=
  ⟨⟨univ, isCompact_univ⟩, by rw [interior_univ]; exact ⟨1, trivial⟩⟩

/-- A probability Haar measure on the compact group `g.image`. -/
noncomputable def probHaar (g : GaugeGroup) : Measure ↥g.image :=
  Measure.haarMeasure (probHaarK0 g)

/-- The explicit regular Wilson family: constant insertion, probability Haar
    measure, period = denominator = N+1, beta N p = log(N+1). -/
noncomputable def C (g : GaugeGroup) : WilsonFamily g where
  period := fun N => ⟨N + 1, Nat.zero_lt_succ N⟩
  denominator := fun N => ⟨N + 1, Nat.zero_lt_succ N⟩
  periodStrict := fun N M hNM => Nat.succ_lt_succ hNM
  denominatorStrict := fun N M hNM => Nat.succ_lt_succ hNM
  beta (N p) := Real.log (Nat.cast (N + 1) : ℝ)
  haar := probHaar g
  probability := by
    dsimp only [probHaar]
    refine ⟨?_⟩
    exact Measure.haarMeasure_self
  invariantHaar := by
    dsimp only [probHaar]
    infer_instance
  Token := Unit
  insertion (N p : ℕ) (_ : Unit)
      (x : Site (⟨p + 1, Nat.zero_lt_succ p⟩ * ⟨N + 1, Nat.zero_lt_succ N⟩))
      (_ : Configuration g (⟨p + 1, Nat.zero_lt_succ p⟩ * ⟨N + 1, Nat.zero_lt_succ N⟩)) : ℂ := 1

/-- WilsonRegularity of the explicit family. -/
theorem C_reg (g : GaugeGroup) : WilsonRegularity (C g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- running: for N ≥ 1 the ratio beta / log(mesh N)⁻¹ is exactly 1, slope = 1
    refine ⟨1, by norm_num, fun ε hε => ?_⟩
    have hforall : ∀ N : ℕ, 1 ≤ N → ∀ p : ℕ,
        |(C g).beta N p / Real.log ((C g).mesh N)⁻¹ - 1| < ε := by
      intro N hN p
      have hpos : 1 < (Nat.cast (N + 1) : ℝ) := by norm_cast; omega
      have hnz : Real.log (Nat.cast (N + 1) : ℝ) ≠ 0 :=
        (Real.log_pos hpos).ne'
      have hlogden : Real.log ((C g).mesh N)⁻¹ = Real.log (Nat.cast (N + 1) : ℝ) := by
        have hmesh : ((C g).mesh N)⁻¹ = (Nat.cast (N + 1) : ℝ) := by
          dsimp only [C, WilsonFamily.mesh]
          field_simp [show (Nat.cast (N + 1) : ℝ) ≠ 0 from by norm_cast]
          norm_cast
        rw [hmesh]
      have hb : (C g).beta N p = Real.log (Nat.cast (N + 1) : ℝ) := by
        dsimp only [C]
      have hratio : (C g).beta N p / Real.log ((C g).mesh N)⁻¹ = 1 := by
        rw [hb, hlogden]
        exact div_self hnz
      rw [hratio]
      have : |(1 : ℝ) - 1| = 0 := by norm_num
      rw [this]
      exact hε
    filter_upwards [Filter.Ici_mem_atTop (1 : ℕ)] with N hN
    intro p
    exact hforall N hN p
  · intro N p v x
    dsimp only [C]
    exact continuous_const
  · intro N p v x t U
    dsimp only [C]
  · intro v
    refine ⟨∅, fun N p x U V _ => ?b⟩
    dsimp only [C]

/-- The constructible pillar: a regular Wilson family exists for every simple
    gauge group. -/
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H1 := by
  intro g hn hg
  exact ⟨C g, C_reg g⟩
-- CI retrigger 2026-12-08: no content change (prior run hit infra startup-failure window)
