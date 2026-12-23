import OMAStatements.S_mo_511530
import Mathlib

/-
Disproof. The statement only asks for a bijection of sets, so it is enough to find a locally
compact Hausdorff group `G` for which `InvariantRadon G ⊤ ⊥` (left-invariant measures on `G ⧸ ⊥`
that are both `Regular` and `InnerRegular`) is a single point while `InvariantRadon G ⊥ ⊤`
(all such measures on the one-point space `G ⧸ ⊤`) contains both `0` and a Dirac mass.

Take `G = ℝ × ℝ_discrete` (written multiplicatively). A nonzero left-invariant regular measure
`ν` on `G` is a Haar measure: positive on nonempty open sets and null on points. The closed set
`S = {1} × ℝ_discrete` only has finite compact subsets, so inner regularity gives `ν S = 0`, and
outer regularity gives an open `U ⊇ S` of finite measure. The uncountably many pairwise disjoint
nonempty open sets `U ∩ (ℝ × {d})` all have positive measure, which is impossible inside a set of
finite measure. Hence `ν = 0`.
-/

namespace OMA.H511530

open MeasureTheory Topology Filter Set

/-- The reals as a multiplicative group, to be given the discrete topology. -/
def DD : Type := Multiplicative ℝ

noncomputable instance : CommGroup DD := inferInstanceAs (CommGroup (Multiplicative ℝ))
instance : TopologicalSpace DD := ⊥
instance : DiscreteTopology DD := ⟨rfl⟩
instance : Uncountable DD := inferInstanceAs (Uncountable ℝ)

/-- The group `ℝ × ℝ_discrete`. -/
abbrev GG : Type := Multiplicative ℝ × DD

instance instNeBotK : (𝓝[≠] (1 : Multiplicative ℝ)).NeBot :=
  inferInstanceAs ((𝓝[≠] (0 : ℝ)).NeBot)

instance instNeBotG : (𝓝[≠] (1 : GG)).NeBot := by
  rw [neBot_iff, Ne, ← isOpen_singleton_iff_punctured_nhds]
  intro h
  have h1 : IsOpen ((fun k : Multiplicative ℝ => ((k, 1) : GG)) ⁻¹' {1}) :=
    h.preimage (by fun_prop)
  have h2 : ((fun k : Multiplicative ℝ => ((k, 1) : GG)) ⁻¹' {1}) = {1} := by
    ext k
    simp [Prod.ext_iff]
  rw [h2] at h1
  exact not_isOpen_singleton (1 : Multiplicative ℝ) h1

/-- On `ℝ × ℝ_discrete` the only left-invariant measure that is both regular and inner regular
is the zero measure. -/
theorem haar_zero [MeasurableSpace GG] [BorelSpace GG] (ν : Measure GG) [ν.Regular]
    [ν.InnerRegular] [ν.IsMulLeftInvariant] : ν = 0 := by
  by_contra h
  have : NeZero ν := ⟨h⟩
  have : ν.IsOpenPosMeasure := inferInstance
  have : ν.IsHaarMeasure := {}
  have : NullSingletonClass ν := inferInstance
  set S : Set GG := {p | p.1 = 1} with hS
  have hSc : IsClosed S := isClosed_eq continuous_fst continuous_const
  have hS0 : ν S = 0 := by
    rw [hSc.measurableSet.measure_eq_iSup_isCompact]
    simp only [ENNReal.iSup_eq_zero]
    intro C hCS hC
    have hfin : (Prod.snd '' C).Finite := (hC.image continuous_snd).finite_of_discrete
    have hsub : C ⊆ ({1} : Set (Multiplicative ℝ)) ×ˢ (Prod.snd '' C) := by
      intro p hp
      exact ⟨hCS hp, mem_image_of_mem _ hp⟩
    exact (((Set.finite_singleton _).prod hfin).subset hsub).measure_zero ν
  obtain ⟨U, hSU, hUo, hU1⟩ := S.exists_isOpen_lt_of_lt 1 (by rw [hS0]; exact zero_lt_one)
  let As : DD → Set GG := fun d => U ∩ {p | p.2 = d}
  have hAo : ∀ d, IsOpen (As d) := fun d =>
    hUo.inter ((isOpen_discrete {d}).preimage continuous_snd)
  have hdisj : Pairwise (Function.onFun Disjoint As) := by
    intro d d' hdd
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨_, hp⟩ ⟨_, hp'⟩
    exact hdd (hp.symm.trans hp')
  have hfin : ν (⋃ d, As d) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hU1.ne_top (measure_mono ?_)
    exact iUnion_subset fun d => inter_subset_left
  have hc := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top ν
    (fun d => (hAo d).measurableSet) hdisj hfin
  have huniv : {d | 0 < ν (As d)} = univ := by
    refine eq_univ_of_forall fun d => ?_
    show 0 < ν (As d)
    exact (hAo d).measure_pos ν ⟨(1, d), hSU rfl, rfl⟩
  rw [huniv, countable_univ_iff] at hc
  exact not_countable hc

/-- The quotient map `G → G ⧸ ⊥` as a homeomorphism. -/
noncomputable def quotHomeo : GG ≃ₜ (GG ⧸ (⊥ : Subgroup GG)) :=
  ((QuotientGroup.quotientBot (G := GG)).symm.toEquiv).toHomeomorphOfContinuousOpen
    QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe

/-- Transport of `haar_zero` to the quotient `G ⧸ ⊥` with its Borel sigma-algebra. -/
theorem quot_zero (μ : @Measure (GG ⧸ (⊥ : Subgroup GG)) (borel _))
    (h1 : @Measure.Regular _ (borel _) _ μ) (h2 : @Measure.InnerRegular _ (borel _) _ μ)
    (h3 : ∀ a : GG, ∀ s : Set (GG ⧸ (⊥ : Subgroup GG)), @MeasurableSet _ (borel _) s →
      μ ((fun x => a • x) ⁻¹' s) = μ s) : μ = 0 := by
  letI : MeasurableSpace (GG ⧸ (⊥ : Subgroup GG)) := borel _
  have : BorelSpace (GG ⧸ (⊥ : Subgroup GG)) := ⟨rfl⟩
  letI : MeasurableSpace GG := borel _
  have : BorelSpace GG := ⟨rfl⟩
  let e : (GG ⧸ (⊥ : Subgroup GG)) ≃ₜ GG := quotHomeo.symm
  have : (μ.map e).Regular := Measure.Regular.map e
  have : (μ.map e).InnerRegular := Measure.InnerRegular.map e
  have : (μ.map e).IsMulLeftInvariant := by
    constructor
    intro g
    rw [Measure.map_map (continuous_const_mul g).measurable e.continuous.measurable]
    ext s hs
    rw [Measure.map_apply ((continuous_const_mul g).measurable.comp e.continuous.measurable) hs,
      Measure.map_apply e.continuous.measurable hs]
    have hpre : ((fun x => g * x) ∘ e) ⁻¹' s = (fun x => g • x) ⁻¹' (e ⁻¹' s) := by
      ext x
      obtain ⟨y, rfl⟩ := quotHomeo.surjective x
      have : g • quotHomeo y = quotHomeo (g * y) := rfl
      simp [e, this]
    rw [hpre, h3 g _ (e.continuous.measurable hs)]
  have h0 := haar_zero (μ.map e)
  exact (Measure.map_eq_zero_iff e.continuous.measurable.aemeasurable).1 h0

end OMA.H511530

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511530.main) := by
  intro h
  obtain ⟨e⟩ := h OMA.H511530.GG ⊤ ⊥ (by simp) (by simp)
  have hsub : ∀ x y : OMA.S_mo_511530.InvariantRadon OMA.H511530.GG ⊤ ⊥, x = y := by
    intro x y
    apply Subtype.ext
    rw [OMA.H511530.quot_zero x.1 x.2.1 x.2.2.1
        (fun a s hs => x.2.2.2 a (Subgroup.mem_top a) s hs),
      OMA.H511530.quot_zero y.1 y.2.1 y.2.2.1
        (fun a s hs => y.2.2.2 a (Subgroup.mem_top a) s hs)]
  letI : MeasurableSpace (OMA.H511530.GG ⧸ (⊤ : Subgroup OMA.H511530.GG)) := borel _
  have : BorelSpace (OMA.H511530.GG ⧸ (⊤ : Subgroup OMA.H511530.GG)) := ⟨rfl⟩
  have : Subsingleton (OMA.H511530.GG ⧸ (⊤ : Subgroup OMA.H511530.GG)) :=
    QuotientGroup.subsingleton_quotient_top
  let z : OMA.S_mo_511530.InvariantRadon OMA.H511530.GG ⊥ ⊤ :=
    ⟨(0 : MeasureTheory.Measure (OMA.H511530.GG ⧸ (⊤ : Subgroup OMA.H511530.GG))),
      inferInstance, inferInstance, fun a _ s _ => by simp⟩
  let w : OMA.S_mo_511530.InvariantRadon OMA.H511530.GG ⊥ ⊤ :=
    ⟨MeasureTheory.Measure.dirac
        ((1 : OMA.H511530.GG) : OMA.H511530.GG ⧸ (⊤ : Subgroup OMA.H511530.GG)),
      inferInstance, inferInstance, fun a _ s _ => by
        congr 1
        ext x
        simp [Subsingleton.elim (a • x) x]⟩
  have hzw : z ≠ w := by
    intro hzw
    have := congrArg (fun m => m.1 Set.univ) hzw
    simp [z, w] at this
  exact hzw (e.symm.injective (hsub _ _))
