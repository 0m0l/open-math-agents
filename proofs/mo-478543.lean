import OMAStatements.S_mo_478543

open OMA.S_mo_478543
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace OMA.P_mo_478543

lemma support_dirac_real (a : ℝ) : (Measure.dirac a).support = {a} := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx
    by_contra hne
    have hU : ({a} : Set ℝ)ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hne
    simpa using hx _ hU
  · intro hx
    have hxa : x = a := hx
    subst x
    intro U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one

lemma integral_of_dirac_coupling (α : ℝ) (π : Measure (ℝ × ℝ))
    (hπ : IsCoupling (Measure.dirac 0) (Measure.dirac 1) π) :
    (∫ p, cost α p.1 p.2 ∂π) = 1 := by
  let : IsProbabilityMeasure π := ⟨by
    have h := congrArg (fun m : Measure ℝ => m univ) hπ.1
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h⟩
  have hr : ∀ᵐ p ∂π, p.1 = 0 := by
    apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton (0 : ℝ))).mp
    rw [hπ.1]
    exact (ae_dirac_iff (measurableSet_singleton (0 : ℝ))).mpr rfl
  have hb : ∀ᵐ p ∂π, p.2 = 1 := by
    apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton (1 : ℝ))).mp
    rw [hπ.2]
    exact (ae_dirac_iff (measurableSet_singleton (1 : ℝ))).mpr rfl
  calc
    (∫ p, cost α p.1 p.2 ∂π) = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂π := by
      apply integral_congr_ae
      filter_upwards [hr, hb] with p hp hq
      norm_num [cost, hp, hq]
    _ = 1 := by simp [integral_const, measureReal_def]

lemma optimalCost_dirac (α : ℝ) : optimalCost α (Measure.dirac 0) (Measure.dirac 1) = 1 := by
  have hset : {v | ∃ π : Measure (ℝ × ℝ),
      IsCoupling (Measure.dirac 0) (Measure.dirac 1) π ∧ v = ∫ p, cost α p.1 p.2 ∂π} =
      ({1} : Set ℝ) := by
    ext v
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact integral_of_dirac_coupling α π hπ
    · intro hv
      have hv' : v = 1 := hv
      subst v
      let π : Measure (ℝ × ℝ) := Measure.dirac (0, 1)
      have hπ : IsCoupling (Measure.dirac 0) (Measure.dirac 1) π := by
        exact ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _⟩
      exact ⟨π, hπ, (integral_of_dirac_coupling α π hπ).symm⟩
  rw [optimalCost, hset, csInf_singleton]

def fixedSample (n : ℕ) : Sample n := fun _ => (0, 1)

lemma sampleLaw_probability (n : ℕ) (red blue : Measure ℝ) [IsProbabilityMeasure red]
    [IsProbabilityMeasure blue] : IsProbabilityMeasure (sampleLaw n red blue) := by
  unfold sampleLaw
  infer_instance

lemma sample_singleton_mass (n : ℕ) :
    sampleLaw n (Measure.dirac 0) (Measure.dirac 1) {fixedSample n} = 1 := by
  simp [sampleLaw, Measure.dirac_prod_dirac, fixedSample]

lemma meanCost_fixedSample (α : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    meanCost α (fixedSample n) σ = 1 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [meanCost, fixedSample, cost, Nat.cast_succ, hn]

end OMA.P_mo_478543

open OMA.P_mo_478543

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478543.main) := by
  intro h
  let matching (n : ℕ) : Sample n → Equiv.Perm (Fin (n + 1)) := fun _ => Equiv.refl _
  have hr : (Measure.dirac (0 : ℝ)).support = Icc 0 0 := by
    rw [support_dirac_real, Icc_self]
  have hb : (Measure.dirac (1 : ℝ)).support = Icc 1 1 := by
    rw [support_dirac_real, Icc_self]
  have hd : Disjoint (Icc (0 : ℝ) 0) (Icc 1 1) := by simp
  have hm (n : ℕ) (i : Fin (n + 1)) : Measurable fun s => matching n s i :=
    measurable_const
  have hg (n : ℕ) :
      ∀ᵐ s ∂sampleLaw n (Measure.dirac 0) (Measure.dirac 1), IsGreedy 2 s (matching n s) := by
    let := sampleLaw_probability n (Measure.dirac 0) (Measure.dirac 1)
    have hs : ({fixedSample n} : Set (Sample n)) ∈
        ae (sampleLaw n (Measure.dirac 0) (Measure.dirac 1)) :=
      (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).mpr (sample_singleton_mass n)
    filter_upwards [hs] with s hs
    have he : s = fixedSample n := hs
    subst s
    intro i j _
    exact le_rfl
  obtain ⟨L, hL, hlim⟩ :=
    h 2 (by norm_num) 0 0 1 1 (Measure.dirac 0) (Measure.dirac 1) hr hb hd matching hm hg
  have hpos : 0 < |L| := abs_pos.mpr hL
  let ε : ℝ := |L| / 2
  have hε : 0 < ε := half_pos hpos
  have hmass (n : ℕ) : sampleLaw n (Measure.dirac 0) (Measure.dirac 1)
      {s | ε < abs (abs (meanCost 2 s (matching n s) -
        optimalCost 2 (Measure.dirac 0) (Measure.dirac 1)) - L)} = 1 := by
    have hs : fixedSample n ∈ {s | ε < abs (abs (meanCost 2 s (matching n s) -
        optimalCost 2 (Measure.dirac 0) (Measure.dirac 1)) - L)} := by
      change ε < abs (abs (meanCost 2 (fixedSample n) (matching n (fixedSample n)) -
        optimalCost 2 (Measure.dirac 0) (Measure.dirac 1)) - L)
      rw [meanCost_fixedSample, optimalCost_dirac, sub_self, abs_zero, zero_sub, abs_neg]
      exact half_lt_self hpos
    let := sampleLaw_probability n (Measure.dirac 0) (Measure.dirac 1)
    refine le_antisymm prob_le_one ?_
    rw [← sample_singleton_mass n]
    exact measure_mono (singleton_subset_iff.mpr hs)
  have hzero := hlim ε hε
  simp only [hmass] at hzero
  exact zero_ne_one (tendsto_nhds_unique hzero tendsto_const_nhds)
