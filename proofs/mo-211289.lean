import OMAStatements.S_mo_211289

open OMA.S_mo_211289
open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace OMA.P_mo_211289

lemma cont_emp {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (f : M → M) (hf : Continuous f) (n : ℕ) : Continuous (empirical f n) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.mpr
  intro g
  change Continuous (fun x => ∫⁻ y, (g y : ℝ≥0∞) ∂
    (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (n + 1), Measure.dirac ((f^[i.val]) x)))
  simp only [lintegral_smul_measure, lintegral_finsetSum_measure, lintegral_dirac, smul_eq_mul]
  apply (ENNReal.continuous_const_mul (by simp : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ ∞)).comp
  exact continuous_finsetSum _ fun i _ => ENNReal.continuous_coe.comp (g.continuous.comp (hf.iterate i.val))

lemma finite_emp {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (f : M → M) (n : ℕ) (x : M) :
    ∃ s : Set M, s.Finite ∧ (empirical f n x : Measure M) sᶜ = 0 := by
  let s := Set.range (fun i : Fin (n + 1) => (f^[i.val]) x)
  refine ⟨s, Set.finite_range _, ?_⟩
  change (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (n + 1), Measure.dirac ((f^[i.val]) x)) sᶜ = 0
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  have h (i : Fin (n + 1)) : Measure.dirac ((f^[i.val]) x) sᶜ = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    exact fun hh => hh ⟨i, rfl⟩
  simp [h]

end OMA.P_mo_211289

open OMA.P_mo_211289

theorem OMA.solution : type_of% @OMA.S_mo_211289.main := by
  classical
  intro d M D _ _ _ _ _ _ m f μ hf hμ hd _ ha
  let P : Set (ProbabilityMeasure M) := {ν | ∃ (n : ℕ) (x : M),
    minimalPeriod f x = n + 1 ∧ ν = empirical f n x}
  have hc : μ ∈ closure P := hd μ hμ
  have hd' : m μ ∈ closure (m '' P) := mem_closure_image m.continuous.continuousAt hc
  have hnear (N : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∃ n : ℕ, ∃ x : M, N < n + 1 ∧ minimalPeriod f x = n + 1 ∧
        dist (m (empirical f n x)) (m μ) < ε := by
    let B : Set D := ⋃ n ∈ {n : ℕ | n ≤ N}, Set.range (m ∘ empirical f n)
    have hB : IsClosed B := ((Set.finite_le_nat N).isCompact_biUnion fun n _ =>
      isCompact_range (m.continuous.comp (cont_emp f hf n))).isClosed
    have hnB : m μ ∉ B := by
      intro h
      obtain ⟨n, _, x, hx⟩ := Set.mem_iUnion₂.mp h
      have heq : empirical f n x = μ := m.injective hx
      obtain ⟨s, hs, hz⟩ := finite_emp f n x
      exact ha s hs (heq ▸ hz)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl (m μ) hnB
    obtain ⟨y, ⟨ν, hν, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hd' (min δ ε) (lt_min hδ he)
    obtain ⟨n, x, hp, rfl⟩ := hν
    have hy' : dist (m (empirical f n x)) (m μ) < min δ ε := by rwa [dist_comm]
    refine ⟨n, x, ?_, hp, hy'.trans_le (min_le_right _ _)⟩
    by_contra! hn
    have hb : m (empirical f n x) ∈ B := Set.mem_iUnion₂.mpr ⟨n, by change n ≤ N; omega, x, rfl⟩
    exact hball (hy'.trans_le (min_le_left _ _)) hb
  choose n x hn hp hx using fun k : ℕ => hnear k (1 / (k + 1)) (by positivity)
  let A (j : ℕ) : Prop := ∃ k : ℕ, n k + 1 = j
  let kOf (j : ℕ) : ℕ := if h : A j then h.choose else 0
  have hk (j : ℕ) (h : A j) : n (kOf j) + 1 = j := by
    simp only [kOf, dif_pos h]
    exact h.choose_spec
  let γ (j : ℕ) : ℝ := if A j then 1 / (kOf j + 1) else 0
  refine ⟨γ, fun j => by dsimp [γ]; split <;> positivity, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0)) ε hε
    let L := (Finset.range K).sup (fun k => n k + 1)
    refine ⟨L + 1, fun j hj => ?_⟩
    by_cases h : A j
    · have hge : K ≤ kOf j := by
        by_contra! hlt
        have hh : n (kOf j) + 1 ≤ L := Finset.le_sup (f := fun k => n k + 1) (Finset.mem_range.mpr hlt)
        rw [hk j h] at hh
        omega
      simpa [γ, h] using hK (kOf j) hge
    · simpa [γ, h] using hε
  · intro N
    let j := n N + 1
    have hj : A j := ⟨N, rfl⟩
    refine ⟨n (kOf j), x (kOf j), ?_, hp _, ?_⟩
    · rw [hk j hj]
      exact hn N
    · rw [hk j hj]
      simpa [γ, hj] using hx (kOf j)
