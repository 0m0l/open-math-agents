import OMAReductions.R_arxiv_2302_12224_R2_H4_R1
import Mathlib
open MeasureTheory Filter Topology

private lemma parts {Ω V : Type} [MeasurableSpace Ω] [Countable V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : V → Set Ω)
    (dis : Pairwise (Function.onFun Disjoint s)) (me : ∀ i, MeasurableSet (s i)) :
    HasSum (fun i => μ.real (s i)) (μ.real (⋃ i, s i)) := by
  unfold Measure.real
  rw [measure_iUnion dis me]
  have ht : (∑' i, μ (s i)) ≠ ⊤ := by
    rw [← measure_iUnion dis me]
    exact measure_ne_top μ _
  rw [ENNReal.tsum_toReal_eq (fun i => measure_ne_top μ (s i))]
  exact ENNReal.hasSum_toReal ht

theorem OMA.solution : OMA.R_arxiv_2302_12224_R2_H4_R1.H1 := by
  intro V _ _ _ ρ _ E me
  let s (i : ℕ) (z : V) := E ∩ {w | w i = z}
  have dis (i : ℕ) : Pairwise (Function.onFun Disjoint (s i)) := by
    intro x y h
    exact Set.disjoint_left.mpr fun w hx hy => h (hx.2.symm.trans hy.2)
  have ms (i : ℕ) (z : V) : MeasurableSet (s i z) :=
    me.inter ((measurable_pi_apply i : Measurable (fun w : ℕ → V => w i)) (measurableSet_singleton z))
  have hs (i : ℕ) := parts ρ (s i) (dis i) (ms i)
  refine ⟨fun n => (hs n).summable, ?_, ?_⟩
  · intro n
    apply (hs n).tsum_eq.trans_le
    simpa using (measureReal_mono (μ := ρ) (Set.subset_univ (⋃ z, s n z)))
  · intro i j
    let a (z : V) := s i z ×ˢ s j z
    have da : Pairwise (Function.onFun Disjoint a) := by
      intro x y h
      exact Set.disjoint_left.mpr fun w hx hy => Set.disjoint_left.mp (dis i h) hx.1 hy.1
    have eq : ((E ×ˢ E) ∩ {w | w.1 i = w.2 j}) = ⋃ z, a z := by
      ext w
      constructor
      · rintro ⟨⟨hw,hv⟩,he⟩
        exact Set.mem_iUnion.mpr ⟨w.2 j,⟨hw,he⟩,hv,rfl⟩
      · intro h
        obtain ⟨z,hx,hy⟩ := Set.mem_iUnion.mp h
        exact ⟨⟨hx.1,hy.1⟩,hx.2.trans hy.2.symm⟩
    rw [eq,← (parts (ρ.prod ρ) a da (fun z => (ms i z).prod (ms j z))).tsum_eq]
    exact tsum_congr fun z => measureReal_prod_prod (s i z) (s j z)
