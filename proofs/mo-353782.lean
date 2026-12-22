import OMAStatements.S_mo_353782

open OMA.S_mo_353782
open Set Filter Topology
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_353782.main := by
  classical
  intro ι K φ ψ V hacc hfin hsum hd hV
  have huniq (x : ℝ) (hx : x ∈ K) : UniqueDiffWithinAt ℝ K x :=
    (hacc x hx).uniqueDiffWithinAt
  have hzero (i : ι) (x : ℝ) (hx : x ∈ K) (U : Set ℝ)
      (ho : IsOpen U) (hu : x ∈ U)
      (hz : ∀ y ∈ U ∩ K, φ i y = 0) : ψ i x = 0 := by
    have he : φ i =ᶠ[𝓝[K] x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hu), self_mem_nhdsWithin] with y hy hyK
      exact hz y ⟨hy, hyK⟩
    have h0 : HasDerivWithinAt (φ i) 0 K x :=
      (hasDerivWithinAt_const x K (0 : ℝ)).congr_of_eventuallyEq_of_mem he hx
    exact (huniq x hx).eq_deriv K (hd i x hx) h0
  constructor
  · intro x hx
    obtain ⟨s, U, ho, hu, hz⟩ := hfin x hx
    have he : (fun y : ℝ => ∑ i ∈ s, φ i y) =ᶠ[𝓝[K] x] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hu), self_mem_nhdsWithin] with y hy hyK
      calc
        (∑ i ∈ s, φ i y) = ∑' i, φ i y :=
          (tsum_eq_sum (s := s) (fun i hi => hz i hi y ⟨hy, hyK⟩)).symm
        _ = 1 := hsum y hyK
    have hs : HasDerivWithinAt (fun y : ℝ => ∑ i ∈ s, φ i y)
        (∑ i ∈ s, ψ i x) K x :=
      HasDerivWithinAt.fun_sum (fun i _ => hd i x hx)
    have h0 : HasDerivWithinAt (fun y : ℝ => ∑ i ∈ s, φ i y) 0 K x :=
      (hasDerivWithinAt_const x K (1 : ℝ)).congr_of_eventuallyEq_of_mem he hx
    rw [tsum_eq_sum (s := s) (fun i hi => hzero i x hx U ho hu (hz i hi))]
    exact (huniq x hx).eq_deriv K hs h0
  · intro i
    have hsub : K ∩ Function.support (ψ i) ⊆ closure (K ∩ Function.support (φ i)) := by
      intro x hx
      by_contra hn
      have hz : ∀ y ∈ (closure (K ∩ Function.support (φ i)))ᶜ ∩ K, φ i y = 0 := by
        intro y hy
        by_contra hny
        exact hy.1 (subset_closure ⟨hy.2, hny⟩)
      exact hx.2 (hzero i x hx.1 _ isClosed_closure.isOpen_compl hn hz)
    intro x hx
    exact hV i ⟨closure_minimal hsub isClosed_closure hx.1, hx.2⟩
