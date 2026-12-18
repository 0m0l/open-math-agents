import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1

open scoped ContDiff Manifold Topology
open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

private lemma exists_periodic_of_dim_zero (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euclidean 0) M] [CompactSpace M] (e : M ≃ M) (p : M) :
    ∃ n : ℕ, 0 < n ∧ (e : M → M)^[n] p = p := by
  have hsubE : Subsingleton (Euclidean 0) := inferInstance
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    let φ := chartAt (Euclidean 0) x
    have hopen : IsOpen φ.source := φ.open_source
    have hmem : x ∈ φ.source := mem_chart_source (Euclidean 0) x
    have hsub : φ.source = {x} := by
      ext y
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hy
        have h1 : φ y = φ x := hsubE.elim _ _
        exact φ.injOn hy hmem h1
      · rintro rfl; exact hmem
    rwa [← hsub]
  have hfin : Finite M := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  letI : Fintype M := Fintype.ofFinite M
  have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card M + 1) => (e : M → M)^[k.val] p) :=
    fun hinj => by
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
    omega
  have step : ∀ a b : ℕ, a < b → (e : M → M)^[a] p = (e : M → M)^[b] p →
      ∃ n : ℕ, 0 < n ∧ (e : M → M)^[n] p = p := by
    intro a b hab heq
    refine ⟨b - a, by omega, ?_⟩
    have hba : b = a + (b - a) := by omega
    rw [hba, Function.iterate_add_apply] at heq
    exact (e.injective.iterate a) heq.symm
  rcases hlt_or with hlt | hgt
  · exact step i.val j.val hlt hij_eq
  · exact step j.val i.val hgt hij_eq.symm

theorem OMA.solution : OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1.H1 := by
  intro h2 d M _ _ _ _ _ _ r hr f p hnw o m hor s t K hK ε hε
  by_cases hper : ∃ n : ℕ, 0 < n ∧ ((f : M → M)^[n]) p = p
  · refine ⟨f, hper, fun i => ⟨(hK i).2, fun l _ z _ => ?_⟩⟩
    simpa [sub_self, norm_zero] using hε
  · by_cases hd0 : d = 0
    · subst hd0
      have hper0 := exists_periodic_of_dim_zero M f.toHomeomorph.toEquiv p
      exact (hper hper0).elim
    · have hd1 : 1 ≤ d := by omega
      push Not at hper
      let o' : ℕ := max o 1
      have ho'1 : 1 ≤ o' := le_max_right o 1
      have ho'r : (o' : ℕ∞) ≤ r := by
        dsimp [o']
        rcases le_total o 1 with hle | hle
        · rw [max_eq_right hle]; simpa using hr
        · rw [max_eq_left hle]; exact hor
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨g, hg_per, hg_close⟩ := h2 d M hd1 r hr f p hnw hper o' m ho'1 ho'r s t K hK k
      refine ⟨g, hg_per, fun i => ⟨(hg_close i).1, fun l hl z hz => ?_⟩⟩
      have hl' : l ≤ o' := le_trans hl (le_max_left o 1)
      exact lt_trans ((hg_close i).2 l hl' z hz) hk
