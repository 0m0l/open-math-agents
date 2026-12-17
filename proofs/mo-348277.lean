import OMAStatements.S_mo_348277

open OMA.S_mo_348277
open Filter Topology Uniformity SetRel

theorem OMA.solution : type_of% @OMA.S_mo_348277.main := by
  classical
  intro 𝕜 E _ _ _ _ _ _ _ _ _ _ _ _ e f hb hc K hK U hU
  let P : ℕ → E →L[𝕜] E := fun N => ∑ n ∈ Finset.range N, (f n).smulRight (e n)
  have hP (N : ℕ) (x : E) : P N x = ∑ n ∈ Finset.range N, f n x • e n := by
    simp [P, sum_apply]
  let G : ℕ → E →L[𝕜] E := fun N => P N - ContinuousLinearMap.id 𝕜 E
  have hG (N : ℕ) (x : E) : G N x = P N x - x := by simp [G]
  have ht (x : E) : Tendsto (fun N => G N x) atTop (𝓝 (0 : E)) := by
    simpa only [hG, hP, sub_self] using (hc x).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  have he : UniformEquicontinuous (fun N x => G N x) := by
    exact PolynormableSpace.banach_steinhaus (𝓕 := G) (fun x => (ht x).isVonNBounded_range 𝕜)
  let V : Set (E × E) := {p | p.1 - p.2 ∈ U}
  have hV : V ∈ 𝓤 E := by
    rw [uniformity_eq_comap_nhds_zero_swapped E]
    exact preimage_mem_comap hU
  obtain ⟨W, hW, hWV⟩ := comp_mem_uniformity_sets hV
  let D : Set (E × E) := {p | ∀ N, (G N p.1, G N p.2) ∈ W}
  have hD : D ∈ 𝓤 E := he W hW
  obtain ⟨s, _, hs, hcover⟩ := hK.exists_subset hD
  have hs' : ∀ᶠ N in atTop, ∀ y ∈ s, (G N y, (0 : E)) ∈ W := by
    apply hs.eventually_all.mpr
    intro y hy
    exact Uniform.tendsto_nhds_left.mp (ht y) hW
  obtain ⟨N, hN⟩ := hs'.exists
  refine ⟨P N, ?_, ?_⟩
  · let S : Submodule 𝕜 E := Submodule.span 𝕜 (e '' (↑(Finset.range N) : Set ℕ))
    haveI : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜
      ((Finset.range N).finite_toSet.image e)
    apply Submodule.finiteDimensional_of_le (S₂ := S)
    rintro z ⟨x, rfl⟩
    change P N x ∈ S
    rw [hP]
    apply S.sum_mem
    intro n hn
    apply S.smul_mem
    exact Submodule.subset_span ⟨n, hn, rfl⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
    have hxy' : (G N x, G N y) ∈ W := hxy N
    have hz : (G N x, (0 : E)) ∈ V := hWV (prodMk_mem_comp hxy' (hN y hy))
    change G N x - 0 ∈ U at hz
    simpa only [sub_zero, hG] using hz
