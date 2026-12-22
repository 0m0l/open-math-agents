import OMAStatements.S_mo_378117

open OMA.S_mo_378117

theorem OMA.solution : type_of% @OMA.S_mo_378117.main := by
  intro V _ _ _ ω halt hnd n hn L
  have hA : LinearMap.BilinForm.IsAlt ω := halt
  have hR : ω.IsRefl := hA.isRefl
  have hfo : ∀ W : Submodule ℝ V,
      Module.finrank ℝ (ω.orthogonal W) = Module.finrank ℝ V - Module.finrank ℝ W :=
    fun W => LinearMap.BilinForm.finrank_orthogonal hnd W
  have hfle : Module.finrank ℝ L ≤ Module.finrank ℝ V := Submodule.finrank_le L
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun ⟨hiso, hdim⟩ => ?_⟩, fun dH X hX => ⟨?_, ?_⟩, fun e he => ?_⟩
  · intro x hx y hy
    have hy' : y ∈ ω.orthogonal L := by rw [h]; exact hy
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hy') x hx
  · have := hfo L
    rw [h] at this
    omega
  · have hle : L ≤ ω.orthogonal L := fun y hy =>
      LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun x hx => hiso x hx y hy)
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [hfo L]
    omega
  · have hoo := LinearMap.BilinForm.orthogonal_orthogonal hnd hR L
    constructor
    · intro hXL v hv
      rw [← hX]
      have := (LinearMap.BilinForm.mem_orthogonal_iff.mp hv) X hXL
      exact this
    · intro hv
      rw [← hoo]
      refine LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun v hvv => ?_)
      have h1 : ω X v = 0 := by rw [hX]; exact hv v hvv
      exact hR _ _ h1
  · intro hL
    have hoo := LinearMap.BilinForm.orthogonal_orthogonal hnd hR L
    constructor
    · intro hXL v hv
      rw [← hX]
      have hv' : v ∈ ω.orthogonal L := by rw [hL]; exact hv
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hv') X hXL
    · intro hv
      rw [← hoo]
      refine LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun v hvv => ?_)
      have hvv' : v ∈ L := by rw [← hL]; exact hvv
      have h1 : ω X v = 0 := by rw [hX]; exact hv v hvv'
      exact hR _ _ h1
  · ext m
    rw [Submodule.mem_map_equiv, LinearMap.BilinForm.mem_orthogonal_iff,
      LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h n hn
      have := h (e n) (Submodule.mem_map_of_mem hn)
      show ω n (e.symm m) = 0
      rw [← he n (e.symm m)]
      simpa using this
    · intro h x hx
      obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.mp hx
      have := h n hn
      show ω (e n) m = 0
      have h2 : ω n (e.symm m) = 0 := this
      rw [← he n (e.symm m)] at h2
      simpa using h2
