import OMAStatements.S_mo_485601
open OMA.S_mo_485601
namespace OMAAux_S_mo_485601

theorem main_aux : ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (d : V →ₗ[ℝ] V), d.comp d = 0 →
    let δ := d.adjoint
    let L := d.comp δ + δ.comp d
    d.comp L = L.comp d ∧
    (∀ z, d z = 0 → L z = d (δ z)) ∧
    (∀ z, d z = 0 → ∃! h, L h = 0 ∧ ∃ y, z = h + d y)  := by
  intro V _ _ _ d hd δ L
  have dd : ∀ v, d (d v) = 0 := fun v => by
    have h := congrArg (fun f : V →ₗ[ℝ] V => f v) hd
    simpa using h
  have adj : ∀ u v, inner ℝ (δ u) v = inner ℝ u (d v) := fun u v => LinearMap.adjoint_inner_left d v u
  have harm : ∀ h, L h = 0 → δ h = 0 := by
    intro h hL
    have e : inner ℝ (L h) h = inner ℝ (δ h) (δ h) + inner ℝ (d h) (d h) := by
      show inner ℝ (d (δ h) + δ (d h)) h = _
      rw [inner_add_left, adj (d h) h]
      congr 1
      rw [real_inner_comm, ← adj]
    rw [hL, inner_zero_left] at e
    have n1 := real_inner_self_nonneg (x := δ h)
    have n2 := real_inner_self_nonneg (x := d h)
    exact inner_self_eq_zero.mp (le_antisymm (by linarith) n1)
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_⟩
  · ext v
    show d (d (δ v) + δ (d v)) = d (δ (d v)) + δ (d (d v))
    rw [map_add, dd (δ v), dd v, map_zero, zero_add, add_zero]
  · show d (δ z) + δ (d z) = d (δ z)
    rw [hz, map_zero, add_zero]
  · obtain ⟨p, hp, h, hh, e⟩ := (LinearMap.range d).exists_add_mem_mem_orthogonal z
    obtain ⟨y, rfl⟩ := hp
    have hδ : δ h = 0 := by
      have h0 : inner ℝ (δ h) (δ h) = 0 := by
        rw [adj]
        exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self d (δ h)) hh
      exact inner_self_eq_zero.mp h0
    have hdh : d h = 0 := by
      have h0 := congrArg d e
      rw [hz, map_add, dd, zero_add] at h0
      exact h0.symm
    refine ⟨h, ⟨?_, y, by rw [e, add_comm]⟩, ?_⟩
    · show d (δ h) + δ (d h) = 0
      rw [hδ, hdh, map_zero, map_zero, add_zero]
    · rintro h' ⟨hL', y', e'⟩
      have hδ' := harm h' hL'
      have key : h' - h = d (y - y') := by
        rw [map_sub, sub_eq_sub_iff_add_eq_add, ← e']
        exact e
      have h0 : inner ℝ (h' - h) (h' - h) = 0 := by
        nth_rewrite 2 [key]
        rw [← adj, map_sub, hδ', hδ, sub_zero, inner_zero_left]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
end OMAAux_S_mo_485601

theorem OMA.solution : type_of% @OMA.S_mo_485601.main := by exact @OMAAux_S_mo_485601.main_aux
