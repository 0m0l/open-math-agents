import OMAStatements.S_mo_456808
import Mathlib
open OMA.S_mo_456808 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456808.main) := by
  intro h
  have ht : LocalTorsor (fun _ => {(1:ℂ), -1}) := by
    intro z
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => 1, differentiableOn_const _, fun _ _ => ⟨one_ne_zero, rfl⟩⟩
  have hr : Reduction (fun _ => 1) := by
    refine ⟨_, _, ht, ht, ?_⟩
    intro z hz
    simp
  obtain ⟨a,b,ha,hb,han,_,hab⟩ := (h (fun _ => 1) id ⟨differentiableOn_const _, fun _ _ => one_ne_zero⟩ ⟨differentiableOn_id, fun _ hz => hz⟩).mpr hr
  have eqn : ∀ z : ℂ, z ≠ 0 → a z = z⁻¹ * b z⁻¹ := by
    intro z hz
    specialize hab z hz
    simp at hab
    rw [hab]
    field_simp
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_inv]
    exact tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
  have htend : Tendsto a (cocompact ℂ) (𝓝 0) := by
    have hh := hi.mul ((hb.continuous.tendsto 0).comp hi)
    simp only [zero_mul] at hh
    apply hh.congr' _
    filter_upwards [IsCompact.compl_mem_cocompact (isCompact_singleton (x := (0:ℂ)))] with z hz
    exact (eqn z hz).symm
  have hh := ha.apply_eq_of_tendsto_cocompact 0 htend
  exact han 0 hh
