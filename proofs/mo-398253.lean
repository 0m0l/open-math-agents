import OMAStatements.S_mo_398253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_398253.main := by
  intro F _ V _ _ _ k α halt hdim
  have hskew : ∀ i u w, α i u w = - α i w u := by
    intro i u w
    have h := halt i (u + w)
    simp only [map_add, LinearMap.add_apply, halt] at h
    linear_combination h
  have hpos : 0 < Module.finrank F V := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let Φ : V →ₗ[F] (Fin k → F) := LinearMap.pi (fun i => α i x)
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hr : Module.finrank F (LinearMap.range Φ) ≤ k := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    simpa using this
  have hker : 2 ≤ Module.finrank F (LinearMap.ker Φ) := by omega
  have hnle : ¬ (LinearMap.ker Φ ≤ Submodule.span F {x}) := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_span_singleton (K := F) hx
    omega
  obtain ⟨y, hyK, hyx⟩ := SetLike.not_le_iff_exists.mp hnle
  have hxy0 : ∀ i, α i x y = 0 := by
    intro i
    have := congrFun (LinearMap.mem_ker.mp hyK) i
    simpa [Φ] using this
  have hyx0 : ∀ i, α i y x = 0 := by
    intro i; rw [hskew, hxy0]; simp
  have hli : LinearIndependent F ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.mp hst).resolve_right hx, rfl⟩
    · exfalso
      apply hyx
      have : y = (-(s / t)) • x := by
        have h2 : t • y = -(s • x) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hst
        calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  refine ⟨Submodule.span F (Set.range ![x, y]), ?_, ?_⟩
  · rw [finrank_span_eq_card hli]; simp
  · intro i u hu w hw
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hu
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
    simp [Fin.sum_univ_two, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      halt, hxy0, hyx0]
