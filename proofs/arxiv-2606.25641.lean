import OMAStatements.S_arxiv_2606_25641
import Mathlib

open OMA.S_arxiv_2606_25641 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25641.main := by
  intro R _ _ n
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨i, hi⟩
    refine ⟨⟨?_⟩, LinearMap.ker (LinearMap.proj i : (Fin n → R) →ₗ[R] R), ?_⟩
    · let f : R →ₗ[R] Submodule.span R {v} :=
        (LinearMap.toSpanSingleton R _ v).codRestrict _
          (fun r => Submodule.mem_span_singleton.2 ⟨r, rfl⟩)
      refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
      · intro r s hrs
        have h1 : r • v = s • v := congrArg Subtype.val hrs
        have h2 : r * v i = s * v i := congrFun h1 i
        exact hi.mul_left_injective h2
      · rintro ⟨x, hx⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
        exact ⟨r, Subtype.ext rfl⟩
    · constructor
      · rw [Submodule.disjoint_def]
        intro x hx hx2
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
        have h2 : r * v i = 0 := hx2
        rw [hi.mul_left_eq_zero] at h2
        rw [h2, zero_smul]
      · rw [Submodule.codisjoint_iff_exists_add_eq]
        intro z
        obtain ⟨u, hu⟩ := hi
        refine ⟨(z i * ↑u⁻¹) • v, z - (z i * ↑u⁻¹) • v,
          Submodule.mem_span_singleton.2 ⟨_, rfl⟩, ?_, add_sub_cancel _ _⟩
        show (z - (z i * ↑u⁻¹) • v) i = 0
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hu]
        rw [mul_assoc, Units.inv_mul, mul_one, sub_self]
  · rintro P ⟨⟨e⟩, Q, hPQ⟩
    refine ⟨(e 1 : Fin n → R), ?_, ?_⟩
    · by_contra hprim
      have hnu : ∀ j, ¬ IsUnit ((e 1 : Fin n → R) j) := fun j hj => hprim ⟨j, hj⟩
      let f : (Fin n → R) →ₗ[R] R :=
        e.symm.toLinearMap.comp (Submodule.projectionOnto P Q hPQ)
      have hf : f (e 1 : Fin n → R) = 1 := by
        show e.symm (Submodule.projectionOnto P Q hPQ (e 1 : Fin n → R)) = 1
        rw [Submodule.projectionOnto_apply_left, LinearEquiv.symm_apply_apply]
      rw [LinearMap.pi_apply_eq_sum_univ] at hf
      have hmem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        rw [← hf]
        refine Ideal.sum_mem _ fun j _ => ?_
        rw [smul_eq_mul]
        exact Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 (hnu j))
      exact (IsLocalRing.mem_maximalIdeal _).1 hmem isUnit_one
    · apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact (e 1).2
      · intro x hx
        rw [Submodule.mem_span_singleton]
        refine ⟨e.symm ⟨x, hx⟩, ?_⟩
        have h1 : e (e.symm ⟨x, hx⟩ • (1 : R)) = e.symm ⟨x, hx⟩ • e 1 := map_smul _ _ _
        rw [smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply] at h1
        have h2 := congrArg Subtype.val h1
        exact h2.symm
  · rintro v w ⟨i, hi⟩ ⟨j, hj⟩
    constructor
    · intro h
      have hw : w ∈ Submodule.span R {v} := by
        rw [h]; exact Submodule.mem_span_singleton_self w
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hw
      have haj : a * v j = w j := congrFun ha j
      have hau : IsUnit a := isUnit_of_mul_isUnit_left (haj ▸ hj)
      obtain ⟨u, rfl⟩ := hau
      refine ⟨u, ha, ?_⟩
      intro u' hu'
      apply Units.ext
      have h3 : (u' : R) * v i = (u : R) * v i := by
        have := congrFun (hu'.trans ha.symm) i
        exact this
      exact hi.mul_left_injective h3
    · rintro ⟨u, hu, -⟩
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        refine ⟨(↑u⁻¹ : R), ?_⟩
        rw [← hu, smul_smul, Units.inv_mul, one_smul]
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        exact ⟨u, hu⟩
