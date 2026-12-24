import OMAStatements.S_mo_162210
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162210.main := by
  intro 𝕜 A B C _ _ _ _ _ _ _ _ _ _ i q hi hq hex
  set K : Submodule 𝕜 B := LinearMap.ker (q : B →ₗ[𝕜] C) with hK
  have hKc : IsClosed (K : Set B) := q.isClosed_ker
  have : CompleteSpace K := hKc.completeSpace_coe
  have hqi : ∀ a, q (i a) = 0 := fun a => (hex (i a)).mpr ⟨a, rfl⟩
  let r : Kᗮ →L[𝕜] C := q.comp Kᗮ.subtypeL
  have hr_inj : (r : Kᗮ →ₗ[𝕜] C).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : (x : B) ∈ K := by
      change q x = 0
      exact hx
    have h2 : (x : B) ∈ Kᗮ := x.2
    have := Submodule.inf_orthogonal_eq_bot K
    have h3 : (x : B) ∈ K ⊓ Kᗮ := ⟨h1, h2⟩
    rw [this, Submodule.mem_bot] at h3
    exact Subtype.ext h3
  have hr_surj : (r : Kᗮ →ₗ[𝕜] C).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    obtain ⟨b, rfl⟩ := hq c
    obtain ⟨y, hy, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal b
    refine ⟨⟨z, hz⟩, ?_⟩
    change q z = q (y + z)
    have hy' : q y = 0 := hy
    rw [map_add, hy', zero_add]
  let φ := ContinuousLinearEquiv.ofBijective r hr_inj hr_surj
  let s : C →L[𝕜] B := Kᗮ.subtypeL.comp φ.symm.toContinuousLinearMap
  have hs : ∀ c, q (s c) = c := by
    intro c
    have : r (φ.symm c) = c := φ.apply_symm_apply c
    exact this
  let E : A × C →L[𝕜] B := i.coprod s
  have hE : ∀ a c, E (a, c) = i a + s c := fun a c => rfl
  have hE_inj : (E : A × C →ₗ[𝕜] B).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a, c⟩ h
    change E (a, c) = 0 at h
    rw [hE] at h
    have hc : c = 0 := by
      have := congrArg q h
      rw [map_add, hqi, hs, zero_add, map_zero] at this
      exact this
    subst hc
    rw [map_zero, add_zero] at h
    have ha : a = 0 := hi (by rw [h, map_zero])
    rw [ha]; rfl
  have hE_surj : (E : A × C →ₗ[𝕜] B).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro b
    have : q (b - s (q b)) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨a, ha⟩ := (hex _).mp this
    refine ⟨(a, q b), ?_⟩
    change E (a, q b) = b
    rw [hE, ha, sub_add_cancel]
  refine ⟨ContinuousLinearEquiv.ofBijective E hE_inj hE_surj, ?_, ?_⟩
  · intro a
    change E (a, 0) = i a
    rw [hE, map_zero, add_zero]
  · rintro ⟨a, c⟩
    change q (E (a, c)) = c
    rw [hE, map_add, hqi, hs, zero_add]
