import OMAStatements.S_mo_446683

open OMA.S_mo_446683
open TensorProduct

namespace OMA.P_mo_446683

lemma b1 {A : Type} [Ring A] [Algebra ℂ A] (x y : A) :
    hochschildB1 A (x ⊗ₜ[ℂ] y) = x*y-y*x := by
  simp [hochschildB1]

lemma b2 {A : Type} [Ring A] [Algebra ℂ A] (x y z : A) :
    hochschildB2 A ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
    (x*y) ⊗ₜ[ℂ] z - x ⊗ₜ[ℂ] (y*z) + (z*x) ⊗ₜ[ℂ] y := by
  simp [hochschildB2]

end OMA.P_mo_446683

open OMA.P_mo_446683

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_446683.main := by
  classical
  intro V _ _ A _ _ e hm hz
  let π := (LinearMap.range (hochschildB2 A)).mkQ
  have hπ : ∀ t, π (hochschildB2 A t) = 0 := by
    intro t
    change hochschildB2 A t ∈ LinearMap.ker π
    rw [Submodule.ker_mkQ]
    exact ⟨t, rfl⟩
  have rel (u x y : A) (hu : u*x = x) :
      π (x ⊗ₜ[ℂ] y) = π (u ⊗ₜ[ℂ] (x*y)) - π ((y*u) ⊗ₜ[ℂ] x) := by
    have h := hπ ((u ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y)
    rw [b2, hu, map_add, map_sub] at h
    apply sub_eq_zero.mp
    calc
      _ = _ := by abel
      _ = 0 := h
  have hkill : hochschildB1 A ∘ₗ hochschildB2 A = 0 := by
    apply TensorProduct.ext_threefold
    intro x y z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, b2, map_add, map_sub, b1, mul_assoc]
    abel
  constructor
  · intro ac
    let F := e.constr ℂ (fun i => π (e ⟨i.1, i.1, Quiver.Path.nil⟩ ⊗ₜ[ℂ] e i))
    have hF (a b : V) (p : Quiver.Path a b) :
        F (e ⟨a,b,p⟩) = π (e ⟨a,a,Quiver.Path.nil⟩ ⊗ₜ[ℂ] e ⟨a,b,p⟩) := by
      exact Module.Basis.constr_basis e ℂ _ ⟨a,b,p⟩
    have hfac : π = F ∘ₗ hochschildB1 A := by
      apply (e.tensorProduct e).ext
      rintro ⟨⟨a,b,p⟩,⟨c,d,q⟩⟩
      simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, b1, map_sub]
      have hp := hm a a b Quiver.Path.nil p
      rw [Quiver.Path.nil_comp] at hp
      have hq := hm c c d Quiver.Path.nil q
      rw [Quiver.Path.nil_comp] at hq
      by_cases hda : d = a
      · subst d
        by_cases hbc : b = c
        · subst c
          have hl := ac a (p.comp q)
          rw [Quiver.Path.length_comp] at hl
          have hp0 : p.length = 0 := by omega
          have hq0 : q.length = 0 := by omega
          have hab := p.eq_of_length_zero hp0
          subst b
          rw [Quiver.Path.eq_nil_of_length_zero p hp0, Quiver.Path.eq_nil_of_length_zero q hq0]
          rw [sub_self]
          have hv := hπ ((e ⟨a,a,Quiver.Path.nil⟩ ⊗ₜ[ℂ] e ⟨a,a,Quiver.Path.nil⟩) ⊗ₜ[ℂ] e ⟨a,a,Quiver.Path.nil⟩)
          simp [b2, hm, Quiver.Path.comp_nil] at hv
          exact hv
        · have h := rel _ _ (e ⟨c,a,q⟩) hp
          have h' := rel _ _ (e ⟨a,b,p⟩) hq
          rw [hz _ _ _ _ _ _ hbc, hm, Quiver.Path.comp_nil, tmul_zero, map_zero, zero_sub] at h
          rw [hm, hz _ _ _ _ _ _ hbc, zero_tmul, map_zero, sub_zero] at h'
          rw [hz _ _ _ _ _ _ hbc, hm, map_zero, zero_sub, hF, h, h']
      · have h := rel _ _ (e ⟨c,d,q⟩) hp
        rw [hz _ _ _ _ _ _ hda, zero_tmul, map_zero, sub_zero] at h
        rw [hz _ _ _ _ _ _ hda, map_zero, sub_zero, h]
        by_cases hbc : b = c
        · subst c
          rw [hm, hF]
        · rw [hz _ _ _ _ _ _ hbc, tmul_zero, map_zero, map_zero]
    apply le_antisymm
    · intro t ht
      have ht' := LinearMap.mem_ker.mp ht
      have h : π t = 0 := by rw [hfac, LinearMap.comp_apply, ht', map_zero]
      change t ∈ LinearMap.ker π at h
      rwa [Submodule.ker_mkQ] at h
    · rintro t ⟨s,rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hkill s)
  · intro heq v p
    let φ := (e.tensorProduct e).constr ℂ
      (fun ij => if ij.1.2.1 = ij.2.1 ∧ ij.2.2.1 = ij.1.1 then
        (ij.2.2.2.length : ℂ) else 0)
    have hφ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d) :
        φ (e ⟨a,b,p⟩ ⊗ₜ[ℂ] e ⟨c,d,q⟩) =
        (if b = c ∧ d = a then (q.length : ℂ) else 0) := by
      rw [← Module.Basis.tensorProduct_apply]
      exact Module.Basis.constr_basis (e.tensorProduct e) ℂ _ (⟨a,b,p⟩,⟨c,d,q⟩)
    have hzero : φ ∘ₗ hochschildB2 A = 0 := by
      apply ((e.tensorProduct e).tensorProduct e).ext
      rintro ⟨⟨⟨a,b,x⟩,⟨c,d,y⟩⟩,⟨f,g,z⟩⟩
      simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        b2, map_add, map_sub]
      by_cases hbc : b = c <;> by_cases hdf : d = f <;> by_cases hga : g = a
      all_goals
        try subst c
        try subst f
        try subst g
        simp [hm, hz, hφ, *, Quiver.Path.length_comp, Nat.cast_add]
    have hc : e ⟨v,v,Quiver.Path.nil⟩ ⊗ₜ[ℂ] e ⟨v,v,p⟩ ∈ LinearMap.ker (hochschildB1 A) := by
      simp [LinearMap.mem_ker, b1, hm, Quiver.Path.nil_comp, Quiver.Path.comp_nil]
    rw [heq] at hc
    obtain ⟨t, ht⟩ := hc
    have h := LinearMap.congr_fun hzero t
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, ht, hφ, and_self, if_true] at h
    exact_mod_cast h
