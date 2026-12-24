import OMAStatements.S_mo_475173
import Mathlib.GroupTheory.GroupExtension.Basic

open OMA.S_mo_475173

theorem OMA.solution : type_of% @OMA.S_mo_475173.main := by
  intro G H _ _ k φ
  constructor
  · rintro ⟨ψ, f, hψ, rfl⟩
    let F := FreeGroup (Fin k)
    let s : F →* G := FreeGroup.lift (fun i => (hψ (FreeGroup.of i)).choose)
    have hs : Function.RightInverse s ψ := by
      intro x
      change (ψ.comp s) x = x
      calc
        (ψ.comp s) x = FreeGroup.lift FreeGroup.of x := by
          apply FreeGroup.lift_unique
          intro i
          simpa only [MonoidHom.comp_apply, s, FreeGroup.lift_apply_of] using
            (hψ (FreeGroup.of i)).choose_spec
        _ = x := FreeGroup.lift_of_apply x
    let S : GroupExtension ψ.ker G F :=
      { inl := ψ.ker.subtype
        rightHom := ψ
        inl_injective := ψ.ker.subtype_injective
        range_inl_eq_ker_rightHom := ψ.ker.range_subtype
        rightHom_surjective := hψ }
    let σ : S.Splitting := ⟨s, hs⟩
    let E := σ.semidirectProductToGroupExtensionEquiv
    refine ⟨ψ.ker, ψ.normal_ker, σ.conjAct, E.toMulEquiv.symm, ?_, ?_⟩
    · intro g hg
      change f (ψ g) = 1
      rw [MonoidHom.mem_ker.mp hg, map_one]
    · intro g
      have h := E.symm.rightHom_map g
      change (E.toMulEquiv.symm g).right = ψ g at h
      change ψ g = 1 ↔ (E.toMulEquiv.symm g).right = 1
      rw [h]
  · rintro ⟨N, _, act, e, hN, hker⟩
    let F := FreeGroup (Fin k)
    let ψ : G →* F := SemidirectProduct.rightHom.comp e.toMonoidHom
    let s : F →* G := e.symm.toMonoidHom.comp SemidirectProduct.inr
    have hs : Function.RightInverse s ψ := by
      intro x
      change (e (e.symm (SemidirectProduct.inr x))).right = x
      rw [e.apply_symm_apply, SemidirectProduct.right_inr]
    refine ⟨ψ, φ.comp s, hs.surjective, ?_⟩
    apply MonoidHom.ext
    intro g
    have hm : g * (s (ψ g))⁻¹ ∈ N := by
      apply (hker _).2
      change ψ (g * (s (ψ g))⁻¹) = 1
      rw [map_mul, map_inv, hs (ψ g), mul_inv_cancel]
    have heq := MonoidHom.mem_ker.mp (hN hm)
    rw [map_mul, map_inv, mul_inv_eq_one] at heq
    exact heq
