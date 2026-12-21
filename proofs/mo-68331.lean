import OMAStatements.S_mo_68331
import Mathlib

-- Problem: Info on Symplectic/Orthogonal groups of Gl(n,R)
-- Upstream: formal-conjectures statements/mo-68331.lean:0 (declaration OMA.S_mo_68331.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMAAux68331

open OMA.S_mo_68331

lemma mem_iso {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {I : Type*} {A : Type*} (q : (I → M) → A) (g : M ≃ₗ[R] M) :
    g ∈ isometries q ↔ ∀ x, q (fun j => g (x j)) = q x := by
  change (fun x => q (fun j => g.symm (x j))) = q ↔ _
  constructor
  · intro h x
    have h2 := congrFun h (fun j => g (x j))
    change q (fun j => g.symm (g (x j))) = q (fun j => g (x j)) at h2
    simp only [LinearEquiv.symm_apply_apply] at h2
    exact h2.symm
  · intro h
    funext x
    change q (fun j => g.symm (x j)) = q x
    have h2 := h (fun j => g.symm (x j))
    simp only [LinearEquiv.apply_symm_apply] at h2
    exact h2.symm

end OMAAux68331

open OMA.S_mo_68331 OMAAux68331 in
theorem OMA.solution : type_of% @OMA.S_mo_68331.main := by
  refine ⟨fun {R} _ {M} _ _ {N} _ _ {I} {A} q => ⟨fun g => mem_iso q g, fun e => ?_⟩,
    fun {R} _ {n} _ _ {I} {A} q => ?_⟩
  · ext h
    rw [Subgroup.mem_map_equiv, mem_iso, mem_iso]
    constructor
    · intro hg y
      have := hg (fun j => e.symm (y j))
      simpa [transport, conjugate] using this
    · intro hh x
      have := hh (fun j => e (x j))
      simpa [transport, conjugate] using this
  · let φ : Matrix.GeneralLinearGroup n R ≃* ((n → R) ≃ₗ[R] (n → R)) :=
      (Matrix.GeneralLinearGroup.toLin).trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R))
    have hφ : ∀ g v, φ g v = (↑g : Matrix n n R).mulVec v := by
      intro g v
      simp [φ]
    refine ⟨(isometries (R := R) q).map φ.symm.toMonoidHom, fun g => ?_,
      ⟨(φ.symm.subgroupMap (isometries (R := R) q)).symm⟩⟩
    rw [Subgroup.mem_map_equiv, mem_iso]
    simp only [MulEquiv.symm_symm, hφ]
