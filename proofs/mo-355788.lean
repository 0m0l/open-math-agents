import OMAStatements.S_mo_355788
import Mathlib.GroupTheory.GroupAction.ConjAct

open OMA.S_mo_355788

namespace OMA.P_mo_355788

variable {G : Type*} [Group G]

lemma aut_ext (f g : MulAut (Abelianization G))
    (h : ∀ x : G, f (Abelianization.of x) = g (Abelianization.of x)) : f = g := by
  apply MulEquiv.ext
  intro z
  exact QuotientGroup.induction_on z h

def abelianize (e : MulAut G) : MulAut (Abelianization G) where
  toFun := Abelianization.map e.toMonoidHom
  invFun := Abelianization.map e.symm.toMonoidHom
  left_inv z := by
    refine QuotientGroup.induction_on z fun x => ?_
    change Abelianization.of (e.symm (e x)) = Abelianization.of x
    rw [e.symm_apply_apply]
  right_inv z := by
    refine QuotientGroup.induction_on z fun x => ?_
    change Abelianization.of (e (e.symm x)) = Abelianization.of x
    rw [e.apply_symm_apply]
  map_mul' := (Abelianization.map e.toMonoidHom).map_mul

lemma abelianize_of (e : MulAut G) (x : G) :
    abelianize e (Abelianization.of x) = Abelianization.of (e x) := rfl

def abelianizeHom : MulAut G →* MulAut (Abelianization G) where
  toFun := abelianize
  map_one' := by
    apply aut_ext
    intro x
    rfl
  map_mul' e f := by
    apply aut_ext
    intro x
    rfl

end OMA.P_mo_355788

open OMA.P_mo_355788

theorem OMA.solution : type_of% @OMA.S_mo_355788.main := by
  intro F π _ _ φ hφ
  let a : F →* MulAut (Abelianization φ.ker) := abelianizeHom.comp MulAut.conjNormal
  have ha (x : F) (k : φ.ker) :
      a x (Abelianization.of k) = Abelianization.of (MulAut.conjNormal x k) := rfl
  have hker : φ.ker ≤ a.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    apply aut_ext
    intro k
    let l : φ.ker := ⟨x, hx⟩
    change a (l : F) (Abelianization.of k) = (1 : MulAut (Abelianization φ.ker)) _
    rw [ha, MulAut.conjNormal_val, MulAut.conj_apply, MulAut.one_apply,
      map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  let e := QuotientGroup.liftEquiv φ.ker hφ rfl
  let ρ := (QuotientGroup.lift φ.ker a hker).comp e.symm.toMonoidHom
  have hρ (x : F) : ρ (φ x) = a x := by
    have he : e (QuotientGroup.mk x) = φ x := rfl
    change QuotientGroup.lift φ.ker a hker (e.symm (φ x)) = a x
    rw [← he, e.symm_apply_apply]
    rfl
  refine ⟨ρ, ?_, ?_⟩
  · intro x k
    rw [hρ, ha]
    rfl
  · intro σ hσ
    apply MonoidHom.ext
    intro p
    obtain ⟨x, rfl⟩ := hφ p
    rw [hρ]
    apply aut_ext
    intro k
    rw [hσ, ha]
    rfl
