import OMAStatements.S_mo_442876
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_442876

def yonedaEquiv' (S : SiteWithPt) (U : S.Obj) (F : PSh S) :
    Equiv (PShHom (yoneda S U) F) (F.val U) where
  toFun α := α.app U (S.id U)
  invFun x := ⟨fun _ f => F.res f x, fun f g => F.res_comp f g x⟩
  left_inv α := by
    rcases α with ⟨app, nat⟩
    show PShHom.mk _ _ = PShHom.mk _ _
    congr 1
    funext V f
    have h := nat f (S.id U)
    simp only [yoneda] at h
    have e : S.comp (U := V) f (S.id U) = f := S.comp_id (U := V) f
    rw [e] at h
    exact h.symm
  right_inv x := F.res_id x

theorem sol442876 : type_of% @main := by
  refine ⟨fun S U F => ⟨yonedaEquiv' S U F⟩, ?_, ?_, ?_⟩
  · intro S D U X Y
    exact ⟨⟨(D.tensorAdj _ X Y).trans (yonedaEquiv' S U _)⟩,
      ⟨(D.cotensorAdj _ X Y).trans (yonedaEquiv' S U _)⟩, ⟨D.globalEquiv X Y⟩⟩
  · intro S D U b
    exact ⟨b, rfl⟩
  · refine ⟨fun h => (by cases h), ⟨false, true, Bool.false_ne_true⟩, ⟨false, true, Bool.false_ne_true⟩, ?_⟩
    intro h
    obtain ⟨a, ha⟩ := h true
    exact Bool.false_ne_true ha

end OMA.S_mo_442876

theorem OMA.solution : type_of% @OMA.S_mo_442876.main := OMA.S_mo_442876.sol442876
