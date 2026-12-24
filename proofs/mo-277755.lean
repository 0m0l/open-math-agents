import OMAStatements.S_mo_277755

/-!
Source: https://mathoverflow.net/questions/277755
Credit: @Kay0k1

Finite discrete degree-zero model: functions on any set pullback are exactly families of functions on products of matching fibers. No higher etale spectral sequence.
-/

open OMA.S_mo_277755

theorem OMA.solution : type_of% @OMA.S_mo_277755.main := by
  intro X Y S R f g
  refine ⟨⟨fun a _ x y => a ⟨(x.val,y.val), x.property.trans y.property.symm⟩,
    fun b p => b (f p.val.1) ⟨p.val.1,rfl⟩ ⟨p.val.2,p.property.symm⟩, ?_, ?_⟩⟩
  · intro a; rfl
  · intro b; funext s x y
    obtain ⟨x,rfl⟩ := x
    rfl
