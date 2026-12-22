import OMAStatements.S_mo_247926
import Mathlib
open OMA.S_mo_247926
theorem OMA.solution : type_of% @OMA.S_mo_247926.main := by
  intro k _ A B _ _ _ _ f p
  have hq : SquareZero (TrivSqZeroExt.fstHom k k k) := ⟨fun x => ⟨.inl x, rfl⟩, fun x y hx hy => by
    change x.fst = 0 at hx; change y.fst = 0 at hy; ext <;> simp [hx, hy]⟩
  exact ⟨fun h u v huv => Subtype.ext (congrArg (·.1) ((h _ _ _ hq _ p (differential f p v).2).elim ⟨u.1, u.2, congrArg Subtype.val huv⟩ ⟨v.1, v.2, rfl⟩)), fun h v => let ⟨l⟩ := h _ _ _ hq v.1 p v.2; ⟨⟨l.1, l.2.1⟩, Subtype.ext l.2.2⟩⟩
