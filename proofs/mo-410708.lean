import OMAStatements.S_mo_410708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410708.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H S _ L _ Sel loc fine
    have h : ∀ x : H, x ∈ fine ↔ x ∈ Sel ∧ ∀ v : S, loc v x = 0 := by
      intro x
      simp [fine, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
    refine ⟨inf_le_left, h, (Pi.addMonoidHom loc).comp Sel.subtype, ?_⟩
    intro x
    rw [h, AddMonoidHom.mem_ker]
    exact ⟨fun hx => ⟨x.2, fun v => congrFun hx v⟩, fun hx => funext hx.2⟩
  · intro M N _ _ f p m hf h
    refine ⟨?_, ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      rw [← map_nsmul, h, map_zero]
    · intro _
      exact Finite.of_surjective f hf
  · intro M N _ _ D _ i f h
    refine ⟨QuotientAddGroup.lift i.range f ?_, fun y => rfl⟩
    rintro _ ⟨x, rfl⟩
    exact h x
  · intro p hp G
    have : Fact p.Prime := ⟨hp⟩
    have hc : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = p * (p - 1) ^ 2 * (p + 1) := by
      rw [Matrix.card_GL_field]
      simp [Fin.prod_univ_two, ZMod.card]
      have h1 : 1 ≤ p := hp.one_lt.le
      have h2 : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
      have h3 : 1 ≤ p ^ 2 := h1.trans h2
      zify [h1, h2, h3]
      ring
    have hd := Subgroup.card_subgroup_dvd_card G
    rw [hc] at hd
    refine ⟨hd, Nat.le_of_dvd ?_ hd⟩
    rw [← hc]
    exact Nat.card_pos
