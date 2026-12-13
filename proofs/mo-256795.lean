import OMAStatements.S_mo_256795

-- A Kripke countermodel, as the Heyting algebra of lower sets of the poset with a top `r`
-- above three incomparable points `w1, w2, w3`: A is `{w3}`, B is `{w1}`, C is `{w2}`.
-- Then `¬A = {w1, w2} ≤ B ⊔ C`, but `r` is in neither `¬A ⇨ B` nor `¬A ⇨ C`.

namespace OMA.P_mo_256795

inductive W
  | r
  | w1
  | w2
  | w3
  deriving DecidableEq

instance : PartialOrder W where
  le x y := x = y ∨ y = W.r
  le_refl x := Or.inl rfl
  le_trans := by aesop
  le_antisymm := by aesop

theorem le_iff (x y : W) : x ≤ y ↔ x = y ∨ y = W.r := Iff.rfl

theorem mem_himp (s t : LowerSet W) (x : W) :
    x ∈ s ⇨ t ↔ ∀ y, y ≤ x → y ∈ s → y ∈ t := by
  constructor
  · intro h y hy hs
    have h1 : LowerSet.Iic x ≤ s ⇨ t := (LowerSet.Iic_le).2 h
    rw [le_himp_iff] at h1
    exact h1 ⟨(LowerSet.mem_Iic_iff).2 hy, hs⟩
  · intro h
    have h1 : LowerSet.Iic x ⊓ s ≤ t := by
      intro y hy
      exact h y hy.1 hy.2
    rw [← le_himp_iff] at h1
    exact (LowerSet.Iic_le).1 h1

theorem mem_Iic (x y : W) : y ∈ LowerSet.Iic x ↔ y ≤ x := LowerSet.mem_Iic_iff

end OMA.P_mo_256795

open OMA.P_mo_256795 in
theorem OMA.solution : type_of% @OMA.S_mo_256795.main := by
  intro h
  have hk := h (LowerSet W) (LowerSet.Iic W.w3) (LowerSet.Iic W.w1) (LowerSet.Iic W.w2)
  have hr : W.r ∈ ((LowerSet.Iic W.w3)ᶜ ⇨ LowerSet.Iic W.w1 ⊔ LowerSet.Iic W.w2) ⇨
      ((LowerSet.Iic W.w3)ᶜ ⇨ LowerSet.Iic W.w1) ⊔ ((LowerSet.Iic W.w3)ᶜ ⇨ LowerSet.Iic W.w2) := by
    rw [hk]
    trivial
  have hna : ∀ y, y ∈ (LowerSet.Iic W.w3)ᶜ ↔ y = W.w1 ∨ y = W.w2 := by
    intro y
    rw [← himp_bot, mem_himp]
    cases y <;> simp [le_iff]
  rw [mem_himp] at hr
  have hp := hr W.r (Or.inl rfl) (by
    rw [mem_himp]
    intro y _ hy
    rcases (hna y).1 hy with rfl | rfl
    · exact Or.inl ((mem_Iic _ _).2 (Or.inl rfl))
    · exact Or.inr ((mem_Iic _ _).2 (Or.inl rfl)))
  rcases hp with hp | hp
  · have := (mem_himp _ _ _).1 hp W.w2 (Or.inr rfl) ((hna _).2 (Or.inr rfl))
    rw [mem_Iic, le_iff] at this
    simp at this
  · have := (mem_himp _ _ _).1 hp W.w1 (Or.inr rfl) ((hna _).2 (Or.inl rfl))
    rw [mem_Iic, le_iff] at this
    simp at this
