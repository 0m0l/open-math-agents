import OMAStatements.S_mo_373299

namespace OMA.S_mo_373299

open Finset

private theorem mem_step {m : Fin 6 → Fin 6} {S : Finset (Fin 6)} {x : Fin 6} :
    x ∈ step m S ↔ x ∈ S ∨ m x ∈ S := by
  simp [step]

private theorem paired_iff {m : Fin 6 → Fin 6} (hm : IsPM m) (x y : Fin 6) :
    m x = y ↔ x = m y := by
  constructor
  · intro h
    rw [← h, (hm x).1]
  · intro h
    rw [h, (hm y).1]

private theorem first_step (m : Fin 6 → Fin 6) (hm : IsPM m) :
    step m {0} = {0, m 0} := by
  ext x
  simp only [mem_step, mem_singleton, mem_insert, paired_iff hm]

private theorem third_step (m₁ m₂ m₃ : Fin 6 → Fin 6)
    (h₁ : IsPM m₁) (h₂ : IsPM m₂) (h₃ : IsPM m₃)
    (h₁₂ : ∀ x, m₁ x ≠ m₂ x) (h₂₃ : ∀ x, m₂ x ≠ m₃ x) :
    step m₃ (step m₂ (step m₁ {0})) = univ := by
  let a := m₁ 0
  let b := m₂ 0
  let c := m₂ a
  let S := step m₂ (step m₁ {0})
  have hS : S = {0, a, b, c} := by
    ext x
    change x ∈ step m₂ (step m₁ {0}) ↔ _
    simp only [first_step m₁ h₁, mem_step, mem_insert, mem_singleton, paired_iff h₂, a, b, c, or_assoc]
  have ha : a ≠ 0 := (h₁ 0).2
  have hb : b ≠ 0 := (h₂ 0).2
  have hab : a ≠ b := h₁₂ 0
  have hca : c ≠ a := (h₂ a).2
  have hcb : c ≠ b := by
    intro h
    apply ha
    exact (paired_iff h₂ a b).mp h |>.trans (h₂ 0).1
  have hc : c ≠ 0 := fun h => hab ((paired_iff h₂ a 0).mp h)
  have hcard : S.card = 4 := by
    simp [hS, card_insert_of_notMem, mem_insert, mem_singleton, ha.symm, hb.symm,
      hab, hca.symm, hcb.symm, hc.symm]
  let T := Sᶜ
  have ht : T.card = 2 := by
    rw [show T = Sᶜ from rfl, card_compl, Fintype.card_fin, hcard]
  have hClosed (x : Fin 6) : m₂ x ∈ S ↔ x ∈ S := by
    change m₂ x ∈ step m₂ (step m₁ {0}) ↔ x ∈ step m₂ (step m₁ {0})
    simp only [mem_step, (h₂ x).1, or_comm]
  change step m₃ S = univ
  apply eq_univ_iff_forall.mpr
  intro x
  rw [mem_step]
  by_cases hx : x ∈ S
  · exact Or.inl hx
  · right
    by_contra! hm
    have hthree : ({x, m₂ x, m₃ x} : Finset (Fin 6)) ⊆ T := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      change y ∈ Sᶜ
      rw [mem_compl]
      rcases hy with rfl | rfl | rfl
      · exact hx
      · exact fun h => hx ((hClosed x).mp h)
      · exact hm
    have hct : ({x, m₂ x, m₃ x} : Finset (Fin 6)).card = 3 := by
      simp [card_insert_of_notMem, mem_insert, mem_singleton, (h₂ x).2.symm, (h₃ x).2.symm, h₂₃ x]
    have h := card_le_card hthree
    rw [hct,ht] at h
    omega

private def w₁ : Fin 6 → Fin 6 := ![1,0,4,5,2,3]
private def w₂ : Fin 6 → Fin 6 := ![2,3,0,1,5,4]
private def w₃ : Fin 6 → Fin 6 := ![3,4,5,0,1,2]

end OMA.S_mo_373299

open Finset OMA.S_mo_373299 in
theorem OMA.solution : type_of% @OMA.S_mo_373299.main := by
  constructor
  · intro m₁ m₂ m₃ h₁ h₂ h₃ h₁₂ _ h₂₃
    exact third_step m₁ m₂ m₃ h₁ h₂ h₃ h₁₂ h₂₃
  · have h₁ : IsPM w₁ := by unfold IsPM; decide
    have h₂ : IsPM w₂ := by unfold IsPM; decide
    have h₃ : IsPM w₃ := by unfold IsPM; decide
    have h₁₂ : ∀ x, w₁ x ≠ w₂ x := by decide
    have h₁₃ : ∀ x, w₁ x ≠ w₃ x := by decide
    have h₂₃ : ∀ x, w₂ x ≠ w₃ x := by decide
    exact ⟨w₁,w₂,w₃,h₁,h₂,h₃,h₁₂,h₁₃,h₂₃,by decide, third_step w₁ w₂ w₃ h₁ h₂ h₃ h₁₂ h₂₃⟩
