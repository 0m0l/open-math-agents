import OMAStatements.S_mo_130120
import Mathlib

-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Alternative proof by @makai891124-prog, using the pigeonhole principle on pairs.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130120.main) := by
  rintro ⟨f,h⟩
  let V := Fin (f 2 + 2)
  obtain ⟨c,hc⟩ := h 2 {p : V × V // p.1 ≠ p.2} V
    (fun p w => w = p.val.1 ∨ w = p.val.2)
    (fun p => by
      change 2 ≤ ({p.val.1,p.val.2} : Set V).ncard ∧ _
      have e := Set.ncard_pair p.property
      exact ⟨e.ge,e.le⟩)
    (fun w => by
      obtain ⟨x,hx⟩ := exists_ne w
      exact ⟨⟨(x,w),hx⟩,Or.inr rfl⟩)
  obtain ⟨x,y,hxy,e⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp [V])
  obtain ⟨u,v,hu,hv,ne⟩ := hc ⟨(x,y),hxy⟩
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> exact ne (by simp [e])
