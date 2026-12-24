import OMAReductions.R_Erdos422_erdos_422_R2

-- Step Erdos422.erdos_422.R2.H3: for each f, a nonempty set of positive naturals in which every element has a larger element is infinite.

namespace OMAHelp_e422

theorem inf_of_next {β : Type*} (S : Set β) (f : β → ℕ) (h0 : ∃ x, x ∈ S)
    (hs : ∀ x ∈ S, ∃ y ∈ S, f x < f y) : S.Infinite := by
  intro hfin
  obtain ⟨x, hx⟩ := h0
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hfin.toFinset f ⟨x, hfin.mem_toFinset.2 hx⟩
  obtain ⟨y, hy, hlt⟩ := hs m (hfin.mem_toFinset.1 hm)
  exact absurd (hmax y (hfin.mem_toFinset.2 hy)) (not_le.2 hlt)

end OMAHelp_e422

open OMAHelp_e422 in
theorem OMA.solution : OMA.R_Erdos422_erdos_422_R2.H3 := by
  intro h1 h2 f hf
  refine inf_of_next _ (fun n : ℕ+ => (n : ℕ)) (h1 f hf) ?_
  intro n hn
  obtain ⟨m, hm, hlt⟩ := h2 f hf n hn
  exact ⟨m, hm, (PNat.coe_lt_coe _ _).2 hlt⟩
