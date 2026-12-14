import OMAReductions.R_oeis_a288760_R1_H3_R1

open OMA.S_oeis_a288760

namespace SymPairs

theorem ordered (t : Finset ℚ) (ht : t ⊆ S 5) :
    (((t ×ˢ t).biUnion (fun p => {p.1+p.2,p.1-p.2,p.1*p.2,p.1/p.2})).filter fun q => 0 ≤ q) =
      ((t ×ˢ t).filter fun p => p.1 ≤ p.2).biUnion
       (fun p => {p.1+p.2,p.2-p.1,p.1*p.2,p.1/p.2,p.2/p.1}) := by
  have pos : ∀ q ∈ t, 0 ≤ q := by
    intro q hq
    have h := ht hq
    rw [show 5 = 4+1 by rfl, S] at h
    exact (Finset.mem_filter.mp h).2
  ext q
  simp only [Finset.mem_filter, Finset.mem_biUnion, Prod.exists, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x,y,⟨hx,hy⟩,h⟩,hq⟩
    rcases le_total x y with hxy|hyx
    · refine ⟨x,y,⟨⟨hx,hy⟩,hxy⟩,?_⟩
      rcases h with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · refine ⟨y,x,⟨⟨hy,hx⟩,hyx⟩,?_⟩
      rw [add_comm y x, mul_comm y x]
      tauto
  · rintro ⟨x,y,⟨⟨hx,hy⟩,hxy⟩,h⟩
    have X := pos x hx
    have Y := pos y hy
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact ⟨⟨x,y,⟨hx,hy⟩,by tauto⟩, add_nonneg X Y⟩
    · exact ⟨⟨y,x,⟨hy,hx⟩,by tauto⟩, sub_nonneg.mpr hxy⟩
    · exact ⟨⟨x,y,⟨hx,hy⟩,by tauto⟩, mul_nonneg X Y⟩
    · exact ⟨⟨x,y,⟨hx,hy⟩,by tauto⟩, div_nonneg X Y⟩
    · exact ⟨⟨y,x,⟨hy,hx⟩,by tauto⟩, div_nonneg Y X⟩
end SymPairs

theorem OMA.solution : OMA.R_oeis_a288760_R1_H3_R1.H2 := SymPairs.ordered
