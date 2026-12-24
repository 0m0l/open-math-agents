import OMAStatements.S_mo_204254
import Mathlib

-- Problem: mo-204254
-- Upstream: https://mathoverflow.net/questions/204254
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_204254

def Triangle (G : SimpleGraph (Fin 6)) : Prop :=
  ∃ f : Fin 3 ↪ Fin 6, ∀ u v, (⊤ : SimpleGraph (Fin 3)).Adj u v → G.Adj (f u) (f v)

lemma triangle {G : SimpleGraph (Fin 6)} {a b c : Fin 6}
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : Triangle G := by
  let f : Fin 3 → Fin 6 := ![a,b,c]
  have h : ∀ i j, i ≠ j → G.Adj (f i) (f j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, ab, ac, bc, ab.symm, ac.symm, bc.symm]
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact (h i j ne).ne e
  exact ⟨⟨f, inj⟩, h⟩

lemma star (G : SimpleGraph (Fin 6)) (s : Finset (Fin 6)) (hs : 3 ≤ s.card)
    (adj : ∀ x ∈ s, G.Adj 0 x) : Triangle G ∨ Triangle Gᶜ := by
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ ↥s) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hs)
  let g : Fin 3 ↪ Fin 6 := f.trans (Function.Embedding.subtype _)
  by_cases h : ∃ i j, G.Adj (g i) (g j)
  · obtain ⟨i,j,e⟩ := h
    exact Or.inl (triangle (adj _ (f i).property) (adj _ (f j).property) e)
  · exact Or.inr ⟨g, fun i j ne => ⟨g.injective.ne ne, fun e => h ⟨i,j,e⟩⟩⟩

end OMA.Aux_mo_204254

open OMA.Aux_mo_204254 in
theorem OMA.solution : type_of% @OMA.S_mo_204254.main := by
  classical
  constructor
  · intro V W₁ W₂ F₁ F₂ G H le arr red _
    rcases arr (F₁ ⊓ red) inf_le_left with ⟨f,h⟩ | ⟨f,h⟩
    · exact Or.inl ⟨f, fun i j e => (h i j e).2⟩
    · refine Or.inr ⟨f, ?_⟩
      intro i j e
      obtain ⟨a,b⟩ := h i j e
      exact ⟨le a, fun r => b ⟨a,r⟩⟩
  · intro red _
    change Triangle red ∨ Triangle redᶜ
    let s := (Finset.univ : Finset (Fin 6)).erase 0
    have count := Finset.card_filter_add_card_filter_not (s := s) (red.Adj 0)
    have size : s.card = 5 := by simp [s]
    by_cases h : 3 ≤ (s.filter (red.Adj 0)).card
    · exact star red _ h fun _ hx => (Finset.mem_filter.mp hx).2
    · have k : 3 ≤ (s.filter fun x => ¬ red.Adj 0 x).card := by omega
      have t := star redᶜ _ k fun x hx => by
        obtain ⟨m,n⟩ := Finset.mem_filter.mp hx
        exact ⟨(Finset.mem_erase.mp m).1.symm, n⟩
      rw [compl_compl] at t
      exact t.symm
