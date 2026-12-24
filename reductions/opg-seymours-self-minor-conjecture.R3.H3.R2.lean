import OMAReductions.R_opg_seymours_self_minor_conjecture_R3

-- Reduction opg-seymours-self-minor-conjecture.R3.H3.R2 of step opg-seymours-self-minor-conjecture.R3.H3
-- Credit: @para1lel

/-! A single infinite bounded-treedepth induced subgraph with finitely many external
neighborhoods can shift internally while fixing its entire complement. The finite-forest
ordering used for this shift is Higman's lemma. -/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R2

open OMA.S_opg_seymours_self_minor_conjecture

/-- A bounded elimination forest and finitely many distinct rows across the cut suffice. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (S : Set V), S.Infinite →
    (∃ (h : ℕ) (a : S ↪ List ℕ), (∀ v, (a v).length ≤ h) ∧
      ∀ ⦃u v : S⦄, G.Adj u.val v.val → a u <+: a v ∨ a v <+: a u) →
    (Set.range (fun u : S => {v : ↥(Sᶜ : Set V) | G.Adj u.val v.val})).Finite →
    ∃ f : G ↪g G, ¬ Function.Surjective f ∧ ∀ v ∉ S, f v = v

/-- Every infinite bounded-treedepth region of a remaining graph has infinitely many
distinct external neighborhoods. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ v, (G.neighborSet v).Infinite) →
    (∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (¬∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) →
      (∃ i j, G.Adj (r i) (r j) ∧ ¬G.Adj (r (i+1)) (r (j+1))) ∨
      (∃ i x, x ∉ Set.range r ∧ G.Adj (r (i+1)) x ∧ ¬G.Adj (r (i+2)) x)) →
    (∀ S : Set V, S.Infinite → ∀ (h : ℕ) (a : S ↪ List ℕ), (∀ v, (a v).length ≤ h) →
      (∀ ⦃u v : S⦄, G.Adj u.val v.val → a u <+: a v ∨ a v <+: a u) →
      (Set.range (fun u : S => {v : ↥(Sᶜ : Set V) | G.Adj u.val v.val})).Infinite) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3.H3 := by
  classical
  intro h₁ h₂ V _ _ G conn degree ray cover clique shifts
  by_contra hn
  apply hn (h₂ V G conn degree ray cover clique shifts ?_)
  intro S hs h a bound comp finite
  obtain ⟨f,hf,_⟩ := h₁ V G S hs ⟨h,a,bound,comp⟩ finite
  simp only [Function.Surjective,not_forall] at hf
  obtain ⟨z,hz⟩ := hf
  exact hn ⟨fun v => {f v}, ⟨fun _ => SimpleGraph.Connected.of_subsingleton,
    fun _ _ hne => Set.disjoint_singleton.mpr (fun he => hne (f.injective he)),
    fun u v edge => ⟨f u,rfl,f v,rfl,f.map_rel_iff.mpr edge⟩⟩,
    Or.inl ⟨z,fun v hv => hz ⟨v,hv.symm⟩⟩⟩

end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R2
