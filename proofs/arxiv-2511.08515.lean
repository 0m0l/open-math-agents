import OMAStatements.S_arxiv_2511_08515

-- Problem: On the Computational Power of Extensional ESO
-- Upstream: formal-conjectures statements/arxiv-2511.08515.lean:0 (declaration OMA.S_arxiv_2511_08515.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open FirstOrder FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515.main := by
  intro L _ A B _ _
  classical
  constructor
  · rintro ⟨f, hf, hfull⟩
    choose g hg using hf
    refine ⟨⟨⟨g, fun a b h => (hg a).symm.trans ((congrArg f h).trans (hg b))⟩,
      fun {n} F => (IsEmpty.false F).elim, ?_⟩, ?_⟩
    · intro n r x
      have := hfull r (g ∘ x)
      have e : f ∘ (g ∘ x) = x := by funext i; simp [hg]
      rw [e] at this
      exact this.symm
    · intro a _
      refine ⟨f a, ?_⟩
      intro n r x i
      have h1 := hfull r (Function.update x i a)
      have h2 := hfull r (Function.update x i (g (f a)))
      have e1 : f ∘ Function.update x i a = f ∘ Function.update x i (g (f a)) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hg]
        · simp [hj]
      exact h1.symm.trans (by rw [e1]; exact h2)
  · rintro ⟨e, he⟩
    choose t ht using he
    let f : A → B := fun a => if h : a ∈ Set.range e then h.choose else t a h
    have hfe : ∀ b, f (e b) = b := by
      intro b
      have h : e b ∈ Set.range e := ⟨b, rfl⟩
      simp only [f, dif_pos h]
      exact e.injective h.choose_spec
    refine ⟨f, fun b => ⟨e b, hfe b⟩, ?_⟩
    intro n r x
    -- replace coordinates one by one
    have key : ∀ S : Finset (Fin n), Structure.RelMap r x ↔
        Structure.RelMap r (fun j => if j ∈ S then e (f (x j)) else x j) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [ih]
        have hy : (fun j => if j ∈ S then e (f (x j)) else x j) =
            Function.update (fun j => if j ∈ insert i S then e (f (x j)) else x j) i (x i) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hi]
          · simp [hj, Finset.mem_insert]
        have hz : (fun j => if j ∈ insert i S then e (f (x j)) else x j) =
            Function.update (fun j => if j ∈ insert i S then e (f (x j)) else x j) i (e (f (x i))) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have hind : OMA.S_arxiv_2511_08515.Indistinguishable (L := L) (x i) (e (f (x i))) := by
          by_cases hr : x i ∈ Set.range e
          · obtain ⟨b, hb⟩ := hr
            rw [← hb, hfe b]
            intros; exact Iff.rfl
          · have : f (x i) = t (x i) hr := by simp only [f, dif_neg hr]
            rw [this]
            exact ht _ hr
        rw [hy]
        conv_rhs => rw [hz]
        exact hind r _ i
    have := key Finset.univ
    simp only [Finset.mem_univ, if_true] at this
    rw [this]
    have emb := e.map_rel r (f ∘ x)
    exact emb.symm
