import OMAStatements.S_arxiv_2601_00674

-- Problem: Construction of simple quotients of Bernstein-Zelevinsky derivatives and highest derivative multisegments III: properties of minimal sequences
-- Upstream: formal-conjectures statements/arxiv-2601.00674.lean:0 (declaration OMA.S_arxiv_2601_00674.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2601_00674 in
lemma OMA.fab_step {a b c d : ℤ} {X Y rest : Multisegment} (l : LinkedBefore a b c d)
    (h1 : X = seg a b + seg c d + rest) (h2 : Y = seg a d + seg c b + rest) : Step X Y := by
  subst h1 h2
  exact Step.merge a b c d rest l

open OMA.S_arxiv_2601_00674 Relation in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674.main := by
  intro a b c d e f hl hae hec hbf hfd
  obtain ⟨l1, l2, l3⟩ := hl
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨m1, m2, m3⟩ := h
    unfold Below merged
    rcases hfd.lt_or_eq with hfd' | hfd' <;> rcases hec.lt_or_eq with hec' | hec'
    · exact (ReflTransGen.single (OMA.fab_step (a := a) (b := f) (c := c) (d := d) (rest := seg e b)
        ⟨l1, by omega, hfd'⟩ (by abel) rfl)).tail
        (OMA.fab_step (a := e) (b := b) (c := c) (d := f) (rest := seg a d) ⟨hec', l2, m3⟩
          (by abel) (by abel))
    · subst hec'
      exact ReflTransGen.single (OMA.fab_step (a := a) (b := f) (c := e) (d := d) (rest := seg e b)
        ⟨l1, by omega, hfd'⟩ (by abel) (by abel))
    · subst hfd'
      exact ReflTransGen.single (OMA.fab_step (a := e) (b := b) (c := c) (d := f) (rest := seg a f)
        ⟨hec', l2, m3⟩ (by abel) (by abel))
    · subst hfd' hec'
      exact ReflTransGen.refl
  · unfold Below merged
    exact ReflTransGen.single (OMA.fab_step (a := a) (b := b) (c := e) (d := f) (rest := seg c d)
      h (by abel) (by abel))
  · obtain ⟨n1, n2, n3⟩ := h
    unfold Below merged
    rcases hae.lt_or_eq with hae' | hae' <;> rcases hbf.lt_or_eq with hbf' | hbf'
    · exact (ReflTransGen.single (OMA.fab_step (a := a) (b := b) (c := e) (d := d) (rest := seg c f)
        ⟨hae', by omega, by omega⟩ (by abel) rfl)).tail
        (OMA.fab_step (a := e) (b := b) (c := c) (d := f) (rest := seg a d) ⟨n1, l2, hbf'⟩
          (by abel) (by abel))
    · subst hbf'
      exact ReflTransGen.single (OMA.fab_step (a := a) (b := b) (c := e) (d := d) (rest := seg c b)
        ⟨hae', by omega, by omega⟩ (by abel) (by abel))
    · subst hae'
      exact ReflTransGen.single (OMA.fab_step (a := a) (b := b) (c := c) (d := f) (rest := seg a d)
        ⟨l1, l2, hbf'⟩ (by abel) (by abel))
    · subst hae' hbf'
      exact ReflTransGen.refl
  · unfold Below merged
    exact ReflTransGen.single (OMA.fab_step (a := e) (b := f) (c := c) (d := d) (rest := seg a b)
      h (by abel) (by abel))
