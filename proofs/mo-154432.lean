import OMAStatements.S_mo_154432

open OMA.S_mo_154432

theorem OMA.solution : type_of% @OMA.S_mo_154432.main := by
  intro n k v t hv
  classical
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨SimpleGraph.Coloring.mk (fun p => Classical.choose (hA p)) ?_⟩
    intro p q hpq heq
    obtain ⟨j, hp, hq, hne⟩ := hpq
    apply hne
    have heq' : Classical.choose (hA p) = Classical.choose (hA q) := heq
    have h1 := Classical.choose_spec (hA p) ⟨j, hp⟩
    have h2 := Classical.choose_spec (hA q) ⟨j, hq⟩
    rw [← h1, ← h2, heq']
  · rintro ⟨c⟩
    refine ⟨fun i j => if h : ∃ q : Interaction k v t, c q = i ∧ j ∈ q.cols then
      (Classical.choose h).symbol ⟨j, (Classical.choose_spec h).2⟩ else ⟨0, hv⟩, ?_⟩
    intro p
    refine ⟨c p, ?_⟩
    rintro ⟨j, hj⟩
    have h : ∃ q : Interaction k v t, c q = c p ∧ j ∈ q.cols := ⟨p, rfl, hj⟩
    dsimp only
    rw [dif_pos h]
    have hq := Classical.choose_spec h
    by_contra hne
    exact c.valid ⟨j, hq.2, hj, hne⟩ hq.1
