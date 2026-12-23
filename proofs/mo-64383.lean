import OMAStatements.S_mo_64383

open OMA.S_mo_64383 Set

-- One helper B builds a path inside X from any successor-closed T ⊆ X containing s (choose! plus Nat.rec);
-- both directions are then short term-mode arguments, with c chosen via choose from a by_contra! lemma.
theorem OMA.solution : type_of% @OMA.S_mo_64383.main := by
  intro V N
  have B {E s} {X : Set V} : (∃ T, T ⊆ X ∧ s ∈ T ∧ ∀ v ∈ T, ∃ w ∈ T, E v w) → HasPath E s X := by
    rintro ⟨T, a, b, n⟩
    choose! f g t using n
    have h (i : ℕ) : (i.rec s fun _ => f : V) ∈ T := i.rec b fun _ => g _
    exact ⟨(·.rec s fun _ => f), rfl, fun i => t _ (h i), fun i => a (h i)⟩
  refine ⟨fun ⟨s, E, h, r⟩ => ?_, fun ⟨u, s, c, k, h, q⟩ => ⟨s, _, h, fun X => ⟨B ∘ q X, fun ⟨p, b, e, m⟩ => u _ (not_not.1 fun h => let ⟨i, j⟩ := k ⟨range p, ⟨0, b⟩, h⟩; e i ⟨_, j.symm, i+1, rfl⟩) X (range_subset_iff.2 m)⟩⟩⟩
  have (U : Rejected N s) : ∃ v ∈ U.1, ∀ w ∈ U.1, ¬E v w := by
    by_contra! h
    exact U.2.2 ((r _).2 (B ⟨_, le_rfl, U.2.1, h⟩))
  choose c k t using this
  have A {v w} (e : E v w) : w ∉ forbidden c v := fun ⟨U, h, g⟩ => t U _ g (h ▸ e)
  refine ⟨fun X x Y y => ?_, s, c, k, fun v => (h v).imp fun _ => A, fun X x => ?_⟩ <;>
    obtain ⟨p, b, e, m⟩ := (r X).1 x
  · exact (r Y).2 ⟨p, b, e, fun i => y (m i)⟩
  · exact ⟨range p, range_subset_iff.2 m, ⟨0, b⟩, forall_mem_range.2 fun i => ⟨_, ⟨i+1, rfl⟩, A (e i)⟩⟩
