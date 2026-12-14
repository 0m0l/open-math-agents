import OMAStatements.S_mo_392323
import Mathlib

/-!
Pointwise, a witness in `insert A Δ` gives a witness in `insert (A ∨ B) Δ`; this yields both parts
of the first claim. For the second claim take valuations `Bool`, `Γ = Γ' = Δ' = ∅` and
`Δ = {w = true}`: the sequent `Γ ⊢ Δ` is not valid (it fails at `false`), so the implication between
validities holds vacuously, while at `true` the first internalized sequent holds and the second,
which is `False`, does not.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392323.main := by
  have key : ∀ (W : Type) (Γ Δ : Set (W → Prop)) (A B : W → Prop) (w : W),
      ((∀ P ∈ Γ, P w) → ∃ Q ∈ insert A Δ, Q w) →
      ((∀ P ∈ Γ, P w) → ∃ Q ∈ insert (fun w => A w ∨ B w) Δ, Q w) := by
    intro W Γ Δ A B w h hΓ
    obtain ⟨Q, hQ, hQw⟩ := h hΓ
    rcases Set.mem_insert_iff.mp hQ with hQA | hQ
    · rw [hQA] at hQw
      exact ⟨_, Set.mem_insert _ _, Or.inl hQw⟩
    · exact ⟨Q, Set.mem_insert_of_mem _ hQ, hQw⟩
  refine ⟨fun W Γ Δ A B => ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    refine ⟨_, Set.mem_singleton _, ?_⟩
    exact key W Γ Δ A B w (hw _ (Set.mem_singleton _))
  · intro h w
    exact key W Γ Δ A B w (h w)
  · refine ⟨Bool, ∅, {fun w => w = true}, ∅, ∅, ?_, ?_⟩
    · intro h
      obtain ⟨Q, hQ, hQw⟩ := h false (fun P hP => absurd hP (Set.notMem_empty P))
      rw [Set.mem_singleton_iff] at hQ
      rw [hQ] at hQw
      exact absurd hQw (by simp)
    · intro h
      obtain ⟨Q, hQ, hQw⟩ := h true (fun P hP => by
        rw [Set.mem_singleton_iff] at hP
        rw [hP]
        intro _
        exact ⟨_, Set.mem_singleton _, rfl⟩)
      rw [Set.mem_singleton_iff] at hQ
      rw [hQ] at hQw
      obtain ⟨R, hR, -⟩ := hQw (fun P hP => absurd hP (Set.notMem_empty P))
      exact Set.notMem_empty R hR
