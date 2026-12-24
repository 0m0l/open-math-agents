import OMAReductions.R_mo_250410_R1

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_250410_R1.H1 := by
  classical
  intro K _ A _ _ _ M _ _ _ _ hfinite hchain
  obtain ⟨s, hs⟩ : ∃ s : Finset M, Submodule.span A (s : Set M) = ⊤ := hfinite.1
  have cover (t : Finset M) : ∃ x : M, ∀ y ∈ t, y ∈ Submodule.span A ({x} : Set M) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a t ha ih =>
        obtain ⟨x, hx⟩ := ih
        have mem_self (z : M) : z ∈ Submodule.span A ({z} : Set M) :=
          Submodule.subset_span (Set.mem_singleton z)
        rcases hchain (Submodule.span A ({a} : Set M)) (Submodule.span A ({x} : Set M)) with h | h
        · refine ⟨x, ?_⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with hya | hy
          · subst y
            exact h (mem_self a)
          · exact hx y hy
        · refine ⟨a, ?_⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with hya | hy
          · subst y
            exact mem_self a
          · exact h (hx y hy)
  obtain ⟨x, hx⟩ := cover s
  have hle : Submodule.span A (s : Set M) ≤ Submodule.span A ({x} : Set M) :=
    Submodule.span_le.mpr hx
  rw [hs] at hle
  have htop : Submodule.span A ({x} : Set M) = ⊤ := top_unique hle
  let f : A →ₗ[K] M :=
    { toFun := fun a => a • x
      map_add' := fun a b => add_smul a b x
      map_smul' := fun c a => smul_assoc c a x }
  apply LinearMap.finrank_le_finrank_of_surjective (f := f)
  intro y
  have hy : y ∈ Submodule.span A ({x} : Set M) := by rw [htop]; exact Submodule.mem_top
  exact Submodule.mem_span_singleton.mp hy
