import OMAStatements.S_mo_209391
import Mathlib

theorem OMA.W287.t2 (X : Type) [TopologicalSpace X] [CompactSpace X]
    (h : OMA.S_mo_209391.ProperDenseCopy X) : ¬ T2Space X := by
  intro hT
  obtain ⟨f, hf, hd, hs⟩ := h
  apply hs
  have hc : IsClosed (Set.range f) := (isCompact_range hf.continuous).isClosed
  have := hd.closure_range
  rw [hc.closure_eq] at this
  exact Set.range_eq_univ.mp this

theorem OMA.W287.cof : OMA.S_mo_209391.ProperDenseCopy (CofiniteTopology ℕ) := by
  let e : CofiniteTopology ℕ ≃ ℕ := CofiniteTopology.of.symm
  let f : CofiniteTopology ℕ → CofiniteTopology ℕ := fun x => CofiniteTopology.of (e x + 1)
  have hinj : Function.Injective f := by
    intro a b hab
    have : e a + 1 = e b + 1 := CofiniteTopology.of.injective hab
    exact e.injective (by omega)
  refine ⟨f, ⟨⟨?_⟩, hinj⟩, ?_, ?_⟩
  · apply le_antisymm
    · -- continuity
      rw [← continuous_iff_le_induced]
      rw [continuous_iff_isClosed]
      intro s hs
      rw [CofiniteTopology.isClosed_iff] at hs ⊢
      rcases hs with rfl | hs
      · left; rfl
      · right; exact hs.preimage hinj.injOn
    · intro U hU
      rw [isOpen_induced_iff]
      rw [CofiniteTopology.isOpen_iff] at hU
      rcases Set.eq_empty_or_nonempty U with rfl | hne
      · exact ⟨∅, isOpen_empty, rfl⟩
      · have hfin := hU hne
        refine ⟨(f '' Uᶜ)ᶜ, ?_, ?_⟩
        · rw [CofiniteTopology.isOpen_iff]
          intro _
          rw [compl_compl]
          exact hfin.image f
        · rw [Set.preimage_compl, Set.preimage_image_eq _ hinj, compl_compl]
  · rw [DenseRange, dense_iff_closure_eq]
    have hcl : IsClosed (closure (Set.range f)) := isClosed_closure
    rw [CofiniteTopology.isClosed_iff] at hcl
    rcases hcl with h | h
    · exact h
    · exfalso
      exact (Set.infinite_range_of_injective hinj) (h.subset subset_closure)
  · intro hs
    obtain ⟨x, hx⟩ := hs (CofiniteTopology.of 0)
    have : e x + 1 = 0 := CofiniteTopology.of.injective hx
    omega

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_209391.main :=
  ⟨fun X _ _ h => OMA.W287.t2 X h, OMA.W287.cof⟩
