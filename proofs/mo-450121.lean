import OMAStatements.S_mo_450121
import Mathlib

theorem Ytop (X : Type*) (t : TopologicalSpace X) :
    OMA.S_mo_450121.DirectedCoverCompact X (@IsOpen X t) ↔ @IsCompact X t Set.univ := by
  constructor
  · intro h
    apply isCompact_of_finite_subcover
    intro ι U hU hcov
    classical
    obtain ⟨s, hs⟩ := h (Finset ι) (fun s => ⋃ i ∈ s, U i)
      (fun s => isOpen_biUnion (fun i _ => hU i))
      (fun a b => ⟨a ∪ b, fun x hx => by
          simp only [Set.mem_iUnion] at hx ⊢
          obtain ⟨i, hi, hx⟩ := hx
          exact ⟨i, Finset.mem_union_left _ hi, hx⟩,
        fun x hx => by
          simp only [Set.mem_iUnion] at hx ⊢
          obtain ⟨i, hi, hx⟩ := hx
          exact ⟨i, Finset.mem_union_right _ hi, hx⟩⟩)
      (by
        apply Set.eq_univ_of_univ_subset
        intro x _
        have := hcov (Set.mem_univ x)
        simp only [Set.mem_iUnion] at this ⊢
        obtain ⟨i, hi⟩ := this
        exact ⟨{i}, i, Finset.mem_singleton_self i, hi⟩)
    exact ⟨s, hs.symm ▸ subset_refl _⟩
  · intro h ι _ U hU hd hcov
    obtain ⟨i, hi⟩ := h.elim_directed_cover U hU (hcov ▸ subset_refl _) hd
    exact ⟨i, Set.eq_univ_of_univ_subset hi⟩

theorem OMA.solution : type_of% @OMA.S_mo_450121.main := by
  refine ⟨fun X => ?_, fun X t => Ytop X t⟩
  let _ : TopologicalSpace X := ⊥
  haveI : DiscreteTopology X := ⟨rfl⟩
  have e : OMA.S_mo_450121.DirectedCoverCompact X (fun _ => True) ↔
      OMA.S_mo_450121.DirectedCoverCompact X (@IsOpen X ⊥) := by
    have : (fun _ : Set X => True) = @IsOpen X ⊥ := by
      funext s; simp only [eq_iff_iff, true_iff]; exact isOpen_discrete s
    rw [this]
  rw [e, Ytop X ⊥, isCompact_iff_finite, Set.finite_univ_iff]
