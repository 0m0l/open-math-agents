import OMAStatements.S_mo_353043
import Mathlib

open Set Filter Topology in
/-- Open/closed sets of a quotient are detected on each piece. With open overlaps one image is
an open neighbourhood; with closed, locally finite overlaps the set of points whose pieces all
contain y is open (its pullback is a complement of a finite union of closed overlaps). -/
theorem OMA.solution : type_of% @OMA.S_mo_353043.main := by
  intro ι X Y _ _ q hq A overlap
  have hpre : ∀ s : Set Y, IsOpen s ↔ ∀ i, IsOpen ((q ∘ Sigma.mk i) ⁻¹' s) := by
    intro s; rw [← hq.isOpen_preimage, isOpen_sigma_iff]; rfl
  have hpreC : ∀ s : Set Y, IsClosed s ↔ ∀ i, IsClosed ((q ∘ Sigma.mk i) ⁻¹' s) := by
    intro s; rw [← hq.isClosed_preimage, isClosed_sigma_iff]; rfl
  refine ⟨fun j => hpreC (A j), ?_⟩
  rintro (hop | ⟨hcl, hfin⟩) y
  · obtain ⟨⟨i, x⟩, rfl⟩ := hq.surjective y
    refine ⟨{i}, Set.finite_singleton i, ?_, ?_⟩
    · intro j hj; rw [Set.mem_singleton_iff] at hj; subst hj; exact ⟨x, rfl⟩
    · have hA : IsOpen (A i) := (hpre _).2 (fun k => hop k i)
      apply Filter.mem_of_superset (hA.mem_nhds ⟨x, rfl⟩)
      intro z hz
      exact Set.mem_iUnion₂.2 ⟨i, Set.mem_singleton i, hz⟩
  · obtain ⟨⟨i, x⟩, rfl⟩ := hq.surjective y
    let J : Set ι := {j | q ⟨i, x⟩ ∈ A j}
    refine ⟨J, (hfin i).subset (fun j hj => ⟨x, hj⟩), fun j hj => hj, ?_⟩
    let O : Set Y := {z | ∀ k, z ∈ A k → k ∈ J}
    have hO : IsOpen O := by
      rw [hpre]
      intro i'
      have hc : IsClosed (⋃ k ∈ {k | (overlap i' k).Nonempty ∧ k ∉ J}, overlap i' k) :=
        Set.Finite.isClosed_biUnion ((hfin i').subset (fun k hk => hk.1)) (fun k _ => hcl i' k)
      convert hc.isOpen_compl using 1
      ext w
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion]
      constructor
      · rintro h ⟨k, ⟨_, hkJ⟩, hw⟩
        exact hkJ (h k hw)
      · intro h k hk
        by_contra hkJ
        exact h ⟨k, ⟨⟨w, hk⟩, hkJ⟩, hk⟩
    apply Filter.mem_of_superset (hO.mem_nhds (fun k hk => hk))
    intro z hz
    obtain ⟨⟨k, w⟩, rfl⟩ := hq.surjective z
    exact Set.mem_iUnion₂.2 ⟨k, hz k ⟨w, rfl⟩, ⟨w, rfl⟩⟩
