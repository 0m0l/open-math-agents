import OMAStatements.S_mo_353043

open Set Filter Topology
open OMA.S_mo_353043

namespace OMA.P_mo_353043

variable {ι : Type*} {X : ι → Type*} {Y : Type*}
  [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y]
  {q : (Σ i, X i) → Y}

lemma isOpen_iff (hq : IsQuotientMap q) (S : Set Y) :
    IsOpen S ↔ ∀ i, IsOpen ((q ∘ Sigma.mk i) ⁻¹' S) :=
  hq.isCoinducing.isOpen_preimage.symm.trans isOpen_sigma_iff

lemma isClosed_iff (hq : IsQuotientMap q) (S : Set Y) :
    IsClosed S ↔ ∀ i, IsClosed ((q ∘ Sigma.mk i) ⁻¹' S) :=
  hq.isCoinducing.isClosed_preimage.symm.trans isClosed_sigma_iff

end OMA.P_mo_353043

theorem OMA.solution : type_of% @OMA.S_mo_353043.main := by
  intro ι X Y tX tY q hq A overlap
  refine ⟨fun j => OMA.P_mo_353043.isClosed_iff hq (A j), ?_⟩
  intro h x
  obtain ⟨⟨i, p⟩, hp⟩ := hq.surjective x
  rcases h with hopen | ⟨hclosed, hfinite⟩
  · have hx : x ∈ A i := ⟨p, hp⟩
    have hAi : IsOpen (A i) := (OMA.P_mo_353043.isOpen_iff hq (A i)).2 fun j => hopen j i
    refine ⟨{i}, finite_singleton i, ?_, ?_⟩
    · intro j hj
      rwa [mem_singleton_iff.mp hj]
    · exact mem_of_superset (hAi.mem_nhds hx) fun _ hy => mem_biUnion (mem_singleton i) hy
  · let J : Set ι := {j | x ∈ A j}
    have hJ : J.Finite := (hfinite i).subset (by
      intro j hj
      refine ⟨p, ?_⟩
      change q ⟨i, p⟩ ∈ A j
      rw [hp]
      exact hj)
    let C : Set Y := ⋃ j ∈ Jᶜ, A j
    have hC : IsClosed C := (OMA.P_mo_353043.isClosed_iff hq C).2 (by
      intro k
      let K : Set ι := {j | j ∉ J ∧ (overlap k j).Nonempty}
      have hK : K.Finite := (hfinite k).subset fun _ hj => hj.2
      have heq : (q ∘ Sigma.mk k) ⁻¹' C = ⋃ j ∈ K, overlap k j := by
        ext z
        simp only [C, mem_preimage, mem_iUnion]
        constructor
        · rintro ⟨j, hj, hz⟩
          exact ⟨j, ⟨hj, ⟨z, hz⟩⟩, hz⟩
        · rintro ⟨j, hj, hz⟩
          exact ⟨j, hj.1, hz⟩
      rw [heq]
      exact hK.isClosed_biUnion fun j _ => hclosed k j)
    have hx : x ∈ Cᶜ := by
      change x ∉ C
      simp only [C, mem_iUnion]
      rintro ⟨j, hj, hxj⟩
      exact hj hxj
    refine ⟨J, hJ, fun _ hj => hj, mem_of_superset (hC.isOpen_compl.mem_nhds hx) ?_⟩
    intro y hy
    obtain ⟨⟨j, z⟩, hz⟩ := hq.surjective y
    have hyj : y ∈ A j := ⟨z, hz⟩
    by_cases hj : j ∈ J
    · exact mem_biUnion hj hyj
    · exact (hy (mem_biUnion hj hyj : y ∈ C)).elim
