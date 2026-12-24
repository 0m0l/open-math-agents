import OMAStatements.S_mo_180654
import Mathlib

theorem OMA.mem_membership {X : Type*} [TopologicalSpace X] (s : TopologicalSpace.Closeds X) (x : X) :
    OMA.S_mo_180654.membership s x = true ↔ x ∈ (s : Set X) := by
  unfold OMA.S_mo_180654.membership
  simp

theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  intro X _
  intro τ
  have hind : τ = TopologicalSpace.induced (OMA.S_mo_180654.membership (X := X)) inferInstance := rfl
  have hc : Continuous (OMA.S_mo_180654.membership (X := X)) := by
    rw [hind]; exact continuous_induced_dom
  have hinj : Function.Injective (OMA.S_mo_180654.membership (X := X)) := by
    intro s t hst
    ext x
    have := congrFun hst x
    rw [Bool.eq_iff_iff, OMA.mem_membership, OMA.mem_membership] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Topology.IsEmbedding.mk ⟨hind⟩ hinj).t2Space
  · rw [hind]
    refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
    have h1 : Continuous fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        (OMA.S_mo_180654.membership st.1 x, OMA.S_mo_180654.membership st.2 x) :=
      ((continuous_apply x).comp (hc.comp continuous_fst)).prodMk
        ((continuous_apply x).comp (hc.comp continuous_snd))
    have h2 := (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp h1
    convert h2 using 2 with st
    rw [Bool.eq_iff_iff]
    simp [OMA.mem_membership]
  · rw [hind]
    refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
    have h1 : Continuous fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        (OMA.S_mo_180654.membership st.1 x, OMA.S_mo_180654.membership st.2 x) :=
      ((continuous_apply x).comp (hc.comp continuous_fst)).prodMk
        ((continuous_apply x).comp (hc.comp continuous_snd))
    have h2 := (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 || p.2)).comp h1
    convert h2 using 2 with st
    rw [Bool.eq_iff_iff]
    simp [OMA.mem_membership]
  · intro _
    constructor
    · intro H
      refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
      have := H ⟨{x}, isClosed_singleton⟩
      simpa using this.isOpen_compl
    · intro _ s
      exact isClosed_discrete _

