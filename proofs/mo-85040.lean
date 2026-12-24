import OMAStatements.S_mo_85040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ f
    constructor
    · rintro ⟨hc, hf⟩
      refine ⟨hc, fun S => ?_⟩
      have hcont : Continuous (fun g : G → G => fun x : S => g x) :=
        continuous_pi (fun x => continuous_apply _)
      refine map_mem_closure hcont hf ?_
      rintro g ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨hc, hS⟩
      refine ⟨hc, ?_⟩
      rw [mem_closure_iff_nhds]
      intro t ht
      rw [nhds_pi, Filter.mem_pi'] at ht
      obtain ⟨I, t', ht', hsub⟩ := ht
      have hI := hS I
      rw [mem_closure_iff_nhds] at hI
      have hnb : (Set.univ : Set I).pi (fun x : I => t' x) ∈ nhds (fun x : I => f x) := by
        apply set_pi_mem_nhds Set.finite_univ
        intro x _
        exact ht' x
      obtain ⟨g, hg1, ⟨n, rfl⟩⟩ := hI _ hnb
      refine ⟨fun x => x ^ n, hsub ?_, ⟨n, rfl⟩⟩
      intro x hx
      exact hg1 ⟨x, hx⟩ (Set.mem_univ _)
  · intro G _ _ _ Y _ k
    rw [continuous_induced_rng, continuous_pi_iff]
    rfl
