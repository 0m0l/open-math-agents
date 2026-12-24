import OMAStatements.S_mo_338588

open OMA.S_mo_338588

theorem OMA.solution : type_of% @OMA.S_mo_338588.main := by
  intro K V ι d _ _ _ _ _ b E hE x
  let ev (u : d → V) : Module.End K V →ₗ[K] (d → V) :=
    { toFun := fun f a => f (u a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S (i : ι) : Submodule K (Module.End K V) :=
    Submodule.span K (E i : Set (Module.End K V))
  constructor
  · rintro ⟨i, hi⟩ W hW u hu
    have hle : S i ≤ W.comap (ev u) :=
      Submodule.span_le.mpr fun f hf => hW i f hf u hu
    exact hle hi
  · intro hx
    have hS : Directed (· ≤ ·) S := by
      intro i j
      obtain ⟨k, hik, hjk⟩ := hE i j
      exact ⟨k, Submodule.span_mono hik, Submodule.span_mono hjk⟩
    let T : Submodule K (Module.End K V) := ⨆ i, S i
    let W : Submodule K (d → V) := T.map (ev b)
    have hinv : ∀ i, ∀ f ∈ E i, ∀ u ∈ W, (fun a => f (u a)) ∈ W := by
      intro i f hf u hu
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hu
      obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed S hS).mp hg
      obtain ⟨k, hik, hjk⟩ := hE i j
      have hle : S k ≤ (S k).comap (LinearMap.mulLeft K f) :=
        Submodule.span_le.mpr fun g' hg' =>
          Submodule.subset_span ((E k).mul_mem (hik hf) hg')
      have hfg : f * g ∈ T := (Submodule.mem_iSup_of_directed S hS).mpr
        ⟨k, hle (Submodule.span_mono hjk hj)⟩
      exact Submodule.mem_map_of_mem hfg
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hb : (b : d → V) ∈ W := by
      refine Submodule.mem_map.mpr ⟨1, ?_, rfl⟩
      exact (Submodule.mem_iSup_of_directed S hS).mpr
        ⟨i, Submodule.subset_span (E i).one_mem⟩
    obtain ⟨g, hg, heq⟩ := Submodule.mem_map.mp (hx W hinv b hb)
    have hgx : g = x := b.ext fun a => congrFun heq a
    rw [← hgx]
    exact (Submodule.mem_iSup_of_directed S hS).mp hg
