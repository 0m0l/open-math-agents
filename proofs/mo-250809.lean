import OMAStatements.S_mo_250809
import Mathlib

open ProfiniteGrp.ProfiniteCompletion OMA.S_mo_250809 in
theorem OMA.solution : type_of% @OMA.S_mo_250809.main := by
  intro G words
  have hev : ∀ {H K : Type _} [Group H] [Group K] (φ : H →* K) (x : ℕ → H) (w : List (ℕ × Bool)),
      φ (evalWord x w) = evalWord (fun i => φ (x i)) w := by
    intro H K _ _ φ x w
    induction w with
    | nil => simp [evalWord]
    | cons hd tl ih =>
      obtain ⟨i, b⟩ := hd
      cases b <;> simp [evalWord, ih]
  have hevc : ∀ w : List (ℕ × Bool), Continuous (fun x : ℕ → completion G => evalWord x w) := by
    intro w
    induction w with
    | nil => simp only [evalWord]; exact continuous_const
    | cons hd tl ih =>
      obtain ⟨i, b⟩ := hd
      cases b
      · simp only [evalWord, Bool.false_eq_true, if_false]
        exact (continuous_apply i).mul ih
      · simp only [evalWord, if_true]
        exact (continuous_apply i).inv.mul ih
  have hdense : DenseRange (Pi.map (fun _ : ℕ => etaFn G)) :=
    DenseRange.piMap (fun _ => denseRange G)
  have hsub : (wordValues words : Set (completion G)) ⊆
      closure ((eta G).hom '' (wordValues words : Set G)) := by
    rintro _ ⟨w, hw, x, rfl⟩
    have hx : x ∈ closure (Set.range (Pi.map (fun _ : ℕ => etaFn G))) := by
      rw [hdense.closure_eq]; exact Set.mem_univ x
    refine map_mem_closure (f := fun x => evalWord x w) (hevc w) hx ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨evalWord y w, ⟨w, hw, y, rfl⟩, hev (eta G).hom y w⟩
  have h1 : completedVerbal G words =
      (Subgroup.closure (wordValues words : Set (completion G))).topologicalClosure := by
    apply le_antisymm
    · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨g, ⟨w, hw, x, rfl⟩, rfl⟩
      apply Subgroup.le_topologicalClosure
      apply Subgroup.subset_closure
      exact ⟨w, hw, _, (hev (eta G).hom x w).symm⟩
    · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
      rw [Subgroup.closure_le]
      intro g hg
      have := hsub hg
      have hsubset : (eta G).hom '' (wordValues words : Set G) ⊆
          ((Subgroup.closure (wordValues words : Set G)).map (eta G).hom : Set (completion G)) :=
        Set.image_mono Subgroup.subset_closure
      exact closure_mono hsubset this
  refine ⟨h1, ?_⟩
  intro e he he'
  rw [h1]
  let h : completion G ≃ₜ completion G := ⟨e.toEquiv, he, he'⟩
  have hW : (e.toMonoidHom : completion G → completion G) '' (wordValues words) =
      wordValues words := by
    ext g
    constructor
    · rintro ⟨_, ⟨w, hw, x, rfl⟩, rfl⟩
      exact ⟨w, hw, _, (hev e.toMonoidHom x w).symm⟩
    · rintro ⟨w, hw, x, rfl⟩
      refine ⟨evalWord (fun i => e.symm (x i)) w, ⟨w, hw, _, rfl⟩, ?_⟩
      rw [hev e.toMonoidHom]
      congr 1
      funext i
      simp
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe]
  have himg := h.image_closure (Subgroup.closure (wordValues words : Set (completion G)) : Set _)
  change (h : completion G → completion G) '' _ = _
  rw [himg]
  congr 1
  change (e.toMonoidHom : completion G → completion G) '' _ = _
  rw [← Subgroup.coe_map, MonoidHom.map_closure, hW]
