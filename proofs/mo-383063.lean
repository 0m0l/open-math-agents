import OMAStatements.S_mo_383063
import Mathlib

-- Problem: mo-383063
-- Upstream: https://mathoverflow.net/questions/383063
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set Topology OMA.S_mo_383063

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383063.main) := by
  intro h
  let a : levels := ⟨0, Or.inl rfl⟩
  let b : levels := ⟨1, Or.inr ⟨0, by norm_num⟩⟩
  let f : unitInterval × ↥levels → ℝ × ℝ := fun p => (p.1, p.2)
  have hf : IsEmbedding f :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  let g : ↥levels → unitInterval → ℝ × ℝ := fun t x => (x, t)
  have hg (t : ↥levels) : Isometry (g t) := by
    refine Isometry.of_dist_eq fun x y => ?_
    simp [g, Prod.dist_eq, Subtype.dist_eq]
  have hd (t : ↥levels) : dimH (range (g t)) = 1 := by
    have hi : Isometry (fun x : ℝ => (x, t.val)) := by
      refine Isometry.of_dist_eq fun x y => ?_
      simp [Prod.dist_eq]
    have he : range (g t) = (fun x : ℝ => (x, t.val)) '' Icc 0 1 := by
      ext p
      exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩, fun ⟨x, hx, hp⟩ => ⟨⟨x, hx⟩, hp⟩⟩
    rw [he, hi.dimH_image, Real.dimH_of_nonempty_interior]
    · simp
    · rw [interior_Icc]
      exact nonempty_Ioo.mpr zero_lt_one
  have df : dimH (range f) = 1 := by
    have hc : levels.Countable := (countable_range _).insert _
    let : Countable ↥levels := hc.to_subtype
    have he : range f = ⋃ t, range (g t) := by
      ext p
      simp only [mem_iUnion, mem_range, Prod.exists]
      exact exists_comm
    rw [he, dimH_iUnion]
    let : Nonempty ↥levels := ⟨a⟩
    simp [hd]
  obtain ⟨G, hG, e⟩ := h unitInterval f hf df (fun _ => g a)
    (fun _ => (hg a).isEmbedding) (fun _ => hd a)
  have hab : a = b := congrArg Prod.snd (hG.injective ((e 0 a).trans (e 0 b).symm))
  exact zero_ne_one (congrArg Subtype.val hab : (0 : ℝ) = 1)
