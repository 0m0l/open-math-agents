import OMAStatements.S_mo_374153
import Mathlib

/-! A variant of @caa1982's tripod counterexample (see #26498 and #32518).
Use the two coordinate axes and pull segments back along the embedding.
Two linear functions detect the three separations at the origin. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374153.main) := by
  intro h
  let X : Set (ℝ × ℝ) := {p | p.1 = 0 ∨ p.2 = 0}
  let o : X := ⟨0, Or.inl rfl⟩
  let a : X := ⟨(-1, 0), Or.inr rfl⟩
  let b : X := ⟨(0, 1), Or.inl rfl⟩
  let c : X := ⟨(1, 0), Or.inr rfl⟩
  have star : StarConvex ℝ 0 X := by
    rintro p (hp | hp) s t _ _ _ <;> simp [X, hp]
  obtain ⟨V, _, _, _, _, _, ι, emb, cv⟩ := h X (star.contractibleSpace ⟨o, o.property⟩)
  -- On the axes, x + t y with t nonzero vanishes only at the origin.
  let f (t : ℝ) (p : X) := p.val.1 + t * p.val.2
  have cross (x y : X) (t : ℝ) (ht : t ≠ 0) (hx : f t x ≤ 0) (hy : 0 ≤ f t y) :
      Wbtw ℝ (ι x) (ι o) (ι y) := by
    have hc : IsPreconnected (ι ⁻¹' segment ℝ (ι x) (ι y)) := by
      rw [← emb.isInducing.isPreconnected_image, Set.image_preimage_eq_of_subset
        (cv.segment_subset ⟨x, rfl⟩ ⟨y, rfl⟩)]
      exact (convex_segment _ _).isPreconnected
    have hf : Continuous (f t) := by unfold f; fun_prop
    obtain ⟨p, hp, h0⟩ := hc.intermediate_value (a := x) (b := y)
      (left_mem_segment _ _ _) (right_mem_segment _ _ _) hf.continuousOn ⟨hx, hy⟩
    have he : p = o := by
      rcases p.property with h | h <;> simp [f, h, ht] at h0 <;>
        exact Subtype.ext (Prod.ext (by simp [o, h, h0]) (by simp [o, h, h0]))
    subst p
    exact mem_segment_iff_wbtw.mp hp
  have ab := (cross a b 1 one_ne_zero (by norm_num [a, f]) (by norm_num [b, f])).sameRay_vsub
  have ac := (cross a c 1 one_ne_zero (by norm_num [a, f]) (by norm_num [c, f])).sameRay_vsub
  have bc := (cross b c (-1) (by norm_num) (by norm_num [b, f]) (by norm_num [c, f])).sameRay_vsub
  -- The directions from o to b and c would be both parallel and opposite.
  have ne (x y : X) (hxy : x ≠ y) : ι x -ᵥ ι y ≠ 0 :=
    fun e => hxy (emb.injective (vsub_eq_zero_iff_eq.mp e))
  have cb := ac.symm.trans ab (fun e => (ne o a (by simp [o, a, Prod.ext_iff]) e).elim)
  have bb := bc.trans cb (fun e => (ne c o (by simp [o, c, Subtype.ext_iff]) e).elim)
  rw [← neg_vsub_eq_vsub_rev (ι o) (ι b)] at bb
  exact ne o b (by simp [o, b, Prod.ext_iff]) (eq_zero_of_sameRay_self_neg bb)
