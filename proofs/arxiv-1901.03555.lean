import OMAStatements.S_arxiv_1901_03555

-- Problem: Direct finiteness of representable regular rings with involution
-- Upstream: formal-conjectures statements/arxiv-1901.03555.lean:0 (declaration OMA.S_arxiv_1901_03555.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1901_03555 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555.main := by
  intro F R V _ _ _ _ _ _ B ρ hinj hreg _ _ r hr
  obtain ⟨s, hs⟩ := hreg r
  -- (A) ρ r is injective
  have hA : ∀ v : V, ρ r v = 0 → v = 0 := by
    intro v hv
    obtain ⟨W, hUW, _, α, αadj, _, h2⟩ := hr (Submodule.span F {v}) inferInstance
    have hvU : v ∈ Submodule.span F {v} := Submodule.mem_span_singleton_self v
    have := (h2 ⟨v, hvU⟩).1
    rw [hv] at this
    have h0 : α ⟨v, hUW hvU⟩ = 0 := Subtype.ext (by simpa using this)
    have := α.injective (h0.trans (map_zero α).symm)
    simpa using congrArg Subtype.val this
  -- (B) ρ (star r) is injective
  have hB : ∀ y : V, ρ (star r) y = 0 → y = 0 := by
    intro y hy
    apply B.nondegenerate
    intro x
    haveI : Module.Finite F (Submodule.span F {x, y}) := Module.Finite.span_of_finite F (Set.toFinite _)
    obtain ⟨W, hUW, _, α, αadj, hadj', h2⟩ := hr (Submodule.span F {x, y}) inferInstance
    have hxU : x ∈ Submodule.span F {x, y} := Submodule.subset_span (by simp)
    have hyU : y ∈ Submodule.span F {x, y} := Submodule.subset_span (by simp)
    obtain ⟨u, hu⟩ := α.surjective ⟨x, hUW hxU⟩
    have h3 := hadj' u ⟨y, hUW hyU⟩
    have h4 : (αadj ⟨y, hUW hyU⟩ : V) = 0 := by
      have := (h2 ⟨y, hyU⟩).2
      rw [hy] at this
      exact this
    rw [h4, hu] at h3
    have : B.pair (x : V) y = B.pair (u : V) 0 := h3
    rw [this]
    simpa using B.smul_right (0 : F) (u : V) 0
  have hsr : s * r = 1 := by
    have h1 : r * (1 - s * r) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hs, sub_self]
    have h2 : ρ (1 - s * r) = 0 := by
      ext v
      apply hA
      have := congrArg (fun t => ρ t v) h1
      simpa [map_mul] using this
    exact (sub_eq_zero.1 (hinj (h2.trans (map_zero ρ).symm))).symm
  have hrs : r * s = 1 := by
    have h1 : (1 - r * s) * r = 0 := by rw [sub_mul, one_mul, hs, sub_self]
    have h1' : star r * star (1 - r * s) = 0 := by
      rw [← star_mul, h1, star_zero]
    have h2 : ρ (star (1 - r * s)) = 0 := by
      ext v
      apply hB
      have := congrArg (fun t => ρ t v) h1'
      simpa [map_mul] using this
    have h3 : star (1 - r * s) = 0 := hinj (h2.trans (map_zero ρ).symm)
    have := star_eq_zero.1 h3
    exact (sub_eq_zero.1 this).symm
  exact ⟨⟨r, s, hrs, hsr⟩, rfl⟩
