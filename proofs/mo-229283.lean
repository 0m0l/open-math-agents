import OMAStatements.S_mo_229283
import Mathlib

-- Credit: @pankajarm
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_229283.main := by
  intro R P _ _ _ _ _ _ _ x m u hx hspan C
  have hCdef : C = Submodule.span R (Set.range u) := rfl
  set I : Ideal R := Ideal.span {x} with hI
  -- C ⊔ I • ⊤ = ⊤
  have hsup : C ⊔ I • (⊤ : Submodule R P) = ⊤ := by
    have h1 : Submodule.map (I • (⊤ : Submodule R P)).mkQ C = ⊤ := by
      rw [hCdef, Submodule.map_span, ← hspan, ← Set.range_comp]
      rfl
    have h2 := congrArg (Submodule.comap (I • (⊤ : Submodule R P)).mkQ) h1
    rw [Submodule.comap_map_mkQ, Submodule.comap_top] at h2
    rw [sup_comm]; exact h2
  have hquot : (⊤ : Submodule R (P ⧸ C)) ≤ I • ⊤ := by
    have h3 := congrArg (Submodule.map C.mkQ) hsup
    rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ,
      Submodule.mkQ_map_self, bot_sup_eq] at h3
    exact h3.ge
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I
    (⊤ : Submodule R (P ⧸ C)) (Module.Finite.fg_top) hquot
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_sub, neg_mem_iff, hI, Ideal.mem_span_singleton] at hr1
    exact hx.not_isUnit (isUnit_of_dvd_one hr1)
  have hsat : (∀ (s : R) (p : P), s ≠ 0 → s • p ∈ C → p ∈ C) → C = ⊤ := by
    intro hs
    rw [eq_top_iff]
    intro p _
    apply hs r p hr0
    have := hr (C.mkQ p) Submodule.mem_top
    rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  have part1 : C = ⊤ ↔ ∀ (s : R) (p : P), s ≠ 0 → s • p ∈ C → p ∈ C := by
    refine ⟨?_, hsat⟩
    rintro h s p _ _
    rw [h]; exact Submodule.mem_top
  refine ⟨part1, ?_, ?_⟩
  · intro h
    refine ⟨Empty, 0, ?_⟩
    intro a b _
    have : Subsingleton (P ⧸ C) := by
      rw [h]; infer_instance
    exact Subsingleton.elim a b
  · rintro ⟨ι, f, hf⟩
    apply hsat
    intro s p hs hsp
    have h0 : s • f (C.mkQ p) = 0 := by
      rw [← LinearMap.map_smul, ← LinearMap.map_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero C).mpr hsp, map_zero]
    rcases smul_eq_zero.mp h0 with h | h
    · exact absurd h hs
    · rw [← map_zero f] at h
      have := hf h
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
