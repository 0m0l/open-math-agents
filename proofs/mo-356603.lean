import OMAStatements.S_mo_356603

/-!
Proof for mo-356603. Take `X` a point, `Y = ℚ` (lifted to the universe) and `i` the inclusion of
`0`. Every map into a point is determined, so `i` is a homotopy monomorphism. Suppose
`Y ≃ X ⊕ W` with `e ∘ i ≃ inl`. Paths in `ℚ` are constant, so `r ∘ e = id` on the nose, and
the path from `e (i *)` to `inl *` stays in the clopen summand, so `e 0 = inl *`. Then the open
set `e⁻¹ (range inl)` contains `0` and is contained in `{r (inl *)} = {0}`, so `{0}` would be
open in `ℚ`, but compact subsets of `ℚ` have empty interior.
-/

universe u

namespace OMA.P_mo_356603

theorem path_const (γ : C(unitInterval, ULift.{u} ℚ)) : γ 0 = γ 1 := by
  have hc : Continuous fun t => (γ t).down := continuous_uliftDown.comp γ.continuous
  have hs := (isPreconnected_univ.image _ hc.continuousOn).subsingleton
  have : (γ 0).down = (γ 1).down := hs ⟨0, trivial, rfl⟩ ⟨1, trivial, rfl⟩
  exact ULift.ext _ _ this

end OMA.P_mo_356603

open OMA.P_mo_356603 in
theorem OMA.solution : type_of% @OMA.S_mo_356603.main := by
  intro hall
  obtain ⟨W, e, r, ⟨H1⟩, -, ⟨H3⟩⟩ := hall (TopCat.of PUnit) (TopCat.of (ULift ℚ))
    (ContinuousMap.const _ (ULift.up 0)) (by
    intro Z f g _
    have : f = g := ContinuousMap.ext fun _ => Subsingleton.elim _ _
    subst this
    exact ContinuousMap.Homotopic.refl _)
  -- `r ∘ e = id`
  have hre : ∀ y, r (e y) = y := fun y => by
    simpa using path_const ⟨fun t => H1 (t, y), H1.continuous.comp (continuous_id.prodMk continuous_const)⟩
  -- `e (i *)` lies in the left summand
  have hei : ∃ x, e (ULift.up 0) = Sum.inl x := by
    let γ := fun t => H3 (t, PUnit.unit)
    have hγ : Continuous γ := H3.continuous.comp (continuous_id.prodMk continuous_const)
    have hcl : IsClopen (γ ⁻¹' Set.range (Sum.inl : _ → _ ⊕ W)) :=
      isClopen_range_inl.preimage hγ
    have h1 : (1 : unitInterval) ∈ γ ⁻¹' Set.range (Sum.inl : _ → _ ⊕ W) := by
      simp [γ]
    obtain ⟨x, hx⟩ := Set.eq_univ_iff_forall.mp (hcl.eq_univ ⟨1, h1⟩) 0
    refine ⟨x, ?_⟩
    simp only [γ] at hx
    rw [H3.apply_zero] at hx
    exact hx.symm
  obtain ⟨x0, hx0⟩ := hei
  set U := e ⁻¹' Set.range (Sum.inl : _ → _ ⊕ W)
  have hUo : IsOpen U := isOpen_range_inl.preimage e.continuous
  have hy0 : (ULift.up 0 : ULift ℚ) ∈ U := ⟨x0, hx0.symm⟩
  have hsub : ∀ y ∈ U, y = ULift.up 0 := by
    rintro y ⟨x, hx⟩
    rw [← hre y, ← hx, Subsingleton.elim x x0, ← hx0]
    exact hre _
  have hopen : IsOpen ({0} : Set ℚ) := by
    have : ({0} : Set ℚ) = ULift.up ⁻¹' U :=
      Set.ext fun q => ⟨fun h => (Set.mem_singleton_iff.mp h).symm ▸ hy0,
        fun hq => by simpa using congrArg ULift.down (hsub _ hq)⟩
    rw [this]
    exact hUo.preimage continuous_uliftUp
  exact Set.singleton_ne_empty _ (hopen.interior_eq ▸ Rat.interior_compact_eq_empty (isCompact_singleton (x := (0 : ℚ))))
