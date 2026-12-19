import OMAStatements.S_mo_336091

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

-- A compactification of a residue-field point forces that point to be locally closed.
private theorem point_locallyClosed {S Y : Scheme} (s : S) (g : Y ⟶ S)
    (j : Spec (S.residueField s) ⟶ Y) (hj : j ≫ g = S.fromSpecResidueField s)
    [UniversallyClosed g] [IsOpenImmersion j] : IsLocallyClosed ({s} : Set S) := by
  classical
  let t : Spec (S.residueField s) ⟶ g.fiber s :=
    pullback.lift j (𝟙 _) (by simpa using hj)
  have ht : t ≫ g.fiberι s = j := pullback.lift_fst ..
  have : IsClosedImmersion t := isClosedImmersion_of_comp_eq_id
    (g.fiberToSpecResidueField s) t (pullback.lift_snd ..)
  have him : g.fiberι s '' range t = range j := by
    rw [← Set.range_comp]
    change range (t ≫ g.fiberι s) = range j
    rw [ht]
  -- The image of the section is closed in the fiber.
  have hf : (g.fiberι s) ⁻¹' closure (range j) = range t := by
    rw [← him, ← (g.fiberι s).isEmbedding.closure_eq_preimage_closure_image,
      t.isClosedEmbedding.isClosed_range.closure_eq]
  have hjval (z : Spec (S.residueField s)) : g (j z) = s := by
    change (j ≫ g) z = s
    rw [hj, Scheme.fromSpecResidueField_apply]
  -- Remove the closed image of the boundary from the closed image of the closure.
  let C := closure (range j)
  let B := C \ range j
  have hB : IsClosed B := isClosed_closure.inter j.isOpenEmbedding.isOpen_range.isClosed_compl
  have hs : s ∉ g '' B := by
    rintro ⟨y, ⟨hy, hy'⟩, hys⟩
    have hyr : y ∈ range (g.fiberι s) := by
      rw [g.range_fiberι]
      exact hys
    obtain ⟨v, rfl⟩ := hyr
    have hv : v ∈ (g.fiberι s) ⁻¹' closure (range j) := hy
    rw [hf] at hv
    exact hy' (him ▸ mem_image_of_mem _ hv)
  refine ⟨(g '' B)ᶜ, g '' C, (g.isClosedMap _ hB).isOpen_compl,
    g.isClosedMap _ isClosed_closure, ?_⟩
  ext x
  constructor
  · intro hx
    have hxs : x = s := hx
    subst x
    let z := IsLocalRing.closedPoint (S.residueField s)
    exact ⟨hs, j z, subset_closure (mem_range_self z), hjval z⟩
  · rintro ⟨hx, y, hy, rfl⟩
    by_cases h : y ∈ range j
    · obtain ⟨z, rfl⟩ := h
      exact hjval z
    · exact (hx ⟨y, ⟨hy,h⟩, rfl⟩).elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336091.main) := by
  intro H
  let R := Polynomial (ULift.{_} ℚ)
  let S := Spec (CommRingCat.of R)
  let s : S := (⊥ : PrimeSpectrum R)
  obtain ⟨Y, g, j, eqn, _, hg, hj, _⟩ := H S _ (S.fromSpecResidueField s)
    inferInstance inferInstance inferInstance inferInstance
  have h : IsLocallyClosed ({(⊥ : PrimeSpectrum R)} : Set (PrimeSpectrum R)) :=
    point_locallyClosed s g j eqn
  have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (⊥ : PrimeSpectrum R)).mp
    (isClosed_singleton_of_isLocallyClosed_singleton h)
  exact Ring.ne_bot_of_isMaximal_of_not_isField hm (Polynomial.not_isField (ULift.{_} ℚ)) rfl
