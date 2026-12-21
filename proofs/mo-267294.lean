import OMAStatements.S_mo_267294

/-! Use the closure of a nonclosed point and the generic point of its image. -/
open OMA.S_mo_267294 in
open AlgebraicGeometry in
open Set in
open TopologicalSpace in
open scoped Polynomial in
open PrimeSpectrum in
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_267294.main := by

  classical
  let B := Polynomial ℚ
  let R := CommRingCat.of (Polynomial B)
  let X := Spec R
  let e₀ := evalRingHom (0 : Polynomial ℚ)
  let x : X := comap e₀ (⊥ : PrimeSpectrum B)
  have he₀ : Function.Surjective e₀ := by
    intro n
    exact ⟨C n, by simp [e₀]⟩
  have hx : ¬ IsClosed ({x} : Set X) := by
    intro h
    have h' : IsClosed ({(⊥ : PrimeSpectrum B)} : Set _) := by
      apply (isClosedEmbedding_comap_of_surjective _ _ he₀).isClosed_iff_image_isClosed.mpr
      rwa [Set.image_singleton]
    have hm := (isClosed_singleton_iff_isMaximal _).mp h'
    exact not_isField ℚ (Ring.isField_iff_maximal_bot.mpr hm)
  let s : Γ(X, ⊤) := (Scheme.ΓSpecIso R).inv Polynomial.X
  have hs : s ≠ 0 := by
    intro h
    simpa [s,R] using congrArg (Scheme.ΓSpecIso R).hom h
  have hsu : ¬ IsUnit (X.presheaf.germ ⊤ x trivial s) := by
    rw [← Scheme.mem_basicOpen_top, show X.basicOpen s = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial B) from basicOpen_eq_of_affine _]
    change ¬ Polynomial.X ∉ (comap e₀ (⊥ : PrimeSpectrum B)).asIdeal
    simp [e₀]
  let M : PrimeSystem X := fun y =>
    if y = x then {IsLocalRing.closedPoint (X.presheaf.stalk y)} else univ
  have hM : ∀ y, IsClosed (M y) ∧ (M y).Nonempty := by
    intro y
    by_cases h : y = x
    · simp only [M, if_pos h]
      exact ⟨IsLocalRing.isClosed_singleton_closedPoint _, singleton_nonempty _⟩
    · simp only [M, if_neg h]
      exact ⟨isClosed_univ, ⟨IsLocalRing.closedPoint _, trivial⟩⟩
  refine ⟨X, M, hM, ?_⟩
  intro Y
  refine ⟨fun E => ?_⟩
  let _ : QuasiSober (LocalizedPoint X M) := E.isClosedEmbedding.quasiSober
  let C : Set X := closure {x}
  let D : Set X := C ∩ closedPoints X
  let _ : JacobsonSpace X := by
    change JacobsonSpace (PrimeSpectrum (Polynomial B))
    infer_instance
  have hD : closure D = C := closure_inter_closedPoints isClosed_closure
  have hDi : IsIrreducible D := by
    rw [← isIrreducible_iff_closure, hD]
    exact isIrreducible_singleton.closure
  let f : D → LocalizedPoint X M := fun y =>
    ⟨y, ⊥, by
      have h : (y : X) ≠ x := fun h => hx (h ▸ y.property.2)
      simp [M, h]⟩
  have hf : Continuous f := by
    apply continuous_generateFrom_iff.mpr
    rintro V ⟨U, t, rfl⟩
    by_cases ht : t = 0
    · subst t
      have hh : f ⁻¹' basic X M U 0 = ∅ := by
        ext y
        simp [basic, f]
      rw [hh]
      exact isOpen_empty
    · have hh : f ⁻¹' basic X M U t = Subtype.val ⁻¹' (U : Set X) := by
        ext y
        change (∃ h : (y : X) ∈ U, X.presheaf.germ U y h t ∉ (⊥ : Ideal _)) ↔ (y : X) ∈ U
        constructor
        · exact fun h => h.choose
        · intro h
          refine ⟨h, ?_⟩
          simpa using fun hz => ht (germ_injective_of_isIntegral X y h (by simpa using hz))
      rw [hh]
      exact U.isOpen.preimage continuous_subtype_val
  let p := @LocalizedPoint.base X M
  have hp : Continuous p := by
    apply continuous_def.mpr
    intro V hV
    let U : X.Opens := ⟨V, hV⟩
    have hh : p ⁻¹' V = basic X M U 1 := by
      ext y
      change y.base ∈ U ↔ ∃ h : y.base ∈ U, X.presheaf.germ U y.base h 1 ∉ y.prime.asIdeal
      simp only [map_one]
      exact ⟨fun h => ⟨h, Ideal.one_notMem _⟩, fun h => h.choose⟩
    rw [hh]
    exact isOpen_generateFrom_of_mem ⟨U, 1, rfl⟩
  let _ : IrreducibleSpace D := isIrreducible_iff_irreducibleSpace.mp hDi
  have hF : IsIrreducible (range f) := by
    rw [← image_univ]
    exact (IrreducibleSpace.isIrreducible_univ D).image f hf.continuousOn
  obtain ⟨z, hz⟩ := QuasiSober.sober hF.closure isClosed_closure
  have hpx : IsGenericPoint (p z) C := by
    have h := hz.image hp
    rw [closure_image_closure hp] at h
    have he : p '' range f = D := by
      ext y
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact w.property
      · intro hy
        exact ⟨f ⟨y, hy⟩, mem_range_self _, rfl⟩
    rwa [he, hD] at h
  have hb : z.base = x := hpx.eq isGenericPoint_closure
  have hzprime : z.prime = IsLocalRing.closedPoint _ := by
    simpa [M,hb] using z.selected
  let V := basic X M ⊤ s
  have hV : IsOpen V := isOpen_generateFrom_of_mem ⟨⊤, s, rfl⟩
  let w := Classical.arbitrary D
  have hw : f w ∈ V := by
    refine ⟨trivial, ?_⟩
    change X.presheaf.germ ⊤ w trivial s ∉ (⊥ : Ideal _)
    simp only [Ideal.mem_bot]
    intro h
    exact hs (germ_injective_of_isIntegral X (U := ⊤) w trivial (by simpa using h))
  have hzV : z ∈ V := (hz.mem_open_set_iff hV).mpr
    ⟨f w, subset_closure (mem_range_self _), hw⟩
  obtain ⟨h, hh⟩ := hzV
  rw [hzprime] at hh
  apply hsu
  have hu : IsUnit (X.presheaf.germ ⊤ z.base h s) := IsLocalRing.notMem_maximalIdeal.mp hh
  rwa [hb] at hu
