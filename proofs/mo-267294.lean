import OMAStatements.S_mo_267294

open OMA.S_mo_267294 AlgebraicGeometry Set TopologicalSpace PrimeSpectrum Polynomial in
open scoped Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_267294.main := by
  classical
  let R := CommRingCat.of ℚ[X][X]
  let S := Spec R
  let e := evalRingHom (0 : ℚ[X])
  let x : S := comap e ⊥
  have hx : ¬IsClosed ({x} : Set S) := fun h =>
    not_isField ℚ <| Ring.isField_iff_maximal_bot.2 <|
      (isClosed_singleton_iff_isMaximal _).1 <|
        (isClosedEmbedding_comap_of_surjective _ e fun n => ⟨C n, by simp [e]⟩).isClosed_iff_image_isClosed.2
          (by rwa [image_singleton])
  let s := (Scheme.ΓSpecIso R).inv X
  have hs : s ≠ 0 := fun h => by simpa [s, R] using congrArg (Scheme.ΓSpecIso R).hom h
  have hsu : ¬IsUnit (S.presheaf.germ ⊤ x trivial s) := by
    rw [← Scheme.mem_basicOpen_top, show S.basicOpen s = PrimeSpectrum.basicOpen (X : ℚ[X][X]) from
      basicOpen_eq_of_affine _]
    change ¬X ∉ (comap e ⊥).asIdeal
    simp [e]
  let M : PrimeSystem S := fun y => if y = x then {IsLocalRing.closedPoint _} else univ
  refine ⟨S, M, fun y => by
    by_cases h : y = x <;> simp [M, h, IsLocalRing.isClosed_singleton_closedPoint, isClosed_univ],
    fun _ => ⟨fun E => ?_⟩⟩
  have := E.isClosedEmbedding.quasiSober
  have : JacobsonSpace S := inferInstanceAs (JacobsonSpace (PrimeSpectrum ℚ[X][X]))
  let D : Set S := closure {x} ∩ closedPoints S
  have hD : closure D = closure {x} := closure_inter_closedPoints isClosed_closure
  have hDi : IsIrreducible D := isIrreducible_iff_closure.1 (hD ▸ isIrreducible_singleton.closure)
  let f : D → LocalizedPoint S M := fun y =>
    ⟨y, ⊥, by simp [M, show (y : S) ≠ x from fun h => hx (h ▸ y.2.2)]⟩
  have hg {U} {t : Γ(S, U)} (ht : t ≠ 0) (y : D) (h : (y : S) ∈ U) :
      S.presheaf.germ U y h t ∉ (⊥ : Ideal _) :=
    fun hz => ht <| germ_injective_of_isIntegral S y h (by simpa using hz)
  have hf : Continuous f := continuous_generateFrom_iff.2 <| by
    rintro _ ⟨U, t, rfl⟩
    by_cases ht : t = 0
    · subst t; convert isOpen_empty; ext y; simp [basic, f]
    · convert U.isOpen.preimage continuous_subtype_val
      ext y; exact ⟨(·.1), fun h => ⟨h, hg ht y h⟩⟩
  have hp : Continuous (@LocalizedPoint.base S M) := continuous_def.2 fun V hV => by
    let U : S.Opens := ⟨V, hV⟩
    rw [show LocalizedPoint.base ⁻¹' V = basic S M U 1 by
      ext y; exact ⟨fun h => ⟨h, by simp [Ideal.one_notMem]⟩, (·.1)⟩]
    exact isOpen_generateFrom_of_mem ⟨U, 1, rfl⟩
  have : IrreducibleSpace D := isIrreducible_iff_irreducibleSpace.1 hDi
  have hF : IsIrreducible (range f) :=
    image_univ ▸ (IrreducibleSpace.isIrreducible_univ D).image f hf.continuousOn
  obtain ⟨z, hz⟩ := QuasiSober.sober hF.closure isClosed_closure
  have hb : z.base = x := by
    have h := hz.image hp
    rw [closure_image_closure hp, ← range_comp,
      show LocalizedPoint.base ∘ f = Subtype.val from rfl, Subtype.range_coe, hD] at h
    exact h.eq isGenericPoint_closure
  have hzp : z.prime = IsLocalRing.closedPoint _ := by simpa [M, hb] using z.selected
  obtain ⟨w, hw⟩ := hDi.nonempty
  obtain ⟨_, hh⟩ := (hz.mem_open_set_iff (isOpen_generateFrom_of_mem ⟨⊤, s, rfl⟩)).2
    ⟨f ⟨w, hw⟩, subset_closure (mem_range_self _), trivial, hg hs ⟨w, hw⟩ trivial⟩
  rw [hzp] at hh
  exact hsu (hb ▸ IsLocalRing.notMem_maximalIdeal.1 hh)
