import OMAStatements.S_mo_258797

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open OMA.S_mo_258797

namespace OMA.P_mo_258797

noncomputable abbrev A : Scheme := Spec (CommRingCat.of ℚ[X])

noncomputable def sqRing : ℚ[X] →+* ℚ[X] := compRingHom (X ^ 2)

noncomputable def negRing : ℚ[X] →+* ℚ[X] := compRingHom (-X)

noncomputable def sq : A ⟶ A := Spec.map (CommRingCat.ofHom sqRing)

noncomputable def neg : A ⟶ A := Spec.map (CommRingCat.ofHom negRing)

noncomputable def base : A ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

lemma sq_base : sq ≫ base = base := by
  rw [sq, base, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (C a).comp (X ^ 2) = C a
  exact C_comp

lemma neg_sq : neg ≫ sq = sq := by
  rw [neg, sq, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change ((C a).comp (X ^ 2)).comp (-X) = (C a).comp (X ^ 2)
    simp
  · change ((X : ℚ[X]).comp (X ^ 2)).comp (-X) = X.comp (X ^ 2)
    simp

set_option maxHeartbeats 1000000 in
lemma sq_finite : IsFinite sq := by
  rw [sq, IsFinite.SpecMap_iff]
  change sqRing.Finite
  let coeffs : Algebra ℚ[X] ℚ[X] := sqRing.toAlgebra
  letI : Module ℚ[X] ℚ[X] := @Algebra.toModule _ _ _ _ coeffs
  change Module.Finite ℚ[X] ℚ[X]
  classical
  refine ⟨⟨{1, X}, ?_⟩⟩
  apply top_unique
  intro p _
  let M : Submodule ℚ[X] ℚ[X] := Submodule.span ℚ[X] (↑({1, X} : Finset ℚ[X]))
  change p ∈ M
  have h₁ : (1 : ℚ[X]) ∈ M := Submodule.subset_span (by simp)
  have hX : (X : ℚ[X]) ∈ M := Submodule.subset_span (by simp)
  have hdecomp (p : ℚ[X]) : ∃ a b : ℚ[X], p = sqRing a + sqRing b * X := by
    refine p.induction_on ?_ ?_ ?_
    · intro c
      exact ⟨C c, 0, by simp [sqRing]⟩
    · rintro p q ⟨a, b, ha⟩ ⟨c, d, hc⟩
      refine ⟨a + c, b + d, ?_⟩
      simp only [ha, hc, map_add]
      ring
    · rintro m c ⟨a, b, h⟩
      refine ⟨b * X, a, ?_⟩
      have hsq : sqRing X = X ^ 2 := X_comp
      rw [pow_succ, ← mul_assoc, h, map_mul, hsq]
      ring
  obtain ⟨a, b, rfl⟩ := hdecomp p
  have ha := M.smul_mem a h₁
  have hb := M.smul_mem b hX
  change sqRing a * 1 ∈ M at ha
  change sqRing b * X ∈ M at hb
  exact M.add_mem (by simpa using ha) hb

noncomputable abbrev U : A.Opens := PrimeSpectrum.basicOpen (X - 1)

noncomputable abbrev V : A.Opens := sq ⁻¹ᵁ U

noncomputable def point (a : ℚ) : A :=
  PrimeSpectrum.comap (evalRingHom a) (⊥ : PrimeSpectrum ℚ)

lemma point_mem (a : ℚ) (p : ℚ[X]) :
    p ∈ (point a).asIdeal ↔ p.eval a = 0 := by
  change p ∈ Ideal.comap (evalRingHom a) (⊥ : Ideal ℚ) ↔ _
  simp

lemma zero_V : point 0 ∈ V := by
  change ¬ sqRing (X - 1) ∈ (point 0).asIdeal
  rw [point_mem]
  norm_num [sqRing, sub_comp, pow_comp]

lemma minus_U : point (-1) ∈ U := by
  change ¬ (X - 1 : ℚ[X]) ∈ (point (-1)).asIdeal
  rw [point_mem]
  norm_num [eval_sub]

lemma neg_minus_not_U : neg (point (-1)) ∉ U := by
  change ¬ (¬ negRing (X - 1) ∈ (point (-1)).asIdeal)
  rw [point_mem]
  norm_num [negRing, sub_comp, eval_sub]

lemma V_le_U : V ≤ U := by
  intro x hx
  change ¬ sqRing (X - 1) ∈ x.asIdeal at hx
  change ¬ (X - 1 : ℚ[X]) ∈ x.asIdeal
  intro h
  apply hx
  have hp : sqRing (X - 1) = (X + 1) * (X - 1) := by
    simp [sqRing, sub_comp]
    ring
  rw [hp]
  exact x.asIdeal.mul_mem_left _ h

noncomputable def inc : V.toScheme ⟶ U.toScheme := A.homOfLE V_le_U

noncomputable def negV : V.toScheme ⟶ V.toScheme :=
  IsOpenImmersion.lift V.ι (V.ι ≫ neg) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change sq (neg (V.ι x)) ∈ U
    have he : sq (neg (V.ι x)) = sq (V.ι x) :=
      congrArg (fun f : A ⟶ A => f (V.ι x)) neg_sq
    rw [he]
    exact x.property)

lemma inc_ι : inc ≫ U.ι = V.ι := Scheme.homOfLE_ι A V_le_U

lemma negV_ι : negV ≫ V.ι = V.ι ≫ neg := IsOpenImmersion.lift_fac _ _ _

noncomputable def f : V.toScheme ⟶ U.toScheme := morphismRestrict sq U

lemma negV_f : negV ≫ f = f := by
  rw [← cancel_mono U.ι, Category.assoc]
  dsimp only [f]
  rw [morphismRestrict_ι, ← Category.assoc, negV_ι, Category.assoc, neg_sq]

lemma f_base : f ≫ (U.ι ≫ base) = inc ≫ (U.ι ≫ base) := by
  rw [← Category.assoc, ← Category.assoc, inc_ι]
  dsimp only [f]
  rw [morphismRestrict_ι, Category.assoc, sq_base]

lemma open_variety (T : A.Opens) (hT : Nonempty T.toScheme) :
    IsVariety (T.ι ≫ base) := by
  have : Nonempty T.toScheme := hT
  have : IsIntegral A := inferInstanceAs (IsIntegral (Spec (CommRingCat.of ℚ[X])))
  have : NoetherianSpace A :=
    inferInstanceAs (NoetherianSpace (Spec (CommRingCat.of ℚ[X])))
  have : NoetherianSpace T.toScheme := inferInstanceAs (NoetherianSpace (T : Set A))
  have : IsSeparated base :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* ℚ[X]))))
  have : LocallyOfFiniteType base := by
    apply HasRingHomProperty.Spec_iff.mpr
    rw [CommRingCat.hom_ofHom, ← Polynomial.algebraMap_eq]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact ⟨isIntegral_of_isOpenImmersion T.ι, inferInstance, inferInstance, inferInstance⟩

lemma inc_dense : DenseRange inc := by
  have : IsIntegral A := inferInstanceAs (IsIntegral (Spec (CommRingCat.of ℚ[X])))
  have : Nonempty U.toScheme := ⟨⟨point (-1), minus_U⟩⟩
  have : Nonempty V.toScheme := ⟨⟨point 0, zero_V⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsOpenImmersion inc := inferInstanceAs (IsOpenImmersion (A.homOfLE V_le_U))
  exact inc.isOpenMap.denseRange_of_isPreirreducibleSpace

lemma no_extension {D : Scheme} (j g : U.toScheme ⟶ D) [IsFinite g]
    (comm : inc ≫ g = f ≫ j) : False := by
  let P := pullback g g
  let a : P ⟶ U.toScheme := pullback.fst g g
  let b : P ⟶ U.toScheme := pullback.snd g g
  let s : P ⟶ A := a ≫ U.ι ≫ neg
  let t : P ⟶ A := b ≫ U.ι
  let e := equalizer.ι s t
  let q := e ≫ a
  have : A.IsSeparated := inferInstanceAs (Spec (CommRingCat.of ℚ[X])).IsSeparated
  have : IsFinite a := inferInstanceAs (IsFinite (pullback.fst g g))
  have : IsClosedImmersion e := inferInstanceAs (IsClosedImmersion (equalizer.ι s t))
  have : IsFinite q := inferInstanceAs (IsFinite (e ≫ a))
  have hk : inc ≫ g = (negV ≫ inc) ≫ g := by
    rw [Category.assoc, comm, ← Category.assoc, negV_f]
  let k : V.toScheme ⟶ P := pullback.lift inc (negV ≫ inc) hk
  have hks : k ≫ s = k ≫ t := by
    dsimp only [k, s, t, a, b]
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc negV,
      ← Category.assoc inc, inc_ι, negV_ι]
  let l := equalizer.lift k hks
  have hl : l ≫ q = inc := by
    dsimp only [l, q, e, k, a]
    rw [equalizer.lift_ι_assoc, pullback.lift_fst]
  have hr : Set.range inc ⊆ Set.range q := by
    rintro _ ⟨x, rfl⟩
    exact ⟨l x, congrArg (fun u : V.toScheme ⟶ U.toScheme => u x) hl⟩
  have hc : IsClosed (Set.range q) := q.isClosedMap.isClosed_range
  let x : U.toScheme := ⟨point (-1), minus_U⟩
  obtain ⟨y, hy⟩ := hc.closure_subset_iff.mpr hr (inc_dense x)
  have he : neg (U.ι (q y)) = U.ι (b (e y)) :=
    congrArg (fun u : equalizer s t ⟶ A => u y) (equalizer.condition s t)
  rw [hy] at he
  exact neg_minus_not_U (he ▸ (b (e y)).property)

end OMA.P_mo_258797

open OMA.P_mo_258797

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258797.main) := by
  intro extend
  have : IsFinite sq := sq_finite
  have hi : IsOpenImmersion inc := inferInstanceAs (IsOpenImmersion (A.homOfLE V_le_U))
  have hf : IsFinite f := inferInstanceAs (IsFinite (morphismRestrict sq U))
  have hU := open_variety U ⟨⟨point (-1), minus_U⟩⟩
  obtain ⟨D, _, j, g, _, _, hg, _, _, comm⟩ :=
    extend ℚ U.toScheme V.toScheme U.toScheme (U.ι ≫ base) (U.ι ≫ base)
      hU hU inc f hi inc_dense hf f_base
  have : IsFinite g := hg
  exact no_extension j g comm
