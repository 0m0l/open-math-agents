import OMAStatements.S_mo_345678
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/- Crux. For every universe u and every field K : Type u, there exist a scheme X : Scheme.{u},
a proper quasi-compact morphism x : X ⟶ Spec K, and points a, b, c of X, such that X is reduced,
the closures of {a} and {b} cover X, c lies in both closures, a does not lie in the closure
of {b}, and b does not lie in the closure of {a}. Take the reduced union of two coordinate
lines in the projective plane. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u

noncomputable section

private abbrev CoordRing (K : Type u) [Field K] := MvPolynomial (Fin 3) K
private abbrev coordGrading (K : Type u) [Field K] :=
  MvPolynomial.homogeneousSubmodule (Fin 3) K

local instance coordinateGradedAlgebra (K : Type u) [Field K] :
    GradedAlgebra (coordGrading K) := MvPolynomial.gradedAlgebra

section

variable {K : Type u} [Field K]

private noncomputable def eraseVars (s : Finset (Fin 3)) : CoordRing K →ₐ[K] CoordRing K :=
  MvPolynomial.aeval fun i ↦ if i ∈ s then 0 else MvPolynomial.X i

@[simp] private theorem eraseVars_X (s : Finset (Fin 3)) (i : Fin 3) :
    eraseVars (K := K) s (MvPolynomial.X i) = if i ∈ s then 0 else MvPolynomial.X i := by
  simp [eraseVars]

private noncomputable def eraseVarsGraded (s : Finset (Fin 3)) :
    coordGrading K →+*ᵍ coordGrading K where
  __ := (eraseVars (K := K) s).toRingHom
  map_mem {n p} hp := by
    change (MvPolynomial.eval₂ MvPolynomial.C
      (fun i ↦ if i ∈ s then 0 else MvPolynomial.X i) p).IsHomogeneous n
    have h (i : Fin 3) :
        (if i ∈ s then (0 : CoordRing K) else MvPolynomial.X i).IsHomogeneous 1 := by
      split
      · exact MvPolynomial.isHomogeneous_zero _ _ _
      · exact MvPolynomial.isHomogeneous_X K i
    simpa only [one_mul] using hp.eval₂ _ _ (MvPolynomial.isHomogeneous_C _) h

private noncomputable def varIdeal (s : Finset (Fin 3)) : HomogeneousIdeal (coordGrading K) :=
  (⊥ : HomogeneousIdeal (coordGrading K)).comap (eraseVarsGraded s)

private theorem mem_varIdeal_iff (s : Finset (Fin 3)) (p : CoordRing K) :
    p ∈ varIdeal (K := K) s ↔ eraseVars s p = 0 := by
  change eraseVars (K := K) s p ∈ (⊥ : HomogeneousIdeal (coordGrading K)).toIdeal ↔ _
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot]

private theorem varIdeal_mono {s t : Finset (Fin 3)} (hst : s ⊆ t) :
    varIdeal (K := K) s ≤ varIdeal t := by
  have he : (eraseVars (K := K) t).comp (eraseVars s) = eraseVars t := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i ∈ s
    · simp [hi, hst hi]
    · simp [hi]
  intro p hp
  rw [mem_varIdeal_iff] at hp ⊢
  rw [← he]
  simp [hp]

private theorem var_mem_iff (s : Finset (Fin 3)) (i : Fin 3) :
    (MvPolynomial.X i : CoordRing K) ∈ varIdeal (K := K) s ↔ i ∈ s := by
  rw [mem_varIdeal_iff, eraseVars_X]
  by_cases hi : i ∈ s <;> simp [hi, MvPolynomial.X_ne_zero]

private noncomputable def coordPoint (s : Finset (Fin 3)) (h : (2 : Fin 3) ∉ s) :
    ProjectiveSpectrum (coordGrading K) where
  asHomogeneousIdeal := varIdeal s
  isPrime := by
    change (((⊥ : HomogeneousIdeal (coordGrading K)).comap (eraseVarsGraded s)).toIdeal).IsPrime
    rw [HomogeneousIdeal.toIdeal_comap, HomogeneousIdeal.toIdeal_bot]
    exact Ideal.comap_isPrime _ _
  not_irrelevant_le hle :=
    h ((var_mem_iff s 2).mp (hle (HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 1)
      (MvPolynomial.isHomogeneous_X K 2))))

private theorem mem_coordClosure (s t : Finset (Fin 3)) (hs : (2 : Fin 3) ∉ s)
    (ht : (2 : Fin 3) ∉ t) :
    coordPoint (K := K) t ht ∈ closure ({coordPoint s hs} : Set (ProjectiveSpectrum (coordGrading K))) ↔
      varIdeal (K := K) s ≤ varIdeal t := by
  rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    ProjectiveSpectrum.vanishingIdeal_singleton]
  rfl

end

private def coordinateConstants (K : Type u) [Field K] : K ≃+* (coordGrading K 0) := by
  let f : K →+* (coordGrading K 0) :=
    { toFun := fun k ↦ ⟨MvPolynomial.C k, MvPolynomial.isHomogeneous_C _ k⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  apply RingEquiv.ofBijective f
  constructor
  · intro a b h
    exact MvPolynomial.C_injective _ _ (congrArg Subtype.val h)
  · intro p
    have hp : (p : CoordRing K) ∈ MvPolynomial.homogeneousSubmodule (Fin 3) K 0 := p.2
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hp
    obtain ⟨r, hr⟩ := hp
    exact ⟨r, Subtype.ext hr⟩

private def projectiveMap (K : Type u) [Field K] :
    Proj (coordGrading K) ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (coordGrading K) ≫ Spec.map (coordinateConstants K).toCommRingCatIso.hom

private instance finiteTypeDegreeZero (K : Type u) [Field K] :
    Algebra.FiniteType (coordGrading K 0) (CoordRing K) := by
  rw [← RingHom.finiteType_algebraMap]
  apply RingHom.FiniteType.of_comp_finiteType (f := (coordinateConstants K).toRingHom)
  change (algebraMap K (CoordRing K)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

private instance projectiveMap_proper (K : Type u) [Field K] : IsProper (projectiveMap K) := by
  unfold projectiveMap
  infer_instance

private instance projectiveMap_quasiCompact (K : Type u) [Field K] :
    QuasiCompact (projectiveMap K) := by
  unfold projectiveMap
  infer_instance

private theorem vanishingSubschemeReduced (P : Scheme.{u}) (Z : TopologicalSpace.Closeds P) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  haveI (U : I.subschemeCover.openCover.I₀) : IsReduced (I.subschemeCover.openCover.X U) := by
    change P.affineOpens at U
    have : _root_.IsReduced (Γ(P, U.1) ⧸ I.ideal U) := by
      apply (Ideal.isRadical_iff_quotient_reduced _).mp
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
      apply PrimeSpectrum.isRadical_vanishingIdeal
    exact inferInstanceAs (IsReduced (Spec (CommRingCat.of (Γ(P, U.1) ⧸ I.ideal U))))
  exact IsReduced.of_openCover I.subscheme I.subschemeCover.openCover

private theorem crossingLines (K : Type u) [Field K] :
    ∃ (X : Scheme.{u}) (x : X ⟶ Spec (CommRingCat.of K)),
      IsProper x ∧ QuasiCompact x ∧ IsReduced X ∧
        ∃ a b c : X, closure ({a} : Set X) ∪ closure {b} = Set.univ ∧
          c ∈ closure ({a} : Set X) ∧ c ∈ closure ({b} : Set X) ∧
          a ∉ closure ({b} : Set X) ∧ b ∉ closure ({a} : Set X) := by
  let P := Proj (coordGrading K)
  let a : P := coordPoint {0} (by decide)
  let b : P := coordPoint {1} (by decide)
  let c : P := coordPoint {0, 1} (by decide)
  have hca : c ∈ closure ({a} : Set P) := by
    apply (mem_coordClosure _ _ _ _).2
    apply varIdeal_mono
    simp
  have hcb : c ∈ closure ({b} : Set P) := by
    apply (mem_coordClosure _ _ _ _).2
    apply varIdeal_mono
    simp
  have hab : a ∉ closure ({b} : Set P) := by
    intro h
    have hle := (mem_coordClosure _ _ _ _).1 h
    have hv := (var_mem_iff (K := K) {1} 1).2 (by simp)
    have he := (var_mem_iff (K := K) {0} 1).1 (hle hv)
    exact (by decide : (1 : Fin 3) ∉ ({0} : Finset _)) he
  have hba : b ∉ closure ({a} : Set P) := by
    intro h
    have hle := (mem_coordClosure _ _ _ _).1 h
    have hv := (var_mem_iff (K := K) {0} 0).2 (by simp)
    have he := (var_mem_iff (K := K) {1} 0).1 (hle hv)
    exact (by decide : (0 : Fin 3) ∉ ({1} : Finset _)) he
  let Z : TopologicalSpace.Closeds P :=
    ⟨closure ({a} : Set P) ∪ closure {b}, isClosed_closure.union isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let X := I.subscheme
  have hrange : Set.range I.subschemeι = (Z : Set P) := by simp [I]
  obtain ⟨a', ha'⟩ : a ∈ Set.range I.subschemeι := by
    rw [hrange]
    exact Or.inl (subset_closure (Set.mem_singleton a))
  obtain ⟨b', hb'⟩ : b ∈ Set.range I.subschemeι := by
    rw [hrange]
    exact Or.inr (subset_closure (Set.mem_singleton b))
  obtain ⟨c', hc'⟩ : c ∈ Set.range I.subschemeι := by
    rw [hrange]
    exact Or.inl hca
  have hx (q : X) :
      closure ({q} : Set X) = I.subschemeι ⁻¹' closure ({I.subschemeι q} : Set P) := by
    rw [I.subschemeι.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton]
  refine ⟨X, I.subschemeι ≫ projectiveMap K, inferInstance, inferInstance,
    vanishingSubschemeReduced P Z, a', b', c', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx, hx, ha', hb', ← Set.preimage_union]
    apply Set.eq_univ_of_forall
    intro t
    have ht : I.subschemeι t ∈ (Z : Set P) := hrange ▸ Set.mem_range_self t
    exact ht
  · rw [hx, ha', Set.mem_preimage, hc']
    exact hca
  · rw [hx, hb', Set.mem_preimage, hc']
    exact hcb
  · rw [hx, hb', Set.mem_preimage, ha']
    exact hab
  · rw [hx, ha', Set.mem_preimage, hb']
    exact hba

private theorem identityTorsor {S X : Scheme.{u}} (x : X ⟶ S)
    [GrpObj (Over.mk (𝟙 S))] :
    OMA.S_mo_345678.HasTorsorAction (𝟙 S) x (𝟙 X) := by
  unfold OMA.S_mo_345678.HasTorsorAction
  dsimp only
  let G := Over.mk (pullback.snd (𝟙 S) x)
  let Y := Over.mk (𝟙 X)
  letI : GrpObj G := Over.grpObjMkPullbackSnd
  letI action : ModObj G Y := ModObj.trivialAction G Y
  refine ⟨action, ?_⟩
  apply ModObj.isIso_leftSMul_iff.2
  intro Z a b
  let toY : IsTerminal Y := Over.mkIdTerminal
  let f : G ⟶ Y := Over.homMk (pullback.snd (𝟙 S) x) (Category.comp_id _).symm
  haveI : IsIso ((Over.forget X).map f) :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 S) x))
  haveI : IsIso f := isIso_of_reflects_iso f (Over.forget X)
  let toG : IsTerminal G := toY.ofIso (asIso f).symm
  refine ⟨toG.from Z, toY.hom_ext _ _, fun f _ ↦ toG.hom_ext _ _⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345678.main) := by
  intro claim
  let K : Type _ := ULift ℚ
  let S := Spec (CommRingCat.of K)
  obtain ⟨X, x, hp, hq, hr, a, b, c, hab, hca, hcb, hab', hba'⟩ := crossingLines K
  have hcX : ConnectedSpace X := by
    rw [connectedSpace_iff_univ, ← hab]
    exact IsConnected.union ⟨c, hca, hcb⟩
      (isIrreducible_singleton.closure.isConnected) (isIrreducible_singleton.closure.isConnected)
  let A : Set X := closure {a}
  let B : Set X := closure {b}
  have hcover (t : X) : t ∈ A ∪ B := hab.symm ▸ Set.mem_univ t
  let U := (A ∩ B)ᶜ
  have hU : IsOpen U := (isClosed_closure.inter isClosed_closure).isOpen_compl
  have hdU : Dense U := by
    have ha : a ∈ U := fun ha ↦ hab' ha.2
    have hb : b ∈ U := fun hb ↦ hba' hb.1
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro t
    exact (hcover t).elim (fun ht ↦ closure_mono (Set.singleton_subset_iff.mpr ha) ht)
      (fun ht ↦ closure_mono (Set.singleton_subset_iff.mpr hb) ht)
  letI : GrpObj (Over.mk (𝟙 S)) := GrpObj.instTensorUnit
  obtain ⟨V, _, hdV, hVU, hconn⟩ :=
    claim K S X X (𝟙 S) x (𝟙 X) (identityTorsor x) U hU hdU
  change _root_.IsConnected V at hconn
  have hA : (V ∩ A).Nonempty := by
    obtain ⟨t, htB, htV⟩ := hdV.inter_open_nonempty Bᶜ isClosed_closure.isOpen_compl ⟨a, hab'⟩
    exact ⟨t, htV, (hcover t).resolve_right htB⟩
  have hB : (V ∩ B).Nonempty := by
    obtain ⟨t, htA, htV⟩ := hdV.inter_open_nonempty Aᶜ isClosed_closure.isOpen_compl ⟨b, hba'⟩
    exact ⟨t, htV, (hcover t).resolve_left htA⟩
  obtain ⟨t, htV, htAB⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected A B
    isClosed_closure isClosed_closure (fun {t} _ ↦ hcover t) hA hB
  exact hVU htV htAB

end
