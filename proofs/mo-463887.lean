import OMAStatements.S_mo_463887

-- Problem: mo-463887
-- Credit: @apullin

open AlgebraicGeometry CategoryTheory OMA.S_mo_463887

noncomputable section

open MvPolynomial in
lemma projClosed (n : ℕ) : UniversallyClosed (projCStruct n) := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  let A := homogeneousSubmodule (Fin (n + 1)) ℂ
  haveI : IsScalarTower ℂ (A 0) (MvPolynomial (Fin (n + 1)) ℂ) :=
    ⟨fun r a b => show (r • a.val) * b = r • (a.val * b) from smul_mul_assoc r a.val b⟩
  haveI : Algebra.FiniteType (A 0) (MvPolynomial (Fin (n + 1)) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))) := by
    apply IsClosedImmersion.spec_of_surjective
    intro p
    refine ⟨coeff 0 p.val, Subtype.ext ?_⟩
    exact (totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous _).mpr p.property)).symm
  change UniversallyClosed (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))))
  infer_instance

-- Global sections form a field. Each point induces an injection with the same right inverse.
lemma sameApp {X : Scheme.{0}} {s : X ⟶ baseC} [IsIntegral X] [hs : UniversallyClosed s]
    (x y : ComplexPts s) : x.val.appTop = y.val.appTop := by
  letI := (@isField_of_universallyClosed X ℂ _ s _ hs).toField
  haveI : Nontrivial Γ(baseC, ⊤) := by
    unfold baseC
    infer_instance
  haveI : Mono x.val.appTop := ConcreteCategory.mono_of_injective _ x.val.appTop.hom.injective
  have a : s.appTop ≫ x.val.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, x.property, Scheme.Hom.id_appTop]
  have b : s.appTop ≫ y.val.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, y.property, Scheme.Hom.id_appTop]
  have c : x.val.appTop ≫ s.appTop = 𝟙 _ := by
    rw [← cancel_mono x.val.appTop, Category.assoc, a, Category.comp_id, Category.id_comp]
  calc
    _ = x.val.appTop ≫ s.appTop ≫ y.val.appTop := by rw [b, Category.comp_id]
    _ = _ := by rw [← Category.assoc, c, Category.id_comp]

lemma evalTop_eq {X : Scheme.{0}} {s : X ⟶ baseC} (x y : ComplexPts s)
    (h : x.val.appTop = y.val.appTop) (g : Γ(X, ⊤)) :
    evalReg ⊤ g x le_rfl = evalReg ⊤ g y le_rfl := by
  have hx : x.val.appLE ⊤ ⊤ le_rfl = x.val.appTop := Scheme.Hom.appLE_eq_app _
  have hy : y.val.appLE ⊤ ⊤ le_rfl = y.val.appTop := Scheme.Hom.appLE_eq_app _
  unfold evalReg
  rw [hx, hy, h]

-- The definition permits V = ⊤, so only global sections have to be tested.
lemma holomorphic_of_global {X : Scheme.{0}} {s : X ⟶ baseC} [IsIntegral X]
    [UniversallyClosed s] {d : ℕ} (f : openBall d → ComplexPts s) : IsHolomorphic f := by
  intro z
  refine ⟨{w | ‖w‖ < 1}, ⊤, isOpen_lt continuous_norm continuous_const, z.property,
    fun w hw => ⟨hw, le_rfl⟩, fun g => ?_⟩
  apply (differentiableOn_const (c := evalReg ⊤ g (f z) le_rfl)).congr
  intro w hw
  rw [dif_pos ⟨hw, le_rfl⟩]
  exact evalTop_eq _ _ (sameApp _ _) g

lemma ptExists {X : Scheme.{0}} (s : X ⟶ baseC) [IsIntegral X] [LocallyOfFiniteType s] :
    Nonempty (ComplexPts s) := by
  unfold baseC at *
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X)) isOpen_univ.isLocallyClosed
  exact ⟨(pointEquivClosedPoint s).symm ⟨x, hx⟩⟩

lemma ptZero {X : Scheme.{0}} [IsIntegral X] (hd : topologicalKrullDim X ≤ 0) :
    Subsingleton (closedPoints X) := by
  constructor
  intro x y
  let A : TopologicalSpace.IrreducibleCloseds X := ⟨{y.val}, isIrreducible_singleton, y.property⟩
  let B : TopologicalSpace.IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have h : B ≤ A := Order.krullDim_nonpos_iff_forall_isMax.mp hd A (show A ≤ B from Set.subset_univ _)
  exact Subtype.ext (show x.val ∈ ({y.val} : Set X) from h (Set.mem_univ x.val))

-- Encode each homogeneous prime by a finite generating set of polynomials.
open Cardinal in
lemma projBound (n : ℕ) : mk (projC n) ≤ mk ℂ := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  let R := MvPolynomial (Fin (n + 1)) ℂ
  change mk (ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) ≤ _
  calc
    _ ≤ mk (Ideal R) := mk_le_of_injective
      (f := fun x => x.asHomogeneousIdeal.toIdeal)
      (fun _ _ h => ProjectiveSpectrum.ext (HomogeneousIdeal.ext h))
    _ ≤ mk (Finset R) := mk_le_of_surjective
      (f := fun s : Finset R => Ideal.span (s : Set R))
      (fun I => isNoetherian_def.mp (inferInstance : _root_.IsNoetherian R R) I)
    _ = mk R := mk_finset_of_infinite _
    _ ≤ mk ℂ := MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le le_rfl (mk_le_aleph0.trans (aleph0_le_mk _))) (aleph0_le_mk _))

open Cardinal in
lemma ballBound (d : ℕ) (hd : 0 < d) : mk ℂ ≤ mk (openBall d) := by
  let i : Fin d := ⟨0, hd⟩
  let E := EuclideanSpace ℂ (Fin d)
  have h : Function.Injective (EuclideanSpace.single i : ℂ → E) := by
    intro a b e
    simpa using congrArg (fun z : EuclideanSpace ℂ (Fin d) => z i) e
  let e : E ≃ₜ Metric.ball (0 : E) 1 := Homeomorph.unitBall
  let j : Metric.ball (0 : E) 1 → openBall d :=
    fun z => ⟨z.val, by simpa only [Metric.mem_ball, dist_zero_right] using z.property⟩
  have hj : Function.Injective j := fun _ _ hxy =>
    Subtype.ext (congrArg (fun z : openBall d => z.val) hxy)
  exact mk_le_of_injective (hj.comp (e.injective.comp h))

theorem OMA.solution : type_of% @OMA.S_mo_463887.main := by
  intro X s d h
  obtain ⟨hX, hs, hdim, n, i, hi, hcomp⟩ := h
  haveI : UniversallyClosed s := by
    haveI := projClosed n
    rw [← hcomp]
    infer_instance
  haveI : LocallyOfFiniteType s := by infer_instance
  haveI := ptExists s
  have e : ComplexPts s ≃ closedPoints X := by
    unfold baseC at *
    exact pointEquivClosedPoint s
  by_cases hd : d = 0
  · haveI := ptZero (X := X) (by simpa [hd] using hdim.le)
    let x : ComplexPts s := Classical.arbitrary _
    exact ⟨fun _ => x, holomorphic_of_global _, fun y =>
      ⟨⟨0, by simp⟩, e.injective (Subsingleton.elim _ _)⟩⟩
  · have bound : Cardinal.mk (ComplexPts s) ≤ Cardinal.mk (openBall d) := by
      calc
        _ ≤ Cardinal.mk X := Cardinal.mk_le_of_injective (Subtype.val_injective.comp e.injective)
        _ ≤ Cardinal.mk (projC n) := Cardinal.mk_le_of_injective i.isClosedEmbedding.injective
        _ ≤ Cardinal.mk ℂ := projBound n
        _ ≤ _ := ballBound d (Nat.pos_of_ne_zero hd)
    obtain ⟨j⟩ := (Cardinal.le_def _ _).mp bound
    exact ⟨Function.invFun j, holomorphic_of_global _, Function.invFun_surjective j.injective⟩

end
