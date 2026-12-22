import OMAStatements.S_mo_261621

open CategoryTheory
open OMA.S_mo_261621
open scoped DirectSum TensorProduct

namespace OMA.P_mo_261621

noncomputable section

variable {k : Type} [Field k]

/-- Multiplying by the deleted coordinate gives an extension with endpoint values zero and the original form. -/
def extendForm {n p : ℕ} (i : Fin (n + 1)) (w : Forms k n p) :
    Forms k (n + 1) p :=
  fun t => MvPolynomial.X i * degForm k p i w t

lemma faceEval_rename {n : ℕ} (i : Fin (n + 1)) (e : Bool) (f : Poly k n) :
    faceEval k i e (MvPolynomial.rename i.succAbove f) = f := by
  rw [faceEval, MvPolynomial.aeval_rename]
  have h : (i.insertNth (if e then (1 : Poly k n) else 0) MvPolynomial.X) ∘
      i.succAbove = MvPolynomial.X := by
    funext a
    simp
  rw [h, MvPolynomial.aeval_X_left_apply]

lemma degForm_at_map {n p : ℕ} (i : Fin (n + 1)) (w : Forms k n p) (s : Wedge n p)
    (h : (s.val.map i.succAboveEmb).card = p) :
    degForm k p i w ⟨s.val.map i.succAboveEmb, h⟩ =
      MvPolynomial.rename i.succAbove (w s) := by
  classical
  rw [degForm, LinearMap.pi_apply, LinearMap.sum_apply]
  refine (Finset.sum_eq_single_of_mem s (Finset.mem_univ s) ?_).trans ?_
  · intro t _ hne
    have hmap : t.val.map i.succAboveEmb ≠ s.val.map i.succAboveEmb := by
      intro hm
      exact hne (Subtype.ext (Finset.map_injective _ hm))
    simp [hmap]
  · simp

set_option maxHeartbeats 1000000 in
lemma faceForm_extend {n p : ℕ} (i : Fin (n + 1)) (w : Forms k n p) (e : Bool) :
    faceForm k p i e (extendForm i w) = if e then w else 0 := by
  funext s
  simp only [faceForm, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    AlgHom.toLinearMap_apply, extendForm]
  rw [degForm_at_map, map_mul, faceEval_rename, faceEval, MvPolynomial.aeval_X,
    Fin.insertNth_apply_same]
  cases e <;> simp

abbrev constant (C : CochainComplex (ModuleCat k) ℕ) : CoCubical k :=
  (Functor.const Cube).obj C

lemma faceCoeff_constant (C : CochainComplex (ModuleCat k) ℕ) {n : ℕ}
    (q : ℕ) (i : Fin (n + 1)) (e : Bool) (b : C.X q) :
    faceCoeff k (constant C) q i e b = b := rfl

lemma coend_tmul_mem (C : CochainComplex (ModuleCat k) ℕ) (r n : ℕ) (a : Grade r)
    (w : Forms k n a.val.1) (b : C.X a.val.2) :
    coendIn k (constant C) r n a (w ⊗ₜ[k] b) ∈ coendRels k (constant C) r := by
  let i : Fin (n + 1) := Fin.last n
  have relation (e : Bool) :
      coendIn k (constant C) r n a (faceForm k _ i e (extendForm i w) ⊗ₜ[k] b) -
        coendIn k (constant C) r (n + 1) a (extendForm i w ⊗ₜ[k] b) ∈
        coendRels k (constant C) r := by
    apply Submodule.subset_span
    exact Or.inl ⟨n, a, i, e, extendForm i w, b, by rw [faceCoeff_constant]⟩
  have h := Submodule.sub_mem _ (relation true) (relation false)
  simpa [faceForm_extend] using h

lemma coend_rels_top (C : CochainComplex (ModuleCat k) ℕ) (r : ℕ) :
    coendRels k (constant C) r = ⊤ := by
  apply top_unique
  intro x hxTop
  clear hxTop
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | of n x =>
    induction x using DirectSum.induction_on with
    | zero =>
      change DirectSum.lof k ℕ (fun m => Total k (FormTensor k (constant C) m) r) n 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y hx hy =>
      change DirectSum.lof k ℕ (fun m => Total k (FormTensor k (constant C) m) r) n (x + y) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | of a x =>
      change coendIn k (constant C) r n a x ∈ _
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | tmul w b => exact coend_tmul_mem C r n a w b
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

lemma coend_h_zero (C : CochainComplex (ModuleCat k) ℕ) (r : ℕ)
    (z : CoendH k (constant C) r) : z = 0 := by
  unfold CoendH presentedH at z
  induction z using Submodule.Quotient.induction_on with
  | _ x =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change x.val ∈ coendBoundaries k (constant C) r
    have hin : x.val ∈ coendRels k (constant C) r := by simp [coend_rels_top]
    have hle : coendRels k (constant C) r ≤ coendBoundaries k (constant C) r := by
      unfold coendBoundaries
      exact le_sup_left
    exact hle hin

abbrev baseComplex (k : Type) [Field k] : CochainComplex (ModuleCat k) ℕ :=
  (CochainComplex.single₀ (ModuleCat k)).obj (ModuleCat.of k k)

def origin : Grade 0 := ⟨(0, 0), rfl⟩

def normOne (k : Type) [Field k] : Total k (Coeff k (constant (baseComplex k))) 0 :=
  DirectSum.lof k _ _ origin (1 : k)

lemma normOne_cycle : normOne k ∈ normCycles k (constant (baseComplex k)) 0 := by
  constructor
  · intro n q h
    omega
  · change normDiff k (constant (baseComplex k)) 0 (normOne k) = 0
    have hf (p q : ℕ) (i : Fin (p + 1)) :
        faceCoeff k (constant (baseComplex k)) q i true =
          faceCoeff k (constant (baseComplex k)) q i false := rfl
    have hh (p q : ℕ) :
        (∑ i : Fin (p + 1), (-1 : k) ^ i.val •
          (faceCoeff k (constant (baseComplex k)) q i true -
            faceCoeff k (constant (baseComplex k)) q i false)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hf p q i, sub_self, smul_zero]
    have hv (p q : ℕ) : (((constant (baseComplex k)).obj ⟨p⟩).d q (q + 1)).hom = 0 := by
      change ((baseComplex k).d q (q + 1)).hom = 0
      rw [HomologicalComplex.single_obj_d]
      rfl
    simp only [normOne, normDiff, totalDiff]
    erw [DirectSum.toModule_lof k, hh, hv]
    erw [LinearMap.comp_zero, LinearMap.comp_zero, smul_zero, add_zero, LinearMap.zero_apply]

lemma normOne_ne_zero : normOne k ≠ 0 := by
  intro h
  have hh := congrArg (fun x : Total k (Coeff k (constant (baseComplex k))) 0 => x origin) h
  rw [normOne] at hh
  erw [DirectSum.lof_apply, DFinsupp.zero_apply] at hh
  exact (one_ne_zero : (1 : k) ≠ 0) hh

def normClass (k : Type) [Field k] : NormH k (constant (baseComplex k)) 0 :=
  Submodule.Quotient.mk ⟨normOne k, normOne_cycle⟩

lemma normClass_ne_zero : normClass k ≠ 0 := by
  intro h
  apply normOne_ne_zero (k := k)
  have hm := (Submodule.Quotient.mk_eq_zero _).mp h
  change normOne k ∈ (⊥ : Submodule k _) at hm
  simpa using hm

open scoped BigOperators

abbrev UnitCircle := AddCircle (1 : ℝ)
abbrev RealSimplex (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

/-- Inserting an endpoint preserves the sum of the cube coordinates modulo one. -/
def fatSum (x : PointCubes) : UnitCircle :=
  (↑(∑ i : Fin x.1, (x.2 i : ℝ)) : UnitCircle)

lemma fatSum_face : ∀ x y, FatPointRel x y → fatSum x = fatSum y := by
  rintro _ _ ⟨x, i, e⟩
  rw [fatSum, fatSum, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  cases e
  · simp
  · rw [add_comm]
    exact (AddCircle.coe_add_period _ _).symm

def fatToCircle : C(FatPoint, UnitCircle) where
  toFun := Quot.lift fatSum fatSum_face
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma
    intro n
    apply (AddCircle.continuous_mk' (1 : ℝ)).comp
    change Continuous (fun x : Fin n → Set.Icc (0 : ℝ) 1 =>
      ∑ i : Fin n, (x i : ℝ))
    exact continuous_finsetSum _ fun i _ =>
      continuous_subtype_val.comp (continuous_apply i)

lemma circle_lift_unique {n : ℕ} (s : C(RealSimplex n, UnitCircle))
    (z : RealSimplex n) (a : ℝ) (h : (a : UnitCircle) = s z) :
    ∃! F : C(RealSimplex n, ℝ), F z = a ∧ (fun x => (F x : UnitCircle)) = s := by
  let : ContractibleSpace (RealSimplex n) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨z, z.property⟩
  let : LocallyPathConnectedSpace (RealSimplex n) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  exact (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts s z a h

lemma circle_lift_exists {n : ℕ} (s : C(RealSimplex n, UnitCircle)) :
    ∃ F : C(RealSimplex n, ℝ), (fun x => (F x : UnitCircle)) = s := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (s (stdSimplex.vertex 0))
  obtain ⟨F, hF, _⟩ := circle_lift_unique s (stdSimplex.vertex 0) a ha
  exact ⟨F, hF.2⟩

def circleLift {n : ℕ} (s : C(RealSimplex n, UnitCircle)) : C(RealSimplex n, ℝ) :=
  (circle_lift_exists s).choose

lemma circleLift_spec {n : ℕ} (s : C(RealSimplex n, UnitCircle)) :
    (fun x => (circleLift s x : UnitCircle)) = s :=
  (circle_lift_exists s).choose_spec

lemma lift_diff {n : ℕ} {s : C(RealSimplex n, UnitCircle)} (F G : C(RealSimplex n, ℝ))
    (hF : (fun x => (F x : UnitCircle)) = s) (hG : (fun x => (G x : UnitCircle)) = s)
    (x y : RealSimplex n) : F y - F x = G y - G x := by
  let a := F x - G x
  let G' := G + ContinuousMap.const _ a
  have ha : (a : UnitCircle) = 0 := by
    rw [show a = F x - G x from rfl, AddCircle.coe_sub, congrFun hF x, congrFun hG x, sub_self]
  have hG' : (fun t => (G' t : UnitCircle)) = s := by
    funext t
    change ((G t + a : ℝ) : UnitCircle) = s t
    rw [AddCircle.coe_add, ha, add_zero, congrFun hG t]
  have hx : G' x = F x := by
    change G x + (F x - G x) = F x
    ring
  obtain ⟨L, _, hunique⟩ := circle_lift_unique s x (F x) (congrFun hF x)
  have hFG : F = G' := (hunique F ⟨rfl, hF⟩).trans (hunique G' ⟨hx, hG'⟩).symm
  calc
    F y - F x = G' y - G' x := by rw [hFG]
    _ = G y - G x := by change (G y + a) - (G x + a) = _; ring

def fatCocycle (s : Sing FatPoint 1) : ℝ :=
  circleLift (fatToCircle.comp s) (stdSimplex.vertex 1) -
    circleLift (fatToCircle.comp s) (stdSimplex.vertex 0)

lemma fatCocycle_edge (s : Sing FatPoint 2) (i : Fin 3) :
    fatCocycle (singEdge s i) =
      circleLift (fatToCircle.comp s) (stdSimplex.vertex (i.succAbove 1)) -
      circleLift (fatToCircle.comp s) (stdSimplex.vertex (i.succAbove 0)) := by
  let f : C(RealSimplex 1, RealSimplex 2) :=
    ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩
  let F := circleLift (fatToCircle.comp s)
  have hF : (fun x => ((F.comp f) x : UnitCircle)) = fatToCircle.comp (singEdge s i) := by
    funext x
    exact congrFun (circleLift_spec (fatToCircle.comp s)) (f x)
  unfold fatCocycle
  rw [lift_diff _ (F.comp f) (circleLift_spec _) hF]
  simp [f, F]

lemma fatCocycle_closed : fatCocycle ∈ LinearMap.ker (singD1 FatPoint) := by
  rw [LinearMap.mem_ker]
  ext s
  change fatCocycle (singEdge s 0) - fatCocycle (singEdge s 1) +
    fatCocycle (singEdge s 2) = 0
  rw [fatCocycle_edge, fatCocycle_edge, fatCocycle_edge]
  have h01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have h00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
  have h11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
  have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  rw [h01, h00, h11, h10, h21, h20]
  ring

def fatLoop : Sing FatPoint 1 :=
  ⟨fun x => Quot.mk _ ⟨1, fun _ => stdSimplexHomeomorphUnitInterval x⟩,
    continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_pi fun _ => stdSimplexHomeomorphUnitInterval.continuous))⟩

lemma fatLoop_closed : fatLoop (stdSimplex.vertex 1) = fatLoop (stdSimplex.vertex 0) := by
  let p : Fin 0 → Set.Icc (0 : ℝ) 1 := fun i => i.elim0
  have h (e : Bool) : Quot.mk FatPointRel ⟨0, p⟩ =
      Quot.mk FatPointRel ⟨1, fun _ => if e then 1 else 0⟩ := by
    refine (Quot.sound (FatPointRel.face p 0 e)).trans ?_
    congr 2
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp
  simpa [fatLoop] using (h true).symm.trans (h false)

lemma fatCocycle_loop : fatCocycle fatLoop = 1 := by
  let F : C(RealSimplex 1, ℝ) :=
    ⟨fun x => (stdSimplexHomeomorphUnitInterval x : ℝ),
      continuous_subtype_val.comp stdSimplexHomeomorphUnitInterval.continuous⟩
  have hF : (fun x => (F x : UnitCircle)) = fatToCircle.comp fatLoop := by
    funext x
    simp [F, fatToCircle, fatLoop, fatSum]
  unfold fatCocycle
  rw [lift_diff _ F (circleLift_spec _) hF]
  simp [F]

lemma fatCocycle_not_boundary : fatCocycle ∉ LinearMap.range (singD0 FatPoint) := by
  rintro ⟨f, hf⟩
  have h := congrFun hf fatLoop
  change f (fatLoop (stdSimplex.vertex 1)) - f (fatLoop (stdSimplex.vertex 0)) =
    fatCocycle fatLoop at h
  rw [fatLoop_closed, sub_self, fatCocycle_loop] at h
  exact zero_ne_one h

def fatH1Class : SingularH1 FatPoint :=
  Submodule.Quotient.mk ⟨fatCocycle, fatCocycle_closed⟩

lemma fatH1Class_nonzero : fatH1Class ≠ 0 := by
  intro h
  have hm := (Submodule.Quotient.mk_eq_zero
    ((LinearMap.range (singD0 FatPoint)).comap (LinearMap.ker (singD1 FatPoint)).subtype)).mp h
  exact fatCocycle_not_boundary hm

lemma pointNormH1_zero (z : NormH ℝ pointForms 1) : z = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | _ x =>
    have hx : x.val ∈ normSub ℝ pointForms 1 := x.property.1
    have hx0 : x.val = 0 := by
      ext a
      rcases a with ⟨⟨p, q⟩, h⟩
      change p + q = 1 at h
      have casesPQ : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
      rcases casesPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change x.val ⟨(0, 1), h⟩ = (0 : Coeff ℝ pointForms 0 1)
        have hs : Subsingleton (Coeff ℝ pointForms 0 1) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (HomologicalComplex.isZero_single_obj_X _ 0 (ModuleCat.of ℝ ℝ) 1 (by decide))
        exact hs.elim _ _
      · exact hx 0 0 rfl 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by simp [Submodule.mem_comap, hx0])

theorem fatPoint_counterexample : ¬ FatPointComparison := by
  rintro ⟨e⟩
  exact fatH1Class_nonzero (e.injective (by simpa using pointNormH1_zero (e fatH1Class)))

end

end OMA.P_mo_261621

open OMA.P_mo_261621

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261621.main) := by
  intro h
  obtain ⟨e⟩ := h ℚ (constant (baseComplex ℚ)) 0
  have hz := coend_h_zero (baseComplex ℚ) 0 (e.symm (normClass ℚ))
  exact normClass_ne_zero (by simpa using congrArg e hz)
