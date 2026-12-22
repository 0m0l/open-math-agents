import OMAStatements.S_mo_455717

open OMA.S_mo_455717
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_455717

universe u
variable {R : Type u} [CommRing R]
abbrev CX := ChainComplex (ModuleCat.{u} R) ℤ

def zc (M : ℤ → ModuleCat.{u} R) : CX (R := R) where
  X := M
  d _ _ := 0

def zm {M N : ℤ → ModuleCat.{u} R} (f : ∀ i, M i ⟶ N i) :
    zc M ⟶ zc N where
  f := f
  comm' i j _ := by change f i ≫ 0 = 0 ≫ f j; simp

def zfun : GradedModules R ⥤ CX (R := R) where
  obj M := zc (fun i => M.obj ⟨i⟩)
  map f := zm (fun i => f.app ⟨i⟩)
  map_id M := by ext i; rfl
  map_comp f g := by ext i; rfl

instance : PreservesFiniteLimits (grading R) :=
  preservesFiniteLimits_of_evaluation _ (fun i => by
    change PreservesFiniteLimits (HomologicalComplex.eval _ _ i.as)
    infer_instance)

instance : PreservesFiniteColimits (grading R) :=
  preservesFiniteColimits_of_evaluation _ (fun i => by
    change PreservesFiniteColimits (HomologicalComplex.eval _ _ i.as)
    infer_instance)

instance : PreservesFiniteLimits (zfun (R := R)) where
  preservesFiniteLimits J := HomologicalComplex.preservesLimitsOfShape_of_eval _ (fun i => by
    change PreservesLimitsOfShape J ((evaluation (Discrete ℤ) (ModuleCat.{u} R)).obj ⟨i⟩)
    infer_instance)

instance : PreservesFiniteColimits (zfun (R := R)) where
  preservesFiniteColimits J := HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun i => by
    change PreservesColimitsOfShape J ((evaluation (Discrete ℤ) (ModuleCat.{u} R)).obj ⟨i⟩)
    infer_instance)

noncomputable def k (X : CX (R := R)) (i : ℤ) := kernel (X.d i ((ComplexShape.down ℤ).next i))
noncomputable def ki (X : CX (R := R)) (i : ℤ) : k X i ⟶ X.X i :=
  kernel.ι _

noncomputable def q (X : CX (R := R)) (i : ℤ) := cokernel (ki X i)
noncomputable def qp (X : CX (R := R)) (i : ℤ) : X.X i ⟶ q X i :=
  cokernel.π _

lemma ki_zero (X : CX (R := R)) (i j : ℤ) (h : (ComplexShape.down ℤ).Rel i j) :
    ki X i ≫ X.d i j = 0 := by
  rw [← (ComplexShape.down ℤ).next_eq' h]
  exact kernel.condition _

lemma qp_zero (X : CX (R := R)) (i j : ℤ) :
    X.d i j ≫ qp X j = 0 := by
  let f : X.X i ⟶ k X j := kernel.lift _ (X.d i j) (X.d_comp_d _ _ _)
  have hf : f ≫ ki X j = X.d i j := kernel.lift_ι _ _ _
  rw [← hf, Category.assoc]
  rw [show ki X j ≫ qp X j = 0 from cokernel.condition _, comp_zero]

noncomputable def inc (X : CX (R := R)) : zc (k X) ⟶ X where
  f := ki X
  comm' i j h := by
    change ki X i ≫ X.d i j = 0 ≫ ki X j
    rw [ki_zero X i j h]
    simp

noncomputable def proj (X : CX (R := R)) : X ⟶ zc (q X) where
  f := qp X
  comm' i j _ := by
    change qp X i ≫ 0 = X.d i j ≫ qp X j
    rw [qp_zero X i j]
    simp

lemma ki_qp (X : CX (R := R)) (i : ℤ) : ki X i ≫ qp X i = 0 :=
  cokernel.condition _

noncomputable def s (X : CX (R := R)) : ShortComplex (CX (R := R)) :=
  ShortComplex.mk (inc X) (proj X) (by apply HomologicalComplex.hom_ext; intro i; exact ki_qp X i)

noncomputable def t (X : CX (R := R)) : ShortComplex (CX (R := R)) :=
  ShortComplex.mk (zm (ki X)) (zm (qp X)) (by apply HomologicalComplex.hom_ext; intro i; exact ki_qp X i)

lemma point_exact (X : CX (R := R)) (i : ℤ) :
    (ShortComplex.cokernelSequence (ki X i)).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by
    let f := X.d i ((ComplexShape.down ℤ).next i)
    have hm := mono_of_isLimit_fork (kernelIsKernel f)
    exact hm
  epi_g := inferInstance

lemma s_exact (X : CX (R := R)) : (s X).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact point_exact X i

lemma t_exact (X : CX (R := R)) : (t X).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact point_exact X i

lemma equiv (P : ObjectProperty (CX (R := R))) [P.IsSerreClass] (X : CX (R := R)) :
    P X ↔ P (zfun.obj ((grading R).obj X)) := by
  exact (P.prop_iff_of_shortExact (s_exact X)).trans
    (P.prop_iff_of_shortExact (t_exact X)).symm

def zi (M : GradedModules R) : (grading R).obj (zfun.obj M) ≅ M :=
  Discrete.natIso (fun i => Iso.refl _)

end OMA.P_mo_455717

open OMA.P_mo_455717

theorem OMA.solution : type_of% @OMA.S_mo_455717.main := by
  intro R _ P
  constructor
  · intro h
    letI := h
    refine ⟨P.inverseImage zfun, ⟨inferInstance, equiv P⟩, ?_⟩
    rintro Q ⟨hQ, h⟩
    letI := hQ
    funext M
    apply propext
    exact ((Q.prop_iff_of_iso (zi M)).symm.trans (h (zfun.obj M)).symm)
  · rintro ⟨Q, ⟨hQ, h⟩, _⟩
    letI := hQ
    have he : P = Q.inverseImage (grading R) := by
      funext X
      exact propext (h X)
    rw [he]
    infer_instance
