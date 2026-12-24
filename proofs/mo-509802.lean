import OMAStatements.S_mo_509802

open CategoryTheory Opposite Limits OMA.S_mo_509802

namespace OMA.P_mo_509802

section Conjunct1

variable {R : Type} [Ring R]

private def dupX1 (A : TwoTermComplex R) : FPMod R where
  toModuleCat := ModuleCat.of Rᵐᵒᵖ (A.X1.toModuleCat × A.X1.toModuleCat)
  fp := inferInstance

private def dupComplex (A : TwoTermComplex R) : TwoTermComplex R where
  X1 := dupX1 A
  X0 := A.X0
  d := ModuleCat.ofHom (A.d.hom.comp (LinearMap.fst Rᵐᵒᵖ A.X1.toModuleCat A.X1.toModuleCat))

private def dupProj (A : TwoTermComplex R) : dupComplex A ⟶ A where
  f1 := ModuleCat.ofHom (LinearMap.fst Rᵐᵒᵖ A.X1.toModuleCat A.X1.toModuleCat)
  f0 := 𝟙 A.X0
  comm := by
    apply ModuleCat.hom_ext
    ext x
    rfl

private def dupInl (A : TwoTermComplex R) : A ⟶ dupComplex A where
  f1 := ModuleCat.ofHom (LinearMap.inl Rᵐᵒᵖ A.X1.toModuleCat A.X1.toModuleCat)
  f0 := 𝟙 A.X0
  comm := by
    apply ModuleCat.hom_ext
    ext x
    rfl

private def dupDiag (A : TwoTermComplex R) : A ⟶ dupComplex A where
  f1 := ModuleCat.ofHom (LinearMap.prod LinearMap.id LinearMap.id)
  f0 := 𝟙 A.X0
  comm := by
    apply ModuleCat.hom_ext
    ext x
    rfl

private lemma dupInl_comp_dupProj (A : TwoTermComplex R) :
    dupInl A ≫ dupProj A = 𝟙 A := by
  change TwoTermComplexHom.mk _ _ _ = TwoTermComplexHom.mk _ _ _
  congr 1

private lemma dupDiag_comp_dupProj (A : TwoTermComplex R) :
    dupDiag A ≫ dupProj A = 𝟙 A := by
  change TwoTermComplexHom.mk _ _ _ = TwoTermComplexHom.mk _ _ _
  congr 1

private lemma dupProj_mem_h0Iso (A : TwoTermComplex R) :
    h0IsoMorphisms R (dupProj A) := by
  have hrange : LinearMap.range (dupComplex A).d.hom = LinearMap.range A.d.hom := by
    ext y
    constructor
    · rintro ⟨⟨x1, _⟩, rfl⟩; exact ⟨x1, rfl⟩
    · rintro ⟨x1, rfl⟩; exact ⟨⟨x1, 0⟩, rfl⟩
  constructor
  · intro x y hxy
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        let x' : A.X0.toModuleCat := x
        let y' : A.X0.toModuleCat := y
        have hxy' : (Submodule.Quotient.mk x' :
            A.X0.toModuleCat ⧸ LinearMap.range A.d.hom) = Submodule.Quotient.mk y' := hxy
        have hmem : x' - y' ∈ LinearMap.range A.d.hom :=
          (Submodule.Quotient.eq (p := LinearMap.range A.d.hom)).mp hxy'
        rw [Submodule.Quotient.eq, hrange]
        exact hmem
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      exact ⟨Submodule.Quotient.mk y, rfl⟩

private lemma Q_map_dupInl_eq_dupDiag {D : Type 1} [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
    (A : TwoTermComplex R) :
    Q.map (dupInl A) = Q.map (dupDiag A) := by
  haveI : IsIso (Q.map (dupProj A)) :=
    Localization.inverts Q (h0IsoMorphisms R) (dupProj A) (dupProj_mem_h0Iso A)
  apply (cancel_mono (Q.map (dupProj A))).mp
  rw [← Q.map_comp, ← Q.map_comp, dupInl_comp_dupProj, dupDiag_comp_dupProj]

private lemma map_eq_zero_of_dup {A : TwoTermComplex R} {M : ModuleCat.{0} R}
    (g : (T R).obj (op A) ⟶ M)
    (h : (T R).map (dupInl A).op ≫ g = (T R).map (dupDiag A).op ≫ g) :
    g = 0 := by
  apply ModuleCat.hom_ext
  ext q
  induction q using Submodule.Quotient.induction_on with
  | _ φ =>
    let ψ : DualLeftMod (R := R) (dupComplex A).X1.toModuleCat :=
      φ.comp (LinearMap.snd Rᵐᵒᵖ A.X1.toModuleCat A.X1.toModuleCat)
    let b : (T R).obj (op (dupComplex A)) := Submodule.Quotient.mk ψ
    have h1 : ((T R).map (dupInl A).op).hom b = 0 := by
      change Submodule.Quotient.mk (dualMap (dupInl A).f1 ψ) = 0
      have hz : dualMap (dupInl A).f1 ψ = 0 := by
        ext x
        change φ 0 = 0
        exact map_zero φ
      rw [hz]
      rfl
    have h2 : ((T R).map (dupDiag A).op).hom b = Submodule.Quotient.mk φ := by
      change Submodule.Quotient.mk (dualMap (dupDiag A).f1 ψ) = Submodule.Quotient.mk φ
      congr 1
    have heq := congrArg (fun k : (T R).obj (op (dupComplex A)) ⟶ M => k.hom b) h
    change g.hom (((T R).map (dupInl A).op).hom b) = g.hom (((T R).map (dupDiag A).op).hom b) at heq
    rw [h1, h2, map_zero] at heq
    exact heq.symm

private lemma cocone_ι_eq_zero {D : Type 1} [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
    (d : Dᵒᵖ) (s : Cocone (CostructuredArrow.proj Q.op d ⋙ T R))
    (u : CostructuredArrow Q.op d) :
    s.ι.app u = 0 := by
  let A := u.left.unop
  let v : CostructuredArrow Q.op d :=
    CostructuredArrow.mk (Q.op.map (dupInl A).op ≫ u.hom)
  let m1 : v ⟶ u := CostructuredArrow.homMk (dupInl A).op rfl
  let m2 : v ⟶ u := CostructuredArrow.homMk (dupDiag A).op (by
    dsimp [v]
    rw [Q_map_dupInl_eq_dupDiag Q A])
  apply map_eq_zero_of_dup (s.ι.app u)
  have hw1 : (T R).map (dupInl A).op ≫ s.ι.app u = s.ι.app v := s.w m1
  have hw2 : (T R).map (dupDiag A).op ≫ s.ι.app u = s.ι.app v := s.w m2
  exact hw1.trans hw2.symm

private def zeroFunctor (R : Type) [Ring R] (D : Type 1) [Category.{0} D] :
    Dᵒᵖ ⥤ ModuleCat.{0} R where
  obj _ := ModuleCat.of R PUnit
  map _ := 0

private def zeroUnit (R : Type) [Ring R] {D : Type 1} [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) :
    T R ⟶ Q.op ⋙ zeroFunctor R D where
  app _ := 0

private def zeroFunctor_isPointwise {D : Type 1} [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)] :
    (Functor.LeftExtension.mk (zeroFunctor R D) (zeroUnit R Q)).IsPointwiseLeftKanExtension := by
  intro d
  refine {
    desc := fun _ => 0
    fac := fun s u => by
      rw [cocone_ι_eq_zero Q d s u]
      exact Limits.comp_zero
    uniq := fun _ m _ => by
      apply ModuleCat.hom_ext
      ext x
      cases x
      exact map_zero m.hom
  }

private lemma natTrans_eq_zero {D : Type 1} [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
    (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT) :
    ∀ A : (TwoTermComplex R)ᵒᵖ, α.app A = 0 := by
  intro A
  apply map_eq_zero_of_dup (α.app A)
  have h1 := α.naturality (dupInl A.unop).op
  have h2 := α.naturality (dupDiag A.unop).op
  dsimp at h1 h2
  rw [h1, h2, Q_map_dupInl_eq_dupDiag Q A.unop]

private lemma isLeftKanExtension_subsingleton {D : Type 1} [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
    (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT)
    [RT.IsLeftKanExtension α] (d : Dᵒᵖ) :
    Subsingleton (RT.obj d) := by
  let z : RT ⟶ RT := { app := fun _ => 0, naturality := by intros; simp }
  have hid : 𝟙 RT = z := by
    apply RT.hom_ext_of_isLeftKanExtension α
    ext A
    simp [natTrans_eq_zero Q RT α A, z]
  have hcomp : 𝟙 (RT.obj d) = (0 : RT.obj d ⟶ RT.obj d) := congrArg (fun η : RT ⟶ RT => η.app d) hid
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := by
    have := congrArg (fun f : RT.obj d ⟶ RT.obj d => f.hom x) hcomp
    exact this
  have hy : y = 0 := by
    have := congrArg (fun f : RT.obj d ⟶ RT.obj d => f.hom y) hcomp
    exact this
  rw [hx, hy]

private lemma conjunct1 (R : Type) [Ring R] (D : Type 1) [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)] :
    ((∃ (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT),
        Nonempty ((Functor.LeftExtension.mk RT α).IsPointwiseLeftKanExtension) ∧
        RT.IsLeftKanExtension α) ∧
      ∀ (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT),
        RT.IsLeftKanExtension α → ∀ d : Dᵒᵖ, Subsingleton (RT.obj d)) := by
  refine ⟨⟨zeroFunctor R D, zeroUnit R Q, ⟨zeroFunctor_isPointwise Q⟩,
    (zeroFunctor_isPointwise Q).isLeftKanExtension⟩, ?_⟩
  intro RT α hRT d
  haveI := hRT
  exact isLeftKanExtension_subsingleton Q RT α d

end Conjunct1

section LocalizationAndPresentations

variable {R : Type} [Ring R]

private lemma h0Obj_fp (A : TwoTermComplex R) :
    Module.FinitePresentation Rᵐᵒᵖ (h0Obj A) := by
  have hfg : (LinearMap.range A.d.hom).FG := by
    rw [← Submodule.map_top]
    exact Module.Finite.fg_top.map A.d.hom
  refine Module.finitePresentation_of_surjective
    (Submodule.mkQ (LinearMap.range A.d.hom))
    (Submodule.mkQ_surjective _) ?_
  rw [Submodule.ker_mkQ]
  exact hfg

private def h0FPMod (A : TwoTermComplex R) : FPMod R where
  toModuleCat := ModuleCat.of Rᵐᵒᵖ (h0Obj A)
  fp := h0Obj_fp A

private def H0Functor (R : Type) [Ring R] : TwoTermComplex R ⥤ FPMod R where
  obj A := h0FPMod A
  map f := ModuleCat.ofHom (h0Map f)
  map_id A := by
    apply ModuleCat.hom_ext
    ext x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext x
    rfl

private def zeroToModFunctor (R : Type) [Ring R] : FPMod R ⥤ TwoTermComplex R where
  obj M := zeroToMod M
  map f := ⟨ModuleCat.ofHom 0, f, by apply ModuleCat.hom_ext; ext x; cases x; exact (map_zero f.hom).symm⟩
  map_id M := by
    change TwoTermComplexHom.mk _ _ _ = TwoTermComplexHom.mk _ _ _
    congr 1
  map_comp f g := by
    change TwoTermComplexHom.mk _ _ _ = TwoTermComplexHom.mk _ _ _
    congr 1

private def h0Adj (R : Type) [Ring R] : H0Functor R ⊣ zeroToModFunctor R :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun A M => {
      toFun := fun g =>
        ⟨ModuleCat.ofHom 0, ModuleCat.ofHom (g.hom.comp (Submodule.mkQ (LinearMap.range A.d.hom))), by
          apply ModuleCat.hom_ext
          ext x
          change (0 : M.toModuleCat) = g.hom (Submodule.Quotient.mk (A.d.hom x))
          have hmem : A.d.hom x ∈ LinearMap.range A.d.hom := ⟨x, rfl⟩
          have hz : (Submodule.Quotient.mk (A.d.hom x) : (H0Functor R).obj A |>.toModuleCat) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr hmem
          rw [hz]
          exact (map_zero g.hom).symm⟩
      invFun := fun f =>
        ModuleCat.ofHom (Submodule.liftQ (LinearMap.range A.d.hom) f.f0.hom (by
          rintro y ⟨x, rfl⟩
          change f.f0.hom (A.d.hom x) = 0
          have hc := congrArg (fun k : A.X1.toModuleCat ⟶ M.toModuleCat => k.hom x) f.comm
          have h1 : (f.f1 ≫ (zeroToMod M).d : A.X1.toModuleCat ⟶ M.toModuleCat).hom x = 0 := rfl
          have h2 : (A.d ≫ f.f0 : A.X1.toModuleCat ⟶ M.toModuleCat).hom x = f.f0.hom (A.d.hom x) := rfl
          exact h2.symm.trans (hc.symm.trans h1)))
      left_inv := fun g => by
        apply ModuleCat.hom_ext
        ext x
        rfl
      right_inv := fun f => by
        rcases f with ⟨f1, f0, comm⟩
        change TwoTermComplexHom.mk _ _ _ = TwoTermComplexHom.mk _ _ _
        congr 1
    }
    homEquiv_naturality_left_symm := fun f g => by
      apply ModuleCat.hom_ext
      ext x
      induction x using Submodule.Quotient.induction_on with
      | _ a => rfl
    homEquiv_naturality_right := fun f g => by
      change TwoTermComplexHom.mk _ _ _ = TwoTermComplexHom.mk _ _ _
      congr 1
  }

private instance zeroToModFunctor_full (R : Type) [Ring R] :
    (zeroToModFunctor R).Full where
  map_surjective {M N} f := by
    refine ⟨f.f0, ?_⟩
    rcases f with ⟨f1, f0, comm⟩
    change TwoTermComplexHom.mk _ _ _ = TwoTermComplexHom.mk _ _ _
    congr 1

private instance zeroToModFunctor_faithful (R : Type) [Ring R] :
    (zeroToModFunctor R).Faithful where
  map_injective {M N} f g h := by
    exact congrArg TwoTermComplexHom.f0 h

private lemma isIso_FPMod_iff_bijective {M N : FPMod R} (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective f.hom := by
  constructor
  · rintro ⟨⟨inv, h1, h2⟩⟩
    exact Function.bijective_iff_has_inverse.mpr ⟨inv.hom,
      fun x => congrArg (fun k : M ⟶ M => k.hom x) h1,
      fun y => congrArg (fun k : N ⟶ N => k.hom y) h2⟩
  · intro hbij
    let e : M.toModuleCat ≃ₗ[Rᵐᵒᵖ] N.toModuleCat := LinearEquiv.ofBijective f.hom hbij
    refine ⟨⟨ModuleCat.ofHom e.symm.toLinearMap, ?_, ?_⟩⟩
    · apply ModuleCat.hom_ext; ext x; exact e.symm_apply_apply x
    · apply ModuleCat.hom_ext; ext x; exact e.apply_symm_apply x

private lemma h0Iso_eq_inverseImage (R : Type) [Ring R] :
    h0IsoMorphisms R = (MorphismProperty.isomorphisms (FPMod R)).inverseImage (H0Functor R) := by
  ext A B f
  change Function.Bijective (h0Map f) ↔ IsIso ((H0Functor R).map f)
  exact (isIso_FPMod_iff_bijective ((H0Functor R).map f)).symm

private instance h0Functor_isLocalization (R : Type) [Ring R] :
    (H0Functor R).IsLocalization (h0IsoMorphisms R) := by
  rw [h0Iso_eq_inverseImage R]
  exact (h0Adj R).isLocalization

private lemma exists_projectivePresentation (M : FPMod R) :
    Nonempty (S_mo_509802.ProjectivePresentation M) := by
  obtain ⟨n, m, f, g, hsurj, hexact⟩ :=
    Module.FinitePresentation.exists_fin' Rᵐᵒᵖ M.toModuleCat
  let X1 : FPMod R := ⟨ModuleCat.of Rᵐᵒᵖ (Fin m → Rᵐᵒᵖ), inferInstance⟩
  let X0 : FPMod R := ⟨ModuleCat.of Rᵐᵒᵖ (Fin n → Rᵐᵒᵖ), inferInstance⟩
  let C : TwoTermComplex R := ⟨X1, X0, ModuleCat.ofHom g⟩
  have hker : LinearMap.range g = LinearMap.ker f :=
    LinearMap.exact_iff.mp hexact |>.symm
  let e1 := Submodule.quotEquivOfEq (LinearMap.range g) (LinearMap.ker f) hker
  let e2 := LinearMap.quotKerEquivOfSurjective f hsurj
  exact ⟨{
    complex := C
    proj1 := inferInstance
    proj0 := inferInstance
    h0Equiv := e1.trans e2
  }⟩

end LocalizationAndPresentations

section Conjunct3

variable {R : Type} [Ring R]

private def dualLeftModFinEquiv (R : Type) [Ring R] (n : ℕ) :
    DualLeftMod (R := R) (Fin n → Rᵐᵒᵖ) ≃ₗ[R] (Fin n → R) where
  toFun φ i := φ (Pi.single i (1 : Rᵐᵒᵖ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := {
    toFun := fun x => ∑ i : Fin n, v i * (x i).unop
    map_add' := fun x y => by
      simp only [Pi.add_apply, MulOpposite.unop_add, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.unop_mul, RingHom.id_apply]
      change ∑ i : Fin n, v i * ((x i).unop * c.unop) = (∑ i : Fin n, v i * (x i).unop) * c.unop
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc]
  }
  left_inv φ := by
    apply LinearMap.ext
    intro x
    change ∑ i : Fin n, φ (Pi.single i (1 : Rᵐᵒᵖ)) * (x i).unop = φ x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : Rᵐᵒᵖ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  right_inv v := by
    ext j
    change ∑ i : Fin n, v i * ((Pi.single j (1 : Rᵐᵒᵖ) : Fin n → Rᵐᵒᵖ) i).unop = v j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

private lemma dualLeftMod_projective (P : FPMod R) [Module.Projective Rᵐᵒᵖ P.toModuleCat] :
    Module.Projective R (DualLeftMod (R := R) P.toModuleCat) := by
  obtain ⟨n, f, g, _, _, hfg⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective Rᵐᵒᵖ P.toModuleCat
  let Fn : FPMod R := ⟨ModuleCat.of Rᵐᵒᵖ (Fin n → Rᵐᵒᵖ), inferInstance⟩
  let e : DualLeftMod (R := R) Fn.toModuleCat ≃ₗ[R] (Fin n → R) := dualLeftModFinEquiv R n
  let i : DualLeftMod (R := R) P.toModuleCat →ₗ[R] (Fin n → R) :=
    e.toLinearMap.comp (dualMap (ModuleCat.ofHom f : Fn ⟶ P))
  let s : (Fin n → R) →ₗ[R] DualLeftMod (R := R) P.toModuleCat :=
    (dualMap (ModuleCat.ofHom g : P ⟶ Fn)).comp e.symm.toLinearMap
  have hsi : s.comp i = LinearMap.id := by
    ext φ x
    simp only [s, i, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.id_apply]
    change φ (f (g x)) = φ x
    have : f (g x) = x := LinearMap.congr_fun hfg x
    rw [this]
  exact Module.Projective.of_split i s hsi

private lemma lift_from_projectivePresentation {M : FPMod R} (P : S_mo_509802.ProjectivePresentation M)
    (A : TwoTermComplex R) (g : h0Obj P.complex →ₗ[Rᵐᵒᵖ] h0Obj A) :
    ∃ f : P.complex ⟶ A, h0Map f = g := by
  haveI := P.proj0
  haveI := P.proj1
  let πP := Submodule.mkQ (LinearMap.range P.complex.d.hom)
  let πA := Submodule.mkQ (LinearMap.range A.d.hom)
  obtain ⟨f0, hf0⟩ := Module.projective_lifting_property πA (g.comp πP) (Submodule.mkQ_surjective _)
  have hcomp : ∀ x : P.complex.X1.toModuleCat, f0 (P.complex.d.hom x) ∈ LinearMap.range A.d.hom := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero]
    change πA (f0 (P.complex.d.hom x)) = 0
    have h1 : πA (f0 (P.complex.d.hom x)) = g (πP (P.complex.d.hom x)) :=
      LinearMap.congr_fun hf0 (P.complex.d.hom x)
    rw [h1]
    have h2 : πP (P.complex.d.hom x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    rw [h2, map_zero]
  let d' : A.X1.toModuleCat →ₗ[Rᵐᵒᵖ] LinearMap.range A.d.hom := A.d.hom.rangeRestrict
  have hd'_surj : Function.Surjective d' := LinearMap.surjective_rangeRestrict A.d.hom
  let tgt : P.complex.X1.toModuleCat →ₗ[Rᵐᵒᵖ] LinearMap.range A.d.hom :=
    LinearMap.codRestrict (LinearMap.range A.d.hom) (f0.comp P.complex.d.hom) hcomp
  obtain ⟨f1, hf1⟩ := Module.projective_lifting_property d' tgt hd'_surj
  refine ⟨⟨ModuleCat.ofHom f1, ModuleCat.ofHom f0, ?_⟩, ?_⟩
  · apply ModuleCat.hom_ext
    ext x
    have hx := congrArg Subtype.val (LinearMap.congr_fun hf1 x)
    exact hx
  · ext x
    exact LinearMap.congr_fun hf0 x

private lemma stableQuotient_T_map_eq_of_h0Map_eq {M : FPMod R} (P : S_mo_509802.ProjectivePresentation M)
    {A : TwoTermComplex R} (f1 f2 : P.complex ⟶ A) (heq : h0Map f1 = h0Map f2) :
    (T R ⋙ stableQuotient R).map f1.op = (T R ⋙ stableQuotient R).map f2.op := by
  haveI := P.proj0
  haveI := P.proj1
  apply CategoryTheory.Quotient.sound (stableHomRel R)
  let h0 : P.complex.X0.toModuleCat →ₗ[Rᵐᵒᵖ] A.X0.toModuleCat := f1.f0.hom - f2.f0.hom
  let h1 : P.complex.X1.toModuleCat →ₗ[Rᵐᵒᵖ] A.X1.toModuleCat := f1.f1.hom - f2.f1.hom
  have hcomm : ∀ x : P.complex.X1.toModuleCat, A.d.hom (h1 x) = h0 (P.complex.d.hom x) := by
    intro x
    have c1 := congrArg (fun k : P.complex.X1.toModuleCat ⟶ A.X0.toModuleCat => k.hom x) f1.comm
    have c2 := congrArg (fun k : P.complex.X1.toModuleCat ⟶ A.X0.toModuleCat => k.hom x) f2.comm
    change A.d.hom (f1.f1.hom x - f2.f1.hom x) = f1.f0.hom (P.complex.d.hom x) - f2.f0.hom (P.complex.d.hom x)
    rw [map_sub]
    exact congrArg₂ (· - ·) c1 c2
  have hh0_mem : ∀ y : P.complex.X0.toModuleCat, h0 y ∈ LinearMap.range A.d.hom := by
    intro y
    rw [← Submodule.Quotient.mk_eq_zero]
    have hy := LinearMap.congr_fun heq (Submodule.Quotient.mk y)
    change Submodule.Quotient.mk (f1.f0.hom y) = Submodule.Quotient.mk (f2.f0.hom y) at hy
    rw [Submodule.Quotient.eq] at hy
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  let d' : A.X1.toModuleCat →ₗ[Rᵐᵒᵖ] LinearMap.range A.d.hom := A.d.hom.rangeRestrict
  let h0' : P.complex.X0.toModuleCat →ₗ[Rᵐᵒᵖ] LinearMap.range A.d.hom :=
    LinearMap.codRestrict (LinearMap.range A.d.hom) h0 hh0_mem
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d' h0' (LinearMap.surjective_rangeRestrict A.d.hom)
  have hs_apply : ∀ y : P.complex.X0.toModuleCat, A.d.hom (s y) = h0 y := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let k : P.complex.X1.toModuleCat →ₗ[Rᵐᵒᵖ] A.X1.toModuleCat := h1 - s.comp P.complex.d.hom
  have hdk : ∀ x : P.complex.X1.toModuleCat, A.d.hom (k x) = 0 := by
    intro x
    change A.d.hom (h1 x - s (P.complex.d.hom x)) = 0
    rw [map_sub, hcomm x, hs_apply (P.complex.d.hom x), sub_self]
  let dualK : DualLeftMod (R := R) A.X1.toModuleCat →ₗ[R] DualLeftMod (R := R) P.complex.X1.toModuleCat :=
    dualMap (ModuleCat.ofHom k : P.complex.X1 ⟶ A.X1)
  let u : (T R).obj (op A) ⟶ ModuleCat.of R (DualLeftMod (R := R) P.complex.X1.toModuleCat) :=
    ModuleCat.ofHom (Submodule.liftQ (LinearMap.range (dualMap A.d)) dualK (by
      rintro φ ⟨ψ, rfl⟩
      ext x
      change ψ (A.d.hom (k x)) = 0
      rw [hdk x, map_zero]))
  let v : ModuleCat.of R (DualLeftMod (R := R) P.complex.X1.toModuleCat) ⟶ (T R).obj (op P.complex) :=
    ModuleCat.ofHom (Submodule.mkQ (LinearMap.range (dualMap P.complex.d)))
  refine ⟨ModuleCat.of R (DualLeftMod (R := R) P.complex.X1.toModuleCat),
    dualLeftMod_projective P.complex.X1, u, v, ?_⟩
  apply ModuleCat.hom_ext
  ext q
  induction q using Submodule.Quotient.induction_on with
  | _ φ =>
    change (Submodule.Quotient.mk (dualMap f1.f1 φ) :
        DualLeftMod (R := R) P.complex.X1.toModuleCat ⧸ LinearMap.range (dualMap P.complex.d)) -
        Submodule.Quotient.mk (dualMap f2.f1 φ) =
      Submodule.Quotient.mk (dualK φ)
    rw [← Submodule.Quotient.mk_sub (LinearMap.range (dualMap P.complex.d)), Submodule.Quotient.eq]
    refine ⟨φ.comp s, ?_⟩
    ext x
    change φ (s (P.complex.d.hom x)) = (φ (f1.f1.hom x) - φ (f2.f1.hom x)) - φ (h1 x - s (P.complex.d.hom x))
    dsimp only [h1, LinearMap.sub_apply]
    rw [map_sub, map_sub]
    abel

private noncomputable def colimitCoconeAt {D : Type 1} [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
    (d0 : D)
    (P : S_mo_509802.ProjectivePresentation ((Localization.uniq Q (H0Functor R) (h0IsoMorphisms R)).functor.obj d0)) :
    ColimitCocone (CostructuredArrow.proj Q.op (op d0) ⋙ (T R ⋙ stableQuotient R)) := by
  let e : D ≌ FPMod R := Localization.uniq Q (H0Functor R) (h0IsoMorphisms R)
  let compIso : Q ⋙ e.functor ≅ H0Functor R := Localization.compUniqFunctor Q (H0Functor R) (h0IsoMorphisms R)
  let F : (TwoTermComplex R)ᵒᵖ ⥤ StableModCat R := T R ⋙ stableQuotient R
  let h0IsoP : (H0Functor R).obj P.complex ≅ e.functor.obj d0 := {
    hom := ModuleCat.ofHom P.h0Equiv.toLinearMap
    inv := ModuleCat.ofHom P.h0Equiv.symm.toLinearMap
    hom_inv_id := by apply ModuleCat.hom_ext; ext x; exact P.h0Equiv.symm_apply_apply x
    inv_hom_id := by apply ModuleCat.hom_ext; ext x; exact P.h0Equiv.apply_symm_apply x
  }
  let eIsoP : e.functor.obj (Q.obj P.complex) ≅ e.functor.obj d0 :=
    (compIso.app P.complex) ≪≫ h0IsoP
  let isoP : Q.obj P.complex ≅ d0 := e.functor.preimageIso eIsoP
  let uP : CostructuredArrow Q.op (op d0) := CostructuredArrow.mk (Y := op P.complex) isoP.inv.op
  have hex : ∀ u : CostructuredArrow Q.op (op d0), Nonempty (u ⟶ uP) := by
    intro u
    let gMod : (H0Functor R).obj P.complex ⟶ (H0Functor R).obj u.left.unop :=
      h0IsoP.hom ≫ e.functor.map u.hom.unop ≫ (compIso.app u.left.unop).hom
    obtain ⟨f, hf⟩ := lift_from_projectivePresentation P u.left.unop gMod.hom
    have hf_cat : (H0Functor R).map f = gMod := by
      apply ModuleCat.hom_ext
      exact hf
    have hcomm_D : isoP.inv ≫ Q.map f = u.hom.unop := by
      apply e.functor.map_injective
      rw [e.functor.map_comp]
      have h1 : e.functor.map isoP.inv = eIsoP.inv := by
        simp [isoP]
      rw [h1]
      have hnat := compIso.hom.naturality f
      dsimp at hnat
      have h2 : e.functor.map (Q.map f) ≫ (compIso.app u.left.unop).hom =
          (compIso.app P.complex).hom ≫ (H0Functor R).map f := hnat
      rw [← cancel_mono (compIso.app u.left.unop).hom, Category.assoc, h2, hf_cat]
      dsimp [eIsoP, gMod]
      simp [Category.assoc]
    refine ⟨CostructuredArrow.homMk f.op ?_⟩
    dsimp [uP]
    rw [← op_comp]
    exact congrArg Quiver.Hom.op hcomm_D
  have huniq : ∀ (u : CostructuredArrow Q.op (op d0)) (m1 m2 : u ⟶ uP),
      F.map m1.left = F.map m2.left := by
    intro u m1 m2
    have h1 : isoP.inv ≫ Q.map m1.left.unop = u.hom.unop := by
      have hm := congrArg Quiver.Hom.unop (CostructuredArrow.w m1)
      simpa [uP] using hm
    have h2 : isoP.inv ≫ Q.map m2.left.unop = u.hom.unop := by
      have hm := congrArg Quiver.Hom.unop (CostructuredArrow.w m2)
      simpa [uP] using hm
    have hq : Q.map m1.left.unop = Q.map m2.left.unop :=
      (cancel_epi isoP.inv).mp (h1.trans h2.symm)
    have hh0 : (H0Functor R).map m1.left.unop = (H0Functor R).map m2.left.unop := by
      have hn1 := compIso.hom.naturality m1.left.unop
      have hn2 := compIso.hom.naturality m2.left.unop
      dsimp [uP] at hn1 hn2
      apply (cancel_epi (compIso.hom.app P.complex)).mp
      rw [← hn1, ← hn2, hq]
    have hh0_hom : h0Map m1.left.unop = h0Map m2.left.unop :=
      congrArg ModuleCat.Hom.hom hh0
    exact stableQuotient_T_map_eq_of_h0Map_eq P m1.left.unop m2.left.unop hh0_hom
  let chooseM : ∀ u : CostructuredArrow Q.op (op d0), u ⟶ uP := fun u => Classical.choice (hex u)
  let c : Cocone (CostructuredArrow.proj Q.op (op d0) ⋙ F) := {
    pt := F.obj (op P.complex)
    ι := {
      app := fun u => F.map (chooseM u).left
      naturality := fun u v g => by
        dsimp
        rw [Category.comp_id]
        change F.map g.left ≫ F.map (chooseM v).left = F.map (chooseM u).left
        rw [← F.map_comp]
        exact huniq u (g ≫ chooseM v) (chooseM u)
    }
  }
  have hc_uP : c.ι.app uP = 𝟙 (F.obj (op P.complex)) := by
    change F.map (chooseM uP).left = 𝟙 (F.obj (op P.complex))
    rw [huniq uP (chooseM uP) (𝟙 uP)]
    exact F.map_id (op P.complex)
  exact {
    cocone := c
    isColimit := {
      desc := fun s => s.ι.app uP
      fac := fun s u => by
        change F.map (chooseM u).left ≫ s.ι.app uP = s.ι.app u
        exact s.w (chooseM u)
      uniq := fun s k hk => by
        have hkuP := hk uP
        rw [hc_uP] at hkuP
        erw [Category.id_comp] at hkuP
        exact hkuP
    }
  }

private lemma colimitCoconeAt_pt {D : Type 1} [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
    (d0 : D)
    (P : S_mo_509802.ProjectivePresentation ((Localization.uniq Q (H0Functor R) (h0IsoMorphisms R)).functor.obj d0)) :
    (colimitCoconeAt Q d0 P).cocone.pt = (stableQuotient R).obj ((T R).obj (op P.complex)) :=
  rfl

private lemma hasPointwiseLeftKanExtension_stable {D : Type 1} [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)] :
    Functor.HasPointwiseLeftKanExtension Q.op (T R ⋙ stableQuotient R) := by
  intro d
  rcases d with ⟨d0⟩
  obtain ⟨P⟩ := exists_projectivePresentation
    ((Localization.uniq Q (H0Functor R) (h0IsoMorphisms R)).functor.obj d0)
  exact ⟨⟨colimitCoconeAt Q d0 P⟩⟩

private def h0ZeroToModEquiv (M : FPMod R) :
    h0Obj (zeroToMod M) ≃ₗ[Rᵐᵒᵖ] M.toModuleCat := by
  have hrange : LinearMap.range (zeroToMod M).d.hom = ⊥ := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩; exact rfl
    · intro hx; exact ⟨PUnit.unit, hx.symm⟩
  exact (Submodule.quotEquivOfEq _ _ hrange).trans (Submodule.quotEquivOfEqBot ⊥ rfl)

private lemma conjunct3 (R : Type) [Ring R] (D : Type 1) [Category.{0} D]
    (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)] :
    ∃ (RTs : Dᵒᵖ ⥤ StableModCat R) (αs : T R ⋙ stableQuotient R ⟶ Q.op ⋙ RTs),
      Nonempty ((Functor.LeftExtension.mk RTs αs).IsPointwiseLeftKanExtension) ∧
      RTs.IsLeftKanExtension αs ∧
      ∀ (M : FPMod R) (P : S_mo_509802.ProjectivePresentation M),
        Nonempty (RTs.obj (op (Q.obj (zeroToMod M))) ≅
          (stableQuotient R).obj ((T R).obj (op P.complex))) := by
  haveI : Functor.HasPointwiseLeftKanExtension Q.op (T R ⋙ stableQuotient R) :=
    hasPointwiseLeftKanExtension_stable Q
  refine ⟨Q.op.pointwiseLeftKanExtension (T R ⋙ stableQuotient R),
    Q.op.pointwiseLeftKanExtensionUnit (T R ⋙ stableQuotient R),
    ⟨Q.op.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension (T R ⋙ stableQuotient R)⟩,
    inferInstance, ?_⟩
  intro M P
  let e : D ≌ FPMod R := Localization.uniq Q (H0Functor R) (h0IsoMorphisms R)
  let compIso : Q ⋙ e.functor ≅ H0Functor R := Localization.compUniqFunctor Q (H0Functor R) (h0IsoMorphisms R)
  let d0 : D := Q.obj (zeroToMod M)
  let isoM : e.functor.obj d0 ≅ M :=
    (compIso.app (zeroToMod M)) ≪≫ {
      hom := ModuleCat.ofHom (h0ZeroToModEquiv M).toLinearMap
      inv := ModuleCat.ofHom (h0ZeroToModEquiv M).symm.toLinearMap
      hom_inv_id := by apply ModuleCat.hom_ext; ext x; exact (h0ZeroToModEquiv M).symm_apply_apply x
      inv_hom_id := by apply ModuleCat.hom_ext; ext x; exact (h0ZeroToModEquiv M).apply_symm_apply x
    }
  let linEquivM : M.toModuleCat ≃ₗ[Rᵐᵒᵖ] (e.functor.obj d0).toModuleCat := {
    toFun := isoM.inv.hom
    map_add' := map_add isoM.inv.hom
    map_smul' := map_smul isoM.inv.hom
    invFun := isoM.hom.hom
    left_inv := fun x => congrArg (fun k : M ⟶ M => k.hom x) isoM.inv_hom_id
    right_inv := fun x => congrArg (fun k : e.functor.obj d0 ⟶ e.functor.obj d0 => k.hom x) isoM.hom_inv_id
  }
  let P' : S_mo_509802.ProjectivePresentation (e.functor.obj d0) := {
    complex := P.complex
    proj1 := P.proj1
    proj0 := P.proj0
    h0Equiv := P.h0Equiv.trans linEquivM
  }
  exact ⟨(colimit.isoColimitCocone (colimitCoconeAt Q d0 P')) ≪≫ eqToIso (colimitCoconeAt_pt Q d0 P')⟩

end Conjunct3

section Conjunct2

private def zModFP : FPMod ℤ where
  toModuleCat := ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ
  fp := inferInstance

private def mul2Map : zModFP ⟶ zModFP :=
  ModuleCat.ofHom (LinearMap.id + LinearMap.id)

private def complexZ2 : TwoTermComplex ℤ where
  X1 := zModFP
  X0 := zModFP
  d := mul2Map

private def modZ2 : FPMod ℤ := (H0Functor ℤ).obj complexZ2

private def presZ2 : S_mo_509802.ProjectivePresentation modZ2 where
  complex := complexZ2
  proj1 := show Module.Projective ℤᵐᵒᵖ ℤᵐᵒᵖ from inferInstance
  proj0 := show Module.Projective ℤᵐᵒᵖ ℤᵐᵒᵖ from inferInstance
  h0Equiv := LinearEquiv.refl ℤᵐᵒᵖ (h0Obj complexZ2)

private lemma projective_int_two_torsion_free {P : ModuleCat.{0} ℤ} [Module.Projective ℤ P]
    (y : P) (hy : y + y = 0) : y = 0 := by
  let surj : (P →₀ ℤ) →ₗ[ℤ] P := Finsupp.linearCombination ℤ id
  have hsurj : Function.Surjective surj := by
    intro p
    refine ⟨Finsupp.single p (1 : ℤ), ?_⟩
    simp only [surj, Finsupp.linearCombination_single, id_eq]
    exact @MulAction.one_smul ℤ P _ P.isModule.toMulAction p
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property surj LinearMap.id hsurj
  have h2 : σ y + σ y = 0 := by
    rw [← map_add, hy, map_zero]
  have hσy : σ y = 0 := by
    ext p
    have hp := DFunLike.congr_fun h2 p
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hp
    simp only [Finsupp.zero_apply]
    omega
  have hretract : surj (σ y) = y := LinearMap.congr_fun hσ y
  rw [hσy, map_zero] at hretract
  exact hretract.symm

private lemma T_complexZ2_not_factorsThroughProjective :
    ¬ FactorsThroughProjective (𝟙 ((T ℤ).obj (op complexZ2))) := by
  rintro ⟨P, hP, g, h, hgh⟩
  let φ0' : DualLeftMod (R := ℤ) ℤᵐᵒᵖ := {
    toFun := fun a => a.unop
    map_add' := fun _ _ => rfl
    map_smul' := fun c a => MulOpposite.unop_mul c a
  }
  let φ0 : DualLeftMod (R := ℤ) complexZ2.X1.toModuleCat := φ0'
  let x : (T ℤ).obj (op complexZ2) := Submodule.Quotient.mk φ0
  have h2x : x + x = 0 := by
    change (Submodule.Quotient.mk (φ0 + φ0) :
      DualLeftMod (R := ℤ) complexZ2.X1.toModuleCat ⧸ LinearMap.range (dualMap complexZ2.d)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨φ0, ?_⟩
    apply LinearMap.ext
    intro a
    exact map_add φ0 a a
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hx0' : (Submodule.Quotient.mk φ0 :
        DualLeftMod (R := ℤ) complexZ2.X1.toModuleCat ⧸ LinearMap.range (dualMap complexZ2.d)) = 0 := hx0
    rw [Submodule.Quotient.mk_eq_zero] at hx0'
    rcases hx0' with ⟨ψ, hψ⟩
    let oneZ : complexZ2.X1.toModuleCat := (1 : ℤᵐᵒᵖ)
    have h1 := LinearMap.congr_fun hψ oneZ
    have h2 : (dualMap complexZ2.d ψ) oneZ = ψ oneZ + ψ oneZ := map_add ψ oneZ oneZ
    have h3 : φ0 oneZ = 1 := rfl
    rw [h2, h3] at h1
    omega
  have hgy : g.hom x = 0 := by
    apply projective_int_two_torsion_free (g.hom x)
    rw [← map_add, h2x, map_zero]
  have hx0 : x = 0 := by
    have := congrArg (fun k : (T ℤ).obj (op complexZ2) ⟶ (T ℤ).obj (op complexZ2) => k.hom x) hgh
    change x = h.hom (g.hom x) at this
    rw [hgy, map_zero] at this
    exact this
  exact hx_ne hx0

private lemma T_complexZ2_not_iso_subsingleton_in_stable
    {Z : ModuleCat.{0} ℤ} [Subsingleton Z] :
    ¬ Nonempty ((stableQuotient ℤ).obj ((T ℤ).obj (op complexZ2)) ≅ (stableQuotient ℤ).obj Z) := by
  rintro ⟨e⟩
  obtain ⟨g, hg⟩ := (stableQuotient ℤ).map_surjective e.hom
  obtain ⟨h, hh⟩ := (stableQuotient ℤ).map_surjective e.inv
  have hgh0 : g ≫ h = 0 := by
    apply ModuleCat.hom_ext
    ext x
    have hgx : g.hom x = 0 := Subsingleton.elim _ _
    change h.hom (g.hom x) = 0
    rw [hgx, map_zero]
  have h1 : (stableQuotient ℤ).map (𝟙 ((T ℤ).obj (op complexZ2))) =
      (stableQuotient ℤ).map (0 : (T ℤ).obj (op complexZ2) ⟶ (T ℤ).obj (op complexZ2)) := by
    calc (stableQuotient ℤ).map (𝟙 _)
        = 𝟙 _ := (stableQuotient ℤ).map_id _
      _ = e.hom ≫ e.inv := e.hom_inv_id.symm
      _ = (stableQuotient ℤ).map g ≫ (stableQuotient ℤ).map h := by rw [hg, hh]
      _ = (stableQuotient ℤ).map (g ≫ h) := ((stableQuotient ℤ).map_comp g h).symm
      _ = (stableQuotient ℤ).map 0 := by rw [hgh0]
  have hrel := (CategoryTheory.Quotient.functor_map_eq_iff (stableHomRel ℤ) _ _).mp h1
  change FactorsThroughProjective (𝟙 ((T ℤ).obj (op complexZ2)) - 0) at hrel
  rw [sub_zero] at hrel
  exact T_complexZ2_not_factorsThroughProjective hrel

private lemma conjunct2 :
    ∃ (R : Type) (_ : Ring R) (M : FPMod R),
      ∀ (D : Type 1) [Category.{0} D]
        (Q : TwoTermComplex R ⥤ D) [Q.IsLocalization (h0IsoMorphisms R)]
        (RT : Dᵒᵖ ⥤ ModuleCat.{0} R) (α : T R ⟶ Q.op ⋙ RT),
        RT.IsLeftKanExtension α →
        (∀ (P : S_mo_509802.ProjectivePresentation M),
          ¬ Nonempty ((T R).obj (op P.complex) ≅ RT.obj (op (Q.obj (zeroToMod M))))) ∧
        ¬ (RT ⋙ stableQuotient R).IsLeftKanExtension (Functor.whiskerRight α (stableQuotient R)) := by
  refine ⟨ℤ, inferInstance, modZ2, ?_⟩
  intro D _ Q _ RT α hRT
  haveI := hRT
  haveI hsub : Subsingleton (RT.obj (op (Q.obj (zeroToMod modZ2)))) :=
    isLeftKanExtension_subsingleton Q RT α (op (Q.obj (zeroToMod modZ2)))
  obtain ⟨RTs, αs, _, hRTs, hRTs_iso⟩ := conjunct3 ℤ D Q
  haveI := hRTs
  obtain ⟨iso_Z2⟩ := hRTs_iso modZ2 presZ2
  constructor
  · intro P
    rintro ⟨eP⟩
    obtain ⟨iso_P⟩ := hRTs_iso modZ2 P
    have eStable : (stableQuotient ℤ).obj ((T ℤ).obj (op complexZ2)) ≅
        (stableQuotient ℤ).obj (RT.obj (op (Q.obj (zeroToMod modZ2)))) :=
      iso_Z2.symm ≪≫ iso_P ≪≫ (stableQuotient ℤ).mapIso eP
    exact T_complexZ2_not_iso_subsingleton_in_stable ⟨eStable⟩
  · intro hAbs
    haveI := hAbs
    let natIso : RT ⋙ stableQuotient ℤ ≅ RTs :=
      Functor.leftKanExtensionUnique (RT ⋙ stableQuotient ℤ)
        (Functor.whiskerRight α (stableQuotient ℤ)) RTs αs
    have eStable : (stableQuotient ℤ).obj ((T ℤ).obj (op complexZ2)) ≅
        (stableQuotient ℤ).obj (RT.obj (op (Q.obj (zeroToMod modZ2)))) :=
      iso_Z2.symm ≪≫ (natIso.app (op (Q.obj (zeroToMod modZ2)))).symm
    exact T_complexZ2_not_iso_subsingleton_in_stable ⟨eStable⟩

end Conjunct2

end OMA.P_mo_509802

theorem OMA.solution : type_of% @OMA.S_mo_509802.main :=
  ⟨fun R _ D _ Q _ => OMA.P_mo_509802.conjunct1 R D Q,
   OMA.P_mo_509802.conjunct2,
   fun R _ D _ Q _ => OMA.P_mo_509802.conjunct3 R D Q⟩
