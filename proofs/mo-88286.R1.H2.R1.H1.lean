import OMAReductions.R_mo_88286_R1_H2_R1
import Mathlib

/-!
# Proof of mo-88286.R1.H2.R1.H1

Every 0-dimensional abelian variety A over a field F is isomorphic to Spec F,
and is the Jacobian of the projective line P^1_F.
The key geometric step is that any morphism P^1_F x_F P^1_F -> B to a separated
F-scheme B that is constant on the diagonal Delta is constant everywhere.
Proof: identify P^1_F x_F P^1_F with the Segre quadric Q = Proj S where S is the
bidegree (d, d) subring of F[x_0, x_1, y_0, y_1]. Then Delta = V_+(x_0 y_1 - x_1 y_0),
so Q \ Delta = D_+(x_0 y_1 - x_1 y_0) is affine. For an affine open V in B containing
the image of Delta, the closed set Z = g^{-1}(B \ V) lies in Q \ Delta, hence is both
proper and affine over F, therefore finite. On W = Q \ Z, Hartogs on each of the four
A^2 charts plus comparison in the torus chart gives Gamma(W, O_Q) = F. Thus g|_W
factors through Spec F, agrees with the constant map at a rational point of Delta,
and extends to all of Q by separatedness of B and dominance of W -> Q.
-/

namespace OMA.P_mo_88286_R1_H2_R1_H1

open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_88286
open scoped MonoidalCategory

noncomputable section

section ZeroDim

private lemma subsingleton_of_isIntegral_of_topologicalKrullDim_eq_zero
    (X : Scheme.{0}) [IsIntegral X] (hd : topologicalKrullDim X = 0) :
    Subsingleton X := by
  let η : X := genericPoint X
  have hη : IsGenericPoint η Set.univ := genericPoint_spec X
  refine ⟨fun x y => ?_⟩
  have huniq : ∀ z : X, z = η := by
    intro z
    by_contra hz
    let c₁ : TopologicalSpace.IrreducibleCloseds X :=
      ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
    let c₂ : TopologicalSpace.IrreducibleCloseds X :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
    have hcl_le : c₁ ≤ c₂ := fun _ _ => trivial
    have hcl_ne : c₁ ≠ c₂ := by
      intro heq
      have hgen : IsGenericPoint z Set.univ := by
        rw [isGenericPoint_def]
        exact congrArg (fun S : TopologicalSpace.IrreducibleCloseds X => (S : Set X)) heq
      exact hz (hgen.eq hη)
    have hlt : c₁ < c₂ := lt_of_le_of_ne hcl_le hcl_ne
    have h1 : (1 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
      let ser : LTSeries (TopologicalSpace.IrreducibleCloseds X) :=
        { length := 1
          toFun := fun i => if i = 0 then c₁ else c₂
          step := fun i => by
            show (if i.castSucc = 0 then c₁ else c₂) < (if i.succ = 0 then c₁ else c₂)
            fin_cases i
            exact hlt }
      exact le_iSup_of_le ser (by simp [ser])
    rw [hd] at h1
    norm_num at h1
  rw [huniq x, huniq y]

private lemma isIso_hom_of_dim_zero {F : Type} [Field F]
    (A : CommGrp (Space F)) (hA : IsAbelianVariety A)
    (hd : topologicalKrullDim A.X.left = 0) : IsIso A.X.hom := by
  have : GeometricallyIntegral A.X.hom := hA.2.2
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : Subsingleton A.X.left := subsingleton_of_isIntegral_of_topologicalKrullDim_eq_zero A.X.left hd
  have hfield : IsField Γ(A.X.left, ⊤) := isField_of_isIntegral_of_subsingleton A.X.left
  let : Field Γ(A.X.left, ⊤) := hfield.toField
  let s : Spec (CommRingCat.of F) ⟶ A.X.left := (MonObj.one (X := A.X)).left
  have hs : s ≫ A.X.hom = 𝟙 (Spec (CommRingCat.of F)) := Over.w (MonObj.one (X := A.X))
  let φ : CommRingCat.of F ⟶ Γ(A.X.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ A.X.hom.appTop
  let ψ : Γ(A.X.left, ⊤) ⟶ CommRingCat.of F :=
    s.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom
  have hcomp : φ ≫ ψ = 𝟙 (CommRingCat.of F) := by
    dsimp [φ, ψ]
    rw [Category.assoc, ← Category.assoc A.X.hom.appTop s.appTop,
      ← Scheme.Hom.comp_appTop, hs, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
  have hψ_inj : Function.Injective ψ.hom := RingHom.injective ψ.hom
  have hψ_surj : Function.Surjective ψ.hom := fun x =>
    ⟨φ.hom x, by simpa using congrArg (fun g => g x) hcomp⟩
  have hψ_bij : Function.Bijective ψ.hom := ⟨hψ_inj, hψ_surj⟩
  have : IsIso ψ := (ConcreteCategory.isIso_iff_bijective ψ).mpr hψ_bij
  have : IsIso φ := by
    refine ⟨ψ, hcomp, ?_⟩
    apply (cancel_mono ψ).mp
    rw [Category.assoc, hcomp, Category.comp_id, Category.id_comp]
  have : IsIso A.X.hom.appTop := by
    have heq : A.X.hom.appTop = (Scheme.ΓSpecIso (CommRingCat.of F)).hom ≫ φ := by
      simp [φ]
    rw [heq]
    infer_instance
  have hnat : A.X.hom ≫ (Spec (CommRingCat.of F)).toSpecΓ =
      A.X.left.toSpecΓ ≫ Spec.map A.X.hom.appTop :=
    Scheme.toSpecΓ_naturality A.X.hom
  have : IsIso (A.X.left.toSpecΓ ≫ Spec.map A.X.hom.appTop) := by
    change IsIso (A.X.left.isoSpec.hom ≫ Spec.map A.X.hom.appTop)
    infer_instance
  rw [← hnat] at this
  exact IsIso.of_isIso_comp_right A.X.hom (Spec (CommRingCat.of F)).toSpecΓ

end ZeroDim

section ProjectiveLine

abbrev P1Ring (F : Type) [Field F] := MvPolynomial (Fin 2) F

abbrev P1Graded (F : Type) [Field F] : ℕ → Submodule F (P1Ring F) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) F

private instance instP1GradedAlgebra (F : Type) [Field F] : GradedAlgebra (P1Graded F) :=
  MvPolynomial.gradedAlgebra

private def p1DegZeroEquiv (F : Type) [Field F] : F ≃+* P1Graded F 0 where
  toFun a := ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C (Fin 2) a⟩
  invFun p := MvPolynomial.constantCoeff p.1
  left_inv a := MvPolynomial.constantCoeff_C (Fin 2) a
  right_inv p := by
    ext1
    have hp : (p.1).IsHomogeneous 0 := p.2
    apply MvPolynomial.ext
    intro m
    by_cases hm : m = 0
    · subst hm; simp [MvPolynomial.constantCoeff_eq]
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      by_contra hne
      have hdeg := hp (Ne.symm hne)
      have hsum : ∑ k : Fin 2, m k = 0 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
      apply hm
      apply Finsupp.ext
      intro i
      exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
  map_mul' a b := by ext; simp [map_mul]
  map_add' a b := by ext; simp [map_add]

private lemma p1_irrelevant_le_span (F : Type) [Field F] :
    (HomogeneousIdeal.irrelevant (P1Graded F)).toIdeal ≤
      Ideal.span (Set.range (fun i : Fin 2 => (MvPolynomial.X i : P1Ring F))) := by
  intro f hf
  have h0 : MvPolynomial.constantCoeff f = 0 := by
    classical
    change f ∈ HomogeneousIdeal.irrelevant (P1Graded F) at hf
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hf
    have hsum := DirectSum.sum_support_decompose (P1Graded F) f
    rw [← hsum, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : d = 0
    · subst hd; simp [hf]
    · have hhom : (DirectSum.decompose (P1Graded F) f d : P1Ring F).IsHomogeneous d :=
        (DirectSum.decompose (P1Graded F) f d).2
      rw [MvPolynomial.constantCoeff_eq]
      by_contra hne
      have hdeg := hhom hne
      simp [Finsupp.weight_apply] at hdeg
      exact hd hdeg.symm
  rw [MvPolynomial.as_sum f]
  refine Ideal.sum_mem _ fun m hm => ?_
  by_cases hm0 : m = 0
  · subst hm0
    have : MvPolynomial.coeff 0 f = 0 := by
      simpa [MvPolynomial.constantCoeff_eq] using h0
    simp [this] at hm
  · have hex : ∃ i : Fin 2, m i ≠ 0 := by
      by_contra h
      push Not at h
      exact hm0 (Finsupp.ext h)
    obtain ⟨i, hi⟩ := hex
    have hdiv : MvPolynomial.X i ∣ MvPolynomial.monomial m (MvPolynomial.coeff m f) := by
      refine ⟨MvPolynomial.monomial (m - Finsupp.single i 1) (MvPolynomial.coeff m f), ?_⟩
      rw [MvPolynomial.X, MvPolynomial.monomial_mul]
      simp only [one_mul]
      refine congrArg (fun s => MvPolynomial.monomial s (MvPolynomial.coeff m f)) ?_
      apply Finsupp.ext
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
        omega
      · simp [hj]
    obtain ⟨q, hq⟩ := hdiv
    rw [hq]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨i, rfl⟩)

private lemma p1_finiteType (F : Type) [Field F] :
    Algebra.FiniteType (P1Graded F 0) (P1Ring F) := by
  classical
  let gens : Finset (P1Ring F) :=
    (Finset.univ : Finset (Fin 2)).image (fun i => (MvPolynomial.X i : P1Ring F))
  refine ⟨⟨gens, ?_⟩⟩
  rw [eq_top_iff]
  have hmem : ∀ f : P1Ring F, f ∈ Algebra.adjoin (P1Graded F 0) (gens : Set (P1Ring F)) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have ha : MvPolynomial.C a = algebraMap (P1Graded F 0) (P1Ring F) (p1DegZeroEquiv F a) := rfl
      rw [ha]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
      exact Finset.mem_coe.mpr
        (Finset.mem_image_of_mem (fun j : Fin 2 => (MvPolynomial.X j : P1Ring F)) (Finset.mem_univ i))
  intro f _
  exact hmem f

private abbrev P1Scheme (F : Type) [Field F] : Scheme.{0} :=
  Proj (P1Graded F)

private def P1ToSpec (F : Type) [Field F] : P1Scheme F ⟶ Spec (CommRingCat.of F) :=
  Proj.toSpecZero (P1Graded F) ≫ Spec.map (CommRingCat.ofHom (p1DegZeroEquiv F).toRingHom)

private abbrev P1 (F : Type) [Field F] : Space F :=
  Over.mk (P1ToSpec F)

private lemma p1_isProper (F : Type) [Field F] : IsProper (P1 F).hom := by
  dsimp [P1, P1ToSpec]
  have : Algebra.FiniteType (P1Graded F 0) (P1Ring F) := p1_finiteType F
  have : IsIso (CommRingCat.ofHom (p1DegZeroEquiv F).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom (p1DegZeroEquiv F).toRingHom)).mpr
      (p1DegZeroEquiv F).bijective
  have : IsIso (Spec.map (CommRingCat.ofHom (p1DegZeroEquiv F).toRingHom)) := inferInstance
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)
    (Proj.toSpecZero (P1Graded F))
    (Spec.map (CommRingCat.ofHom (p1DegZeroEquiv F).toRingHom))).mpr inferInstance

private lemma p1_X_mem_one (F : Type) [Field F] (i : Fin 2) :
    (MvPolynomial.X i : P1Ring F) ∈ P1Graded F 1 :=
  MvPolynomial.isHomogeneous_X F i

private def otherFin2 (i : Fin 2) : Fin 2 := 1 - i

private lemma otherFin2_ne (i : Fin 2) : otherFin2 i ≠ i := by
  fin_cases i <;> decide

private lemma otherFin2_involutive (i : Fin 2) : otherFin2 (otherFin2 i) = i := by
  fin_cases i <;> decide

private lemma p1_away_X_equiv_aux (F : Type) [Field F] (i : Fin 2) :
    ∃ e : HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X i) ≃+* Polynomial F,
      (∀ a : F, e (HomogeneousLocalization.fromZeroRingHom (P1Graded F) _ (p1DegZeroEquiv F a)) =
        Polynomial.C a) ∧
      e (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i) 1
        (MvPolynomial.X (otherFin2 i)) (by simpa using p1_X_mem_one F (otherFin2 i))) =
        Polynomial.X := by
  let j := otherFin2 i
  let g_to : P1Ring F →+* Polynomial F :=
    MvPolynomial.eval₂Hom Polynomial.C (fun k => if k = i then 1 else Polynomial.X)
  have hg_Xi : g_to (MvPolynomial.X i) = 1 := by simp [g_to]
  have hg_Xj : g_to (MvPolynomial.X j) = Polynomial.X := by
    simp [g_to, j, otherFin2_ne i]
  have hg_pow_unit : ∀ s : Submonoid.powers (MvPolynomial.X i : P1Ring F), IsUnit (g_to s) := by
    rintro ⟨_, n, rfl⟩
    simp [hg_Xi]
  let g_loc : Localization.Away (MvPolynomial.X i : P1Ring F) →+* Polynomial F :=
    IsLocalization.lift hg_pow_unit
  let toFun : HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X i) →+* Polynomial F :=
    g_loc.comp (algebraMap (HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X i))
      (Localization.Away (MvPolynomial.X i : P1Ring F)))
  let t : HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X i) :=
    HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i) 1
      (MvPolynomial.X j) (by simpa using p1_X_mem_one F j)
  let c_hom : F →+* HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X i) :=
    (HomogeneousLocalization.fromZeroRingHom (P1Graded F) _).comp (p1DegZeroEquiv F).toRingHom
  let invFun : Polynomial F →+* HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X i) :=
    Polynomial.eval₂RingHom c_hom t
  have hpow_mem : ∀ k : ℕ, (MvPolynomial.X i : P1Ring F) ^ k ∈
      Submonoid.powers (MvPolynomial.X i : P1Ring F) := fun k => ⟨k, rfl⟩
  have hleft : ∀ x, invFun (toFun x) = x := by
    intro x
    obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨n, hn⟩⟩, rfl⟩ :=
      HomogeneousLocalization.mk_surjective x
    have hn' : (MvPolynomial.X i : P1Ring F) ^ n = den := hn
    have hnd : n = d := by
      have h1 : (MvPolynomial.X i : P1Ring F) ^ n ∈ P1Graded F n := by
        simpa using SetLike.pow_mem_graded n (p1_X_mem_one F i)
      have hne : (MvPolynomial.X i : P1Ring F) ^ n ≠ 0 :=
        pow_ne_zero n (MvPolynomial.X_ne_zero i)
      exact (DirectSum.degree_eq_of_mem_mem (P1Graded F) (hn' ▸ hden) h1 hne).symm
    subst hnd
    have hval_inv : ∀ p : P1Ring F, p.IsHomogeneous n →
        (HomogeneousLocalization.val (invFun (g_to p))) =
        Localization.mk p ⟨(MvPolynomial.X i : P1Ring F) ^ n, hpow_mem n⟩ := by
      intro p hp
      rw [MvPolynomial.as_sum p, map_sum, map_sum, ← HomogeneousLocalization.algebraMap_apply, map_sum]
      simp only [HomogeneousLocalization.algebraMap_apply]
      calc
        ∑ m ∈ p.support, (invFun (g_to (MvPolynomial.monomial m (MvPolynomial.coeff m p)))).val
            = ∑ m ∈ p.support, Localization.mk (MvPolynomial.monomial m (MvPolynomial.coeff m p))
                ⟨(MvPolynomial.X i : P1Ring F) ^ n, hpow_mem n⟩ := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hdeg : m i + m j = n := by
            have h := hp (MvPolynomial.mem_support_iff.mp hm)
            have hsum : ∑ k : Fin 2, m k = n := by
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
            have hpair : ∑ k : Fin 2, m k = m i + m j := by
              fin_cases i <;> simp [j, otherFin2, Fin.sum_univ_two, add_comm]
            exact hpair.symm.trans hsum
          have hg_mon : g_to (MvPolynomial.monomial m (MvPolynomial.coeff m p)) =
              Polynomial.C (MvPolynomial.coeff m p) * Polynomial.X ^ (m j) := by
            dsimp only [g_to]
            rw [MvPolynomial.eval₂Hom_monomial]
            congr 1
            rw [Finsupp.prod_fintype _ _ (by intro; simp)]
            fin_cases i <;> simp [j, otherFin2, Fin.prod_univ_two]
          rw [hg_mon, map_mul, map_pow]
          have hinv_C : invFun (Polynomial.C (MvPolynomial.coeff m p)) =
              c_hom (MvPolynomial.coeff m p) := by simp [invFun]
          have hinv_X : invFun Polynomial.X = t := by simp [invFun]
          rw [hinv_C, hinv_X, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
          rw [HomogeneousLocalization.Away.val_mk]
          change Localization.mk (MvPolynomial.C (MvPolynomial.coeff m p)) 1 *
              Localization.mk (MvPolynomial.X j)
                ⟨(MvPolynomial.X i : P1Ring F) ^ 1, hpow_mem 1⟩ ^ (m j) = _
          rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
            Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          simp only [OneMemClass.coe_one, one_mul, pow_one, SubmonoidClass.coe_pow]
          have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
              MvPolynomial.C (MvPolynomial.coeff m p) *
                (MvPolynomial.X i) ^ (m i) * (MvPolynomial.X j) ^ (m j) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro; simp)]
            fin_cases i <;> simp [j, otherFin2, Fin.prod_univ_two] <;> ring
          rw [hmon, ← hdeg, pow_add]
          ring
        _ = Localization.mk (∑ m ∈ p.support, MvPolynomial.monomial m (MvPolynomial.coeff m p))
              ⟨(MvPolynomial.X i : P1Ring F) ^ n, hpow_mem n⟩ := by
          let d' : Submonoid.powers (MvPolynomial.X i : P1Ring F) :=
            ⟨(MvPolynomial.X i : P1Ring F) ^ n, hpow_mem n⟩
          induction p.support using Finset.cons_induction with
          | empty => simp [Localization.mk_zero]
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, ih, Localization.add_mk_self]
    apply HomogeneousLocalization.val_injective
    have hto : toFun (HomogeneousLocalization.mk ⟨n, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨n, hn⟩⟩) =
        g_to num := by
      change g_loc (HomogeneousLocalization.val
        (HomogeneousLocalization.mk ⟨n, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨n, hn⟩⟩)) = g_to num
      rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
      simp [← hn', hg_Xi]
    rw [hto, hval_inv num hnum, HomogeneousLocalization.val_mk]
    congr 1
    exact Subtype.ext hn'
  have hto_c : ∀ a : F, toFun (c_hom a) = Polynomial.C a := by
    intro a
    change g_loc (HomogeneousLocalization.val (c_hom a)) = Polynomial.C a
    change g_loc (Localization.mk (MvPolynomial.C a) 1) = Polynomial.C a
    rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    simp [g_to]
  have hto_t : toFun t = Polynomial.X := by
    change g_loc (HomogeneousLocalization.val t) = Polynomial.X
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    simp [hg_Xi, hg_Xj]
  have hright : toFun.comp invFun = RingHom.id (Polynomial F) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.id_apply]
      have : invFun (Polynomial.C a) = c_hom a := Polynomial.eval₂_C c_hom t
      rw [this, hto_c]
    · rw [RingHom.comp_apply, RingHom.id_apply]
      have : invFun Polynomial.X = t := Polynomial.eval₂_X c_hom t
      rw [this, hto_t]
  exact ⟨RingEquiv.ofRingHom toFun invFun hright (RingHom.ext hleft), hto_c, hto_t⟩

private lemma p1_smooth (F : Type) [Field F] : Smooth (P1 F).hom := by
  let cov := Proj.affineOpenCoverOfIrrelevantLESpan (P1Graded F)
    (fun i : Fin 2 => (MvPolynomial.X i : P1Ring F))
    (p1_X_mem_one F) (fun _ => Nat.one_pos) (p1_irrelevant_le_span F)
  have : ∀ i : cov.openCover.I₀, IsAffine (cov.openCover.X i) := fun i => by
    let j : Fin 2 := i
    change IsAffine (Spec (CommRingCat.of
      (HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X j))))
    infer_instance
  refine HasRingHomProperty.of_source_openCover (P := @Smooth) cov.openCover fun i => ?_
  rw [← HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
  let j : Fin 2 := i
  change Smooth (Proj.awayι (P1Graded F) (MvPolynomial.X j) (p1_X_mem_one F j) Nat.one_pos ≫
    P1ToSpec F)
  rw [P1ToSpec, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @Smooth)]
  obtain ⟨e, he_c, _⟩ := p1_away_X_equiv_aux F j
  have heq : (CommRingCat.ofHom (p1DegZeroEquiv F).toRingHom ≫
      CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (P1Graded F) _)).hom =
      e.symm.toRingHom.comp (algebraMap F (Polynomial F)) := by
    apply RingHom.ext
    intro a
    apply e.injective
    simpa [RingHom.comp_apply] using he_c a
  rw [heq]
  have hs_poly : (algebraMap F (Polynomial F)).Smooth := by
    rw [RingHom.smooth_def, RingHom.formallySmooth_algebraMap,
      RingHom.finitePresentation_algebraMap]
    exact ⟨Algebra.FormallySmooth.polynomial F, inferInstance⟩
  exact RingHom.Smooth.comp hs_poly (RingHom.Smooth.of_bijective e.symm.bijective)

private lemma isIntegral_of_two_open_cover {X : Scheme.{0}}
    (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    [IsIntegral U.toScheme] [IsIntegral V.toScheme]
    (hnon : Set.Nonempty ((U ⊓ V : X.Opens) : Set X)) : IsIntegral X := by
  let hcov : X.OpenCover :=
    { I₀ := Bool
      X := fun b => if b then U.toScheme else V.toScheme
      f := fun b => match b with | true => U.ι | false => V.ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun b => by cases b <;> infer_instance⟩
        have hx : x ∈ (U ⊔ V : X.Opens) := by rw [hUV]; trivial
        rcases hx with h | h
        · exact ⟨true, by simpa [Scheme.Opens.range_ι] using h⟩
        · exact ⟨false, by simpa [Scheme.Opens.range_ι] using h⟩ }
  have : ∀ b : Bool, IsReduced (hcov.X b) := fun b => by cases b <;> dsimp [hcov] <;> infer_instance
  have : IsReduced X := IsReduced.of_openCover X hcov
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, inferInstance⟩
  have hU_irr : IsIrreducible (U : Set X) := by
    have := IrreducibleSpace.isIrreducible_univ U.toScheme
    simpa [Set.image_univ, Scheme.Opens.range_ι] using this.image U.ι U.ι.continuous.continuousOn
  have hV_irr : IsIrreducible (V : Set X) := by
    have := IrreducibleSpace.isIrreducible_univ V.toScheme
    simpa [Set.image_univ, Scheme.Opens.range_ι] using this.image V.ι V.ι.continuous.continuousOn
  refine { isPreirreducible_univ := ?_, toNonempty := ⟨hnon.choose⟩ }
  intro A B hA hB hUA hUB
  have hcover : (U : Set X) ∪ (V : Set X) = Set.univ := congrArg SetLike.coe hUV
  have hU_open : IsOpen (U : Set X) := U.isOpen
  have hV_open : IsOpen (V : Set X) := V.isOpen
  obtain ⟨w, hwU, hwV⟩ := hnon
  have hmeet : ∀ (O : Set X), IsOpen O → O.Nonempty → (O ∩ (U : Set X)).Nonempty ∨
      (O ∩ (V : Set X)).Nonempty := by
    intro O _ ⟨x, hx⟩
    have hx' : x ∈ (U : Set X) ∪ (V : Set X) := by rw [hcover]; trivial
    rcases hx' with h | h
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  have hdense_U : ∀ (O : Set X), IsOpen O → (O ∩ (U : Set X)).Nonempty →
      (O ∩ (V : Set X)).Nonempty := by
    intro O hO hOU
    obtain ⟨y, hy⟩ := hU_irr.isPreirreducible _ _ hO hV_open
      (by simpa [Set.inter_comm] using hOU) ⟨w, hwU, hwV⟩
    exact ⟨y, hy.2.1, hy.2.2⟩
  have hdense_V : ∀ (O : Set X), IsOpen O → (O ∩ (V : Set X)).Nonempty →
      (O ∩ (U : Set X)).Nonempty := by
    intro O hO hOV
    obtain ⟨y, hy⟩ := hV_irr.isPreirreducible _ _ hO hU_open
      (by simpa [Set.inter_comm] using hOV) ⟨w, hwV, hwU⟩
    exact ⟨y, hy.2.1, hy.2.2⟩
  have hAU : (A ∩ (U : Set X)).Nonempty :=
    (hmeet A hA (by simpa using hUA)).elim id (hdense_V A hA)
  have hBU : (B ∩ (U : Set X)).Nonempty :=
    (hmeet B hB (by simpa using hUB)).elim id (hdense_V B hB)
  obtain ⟨z, _, hzA, hzB⟩ := hU_irr.isPreirreducible _ _ hA hB
    (by simpa [Set.inter_comm] using hAU) (by simpa [Set.inter_comm] using hBU)
  exact ⟨z, trivial, hzA, hzB⟩

private lemma p1_geometricallyIntegral (F : Type) [Field F] : GeometricallyIntegral (P1 F).hom := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) IsIntegral :=
    ⟨fun e h => @IsIntegral.of_isIso _ _ h e.hom _⟩
  rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ y
  let f : P1Scheme F ⟶ Spec (CommRingCat.of F) := (P1 F).hom
  let U0 := Proj.basicOpen (P1Graded F) (MvPolynomial.X 0)
  let U1 := Proj.basicOpen (P1Graded F) (MvPolynomial.X 1)
  have hsup : U0 ⊔ U1 = ⊤ := by
    have := Proj.iSup_basicOpen_eq_top (P1Graded F) (fun i : Fin 2 => (MvPolynomial.X i : P1Ring F))
      (p1_irrelevant_le_span F)
    rw [← this]
    ext x
    simp [U0, U1, Fin.exists_fin_two]
  let p : pullback f y ⟶ P1Scheme F := pullback.fst f y
  let V0 : (pullback f y).Opens := p ⁻¹ᵁ U0
  let V1 : (pullback f y).Opens := p ⁻¹ᵁ U1
  have hVsup : V0 ⊔ V1 = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    have hx : p x ∈ U0 ⊔ U1 := by rw [hsup]; trivial
    exact hx
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  let : Algebra F K := φ.hom.toAlgebra
  have hy : Spec.map φ = Spec.map (CommRingCat.ofHom (algebraMap F K)) := rfl
  have hchart : ∀ i : Fin 2,
      IsIntegral (p ⁻¹ᵁ Proj.basicOpen (P1Graded F) (MvPolynomial.X i)).toScheme := by
    intro i
    obtain ⟨e, he_c, _⟩ := p1_away_X_equiv_aux F i
    let ιi := Proj.awayι (P1Graded F) (MvPolynomial.X i) (p1_X_mem_one F i) Nat.one_pos
    let map_pb : pullback (ιi ≫ f) (Spec.map φ) ⟶ pullback f (Spec.map φ) :=
      pullback.map (ιi ≫ f) (Spec.map φ) f (Spec.map φ) ιi (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])
    have hmap_fst : map_pb ≫ p = pullback.fst (ιi ≫ f) (Spec.map φ) ≫ ιi := by
      dsimp only [map_pb, p]; exact pullback.lift_fst _ _ _
    have hmap_snd : map_pb ≫ pullback.snd f (Spec.map φ) = pullback.snd (ιi ≫ f) (Spec.map φ) := by
      dsimp only [map_pb]; rw [pullback.lift_snd, Category.comp_id]
    have hpb_sq : IsPullback map_pb (pullback.fst (ιi ≫ f) (Spec.map φ)) p ιi :=
      IsPullback.of_right
        (by rw [hmap_snd]; exact (IsPullback.of_hasPullback (ιi ≫ f) (Spec.map φ)).flip)
        hmap_fst (IsPullback.of_hasPullback f (Spec.map φ)).flip
    have : IsOpenImmersion map_pb :=
      MorphismProperty.of_isPullback hpb_sq.flip inferInstance
    have hrange : Set.range map_pb =
        Set.range (p ⁻¹ᵁ Proj.basicOpen (P1Graded F) (MvPolynomial.X i)).ι := by
      have hpb := hpb_sq.flip
      have h1 : Set.range map_pb = p ⁻¹' Set.range ιi := by
        rw [← hpb.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
        have hsurj : Function.Surjective hpb.isoPullback.hom.base :=
          hpb.isoPullback.hom.homeomorph.surjective
        rw [Set.range_eq_univ.mpr hsurj, Set.image_univ]
        exact IsOpenImmersion.range_pullbackSnd ιi p
      rw [h1, Scheme.Opens.range_ι]
      change p ⁻¹' Set.range ιi = p ⁻¹' (Proj.basicOpen (P1Graded F) (MvPolynomial.X i) : Set _)
      congr 1
      exact congrArg SetLike.coe (Proj.opensRange_awayι (P1Graded F) (MvPolynomial.X i)
        (p1_X_mem_one F i) Nat.one_pos)
    let e1 : (p ⁻¹ᵁ Proj.basicOpen (P1Graded F) (MvPolynomial.X i)).toScheme ≅
        pullback (ιi ≫ f) (Spec.map φ) :=
      (IsOpenImmersion.isoOfRangeEq map_pb
        (p ⁻¹ᵁ Proj.basicOpen (P1Graded F) (MvPolynomial.X i)).ι hrange).symm
    let e_src : Spec (CommRingCat.of (HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X i))) ≅
        Spec (CommRingCat.of (Polynomial F)) :=
      Scheme.Spec.mapIso e.symm.toCommRingCatIso.op
    have hιif : e_src.inv ≫ ιi ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F))) := by
      dsimp [e_src, ιi, f, P1, P1ToSpec]
      rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
      simpa [RingHom.comp_apply] using he_c a
    let e_pb_iso : pullback (ιi ≫ f) (Spec.map φ) ≅
        pullback (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F))))
          (Spec.map (CommRingCat.ofHom (algebraMap F K))) :=
      { hom := pullback.map (ιi ≫ f) (Spec.map φ)
          (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F))))
          (Spec.map (CommRingCat.ofHom (algebraMap F K)))
          e_src.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id]; exact ((Iso.eq_inv_comp e_src).mp hιif.symm).symm)
          (by rw [Category.comp_id, Category.id_comp]; exact hy)
        inv := pullback.map
          (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F))))
          (Spec.map (CommRingCat.ofHom (algebraMap F K)))
          (ιi ≫ f) (Spec.map φ)
          e_src.inv (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id]; exact hιif.symm)
          (by rw [Category.comp_id, Category.id_comp]; exact hy.symm)
        hom_inv_id := by
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
              Iso.hom_inv_id, Category.comp_id, Category.id_comp]
          · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
              Iso.inv_hom_id, Category.comp_id, Category.id_comp]
          · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp] }
    let e_spec : pullback (ιi ≫ f) (Spec.map φ) ≅ Spec (CommRingCat.of (TensorProduct F (Polynomial F) K)) :=
      e_pb_iso ≪≫ pullbackSpecIso F (Polynomial F) K
    have : IsDomain (TensorProduct F (Polynomial F) K) := by
      let eq1 : TensorProduct F (Polynomial F) K ≃ₐ[F]
          TensorProduct F (MvPolynomial (Fin 1) F) K :=
        Algebra.TensorProduct.congr (MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm (AlgEquiv.refl)
      let eq2 : TensorProduct F (MvPolynomial (Fin 1) F) K ≃ₐ[F]
          MvPolynomial (Fin 1) K :=
        (Algebra.TensorProduct.comm F _ K).trans
          ((MvPolynomial.algebraTensorAlgEquiv F K).restrictScalars F)
      exact (eq1.toRingEquiv.trans eq2.toRingEquiv).toMulEquiv.isDomain (MvPolynomial (Fin 1) K)
    have : IsIntegral (Spec (CommRingCat.of (TensorProduct F (Polynomial F) K))) :=
      (affine_isIntegral_iff _).mpr inferInstance
    exact @IsIntegral.of_isIso _ _ _ (e1 ≪≫ e_spec).inv _
  have : IsIntegral V0.toScheme := hchart 0
  have : IsIntegral V1.toScheme := hchart 1
  have hnon : Set.Nonempty (SetLike.coe (V0 ⊓ V1)) := by
    let ev : P1Ring F →+* F := MvPolynomial.eval (fun _ => (1 : F))
    have hpow : ∀ s : Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : P1Ring F),
        IsUnit (ev s) := by
      rintro ⟨_, n, rfl⟩
      simp [ev]
    let ev_loc : HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X 0 * MvPolynomial.X 1) →+* F :=
      (IsLocalization.lift hpow).comp
        (algebraMap (HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X 0 * MvPolynomial.X 1))
          (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : P1Ring F)))
    let q : Spec (CommRingCat.of K) ⟶ P1Scheme F :=
      Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫
        Spec.map (CommRingCat.ofHom ev_loc) ≫
        Proj.awayι (P1Graded F) (MvPolynomial.X 0 * MvPolynomial.X 1)
          (SetLike.mul_mem_graded (p1_X_mem_one F 0) (p1_X_mem_one F 1))
          (Nat.add_pos_left Nat.one_pos 1)
    have hqf : q ≫ f = Spec.map φ := by
      rw [hy]
      dsimp [q, f, P1, P1ToSpec]
      simp only [Category.assoc]
      rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      change (algebraMap F K) (ev_loc (HomogeneousLocalization.fromZeroRingHom (P1Graded F) _
        (p1DegZeroEquiv F a))) = algebraMap F K a
      congr 1
      change IsLocalization.lift hpow
        (Localization.mk (MvPolynomial.C a)
          (1 : Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : P1Ring F))) = a
      rw [Localization.mk_one_eq_algebraMap
          (M := Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : P1Ring F)),
        IsLocalization.lift_eq]
      simp [ev]
    let pt_pb : Spec (CommRingCat.of K) ⟶ pullback f (Spec.map φ) := pullback.lift q (𝟙 _) hqf
    let ptK : Spec (CommRingCat.of K) := (⟨⊥, inferInstance⟩ : PrimeSpectrum K)
    refine ⟨pt_pb ptK, ?_, ?_⟩
    · change (pt_pb ≫ p) ptK ∈ U0
      have hfst : pt_pb ≫ p = q := pullback.lift_fst _ _ _
      rw [hfst]
      have : Set.range q ⊆ (U0 : Set (P1Scheme F)) := by
        intro z ⟨w, hw⟩
        subst hw
        have hmem : (Proj.awayι (P1Graded F) (MvPolynomial.X 0 * MvPolynomial.X 1)
            (SetLike.mul_mem_graded (p1_X_mem_one F 0) (p1_X_mem_one F 1))
            (Nat.add_pos_left Nat.one_pos 1))
            ((Spec.map (CommRingCat.ofHom ev_loc)) ((Spec.map (CommRingCat.ofHom (algebraMap F K))) w)) ∈
            Proj.basicOpen (P1Graded F) (MvPolynomial.X 0 * MvPolynomial.X 1) := by
          rw [← Proj.opensRange_awayι (P1Graded F) (MvPolynomial.X 0 * MvPolynomial.X 1)
            (SetLike.mul_mem_graded (p1_X_mem_one F 0) (p1_X_mem_one F 1))
            (Nat.add_pos_left Nat.one_pos 1)]
          exact ⟨(Spec.map (CommRingCat.ofHom ev_loc)) ((Spec.map (CommRingCat.ofHom (algebraMap F K))) w), rfl⟩
        rw [Proj.basicOpen_mul] at hmem
        exact hmem.1
      exact this ⟨ptK, rfl⟩
    · change (pt_pb ≫ p) ptK ∈ U1
      have hfst : pt_pb ≫ p = q := pullback.lift_fst _ _ _
      rw [hfst]
      have : Set.range q ⊆ (U1 : Set (P1Scheme F)) := by
        intro z ⟨w, hw⟩
        subst hw
        have hmem : (Proj.awayι (P1Graded F) (MvPolynomial.X 0 * MvPolynomial.X 1)
            (SetLike.mul_mem_graded (p1_X_mem_one F 0) (p1_X_mem_one F 1))
            (Nat.add_pos_left Nat.one_pos 1))
            ((Spec.map (CommRingCat.ofHom ev_loc)) ((Spec.map (CommRingCat.ofHom (algebraMap F K))) w)) ∈
            Proj.basicOpen (P1Graded F) (MvPolynomial.X 0 * MvPolynomial.X 1) := by
          rw [← Proj.opensRange_awayι (P1Graded F) (MvPolynomial.X 0 * MvPolynomial.X 1)
            (SetLike.mul_mem_graded (p1_X_mem_one F 0) (p1_X_mem_one F 1))
            (Nat.add_pos_left Nat.one_pos 1)]
          exact ⟨(Spec.map (CommRingCat.ofHom ev_loc)) ((Spec.map (CommRingCat.ofHom (algebraMap F K))) w), rfl⟩
        rw [Proj.basicOpen_mul] at hmem
        exact hmem.2
      exact this ⟨ptK, rfl⟩
  exact isIntegral_of_two_open_cover V0 V1 hVsup hnon

private lemma topologicalKrullDim_le_of_open_cover {X : Type*} [TopologicalSpace X]
    {ι : Type*} (U : ι → TopologicalSpace.Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i)
    {n : WithBot ℕ∞} (hn : ∀ i, topologicalKrullDim (U i) ≤ n) :
    topologicalKrullDim X ≤ n := by
  refine iSup_le fun ser => ?_
  have hne0 : (ser.toFun 0 : Set X).Nonempty := (ser.toFun 0).isIrreducible.nonempty
  obtain ⟨x, hx0⟩ := hne0
  obtain ⟨i, hxi⟩ := hU x
  have hmem : ∀ k : Fin (ser.length + 1), x ∈ ser.toFun k := by
    intro k
    have hle : ser.toFun 0 ≤ ser.toFun k := ser.monotone (Fin.zero_le k)
    exact hle hx0
  let restrict (k : Fin (ser.length + 1)) : TopologicalSpace.IrreducibleCloseds (U i) :=
    { carrier := Subtype.val ⁻¹' (ser.toFun k : Set X)
      isIrreducible' := by
        refine ⟨⟨⟨x, hxi⟩, hmem k⟩, ?_⟩
        intro A B hA hB hAU hBU
        rw [isOpen_induced_iff] at hA hB
        obtain ⟨A', hA', rfl⟩ := hA
        obtain ⟨B', hB', rfl⟩ := hB
        have hAU' : ((ser.toFun k : Set X) ∩ (A' ∩ (U i : Set X))).Nonempty := by
          obtain ⟨⟨y, hyU⟩, hyk, hyA⟩ := hAU
          exact ⟨y, hyk, hyA, hyU⟩
        have hBU' : ((ser.toFun k : Set X) ∩ (B' ∩ (U i : Set X))).Nonempty := by
          obtain ⟨⟨y, hyU⟩, hyk, hyB⟩ := hBU
          exact ⟨y, hyk, hyB, hyU⟩
        obtain ⟨z, hzk, ⟨hzA, hzU⟩, hzB, _⟩ :=
          (ser.toFun k).isIrreducible.isPreirreducible (A' ∩ U i) (B' ∩ U i)
            (hA'.inter (U i).isOpen) (hB'.inter (U i).isOpen) hAU' hBU'
        exact ⟨⟨z, hzU⟩, hzk, hzA, hzB⟩
      isClosed' := (ser.toFun k).isClosed.preimage continuous_subtype_val }
  have hstep : ∀ k : Fin ser.length, restrict k.castSucc < restrict k.succ := by
    intro k
    have hle : restrict k.castSucc ≤ restrict k.succ := fun y hy => ser.strictMono k.castSucc_lt_succ |>.le hy
    refine lt_of_le_of_ne hle fun heq => ?_
    have hlt : ser.toFun k.castSucc < ser.toFun k.succ := ser.step k
    refine hlt.ne ?_
    apply TopologicalSpace.IrreducibleCloseds.ext
    ext y
    constructor
    · exact fun hy => hlt.le hy
    · intro hy
      by_contra hny
      have hopen : IsOpen ((ser.toFun k.castSucc : Set X)ᶜ) :=
        (ser.toFun k.castSucc).isClosed.isOpen_compl
      have hmeet1 : ((ser.toFun k.succ : Set X) ∩ (ser.toFun k.castSucc : Set X)ᶜ).Nonempty :=
        ⟨y, hy, hny⟩
      have hmeet2 : ((ser.toFun k.succ : Set X) ∩ (U i : Set X)).Nonempty :=
        ⟨x, hmem k.succ, hxi⟩
      obtain ⟨z, hz1, hz_not, hzU⟩ :=
        (ser.toFun k.succ).isIrreducible.isPreirreducible _ _ hopen (U i).isOpen hmeet1 hmeet2
      have hzin : (⟨z, hzU⟩ : U i) ∈ restrict k.succ := hz1
      rw [← heq] at hzin
      exact hz_not hzin
  let serU : LTSeries (TopologicalSpace.IrreducibleCloseds (U i)) :=
    { length := ser.length
      toFun := restrict
      step := hstep }
  exact (le_iSup_of_le serU le_rfl).trans (hn i)

private lemma p1_dim_eq_one (F : Type) [Field F] : topologicalKrullDim (P1 F).left = 1 := by
  have hring : ringKrullDim (Polynomial F) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm.toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp
  have hchart_dim : ∀ i : Fin 2,
      topologicalKrullDim (Proj.basicOpen (P1Graded F) (MvPolynomial.X i)) = 1 := by
    intro i
    obtain ⟨e, _, _⟩ := p1_away_X_equiv_aux F i
    let h := (Proj.basicOpenIsoSpec (P1Graded F) (MvPolynomial.X i)
      (p1_X_mem_one F i) Nat.one_pos ≪≫ Scheme.Spec.mapIso e.symm.toCommRingCatIso.op).hom.homeomorph
    rw [IsHomeomorph.topologicalKrullDim_eq h h.isHomeomorph]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Polynomial F)).trans hring
  have hsup : ⨆ i : Fin 2, Proj.basicOpen (P1Graded F) (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (P1Graded F) (fun i : Fin 2 => (MvPolynomial.X i : P1Ring F))
      (p1_irrelevant_le_span F)
  apply le_antisymm
  · refine topologicalKrullDim_le_of_open_cover
      (fun i : Fin 2 => Proj.basicOpen (P1Graded F) (MvPolynomial.X i)) ?_ (fun i => (hchart_dim i).le)
    intro x
    have hx : x ∈ ⨆ i : Fin 2, Proj.basicOpen (P1Graded F) (MvPolynomial.X i) := by
      rw [hsup]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hx
  · rw [← hchart_dim 0]
    let U0 := Proj.basicOpen (P1Graded F) (MvPolynomial.X 0)
    refine iSup_le fun ser => ?_
    let lift (k : Fin (ser.length + 1)) : TopologicalSpace.IrreducibleCloseds (P1 F).left :=
      ⟨closure (Subtype.val '' (ser.toFun k : Set U0)),
        ((ser.toFun k).isIrreducible.image Subtype.val continuous_subtype_val.continuousOn).closure,
        isClosed_closure⟩
    have hpre : ∀ k, Subtype.val ⁻¹' (lift k : Set (P1 F).left) = (ser.toFun k : Set U0) := by
      intro k
      have := IsClosed.closure_eq (ser.toFun k).isClosed
      have h1 : Subtype.val ⁻¹' closure (Subtype.val '' (ser.toFun k : Set U0)) =
          closure (ser.toFun k : Set U0) :=
        (U0.isOpen.isOpenEmbedding_subtypeVal.isInducing.closure_eq_preimage_closure_image
          (ser.toFun k : Set U0)).symm
      exact h1.trans this
    have hstep : ∀ k : Fin ser.length, lift k.castSucc < lift k.succ := by
      intro k
      have hlt : ser.toFun k.castSucc < ser.toFun k.succ := ser.step k
      have hle : lift k.castSucc ≤ lift k.succ :=
        closure_mono (Set.image_mono hlt.le)
      refine lt_of_le_of_ne hle fun heq => hlt.ne ?_
      apply TopologicalSpace.IrreducibleCloseds.ext
      rw [← hpre k.castSucc, ← hpre k.succ, heq]
    let serX : LTSeries (TopologicalSpace.IrreducibleCloseds (P1 F).left) :=
      { length := ser.length
        toFun := lift
        step := hstep }
    exact le_iSup_of_le serX le_rfl

end ProjectiveLine

section SegreQuadric

abbrev SegreAmb (F : Type) [Field F] := MvPolynomial (Fin 2 ⊕ Fin 2) F

private def degL (m : (Fin 2 ⊕ Fin 2) →₀ ℕ) : ℕ := m (.inl 0) + m (.inl 1)
private def degR (m : (Fin 2 ⊕ Fin 2) →₀ ℕ) : ℕ := m (.inr 0) + m (.inr 1)

private lemma degL_add (m n : (Fin 2 ⊕ Fin 2) →₀ ℕ) : degL (m + n) = degL m + degL n := by
  simp [degL]; omega

private lemma degR_add (m n : (Fin 2 ⊕ Fin 2) →₀ ℕ) : degR (m + n) = degR m + degR n := by
  simp [degR]; omega

private lemma coeff_mul_mem_support {F : Type} [Field F] {p q : SegreAmb F} {m : (Fin 2 ⊕ Fin 2) →₀ ℕ}
    (hm : m ∈ (p * q).support) : ∃ a ∈ p.support, ∃ b ∈ q.support, a + b = m := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  by_contra h
  push Not at h
  apply hm
  refine Finset.sum_eq_zero fun x hx => ?_
  by_cases h1 : MvPolynomial.coeff x.1 p = 0
  · simp [h1]
  · by_cases h2 : MvPolynomial.coeff x.2 q = 0
    · simp [h2]
    · exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
        (h x.1 (MvPolynomial.mem_support_iff.mpr h1) x.2 (MvPolynomial.mem_support_iff.mpr h2))

private lemma support_add_subset {F : Type} [Field F] (p q : SegreAmb F) :
    (p + q).support ⊆ p.support ∪ q.support :=
  Finsupp.support_add

private def SegreSubalg (F : Type) [Field F] : Subalgebra F (SegreAmb F) where
  carrier := { p | ∀ m ∈ p.support, degL m = degR m }
  mul_mem' := fun {p q} hp hq m hm => by
    obtain ⟨a, ha, b, hb, rfl⟩ := coeff_mul_mem_support hm
    rw [degL_add, degR_add, hp a ha, hq b hb]
  one_mem' := fun m hm => by
    have : m = 0 := by
      classical
      change m ∈ (MvPolynomial.C (1 : F) : SegreAmb F).support at hm
      rw [MvPolynomial.support_C] at hm
      simp at hm
      exact hm
    subst this; simp [degL, degR]
  add_mem' := fun {p q} hp hq m hm => by
    rcases Finset.mem_union.mp (support_add_subset p q hm) with h | h
    · exact hp m h
    · exact hq m h
  zero_mem' := fun m hm => by simp at hm
  algebraMap_mem' := fun a m hm => by
    have : m = 0 := by
      classical
      change m ∈ (MvPolynomial.C a : SegreAmb F).support at hm
      rw [MvPolynomial.support_C] at hm
      split_ifs at hm <;> simp_all
    subst this; simp [degL, degR]

private def segreComp (F : Type) [Field F] (d : ℕ) (p : SegreAmb F) : SegreAmb F :=
  ∑ m ∈ p.support.filter (fun m => degL m = d ∧ degR m = d),
    MvPolynomial.monomial m (MvPolynomial.coeff m p)

private lemma segreComp_coeff (F : Type) [Field F] (d : ℕ) (p : SegreAmb F)
    (m : (Fin 2 ⊕ Fin 2) →₀ ℕ) :
    MvPolynomial.coeff m (segreComp F d p) =
      if degL m = d ∧ degR m = d then MvPolynomial.coeff m p else 0 := by
  classical
  dsimp [segreComp]
  rw [MvPolynomial.coeff_sum]
  by_cases h : degL m = d ∧ degR m = d
  · rw [if_pos h]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [MvPolynomial.coeff_monomial, hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hm, h⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ m := fun heq => hm (heq ▸ (Finset.mem_filter.mp hb).1)
      simp [MvPolynomial.coeff_monomial, hne]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ m := fun heq => h (heq ▸ (Finset.mem_filter.mp hb).2)
    simp [MvPolynomial.coeff_monomial, hne]

private def SegreGraded (F : Type) [Field F] (d : ℕ) : Submodule F (SegreSubalg F) where
  carrier := { p | ∀ m ∈ p.1.support, degL m = d ∧ degR m = d }
  add_mem' := fun {p q} hp hq m hm => by
    rcases Finset.mem_union.mp (support_add_subset p.1 q.1 hm) with h | h
    · exact hp m h
    · exact hq m h
  zero_mem' := fun m hm => by simp at hm
  smul_mem' := fun c p hp m hm => by
    have : m ∈ p.1.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0
      apply hm
      change MvPolynomial.coeff m (c • p.1) = 0
      simp [h0]
    exact hp m this

private def segreCompSub (F : Type) [Field F] (d : ℕ) (p : SegreSubalg F) : SegreSubalg F :=
  ⟨segreComp F d p.1, fun m hm => by
    rw [MvPolynomial.mem_support_iff, segreComp_coeff] at hm
    split_ifs at hm with h
    · exact h.1.trans h.2.symm
    · exact absurd rfl hm⟩

private lemma segreComp_mem (F : Type) [Field F] (d : ℕ) (p : SegreSubalg F) :
    segreCompSub F d p ∈ SegreGraded F d := by
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  change MvPolynomial.coeff m (segreComp F d p.1) ≠ 0 at hm
  rw [segreComp_coeff] at hm
  split_ifs at hm with h
  · exact h
  · exact absurd rfl hm

private lemma segreComp_sum (F : Type) [Field F] (p : SegreSubalg F) :
    ∀ s : Finset ℕ, (∀ m ∈ p.1.support, degL m ∈ s) →
      ∑ d ∈ s, segreComp F d p.1 = p.1 := by
  intro s hs
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.1.support
  · rw [Finset.sum_eq_single (degL m)]
    · rw [segreComp_coeff, if_pos ⟨rfl, (p.2 m hm).symm⟩]
    · intro d _ hd
      rw [segreComp_coeff, if_neg (fun h => hd h.1.symm)]
    · intro hnot; exact absurd (hs m hm) hnot
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [segreComp_coeff]
    split_ifs
    · exact MvPolynomial.notMem_support_iff.mp hm
    · rfl

private def segreDecompose (F : Type) [Field F] (p : SegreSubalg F) :
    DirectSum ℕ (fun d => SegreGraded F d) :=
  ∑ d ∈ p.1.support.image degL,
    DirectSum.of (fun d => SegreGraded F d) d ⟨segreCompSub F d p, segreComp_mem F d p⟩

private instance instSegreGradedAlgebra (F : Type) [Field F] : GradedAlgebra (SegreGraded F) where
  one_mem := fun m hm => by
    have h0 : m = 0 := by
      classical
      change m ∈ (MvPolynomial.C (1 : F) : SegreAmb F).support at hm
      rw [MvPolynomial.support_C] at hm
      simp at hm
      exact hm
    subst h0; simp [degL, degR]
  mul_mem := fun i j p q hp hq m hm => by
    obtain ⟨a, ha, b, hb, rfl⟩ := coeff_mul_mem_support hm
    rw [degL_add, degR_add, (hp a ha).1, (hq b hb).1, (hp a ha).2, (hq b hb).2]
    exact ⟨rfl, rfl⟩
  decompose' := segreDecompose F
  left_inv := fun p => by
    dsimp [segreDecompose]
    rw [map_sum]
    apply Subtype.ext
    change (SegreSubalg F).val _ = p.1
    rw [map_sum]
    have heq : ∀ d ∈ p.1.support.image degL,
        (SegreSubalg F).val (DirectSum.coeAddMonoidHom (SegreGraded F)
          (DirectSum.of (fun d => SegreGraded F d) d
            ⟨segreCompSub F d p, segreComp_mem F d p⟩)) = segreComp F d p.1 := by
      intro d _
      simp [DirectSum.coeAddMonoidHom_of, segreCompSub]
    refine (Finset.sum_congr rfl heq).trans
      (segreComp_sum F p _ (fun m hm => Finset.mem_image_of_mem degL hm))
  right_inv := fun x => by
    induction x using DirectSum.induction_on with
    | zero =>
      simp [segreDecompose]
    | of d p =>
      dsimp [segreDecompose]
      rw [DirectSum.coeAddMonoidHom_of]
      have hsub : ∀ e, segreComp F e p.1.1 = if e = d then p.1.1 else 0 := by
        intro e
        ext m
        rw [segreComp_coeff]
        by_cases he : e = d
        · subst he
          rw [if_pos rfl]
          by_cases hm : m ∈ p.1.1.support
          · rw [if_pos (p.2 m hm)]
          · split_ifs
            · rfl
            · exact (MvPolynomial.notMem_support_iff.mp hm).symm
        · rw [if_neg he, MvPolynomial.coeff_zero]
          split_ifs with h
          · by_contra hne
            exact he (h.1.symm.trans (p.2 m (MvPolynomial.mem_support_iff.mpr hne)).1)
          · rfl
      by_cases hp0 : p = 0
      · subst hp0; simp
      · have hne : p.1.1.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          apply hp0
          ext1; ext1
          exact MvPolynomial.support_eq_empty.mp hempty
        have himg : p.1.1.support.image degL = {d} := by
          ext e
          simp only [Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨m, hm, rfl⟩; exact (p.2 m hm).1
          · rintro rfl
            obtain ⟨m, hm⟩ := hne
            exact ⟨m, hm, (p.2 m hm).1⟩
        rw [himg, Finset.sum_singleton]
        congr 1
        ext1; ext1
        simpa [segreCompSub] using hsub d
    | add x y hx hy =>
      rw [map_add]
      have hadd : ∀ a b : SegreSubalg F,
          segreDecompose F (a + b) = segreDecompose F a + segreDecompose F b := by
        intro a b
        apply DirectSum.ext
        intro d
        simp only [segreDecompose, DirectSum.add_apply, DirectSum.sum_apply]
        have hcomp_add : segreComp F d (a.1 + b.1) = segreComp F d a.1 + segreComp F d b.1 := by
          ext m; simp [segreComp_coeff]; split_ifs <;> simp
        ext1; ext1
        have hsum_of : ∀ (s : Finset ℕ) (p : SegreSubalg F),
            (∀ m ∈ p.1.support, degL m ∈ s) →
            (∑ e ∈ s, DirectSum.of (fun e => SegreGraded F e) e
              ⟨segreCompSub F e p, segreComp_mem F e p⟩ d).1.1 = segreComp F d p.1 := by
          intro s p hs
          by_cases hd : d ∈ s
          · rw [Finset.sum_eq_single d]
            · simp [DirectSum.of_eq_same, segreCompSub]
            · intro e _ he; simp [DirectSum.of_eq_of_ne e d _ he.symm]
            · intro hn; exact absurd hd hn
          · rw [Finset.sum_eq_zero]
            · ext m
              change 0 = MvPolynomial.coeff m (segreComp F d p.1)
              rw [segreComp_coeff]
              split_ifs with h
              · by_contra hne
                exact hd (h.1 ▸ hs m (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))
              · rfl
            · intro e he
              have hne : d ≠ e := fun heq => hd (heq ▸ he)
              simp [DirectSum.of_eq_of_ne e d _ hne]
        exact (hsum_of _ (a + b) (fun m hm => Finset.mem_image_of_mem degL hm)).trans
          (hcomp_add.trans (congrArg₂ (· + ·)
            (hsum_of _ a (fun m hm => Finset.mem_image_of_mem degL hm)).symm
            (hsum_of _ b (fun m hm => Finset.mem_image_of_mem degL hm)).symm))
      rw [hadd, hx, hy]

private def segreGen (F : Type) [Field F] (ij : Fin 2 × Fin 2) : SegreSubalg F :=
  ⟨MvPolynomial.X (Sum.inl ij.1) * MvPolynomial.X (Sum.inr ij.2), fun m hm => by
    obtain ⟨a, ha, b, hb, rfl⟩ := coeff_mul_mem_support hm
    have ha' : a = Finsupp.single (Sum.inl ij.1) 1 :=
      Finset.mem_singleton.mp (MvPolynomial.support_X (R := F) (n := Sum.inl ij.1) ▸ ha)
    have hb' : b = Finsupp.single (Sum.inr ij.2) 1 :=
      Finset.mem_singleton.mp (MvPolynomial.support_X (R := F) (n := Sum.inr ij.2) ▸ hb)
    subst ha' hb'
    rcases ij with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [degL, degR]⟩

private lemma segreGen_mem_one (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    segreGen F ij ∈ SegreGraded F 1 := fun m hm => by
  obtain ⟨a, ha, b, hb, rfl⟩ := coeff_mul_mem_support hm
  have ha' : a = Finsupp.single (Sum.inl ij.1) 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_X (R := F) (n := Sum.inl ij.1) ▸ ha)
  have hb' : b = Finsupp.single (Sum.inr ij.2) 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_X (R := F) (n := Sum.inr ij.2) ▸ hb)
  subst ha' hb'
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [degL, degR]

private def segreDelta (F : Type) [Field F] : SegreSubalg F :=
  segreGen F (0, 1) - segreGen F (1, 0)

private lemma segreDelta_mem_one (F : Type) [Field F] :
    segreDelta F ∈ SegreGraded F 1 :=
  Submodule.sub_mem _ (segreGen_mem_one F (0, 1)) (segreGen_mem_one F (1, 0))

private def segreDegZeroEquiv (F : Type) [Field F] : F ≃+* SegreGraded F 0 where
  toFun a := ⟨algebraMap F (SegreSubalg F) a, fun m hm => by
    have h0 : m = 0 := by
      classical
      change m ∈ (MvPolynomial.C a : SegreAmb F).support at hm
      rw [MvPolynomial.support_C] at hm
      split_ifs at hm <;> simp_all
    subst h0; simp [degL, degR]⟩
  invFun p := MvPolynomial.constantCoeff p.1.1
  left_inv a := MvPolynomial.constantCoeff_C (Fin 2 ⊕ Fin 2) a
  right_inv p := by
    ext1; ext1
    rw [show (algebraMap F (SegreSubalg F) (MvPolynomial.constantCoeff p.1.1)).1 =
        MvPolynomial.C (MvPolynomial.constantCoeff p.1.1) from rfl]
    apply MvPolynomial.ext
    intro m
    by_cases hm : m = 0
    · subst hm; simp [MvPolynomial.constantCoeff_eq]
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      by_contra hne
      have ⟨hL, hR⟩ := p.2 m (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
      apply hm
      ext k
      cases k with
      | inl i => fin_cases i <;> simp [degL] at hL ⊢ <;> omega
      | inr j => fin_cases j <;> simp [degR] at hR ⊢ <;> omega
  map_mul' a b := by ext1; ext1; simp [map_mul]
  map_add' a b := by ext1; ext1; simp [map_add]

private lemma segre_monomial_in_span_and_adjoin (F : Type) [Field F] :
    ∀ (d : ℕ) (m : (Fin 2 ⊕ Fin 2) →₀ ℕ) (hL : degL m = d) (hR : degR m = d),
      (⟨MvPolynomial.monomial m (1 : F), fun k hk => by
        have hk' : k = m := by
          simpa using MvPolynomial.support_monomial_subset (s := m) (a := (1 : F)) hk
        subst hk'; exact hL.trans hR.symm⟩ : SegreSubalg F) ∈
          Algebra.adjoin F (Set.range (segreGen F)) ∧
      (0 < d → (⟨MvPolynomial.monomial m (1 : F), fun k hk => by
        have hk' : k = m := by
          simpa using MvPolynomial.support_monomial_subset (s := m) (a := (1 : F)) hk
        subst hk'; exact hL.trans hR.symm⟩ : SegreSubalg F) ∈
          Ideal.span (Set.range (segreGen F))) := by
  intro d
  induction d with
  | zero =>
    intro m hL hR
    have hm0 : m = 0 := by
      ext k
      cases k with
      | inl i => fin_cases i <;> simp [degL] at hL ⊢ <;> omega
      | inr j => fin_cases j <;> simp [degR] at hR ⊢ <;> omega
    subst hm0
    refine ⟨?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
    have : (⟨MvPolynomial.monomial 0 (1 : F), fun k hk => by
        have hk' : k = 0 := by
          simpa using MvPolynomial.support_monomial_subset (s := 0) (a := (1 : F)) hk
        subst hk'; simp [degL, degR]⟩ : SegreSubalg F) = 1 := by
      ext1; simp
    rw [this]
    exact Subalgebra.one_mem _
  | succ d ih =>
    intro m hL hR
    have hi : ∃ i : Fin 2, 0 < m (.inl i) := by
      by_contra h; push Not at h
      have h0 := h 0; have h1 := h 1; simp [degL] at hL; omega
    have hj : ∃ j : Fin 2, 0 < m (.inr j) := by
      by_contra h; push Not at h
      have h0 := h 0; have h1 := h 1; simp [degR] at hR; omega
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    let m' : (Fin 2 ⊕ Fin 2) →₀ ℕ :=
      m - Finsupp.single (.inl i) 1 - Finsupp.single (.inr j) 1
    have hL' : degL m' = d := by
      fin_cases i <;> simp [m', degL] at hL hi ⊢ <;> omega
    have hR' : degR m' = d := by
      fin_cases j <;> simp [m', degR] at hR hj ⊢ <;> omega
    have hfac : (⟨MvPolynomial.monomial m (1 : F), fun k hk => by
        have hk' : k = m := by
          simpa using MvPolynomial.support_monomial_subset (s := m) (a := (1 : F)) hk
        subst hk'; exact hL.trans hR.symm⟩ : SegreSubalg F) =
        segreGen F (i, j) * ⟨MvPolynomial.monomial m' (1 : F), fun k hk => by
          have hk' : k = m' := by
            simpa using MvPolynomial.support_monomial_subset (s := m') (a := (1 : F)) hk
          subst hk'; exact hL'.trans hR'.symm⟩ := by
      ext1
      change MvPolynomial.monomial m (1 : F) =
        (MvPolynomial.X (.inl i) * MvPolynomial.X (.inr j)) * MvPolynomial.monomial m' (1 : F)
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      simp only [one_mul]
      refine congrArg (fun s => MvPolynomial.monomial s (1 : F)) ?_
      apply Finsupp.ext
      intro k
      cases k with
      | inl i' =>
        by_cases h : i' = i
        · subst h; simp [m']; omega
        · simp [m', h]
      | inr j' =>
        by_cases h : j' = j
        · subst h; simp [m']; omega
        · simp [m', h]
    have hsub := (ih m' hL' hR').1
    rw [hfac]
    exact ⟨Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨(i, j), rfl⟩) hsub,
      fun _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(i, j), rfl⟩)⟩

private lemma segre_irrelevant_le_span (F : Type) [Field F] :
    (HomogeneousIdeal.irrelevant (SegreGraded F)).toIdeal ≤
      Ideal.span (Set.range (segreGen F)) := by
  classical
  intro p hp
  rw [← DirectSum.sum_support_decompose (SegreGraded F) p]
  refine Ideal.sum_mem _ fun d _ => ?_
  by_cases hd : d = 0
  · subst hd
    change p ∈ HomogeneousIdeal.irrelevant (SegreGraded F) at hp
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hp
    simp [hp]
  · let q := DirectSum.decompose (SegreGraded F) p d
    have hval : q.1 = ∑ m ∈ q.1.1.support.attach,
        (algebraMap F (SegreSubalg F) (MvPolynomial.coeff m.1 q.1.1)) *
          ⟨MvPolynomial.monomial m.1 (1 : F), fun k hk => by
            have hk' : k = m.1 := by
              simpa using MvPolynomial.support_monomial_subset (s := m.1) (a := (1 : F)) hk
            subst hk'
            exact (q.2 m.1 m.2).1.trans (q.2 m.1 m.2).2.symm⟩ := by
      ext1
      change q.1.1 = (SegreSubalg F).val _
      rw [map_sum]
      trans ∑ m ∈ q.1.1.support.attach, MvPolynomial.monomial m.1 (MvPolynomial.coeff m.1 q.1.1)
      · rw [Finset.sum_attach q.1.1.support
          (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m q.1.1))]
        exact MvPolynomial.as_sum q.1.1
      · refine Finset.sum_congr rfl fun m _ => ?_
        change MvPolynomial.monomial m.1 (MvPolynomial.coeff m.1 q.1.1) =
          MvPolynomial.C (MvPolynomial.coeff m.1 q.1.1) * MvPolynomial.monomial m.1 (1 : F)
        rw [MvPolynomial.C_mul_monomial, mul_one]
    change q.1 ∈ _
    rw [hval]
    refine Ideal.sum_mem _ fun m _ => ?_
    have ⟨hL, hR⟩ := q.2 m.1 m.2
    exact Ideal.mul_mem_left _ _ ((segre_monomial_in_span_and_adjoin F d m.1 hL hR).2 (Nat.pos_of_ne_zero hd))

private lemma segre_finiteType (F : Type) [Field F] :
    Algebra.FiniteType (SegreGraded F 0) (SegreSubalg F) := by
  classical
  refine ⟨⟨Finset.univ.image (segreGen F), ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  rw [← DirectSum.sum_support_decompose (SegreGraded F) p]
  refine Subalgebra.sum_mem _ fun d _ => ?_
  let q := DirectSum.decompose (SegreGraded F) p d
  have hval : q.1 = ∑ m ∈ q.1.1.support.attach,
      algebraMap (SegreGraded F 0) (SegreSubalg F)
        (segreDegZeroEquiv F (MvPolynomial.coeff m.1 q.1.1)) *
        ⟨MvPolynomial.monomial m.1 (1 : F), fun k hk => by
          have hk' : k = m.1 := by
            simpa using MvPolynomial.support_monomial_subset (s := m.1) (a := (1 : F)) hk
          subst hk'
          exact (q.2 m.1 m.2).1.trans (q.2 m.1 m.2).2.symm⟩ := by
    ext1
    change q.1.1 = (SegreSubalg F).val _
    rw [map_sum]
    trans ∑ m ∈ q.1.1.support.attach, MvPolynomial.monomial m.1 (MvPolynomial.coeff m.1 q.1.1)
    · rw [Finset.sum_attach q.1.1.support
        (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m q.1.1))]
      exact MvPolynomial.as_sum q.1.1
    · refine Finset.sum_congr rfl fun m _ => ?_
      change MvPolynomial.monomial m.1 (MvPolynomial.coeff m.1 q.1.1) =
        MvPolynomial.C (MvPolynomial.coeff m.1 q.1.1) * MvPolynomial.monomial m.1 (1 : F)
      rw [MvPolynomial.C_mul_monomial, mul_one]
  change q.1 ∈ _
  rw [hval]
  refine Subalgebra.sum_mem _ fun m _ => ?_
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  have ⟨hL, hR⟩ := q.2 m.1 m.2
  have hmem := (segre_monomial_in_span_and_adjoin F d m.1 hL hR).1
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨ij, rfl⟩
    exact Algebra.subset_adjoin (by simp)
  · intro c
    change algebraMap (SegreGraded F 0) (SegreSubalg F) (segreDegZeroEquiv F c) ∈ _
    exact Subalgebra.algebraMap_mem _ _
  · intro _ _ _ _ h1 h2; exact Subalgebra.add_mem _ h1 h2
  · intro _ _ _ _ h1 h2; exact Subalgebra.mul_mem _ h1 h2

private abbrev SegreQ (F : Type) [Field F] : Scheme.{0} :=
  Proj (SegreGraded F)

private def segreToSpec (F : Type) [Field F] : SegreQ F ⟶ Spec (CommRingCat.of F) :=
  Proj.toSpecZero (SegreGraded F) ≫ Spec.map (CommRingCat.ofHom (segreDegZeroEquiv F).toRingHom)

private lemma segre_isProper (F : Type) [Field F] : IsProper (segreToSpec F) := by
  dsimp [segreToSpec]
  have : Algebra.FiniteType (SegreGraded F 0) (SegreSubalg F) := segre_finiteType F
  let e0 : CommRingCat.of F ⟶ CommRingCat.of (SegreGraded F 0) :=
    CommRingCat.ofHom (segreDegZeroEquiv F).toRingHom
  have : IsIso e0 := (ConcreteCategory.isIso_iff_bijective e0).mpr (segreDegZeroEquiv F).bijective
  have : IsIso (Spec.map e0) := inferInstance
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)
    (Proj.toSpecZero (SegreGraded F)) (Spec.map e0)).mpr inferInstance

private lemma segreGen_ne_zero (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    segreGen F ij ≠ 0 := by
  intro h
  have h0 : (MvPolynomial.X (.inl ij.1) * MvPolynomial.X (.inr ij.2) : SegreAmb F) = 0 :=
    congrArg Subtype.val h
  exact mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _) h0

private def segreEvalChart (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    SegreAmb F →+* MvPolynomial (Fin 2) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun k =>
    match k with
    | .inl i => if i = ij.1 then 1 else MvPolynomial.X 0
    | .inr j => if j = ij.2 then 1 else MvPolynomial.X 1)

private def segreChartGSub (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    SegreSubalg F →+* MvPolynomial (Fin 2) F :=
  (segreEvalChart F ij).comp (SegreSubalg F).val.toRingHom

private lemma segreChartGenOne (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    segreChartGSub F ij (segreGen F ij) = 1 := by
  simp [segreChartGSub, segreEvalChart, segreGen]

private lemma segreChartUnit (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    ∀ s : Submonoid.powers (segreGen F ij), IsUnit (segreChartGSub F ij s) := by
  rintro ⟨_, n, rfl⟩
  simp [segreChartGenOne]

private def segreChartToFun (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij) →+*
      MvPolynomial (Fin 2) F :=
  (IsLocalization.lift (segreChartUnit F ij)).comp
    (algebraMap (HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij))
      (Localization.Away (segreGen F ij)))

set_option maxHeartbeats 800000 in
private def segreChartEquiv (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij) ≃+* MvPolynomial (Fin 2) F := by
  let g_sub := segreChartGSub F ij
  have hg_gen := segreChartGenOne F ij
  have hg_unit := segreChartUnit F ij
  let toFun := segreChartToFun F ij
  let s_el : HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij) :=
    HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F ij) 1
      (segreGen F (otherFin2 ij.1, ij.2)) (by simpa using segreGen_mem_one F _)
  let t_el : HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij) :=
    HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F ij) 1
      (segreGen F (ij.1, otherFin2 ij.2)) (by simpa using segreGen_mem_one F _)
  let c_hom : F →+* HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij) :=
    (HomogeneousLocalization.fromZeroRingHom (SegreGraded F) _).comp (segreDegZeroEquiv F).toRingHom
  let invFun : MvPolynomial (Fin 2) F →+*
      HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij) :=
    MvPolynomial.eval₂Hom c_hom (fun k : Fin 2 => if k = 0 then s_el else t_el)
  have hto_c : ∀ a : F, toFun (c_hom a) = MvPolynomial.C a := by
    intro a
    change IsLocalization.lift hg_unit (HomogeneousLocalization.val (c_hom a)) = MvPolynomial.C a
    change IsLocalization.lift hg_unit
      (Localization.mk (algebraMap F (SegreSubalg F) a) 1) = MvPolynomial.C a
    rw [Localization.mk_one_eq_algebraMap (M := Submonoid.powers (segreGen F ij)),
      IsLocalization.lift_eq]
    simp [segreChartGSub, segreEvalChart]
  have hto_s : toFun s_el = MvPolynomial.X 0 := by
    change IsLocalization.lift hg_unit (HomogeneousLocalization.val s_el) = MvPolynomial.X 0
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    simp [segreChartGSub, segreEvalChart, segreGen, otherFin2_ne]
  have hto_t : toFun t_el = MvPolynomial.X 1 := by
    change IsLocalization.lift hg_unit (HomogeneousLocalization.val t_el) = MvPolynomial.X 1
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    simp [segreChartGSub, segreEvalChart, segreGen, otherFin2_ne]
  have hright : ∀ q, toFun (invFun q) = q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have : invFun (MvPolynomial.C a) = c_hom a := MvPolynomial.eval₂Hom_C _ _ a
      rw [this, hto_c]
    | add p1 p2 h1 h2 => rw [map_add, map_add, h1, h2]
    | mul_X p k hp =>
      rw [map_mul, map_mul, hp]
      refine congrArg (p * ·) ?_
      have : invFun (MvPolynomial.X k) = if k = 0 then s_el else t_el :=
        MvPolynomial.eval₂Hom_X' _ _ k
      rw [this]
      fin_cases k
      · exact hto_s
      · exact hto_t
  have hleft : ∀ x, invFun (toFun x) = x := by
    intro x
    obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨n, hn⟩⟩, rfl⟩ :=
      HomogeneousLocalization.mk_surjective x
    have hn' : (segreGen F ij) ^ n = den := hn
    have hnd : n = d := by
      have h1 : (segreGen F ij) ^ n ∈ SegreGraded F n := by
        simpa using SetLike.pow_mem_graded n (segreGen_mem_one F ij)
      have hne : (segreGen F ij) ^ n ≠ 0 := pow_ne_zero n (segreGen_ne_zero F ij)
      exact (DirectSum.degree_eq_of_mem_mem (SegreGraded F) (hn' ▸ hden) h1 hne).symm
    subst hnd
    have hden_mem : den ∈ Submonoid.powers (segreGen F ij) := ⟨n, hn⟩
    have hval_to : toFun (HomogeneousLocalization.mk ⟨n, ⟨num, hnum⟩, ⟨den, hden⟩,
        hden_mem⟩) = g_sub num := by
      change IsLocalization.lift hg_unit (HomogeneousLocalization.val
        (HomogeneousLocalization.mk ⟨n, ⟨num, hnum⟩, ⟨den, hden⟩, hden_mem⟩)) = g_sub num
      rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
      simp [← hn', hg_gen]; rfl
    apply HomogeneousLocalization.val_injective
    rw [hval_to, HomogeneousLocalization.val_mk]
    have hnum_eq : g_sub num = ∑ m ∈ num.1.support,
        MvPolynomial.C (MvPolynomial.coeff m num.1) *
          MvPolynomial.X 0 ^ (m (.inl (otherFin2 ij.1))) *
          MvPolynomial.X 1 ^ (m (.inr (otherFin2 ij.2))) := by
      dsimp [g_sub, segreChartGSub]
      conv_lhs => rw [MvPolynomial.as_sum num.1, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [segreEvalChart, MvPolynomial.eval₂Hom_monomial,
        Finsupp.prod_fintype _ _ (by intro; simp)]
      have hprod : ∏ k : Fin 2 ⊕ Fin 2,
          (match k with
          | .inl i => if i = ij.1 then (1 : MvPolynomial (Fin 2) F) else MvPolynomial.X 0
          | .inr j => if j = ij.2 then 1 else MvPolynomial.X 1) ^ m k =
          MvPolynomial.X 0 ^ (m (.inl (otherFin2 ij.1))) *
          MvPolynomial.X 1 ^ (m (.inr (otherFin2 ij.2))) := by
        rw [Fintype.prod_sum_type]
        rcases ij with ⟨i0, j0⟩
        congr 1
        · fin_cases i0 <;> simp [Fin.prod_univ_two, otherFin2]
        · fin_cases j0 <;> simp [Fin.prod_univ_two, otherFin2]
      rw [hprod]; ring
    rw [hnum_eq, map_sum, ← HomogeneousLocalization.algebraMap_apply, map_sum]
    simp only [HomogeneousLocalization.algebraMap_apply]
    have hpow_gen : ∀ k : ℕ, (segreGen F ij) ^ k ∈ Submonoid.powers (segreGen F ij) :=
      fun k => ⟨k, rfl⟩
    have hsum_eq :
        ∑ m ∈ num.1.support,
          (invFun (MvPolynomial.C (MvPolynomial.coeff m num.1) *
            MvPolynomial.X 0 ^ m (.inl (otherFin2 ij.1)) *
            MvPolynomial.X 1 ^ m (.inr (otherFin2 ij.2)))).val =
        ∑ m ∈ num.1.support,
          Localization.mk
            (⟨MvPolynomial.monomial m (MvPolynomial.coeff m num.1), fun k hk => by
              have hk' : k = m := by
                simpa using MvPolynomial.support_monomial_subset (s := m) hk
              subst hk'
              refine num.2 k (MvPolynomial.mem_support_iff.mpr ?_)
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, if_pos rfl] at hk
              exact hk⟩ : SegreSubalg F)
            ⟨(segreGen F ij) ^ n, hpow_gen n⟩ := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have ⟨hL, hR⟩ := hnum m hm
      have hmL : m (.inl ij.1) + m (.inl (otherFin2 ij.1)) = n := by
        rcases ij with ⟨i0, _⟩; fin_cases i0 <;> simp [degL, otherFin2] at hL ⊢ <;> omega
      have hmR : m (.inr ij.2) + m (.inr (otherFin2 ij.2)) = n := by
        rcases ij with ⟨_, j0⟩; fin_cases j0 <;> simp [degR, otherFin2] at hR ⊢ <;> omega
      simp only [invFun, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        ↓reduceIte, if_neg (by decide : (1 : Fin 2) ≠ 0),
        HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
      dsimp only [s_el, t_el]
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        show (c_hom (MvPolynomial.coeff m num.1)).val =
          Localization.mk (algebraMap F (SegreSubalg F) (MvPolynomial.coeff m num.1))
            (1 : Submonoid.powers (segreGen F ij)) from rfl]
      change Localization.mk (algebraMap F (SegreSubalg F) (MvPolynomial.coeff m num.1))
            (1 : Submonoid.powers (segreGen F ij)) *
          Localization.mk (segreGen F (otherFin2 ij.1, ij.2))
            ⟨(segreGen F ij) ^ 1, hpow_gen 1⟩ ^
            m (.inl (otherFin2 ij.1)) *
          Localization.mk (segreGen F (ij.1, otherFin2 ij.2))
            ⟨(segreGen F ij) ^ 1, hpow_gen 1⟩ ^
            m (.inr (otherFin2 ij.2)) = _
      rw [Localization.mk_pow, Localization.mk_pow, Localization.mk_mul, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      ext1
      simp only [OneMemClass.coe_one, one_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
        pow_one, Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq, segreGen]
      have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m num.1) =
          MvPolynomial.C (MvPolynomial.coeff m num.1) *
            MvPolynomial.X (.inl ij.1) ^ m (.inl ij.1) *
            MvPolynomial.X (.inl (otherFin2 ij.1)) ^ m (.inl (otherFin2 ij.1)) *
            MvPolynomial.X (.inr ij.2) ^ m (.inr ij.2) *
            MvPolynomial.X (.inr (otherFin2 ij.2)) ^ m (.inr (otherFin2 ij.2)) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro; simp),
          Fintype.prod_sum_type]
        rcases ij with ⟨i0, j0⟩
        fin_cases i0 <;> fin_cases j0 <;> simp [Fin.prod_univ_two, otherFin2] <;> ring
      rw [hmon, mul_pow, mul_pow, mul_pow,
        show (MvPolynomial.X (.inl ij.1) : SegreAmb F) ^ n =
          MvPolynomial.X (.inl ij.1) ^ m (.inl ij.1) *
          MvPolynomial.X (.inl ij.1) ^ m (.inl (otherFin2 ij.1)) by rw [← pow_add, hmL],
        show (MvPolynomial.X (.inr ij.2) : SegreAmb F) ^ n =
          MvPolynomial.X (.inr ij.2) ^ m (.inr ij.2) *
          MvPolynomial.X (.inr ij.2) ^ m (.inr (otherFin2 ij.2)) by rw [← pow_add, hmR]]
      have hcm : ∀ x y : Submonoid.powers (segreGen F ij),
          ((x * y : Submonoid.powers (segreGen F ij)) : SegreSubalg F).1 = x.1.1 * y.1.1 :=
        fun _ _ => rfl
      have hco : ((1 : Submonoid.powers (segreGen F ij)) : SegreSubalg F).1 = 1 := rfl
      have hcp : ∀ (x : Submonoid.powers (segreGen F ij)) (k : ℕ),
          ((x ^ k : Submonoid.powers (segreGen F ij)) : SegreSubalg F).1 = x.1.1 ^ k :=
        fun x k => by induction k with | zero => rfl | succ k ih => rw [pow_succ, hcm, ih, pow_succ]
      erw [hcm, hcm, hco, hcp, hcp]
      rw [mul_pow, mul_pow]
      ring
    rw [hsum_eq]
    have hfold : ∀ (s : Finset ((Fin 2 ⊕ Fin 2) →₀ ℕ))
        (f : ((Fin 2 ⊕ Fin 2) →₀ ℕ) → SegreSubalg F)
        (d' : Submonoid.powers (segreGen F ij)),
        ∑ m ∈ s, Localization.mk (f m) d' = Localization.mk (∑ m ∈ s, f m) d' := by
      intro s f d'
      induction s using Finset.cons_induction with
      | empty => simp [Localization.mk_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Localization.add_mk_self]
    rw [hfold]
    congr 1
    · exact Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (MvPolynomial.as_sum num.1).symm)
    · exact Subtype.ext hn
  exact RingEquiv.ofRingHom toFun invFun (RingHom.ext hright) (RingHom.ext hleft)

private lemma segreChartEquiv_fromZero (F : Type) [Field F] (ij : Fin 2 × Fin 2) (a : F) :
    segreChartEquiv F ij
      (HomogeneousLocalization.fromZeroRingHom (SegreGraded F)
        (Submonoid.powers (segreGen F ij)) (segreDegZeroEquiv F a)) = MvPolynomial.C a := by
  change IsLocalization.lift (segreChartUnit F ij)
    (Localization.mk (algebraMap F (SegreSubalg F) a) 1) = MvPolynomial.C a
  rw [Localization.mk_one_eq_algebraMap (M := Submonoid.powers (segreGen F ij)),
    IsLocalization.lift_eq]
  simp [segreChartGSub, segreEvalChart]

private lemma segreChartEquiv_away_mk (F : Type) [Field F] (ij : Fin 2 × Fin 2)
    (a : SegreSubalg F) (ha : a ∈ SegreGraded F 1) :
    segreChartEquiv F ij
      (HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F ij) 1 a
        (by simpa using ha)) = segreEvalChart F ij a.1 := by
  change IsLocalization.lift (segreChartUnit F ij)
    (HomogeneousLocalization.val
      (HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F ij) 1 a
        (by simpa using ha))) = segreEvalChart F ij a.1
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [segreChartGSub, segreEvalChart, segreGen]

private lemma segreChartEquiv_symm_C (F : Type) [Field F] (ij : Fin 2 × Fin 2) (a : F) :
    (segreChartEquiv F ij).symm (MvPolynomial.C a) =
      HomogeneousLocalization.fromZeroRingHom (SegreGraded F)
        (Submonoid.powers (segreGen F ij)) (segreDegZeroEquiv F a) := by
  apply (segreChartEquiv F ij).injective
  rw [RingEquiv.apply_symm_apply, segreChartEquiv_fromZero]

private lemma segreChartEquiv_symm_X0 (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    (segreChartEquiv F ij).symm (MvPolynomial.X 0) =
      HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F ij) 1
        (segreGen F (otherFin2 ij.1, ij.2))
        (by rw [one_nsmul]; exact segreGen_mem_one F (otherFin2 ij.1, ij.2)) := by
  apply (segreChartEquiv F ij).injective
  rw [RingEquiv.apply_symm_apply,
    segreChartEquiv_away_mk F ij _ (segreGen_mem_one F (otherFin2 ij.1, ij.2))]
  simp [segreEvalChart, segreGen, otherFin2_ne]

private lemma segreChartEquiv_symm_X1 (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    (segreChartEquiv F ij).symm (MvPolynomial.X 1) =
      HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F ij) 1
        (segreGen F (ij.1, otherFin2 ij.2))
        (by rw [one_nsmul]; exact segreGen_mem_one F (ij.1, otherFin2 ij.2)) := by
  apply (segreChartEquiv F ij).injective
  rw [RingEquiv.apply_symm_apply,
    segreChartEquiv_away_mk F ij _ (segreGen_mem_one F (ij.1, otherFin2 ij.2))]
  simp [segreEvalChart, segreGen, otherFin2_ne]

private def segreChartIso (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    CommRingCat.of (HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij)) ≅
      CommRingCat.of (MvPolynomial (Fin 2) F) where
  hom := CommRingCat.ofHom
    { toFun := segreChartEquiv F ij
      map_one' := map_one (segreChartEquiv F ij)
      map_mul' := map_mul (segreChartEquiv F ij)
      map_zero' := map_zero (segreChartEquiv F ij)
      map_add' := map_add (segreChartEquiv F ij) }
  inv := CommRingCat.ofHom
    { toFun := (segreChartEquiv F ij).symm
      map_one' := map_one (segreChartEquiv F ij).symm
      map_mul' := map_mul (segreChartEquiv F ij).symm
      map_zero' := map_zero (segreChartEquiv F ij).symm
      map_add' := map_add (segreChartEquiv F ij).symm }
  hom_inv_id := CommRingCat.hom_ext (RingHom.ext (segreChartEquiv F ij).symm_apply_apply)
  inv_hom_id := CommRingCat.hom_ext (RingHom.ext (segreChartEquiv F ij).apply_symm_apply)

private abbrev segreOpenCover (F : Type) [Field F] : (SegreQ F).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (SegreGraded F) (segreGen F)
    (segreGen_mem_one F) (fun _ => Nat.one_pos) (segre_irrelevant_le_span F)

private lemma segre_torus_nonempty (F : Type) [Field F] :
    Nonempty (Spec (CommRingCat.of (HomogeneousLocalization.Away (SegreGraded F)
      (segreGen F (0, 0) * segreGen F (1, 1))))) := by
  let ev : SegreSubalg F →+* F :=
    (MvPolynomial.eval (fun _ => (1 : F))).comp (SegreSubalg F).val.toRingHom
  have hunit : ∀ s : Submonoid.powers (segreGen F (0, 0) * segreGen F (1, 1)), IsUnit (ev s) := by
    rintro ⟨_, n, rfl⟩
    simp [ev, segreGen]
  let ev_loc : HomogeneousLocalization.Away (SegreGraded F)
      (segreGen F (0, 0) * segreGen F (1, 1)) →+* F :=
    (IsLocalization.lift hunit).comp
      (algebraMap (HomogeneousLocalization.Away (SegreGraded F)
        (segreGen F (0, 0) * segreGen F (1, 1)))
        (Localization.Away (segreGen F (0, 0) * segreGen F (1, 1))))
  exact ⟨PrimeSpectrum.comap ev_loc ⊥⟩

private lemma segre_isIntegral (F : Type) [Field F] : IsIntegral (SegreQ F) := by
  have : ∀ i : (segreOpenCover F).openCover.I₀, IsReduced ((segreOpenCover F).openCover.X i) := fun i => by
    let ij : Fin 2 × Fin 2 := i
    have : IsDomain (HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij)) :=
      (segreChartEquiv F ij).toMulEquiv.isDomain (MvPolynomial (Fin 2) F)
    have : IsIntegral (Spec (CommRingCat.of (HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij)))) :=
      (affine_isIntegral_iff _).mpr inferInstance
    exact @isReduced_of_isIntegral _ this
  have : IsReduced (SegreQ F) := IsReduced.of_openCover (SegreQ F) (segreOpenCover F).openCover
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, inferInstance⟩
  let D (ij : Fin 2 × Fin 2) : (SegreQ F).Opens := Proj.basicOpen (SegreGraded F) (segreGen F ij)
  have hD_irr : ∀ ij, IsIrreducible (D ij : Set (SegreQ F)) := fun ij => by
    have : IsDomain (HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij)) :=
      (segreChartEquiv F ij).toMulEquiv.isDomain (MvPolynomial (Fin 2) F)
    have : IsIntegral (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij)))) :=
      (affine_isIntegral_iff _).mpr inferInstance
    have h := (IrreducibleSpace.isIrreducible_univ _).image
      (Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos)
      (Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos).continuous.continuousOn
    rw [Set.image_univ] at h
    have hr := congrArg SetLike.coe (Proj.opensRange_awayι (SegreGraded F)
      (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos)
    exact hr ▸ h
  have hT_ne : (⋂ ij : Fin 2 × Fin 2, (D ij : Set (SegreQ F))).Nonempty := by
    obtain ⟨t⟩ := segre_torus_nonempty F
    let ιT := Proj.awayι (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
      (SetLike.mul_mem_graded (segreGen_mem_one F (0, 0)) (segreGen_mem_one F (1, 1)))
      (Nat.add_pos_left Nat.one_pos 1)
    refine ⟨ιT t, Set.mem_iInter.mpr fun ij => ?_⟩
    have hmem0 : ιT t ∈ Proj.basicOpen (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1)) := by
      have hr := Proj.opensRange_awayι (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
        (SetLike.mul_mem_graded (segreGen_mem_one F (0, 0)) (segreGen_mem_one F (1, 1)))
        (Nat.add_pos_left Nat.one_pos 1)
      rw [← hr]; exact ⟨t, rfl⟩
    have hmem := hmem0
    rw [Proj.basicOpen_mul] at hmem
    have hrel : segreGen F (0, 0) * segreGen F (1, 1) = segreGen F (0, 1) * segreGen F (1, 0) := by
      ext1; dsimp [segreGen]; ring
    have hmem' : ιT t ∈ Proj.basicOpen (SegreGraded F) (segreGen F (0, 1) * segreGen F (1, 0)) :=
      hrel ▸ hmem0
    rw [Proj.basicOpen_mul] at hmem'
    rcases ij with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact hmem.1
    · exact hmem'.1
    · exact hmem'.2
    · exact hmem.2
  obtain ⟨w, hw⟩ := hT_ne
  refine { isPreirreducible_univ := ?_, toNonempty := ⟨w⟩ }
  intro A B hA hB hAU hBU
  have hsup : ⋃ ij : Fin 2 × Fin 2, (D ij : Set (SegreQ F)) = Set.univ := by
    have := Proj.iSup_basicOpen_eq_top (SegreGraded F) (segreGen F) (segre_irrelevant_le_span F)
    simpa [D] using congrArg SetLike.coe this
  have hmeet_all : ∀ (O : Set (SegreQ F)), IsOpen O → O.Nonempty →
      (O ∩ (D (0, 0) : Set (SegreQ F))).Nonempty := by
    intro O hO ⟨x, hx⟩
    have hx' : x ∈ ⋃ ij : Fin 2 × Fin 2, (D ij : Set (SegreQ F)) := by rw [hsup]; trivial
    obtain ⟨ij, hij⟩ := Set.mem_iUnion.mp hx'
    obtain ⟨y, _, hyO, hy0⟩ := (hD_irr ij).isPreirreducible O (D (0, 0) : Set _) hO (D (0, 0)).isOpen
      ⟨x, hij, hx⟩ ⟨w, Set.mem_iInter.mp hw ij, Set.mem_iInter.mp hw (0, 0)⟩
    exact ⟨y, hyO, hy0⟩
  have hA0 := hmeet_all A hA (by simpa using hAU)
  have hB0 := hmeet_all B hB (by simpa using hBU)
  obtain ⟨z, _, hzA, hzB⟩ := (hD_irr (0, 0)).isPreirreducible A B hA hB
    ⟨hA0.choose, hA0.choose_spec.2, hA0.choose_spec.1⟩
    ⟨hB0.choose, hB0.choose_spec.2, hB0.choose_spec.1⟩
  exact ⟨z, trivial, hzA, hzB⟩

private def segreProjRingHom (F : Type) [Field F] (side : Bool) (ij : Fin 2 × Fin 2) :
    HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X (if side then ij.2 else ij.1)) →+*
      HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij) := by
  let idx : Fin 2 := if side then ij.2 else ij.1
  let eP1 := (p1_away_X_equiv_aux F idx).choose
  let eS := segreChartEquiv F ij
  let inc : Polynomial F →+* MvPolynomial (Fin 2) F :=
    Polynomial.eval₂RingHom MvPolynomial.C (if side then MvPolynomial.X 1 else MvPolynomial.X 0)
  exact eS.symm.toRingHom.comp (inc.comp eP1.toRingHom)

private lemma segreProjRingHom_val (F : Type) [Field F] (side : Bool) (ij : Fin 2 × Fin 2)
    (a : F) :
    segreProjRingHom F side ij
      (HomogeneousLocalization.fromZeroRingHom (P1Graded F)
        (Submonoid.powers (MvPolynomial.X (if side then ij.2 else ij.1))) (p1DegZeroEquiv F a)) =
      HomogeneousLocalization.fromZeroRingHom (SegreGraded F)
        (Submonoid.powers (segreGen F ij)) (segreDegZeroEquiv F a) := by
  dsimp [segreProjRingHom]
  have he_c := (p1_away_X_equiv_aux F (if side then ij.2 else ij.1)).choose_spec.1 a
  rw [he_c, Polynomial.eval₂_C]
  apply (segreChartEquiv F ij).injective
  rw [RingEquiv.apply_symm_apply, segreChartEquiv_fromZero]

private lemma segreProjRingHom_gen (F : Type) [Field F] (side : Bool) (ij : Fin 2 × Fin 2) :
    segreProjRingHom F side ij
      (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F (if side then ij.2 else ij.1)) 1
        (MvPolynomial.X (otherFin2 (if side then ij.2 else ij.1)))
        (by simpa using p1_X_mem_one F _)) =
      HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F ij) 1
        (if side then segreGen F (ij.1, otherFin2 ij.2) else segreGen F (otherFin2 ij.1, ij.2))
        (by split_ifs <;> simpa using segreGen_mem_one F _) := by
  dsimp [segreProjRingHom]
  have he_t := (p1_away_X_equiv_aux F (if side then ij.2 else ij.1)).choose_spec.2
  rw [he_t, Polynomial.eval₂_X]
  apply (segreChartEquiv F ij).injective
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, RingEquiv.apply_symm_apply]
    have heq := segreChartEquiv_away_mk F ij (segreGen F (otherFin2 ij.1, ij.2))
      (segreGen_mem_one F (otherFin2 ij.1, ij.2))
    rw [heq]; simp [segreEvalChart, segreGen, otherFin2_ne]
  · simp only [↓reduceIte, RingEquiv.apply_symm_apply]
    have heq := segreChartEquiv_away_mk F ij (segreGen F (ij.1, otherFin2 ij.2))
      (segreGen_mem_one F (ij.1, otherFin2 ij.2))
    rw [heq]; simp [segreEvalChart, segreGen, otherFin2_ne]

private def segreProjChart (F : Type) [Field F] (side : Bool) (ij : Fin 2 × Fin 2) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij))) ⟶
      P1Scheme F :=
  Spec.map (CommRingCat.ofHom (segreProjRingHom F side ij)) ≫
    Proj.awayι (P1Graded F) (MvPolynomial.X (if side then ij.2 else ij.1))
      (p1_X_mem_one F _) Nat.one_pos

set_option maxHeartbeats 800000 in
private lemma segreProjRingHom_compat (F : Type) [Field F] (side : Bool)
    (ij kl : Fin 2 × Fin 2) :
    pullback.fst (Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos)
                 (Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos) ≫
      segreProjChart F side ij =
    pullback.snd (Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos)
                 (Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos) ≫
      segreProjChart F side kl := by
  let e_pb := Proj.pullbackAwayιIso (SegreGraded F)
    (segreGen_mem_one F ij) Nat.one_pos (segreGen_mem_one F kl) Nat.one_pos rfl
  rw [← cancel_epi e_pb.inv]
  rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
  dsimp [segreProjChart]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  let idx := if side then ij.2 else ij.1
  let kdx := if side then kl.2 else kl.1
  by_cases heq : idx = kdx
  · rcases ij with ⟨i1, i2⟩
    rcases kl with ⟨k1, k2⟩
    cases side
    · dsimp only [idx, kdx] at heq ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
      subst heq
      have hsame : (CommRingCat.ofHom (segreProjRingHom F false (i1, i2)) ≫
          CommRingCat.ofHom (HomogeneousLocalization.awayMap (SegreGraded F)
            (segreGen_mem_one F (i1, k2)) rfl)) =
          (CommRingCat.ofHom (segreProjRingHom F false (i1, k2)) ≫
            CommRingCat.ofHom (HomogeneousLocalization.awayMap (SegreGraded F)
              (segreGen_mem_one F (i1, i2)) (mul_comm _ _))) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro z
        let eP1 := (p1_away_X_equiv_aux F i1).choose
        rw [← eP1.symm_apply_apply z]
        induction eP1 z using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add, map_add, map_add, hp, hq]
        | monomial n a =>
          have hmon : eP1.symm (Polynomial.monomial n a) =
              HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                (Submonoid.powers (MvPolynomial.X i1)) (p1DegZeroEquiv F a) *
                (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i1) 1
                  (MvPolynomial.X (otherFin2 i1)) (by simpa using p1_X_mem_one F _)) ^ n := by
            apply eP1.injective
            rw [RingEquiv.apply_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              (p1_away_X_equiv_aux F i1).choose_spec.1,
              (p1_away_X_equiv_aux F i1).choose_spec.2]
          rw [hmon, map_mul, map_pow, map_mul, map_pow]
          have hc_side :
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (i1, k2)) rfl)
                (segreProjRingHom F false (i1, i2)
                  (HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                    (Submonoid.powers (MvPolynomial.X i1)) (p1DegZeroEquiv F a))) =
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (i1, i2)) (mul_comm _ _))
                (segreProjRingHom F false (i1, k2)
                  (HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                    (Submonoid.powers (MvPolynomial.X i1)) (p1DegZeroEquiv F a))) := by
            have hc1 : segreProjRingHom F false (i1, i2)
                (HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                  (Submonoid.powers (MvPolynomial.X i1)) (p1DegZeroEquiv F a)) =
                HomogeneousLocalization.fromZeroRingHom (SegreGraded F)
                  (Submonoid.powers (segreGen F (i1, i2))) (segreDegZeroEquiv F a) :=
              segreProjRingHom_val F false (i1, i2) a
            have hc2 : segreProjRingHom F false (i1, k2)
                (HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                  (Submonoid.powers (MvPolynomial.X i1)) (p1DegZeroEquiv F a)) =
                HomogeneousLocalization.fromZeroRingHom (SegreGraded F)
                  (Submonoid.powers (segreGen F (i1, k2))) (segreDegZeroEquiv F a) :=
              segreProjRingHom_val F false (i1, k2) a
            rw [hc1, hc2, HomogeneousLocalization.awayMap_fromZeroRingHom,
              HomogeneousLocalization.awayMap_fromZeroRingHom]
          have hg_side :
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (i1, k2)) rfl)
                (segreProjRingHom F false (i1, i2)
                  (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i1) 1
                    (MvPolynomial.X (otherFin2 i1)) (by simpa using p1_X_mem_one F _))) =
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (i1, i2)) (mul_comm _ _))
                (segreProjRingHom F false (i1, k2)
                  (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i1) 1
                    (MvPolynomial.X (otherFin2 i1)) (by simpa using p1_X_mem_one F _))) := by
            have hg1 : segreProjRingHom F false (i1, i2)
                (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i1) 1
                  (MvPolynomial.X (otherFin2 i1)) (by simpa using p1_X_mem_one F _)) =
                HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F (i1, i2)) 1
                  (segreGen F (otherFin2 i1, i2)) (by simpa using segreGen_mem_one F _) :=
              segreProjRingHom_gen F false (i1, i2)
            have hg2 : segreProjRingHom F false (i1, k2)
                (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i1) 1
                  (MvPolynomial.X (otherFin2 i1)) (by simpa using p1_X_mem_one F _)) =
                HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F (i1, k2)) 1
                  (segreGen F (otherFin2 i1, k2)) (by simpa using segreGen_mem_one F _) :=
              segreProjRingHom_gen F false (i1, k2)
            rw [hg1, hg2]
            apply HomogeneousLocalization.val_injective
            dsimp only [HomogeneousLocalization.Away.mk]
            rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩; ext1
            simp only [OneMemClass.coe_one, one_mul, MulMemClass.coe_mul,
              SubmonoidClass.coe_pow, segreGen]; ring
          exact (congrArg₂ (· * ·) hc_side (congrArg (· ^ n) hg_side)).trans
            (by
              simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
                map_mul, map_pow])
      rw [hsame]
      rfl
    · dsimp only [idx, kdx] at heq ⊢
      simp only [↓reduceIte] at heq ⊢
      subst heq
      have hsame : (CommRingCat.ofHom (segreProjRingHom F true (i1, i2)) ≫
          CommRingCat.ofHom (HomogeneousLocalization.awayMap (SegreGraded F)
            (segreGen_mem_one F (k1, i2)) rfl)) =
          (CommRingCat.ofHom (segreProjRingHom F true (k1, i2)) ≫
            CommRingCat.ofHom (HomogeneousLocalization.awayMap (SegreGraded F)
              (segreGen_mem_one F (i1, i2)) (mul_comm _ _))) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro z
        let eP1 := (p1_away_X_equiv_aux F i2).choose
        rw [← eP1.symm_apply_apply z]
        induction eP1 z using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add, map_add, map_add, hp, hq]
        | monomial n a =>
          have hmon : eP1.symm (Polynomial.monomial n a) =
              HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                (Submonoid.powers (MvPolynomial.X i2)) (p1DegZeroEquiv F a) *
                (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i2) 1
                  (MvPolynomial.X (otherFin2 i2)) (by simpa using p1_X_mem_one F _)) ^ n := by
            apply eP1.injective
            rw [RingEquiv.apply_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              (p1_away_X_equiv_aux F i2).choose_spec.1,
              (p1_away_X_equiv_aux F i2).choose_spec.2]
          dsimp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
            RingHom.coe_comp, Function.comp_apply]
          rw [hmon, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
          have hc_side :
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (k1, i2)) rfl)
                (segreProjRingHom F true (i1, i2)
                  (HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                    (Submonoid.powers (MvPolynomial.X i2)) (p1DegZeroEquiv F a))) =
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (i1, i2)) (mul_comm _ _))
                (segreProjRingHom F true (k1, i2)
                  (HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                    (Submonoid.powers (MvPolynomial.X i2)) (p1DegZeroEquiv F a))) := by
            have hc1 : segreProjRingHom F true (i1, i2)
                (HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                  (Submonoid.powers (MvPolynomial.X i2)) (p1DegZeroEquiv F a)) =
                HomogeneousLocalization.fromZeroRingHom (SegreGraded F)
                  (Submonoid.powers (segreGen F (i1, i2))) (segreDegZeroEquiv F a) :=
              segreProjRingHom_val F true (i1, i2) a
            have hc2 : segreProjRingHom F true (k1, i2)
                (HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                  (Submonoid.powers (MvPolynomial.X i2)) (p1DegZeroEquiv F a)) =
                HomogeneousLocalization.fromZeroRingHom (SegreGraded F)
                  (Submonoid.powers (segreGen F (k1, i2))) (segreDegZeroEquiv F a) :=
              segreProjRingHom_val F true (k1, i2) a
            rw [hc1, hc2, HomogeneousLocalization.awayMap_fromZeroRingHom,
              HomogeneousLocalization.awayMap_fromZeroRingHom]
          have hg_side :
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (k1, i2)) rfl)
                (segreProjRingHom F true (i1, i2)
                  (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i2) 1
                    (MvPolynomial.X (otherFin2 i2)) (by simpa using p1_X_mem_one F _))) =
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (i1, i2)) (mul_comm _ _))
                (segreProjRingHom F true (k1, i2)
                  (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i2) 1
                    (MvPolynomial.X (otherFin2 i2)) (by simpa using p1_X_mem_one F _))) := by
            have hg1 : segreProjRingHom F true (i1, i2)
                (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i2) 1
                  (MvPolynomial.X (otherFin2 i2)) (by simpa using p1_X_mem_one F _)) =
                HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F (i1, i2)) 1
                  (segreGen F (i1, otherFin2 i2)) (by simpa using segreGen_mem_one F _) :=
              segreProjRingHom_gen F true (i1, i2)
            have hg2 : segreProjRingHom F true (k1, i2)
                (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F i2) 1
                  (MvPolynomial.X (otherFin2 i2)) (by simpa using p1_X_mem_one F _)) =
                HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F (k1, i2)) 1
                  (segreGen F (k1, otherFin2 i2)) (by simpa using segreGen_mem_one F _) :=
              segreProjRingHom_gen F true (k1, i2)
            rw [hg1, hg2]
            apply HomogeneousLocalization.val_injective
            dsimp only [HomogeneousLocalization.Away.mk]
            rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩; ext1
            simp only [OneMemClass.coe_one, one_mul, MulMemClass.coe_mul,
              SubmonoidClass.coe_pow, segreGen]; ring
          exact (congrArg₂ (· * ·) hc_side (congrArg (· ^ n) hg_side)).trans
            (by
              simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
                map_mul, map_pow])
      rw [hsame]
      rfl
  · have hmul : kdx = otherFin2 idx := by
      have hi : idx = 0 ∨ idx = 1 :=
        Fin.eq_zero_or_eq_succ idx |>.imp id (fun ⟨j, hj⟩ => by fin_cases j; exact hj)
      have hk : kdx = 0 ∨ kdx = 1 :=
        Fin.eq_zero_or_eq_succ kdx |>.imp id (fun ⟨j, hj⟩ => by fin_cases j; exact hj)
      rcases hi with h0 | h1 <;> rcases hk with hk0 | hk1
      · exact absurd (h0.trans hk0.symm) heq
      · rw [h0, hk1]; decide
      · rw [h1, hk0]; decide
      · exact absurd (h1.trans hk1.symm) heq
    let g_ij : HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X idx) →+*
        HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X idx * MvPolynomial.X kdx) :=
      HomogeneousLocalization.awayMap (P1Graded F) (p1_X_mem_one F kdx) rfl
    let g_kl : HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X kdx) →+*
        HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X idx * MvPolynomial.X kdx) :=
      HomogeneousLocalization.awayMap (P1Graded F) (p1_X_mem_one F idx) (mul_comm _ _)
    let u_val : HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij * segreGen F kl) :=
      HomogeneousLocalization.Away.mk (SegreGraded F)
        (SetLike.mul_mem_graded (segreGen_mem_one F ij) (segreGen_mem_one F kl)) 1
        ((if side then segreGen F (ij.1, kdx) else segreGen F (kdx, ij.2)) *
         (if side then segreGen F (kl.1, kdx) else segreGen F (kdx, kl.2)))
        (by
          split_ifs <;>
            simpa [one_add_one_eq_two] using
              SetLike.mul_mem_graded (segreGen_mem_one F _) (segreGen_mem_one F _))
    let w_val : HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij * segreGen F kl) :=
      HomogeneousLocalization.Away.mk (SegreGraded F)
        (SetLike.mul_mem_graded (segreGen_mem_one F ij) (segreGen_mem_one F kl)) 1
        ((if side then segreGen F (ij.1, idx) else segreGen F (idx, ij.2)) *
         (if side then segreGen F (kl.1, idx) else segreGen F (idx, kl.2)))
        (by
          split_ifs <;>
            simpa [one_add_one_eq_two] using
              SetLike.mul_mem_graded (segreGen_mem_one F _) (segreGen_mem_one F _))
    have huw : u_val * w_val = 1 := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
      dsimp only [u_val, w_val]
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, show (1 : Localization.Away (segreGen F ij * segreGen F kl)) =
          Localization.mk 1 1 from Localization.mk_one.symm,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      ext1
      have hcm : ∀ x y : Submonoid.powers (segreGen F ij * segreGen F kl),
          ((x * y : Submonoid.powers (segreGen F ij * segreGen F kl)) : SegreSubalg F).1 =
          x.1.1 * y.1.1 := fun _ _ => rfl
      have hcm2 : ∀ x y : SegreSubalg F,
          ((x * y : SegreSubalg F) : SegreAmb F) = x.1 * y.1 := fun _ _ => rfl
      simp only [OneMemClass.coe_one, one_mul, pow_one, hcm, hcm2]
      cases side <;>
        (dsimp only [idx, kdx, segreGen]
         simp only [Bool.false_eq_true, ↓reduceIte]
         ring)
    let φ_ij : HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X idx) →+*
        HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij * segreGen F kl) :=
      (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F kl) rfl).comp
        (segreProjRingHom F side ij)
    let φ_kl : HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X kdx) →+*
        HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij * segreGen F kl) :=
      (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F ij) (mul_comm _ _)).comp
        (segreProjRingHom F side kl)
    letI : Algebra (HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X idx))
        (HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X idx * MvPolynomial.X kdx)) :=
      g_ij.toAlgebra
    haveI : IsLocalization.Away
        (HomogeneousLocalization.Away.isLocalizationElem (p1_X_mem_one F idx) (p1_X_mem_one F kdx))
        (HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X idx * MvPolynomial.X kdx)) :=
      HomogeneousLocalization.Away.isLocalization_mul (p1_X_mem_one F idx) (p1_X_mem_one F kdx) rfl Nat.one_ne_zero
    have hunit : IsUnit (φ_ij (HomogeneousLocalization.Away.isLocalizationElem
        (p1_X_mem_one F idx) (p1_X_mem_one F kdx))) := by
      have heq_u : φ_ij (HomogeneousLocalization.Away.isLocalizationElem
          (p1_X_mem_one F idx) (p1_X_mem_one F kdx)) = u_val := by
        have ht : HomogeneousLocalization.Away.isLocalizationElem
            (p1_X_mem_one F idx) (p1_X_mem_one F kdx) =
            HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F idx) 1
              (MvPolynomial.X (otherFin2 idx)) (by simpa using p1_X_mem_one F _) := by
          apply HomogeneousLocalization.val_injective
          simp [HomogeneousLocalization.Away.isLocalizationElem,
            HomogeneousLocalization.Away.val_mk, hmul]
        rw [ht]
        change (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F kl) rfl)
          (segreProjRingHom F side ij
            (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F idx) 1
              (MvPolynomial.X (otherFin2 idx)) (by simpa using p1_X_mem_one F _))) = u_val
        rw [segreProjRingHom_gen]
        apply HomogeneousLocalization.val_injective
        dsimp only [u_val]
        rw [HomogeneousLocalization.Away.val_mk]
        unfold HomogeneousLocalization.Away.mk
        rw [HomogeneousLocalization.val_awayMap_mk,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        ext1
        cases side <;> (dsimp [idx, kdx, segreGen] at hmul ⊢; rw [hmul]; ring)
      rw [heq_u]
      exact ⟨⟨u_val, w_val, huw, (mul_comm w_val u_val).trans huw⟩, rfl⟩
    let p_mid : HomogeneousLocalization.Away (P1Graded F) (MvPolynomial.X idx * MvPolynomial.X kdx) →+*
        HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij * segreGen F kl) :=
      IsLocalization.Away.lift _ hunit
    have h1 : p_mid.comp g_ij = φ_ij := IsLocalization.Away.lift_comp _ hunit
    have h2 : p_mid.comp g_kl = φ_kl := by
      ext z
      let eP1 := (p1_away_X_equiv_aux F kdx).choose
      rw [← eP1.symm_apply_apply z]
      induction eP1 z using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add, map_add]
        change HomogeneousLocalization.val (_ + _) = HomogeneousLocalization.val (_ + _)
        rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_add, hp, hq]
      | monomial n a =>
        have hmon : eP1.symm (Polynomial.monomial n a) =
            HomogeneousLocalization.fromZeroRingHom (P1Graded F) _ (p1DegZeroEquiv F a) *
              (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F kdx) 1
                (MvPolynomial.X (otherFin2 kdx)) (by simpa using p1_X_mem_one F _)) ^ n := by
          apply eP1.injective
          rw [RingEquiv.apply_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            (p1_away_X_equiv_aux F kdx).choose_spec.1,
            (p1_away_X_equiv_aux F kdx).choose_spec.2]
        rw [hmon, map_mul, map_pow, map_mul, map_pow]
        have hc_eq : p_mid (g_kl (HomogeneousLocalization.fromZeroRingHom (P1Graded F) _
            (p1DegZeroEquiv F a))) =
            φ_kl (HomogeneousLocalization.fromZeroRingHom (P1Graded F) _ (p1DegZeroEquiv F a)) := by
          rw [show g_kl (HomogeneousLocalization.fromZeroRingHom (P1Graded F) _ (p1DegZeroEquiv F a)) =
              g_ij (HomogeneousLocalization.fromZeroRingHom (P1Graded F) _ (p1DegZeroEquiv F a)) by
            simp [g_ij, g_kl, HomogeneousLocalization.awayMap_fromZeroRingHom]]
          change (p_mid.comp g_ij) _ = _
          rw [h1]
          dsimp [φ_ij, φ_kl]
          rw [segreProjRingHom_val, segreProjRingHom_val]
          simp [HomogeneousLocalization.awayMap_fromZeroRingHom]
        have ht_eq : p_mid (g_kl (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F kdx) 1
            (MvPolynomial.X (otherFin2 kdx)) (by simpa using p1_X_mem_one F _))) =
            φ_kl (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F kdx) 1
              (MvPolynomial.X (otherFin2 kdx)) (by simpa using p1_X_mem_one F _)) := by
          have hkdx : otherFin2 kdx = idx := by rw [hmul, otherFin2_involutive]
          have hprod_one : g_kl (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F kdx) 1
              (MvPolynomial.X (otherFin2 kdx)) (by simpa using p1_X_mem_one F _)) *
              g_ij (HomogeneousLocalization.Away.isLocalizationElem
                (p1_X_mem_one F idx) (p1_X_mem_one F kdx)) = 1 := by
            apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
            dsimp only [g_ij, g_kl, HomogeneousLocalization.Away.isLocalizationElem]
            unfold HomogeneousLocalization.Away.mk
            rw [HomogeneousLocalization.val_awayMap_mk,
              HomogeneousLocalization.val_awayMap_mk,
              Localization.mk_mul,
              show (1 : Localization.Away (MvPolynomial.X idx * MvPolynomial.X kdx : P1Ring F)) =
                Localization.mk 1 1 from Localization.mk_one.symm,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩
            ext1
            simp [hkdx, hmul, otherFin2_involutive]; ring
          have hu_eq : p_mid (g_ij (HomogeneousLocalization.Away.isLocalizationElem
              (p1_X_mem_one F idx) (p1_X_mem_one F kdx))) = u_val := by
            change (p_mid.comp g_ij) _ = _
            rw [h1]
            have ht : HomogeneousLocalization.Away.isLocalizationElem
                (p1_X_mem_one F idx) (p1_X_mem_one F kdx) =
                HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F idx) 1
                  (MvPolynomial.X (otherFin2 idx)) (by simpa using p1_X_mem_one F _) := by
              apply HomogeneousLocalization.val_injective
              simp [HomogeneousLocalization.Away.isLocalizationElem,
                HomogeneousLocalization.Away.val_mk, hmul]
            rw [ht]
            change (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F kl) rfl)
              (segreProjRingHom F side ij
                (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F idx) 1
                  (MvPolynomial.X (otherFin2 idx)) (by simpa using p1_X_mem_one F _))) = u_val
            rw [segreProjRingHom_gen]
            apply HomogeneousLocalization.val_injective
            dsimp only [u_val]
            rw [HomogeneousLocalization.Away.val_mk]
            unfold HomogeneousLocalization.Away.mk
            rw [HomogeneousLocalization.val_awayMap_mk,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩; ext1
            cases side <;> (dsimp [idx, kdx, segreGen] at hmul ⊢; rw [hmul]; ring)
          have hleft_w : p_mid (g_kl (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F kdx) 1
              (MvPolynomial.X (otherFin2 kdx)) (by simpa using p1_X_mem_one F _))) = w_val := by
            apply HomogeneousLocalization.val_injective
            let t_mid := p_mid (g_kl (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F kdx) 1
              (MvPolynomial.X (otherFin2 kdx)) (by simpa using p1_X_mem_one F _)))
            have htu : t_mid.val * u_val.val = 1 := by
              rw [← HomogeneousLocalization.val_mul,
                show t_mid * u_val = 1 by dsimp only [t_mid]; rw [← hu_eq, ← map_mul, hprod_one, map_one],
                HomogeneousLocalization.val_one]
            have huw_v : u_val.val * w_val.val = 1 := by
              rw [← HomogeneousLocalization.val_mul, huw, HomogeneousLocalization.val_one]
            calc t_mid.val = t_mid.val * 1 := (mul_one _).symm
              _ = t_mid.val * (u_val.val * w_val.val) := by rw [huw_v]
              _ = (t_mid.val * u_val.val) * w_val.val := (mul_assoc _ _ _).symm
              _ = 1 * w_val.val := by rw [htu]
              _ = w_val.val := one_mul _
          have hφ_w : φ_kl (HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F kdx) 1
              (MvPolynomial.X (otherFin2 kdx)) (by simpa using p1_X_mem_one F _)) = w_val := by
            apply HomogeneousLocalization.val_injective
            dsimp only [φ_kl]
            rw [RingHom.comp_apply, segreProjRingHom_gen]
            dsimp only [w_val]
            rw [HomogeneousLocalization.Away.val_mk]
            unfold HomogeneousLocalization.Away.mk
            rw [HomogeneousLocalization.val_awayMap_mk,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩; ext1
            cases side <;> (dsimp [idx, kdx, segreGen] at hkdx ⊢; rw [hkdx]; ring)
          exact hleft_w.trans hφ_w.symm
        exact congrArg HomogeneousLocalization.val (by
          change p_mid (g_kl _) * p_mid (g_kl _) ^ n = φ_kl _ * φ_kl _ ^ n
          rw [hc_eq, ht_eq])
    have hfac1 : Spec.map (CommRingCat.ofHom φ_ij) ≫
        Proj.awayι (P1Graded F) (MvPolynomial.X idx) (p1_X_mem_one F idx) Nat.one_pos =
        Spec.map (CommRingCat.ofHom p_mid) ≫
          Proj.awayι (P1Graded F) (MvPolynomial.X idx * MvPolynomial.X kdx)
            (SetLike.mul_mem_graded (p1_X_mem_one F idx) (p1_X_mem_one F kdx)) (by omega) := by
      rw [← h1, CommRingCat.ofHom_comp, Spec.map_comp_assoc, Proj.SpecMap_awayMap_awayι]
    have hfac2 : Spec.map (CommRingCat.ofHom φ_kl) ≫
        Proj.awayι (P1Graded F) (MvPolynomial.X kdx) (p1_X_mem_one F kdx) Nat.one_pos =
        Spec.map (CommRingCat.ofHom p_mid) ≫
          Proj.awayι (P1Graded F) (MvPolynomial.X idx * MvPolynomial.X kdx)
            (SetLike.mul_mem_graded (p1_X_mem_one F idx) (p1_X_mem_one F kdx)) (by omega) := by
      rw [← h2, CommRingCat.ofHom_comp, Spec.map_comp_assoc, Proj.SpecMap_awayMap_awayι]
    exact hfac1.trans hfac2.symm

private def segreProj (F : Type) [Field F] (side : Bool) : SegreQ F ⟶ P1Scheme F :=
  (segreOpenCover F).openCover.glueMorphisms (segreProjChart F side) (segreProjRingHom_compat F side)

private lemma segreProj_awayι (F : Type) [Field F] (side : Bool) (ij : Fin 2 × Fin 2) :
    Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos ≫
      segreProj F side = segreProjChart F side ij :=
  (segreOpenCover F).openCover.ι_glueMorphisms _ _ ij

private lemma segreProj_over (F : Type) [Field F] (side : Bool) :
    segreProj F side ≫ (P1 F).hom = segreToSpec F := by
  apply (segreOpenCover F).openCover.hom_ext
  intro ij
  let kl : Fin 2 × Fin 2 := ij
  change Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos ≫
      segreProj F side ≫ (P1 F).hom =
    Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos ≫ segreToSpec F
  rw [← Category.assoc, segreProj_awayι F side kl]
  dsimp [segreProjChart, P1, P1ToSpec, segreToSpec]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom]
  exact segreProjRingHom_val F side kl a

private def overTensorLeftIsoPullback {F : Type} [Field F] (Y Z : Space F) :
    (Y ⊗ Z).left ≅ pullback Y.hom Z.hom :=
  (Over.isPullback_of_binaryFan_isLimit
    (BinaryFan.mk (CartesianMonoidalCategory.fst Y Z) (CartesianMonoidalCategory.snd Y Z))
    (BinaryFan.isLimitMk
      (fun s => CartesianMonoidalCategory.lift s.fst s.snd)
      (fun s => CartesianMonoidalCategory.lift_fst s.fst s.snd)
      (fun s => CartesianMonoidalCategory.lift_snd s.fst s.snd)
      (fun s m h1 h2 => CartesianMonoidalCategory.hom_ext _ _
        (h1.trans (CartesianMonoidalCategory.lift_fst s.fst s.snd).symm)
        (h2.trans (CartesianMonoidalCategory.lift_snd s.fst s.snd).symm)))).isoPullback

private lemma overTensorLeftIsoPullback_hom_fst {F : Type} [Field F] (Y Z : Space F) :
    (overTensorLeftIsoPullback Y Z).hom ≫ pullback.fst Y.hom Z.hom =
      (CartesianMonoidalCategory.fst Y Z).left :=
  IsPullback.isoPullback_hom_fst _

private lemma overTensorLeftIsoPullback_hom_snd {F : Type} [Field F] (Y Z : Space F) :
    (overTensorLeftIsoPullback Y Z).hom ≫ pullback.snd Y.hom Z.hom =
      (CartesianMonoidalCategory.snd Y Z).left :=
  IsPullback.isoPullback_hom_snd _

private lemma overTensorLeftIsoPullback_inv_fst {F : Type} [Field F] (Y Z : Space F) :
    (overTensorLeftIsoPullback Y Z).inv ≫ (CartesianMonoidalCategory.fst Y Z).left =
      pullback.fst Y.hom Z.hom :=
  IsPullback.isoPullback_inv_fst _

private lemma overTensorLeftIsoPullback_inv_snd {F : Type} [Field F] (Y Z : Space F) :
    (overTensorLeftIsoPullback Y Z).inv ≫ (CartesianMonoidalCategory.snd Y Z).left =
      pullback.snd Y.hom Z.hom :=
  IsPullback.isoPullback_inv_snd _

private def segreTau (F : Type) [Field F] : SegreQ F ⟶ (P1 F ⊗ P1 F).left :=
  (pullback.lift (segreProj F false) (segreProj F true)
    ((segreProj_over F false).trans (segreProj_over F true).symm)) ≫
    (overTensorLeftIsoPullback (P1 F) (P1 F)).inv

private lemma segreTau_fst (F : Type) [Field F] :
    segreTau F ≫ (CartesianMonoidalCategory.fst (P1 F) (P1 F)).left = segreProj F false := by
  dsimp only [segreTau]
  rw [Category.assoc, overTensorLeftIsoPullback_inv_fst, pullback.lift_fst]

private lemma segreTau_snd (F : Type) [Field F] :
    segreTau F ≫ (CartesianMonoidalCategory.snd (P1 F) (P1 F)).left = segreProj F true := by
  dsimp only [segreTau]
  rw [Category.assoc, overTensorLeftIsoPullback_inv_snd, pullback.lift_snd]

private def p1ProdChart (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    pullback (Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos ≫ (P1 F).hom)
             (Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos ≫ (P1 F).hom) ⟶
    (P1 F ⊗ P1 F).left :=
  pullback.map _ _ (P1 F).hom (P1 F).hom
    (Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos)
    (Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos)
    (𝟙 _) (by rw [Category.comp_id]) (by rw [Category.comp_id]) ≫
    (overTensorLeftIsoPullback (P1 F) (P1 F)).inv

private instance p1ProdChart_isOpenImmersion (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    IsOpenImmersion (p1ProdChart F ij) := by
  dsimp [p1ProdChart]
  let f1 := Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos
  let f2 := Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos
  have : IsOpenImmersion (pullback.map (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom)
      (P1 F).hom (P1 F).hom f1 f2 (𝟙 _) (by rw [Category.comp_id]) (by rw [Category.comp_id])) := by
    let m1 := pullback.map (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) (P1 F).hom (f2 ≫ (P1 F).hom)
      f1 (𝟙 _) (𝟙 _) (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])
    let m2 := pullback.map (P1 F).hom (f2 ≫ (P1 F).hom) (P1 F).hom (P1 F).hom
      (𝟙 _) f2 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id])
    have hcomp : pullback.map (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) (P1 F).hom (P1 F).hom
        f1 f2 (𝟙 _) (by rw [Category.comp_id]) (by rw [Category.comp_id]) = m1 ≫ m2 := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, m1, m2]
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, m1, m2]
    rw [hcomp]
    have hm1_fst : m1 ≫ pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) =
        pullback.fst (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫ f1 := pullback.lift_fst _ _ _
    have hm1_snd : m1 ≫ pullback.snd (P1 F).hom (f2 ≫ (P1 F).hom) =
        pullback.snd (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) := by
      dsimp only [m1]; rw [pullback.lift_snd, Category.comp_id]
    have : IsOpenImmersion m1 :=
      MorphismProperty.of_isPullback
        (IsPullback.of_right
          (by rw [hm1_snd]; exact (IsPullback.of_hasPullback (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom)).flip)
          hm1_fst (IsPullback.of_hasPullback (P1 F).hom (f2 ≫ (P1 F).hom)).flip).flip inferInstance
    have hm2_fst : m2 ≫ pullback.fst (P1 F).hom (P1 F).hom =
        pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) := by
      dsimp only [m2]; rw [pullback.lift_fst, Category.comp_id]
    have hm2_snd : m2 ≫ pullback.snd (P1 F).hom (P1 F).hom =
        pullback.snd (P1 F).hom (f2 ≫ (P1 F).hom) ≫ f2 := pullback.lift_snd _ _ _
    have : IsOpenImmersion m2 :=
      MorphismProperty.of_isPullback
        (IsPullback.of_right
          (by rw [hm2_fst]; exact IsPullback.of_hasPullback (P1 F).hom (f2 ≫ (P1 F).hom))
          hm2_snd (IsPullback.of_hasPullback (P1 F).hom (P1 F).hom)).flip inferInstance
    exact IsOpenImmersion.comp m1 m2
  exact IsOpenImmersion.comp _ _

private lemma segreProj_preimage_basicOpen (F : Type) [Field F] (side : Bool) (i : Fin 2) :
    segreProj F side ⁻¹ᵁ Proj.basicOpen (P1Graded F) (MvPolynomial.X i) =
      Proj.basicOpen (SegreGraded F) (segreGen F (if side then (0, i) else (i, 0))) ⊔
      Proj.basicOpen (SegreGraded F) (segreGen F (if side then (1, i) else (i, 1))) := by
  ext q
  change segreProj F side q ∈ Proj.basicOpen (P1Graded F) (MvPolynomial.X i) ↔ _
  have hcov : q ∈ ⨆ kl : Fin 2 × Fin 2, Proj.basicOpen (SegreGraded F) (segreGen F kl) := by
    rw [Proj.iSup_basicOpen_eq_top (SegreGraded F) (segreGen F) (segre_irrelevant_le_span F)]
    trivial
  obtain ⟨kl, hkl⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
  rw [← Proj.opensRange_awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos] at hkl
  obtain ⟨u, rfl⟩ := hkl
  have happ : segreProj F side ((Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos) u) =
      segreProjChart F side kl u := by
    have hcomp : Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos ≫
        segreProj F side = segreProjChart F side kl := segreProj_awayι F side kl
    rw [← hcomp, Scheme.Hom.comp_apply]
  change segreProj F side ((Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos) u) ∈ _ ↔ _
  rw [happ]
  rw [show segreProjChart F side kl u =
      (Proj.awayι (P1Graded F) (MvPolynomial.X (if side then kl.2 else kl.1))
        (p1_X_mem_one F _) Nat.one_pos)
      ((Spec.map (CommRingCat.ofHom (segreProjRingHom F side kl))) u) from rfl]
  have hmem_self : (Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos) u ∈
      Proj.basicOpen (SegreGraded F) (segreGen F kl) := by
    have hr := Proj.opensRange_awayι (SegreGraded F) (segreGen F kl)
      (segreGen_mem_one F kl) Nat.one_pos
    rw [← hr]; exact ⟨u, rfl⟩
  let kdx := if side then kl.2 else kl.1
  by_cases heq : kdx = i
  · subst heq
    constructor
    · intro _
      cases side <;> rcases kl with ⟨k, l⟩ <;> fin_cases k <;> fin_cases l
      · exact Or.inl hmem_self
      · exact Or.inr hmem_self
      · exact Or.inl hmem_self
      · exact Or.inr hmem_self
      · exact Or.inl hmem_self
      · exact Or.inl hmem_self
      · exact Or.inr hmem_self
      · exact Or.inr hmem_self
    · intro _
      rw [← Proj.opensRange_awayι (P1Graded F) (MvPolynomial.X kdx) (p1_X_mem_one F kdx) Nat.one_pos]
      exact ⟨(Spec.map (CommRingCat.ofHom (segreProjRingHom F side kl))) u, rfl⟩
  · have hother : i = otherFin2 kdx := by
      have hk : kdx = 0 ∨ kdx = 1 :=
        Fin.eq_zero_or_eq_succ kdx |>.imp id (fun ⟨j, hj⟩ => by fin_cases j; exact hj)
      have hi : i = 0 ∨ i = 1 :=
        Fin.eq_zero_or_eq_succ i |>.imp id (fun ⟨j, hj⟩ => by fin_cases j; exact hj)
      rcases hk with h0 | h1 <;> rcases hi with hi0 | hi1
      · exact absurd (h0.trans hi0.symm) heq
      · rw [h0, hi1]; decide
      · rw [h1, hi0]; decide
      · exact absurd (h1.trans hi1.symm) heq
    subst hother
    have hpre1 : Spec.map (CommRingCat.ofHom (segreProjRingHom F side kl)) u ∈
        Proj.awayι (P1Graded F) (MvPolynomial.X kdx) (p1_X_mem_one F kdx) Nat.one_pos ⁻¹ᵁ
          Proj.basicOpen (P1Graded F) (MvPolynomial.X (otherFin2 kdx)) ↔
        (if side then segreGen F (kl.1, otherFin2 kl.2)
         else segreGen F (otherFin2 kl.1, kl.2)) ∉
          ((Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos) u).asHomogeneousIdeal := by
      rw [Proj.awayι_preimage_basicOpen (P1Graded F) (p1_X_mem_one F kdx) Nat.one_pos
        (p1_X_mem_one F (otherFin2 kdx)) Nat.one_pos]
      change segreProjRingHom F side kl
        (HomogeneousLocalization.Away.isLocalizationElem (p1_X_mem_one F kdx)
          (p1_X_mem_one F (otherFin2 kdx))) ∉ u.asIdeal ↔ _
      have ht : HomogeneousLocalization.Away.isLocalizationElem
          (p1_X_mem_one F kdx) (p1_X_mem_one F (otherFin2 kdx)) =
          HomogeneousLocalization.Away.mk (P1Graded F) (p1_X_mem_one F kdx) 1
            (MvPolynomial.X (otherFin2 kdx)) (by simpa using p1_X_mem_one F _) := by
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
      rw [ht, segreProjRingHom_gen]
      have hpre2 := Proj.awayι_preimage_basicOpen (SegreGraded F) (segreGen_mem_one F kl) Nat.one_pos
        (segreGen_mem_one F (if side then (kl.1, otherFin2 kl.2) else (otherFin2 kl.1, kl.2))) Nat.one_pos
      have helem : HomogeneousLocalization.Away.isLocalizationElem (segreGen_mem_one F kl)
          (segreGen_mem_one F (if side then (kl.1, otherFin2 kl.2) else (otherFin2 kl.1, kl.2))) =
          HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F kl) 1
            (if side then segreGen F (kl.1, otherFin2 kl.2) else segreGen F (otherFin2 kl.1, kl.2))
            (by split_ifs <;> simpa using segreGen_mem_one F _) := by
        apply HomogeneousLocalization.val_injective
        cases side <;> simp [HomogeneousLocalization.Away.isLocalizationElem,
          HomogeneousLocalization.Away.val_mk]
      rw [← helem]
      have hu2 := SetLike.ext_iff.mp hpre2 u
      cases side <;> exact hu2.symm
    have hpre1' : (Proj.awayι (P1Graded F) (MvPolynomial.X kdx) (p1_X_mem_one F kdx) Nat.one_pos)
        ((Spec.map (CommRingCat.ofHom (segreProjRingHom F side kl))) u) ∈
          Proj.basicOpen (P1Graded F) (MvPolynomial.X (otherFin2 kdx)) ↔
        (if side then segreGen F (kl.1, otherFin2 kl.2)
         else segreGen F (otherFin2 kl.1, kl.2)) ∉
          ((Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos) u).asHomogeneousIdeal := by
      have h := hpre1
      change (Spec.map (CommRingCat.ofHom (segreProjRingHom F side kl)) ≫
        Proj.awayι (P1Graded F) (MvPolynomial.X kdx) (p1_X_mem_one F kdx) Nat.one_pos) u ∈
          Proj.basicOpen (P1Graded F) (MvPolynomial.X (otherFin2 kdx)) ↔ _ at h
      rwa [Scheme.Hom.comp_apply] at h
    rw [show (Proj.awayι (P1Graded F) (MvPolynomial.X (if side then kl.2 else kl.1))
          (p1_X_mem_one F _) Nat.one_pos)
          ((Spec.map (CommRingCat.ofHom (segreProjRingHom F side kl))) u) =
        (Proj.awayι (P1Graded F) (MvPolynomial.X kdx) (p1_X_mem_one F kdx) Nat.one_pos)
          ((Spec.map (CommRingCat.ofHom (segreProjRingHom F side kl))) u) from rfl, hpre1']
    have hmul_rel : ∀ a b : Fin 2, segreGen F (a, b) * segreGen F kl =
        segreGen F (a, kl.2) * segreGen F (kl.1, b) := by
      intro a b; ext1; dsimp [segreGen]; ring
    have hkl_not : segreGen F kl ∉
        ((Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos) u).asHomogeneousIdeal :=
      hmem_self
    let q_pt := (Proj.awayι (SegreGraded F) (segreGen F kl) (segreGen_mem_one F kl) Nat.one_pos) u
    have hprime := q_pt.isPrime
    have hkl_not' : segreGen F kl ∉ q_pt.asHomogeneousIdeal := hkl_not
    cases side
    · dsimp only [kdx, Bool.false_eq_true, ↓reduceIte]
      change segreGen F (otherFin2 kl.1, kl.2) ∉ q_pt.asHomogeneousIdeal ↔
        segreGen F (otherFin2 kl.1, 0) ∉ q_pt.asHomogeneousIdeal ∨
        segreGen F (otherFin2 kl.1, 1) ∉ q_pt.asHomogeneousIdeal
      constructor
      · intro h
        have hl : kl.2 = 0 ∨ kl.2 = 1 :=
          Fin.eq_zero_or_eq_succ kl.2 |>.imp id (fun ⟨j, hj⟩ => by fin_cases j; exact hj)
        rcases hl with h0 | h1
        · left; simpa [h0] using h
        · right; simpa [h1] using h
      · intro h hm
        have hgo : ∀ b : Fin 2, segreGen F (otherFin2 kl.1, b) ∉ q_pt.asHomogeneousIdeal → False := by
          intro b hb
          have hmem : segreGen F (otherFin2 kl.1, b) * segreGen F kl ∈ q_pt.asHomogeneousIdeal.toIdeal := by
            rw [hmul_rel (otherFin2 kl.1) b]
            exact q_pt.asHomogeneousIdeal.toIdeal.mul_mem_right _ hm
          exact (hprime.mem_or_mem hmem).elim hb hkl_not'
        exact h.elim (hgo 0) (hgo 1)
    · dsimp only [kdx, ↓reduceIte]
      change segreGen F (kl.1, otherFin2 kl.2) ∉ q_pt.asHomogeneousIdeal ↔
        segreGen F (0, otherFin2 kl.2) ∉ q_pt.asHomogeneousIdeal ∨
        segreGen F (1, otherFin2 kl.2) ∉ q_pt.asHomogeneousIdeal
      constructor
      · intro h
        have hk : kl.1 = 0 ∨ kl.1 = 1 :=
          Fin.eq_zero_or_eq_succ kl.1 |>.imp id (fun ⟨j, hj⟩ => by fin_cases j; exact hj)
        rcases hk with h0 | h1
        · left; simpa [h0] using h
        · right; simpa [h1] using h
      · intro h hm
        have hgo : ∀ a : Fin 2, segreGen F (a, otherFin2 kl.2) ∉ q_pt.asHomogeneousIdeal → False := by
          intro a ha
          have hmem : segreGen F (a, otherFin2 kl.2) * segreGen F kl ∈ q_pt.asHomogeneousIdeal.toIdeal := by
            rw [hmul_rel a (otherFin2 kl.2)]
            exact q_pt.asHomogeneousIdeal.toIdeal.mul_mem_left _ hm
          exact (hprime.mem_or_mem hmem).elim ha hkl_not'
        exact h.elim (hgo 0) (hgo 1)

private lemma segreTau_preimage_p1ProdChart (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    segreTau F ⁻¹ᵁ (p1ProdChart F ij).opensRange =
      Proj.basicOpen (SegreGraded F) (segreGen F ij) := by
  ext q
  have hmem_range : ∀ z : (P1 F ⊗ P1 F).left,
      z ∈ (p1ProdChart F ij).opensRange ↔
        (CartesianMonoidalCategory.fst (P1 F) (P1 F)).left z ∈
          Proj.basicOpen (P1Graded F) (MvPolynomial.X ij.1) ∧
        (CartesianMonoidalCategory.snd (P1 F) (P1 F)).left z ∈
          Proj.basicOpen (P1Graded F) (MvPolynomial.X ij.2) := by
    intro z
    constructor
    · rintro ⟨w, rfl⟩
      let f1 := Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos
      let f2 := Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos
      refine ⟨?_, ?_⟩
      · rw [← Proj.opensRange_awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos]
        exact ⟨pullback.fst (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) w, by
          have : p1ProdChart F ij ≫ (CartesianMonoidalCategory.fst (P1 F) (P1 F)).left =
              pullback.fst (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫ f1 := by
            dsimp only [p1ProdChart]
            rw [Category.assoc, ← overTensorLeftIsoPullback_hom_fst, Iso.inv_hom_id_assoc,
              pullback.lift_fst]
          exact congrArg (fun m => m w) this.symm⟩
      · rw [← Proj.opensRange_awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos]
        exact ⟨pullback.snd (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) w, by
          have : p1ProdChart F ij ≫ (CartesianMonoidalCategory.snd (P1 F) (P1 F)).left =
              pullback.snd (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫ f2 := by
            dsimp only [p1ProdChart]
            rw [Category.assoc, ← overTensorLeftIsoPullback_hom_snd, Iso.inv_hom_id_assoc,
              pullback.lift_snd]
          exact congrArg (fun m => m w) this.symm⟩
    · rintro ⟨h1, h2⟩
      rw [← Proj.opensRange_awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos] at h1
      rw [← Proj.opensRange_awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos] at h2
      have hpb : Set.range (pullback.map
          (Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos ≫ (P1 F).hom)
          (Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos ≫ (P1 F).hom)
          (P1 F).hom (P1 F).hom
          (Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos)
          (Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos)
          (𝟙 _) (by simp) (by simp)) =
          pullback.fst (P1 F).hom (P1 F).hom ⁻¹'
            Set.range (Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos) ∩
          pullback.snd (P1 F).hom (P1 F).hom ⁻¹'
            Set.range (Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos) := by
        let f1 := Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos
        let f2 := Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos
        let m1 := pullback.map (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) (P1 F).hom (f2 ≫ (P1 F).hom)
          f1 (𝟙 _) (𝟙 _) (by simp) (by simp)
        let m2 := pullback.map (P1 F).hom (f2 ≫ (P1 F).hom) (P1 F).hom (P1 F).hom
          (𝟙 _) f2 (𝟙 _) (by simp) (by simp)
        have hcomp : pullback.map (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) (P1 F).hom (P1 F).hom
            f1 f2 (𝟙 _) (by rw [Category.comp_id]) (by rw [Category.comp_id]) = m1 ≫ m2 := by
          apply pullback.hom_ext
          · dsimp only [m1, m2]
            rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
            simp only [Category.comp_id]
            rw [pullback.lift_fst]
          · dsimp only [m1, m2]
            rw [pullback.lift_snd, Category.assoc, pullback.lift_snd,
              pullback.lift_snd_assoc]
            simp only [Category.comp_id]
        rw [hcomp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
        have hr1 : Set.range m1 = pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) ⁻¹' Set.range f1 := by
          have hm1_fst : m1 ≫ pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) =
              pullback.fst (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫ f1 := pullback.lift_fst _ _ _
          have hm1_snd : m1 ≫ pullback.snd (P1 F).hom (f2 ≫ (P1 F).hom) =
              pullback.snd (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) := by
            dsimp only [m1]; rw [pullback.lift_snd, Category.comp_id]
          have hp1 : IsPullback (pullback.fst (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom)) m1 f1
              (pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom)) :=
            (IsPullback.of_right
              (by rw [hm1_snd]; exact (IsPullback.of_hasPullback (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom)).flip)
              hm1_fst (IsPullback.of_hasPullback (P1 F).hom (f2 ≫ (P1 F).hom)).flip).flip
          rw [← hp1.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
          have hsurj : Function.Surjective hp1.isoPullback.hom.base :=
            hp1.isoPullback.hom.homeomorph.surjective
          rw [Set.range_eq_univ.mpr hsurj, Set.image_univ]
          exact IsOpenImmersion.range_pullbackSnd f1 _
        have hr2 : Set.range m2 = pullback.snd (P1 F).hom (P1 F).hom ⁻¹' Set.range f2 := by
          have hm2_fst : m2 ≫ pullback.fst (P1 F).hom (P1 F).hom =
              pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) := by
            dsimp only [m2]; rw [pullback.lift_fst, Category.comp_id]
          have hm2_snd : m2 ≫ pullback.snd (P1 F).hom (P1 F).hom =
              pullback.snd (P1 F).hom (f2 ≫ (P1 F).hom) ≫ f2 := pullback.lift_snd _ _ _
          have hp2 : IsPullback (pullback.snd (P1 F).hom (f2 ≫ (P1 F).hom)) m2 f2
              (pullback.snd (P1 F).hom (P1 F).hom) :=
            (IsPullback.of_right
              (by rw [hm2_fst]; exact IsPullback.of_hasPullback (P1 F).hom (f2 ≫ (P1 F).hom))
              hm2_snd (IsPullback.of_hasPullback (P1 F).hom (P1 F).hom)).flip
          rw [← hp2.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
          have hsurj : Function.Surjective hp2.isoPullback.hom.base :=
            hp2.isoPullback.hom.homeomorph.surjective
          rw [Set.range_eq_univ.mpr hsurj, Set.image_univ]
          exact IsOpenImmersion.range_pullbackSnd f2 _
        rw [hr1]
        ext y
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨?_, ?_⟩
          · have hfst : (m2 ≫ pullback.fst (P1 F).hom (P1 F).hom) w =
                pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) w := by
              dsimp only [m2]; rw [pullback.lift_fst, Category.comp_id]
            rw [Scheme.Hom.comp_apply] at hfst
            rw [hfst]; exact hw
          · have hw2 : m2 w ∈ Set.range m2 := ⟨w, rfl⟩
            rw [hr2] at hw2
            exact hw2
        · rintro ⟨hy1, hy2⟩
          have hy2' : y ∈ Set.range m2 := by rw [hr2]; exact hy2
          obtain ⟨w, rfl⟩ := hy2'
          refine ⟨w, ?_, rfl⟩
          have hfst : (m2 ≫ pullback.fst (P1 F).hom (P1 F).hom) w =
              pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) w := by
            dsimp only [m2]; rw [pullback.lift_fst, Category.comp_id]
          rw [Scheme.Hom.comp_apply] at hfst
          rw [← hfst]; exact hy1
      have hzin : (overTensorLeftIsoPullback (P1 F) (P1 F)).hom z ∈
          pullback.fst (P1 F).hom (P1 F).hom ⁻¹'
            Set.range (Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos) ∩
          pullback.snd (P1 F).hom (P1 F).hom ⁻¹'
            Set.range (Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos) := by
        refine ⟨?_, ?_⟩
        · change ((overTensorLeftIsoPullback (P1 F) (P1 F)).hom ≫ pullback.fst (P1 F).hom (P1 F).hom) z ∈
            Set.range (Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos)
          rw [overTensorLeftIsoPullback_hom_fst]; exact h1
        · change ((overTensorLeftIsoPullback (P1 F) (P1 F)).hom ≫ pullback.snd (P1 F).hom (P1 F).hom) z ∈
            Set.range (Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos)
          rw [overTensorLeftIsoPullback_hom_snd]; exact h2
      rw [← hpb] at hzin
      obtain ⟨w, hw⟩ := hzin
      exact ⟨w, by
        dsimp only [p1ProdChart]
        rw [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl⟩
  change segreTau F q ∈ (p1ProdChart F ij).opensRange ↔ _
  rw [hmem_range, ← Scheme.Hom.comp_apply, segreTau_fst,
    ← Scheme.Hom.comp_apply, segreTau_snd]
  have hL := SetLike.ext_iff.mp (segreProj_preimage_basicOpen F false ij.1) q
  have hR := SetLike.ext_iff.mp (segreProj_preimage_basicOpen F true ij.2) q
  change (segreProj F false) q ∈ Proj.basicOpen (P1Graded F) (MvPolynomial.X ij.1) ∧
    (segreProj F true) q ∈ Proj.basicOpen (P1Graded F) (MvPolynomial.X ij.2) ↔ _
  have hLR : ((segreProj F false) q ∈ Proj.basicOpen (P1Graded F) (MvPolynomial.X ij.1) ∧
      (segreProj F true) q ∈ Proj.basicOpen (P1Graded F) (MvPolynomial.X ij.2)) ↔
      (q ∈ Proj.basicOpen (SegreGraded F) (segreGen F (ij.1, 0)) ∨
       q ∈ Proj.basicOpen (SegreGraded F) (segreGen F (ij.1, 1))) ∧
      (q ∈ Proj.basicOpen (SegreGraded F) (segreGen F (0, ij.2)) ∨
       q ∈ Proj.basicOpen (SegreGraded F) (segreGen F (1, ij.2))) :=
    and_congr hL hR
  rw [hLR]
  have hprime := q.isPrime
  have hstep : ∀ a b : Fin 2, segreGen F (ij.1, b) ∉ q.asHomogeneousIdeal →
      segreGen F (a, ij.2) ∉ q.asHomogeneousIdeal →
      segreGen F ij ∉ q.asHomogeneousIdeal := by
    intro a b hb ha hmem
    have hmul_eq : segreGen F (a, ij.2) * segreGen F (ij.1, b) =
        segreGen F ij * segreGen F (a, b) := by
      ext1; dsimp [segreGen]; ring
    have hin : segreGen F (a, ij.2) * segreGen F (ij.1, b) ∈ q.asHomogeneousIdeal.toIdeal := by
      rw [hmul_eq]; exact q.asHomogeneousIdeal.toIdeal.mul_mem_right _ hmem
    exact (hprime.mem_or_mem hin).elim ha hb
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hstep 0 0 h1 h2
    · exact hstep 1 0 h1 h2
    · exact hstep 0 1 h1 h2
    · exact hstep 1 1 h1 h2
  · intro hnot
    rcases ij with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      first
      | exact ⟨Or.inl hnot, Or.inl hnot⟩
      | exact ⟨Or.inl hnot, Or.inr hnot⟩
      | exact ⟨Or.inr hnot, Or.inl hnot⟩
      | exact ⟨Or.inr hnot, Or.inr hnot⟩

private lemma segreTau_isIso (F : Type) [Field F] : IsIso (segreTau F) := by
  have hsup : ⨆ ij : Fin 2 × Fin 2, (p1ProdChart F ij).opensRange = ⊤ := by
    ext z
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    change z ∈ ⨆ ij : Fin 2 × Fin 2, (p1ProdChart F ij).opensRange
    rw [TopologicalSpace.Opens.mem_iSup]
    have hcov : ∀ y : P1Scheme F, ∃ i : Fin 2, y ∈ Proj.basicOpen (P1Graded F) (MvPolynomial.X i) := by
      intro y
      have : y ∈ ⨆ i : Fin 2, Proj.basicOpen (P1Graded F) (MvPolynomial.X i) := by
        rw [Proj.iSup_basicOpen_eq_top (P1Graded F) (fun i : Fin 2 => (MvPolynomial.X i : P1Ring F))
          (p1_irrelevant_le_span F)]
        trivial
      exact TopologicalSpace.Opens.mem_iSup.mp this
    obtain ⟨i, hi⟩ := hcov ((CartesianMonoidalCategory.fst (P1 F) (P1 F)).left z)
    obtain ⟨j, hj⟩ := hcov ((CartesianMonoidalCategory.snd (P1 F) (P1 F)).left z)
    refine ⟨(i, j), ?_⟩
    have := segreTau_preimage_p1ProdChart F (i, j)
    rw [← Proj.opensRange_awayι (P1Graded F) (MvPolynomial.X i) (p1_X_mem_one F i) Nat.one_pos] at hi
    rw [← Proj.opensRange_awayι (P1Graded F) (MvPolynomial.X j) (p1_X_mem_one F j) Nat.one_pos] at hj
    have hpull_mem : ∀ w : (Limits.pullback (P1 F).hom (P1 F).hom : Scheme),
        Limits.pullback.fst (P1 F).hom (P1 F).hom w ∈ Set.range (Proj.awayι (P1Graded F) (MvPolynomial.X i) (p1_X_mem_one F i) Nat.one_pos) →
        Limits.pullback.snd (P1 F).hom (P1 F).hom w ∈ Set.range (Proj.awayι (P1Graded F) (MvPolynomial.X j) (p1_X_mem_one F j) Nat.one_pos) →
        (overTensorLeftIsoPullback (P1 F) (P1 F)).inv w ∈ (p1ProdChart F (i, j)).opensRange := by
      intro w h1 h2
      let f1 := Proj.awayι (P1Graded F) (MvPolynomial.X i) (p1_X_mem_one F i) Nat.one_pos
      let f2 := Proj.awayι (P1Graded F) (MvPolynomial.X j) (p1_X_mem_one F j) Nat.one_pos
      let m1 := pullback.map (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) (P1 F).hom (f2 ≫ (P1 F).hom)
        f1 (𝟙 _) (𝟙 _) (by simp) (by simp)
      let m2 := pullback.map (P1 F).hom (f2 ≫ (P1 F).hom) (P1 F).hom (P1 F).hom
        (𝟙 _) f2 (𝟙 _) (by simp) (by simp)
      have hm2_fst : m2 ≫ pullback.fst (P1 F).hom (P1 F).hom =
          pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) := by
        dsimp only [m2]; rw [pullback.lift_fst, Category.comp_id]
      have hm2_snd : m2 ≫ pullback.snd (P1 F).hom (P1 F).hom =
          pullback.snd (P1 F).hom (f2 ≫ (P1 F).hom) ≫ f2 := pullback.lift_snd _ _ _
      have hp2 : IsPullback (pullback.snd (P1 F).hom (f2 ≫ (P1 F).hom)) m2 f2
          (pullback.snd (P1 F).hom (P1 F).hom) :=
        (IsPullback.of_right
          (by rw [hm2_fst]; exact IsPullback.of_hasPullback (P1 F).hom (f2 ≫ (P1 F).hom))
          hm2_snd (IsPullback.of_hasPullback (P1 F).hom (P1 F).hom)).flip
      have hr2 : Set.range m2 = pullback.snd (P1 F).hom (P1 F).hom ⁻¹' Set.range f2 := by
        rw [← hp2.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
        have hsurj : Function.Surjective hp2.isoPullback.hom :=
          hp2.isoPullback.hom.homeomorph.surjective
        rw [Set.range_eq_univ.mpr hsurj, Set.image_univ]
        exact IsOpenImmersion.range_pullbackSnd f2 _
      obtain ⟨w2, hw2⟩ := (Set.ext_iff.mp hr2 _).mpr h2
      have hm1_fst : m1 ≫ pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) =
          pullback.fst (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫ f1 := pullback.lift_fst _ _ _
      have hm1_snd : m1 ≫ pullback.snd (P1 F).hom (f2 ≫ (P1 F).hom) =
          pullback.snd (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) := by
        dsimp only [m1]; rw [pullback.lift_snd, Category.comp_id]
      have hp1 : IsPullback (pullback.fst (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom)) m1 f1
          (pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom)) :=
        (IsPullback.of_right
          (by rw [hm1_snd]; exact (IsPullback.of_hasPullback (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom)).flip)
          hm1_fst (IsPullback.of_hasPullback (P1 F).hom (f2 ≫ (P1 F).hom)).flip).flip
      have hr1 : Set.range m1 = pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) ⁻¹' Set.range f1 := by
        rw [← hp1.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
        have hsurj : Function.Surjective hp1.isoPullback.hom :=
          hp1.isoPullback.hom.homeomorph.surjective
        rw [Set.range_eq_univ.mpr hsurj, Set.image_univ]
        exact IsOpenImmersion.range_pullbackSnd f1 _
      have hw2_fst : pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) w2 ∈ Set.range f1 := by
        have : m2 ≫ pullback.fst (P1 F).hom (P1 F).hom = pullback.fst (P1 F).hom (f2 ≫ (P1 F).hom) := by
          dsimp only [m2, pullback.map]; rw [pullback.lift_fst, Category.comp_id]
        rw [← congrArg (fun m => m w2) this, Scheme.Hom.comp_apply, hw2]
        exact h1
      obtain ⟨w1, hw1⟩ := (Set.ext_iff.mp hr1 _).mpr hw2_fst
      refine ⟨w1, ?_⟩
      have hcomp : pullback.map (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) (P1 F).hom (P1 F).hom
          f1 f2 (𝟙 _) (by simp) (by simp) = m1 ≫ m2 := by
        apply pullback.hom_ext
        · dsimp only [m1, m2]
          rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
          simp only [Category.comp_id]
          rw [pullback.lift_fst]
        · dsimp only [m1, m2]
          rw [pullback.lift_snd, Category.assoc, pullback.lift_snd,
            pullback.lift_snd_assoc]
          simp only [Category.comp_id]
      dsimp [p1ProdChart]
      refine congrArg (overTensorLeftIsoPullback (P1 F) (P1 F)).inv ?_
      change (pullback.map (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) (P1 F).hom (P1 F).hom
          f1 f2 (𝟙 _) (by simp) (by simp)) w1 = w
      rw [hcomp]
      exact (Scheme.Hom.comp_apply m1 m2 w1).trans (by rw [hw1, hw2])
    have hz := hpull_mem ((overTensorLeftIsoPullback (P1 F) (P1 F)).hom z)
      (by
        change ((overTensorLeftIsoPullback (P1 F) (P1 F)).hom ≫
          pullback.fst (P1 F).hom (P1 F).hom) z ∈ _
        rw [overTensorLeftIsoPullback_hom_fst]; exact hi)
      (by
        change ((overTensorLeftIsoPullback (P1 F) (P1 F)).hom ≫
          pullback.snd (P1 F).hom (P1 F).hom) z ∈ _
        rw [overTensorLeftIsoPullback_hom_snd]; exact hj)
    simpa [← Scheme.Hom.comp_apply] using hz
  change MorphismProperty.isomorphisms Scheme (segreTau F)
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _ hsup]
  intro ij
  let e_tgt := IsOpenImmersion.isoOfRangeEq (p1ProdChart F ij) (p1ProdChart F ij).opensRange.ι
    (by rw [Scheme.Opens.range_ι]; rfl)
  let e_src := IsOpenImmersion.isoOfRangeEq
    (Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos)
    (segreTau F ⁻¹ᵁ (p1ProdChart F ij).opensRange).ι
    (by
      rw [segreTau_preimage_p1ProdChart, Scheme.Opens.range_ι]
      exact congrArg SetLike.coe (Proj.opensRange_awayι (SegreGraded F) (segreGen F ij)
        (segreGen_mem_one F ij) Nat.one_pos))
  let e1 := (p1_away_X_equiv_aux F ij.1).choose
  let e2 := (p1_away_X_equiv_aux F ij.2).choose
  let f1 := Proj.awayι (P1Graded F) (MvPolynomial.X ij.1) (p1_X_mem_one F ij.1) Nat.one_pos
  let f2 := Proj.awayι (P1Graded F) (MvPolynomial.X ij.2) (p1_X_mem_one F ij.2) Nat.one_pos
  let h1 : Spec.map e1.symm.toCommRingCatIso.inv ≫ f1 ≫ (P1 F).hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F))) := by
    dsimp [f1, P1, P1ToSpec]
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom]
    exact (p1_away_X_equiv_aux F ij.1).choose_spec.1 a
  let h2 : Spec.map e2.symm.toCommRingCatIso.inv ≫ f2 ≫ (P1 F).hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F))) := by
    dsimp [f2, P1, P1ToSpec]
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom]
    exact (p1_away_X_equiv_aux F ij.2).choose_spec.1 a
  let pb_map : pullback (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F))))
      (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F)))) ⟶
      pullback (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) :=
    pullback.map _ _ (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom)
      (Spec.map e1.symm.toCommRingCatIso.inv)
      (Spec.map e2.symm.toCommRingCatIso.inv)
      (𝟙 _) (by rw [Category.comp_id]; exact h1.symm) (by rw [Category.comp_id]; exact h2.symm)
  haveI : IsIso pb_map := by
    let pb_inv : pullback (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ⟶
        pullback (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F))))
          (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F)))) :=
      pullback.map _ _ _ _
        (Spec.map e1.symm.toCommRingCatIso.hom)
        (Spec.map e2.symm.toCommRingCatIso.hom)
        (𝟙 _)
        (by rw [Category.comp_id, ← h1, ← Category.assoc, ← Spec.map_comp,
              Iso.inv_hom_id, Spec.map_id, Category.id_comp])
        (by rw [Category.comp_id, ← h2, ← Category.assoc, ← Spec.map_comp,
              Iso.inv_hom_id, Spec.map_id, Category.id_comp])
    refine ⟨pb_inv, ?_, ?_⟩ <;> apply pullback.hom_ext <;>
      simp only [pb_map, pb_inv, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, ← Spec.map_comp,
        Iso.inv_hom_id, Iso.hom_inv_id, Spec.map_id, Category.id_comp, Category.comp_id]
  let e_chart_pb : pullback (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≅
      Spec (CommRingCat.of (TensorProduct F (Polynomial F) (Polynomial F))) :=
    (asIso pb_map).symm ≪≫ pullbackSpecIso F (Polynomial F) (Polynomial F)
  let tenFwd : TensorProduct F (Polynomial F) (Polynomial F) →ₐ[F] MvPolynomial (Fin 2) F :=
    Algebra.TensorProduct.lift
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F))
      (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F))
      (fun _ _ => Commute.all _ _)
  let tenInv : MvPolynomial (Fin 2) F →ₐ[F] TensorProduct F (Polynomial F) (Polynomial F) :=
    MvPolynomial.aeval (fun k : Fin 2 =>
      if k = 0 then
        Algebra.TensorProduct.includeLeft (R := F) (S := F) (A := Polynomial F) (B := Polynomial F)
          Polynomial.X
      else
        Algebra.TensorProduct.includeRight (R := F) (A := Polynomial F) (B := Polynomial F)
          Polynomial.X)
  let tenEquiv : TensorProduct F (Polynomial F) (Polynomial F) ≃ₐ[F] MvPolynomial (Fin 2) F :=
    AlgEquiv.ofAlgHom tenFwd tenInv
      (MvPolynomial.algHom_ext fun k => by
        fin_cases k
        · simp [tenFwd, tenInv, Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.lift_tmul]
        · simp [tenFwd, tenInv, show (1 : Fin 2) ≠ 0 by decide,
            Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul])
      (Algebra.TensorProduct.ext
        (Polynomial.algHom_ext (by
          simp [tenFwd, tenInv, Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.lift_tmul]))
        (Polynomial.algHom_ext (by
          simp [tenFwd, tenInv, show (1 : Fin 2) ≠ 0 by decide,
            Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul])))
  have hcomp_iso : e_src.hom ≫ (segreTau F ∣_ (p1ProdChart F ij).opensRange) ≫
      e_tgt.inv ≫ e_chart_pb.hom =
      Spec.map (CommRingCat.ofHom tenEquiv.toRingHom ≫ (segreChartIso F ij).inv) := by
    apply (cancel_mono (pullbackSpecIso F (Polynomial F) (Polynomial F)).inv).mp
    have hpb_eq : e_src.hom ≫ (segreTau F ∣_ (p1ProdChart F ij).opensRange) ≫
        e_tgt.inv ≫ e_chart_pb.hom ≫ (pullbackSpecIso F (Polynomial F) (Polynomial F)).inv =
        Spec.map (CommRingCat.ofHom tenEquiv.toRingHom ≫ (segreChartIso F ij).inv) ≫
          (pullbackSpecIso F (Polynomial F) (Polynomial F)).inv := by
      have hfac_src : e_src.hom ≫ (segreTau F ∣_ (p1ProdChart F ij).opensRange) ≫
          e_tgt.inv ≫ p1ProdChart F ij =
          Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos ≫ segreTau F := by
        simp [e_src, e_tgt]
      -- Verify equality via the two pullback projections
      have hproj_fst : (e_src.hom ≫ (segreTau F ∣_ (p1ProdChart F ij).opensRange) ≫
          e_tgt.inv ≫ e_chart_pb.hom ≫ (pullbackSpecIso F (Polynomial F) (Polynomial F)).inv) ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F))))
            (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F)))) =
          Spec.map (CommRingCat.ofHom
            (((segreChartEquiv F ij).symm.toRingHom.comp tenEquiv.toRingHom).comp
              Algebra.TensorProduct.includeLeftRingHom)) := by
        have hcomp_eq : e_chart_pb.hom ≫
            (pullbackSpecIso F (Polynomial F) (Polynomial F)).inv ≫
            pullback.fst _ _ =
            pullback.fst (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫
              Spec.map (CommRingCat.ofHom e1.symm.toRingHom) := by
          dsimp only [e_chart_pb, Iso.trans_hom, Iso.symm_hom, asIso_inv]
          rw [Category.assoc, Iso.hom_inv_id_assoc, ← cancel_epi pb_map,
            IsIso.hom_inv_id_assoc]
          dsimp only [pb_map]
          rw [pullback.lift_fst_assoc, Category.assoc, ← Spec.map_comp,
            show CommRingCat.ofHom e1.symm.toRingHom ≫ e1.symm.toCommRingCatIso.inv = 𝟙 _ from
              e1.symm.toCommRingCatIso.hom_inv_id,
            Spec.map_id, Category.comp_id]
        simp only [Category.assoc]
        rw [hcomp_eq]
        haveI : IsIso (Spec.map (CommRingCat.ofHom e1.toRingHom)) :=
          show IsIso (Spec.map e1.symm.toCommRingCatIso.inv) from inferInstance
        haveI : Mono (Spec.map (CommRingCat.ofHom e1.toRingHom) ≫ f1) := mono_comp _ _
        rw [← cancel_mono (Spec.map (CommRingCat.ofHom e1.toRingHom) ≫ f1)]
        have hleft : e_src.hom ≫ (segreTau F ∣_ (p1ProdChart F ij).opensRange) ≫
            e_tgt.inv ≫ pullback.fst (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫
            Spec.map (CommRingCat.ofHom e1.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom e1.toRingHom) ≫ f1 =
            Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos ≫ segreProj F false := by
          rw [← Spec.map_comp_assoc, show CommRingCat.ofHom e1.toRingHom ≫
              CommRingCat.ofHom e1.symm.toRingHom = 𝟙 _ by ext; simp, Spec.map_id, Category.id_comp]
          have : p1ProdChart F ij ≫ (CartesianMonoidalCategory.fst (P1 F) (P1 F)).left =
              pullback.fst (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫ f1 := by
            rw [show p1ProdChart F ij =
                pullback.map (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) (P1 F).hom (P1 F).hom
                  f1 f2 (𝟙 _) (by simp) (by simp) ≫
                  (overTensorLeftIsoPullback (P1 F) (P1 F)).inv from rfl,
              Category.assoc, overTensorLeftIsoPullback_inv_fst]
            dsimp only [pullback.map]
            rw [pullback.lift_fst]
          rw [← this, reassoc_of% hfac_src, segreTau_fst]
        simp only [Category.assoc] at hleft ⊢
        rw [hleft, segreProj_awayι]
        dsimp [segreProjChart]
        rw [← Spec.map_comp_assoc]
        refine congrArg (· ≫ f1) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => ?_)))
        exact congrArg (segreChartEquiv F ij).symm (by
          change Polynomial.eval₂RingHom MvPolynomial.C (if false = true then MvPolynomial.X 1 else MvPolynomial.X 0) (e1 z) =
            tenFwd (Algebra.TensorProduct.includeLeft (R := F) (S := F) (A := Polynomial F) (B := Polynomial F) (e1 z))
          dsimp only [tenFwd]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.lift_tmul, map_one, mul_one, Polynomial.aeval_def,
            MvPolynomial.algebraMap_eq]
          rfl)
      have hproj_snd : (e_src.hom ≫ (segreTau F ∣_ (p1ProdChart F ij).opensRange) ≫
          e_tgt.inv ≫ e_chart_pb.hom ≫ (pullbackSpecIso F (Polynomial F) (Polynomial F)).inv) ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F))))
            (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F)))) =
          Spec.map (CommRingCat.ofHom
            (((segreChartEquiv F ij).symm.toRingHom.comp tenEquiv.toRingHom).comp
              (Algebra.TensorProduct.includeRight (R := F) (A := Polynomial F)
                (B := Polynomial F)).toRingHom)) := by
        have hcomp_eq : e_chart_pb.hom ≫
            (pullbackSpecIso F (Polynomial F) (Polynomial F)).inv ≫
            pullback.snd _ _ =
            pullback.snd (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫
              Spec.map (CommRingCat.ofHom e2.symm.toRingHom) := by
          dsimp only [e_chart_pb, Iso.trans_hom, Iso.symm_hom, asIso_inv]
          rw [Category.assoc, Iso.hom_inv_id_assoc, ← cancel_epi pb_map,
            IsIso.hom_inv_id_assoc]
          dsimp only [pb_map]
          rw [pullback.lift_snd_assoc, Category.assoc, ← Spec.map_comp,
            show CommRingCat.ofHom e2.symm.toRingHom ≫ e2.symm.toCommRingCatIso.inv = 𝟙 _ from
              e2.symm.toCommRingCatIso.hom_inv_id,
            Spec.map_id, Category.comp_id]
        simp only [Category.assoc]
        rw [hcomp_eq]
        haveI : IsIso (Spec.map (CommRingCat.ofHom e2.toRingHom)) :=
          show IsIso (Spec.map e2.symm.toCommRingCatIso.inv) from inferInstance
        haveI : Mono (Spec.map (CommRingCat.ofHom e2.toRingHom) ≫ f2) := mono_comp _ _
        rw [← cancel_mono (Spec.map (CommRingCat.ofHom e2.toRingHom) ≫ f2)]
        have hleft : e_src.hom ≫ (segreTau F ∣_ (p1ProdChart F ij).opensRange) ≫
            e_tgt.inv ≫ pullback.snd (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫
            Spec.map (CommRingCat.ofHom e2.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom e2.toRingHom) ≫ f2 =
            Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos ≫ segreProj F true := by
          rw [← Spec.map_comp_assoc, show CommRingCat.ofHom e2.toRingHom ≫
              CommRingCat.ofHom e2.symm.toRingHom = 𝟙 _ by ext; simp, Spec.map_id, Category.id_comp]
          have : p1ProdChart F ij ≫ (CartesianMonoidalCategory.snd (P1 F) (P1 F)).left =
              pullback.snd (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) ≫ f2 := by
            rw [show p1ProdChart F ij =
                pullback.map (f1 ≫ (P1 F).hom) (f2 ≫ (P1 F).hom) (P1 F).hom (P1 F).hom
                  f1 f2 (𝟙 _) (by simp) (by simp) ≫
                  (overTensorLeftIsoPullback (P1 F) (P1 F)).inv from rfl,
              Category.assoc, overTensorLeftIsoPullback_inv_snd]
            dsimp only [pullback.map]
            rw [pullback.lift_snd]
          rw [← this, reassoc_of% hfac_src, segreTau_snd]
        simp only [Category.assoc] at hleft ⊢
        rw [hleft, segreProj_awayι]
        dsimp [segreProjChart]
        rw [← Spec.map_comp_assoc]
        refine congrArg (· ≫ f2) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => ?_)))
        exact congrArg (segreChartEquiv F ij).symm (by
          change Polynomial.eval₂RingHom MvPolynomial.C (if true = true then MvPolynomial.X 1 else MvPolynomial.X 0) (e2 z) =
            tenFwd (Algebra.TensorProduct.includeRight (R := F) (A := Polynomial F) (B := Polynomial F) (e2 z))
          dsimp only [tenFwd]
          simp only [↓reduceIte]
          rw [Algebra.TensorProduct.includeRight_apply,
            Algebra.TensorProduct.lift_tmul, map_one, one_mul, Polynomial.aeval_def,
            MvPolynomial.algebraMap_eq]
          rfl)
      apply pullback.hom_ext
      · rw [Category.assoc (Spec.map _), pullbackSpecIso_inv_fst, ← Spec.map_comp]
        simpa [Category.assoc, CommRingCat.ofHom_comp, RingHom.comp_assoc,
          show (segreChartIso F ij).inv =
            CommRingCat.ofHom (segreChartEquiv F ij).symm.toRingHom from rfl] using hproj_fst
      · rw [Category.assoc (Spec.map _), pullbackSpecIso_inv_snd, ← Spec.map_comp]
        simpa [Category.assoc, CommRingCat.ofHom_comp, RingHom.comp_assoc,
          show (segreChartIso F ij).inv =
            CommRingCat.ofHom (segreChartEquiv F ij).symm.toRingHom from rfl] using hproj_snd
    simpa [Category.assoc] using hpb_eq
  haveI : IsIso (Spec.map (CommRingCat.ofHom tenEquiv.toRingHom ≫ (segreChartIso F ij).inv)) := by
    haveI : IsIso (CommRingCat.ofHom tenEquiv.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr tenEquiv.bijective
    infer_instance
  rw [← hcomp_iso] at this
  haveI : IsIso ((segreTau F ∣_ (p1ProdChart F ij).opensRange) ≫ e_tgt.inv ≫ e_chart_pb.hom) :=
    IsIso.of_isIso_comp_left e_src.hom _
  exact IsIso.of_isIso_comp_right (segreTau F ∣_ (p1ProdChart F ij).opensRange) (e_tgt.inv ≫ e_chart_pb.hom)

private lemma segreTau_over (F : Type) [Field F] :
    segreTau F ≫ (P1 F ⊗ P1 F).hom = segreToSpec F := by
  have : segreTau F ≫ (P1 F ⊗ P1 F).hom =
      segreTau F ≫ (CartesianMonoidalCategory.fst (P1 F) (P1 F)).left ≫ (P1 F).hom := by
    rw [Over.w]
  rw [this, ← Category.assoc, segreTau_fst, segreProj_over]

private def segreBasePoint (F : Type) [Field F] :
    Spec (CommRingCat.of F) ⟶ SegreQ F :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ => (0 : F)))) ≫
    Spec.map (segreChartIso F (0, 0)).hom ≫
    Proj.awayι (SegreGraded F) (segreGen F (0, 0)) (segreGen_mem_one F (0, 0)) Nat.one_pos

private lemma segreBasePoint_over (F : Type) [Field F] :
    segreBasePoint F ≫ segreToSpec F = 𝟙 (Spec (CommRingCat.of F)) := by
  dsimp [segreBasePoint, segreToSpec]
  rw [Category.assoc, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  let fz : CommRingCat.of ↥(SegreGraded F 0) ⟶
      CommRingCat.of (HomogeneousLocalization.Away (SegreGraded F) (segreGen F (0, 0))) :=
    CommRingCat.ofHom
      { toFun := HomogeneousLocalization.fromZeroRingHom (SegreGraded F)
          (Submonoid.powers (segreGen F (0, 0)))
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _ }
  have : ((CommRingCat.ofHom (segreDegZeroEquiv F).toRingHom ≫ fz) ≫
      (segreChartIso F (0, 0)).hom) ≫
      CommRingCat.ofHom (MvPolynomial.eval (fun _ => (0 : F))) = 𝟙 (CommRingCat.of F) := by
    apply CommRingCat.hom_ext
    ext a
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.id_apply]
    change MvPolynomial.eval (fun _ => (0 : F))
      ((segreChartEquiv F (0, 0)) (HomogeneousLocalization.fromZeroRingHom (SegreGraded F)
        (Submonoid.powers (segreGen F (0, 0))) (segreDegZeroEquiv F a))) = a
    rw [segreChartEquiv_fromZero, MvPolynomial.eval_C]
  change Spec.map (((CommRingCat.ofHom (segreDegZeroEquiv F).toRingHom ≫ fz) ≫
      (segreChartIso F (0, 0)).hom) ≫
      CommRingCat.ofHom (MvPolynomial.eval (fun _ => (0 : F)))) = 𝟙 (Spec (CommRingCat.of F))
  rw [this, Spec.map_id]

set_option maxHeartbeats 800000 in
private lemma segreBasePoint_on_diag (F : Type) [Field F] :
    segreBasePoint F ≫ segreTau F =
      (Spec.map (CommRingCat.ofHom
        ((Polynomial.evalRingHom (0 : F)).comp (p1_away_X_equiv_aux F 0).choose.toRingHom)) ≫
        Proj.awayι (P1Graded F) (MvPolynomial.X 0) (p1_X_mem_one F 0) Nat.one_pos) ≫
      (CartesianMonoidalCategory.lift (𝟙 (P1 F)) (𝟙 (P1 F))).left := by
  let p1_pt := Spec.map (CommRingCat.ofHom
    ((Polynomial.evalRingHom (0 : F)).comp (p1_away_X_equiv_aux F 0).choose.toRingHom)) ≫
    Proj.awayι (P1Graded F) (MvPolynomial.X 0) (p1_X_mem_one F 0) Nat.one_pos
  have hside : ∀ side : Bool, segreBasePoint F ≫ segreProj F side = p1_pt := by
    intro side
    dsimp [segreBasePoint]
    rw [Category.assoc, Category.assoc, segreProj_awayι]
    dsimp [segreProjChart, p1_pt]
    cases side
    · rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      refine congrArg (· ≫ Proj.awayι (P1Graded F) (MvPolynomial.X 0) (p1_X_mem_one F 0) Nat.one_pos)
        (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => ?_)))
      change MvPolynomial.eval (fun _ => (0 : F))
        ((segreChartEquiv F (0, 0)) (segreProjRingHom F false (0, 0) z)) =
        Polynomial.eval (0 : F) ((p1_away_X_equiv_aux F 0).choose z)
      have hred : (segreChartEquiv F (0, 0)) (segreProjRingHom F false (0, 0) z) =
          Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F) (MvPolynomial.X 0)
            ((p1_away_X_equiv_aux F 0).choose z) :=
        (segreChartEquiv F (0, 0)).apply_symm_apply _
      rw [hred]
      induction (p1_away_X_equiv_aux F 0).choose z using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.eval₂_add, map_add, ha, hb, Polynomial.eval_add]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow, MvPolynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        simp
    · rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      refine congrArg (· ≫ Proj.awayι (P1Graded F) (MvPolynomial.X 0) (p1_X_mem_one F 0) Nat.one_pos)
        (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => ?_)))
      change MvPolynomial.eval (fun _ => (0 : F))
        ((segreChartEquiv F (0, 0)) (segreProjRingHom F true (0, 0) z)) =
        Polynomial.eval (0 : F) ((p1_away_X_equiv_aux F 0).choose z)
      have hred : (segreChartEquiv F (0, 0)) (segreProjRingHom F true (0, 0) z) =
          Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F) (MvPolynomial.X 1)
            ((p1_away_X_equiv_aux F 0).choose z) :=
        (segreChartEquiv F (0, 0)).apply_symm_apply _
      rw [hred]
      induction (p1_away_X_equiv_aux F 0).choose z using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.eval₂_add, map_add, ha, hb, Polynomial.eval_add]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow, MvPolynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        simp
  apply (cancel_mono (overTensorLeftIsoPullback (P1 F) (P1 F)).hom).mp
  apply pullback.hom_ext
  · have h1 : (segreBasePoint F ≫ segreTau F) ≫
        (CartesianMonoidalCategory.fst (P1 F) (P1 F)).left = p1_pt := by
      rw [Category.assoc, segreTau_fst, hside false]
    have h2 : (p1_pt ≫ (CartesianMonoidalCategory.lift (𝟙 (P1 F)) (𝟙 (P1 F))).left) ≫
        (CartesianMonoidalCategory.fst (P1 F) (P1 F)).left = p1_pt := by
      rw [Category.assoc, ← Over.comp_left, CartesianMonoidalCategory.lift_fst]; simp
    rw [Category.assoc, Category.assoc, overTensorLeftIsoPullback_hom_fst,
      Category.assoc, Category.assoc, overTensorLeftIsoPullback_hom_fst,
      ← Category.assoc, h1, ← Category.assoc, h2]
  · have h1 : (segreBasePoint F ≫ segreTau F) ≫
        (CartesianMonoidalCategory.snd (P1 F) (P1 F)).left = p1_pt := by
      rw [Category.assoc, segreTau_snd, hside true]
    have h2 : (p1_pt ≫ (CartesianMonoidalCategory.lift (𝟙 (P1 F)) (𝟙 (P1 F))).left) ≫
        (CartesianMonoidalCategory.snd (P1 F) (P1 F)).left = p1_pt := by
      rw [Category.assoc, ← Over.comp_left, CartesianMonoidalCategory.lift_snd]; simp
    rw [Category.assoc, Category.assoc, overTensorLeftIsoPullback_hom_snd,
      Category.assoc, Category.assoc, overTensorLeftIsoPullback_hom_snd,
      ← Category.assoc, h1, ← Category.assoc, h2]

private lemma segreDelta_zero_in_diag_chart {F : Type} [Field F]
    (q : SegreQ F) (hq : q ∉ Proj.basicOpen (SegreGraded F) (segreDelta F)) :
    ∃ i : Fin 2, q ∈ Proj.basicOpen (SegreGraded F) (segreGen F (i, i)) := by
  have hdelta_mem : segreDelta F ∈ q.asHomogeneousIdeal := by
    by_contra hnot; exact hq hnot
  have hcov : q ∈ ⨆ ij : Fin 2 × Fin 2, Proj.basicOpen (SegreGraded F) (segreGen F ij) := by
    rw [Proj.iSup_basicOpen_eq_top (SegreGraded F) (segreGen F) (segre_irrelevant_le_span F)]
    trivial
  obtain ⟨⟨i, j⟩, hij⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
  by_cases h : i = j
  · subst h; exact ⟨i, hij⟩
  · have hnot01 : segreGen F (0, 1) ∉ q.asHomogeneousIdeal ∧ segreGen F (1, 0) ∉ q.asHomogeneousIdeal := by
      have h01 : segreGen F (0, 1) - segreGen F (1, 0) ∈ q.asHomogeneousIdeal := hdelta_mem
      fin_cases i <;> fin_cases j <;> simp at h
      · exact ⟨hij, fun hm => hij (by simpa using q.asHomogeneousIdeal.toIdeal.add_mem h01 hm)⟩
      · exact ⟨fun hm => hij (by simpa using q.asHomogeneousIdeal.toIdeal.sub_mem hm h01), hij⟩
    have hmul_not : segreGen F (0, 0) * segreGen F (1, 1) ∉ q.asHomogeneousIdeal.toIdeal := by
      have hrel : segreGen F (0, 0) * segreGen F (1, 1) = segreGen F (0, 1) * segreGen F (1, 0) := by
        ext1; dsimp [segreGen]; ring
      rw [hrel]
      intro hm
      exact (q.isPrime.mem_or_mem hm).elim hnot01.1 hnot01.2
    exact ⟨0, fun hm => hmul_not (q.asHomogeneousIdeal.toIdeal.mul_mem_right _ hm)⟩

set_option maxHeartbeats 800000 in
private lemma segreDelta_zero_apply_eq {F : Type} [Field F]
    {B : CommGrp (Space F)} (f : P1 F ⊗ P1 F ⟶ B.X) (hf : ZeroOnDiagonal f)
    (q : SegreQ F) (hq : q ∉ Proj.basicOpen (SegreGraded F) (segreDelta F)) :
    (segreTau F ≫ f.left) q = (MonObj.one (X := B.X)).left (IsLocalRing.closedPoint F) := by
  obtain ⟨i, hi⟩ := segreDelta_zero_in_diag_chart q hq
  rw [← Proj.opensRange_awayι (SegreGraded F) (segreGen F (i, i))
    (segreGen_mem_one F (i, i)) Nat.one_pos] at hi
  obtain ⟨u, rfl⟩ := hi
  have hdelta_mem : segreDelta F ∈
      ((Proj.awayι (SegreGraded F) (segreGen F (i, i)) (segreGen_mem_one F (i, i)) Nat.one_pos) u).asHomogeneousIdeal := by
    by_contra hnot; exact hq hnot
  have hpre_delta := Proj.awayι_preimage_basicOpen (SegreGraded F)
    (segreGen_mem_one F (i, i)) Nat.one_pos (segreDelta_mem_one F) Nat.one_pos
  have hnot_u : HomogeneousLocalization.Away.isLocalizationElem (segreGen_mem_one F (i, i))
      (segreDelta_mem_one F) ∈ u.asIdeal := by
    by_contra hnot
    exact hq ((SetLike.ext_iff.mp hpre_delta u).mpr hnot)
  let eS := segreChartEquiv F (i, i)
  let δ_poly : MvPolynomial (Fin 2) F :=
    eS (HomogeneousLocalization.Away.isLocalizationElem
      (segreGen_mem_one F (i, i)) (segreDelta_mem_one F))
  let p : PrimeSpectrum (MvPolynomial (Fin 2) F) := PrimeSpectrum.comap eS.symm.toRingHom u
  have hδ_in_p : δ_poly ∈ p.asIdeal := by
    change eS.symm δ_poly ∈ u.asIdeal
    simpa [δ_poly] using hnot_u
  let ψ_res : MvPolynomial (Fin 2) F →+* p.asIdeal.ResidueField :=
    (algebraMap (MvPolynomial (Fin 2) F ⧸ p.asIdeal) p.asIdeal.ResidueField).comp
      (Ideal.Quotient.mk p.asIdeal)
  have hxy : ψ_res (MvPolynomial.X 0) = ψ_res (MvPolynomial.X 1) := by
    have hδ_loc : HomogeneousLocalization.Away.isLocalizationElem
        (segreGen_mem_one F (i, i)) (segreDelta_mem_one F) =
        HomogeneousLocalization.Away.mk (SegreGraded F) (segreGen_mem_one F (i, i)) 1
          (segreDelta F) (by rw [one_nsmul]; exact segreDelta_mem_one F) := by
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
    have hδ_eq : δ_poly = if i = 0 then MvPolynomial.X 1 - MvPolynomial.X 0
        else MvPolynomial.X 0 - MvPolynomial.X 1 := by
      dsimp only [δ_poly, eS]
      rw [hδ_loc, segreChartEquiv_away_mk F (i, i) (segreDelta F) (segreDelta_mem_one F)]
      fin_cases i <;> simp [segreEvalChart, segreDelta, segreGen]
    have h0 : ψ_res δ_poly = 0 := by
      change (algebraMap (MvPolynomial (Fin 2) F ⧸ p.asIdeal) p.asIdeal.ResidueField)
        (Ideal.Quotient.mk p.asIdeal δ_poly) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hδ_in_p, map_zero]
    rw [hδ_eq] at h0
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, map_sub, sub_eq_zero] at h0; exact h0.symm
    · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, map_sub, sub_eq_zero] at h0
      exact h0
  let q_pt : Spec (CommRingCat.of p.asIdeal.ResidueField) ⟶ SegreQ F :=
    Spec.map (CommRingCat.ofHom ψ_res) ≫
      Spec.map (segreChartIso F (i, i)).hom ≫
      Proj.awayι (SegreGraded F) (segreGen F (i, i)) (segreGen_mem_one F (i, i)) Nat.one_pos
  have hpt_apply : q_pt (IsLocalRing.closedPoint p.asIdeal.ResidueField) =
      Proj.awayι (SegreGraded F) (segreGen F (i, i)) (segreGen_mem_one F (i, i)) Nat.one_pos u := by
    change (Proj.awayι (SegreGraded F) (segreGen F (i, i)) (segreGen_mem_one F (i, i)) Nat.one_pos)
      ((Spec.map (segreChartIso F (i, i)).hom)
        ((Spec.map (CommRingCat.ofHom ψ_res))
          (IsLocalRing.closedPoint p.asIdeal.ResidueField))) =
      Proj.awayι (SegreGraded F) (segreGen F (i, i)) (segreGen_mem_one F (i, i)) Nat.one_pos u
    congr 1
    apply PrimeSpectrum.ext
    ext z
    change ψ_res (eS z) ∈ (IsLocalRing.closedPoint p.asIdeal.ResidueField).asIdeal ↔ z ∈ u.asIdeal
    have hker : ∀ w : MvPolynomial (Fin 2) F, ψ_res w = 0 ↔ w ∈ p.asIdeal := by
      intro w
      change (algebraMap (MvPolynomial (Fin 2) F ⧸ p.asIdeal) p.asIdeal.ResidueField)
        (Ideal.Quotient.mk p.asIdeal w) = 0 ↔ w ∈ p.asIdeal
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ _),
        Ideal.Quotient.eq_zero_iff_mem]
    change ψ_res (eS z) ∈ IsLocalRing.maximalIdeal p.asIdeal.ResidueField ↔ z ∈ u.asIdeal
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    exact (hker (eS z)).trans (by change eS.symm (eS z) ∈ u.asIdeal ↔ _; simp)
  have hproj_eq : q_pt ≫ segreProj F false = q_pt ≫ segreProj F true := by
    dsimp only [q_pt]
    rw [Category.assoc, Category.assoc, segreProj_awayι,
      Category.assoc, Category.assoc, segreProj_awayι]
    dsimp [segreProjChart]
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    refine congrArg (· ≫ Proj.awayι (P1Graded F) (MvPolynomial.X i) (p1_X_mem_one F i) Nat.one_pos)
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => ?_)))
    dsimp only [segreProjRingHom, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.coe_comp, Function.comp_apply]
    change ψ_res (eS (eS.symm (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0)
        ((p1_away_X_equiv_aux F i).choose z)))) =
      ψ_res (eS (eS.symm (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1)
        ((p1_away_X_equiv_aux F i).choose z))))
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    let eP1 := (p1_away_X_equiv_aux F i).choose
    induction eP1 z using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, map_add, ha, hb, Polynomial.eval₂_add, map_add]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_mul, map_pow, map_pow, hxy]
  have htau_diag : q_pt ≫ segreTau F =
      (q_pt ≫ segreProj F false) ≫ (CartesianMonoidalCategory.lift (𝟙 (P1 F)) (𝟙 (P1 F))).left := by
    apply (cancel_mono (overTensorLeftIsoPullback (P1 F) (P1 F)).hom).mp
    apply pullback.hom_ext
    · have h1 : q_pt ≫ segreTau F ≫ (CartesianMonoidalCategory.fst (P1 F) (P1 F)).left =
          q_pt ≫ segreProj F false := by rw [segreTau_fst]
      have h2 : q_pt ≫ segreProj F false ≫
          (CartesianMonoidalCategory.lift (𝟙 (P1 F)) (𝟙 (P1 F))).left ≫
          (CartesianMonoidalCategory.fst (P1 F) (P1 F)).left = q_pt ≫ segreProj F false := by
        rw [← Over.comp_left, CartesianMonoidalCategory.lift_fst]; simp
      simp only [Category.assoc, overTensorLeftIsoPullback_hom_fst, h1, h2]
    · have h1 : q_pt ≫ segreTau F ≫ (CartesianMonoidalCategory.snd (P1 F) (P1 F)).left =
          q_pt ≫ segreProj F true := by rw [segreTau_snd]
      have h2 : q_pt ≫ segreProj F false ≫
          (CartesianMonoidalCategory.lift (𝟙 (P1 F)) (𝟙 (P1 F))).left ≫
          (CartesianMonoidalCategory.snd (P1 F) (P1 F)).left = q_pt ≫ segreProj F false := by
        rw [← Over.comp_left, CartesianMonoidalCategory.lift_snd]; simp
      simp only [Category.assoc, overTensorLeftIsoPullback_hom_snd, h1, h2]
      exact hproj_eq.symm
  have hcomp_one : q_pt ≫ segreTau F ≫ f.left =
      (q_pt ≫ segreToSpec F) ≫ (MonObj.one (X := B.X)).left := by
    rw [← Category.assoc, htau_diag, Category.assoc, ← Over.comp_left, hf, Over.comp_left,
      ← Category.assoc]
    congr 1
    rw [Category.assoc]
    exact congrArg (q_pt ≫ ·) (segreProj_over F false)
  have hval := congrArg (fun m => m (IsLocalRing.closedPoint p.asIdeal.ResidueField)) hcomp_one
  rw [show (q_pt ≫ segreTau F ≫ f.left) (IsLocalRing.closedPoint p.asIdeal.ResidueField) =
      (segreTau F ≫ f.left) (q_pt (IsLocalRing.closedPoint p.asIdeal.ResidueField)) from rfl,
    hpt_apply] at hval
  rw [hval]
  change (MonObj.one (X := B.X)).left
    ((q_pt ≫ segreToSpec F) (IsLocalRing.closedPoint p.asIdeal.ResidueField)) = _
  congr 1
  apply PrimeSpectrum.ext
  have hbot : ∀ q : PrimeSpectrum F, q.asIdeal = ⊥ := fun q =>
    (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
  exact (hbot _).trans (hbot _).symm

private lemma height_one_prime_not_in_finite_closed {F : Type} [Field F]
    (Z : Set (PrimeSpectrum (MvPolynomial (Fin 2) F))) (hZc : IsClosed Z) (hZf : Z.Finite)
    (π : MvPolynomial (Fin 2) F) (hπ : Irreducible π) :
    (⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ)⟩ :
      PrimeSpectrum (MvPolynomial (Fin 2) F)) ∉ Z := by
  intro hmem
  let P : Ideal (MvPolynomial (Fin 2) F) := Ideal.span {π}
  haveI : P.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ)
  let p0 : PrimeSpectrum (MvPolynomial (Fin 2) F) := ⟨P, inferInstance⟩
  let S : Set (PrimeSpectrum (MvPolynomial (Fin 2) F)) := { q ∈ Z | q ≠ p0 ∧ P ≤ q.asIdeal }
  have hSf : S.Finite := hZf.subset (fun _ h => h.1)
  have hpick : ∀ q ∈ S, ∃ h : MvPolynomial (Fin 2) F, h ∈ q.asIdeal ∧ h ∉ P := by
    intro q ⟨_, hne, hle⟩
    by_contra hall
    push Not at hall
    apply hne
    apply PrimeSpectrum.ext
    exact le_antisymm (fun x hx => hall x hx) hle
  classical
  let hfun : S → MvPolynomial (Fin 2) F := fun q => (hpick q.1 q.2).choose
  have hh_mem : ∀ q : S, hfun q ∈ q.1.asIdeal := fun q => (hpick q.1 q.2).choose_spec.1
  have hh_not : ∀ q : S, hfun q ∉ P := fun q => (hpick q.1 q.2).choose_spec.2
  haveI : Fintype S := hSf.fintype
  let h : MvPolynomial (Fin 2) F := ∏ q : S, hfun q
  have hh_not_P : h ∉ P := by
    intro hmemP
    obtain ⟨q, _, hq⟩ := (Ideal.IsPrime.prod_mem_iff.mp hmemP)
    exact hh_not q hq
  let Q := (MvPolynomial (Fin 2) F) ⧸ P
  letI : IsDomain Q := Ideal.Quotient.isDomain P
  let hbar : Q := Ideal.Quotient.mk P h
  have hbar_ne : hbar ≠ 0 := fun h0 => hh_not_P (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let L := Localization.Away hbar
  have hL_nontriv : Nontrivial L :=
    let hinj := IsLocalization.injective L
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hbar_ne))
    nontrivial_of_ne (0 : L) 1 (fun h => zero_ne_one (hinj (by simpa using h)))
  have hL_field : IsField L := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
    by_contra hnu
    have hnot_u : ¬ IsUnit x := fun hu => by
      obtain ⟨u, rfl⟩ := hu
      exact hnu ⟨↑u⁻¹, by simp⟩
    obtain ⟨M, hMmax, hxM⟩ := Ideal.exists_le_maximal (Ideal.span {x})
      (fun htop => hnot_u (Ideal.span_singleton_eq_top.mp htop))
    let hM_pre := Ideal.comap (algebraMap Q L) M
    have : hM_pre.IsPrime := hMmax.isPrime.comap (algebraMap Q L)
    let hM_lt := Ideal.comap (Ideal.Quotient.mk P) hM_pre
    let q : PrimeSpectrum (MvPolynomial (Fin 2) F) :=
      ⟨hM_lt, ‹hM_pre.IsPrime›.comap (Ideal.Quotient.mk P)⟩
    have hP_le_q : P ≤ q.asIdeal := fun a ha => by
      change algebraMap Q L (Ideal.Quotient.mk P a) ∈ M
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      exact M.zero_mem
    have hq_in_Z : q ∈ Z := by
      have hspec : p0 ⤳ q := (PrimeSpectrum.le_iff_specializes p0 q).mp hP_le_q
      exact hspec.mem_closed hZc hmem
    have hq_ne : q ≠ p0 := by
      intro heq
      have hM_eq_bot : M = ⊥ := by
        ext y
        constructor
        · intro hy
          obtain ⟨⟨a, s⟩, hy_eq⟩ := IsLocalization.surj (Submonoid.powers hbar) y
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
          have hmem_M : algebraMap Q L (Ideal.Quotient.mk P b) ∈ M := by
            rw [← hy_eq]
            exact M.mul_mem_right (algebraMap Q L s.1) hy
          have hb_in_q : b ∈ q.asIdeal := hmem_M
          rw [heq] at hb_in_q
          have hb0 : Ideal.Quotient.mk P b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb_in_q
          have : y * algebraMap Q L s.1 = 0 := by rw [hy_eq, hb0, map_zero]
          have hu : IsUnit (algebraMap Q L s.1) := IsLocalization.map_units L s
          rw [Ideal.mem_bot, ← mul_one y, ← hu.mul_val_inv, ← mul_assoc, this, zero_mul]
        · intro hy; rw [hy]; exact M.zero_mem
      have : x = 0 := by
        have := hxM (Ideal.subset_span (Set.mem_singleton x))
        rwa [hM_eq_bot, Ideal.mem_bot] at this
      exact hx this
    have hq_S : q ∈ S := ⟨hq_in_Z, hq_ne, hP_le_q⟩
    have hh_in_q : h ∈ q.asIdeal := by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem hfun (Finset.mem_univ ⟨q, hq_S⟩)
      change ∏ x, hfun x ∈ q.asIdeal
      rw [hc]
      exact q.asIdeal.mul_mem_right c (hh_mem ⟨q, hq_S⟩)
    have hbar_in_M : algebraMap Q L hbar ∈ M := hh_in_q
    have hbar_u : IsUnit (algebraMap Q L hbar) :=
      IsLocalization.map_units L ⟨hbar, Submonoid.mem_powers hbar⟩
    exact hMmax.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem M hbar_in_M hbar_u)
  letI : Field L := hL_field.toField
  haveI : Algebra.FiniteType F L := by
    haveI hFQ : Algebra.FiniteType F Q := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F P)
      Ideal.Quotient.mk_surjective
    haveI hQL : Algebra.FiniteType Q L :=
      IsLocalization.finiteType_of_monoid_fg (Submonoid.powers hbar) L
    exact Algebra.FiniteType.trans hFQ hQL
  haveI : Module.Finite F L := finite_of_finite_type_of_isJacobsonRing F L
  have halg : ∀ i : Fin 2, ∃ g : Polynomial F, g ≠ 0 ∧
      Polynomial.eval₂ (algebraMap F (MvPolynomial (Fin 2) F)) (MvPolynomial.X i) g ∈ P := by
    intro i
    let xi : L := algebraMap Q L (Ideal.Quotient.mk P (MvPolynomial.X i))
    have hint : IsIntegral F xi := Algebra.IsIntegral.isIntegral xi
    obtain ⟨g, hg_monic, hg_eval⟩ := hint
    refine ⟨g, hg_monic.ne_zero, ?_⟩
    have h0 : algebraMap Q L (Ideal.Quotient.mk P
        (Polynomial.eval₂ (algebraMap F (MvPolynomial (Fin 2) F)) (MvPolynomial.X i) g)) = 0 := by
      have hmap : ∀ p : Polynomial F,
          algebraMap Q L (Ideal.Quotient.mk P
            (Polynomial.eval₂ (algebraMap F (MvPolynomial (Fin 2) F)) (MvPolynomial.X i) p)) =
          Polynomial.eval₂ (algebraMap F L) xi p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [Polynomial.eval₂_add, map_add, map_add, ha, hb, Polynomial.eval₂_add]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_mul, map_pow, map_pow,
            Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
          rfl
      rw [hmap, ← Polynomial.aeval_def]
      exact hg_eval
    have hQ0 : Ideal.Quotient.mk P
        (Polynomial.eval₂ (algebraMap F (MvPolynomial (Fin 2) F)) (MvPolynomial.X i) g) = 0 :=
      (IsLocalization.injective L (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hbar_ne)))
        (by simpa using h0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hQ0
  obtain ⟨g0, hg0_ne, hg0_mem⟩ := halg 0
  obtain ⟨g1, hg1_ne, hg1_mem⟩ := halg 1
  have hπ_dvd0 : π ∣ Polynomial.eval₂ (algebraMap F (MvPolynomial (Fin 2) F)) (MvPolynomial.X 0) g0 :=
    Ideal.mem_span_singleton.mp hg0_mem
  have hπ_dvd1 : π ∣ Polynomial.eval₂ (algebraMap F (MvPolynomial (Fin 2) F)) (MvPolynomial.X 1) g1 :=
    Ideal.mem_span_singleton.mp hg1_mem
  have hdeg_zero : ∀ i : Fin 2, ∀ g : Polynomial F, g ≠ 0 →
      π ∣ Polynomial.eval₂ (algebraMap F (MvPolynomial (Fin 2) F)) (MvPolynomial.X i) g →
      ∀ m ∈ π.support, m (otherFin2 i) = 0 := by
    intro i g hg ⟨k, hk⟩
    let toPoly : MvPolynomial (Fin 2) F →+* Polynomial (Polynomial F) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        (fun j => if j = i then Polynomial.C Polynomial.X else Polynomial.X)
    have hto_rhs : ∀ q : Polynomial F,
        toPoly (Polynomial.eval₂ (algebraMap F (MvPolynomial (Fin 2) F)) (MvPolynomial.X i) q) =
          Polynomial.C q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.eval₂_add, map_add, ha, hb, map_add]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow]
        simp only [toPoly, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', RingHom.comp_apply, ↓reduceIte, ← map_pow, ← map_mul]
    have hprod_eq : toPoly π * toPoly k = Polynomial.C g := by
      rw [← map_mul, ← hk, hto_rhs g]
    have hCg_ne : (Polynomial.C g : Polynomial (Polynomial F)) ≠ 0 :=
      Polynomial.C_ne_zero.mpr hg
    have hπ_ne : toPoly π ≠ 0 := fun h0 => hCg_ne (by rw [← hprod_eq, h0, zero_mul])
    have hk_ne : toPoly k ≠ 0 := fun h0 => hCg_ne (by rw [← hprod_eq, h0, mul_zero])
    have hdeg_pi : (toPoly π).natDegree = 0 :=
      Nat.eq_zero_of_add_eq_zero_right (by
        rw [← Polynomial.natDegree_mul hπ_ne hk_ne, hprod_eq, Polynomial.natDegree_C])
    have hcoeff_eq : ∀ (r : Fin 2 →₀ ℕ),
        ((toPoly π).coeff (r (otherFin2 i))).coeff (r i) = MvPolynomial.coeff r π := by
      intro r
      rw [MvPolynomial.as_sum π, map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      have hmon : ∀ s : Fin 2 →₀ ℕ,
          ((toPoly (MvPolynomial.monomial s (MvPolynomial.coeff s π))).coeff (r (otherFin2 i))).coeff (r i) =
          if s = r then MvPolynomial.coeff s π else 0 := by
        intro s
        have hval : toPoly (MvPolynomial.monomial s (MvPolynomial.coeff s π)) =
            Polynomial.C (Polynomial.C (MvPolynomial.coeff s π) * Polynomial.X ^ (s i)) *
              Polynomial.X ^ (s (otherFin2 i)) := by
          dsimp only [toPoly]
          rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by intro; simp)]
          fin_cases i <;>
            simp [otherFin2, Fin.prod_univ_two, mul_left_comm, mul_comm, map_mul, map_pow]
        rw [hval, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h1 : r (otherFin2 i) = s (otherFin2 i)
        · rw [if_pos h1, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases h2 : r i = s i
          · rw [if_pos h2, mul_one, if_pos (by
              ext j
              by_cases hj : j = i
              · subst hj; exact h2.symm
              · have : j = otherFin2 i := by fin_cases i <;> fin_cases j <;> simp [otherFin2] at hj ⊢
                subst this; exact h1.symm)]
          · rw [if_neg h2, mul_zero, if_neg (fun heq => h2 (congrArg (fun f : Fin 2 →₀ ℕ => f i) heq).symm)]
        · rw [if_neg h1, mul_zero, Polynomial.coeff_zero,
            if_neg (fun heq => h1 (congrArg (fun f : Fin 2 →₀ ℕ => f (otherFin2 i)) heq).symm)]
      have hsum : ∑ s ∈ π.support,
          ((toPoly (MvPolynomial.monomial s (MvPolynomial.coeff s π))).coeff (r (otherFin2 i))).coeff (r i) =
          ∑ s ∈ π.support, if s = r then MvPolynomial.coeff s π else 0 :=
        Finset.sum_congr rfl fun s _ => hmon s
      rw [hsum]
      by_cases hr : r ∈ π.support
      · rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hs; simp [hs]
        · intro hnot; exact absurd hr hnot
      · rw [← MvPolynomial.as_sum π, MvPolynomial.notMem_support_iff.mp hr]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne : s ≠ r := fun heq => hr (heq ▸ hs)
        simp [hne]
    intro m hm
    by_contra hm_ne
    have hgt : (toPoly π).natDegree < m (otherFin2 i) := by
      rw [hdeg_pi]; exact Nat.pos_of_ne_zero hm_ne
    have h0 : (toPoly π).coeff (m (otherFin2 i)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    have hc0 : MvPolynomial.coeff m π = 0 := by
      rw [← hcoeff_eq m, h0, Polynomial.coeff_zero]
    exact MvPolynomial.mem_support_iff.mp hm hc0
  have hconst : π = MvPolynomial.C (MvPolynomial.constantCoeff π) := by
    apply MvPolynomial.ext
    intro m
    by_cases hm : m = 0
    · subst hm; simp [MvPolynomial.constantCoeff_eq]
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      by_contra hne
      have hsup : m ∈ π.support := MvPolynomial.mem_support_iff.mpr hne
      have h0 := hdeg_zero 1 g1 hg1_ne hπ_dvd1 m hsup
      have h1 := hdeg_zero 0 g0 hg0_ne hπ_dvd0 m hsup
      apply hm
      ext k
      fin_cases k
      · simpa [otherFin2] using h0
      · simpa [otherFin2] using h1
  have hne0 : MvPolynomial.constantCoeff π ≠ 0 := fun h0 =>
    hπ.ne_zero (by rw [hconst, h0, map_zero])
  exact hπ.not_isUnit (by rw [hconst]; exact (isUnit_iff_ne_zero.mpr hne0).map MvPolynomial.C)

private lemma hartogs_mvPoly2 {F : Type} [Field F]
    (Z : Set (PrimeSpectrum (MvPolynomial (Fin 2) F))) (hZc : IsClosed Z) (hZf : Z.Finite)
    (r : Γ(Spec (CommRingCat.of (MvPolynomial (Fin 2) F)), ⟨Zᶜ, hZc.isOpen_compl⟩)) :
    ∃ p : MvPolynomial (Fin 2) F,
      (Spec (CommRingCat.of (MvPolynomial (Fin 2) F))).presheaf.map
        (homOfLE (le_top : (⟨Zᶜ, hZc.isOpen_compl⟩ :
          (Spec (CommRingCat.of (MvPolynomial (Fin 2) F))).Opens) ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) F))).inv p) = r := by
  classical
  let R := MvPolynomial (Fin 2) F
  let U : (Spec (CommRingCat.of R)).Opens := ⟨Zᶜ, hZc.isOpen_compl⟩
  let η : PrimeSpectrum R := ⊥
  have hη_in : η ∈ U := by
    intro hmem
    let ev0 : R →+* Polynomial F :=
      MvPolynomial.eval₂Hom Polynomial.C (fun k : Fin 2 => if k = 0 then 0 else Polynomial.X)
    have hker0 : ∀ q : R, MvPolynomial.X 0 ∣ q ↔ ev0 q = 0 := by
      intro q
      constructor
      · rintro ⟨k, rfl⟩
        rw [map_mul, mul_eq_zero]
        left; dsimp only [ev0]; rw [MvPolynomial.eval₂Hom_X']; simp
      · intro h0
        rw [MvPolynomial.as_sum q]
        refine Finset.dvd_sum fun m hm => ?_
        by_cases hm0 : m 0 = 0
        · exfalso
          have hc := congrArg (fun f : Polynomial F => f.coeff (m 1)) h0
          rw [MvPolynomial.as_sum q, map_sum, Polynomial.finsetSum_coeff,
            Polynomial.coeff_zero] at hc
          have hterm : ∀ s ∈ q.support,
              (ev0 (MvPolynomial.monomial s (MvPolynomial.coeff s q))).coeff (m 1) =
              if s = m then MvPolynomial.coeff s q else 0 := by
            intro s _
            dsimp only [ev0]
            rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by intro; simp),
              Fin.prod_univ_two]
            simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
            by_cases hs0 : s 0 = 0
            · rw [hs0, pow_zero, one_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              by_cases h1 : m 1 = s 1
              · rw [if_pos h1, mul_one, if_pos (by
                  ext j; fin_cases j
                  · exact hs0.trans hm0.symm
                  · exact h1.symm)]
              · rw [if_neg h1, mul_zero,
                  if_neg (fun heq => h1 (congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq).symm)]
            · rw [zero_pow hs0, zero_mul, mul_zero, Polynomial.coeff_zero,
                if_neg (fun heq => hs0 (by rw [heq]; exact hm0))]
          rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single m
            (fun s _ hs => by simp [hs]) (fun hnot => absurd hm hnot), if_pos rfl] at hc
          exact MvPolynomial.mem_support_iff.mp hm hc
        · refine ⟨MvPolynomial.monomial (m - Finsupp.single 0 1) (MvPolynomial.coeff m q), ?_⟩
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          congr 1; congr 1; refine Finsupp.ext fun j => ?_
          fin_cases j
          · simp only [Fin.zero_eta, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp only [Fin.mk_one, Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; omega
    have hX0_prime : Prime (MvPolynomial.X 0 : R) := by
      refine ⟨MvPolynomial.X_ne_zero 0, fun hu => ?_, fun a b hab => ?_⟩
      · have := congrArg MvPolynomial.constantCoeff (isUnit_iff_exists_inv.mp hu).choose_spec
        simp at this
      · rw [hker0] at hab
        rw [map_mul, mul_eq_zero] at hab
        exact hab.imp (hker0 a).mpr (hker0 b).mpr
    have hX0_irr : Irreducible (MvPolynomial.X 0 : R) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mpr hX0_prime
    let pX : PrimeSpectrum R := ⟨Ideal.span {MvPolynomial.X 0},
      (Ideal.span_singleton_prime hX0_irr.ne_zero).mpr hX0_prime⟩
    have hspec : η ⤳ pX := (PrimeSpectrum.le_iff_specializes η pX).mp bot_le
    exact height_one_prime_not_in_finite_closed Z hZc hZf (MvPolynomial.X 0) hX0_irr
      (hspec.mem_closed hZc hmem)
  let hη_stalk := r.1 ⟨η, hη_in⟩
  obtain ⟨V, hηV, hVU, s_num, s_den, hloc_eq⟩ := r.2 ⟨η, hη_in⟩
  let K := FractionRing R
  have hη_compl : η.asIdeal.primeCompl = nonZeroDivisors R := by
    ext x
    change x ∉ (⊥ : Ideal R) ↔ x ∈ nonZeroDivisors R
    rw [Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
  haveI : IsLocalization η.asIdeal.primeCompl K := by
    rw [hη_compl]; infer_instance
  let e_stalk : Localization.AtPrime η.asIdeal ≃+* K :=
    (IsLocalization.algEquiv η.asIdeal.primeCompl (Localization.AtPrime η.asIdeal) K).toRingEquiv
  let α : K := e_stalk hη_stalk
  letI : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  obtain ⟨⟨a0, ⟨b0, hb0_mem⟩⟩, hα0⟩ := IsLocalization.surj (nonZeroDivisors R) α
  have hb0_ne : b0 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb0_mem
  let g : R := gcd a0 b0
  have hg_ne : g ≠ 0 := fun hg0 => hb0_ne ((gcd_eq_zero_iff a0 b0).mp hg0).2
  obtain ⟨a, ha⟩ := gcd_dvd_left a0 b0
  obtain ⟨b, hb⟩ := gcd_dvd_right a0 b0
  have hb_ne : b ≠ 0 := fun hb0 => hb0_ne (by rw [hb, hb0, mul_zero])
  have hα : α * algebraMap R K b = algebraMap R K a := by
    have hmul : algebraMap R K g * (α * algebraMap R K b) = algebraMap R K g * algebraMap R K a := by
      calc
        algebraMap R K g * (α * algebraMap R K b)
            = α * (algebraMap R K g * algebraMap R K b) := by ring
        _ = α * algebraMap R K b0 := by rw [← map_mul, ← hb]
        _ = algebraMap R K a0 := hα0
        _ = algebraMap R K g * algebraMap R K a := by rw [ha, map_mul]
    exact mul_left_cancel₀ (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K)
      (mem_nonZeroDivisors_of_ne_zero hg_ne)) hmul
  have hcop : ∀ π : R, Irreducible π → π ∣ b → ¬ π ∣ a := by
    intro π hπ hπb hπa
    have hπ_gcd : π ∣ gcd a b := dvd_gcd hπa hπb
    have hmul_gcd : g * gcd a b ∣ g := by
      have h1 : g * gcd a b ∣ gcd (g * a) (g * b) := dvd_gcd
        (mul_dvd_mul_left g (gcd_dvd_left a b))
        (mul_dvd_mul_left g (gcd_dvd_right a b))
      have h2 : gcd (g * a) (g * b) = g := by rw [← ha, ← hb]
      rwa [h2] at h1
    have hu_gcd : IsUnit (gcd a b) := by
      obtain ⟨c, hc⟩ := hmul_gcd
      have hmul1 : gcd a b * c = 1 := mul_left_cancel₀ hg_ne (by
        calc g * (gcd a b * c) = g * gcd a b * c := by ring
          _ = g := hc.symm
          _ = g * 1 := (mul_one g).symm)
      exact isUnit_iff_exists_inv.mpr ⟨c, hmul1⟩
    exact hπ.not_isUnit (isUnit_of_dvd_unit hπ_gcd hu_gcd)
  have hb_unit : IsUnit b := by
    by_contra hnu
    obtain ⟨π, hπ, hπb⟩ := WfDvdMonoid.exists_irreducible_factor hnu hb_ne
    have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
    let P : PrimeSpectrum R := ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ_prime⟩
    have hP_in : P ∈ U := height_one_prime_not_in_finite_closed Z hZc hZf π hπ
    obtain ⟨VP, hPVP, hVPU, c, d, hloc_P⟩ := r.2 ⟨P, hP_in⟩
    obtain ⟨hd_not, _⟩ := hloc_P ⟨P, hPVP⟩
    have hη_in_VP : η ∈ VP := by
      have hspec : η ⤳ P := (PrimeSpectrum.le_iff_specializes η P).mp bot_le
      exact hspec.mem_open VP.isOpen hPVP
    obtain ⟨hd_not_η, heq_stalk⟩ := hloc_P ⟨η, hη_in_VP⟩
    have hcd : α * algebraMap R K d = algebraMap R K c := by
      let e_alg := IsLocalization.algEquiv η.asIdeal.primeCompl (Localization.AtPrime η.asIdeal) K
      have hmul_stalk : hη_stalk * algebraMap R (Localization.AtPrime η.asIdeal) d =
          algebraMap R (Localization.AtPrime η.asIdeal) c := by
        have hs : (hη_stalk : Localization.AtPrime η.asIdeal) =
            LocalizedModule.mk c ⟨d, hd_not_η⟩ := by
          have hstalk_eq : ∀ (x : U), x.1 = η →
              (r.1 x : StructureSheaf.Localizations R x.1) ≍ hη_stalk := by
            rintro ⟨xval, hxmem⟩ hx; dsimp only at hx; subst hx; rfl
          exact eq_of_heq ((hstalk_eq (hVPU ⟨η, hη_in_VP⟩) rfl).symm.trans (heq_of_eq heq_stalk))
        rw [hs, mul_comm, ← Algebra.smul_def, LocalizedModule.smul'_mk, smul_eq_mul]
        change LocalizedModule.mk (d * c) ⟨d, hd_not_η⟩ =
          algebraMap R (Localization.AtPrime η.asIdeal) c
        rw [← Localization.mk_one_eq_algebraMap]
        change Localization.mk (d * c) ⟨d, hd_not_η⟩ = Localization.mk c 1
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp [mul_comm]⟩
      dsimp only [α, e_stalk]
      calc e_alg hη_stalk * algebraMap R K d
          = e_alg hη_stalk * e_alg (algebraMap R (Localization.AtPrime η.asIdeal) d) := by
              rw [e_alg.commutes]
        _ = e_alg (hη_stalk * algebraMap R (Localization.AtPrime η.asIdeal) d) := (map_mul _ _ _).symm
        _ = e_alg (algebraMap R (Localization.AtPrime η.asIdeal) c) := by rw [hmul_stalk]
        _ = algebraMap R K c := e_alg.commutes c
    have hcross : a * d = c * b := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_mul, ← hα, ← hcd]
      ring
    have hπ_dvd_ad : π ∣ a * d := by
      rw [hcross]
      exact dvd_mul_of_dvd_right hπb c
    rcases hπ_prime.dvd_or_dvd hπ_dvd_ad with hπa | hπd
    · exact hcop π hπ hπb hπa
    · exact hd_not (Ideal.mem_span_singleton.mpr hπd)
  obtain ⟨u, hu⟩ := hb_unit
  let p : R := a * ↑u⁻¹
  refine ⟨p, ?_⟩
  apply Subtype.ext
  funext ⟨q, hq⟩
  obtain ⟨Vq, hqVq, hVqU, cq, dq, hloc_q⟩ := r.2 ⟨q, hq⟩
  obtain ⟨hdq_not_q, heq_q⟩ := hloc_q ⟨q, hqVq⟩
  have hη_in_Vq : η ∈ Vq :=
    ((PrimeSpectrum.le_iff_specializes η q).mp bot_le).mem_open Vq.isOpen hqVq
  obtain ⟨hdq_not_η, heq_ηq⟩ := hloc_q ⟨η, hη_in_Vq⟩
  have hcdq : α * algebraMap R K dq = algebraMap R K cq := by
    let e_alg := IsLocalization.algEquiv η.asIdeal.primeCompl (Localization.AtPrime η.asIdeal) K
    have hmul_stalk : hη_stalk * algebraMap R (Localization.AtPrime η.asIdeal) dq =
        algebraMap R (Localization.AtPrime η.asIdeal) cq := by
      have hs : (hη_stalk : Localization.AtPrime η.asIdeal) =
          LocalizedModule.mk cq ⟨dq, hdq_not_η⟩ := by
        have hstalk_eq : ∀ (x : U), x.1 = η →
            (r.1 x : StructureSheaf.Localizations R x.1) ≍ hη_stalk := by
          rintro ⟨xval, hxmem⟩ hx; dsimp only at hx; subst hx; rfl
        exact eq_of_heq ((hstalk_eq (hVqU ⟨η, hη_in_Vq⟩) rfl).symm.trans (heq_of_eq heq_ηq))
      rw [hs, mul_comm, ← Algebra.smul_def, LocalizedModule.smul'_mk, smul_eq_mul]
      change LocalizedModule.mk (dq * cq) ⟨dq, hdq_not_η⟩ =
        algebraMap R (Localization.AtPrime η.asIdeal) cq
      rw [← Localization.mk_one_eq_algebraMap]
      change Localization.mk (dq * cq) ⟨dq, hdq_not_η⟩ = Localization.mk cq 1
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
    dsimp only [α, e_stalk]
    calc e_alg hη_stalk * algebraMap R K dq
        = e_alg hη_stalk * e_alg (algebraMap R (Localization.AtPrime η.asIdeal) dq) := by
            rw [e_alg.commutes]
      _ = e_alg (hη_stalk * algebraMap R (Localization.AtPrime η.asIdeal) dq) := (map_mul _ _ _).symm
      _ = e_alg (algebraMap R (Localization.AtPrime η.asIdeal) cq) := by rw [hmul_stalk]
      _ = algebraMap R K cq := e_alg.commutes cq
  have hpdq : p * dq = cq := by
    apply IsFractionRing.injective R K
    rw [map_mul, ← hcdq]
    congr 1
    dsimp [p]
    rw [map_mul, ← hα, mul_assoc, ← hu, ← map_mul, Units.mul_inv, map_one, mul_one]
  haveI : q.asIdeal.IsPrime := q.isPrime
  change algebraMap R (Localization.AtPrime q.asIdeal) p = r.1 ⟨q, hq⟩
  rw [show r.1 ⟨q, hq⟩ = Localization.mk cq ⟨dq, hdq_not_q⟩ from heq_q]
  change Localization.mk p 1 = Localization.mk cq ⟨dq, hdq_not_q⟩
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by
    simp only [OneMemClass.coe_one, one_mul]
    rw [mul_comm, hpdq]⟩

private def torusHom (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    MvPolynomial (Fin 2) F →+* AddMonoidAlgebra F (ℤ × ℤ) :=
  let s_exp : ℤ × ℤ := if ij.1 = 0 then (1, 0) else (-1, 0)
  let t_exp : ℤ × ℤ := if ij.2 = 0 then (0, 1) else (0, -1)
  MvPolynomial.eval₂Hom
    (algebraMap F (AddMonoidAlgebra F (ℤ × ℤ)))
    (fun k : Fin 2 =>
      if k = 0 then AddMonoidAlgebra.single s_exp 1
      else AddMonoidAlgebra.single t_exp 1)

private lemma torusHom_injective (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    Function.Injective (torusHom F ij) := by
  let s_exp : ℤ × ℤ := if ij.1 = 0 then (1, 0) else (-1, 0)
  let t_exp : ℤ × ℤ := if ij.2 = 0 then (0, 1) else (0, -1)
  let φ : ((Fin 2) →₀ ℕ) → (ℤ × ℤ) := fun m => (m 0 : ℤ) • s_exp + (m 1 : ℤ) • t_exp
  have hφ_inj : Function.Injective φ := by
    intro m n h
    ext k
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rcases ij with ⟨i0, j0⟩
    fin_cases i0 <;> fin_cases j0 <;> fin_cases k <;>
      simp [φ, s_exp, t_exp] at h1 h2 ⊢ <;> omega
  have hcoeff : ∀ (p : MvPolynomial (Fin 2) F) (m : (Fin 2) →₀ ℕ),
      (torusHom F ij p).coeff (φ m) = MvPolynomial.coeff m p := by
    intro p m
    rw [MvPolynomial.as_sum p, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hmon : ∀ k : (Fin 2) →₀ ℕ,
        torusHom F ij (MvPolynomial.monomial k (MvPolynomial.coeff k p)) =
        AddMonoidAlgebra.single (φ k) (MvPolynomial.coeff k p) := by
      intro k
      rw [torusHom, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by intro; simp),
        Fin.prod_univ_two]
      simp only [↓reduceIte, if_neg (by decide : (1 : Fin 2) ≠ 0),
        Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
        smul_eq_mul, mul_one,
        AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, add_zero, zero_add,
        natCast_zsmul]
      rfl
    conv_lhs =>
      refine Finset.sum_congr rfl fun k _ => congrArg (fun x => x.coeff (φ m)) (hmon k)
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk
        simp [show φ k ≠ φ m from fun heq => hk (hφ_inj heq)]
      · intro hnot; exact absurd hm hnot
    · rw [← MvPolynomial.as_sum p, MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k ≠ m := fun heq => hm (heq ▸ hk)
      simp [show φ k ≠ φ m from fun heq => hne (hφ_inj heq)]
  intro p q hpq
  ext m
  rw [← hcoeff p m, ← hcoeff q m, hpq]

private lemma torusHom_eq_const_of_00_eq_11 {F : Type} [Field F]
    {p00 p11 : MvPolynomial (Fin 2) F} (heq : torusHom F (0, 0) p00 = torusHom F (1, 1) p11) :
    ∃ c : F, p00 = MvPolynomial.C c ∧ p11 = MvPolynomial.C c := by
  let c : F := (torusHom F (0, 0) p00).coeff (0, 0)
  have hL : torusHom F (0, 0) p00 = AddMonoidAlgebra.single (0, 0) c := by
    apply AddMonoidAlgebra.coeffEquiv.injective
    apply Finsupp.ext
    rintro ⟨a, b⟩
    change (torusHom F (0, 0) p00).coeff (a, b) = (AddMonoidAlgebra.single (0, 0) c).coeff (a, b)
    by_cases hab : (a, b) = (0, 0)
    · simp [hab, c]
    · rw [show (AddMonoidAlgebra.single (0, 0) c).coeff (a, b) = 0 from by
        change Finsupp.single (0, 0) c (a, b) = 0
        rw [Finsupp.single_apply, if_neg (Ne.symm hab)]]
      have hsupp00 : ∀ p : MvPolynomial (Fin 2) F, ∀ x y : ℤ,
          (torusHom F (0, 0) p).coeff (x, y) ≠ 0 → 0 ≤ x ∧ 0 ≤ y := by
        intro p x y hne
        rw [MvPolynomial.as_sum p, map_sum, AddMonoidAlgebra.coeff_sum,
          Finsupp.finsetSum_apply] at hne
        obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [torusHom, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by intro; simp),
          Fin.prod_univ_two] at hm
        simp only [↓reduceIte, if_neg (by decide : (1 : Fin 2) ≠ 0),
          Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
          smul_eq_mul, mul_one,
          AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, add_zero, zero_add,
          Prod.mk_zero_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
          Prod.mk_add_mk] at hm
        by_contra hneg
        have hne_pair : ((m 0 : ℤ), (m 1 : ℤ)) ≠ (x, y) := by
          intro hpe
          have hx : (m 0 : ℤ) = x := congrArg Prod.fst hpe
          have hy : (m 1 : ℤ) = y := congrArg Prod.snd hpe
          exact hneg ⟨by omega, by omega⟩
        exact hm (by
          simp only [nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
          change Finsupp.single ((m 0 : ℤ), (m 1 : ℤ)) _ (x, y) = 0
          rw [Finsupp.single_apply, if_neg hne_pair])
      have hsupp11 : ∀ p : MvPolynomial (Fin 2) F, ∀ x y : ℤ,
          (torusHom F (1, 1) p).coeff (x, y) ≠ 0 → x ≤ 0 ∧ y ≤ 0 := by
        intro p x y hne
        rw [MvPolynomial.as_sum p, map_sum, AddMonoidAlgebra.coeff_sum,
          Finsupp.finsetSum_apply] at hne
        obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [torusHom, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by intro; simp),
          Fin.prod_univ_two] at hm
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
          Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
          smul_eq_mul, mul_one,
          AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, add_zero, zero_add,
          Prod.mk_zero_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, mul_neg,
          Prod.mk_add_mk] at hm
        by_contra hneg
        have hne_pair : (-(m 0 : ℤ), -(m 1 : ℤ)) ≠ (x, y) := by
          intro hpe
          have hx : -(m 0 : ℤ) = x := congrArg Prod.fst hpe
          have hy : -(m 1 : ℤ) = y := congrArg Prod.snd hpe
          exact hneg ⟨by omega, by omega⟩
        exact hm (by
          simp only [nsmul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, zero_add]
          change Finsupp.single (-(m 0 : ℤ), -(m 1 : ℤ)) _ (x, y) = 0
          rw [Finsupp.single_apply, if_neg hne_pair])
      by_contra hne
      have ⟨ha0, hb0⟩ := hsupp00 p00 a b hne
      have ⟨ha1, hb1⟩ := hsupp11 p11 a b (heq ▸ hne)
      exact hab (Prod.ext (le_antisymm ha1 ha0) (le_antisymm hb1 hb0))
  have hC : ∀ ij : Fin 2 × Fin 2, torusHom F ij (MvPolynomial.C c) = AddMonoidAlgebra.single (0, 0) c := by
    intro ij
    simp only [torusHom, MvPolynomial.eval₂Hom_C, Algebra.algebraMap_eq_smul_one,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rfl
  exact ⟨c, torusHom_injective F (0, 0) (hL.trans (hC (0, 0)).symm),
    torusHom_injective F (1, 1) (heq.symm.trans (hL.trans (hC (1, 1)).symm))⟩

private def segreTorusToAlg (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    HomogeneousLocalization.Away (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1)) →+*
      AddMonoidAlgebra F (ℤ × ℤ) :=
  let g_amb : SegreAmb F →+* AddMonoidAlgebra F (ℤ × ℤ) :=
    MvPolynomial.eval₂Hom (algebraMap F (AddMonoidAlgebra F (ℤ × ℤ))) (fun k =>
      match k with
      | .inl 0 => AddMonoidAlgebra.single (0, 0) 1
      | .inl 1 => AddMonoidAlgebra.single (1, 0) 1
      | .inr 0 => AddMonoidAlgebra.single (0, 0) 1
      | .inr 1 => AddMonoidAlgebra.single (0, 1) 1)
  let g_sub : SegreSubalg F →+* AddMonoidAlgebra F (ℤ × ℤ) :=
    g_amb.comp (SegreSubalg F).val.toRingHom
  have hunit : ∀ s : Submonoid.powers (segreGen F (0, 0) * segreGen F (1, 1)), IsUnit (g_sub s) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    have h1 : IsUnit (g_sub (segreGen F (0, 0) * segreGen F (1, 1))) :=
      isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-1, -1) 1, by
        simp [g_sub, g_amb, segreGen, AddMonoidAlgebra.single_mul_single]
        exact (AddMonoidAlgebra.one_def (R := F) (M := ℤ × ℤ)).symm⟩
    exact h1.pow n
  (IsLocalization.lift hunit).comp
    (algebraMap (HomogeneousLocalization.Away (SegreGraded F)
      (segreGen F (0, 0) * segreGen F (1, 1)))
      (Localization.Away (segreGen F (0, 0) * segreGen F (1, 1))))

set_option maxHeartbeats 800000 in
private lemma segreTorusToAlg_comp_awayMap (F : Type) [Field F] (ij : Fin 2 × Fin 2) :
    let hgen : segreGen F (0, 0) * segreGen F (1, 1) =
        segreGen F ij * segreGen F (otherFin2 ij.1, otherFin2 ij.2) := by
      rcases ij with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> (ext1; dsimp [segreGen, otherFin2]; try ring)
    (segreTorusToAlg F ij).comp
      (HomogeneousLocalization.awayMap (SegreGraded F)
        (segreGen_mem_one F (otherFin2 ij.1, otherFin2 ij.2)) hgen) =
    (torusHom F ij).comp (segreChartEquiv F ij).toRingHom := by
  intro hgen
  apply RingHom.ext
  intro z
  let eS := segreChartEquiv F ij
  rw [← eS.symm_apply_apply z]
  induction eS z using MvPolynomial.induction_on with
  | C a =>
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
    have hrhs : (torusHom F ij) ((↑(segreChartEquiv F ij) : _ → _)
        (eS.symm (MvPolynomial.C a))) = torusHom F ij (MvPolynomial.C a) :=
      congrArg (torusHom F ij) ((segreChartEquiv F ij).apply_symm_apply (MvPolynomial.C a))
    refine Eq.trans ?_ hrhs.symm
    dsimp only [eS]
    rw [segreChartEquiv_symm_C, HomogeneousLocalization.awayMap_fromZeroRingHom]
    dsimp only [segreTorusToAlg, RingHom.comp_apply]
    rw [HomogeneousLocalization.algebraMap_apply]
    change IsLocalization.lift (M := Submonoid.powers (segreGen F (0, 0) * segreGen F (1, 1))) _
      (Localization.mk ((segreDegZeroEquiv F a).1) 1) =
      torusHom F ij (MvPolynomial.C a)
    rw [Localization.mk_one_eq_algebraMap
        (R := SegreSubalg F)
        (M := Submonoid.powers (segreGen F (0, 0) * segreGen F (1, 1))),
      IsLocalization.lift_eq]
    simp only [torusHom, segreDegZeroEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk,
      Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_C,
      RingHom.comp_apply, RingHom.id_apply, Algebra.algebraMap_eq_smul_one,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
    have hrhs : (torusHom F ij) ((↑(segreChartEquiv F ij) : _ → _) (eS.symm (MvPolynomial.X k))) =
        torusHom F ij (MvPolynomial.X k) :=
      congrArg (torusHom F ij) ((segreChartEquiv F ij).apply_symm_apply (MvPolynomial.X k))
    refine Eq.trans ?_ hrhs.symm
    fin_cases k
    · change segreTorusToAlg F ij
        ((HomogeneousLocalization.awayMap (SegreGraded F)
          (segreGen_mem_one F (otherFin2 ij.1, otherFin2 ij.2)) hgen)
          (eS.symm (MvPolynomial.X 0))) =
        torusHom F ij (MvPolynomial.X 0)
      dsimp only [eS]
      rw [segreChartEquiv_symm_X0]
      dsimp only [segreTorusToAlg, RingHom.comp_apply, HomogeneousLocalization.Away.mk]
      rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_awayMap_mk,
        Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [segreGen, otherFin2, torusHom, AddMonoidAlgebra.single_mul_single]
    · change segreTorusToAlg F ij
        ((HomogeneousLocalization.awayMap (SegreGraded F)
          (segreGen_mem_one F (otherFin2 ij.1, otherFin2 ij.2)) hgen)
          (eS.symm (MvPolynomial.X 1))) =
        torusHom F ij (MvPolynomial.X 1)
      dsimp only [eS]
      rw [segreChartEquiv_symm_X1]
      dsimp only [segreTorusToAlg, RingHom.comp_apply, HomogeneousLocalization.Away.mk]
      rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_awayMap_mk,
        Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [segreGen, otherFin2, torusHom, AddMonoidAlgebra.single_mul_single]

set_option maxHeartbeats 800000 in
private lemma const_of_zeroOnDiagonal {F : Type} [Field F]
    {B : CommGrp (Space F)} (hB : IsAbelianVariety B)
    (f : P1 F ⊗ P1 F ⟶ B.X) (hf : ZeroOnDiagonal f) :
    f = CartesianMonoidalCategory.toUnit (P1 F ⊗ P1 F) ≫ MonObj.one := by
  haveI : IsProper B.X.hom := hB.2.1
  haveI : IsSeparated B.X.hom := inferInstance
  haveI : IsIntegral (SegreQ F) := segre_isIntegral F
  haveI : IsProper (segreToSpec F) := segre_isProper F
  haveI : IsIso (segreTau F) := segreTau_isIso F
  let g : SegreQ F ⟶ B.X.left := segreTau F ≫ f.left
  let pt : Spec (CommRingCat.of F) := IsLocalRing.closedPoint F
  let b0 : B.X.left := (MonObj.one (X := B.X)).left pt
  obtain ⟨_, ⟨V, hV, rfl⟩, hb0V, -⟩ :=
    B.X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ b0) isOpen_univ
  let V_op : B.X.left.Opens := V
  let Z : TopologicalSpace.Closeds (SegreQ F) :=
    ⟨g ⁻¹' (V_op : Set B.X.left)ᶜ, V_op.isOpen.isClosed_compl.preimage g.continuous⟩
  have hZ_sub_D : (Z : Set (SegreQ F)) ⊆
      (Proj.basicOpen (SegreGraded F) (segreDelta F) : Set (SegreQ F)) := by
    intro q hq
    by_contra hnot
    have heq := segreDelta_zero_apply_eq f hf q hnot
    exact hq (heq ▸ hb0V)
  -- Z is finite because its reduced subscheme is both proper and affine over Spec F
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hI_range : Set.range I.subschemeι = (Z : Set (SegreQ F)) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  let Uδ : (SegreQ F).Opens := Proj.basicOpen (SegreGraded F) (segreDelta F)
  let ιU : I.subscheme ⟶ Uδ.toScheme :=
    IsOpenImmersion.lift Uδ.ι I.subschemeι (by rw [Scheme.Opens.range_ι, hI_range]; exact hZ_sub_D)
  have hfac : ιU ≫ Uδ.ι = I.subschemeι := IsOpenImmersion.lift_fac Uδ.ι I.subschemeι _
  haveI : IsClosedImmersion ιU := by
    haveI : IsClosedImmersion (ιU ≫ Uδ.ι) := hfac ▸ inferInstance
    exact IsClosedImmersion.of_comp ιU Uδ.ι
  haveI : IsAffine Uδ.toScheme :=
    IsAffine.of_isIso (Proj.basicOpenIsoSpec (SegreGraded F) (segreDelta F)
      (segreDelta_mem_one F) Nat.one_pos).hom
  haveI : IsAffineHom (ιU ≫ Uδ.toSpecΓ) := inferInstance
  haveI : IsAffineHom (I.subschemeι ≫ segreToSpec F) := by
    have : IsAffine Uδ.toScheme := inferInstance
    have hUδ_aff : IsAffineHom (Uδ.ι ≫ segreToSpec F) :=
      isAffineHom_of_isAffine (Uδ.ι ≫ segreToSpec F)
    rw [← hfac, Category.assoc]
    infer_instance
  haveI : IsProper (I.subschemeι ≫ segreToSpec F) := inferInstance
  haveI : IsFinite (I.subschemeι ≫ segreToSpec F) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hZ_fin : (Z : Set (SegreQ F)).Finite := by
    have hsub_fin : (Set.univ : Set I.subscheme).Finite := by
      have := (I.subschemeι ≫ segreToSpec F).finite_preimage_singleton pt
      have huniv : (I.subschemeι ≫ segreToSpec F) ⁻¹' {pt} = Set.univ :=
        Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
      rwa [huniv] at this
    rw [← hI_range, ← Set.image_univ]
    exact hsub_fin.image I.subschemeι
  -- Define W = Q \ Z, which contains V_+(delta) and maps into V_op
  let W : (SegreQ F).Opens := ⟨(Z : Set (SegreQ F))ᶜ, Z.isClosed.isOpen_compl⟩
  have hW_le_V : W ≤ g ⁻¹ᵁ V_op := by
    intro q hq; by_contra hnot; exact hq hnot
  have hp0_in_W : Set.range (segreBasePoint F) ⊆ (W : Set (SegreQ F)) := by
    rintro _ ⟨x, rfl⟩
    obtain rfl : x = pt := Subsingleton.elim _ _
    change ¬ (g (segreBasePoint F pt) ∈ (V_op : Set B.X.left)ᶜ)
    rw [Set.mem_compl_iff, not_not]
    have : g (segreBasePoint F pt) = b0 := by
      dsimp [g, b0]
      rw [← Scheme.Hom.comp_apply]
      have hcomp : segreBasePoint F ≫ segreTau F ≫ f.left =
          (MonObj.one (X := B.X)).left := by
        rw [← Category.assoc (segreBasePoint F) (segreTau F) f.left,
          segreBasePoint_on_diag F, Category.assoc, ← Over.comp_left, hf,
          Over.comp_left, ← Category.assoc]
        have : (Spec.map (CommRingCat.ofHom
            ((Polynomial.evalRingHom (0 : F)).comp (p1_away_X_equiv_aux F 0).choose.toRingHom)) ≫
            Proj.awayι (P1Graded F) (MvPolynomial.X 0) (p1_X_mem_one F 0) Nat.one_pos) ≫
            (P1 F).hom = 𝟙 (Spec (CommRingCat.of F)) := by
          dsimp [P1, P1ToSpec]
          rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
          have : CommRingCat.ofHom
              ((HomogeneousLocalization.fromZeroRingHom (P1Graded F)
                (Submonoid.powers (MvPolynomial.X 0))).comp (p1DegZeroEquiv F).toRingHom) ≫
              CommRingCat.ofHom (p1_away_X_equiv_aux F 0).choose.toRingHom ≫
              CommRingCat.ofHom (Polynomial.evalRingHom (0 : F)) = 𝟙 _ := by
            apply CommRingCat.hom_ext; ext a
            simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
              CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.id_apply,
              RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
            rw [(p1_away_X_equiv_aux F 0).choose_spec.1 a]
            exact Polynomial.eval_C
          rw [← CommRingCat.ofHom_comp]
          exact (congrArg Spec.map this).trans (Spec.map_id (CommRingCat.of F))
        simpa [Category.assoc] using congrArg (· ≫ (MonObj.one (X := B.X)).left) this
      exact congrArg (fun m => m pt) hcomp
    rw [this]; exact hb0V
  have hW_ne : (W : Set (SegreQ F)).Nonempty := ⟨segreBasePoint F pt, hp0_in_W ⟨pt, rfl⟩⟩
  -- Compute Gamma(W, O_Q) = F via Hartogs on each chart and torus comparison
  let φ_base : CommRingCat.of F ⟶ Γ(SegreQ F, W) :=
    (Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ (W.ι ≫ segreToSpec F).appTop ≫ W.topIso.hom
  have hφ_surj : Function.Surjective φ_base.hom := by
    intro r
    have hext_chart : ∀ ij : Fin 2 × Fin 2, ∃ pij : MvPolynomial (Fin 2) F,
        (SegreQ F).presheaf.map (homOfLE inf_le_right).op
          ((Proj.basicOpenIsoAway (SegreGraded F) (segreGen F ij)
            (segreGen_mem_one F ij) Nat.one_pos).hom ((segreChartEquiv F ij).symm pij)) =
        (SegreQ F).presheaf.map (homOfLE inf_le_left).op r := by
      intro ij
      let eij : Spec (CommRingCat.of (MvPolynomial (Fin 2) F)) ⟶ SegreQ F :=
        Spec.map (segreChartIso F ij).hom ≫
          Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos
      haveI : IsIso (Spec.map (segreChartIso F ij).hom) := inferInstance
      haveI : IsOpenImmersion eij := IsOpenImmersion.comp _ _
      let Zij : Set (PrimeSpectrum (MvPolynomial (Fin 2) F)) := eij ⁻¹' (Z : Set (SegreQ F))
      have hZij_c : IsClosed Zij := Z.isClosed.preimage eij.continuous
      have hZij_f : Zij.Finite := hZ_fin.preimage (eij.isOpenEmbedding.injective.injOn)
      have hmap_le : (⟨Zijᶜ, hZij_c.isOpen_compl⟩ :
          (Spec (CommRingCat.of (MvPolynomial (Fin 2) F))).Opens) ≤ eij ⁻¹ᵁ W := by
        intro x hx; exact hx
      let r_ij := eij.appLE W ⟨Zijᶜ, hZij_c.isOpen_compl⟩ hmap_le r
      obtain ⟨pij, hpij⟩ := hartogs_mvPoly2 Zij hZij_c hZij_f r_ij
      refine ⟨pij, ?_⟩
      -- Pull back equality across the open immersion eij
      have hrng : eij.opensRange = Proj.basicOpen (SegreGraded F) (segreGen F ij) := by
        dsimp [eij]
        rw [Scheme.Hom.opensRange_comp_of_isIso]
        exact Proj.opensRange_awayι (SegreGraded F) (segreGen F ij)
          (segreGen_mem_one F ij) Nat.one_pos
      have hpre_eq : eij ⁻¹ᵁ (W ⊓ Proj.basicOpen (SegreGraded F) (segreGen F ij)) =
          ⟨Zijᶜ, hZij_c.isOpen_compl⟩ := by
        ext x
        constructor
        · intro ⟨h1, _⟩; exact h1
        · intro hx
          refine ⟨hx, ?_⟩
          rw [← hrng]; exact ⟨x, rfl⟩
      have hbij : Function.Bijective (eij.appLE (W ⊓ Proj.basicOpen (SegreGraded F) (segreGen F ij))
          ⟨Zijᶜ, hZij_c.isOpen_compl⟩ (by rw [← hpre_eq])).hom := by
        have : IsIso (eij.appLE (W ⊓ Proj.basicOpen (SegreGraded F) (segreGen F ij))
            ⟨Zijᶜ, hZij_c.isOpen_compl⟩ (by rw [← hpre_eq])) := by
          have himg : eij ''ᵁ ⟨Zijᶜ, hZij_c.isOpen_compl⟩ =
              W ⊓ Proj.basicOpen (SegreGraded F) (segreGen F ij) := by
            ext y
            constructor
            · rintro ⟨x, hx, rfl⟩; exact ⟨hx, by rw [← hrng]; exact ⟨x, rfl⟩⟩
            · rintro ⟨hyW, hyD⟩
              rw [← hrng] at hyD
              obtain ⟨x, rfl⟩ := hyD
              exact ⟨x, hyW, rfl⟩
          have h_iso_img : IsIso (eij.appLE (eij ''ᵁ ⟨Zijᶜ, hZij_c.isOpen_compl⟩)
              ⟨Zijᶜ, hZij_c.isOpen_compl⟩ (eij.preimage_image_eq _).ge) := by
            rw [← eij.appIso_hom']
            infer_instance
          have : eij.appLE (W ⊓ Proj.basicOpen (SegreGraded F) (segreGen F ij))
              ⟨Zijᶜ, hZij_c.isOpen_compl⟩ (by rw [← hpre_eq]) =
              (SegreQ F).presheaf.map (eqToHom himg).op ≫
              eij.appLE (eij ''ᵁ ⟨Zijᶜ, hZij_c.isOpen_compl⟩)
                ⟨Zijᶜ, hZij_c.isOpen_compl⟩ (eij.preimage_image_eq _).ge := by
            simp [Scheme.Hom.map_appLE]
          rw [this]
          infer_instance
        exact (ConcreteCategory.isIso_iff_bijective _).mp this
      apply hbij.1
      have hsec_away :
          Proj.awayToSection (SegreGraded F) (segreGen F ij) ≫
            (Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos).appLE
              (Proj.basicOpen (SegreGraded F) (segreGen F ij)) ⊤ (by
                intro x _; change Proj.awayι _ _ _ _ x ∈ Proj.basicOpen _ _
                rw [← Proj.opensRange_awayι (SegreGraded F) (segreGen F ij)
                  (segreGen_mem_one F ij) Nat.one_pos]
                exact ⟨x, rfl⟩) =
            (Scheme.ΓSpecIso (CommRingCat.of
              (HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij)))).inv := by
        let D := Proj.basicOpen (SegreGraded F) (segreGen F ij)
        let eSpec := Proj.basicOpenIsoSpec (SegreGraded F) (segreGen F ij)
          (segreGen_mem_one F ij) Nat.one_pos
        have hι_app : D.ι.appLE D ⊤ (by intro x _; exact x.2) = D.topIso.inv := by
          dsimp [Scheme.Hom.appLE]
          change _ ≫ (Proj (SegreGraded F)).presheaf.map _ = (Proj (SegreGraded F)).presheaf.map _
          rw [← Functor.map_comp]
          exact congrArg (Proj (SegreGraded F)).presheaf.map (Subsingleton.elim _ _)
        have haway_app :
            (Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos).appLE
              D ⊤ (by
                intro x _; change Proj.awayι _ _ _ _ x ∈ Proj.basicOpen (SegreGraded F) (segreGen F ij)
                rw [← Proj.opensRange_awayι (SegreGraded F) (segreGen F ij)
                  (segreGen_mem_one F ij) Nat.one_pos]
                exact ⟨x, rfl⟩) =
            D.topIso.inv ≫ eSpec.inv.appTop := by
          have h := Scheme.Hom.appLE_comp_appLE eSpec.inv D.ι D ⊤ ⊤ (by intro x _; exact x.2) le_top
          rw [hι_app] at h
          change (eSpec.inv ≫ D.ι).appLE D ⊤ _ = D.topIso.inv ≫ eSpec.inv.appTop
          rw [← h]
          simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
          exact congrArg _ (Category.comp_id _)
        rw [haway_app, ← Category.assoc]
        haveI : IsIso eSpec.hom.appTop :=
          ⟨eSpec.inv.appTop,
            by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
            by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
        rw [← cancel_mono eSpec.hom.appTop, Category.assoc, Category.assoc,
          ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop, Category.comp_id]
        have htop_top : (Proj.basicOpenToSpec (SegreGraded F) (segreGen F ij)).appTop =
            (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (SegreGraded F) (segreGen F ij) ≫
              D.topIso.inv :=
          Proj.basicOpenToSpec_app_top (SegreGraded F) (segreGen F ij)
        change Proj.awayToSection (SegreGraded F) (segreGen F ij) ≫ D.topIso.inv =
          (Scheme.ΓSpecIso _).inv ≫ (Proj.basicOpenToSpec (SegreGraded F) (segreGen F ij)).appTop
        rw [htop_top, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have hsec_eij :
          (segreChartIso F ij).inv ≫
            Proj.awayToSection (SegreGraded F) (segreGen F ij) ≫
            eij.appLE (Proj.basicOpen (SegreGraded F) (segreGen F ij)) ⊤ (by
              intro x _; rw [← hrng]; exact ⟨x, rfl⟩) =
            (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) F))).inv := by
        dsimp [eij]
        rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (segreChartIso F ij).hom) _ _ ⊤ ⊤
            (by
              intro x _; change Proj.awayι _ _ _ _ x ∈ Proj.basicOpen _ _
              rw [← Proj.opensRange_awayι (SegreGraded F) (segreGen F ij)
                (segreGen_mem_one F ij) Nat.one_pos]
              exact ⟨x, rfl⟩) le_top,
          ← Category.assoc (Proj.awayToSection (SegreGraded F) (segreGen F ij)),
          hsec_away]
        change (segreChartIso F ij).inv ≫ (Scheme.ΓSpecIso _).inv ≫
            (Spec.map (segreChartIso F ij).hom).appTop = (Scheme.ΓSpecIso _).inv
        rw [← Scheme.ΓSpecIso_inv_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have hlhs :
          eij.appLE (W ⊓ Proj.basicOpen (SegreGraded F) (segreGen F ij))
            (⟨Zijᶜ, hZij_c.isOpen_compl⟩ :
              (Spec (CommRingCat.of (MvPolynomial (Fin 2) F))).Opens) (by rw [← hpre_eq])
            ((SegreQ F).presheaf.map (homOfLE inf_le_right).op
              ((Proj.basicOpenIsoAway (SegreGraded F) (segreGen F ij)
                (segreGen_mem_one F ij) Nat.one_pos).hom ((segreChartEquiv F ij).symm pij))) =
          (Spec (CommRingCat.of (MvPolynomial (Fin 2) F))).presheaf.map
            (homOfLE (le_top : (⟨Zijᶜ, hZij_c.isOpen_compl⟩ :
              (Spec (CommRingCat.of (MvPolynomial (Fin 2) F))).Opens) ≤ ⊤)).op
            ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) F))).inv pij) := by
        let Uij : (Spec (CommRingCat.of (MvPolynomial (Fin 2) F))).Opens :=
          ⟨Zijᶜ, hZij_c.isOpen_compl⟩
        have hcomp :
            (segreChartIso F ij).inv ≫
              Proj.awayToSection (SegreGraded F) (segreGen F ij) ≫
              (SegreQ F).presheaf.map (homOfLE inf_le_right).op ≫
              eij.appLE (W ⊓ Proj.basicOpen (SegreGraded F) (segreGen F ij))
                Uij (by dsimp only [Uij]; rw [← hpre_eq]) =
            (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) F))).inv ≫
              (Spec (CommRingCat.of (MvPolynomial (Fin 2) F))).presheaf.map
                (homOfLE (le_top : Uij ≤ ⊤)).op := by
          calc _ = (segreChartIso F ij).inv ≫
                Proj.awayToSection (SegreGraded F) (segreGen F ij) ≫
                eij.appLE (Proj.basicOpen (SegreGraded F) (segreGen F ij)) Uij
                  (fun x _ => by rw [← hrng]; exact ⟨x, rfl⟩) := by
                rw [Scheme.Hom.map_appLE]
            _ = (segreChartIso F ij).inv ≫
                Proj.awayToSection (SegreGraded F) (segreGen F ij) ≫
                eij.appLE (Proj.basicOpen (SegreGraded F) (segreGen F ij)) ⊤
                  (fun x _ => by rw [← hrng]; exact ⟨x, rfl⟩) ≫
                (Spec (CommRingCat.of (MvPolynomial (Fin 2) F))).presheaf.map
                  (homOfLE (le_top : Uij ≤ ⊤)).op := by
                rw [Scheme.Hom.appLE_map]
            _ = ((segreChartIso F ij).inv ≫
                Proj.awayToSection (SegreGraded F) (segreGen F ij) ≫
                eij.appLE (Proj.basicOpen (SegreGraded F) (segreGen F ij)) ⊤
                  (fun x _ => by rw [← hrng]; exact ⟨x, rfl⟩)) ≫
                (Spec (CommRingCat.of (MvPolynomial (Fin 2) F))).presheaf.map
                  (homOfLE (le_top : Uij ≤ ⊤)).op := by
                simp only [Category.assoc]
            _ = _ := by rw [hsec_eij]
        exact congrArg (fun m => m pij) hcomp
      have hrhs :
          eij.appLE (W ⊓ Proj.basicOpen (SegreGraded F) (segreGen F ij))
            ⟨Zijᶜ, hZij_c.isOpen_compl⟩ (by rw [← hpre_eq])
            ((SegreQ F).presheaf.map (homOfLE inf_le_left).op r) = r_ij := by
        dsimp [r_ij]
        rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]
      exact hlhs.trans (hpij.trans hrhs.symm)
    choose p hp using hext_chart
    have htorus_eq : torusHom F (0, 0) (p (0, 0)) = torusHom F (1, 1) (p (1, 1)) := by
      let T_open := Proj.basicOpen (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
      have hT_eq : T_open =
          Proj.basicOpen (SegreGraded F) (segreGen F (0, 0)) ⊓
          Proj.basicOpen (SegreGraded F) (segreGen F (1, 1)) :=
        Proj.basicOpen_mul (SegreGraded F) _ _
      have hWT_ne : ((W ⊓ T_open : (SegreQ F).Opens) : Set (SegreQ F)).Nonempty := by
        have hT_ne : (T_open : Set (SegreQ F)).Nonempty := by
          obtain ⟨t⟩ := segre_torus_nonempty F
          exact ⟨Proj.awayι (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
            (SetLike.mul_mem_graded (segreGen_mem_one F (0, 0)) (segreGen_mem_one F (1, 1)))
            (Nat.add_pos_left Nat.one_pos 1) t, by
              change Proj.awayι (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
                (SetLike.mul_mem_graded (segreGen_mem_one F (0, 0)) (segreGen_mem_one F (1, 1)))
                (Nat.add_pos_left Nat.one_pos 1) t ∈ Proj.basicOpen (SegreGraded F) _
              rw [← Proj.opensRange_awayι (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
                (SetLike.mul_mem_graded (segreGen_mem_one F (0, 0)) (segreGen_mem_one F (1, 1)))
                (Nat.add_pos_left Nat.one_pos 1)]
              exact ⟨t, rfl⟩⟩
        obtain ⟨x, _, hxW, hxT⟩ := (IrreducibleSpace.isIrreducible_univ (SegreQ F)).isPreirreducible
          (W : Set _) (T_open : Set _) W.isOpen T_open.isOpen
          (by simpa using hW_ne) (by simpa using hT_ne)
        exact ⟨x, hxW, hxT⟩
      let η_Q : SegreQ F := genericPoint (SegreQ F)
      have hη_WT : η_Q ∈ W ⊓ T_open :=
        (genericPoint_specializes hWT_ne.some).mem_open (W ⊓ T_open).isOpen hWT_ne.some_mem
      have hη_eq : (SegreQ F).presheaf.map (homOfLE (show W ⊓ T_open ≤
            Proj.basicOpen (SegreGraded F) (segreGen F (0, 0)) from
            inf_le_right.trans (hT_eq.le.trans inf_le_left))).op
          ((Proj.basicOpenIsoAway (SegreGraded F) (segreGen F (0, 0))
            (segreGen_mem_one F (0, 0)) Nat.one_pos).hom ((segreChartEquiv F (0, 0)).symm (p (0, 0)))) =
          (SegreQ F).presheaf.map (homOfLE (show W ⊓ T_open ≤
            Proj.basicOpen (SegreGraded F) (segreGen F (1, 1)) from
            inf_le_right.trans (hT_eq.le.trans inf_le_right))).op
          ((Proj.basicOpenIsoAway (SegreGraded F) (segreGen F (1, 1))
            (segreGen_mem_one F (1, 1)) Nat.one_pos).hom ((segreChartEquiv F (1, 1)).symm (p (1, 1)))) := by
        have h1 := congrArg ((SegreQ F).presheaf.map
          (homOfLE (inf_le_inf_left W (hT_eq.le.trans inf_le_left))).op) (hp (0, 0))
        have h2 := congrArg ((SegreQ F).presheaf.map
          (homOfLE (inf_le_inf_left W (hT_eq.le.trans inf_le_right))).op) (hp (1, 1))
        simpa only [← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp,
          ← op_comp, homOfLE_comp] using h1.trans h2.symm
      have hinj_T : Function.Injective ((SegreQ F).presheaf.map
          (homOfLE (inf_le_right : W ⊓ T_open ≤ T_open)).op).hom := by
        haveI : Nonempty (W ⊓ T_open : (SegreQ F).Opens) := hWT_ne.to_subtype
        exact map_injective_of_isIntegral (SegreQ F) (homOfLE (inf_le_right : W ⊓ T_open ≤ T_open))
      have heq_T : HomogeneousLocalization.awayMap (SegreGraded F)
          (segreGen_mem_one F (1, 1)) rfl ((segreChartEquiv F (0, 0)).symm (p (0, 0))) =
          HomogeneousLocalization.awayMap (SegreGraded F)
            (segreGen_mem_one F (0, 0)) (mul_comm _ _) ((segreChartEquiv F (1, 1)).symm (p (1, 1))) := by
        apply (Proj.basicOpenIsoAway (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
          (SetLike.mul_mem_graded (segreGen_mem_one F (0, 0)) (segreGen_mem_one F (1, 1)))
          (Nat.add_pos_left Nat.one_pos 1)).commRingCatIsoToRingEquiv.injective
        apply hinj_T
        change (SegreQ F).presheaf.map (homOfLE (inf_le_right : W ⊓ T_open ≤ T_open)).op
            ((Proj.awayToSection (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1)))
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (1, 1)) rfl
                ((segreChartEquiv F (0, 0)).symm (p (0, 0))))) =
          (SegreQ F).presheaf.map (homOfLE (inf_le_right : W ⊓ T_open ≤ T_open)).op
            ((Proj.awayToSection (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1)))
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (0, 0)) (mul_comm _ _)
                ((segreChartEquiv F (1, 1)).symm (p (1, 1)))))
        have hL_map : (Proj.awayToSection (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1)))
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (1, 1)) rfl
                ((segreChartEquiv F (0, 0)).symm (p (0, 0)))) =
            (SegreQ F).presheaf.map
              (homOfLE (Proj.basicOpen_mono (SegreGraded F) _ _ ⟨_, rfl⟩)).op
              ((Proj.awayToSection (SegreGraded F) (segreGen F (0, 0)))
                ((segreChartEquiv F (0, 0)).symm (p (0, 0)))) :=
          congrArg (fun m => m.hom ((segreChartEquiv F (0, 0)).symm (p (0, 0))))
            (Proj.awayMap_awayToSection (SegreGraded F) (segreGen_mem_one F (1, 1)) rfl)
        have hR_map : (Proj.awayToSection (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1)))
              (HomogeneousLocalization.awayMap (SegreGraded F) (segreGen_mem_one F (0, 0)) (mul_comm _ _)
                ((segreChartEquiv F (1, 1)).symm (p (1, 1)))) =
            (SegreQ F).presheaf.map
              (homOfLE (Proj.basicOpen_mono (SegreGraded F) _ _ ⟨_, mul_comm _ _⟩)).op
              ((Proj.awayToSection (SegreGraded F) (segreGen F (1, 1)))
                ((segreChartEquiv F (1, 1)).symm (p (1, 1)))) :=
          congrArg (fun m => m.hom ((segreChartEquiv F (1, 1)).symm (p (1, 1))))
            (Proj.awayMap_awayToSection (SegreGraded F) (segreGen_mem_one F (0, 0)) (mul_comm _ _))
        rw [hL_map, hR_map]
        simpa only [Proj.basicOpenIsoAway, asIso_hom, ← ConcreteCategory.comp_apply,
          Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp] using hη_eq
      have hL := congrArg (segreTorusToAlg F (0, 0)) heq_T
      have h00 := RingHom.congr_fun (segreTorusToAlg_comp_awayMap F (0, 0))
        ((segreChartEquiv F (0, 0)).symm (p (0, 0)))
      have h11 := RingHom.congr_fun (segreTorusToAlg_comp_awayMap F (1, 1))
        ((segreChartEquiv F (1, 1)).symm (p (1, 1)))
      simpa [RingHom.comp_apply, RingEquiv.apply_symm_apply] using h00.symm.trans (hL.trans h11)
    obtain ⟨c, hc00, _⟩ := torusHom_eq_const_of_00_eq_11 htorus_eq
    have hp_all : ∀ ij : Fin 2 × Fin 2, p ij = MvPolynomial.C c := by
      intro ij
      let T_open := Proj.basicOpen (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
      have hrel_ij : segreGen F (0, 0) * segreGen F (1, 1) =
          segreGen F ij * segreGen F (otherFin2 ij.1, otherFin2 ij.2) := by
        rcases ij with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> first | rfl | (ext1; dsimp [segreGen, otherFin2]; ring)
      have hT_le : T_open ≤ Proj.basicOpen (SegreGraded F) (segreGen F ij) := by
        have hcongr : T_open = Proj.basicOpen (SegreGraded F)
            (segreGen F ij * segreGen F (otherFin2 ij.1, otherFin2 ij.2)) :=
          congrArg (Proj.basicOpen (SegreGraded F)) hrel_ij
        rw [hcongr, Proj.basicOpen_mul]; exact inf_le_left
      have hT_le0 : T_open ≤ Proj.basicOpen (SegreGraded F) (segreGen F (0, 0)) := by
        dsimp only [T_open]; rw [Proj.basicOpen_mul]; exact inf_le_left
      have hWT_ne : ((W ⊓ T_open : (SegreQ F).Opens) : Set (SegreQ F)).Nonempty := by
        obtain ⟨t⟩ := segre_torus_nonempty F
        have hT_ne : (T_open : Set (SegreQ F)).Nonempty :=
          ⟨Proj.awayι (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
            (SetLike.mul_mem_graded (segreGen_mem_one F (0, 0)) (segreGen_mem_one F (1, 1)))
            (Nat.add_pos_left Nat.one_pos 1) t, by
              change Proj.awayι (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
                (SetLike.mul_mem_graded (segreGen_mem_one F (0, 0)) (segreGen_mem_one F (1, 1)))
                (Nat.add_pos_left Nat.one_pos 1) t ∈ Proj.basicOpen (SegreGraded F) _
              rw [← Proj.opensRange_awayι (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
                (SetLike.mul_mem_graded (segreGen_mem_one F (0, 0)) (segreGen_mem_one F (1, 1)))
                (Nat.add_pos_left Nat.one_pos 1)]
              exact ⟨t, rfl⟩⟩
        obtain ⟨x, _, hxW, hxT⟩ := (IrreducibleSpace.isIrreducible_univ (SegreQ F)).isPreirreducible
          (W : Set _) (T_open : Set _) W.isOpen T_open.isOpen
          (by simpa using hW_ne) (by simpa using hT_ne)
        exact ⟨x, hxW, hxT⟩
      have hη_eq : (SegreQ F).presheaf.map
          (homOfLE ((inf_le_right : W ⊓ T_open ≤ T_open).trans hT_le)).op
          ((Proj.basicOpenIsoAway (SegreGraded F) (segreGen F ij)
            (segreGen_mem_one F ij) Nat.one_pos).hom ((segreChartEquiv F ij).symm (p ij))) =
          (SegreQ F).presheaf.map
          (homOfLE ((inf_le_right : W ⊓ T_open ≤ T_open).trans hT_le0)).op
          ((Proj.basicOpenIsoAway (SegreGraded F) (segreGen F (0, 0))
            (segreGen_mem_one F (0, 0)) Nat.one_pos).hom ((segreChartEquiv F (0, 0)).symm (p (0, 0)))) := by
        have h1 := congrArg ((SegreQ F).presheaf.map
          (homOfLE (inf_le_inf_left W hT_le)).op) (hp ij)
        have h2 := congrArg ((SegreQ F).presheaf.map
          (homOfLE (inf_le_inf_left W hT_le0)).op) (hp (0, 0))
        simpa only [← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp]
          using h1.trans h2.symm
      have hinj_T : Function.Injective ((SegreQ F).presheaf.map
          (homOfLE (inf_le_right : W ⊓ T_open ≤ T_open)).op).hom := by
        haveI : Nonempty (W ⊓ T_open : (SegreQ F).Opens) := hWT_ne.to_subtype
        exact map_injective_of_isIntegral (SegreQ F) (homOfLE (inf_le_right : W ⊓ T_open ≤ T_open))
      have heq_T : HomogeneousLocalization.awayMap (SegreGraded F)
          (segreGen_mem_one F (otherFin2 ij.1, otherFin2 ij.2)) hrel_ij
          ((segreChartEquiv F ij).symm (p ij)) =
          HomogeneousLocalization.awayMap (SegreGraded F)
            (segreGen_mem_one F (1, 1)) rfl ((segreChartEquiv F (0, 0)).symm (p (0, 0))) := by
        apply (Proj.basicOpenIsoAway (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1))
          (SetLike.mul_mem_graded (segreGen_mem_one F (0, 0)) (segreGen_mem_one F (1, 1)))
          (Nat.add_pos_left Nat.one_pos 1)).commRingCatIsoToRingEquiv.injective
        apply hinj_T
        change (SegreQ F).presheaf.map (homOfLE (inf_le_right : W ⊓ T_open ≤ T_open)).op
            ((Proj.awayToSection (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1)))
              (HomogeneousLocalization.awayMap (SegreGraded F)
                (segreGen_mem_one F (otherFin2 ij.1, otherFin2 ij.2)) hrel_ij
                ((segreChartEquiv F ij).symm (p ij)))) =
          (SegreQ F).presheaf.map (homOfLE (inf_le_right : W ⊓ T_open ≤ T_open)).op
            ((Proj.awayToSection (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1)))
              (HomogeneousLocalization.awayMap (SegreGraded F)
                (segreGen_mem_one F (1, 1)) rfl
                ((segreChartEquiv F (0, 0)).symm (p (0, 0)))))
        have hL_map : (Proj.awayToSection (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1)))
              (HomogeneousLocalization.awayMap (SegreGraded F)
                (segreGen_mem_one F (otherFin2 ij.1, otherFin2 ij.2)) hrel_ij
                ((segreChartEquiv F ij).symm (p ij))) =
            (SegreQ F).presheaf.map (homOfLE hT_le).op
              ((Proj.awayToSection (SegreGraded F) (segreGen F ij))
                ((segreChartEquiv F ij).symm (p ij))) :=
          congrArg (fun m => m.hom ((segreChartEquiv F ij).symm (p ij)))
            (Proj.awayMap_awayToSection (SegreGraded F)
              (segreGen_mem_one F (otherFin2 ij.1, otherFin2 ij.2)) hrel_ij)
        have hR_map : (Proj.awayToSection (SegreGraded F) (segreGen F (0, 0) * segreGen F (1, 1)))
              (HomogeneousLocalization.awayMap (SegreGraded F)
                (segreGen_mem_one F (1, 1)) rfl
                ((segreChartEquiv F (0, 0)).symm (p (0, 0)))) =
            (SegreQ F).presheaf.map (homOfLE hT_le0).op
              ((Proj.awayToSection (SegreGraded F) (segreGen F (0, 0)))
                ((segreChartEquiv F (0, 0)).symm (p (0, 0)))) :=
          congrArg (fun m => m.hom ((segreChartEquiv F (0, 0)).symm (p (0, 0))))
            (Proj.awayMap_awayToSection (SegreGraded F) (segreGen_mem_one F (1, 1)) rfl)
        rw [hL_map, hR_map]
        simpa only [Proj.basicOpenIsoAway, asIso_hom, ← ConcreteCategory.comp_apply,
          Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp] using hη_eq
      have hL := congrArg (segreTorusToAlg F ij) heq_T
      have hij := RingHom.congr_fun (segreTorusToAlg_comp_awayMap F ij)
        ((segreChartEquiv F ij).symm (p ij))
      have h00 := RingHom.congr_fun (segreTorusToAlg_comp_awayMap F (0, 0))
        ((segreChartEquiv F (0, 0)).symm (p (0, 0)))
      have hteq : torusHom F ij (p ij) = torusHom F (0, 0) (p (0, 0)) := by
        simpa [RingHom.comp_apply, RingEquiv.apply_symm_apply] using hij.symm.trans (hL.trans h00)
      rw [hc00] at hteq
      exact torusHom_injective F ij (by simpa [torusHom] using hteq)
    refine ⟨c, ?_⟩
    apply (SegreQ F).sheaf.eq_of_locally_eq'
      (fun ij : Fin 2 × Fin 2 => W ⊓ Proj.basicOpen (SegreGraded F) (segreGen F ij))
      W (fun _ => homOfLE inf_le_left)
    · intro x hxW
      have hcov : x ∈ ⨆ ij : Fin 2 × Fin 2, Proj.basicOpen (SegreGraded F) (segreGen F ij) := by
        rw [Proj.iSup_basicOpen_eq_top (SegreGraded F) (segreGen F) (segre_irrelevant_le_span F)]
        trivial
      obtain ⟨ij, hij⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨ij, hxW, hij⟩
    · intro ij
      change (SegreQ F).presheaf.map (homOfLE inf_le_left).op (φ_base c) =
        (SegreQ F).presheaf.map (homOfLE inf_le_left).op r
      rw [← hp ij, hp_all ij, segreChartEquiv_symm_C]
      let D := Proj.basicOpen (SegreGraded F) (segreGen F ij)
      let eSpec := Proj.basicOpenIsoSpec (SegreGraded F) (segreGen F ij)
        (segreGen_mem_one F ij) Nat.one_pos
      let fz_ij : CommRingCat.of ↥(SegreGraded F 0) ⟶
          CommRingCat.of (HomogeneousLocalization.Away (SegreGraded F) (segreGen F ij)) :=
        CommRingCat.ofHom
          { toFun := HomogeneousLocalization.fromZeroRingHom (SegreGraded F)
              (Submonoid.powers (segreGen F ij))
            map_one' := map_one _
            map_mul' := map_mul _
            map_zero' := map_zero _
            map_add' := map_add _ }
      have htop_seg : (segreToSpec F).appTop ≫
          (SegreQ F).presheaf.map (homOfLE (le_top : D ≤ ⊤)).op =
          (Scheme.ΓSpecIso (CommRingCat.of F)).hom ≫
          CommRingCat.ofHom (segreDegZeroEquiv F).toRingHom ≫
          fz_ij ≫
          Proj.awayToSection (SegreGraded F) (segreGen F ij) := by
        have h := congrArg (fun m => Scheme.Hom.appTop m ≫ eSpec.hom.appTop ≫ D.topIso.hom)
          (show Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos ≫
              segreToSpec F =
              Spec.map fz_ij ≫ Spec.map (CommRingCat.ofHom (segreDegZeroEquiv F).toRingHom) by
            dsimp [segreToSpec]
            rw [Proj.awayι_toSpecZero_assoc])
        have hL : (Proj.awayι (SegreGraded F) (segreGen F ij) (segreGen_mem_one F ij) Nat.one_pos ≫
            segreToSpec F).appTop ≫ eSpec.hom.appTop ≫ D.topIso.hom =
            (segreToSpec F).appTop ≫ (SegreQ F).presheaf.map (homOfLE (le_top : D ≤ ⊤)).op := by
          rw [Scheme.Hom.comp_appTop, Category.assoc]
          congr 1
          change (eSpec.inv ≫ D.ι).appTop ≫ eSpec.hom.appTop ≫ D.topIso.hom = _
          rw [Scheme.Hom.comp_appTop, Category.assoc,
            ← Category.assoc eSpec.inv.appTop, ← Scheme.Hom.comp_appTop,
            Iso.hom_inv_id, Scheme.Hom.id_appTop, Category.id_comp]
          dsimp only [Scheme.Hom.appTop]
          change (SegreQ F).presheaf.map _ ≫ (SegreQ F).presheaf.map _ = (SegreQ F).presheaf.map _
          exact ((SegreQ F).presheaf.map_comp _ _).symm.trans
            (congrArg (SegreQ F).presheaf.map (Subsingleton.elim _ _))
        have hR : (Spec.map fz_ij ≫
            Spec.map (CommRingCat.ofHom (segreDegZeroEquiv F).toRingHom)).appTop ≫
            eSpec.hom.appTop ≫ D.topIso.hom =
            (Scheme.ΓSpecIso (CommRingCat.of F)).hom ≫
            CommRingCat.ofHom (segreDegZeroEquiv F).toRingHom ≫
            fz_ij ≫
            Proj.awayToSection (SegreGraded F) (segreGen F ij) := by
          have hspec_app : ∀ {R S : CommRingCat} (φ : R ⟶ S),
              (Spec.map φ).appTop =
                (Scheme.ΓSpecIso R).hom ≫ φ ≫ (Scheme.ΓSpecIso S).inv := fun φ => by
            rw [← cancel_epi (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
              Iso.inv_hom_id_assoc]
          rw [← Spec.map_comp, hspec_app]
          simp only [Category.assoc]
          congr 2
          have htop_top : (Proj.basicOpenToSpec (SegreGraded F) (segreGen F ij)).appTop =
              (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (SegreGraded F) (segreGen F ij) ≫
                D.topIso.inv :=
            Proj.basicOpenToSpec_app_top (SegreGraded F) (segreGen F ij)
          have hspec_eq : eSpec.hom.appTop ≫ D.topIso.hom =
              (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (SegreGraded F) (segreGen F ij) := by
            change (Proj.basicOpenToSpec (SegreGraded F) (segreGen F ij)).appTop ≫ D.topIso.hom = _
            rw [htop_top, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rw [hspec_eq, Iso.inv_hom_id_assoc]
        exact hL.symm.trans (h.trans hR)
      have hW_top : φ_base ≫ (SegreQ F).presheaf.map (homOfLE (inf_le_left : W ⊓ D ≤ W)).op =
          CommRingCat.ofHom (segreDegZeroEquiv F).toRingHom ≫
          fz_ij ≫
          Proj.awayToSection (SegreGraded F) (segreGen F ij) ≫
          (SegreQ F).presheaf.map (homOfLE (inf_le_right : W ⊓ D ≤ D)).op := by
        dsimp only [φ_base]
        have hι_top : W.ι.appTop ≫ W.topIso.hom =
            (SegreQ F).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
          dsimp only [Scheme.Hom.appTop]
          change (SegreQ F).presheaf.map _ ≫ (SegreQ F).presheaf.map _ = (SegreQ F).presheaf.map _
          exact ((SegreQ F).presheaf.map_comp _ _).symm.trans
            (congrArg (SegreQ F).presheaf.map (Subsingleton.elim _ _))
        have hmid : (W.ι ≫ segreToSpec F).appTop ≫ W.topIso.hom ≫
            (SegreQ F).presheaf.map (homOfLE (inf_le_left : W ⊓ D ≤ W)).op =
            (segreToSpec F).appTop ≫
            (SegreQ F).presheaf.map (homOfLE (le_top : D ≤ ⊤)).op ≫
            (SegreQ F).presheaf.map (homOfLE (inf_le_right : W ⊓ D ≤ D)).op := by
          rw [Scheme.Hom.comp_appTop, Category.assoc, ← Category.assoc W.ι.appTop, hι_top,
            ← Functor.map_comp, ← Functor.map_comp]
          rfl
        rw [Category.assoc, Category.assoc, hmid,
          ← Category.assoc (segreToSpec F).appTop, htop_seg]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact congrArg (fun m => m c) hW_top
  have hφ_inj : Function.Injective φ_base.hom := by
    haveI : Nontrivial Γ(SegreQ F, W) := by
      let ev : Γ(SegreQ F, W) →+* F :=
        (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom.comp
          ((IsOpenImmersion.lift W.ι (segreBasePoint F)
            (by rw [Scheme.Opens.range_ι]; exact hp0_in_W)).appTop.hom.comp
            W.topIso.inv.hom)
      have hcomp : ev.comp φ_base.hom = RingHom.id F := by
        have h1 : IsOpenImmersion.lift W.ι (segreBasePoint F)
            (by rw [Scheme.Opens.range_ι]; exact hp0_in_W) ≫
            W.ι ≫ segreToSpec F = 𝟙 _ := by
          rw [IsOpenImmersion.lift_fac_assoc, segreBasePoint_over]
        have hcat : φ_base ≫ W.topIso.inv ≫
            (IsOpenImmersion.lift W.ι (segreBasePoint F)
              (by rw [Scheme.Opens.range_ι]; exact hp0_in_W)).appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of F)).hom = 𝟙 (CommRingCat.of F) := by
          dsimp only [φ_base]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          rw [← Category.assoc (W.ι ≫ segreToSpec F).appTop, ← Scheme.Hom.comp_appTop,
            h1, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
        exact congrArg CommRingCat.Hom.hom hcat
      exact (Function.LeftInverse.injective (fun a => by simpa using RingHom.congr_fun hcomp a))
        |> fun hinj => nontrivial_of_ne (φ_base.hom 0) (φ_base.hom 1) (fun h => zero_ne_one (hinj h))
    exact RingHom.injective φ_base.hom
  haveI : IsIso φ_base := (ConcreteCategory.isIso_iff_bijective φ_base).mpr ⟨hφ_inj, hφ_surj⟩
  -- Factor W.ι ≫ g through V_op, hence through Spec Γ(W, O_Q) ≅ Spec F
  let gW : W.toScheme ⟶ V_op.toScheme := g.resLE V_op W hW_le_V
  let gW_spec : Spec Γ(SegreQ F, W) ⟶ V_op.toScheme :=
    Spec.map (V_op.topIso.inv ≫ gW.appTop ≫ W.topIso.hom) ≫ hV.isoSpec.inv
  have hgW_fac : W.toSpecΓ ≫ gW_spec = gW := by
    dsimp [gW_spec]
    rw [← cancel_mono hV.isoSpec.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    have hnat : W.toScheme.toSpecΓ ≫ Spec.map gW.appTop = gW ≫ V_op.toScheme.toSpecΓ :=
      (Scheme.toSpecΓ_naturality gW).symm
    calc W.toSpecΓ ≫ Spec.map (V_op.topIso.inv ≫ gW.appTop ≫ W.topIso.hom)
        = W.toScheme.toSpecΓ ≫ Spec.map W.topIso.inv ≫ Spec.map W.topIso.hom ≫
            Spec.map gW.appTop ≫ Spec.map V_op.topIso.inv := by
              simp only [Scheme.Opens.toSpecΓ, Spec.map_comp, Category.assoc]
      _ = W.toScheme.toSpecΓ ≫ Spec.map gW.appTop ≫ Spec.map V_op.topIso.inv := by
              rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
      _ = gW ≫ V_op.toScheme.toSpecΓ ≫ Spec.map V_op.topIso.inv := by
              rw [← Category.assoc, hnat, Category.assoc]
      _ = gW ≫ hV.isoSpec.hom := by
              rw [show V_op.toScheme.toSpecΓ ≫ Spec.map V_op.topIso.inv = V_op.toSpecΓ from rfl,
                hV.isoSpec_hom]
  let c_mor : Spec (CommRingCat.of F) ⟶ B.X.left :=
    Spec.map (inv φ_base) ≫ gW_spec ≫ V_op.ι
  have hW_eq : W.ι ≫ g = W.ι ≫ segreToSpec F ≫ c_mor := by
    have h1 : W.ι ≫ g = gW ≫ V_op.ι := by
      dsimp only [gW]; exact (g.resLE_comp_ι hW_le_V).symm
    have hspec : W.toSpecΓ = (W.ι ≫ segreToSpec F) ≫ Spec.map (inv φ_base) := by
      rw [← cancel_mono (Spec.map φ_base), Category.assoc, ← Spec.map_comp,
        IsIso.hom_inv_id, Spec.map_id, Category.comp_id]
      have hnat : W.toScheme.toSpecΓ ≫ Spec.map (W.ι ≫ segreToSpec F).appTop =
          (W.ι ≫ segreToSpec F) ≫ (Spec (CommRingCat.of F)).toSpecΓ :=
        (Scheme.toSpecΓ_naturality (W.ι ≫ segreToSpec F)).symm
      calc W.toSpecΓ ≫ Spec.map φ_base
          = W.toScheme.toSpecΓ ≫ Spec.map W.topIso.inv ≫ Spec.map W.topIso.hom ≫
              Spec.map (W.ι ≫ segreToSpec F).appTop ≫
              Spec.map (Scheme.ΓSpecIso (CommRingCat.of F)).inv := by
                simp only [φ_base, Scheme.Opens.toSpecΓ, Spec.map_comp, Category.assoc]
        _ = W.toScheme.toSpecΓ ≫ Spec.map (W.ι ≫ segreToSpec F).appTop ≫
              Spec.map (Scheme.ΓSpecIso (CommRingCat.of F)).inv := by
                rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
        _ = (W.ι ≫ segreToSpec F) ≫ (Spec (CommRingCat.of F)).toSpecΓ ≫
              Spec.map (Scheme.ΓSpecIso (CommRingCat.of F)).inv := by
                rw [← Category.assoc, hnat, Category.assoc]
        _ = W.ι ≫ segreToSpec F := by
                rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    rw [h1, ← hgW_fac, hspec]
    simp only [c_mor, Category.assoc]
  have hc_eq : c_mor = (MonObj.one (X := B.X)).left := by
    let p0W : Spec (CommRingCat.of F) ⟶ W.toScheme :=
      IsOpenImmersion.lift W.ι (segreBasePoint F) (by rw [Scheme.Opens.range_ι]; exact hp0_in_W)
    have hp0W_fac : p0W ≫ W.ι = segreBasePoint F := IsOpenImmersion.lift_fac _ _ _
    have hpre := congrArg (p0W ≫ ·) hW_eq
    rw [← Category.assoc p0W W.ι g, hp0W_fac, ← Category.assoc p0W W.ι _, hp0W_fac] at hpre
    rw [← Category.assoc (segreBasePoint F) (segreToSpec F) c_mor,
      segreBasePoint_over, Category.id_comp] at hpre
    rw [← hpre]
    dsimp [g]
    rw [← Category.assoc, segreBasePoint_on_diag F, Category.assoc, ← Over.comp_left, hf,
      Over.comp_left, ← Category.assoc]
    have hp1_over : (Spec.map (CommRingCat.ofHom
        ((Polynomial.evalRingHom (0 : F)).comp (p1_away_X_equiv_aux F 0).choose.toRingHom)) ≫
        Proj.awayι (P1Graded F) (MvPolynomial.X 0) (p1_X_mem_one F 0) Nat.one_pos) ≫
        (P1 F).hom = 𝟙 (Spec (CommRingCat.of F)) := by
      dsimp [P1, P1ToSpec]
      rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
      have : CommRingCat.ofHom
          ((HomogeneousLocalization.fromZeroRingHom (P1Graded F)
            (Submonoid.powers (MvPolynomial.X 0))).comp (p1DegZeroEquiv F).toRingHom) ≫
          CommRingCat.ofHom (p1_away_X_equiv_aux F 0).choose.toRingHom ≫
          CommRingCat.ofHom (Polynomial.evalRingHom (0 : F)) = 𝟙 _ := by
        apply CommRingCat.hom_ext; ext a
        simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
          CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.id_apply,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [(p1_away_X_equiv_aux F 0).choose_spec.1 a]
        exact Polynomial.eval_C
      rw [← CommRingCat.ofHom_comp]
      exact (congrArg Spec.map this).trans (Spec.map_id (CommRingCat.of F))
    simpa [Category.assoc] using congrArg (· ≫ (MonObj.one (X := B.X)).left) hp1_over
  rw [hc_eq] at hW_eq
  haveI : IsDominant W.ι := by
    refine ⟨?_⟩
    change Dense (Set.range W.ι)
    rw [Scheme.Opens.range_ι]
    exact W.isOpen.dense hW_ne
  have hg_eq : g = segreToSpec F ≫ (MonObj.one (X := B.X)).left :=
    ext_of_isDominant_of_isSeparated B.X.hom
      (by
        dsimp [g]
        rw [Category.assoc, Over.w f, segreTau_over F,
          Category.assoc, show (MonObj.one (X := B.X)).left ≫ B.X.hom = 𝟙 _ from
            Over.w (MonObj.one (X := B.X))]
        exact (Category.comp_id (segreToSpec F)).symm)
      W.ι hW_eq
  apply Over.OverMorphism.ext
  rw [← cancel_epi (segreTau F)]
  change g = segreTau F ≫ (CartesianMonoidalCategory.toUnit (P1 F ⊗ P1 F)).left ≫
    (MonObj.one (X := B.X)).left
  rw [hg_eq, ← Category.assoc]
  congr 1
  exact (segreTau_over F).symm

end SegreQuadric

end

end OMA.P_mo_88286_R1_H2_R1_H1

open OMA.P_mo_88286_R1_H2_R1_H1 OMA.S_mo_88286 CategoryTheory AlgebraicGeometry in
open scoped MonoidalCategory in
theorem OMA.solution : OMA.R_mo_88286_R1_H2_R1.H1 := by
  intro F _ A hA hd
  refine ⟨0, fun _ => A, rfl, fun _ => hA, ?_, fun i => i.elim0⟩
  haveI : IsIso A.X.hom := isIso_hom_of_dim_zero A hA hd
  haveI : IsIso (CartesianMonoidalCategory.toUnit A.X) := by
    have hhom : (CartesianMonoidalCategory.toUnit A.X).left = A.X.hom := rfl
    refine ⟨Over.homMk (inv A.X.hom) (by simp), ?_, ?_⟩
    · apply Over.OverMorphism.ext; simp [hhom]
    · apply Over.OverMorphism.ext; simp [hhom]
  haveI : IsIso (MonObj.one (X := A.X)) := by
    refine ⟨CartesianMonoidalCategory.toUnit A.X, ?_, ?_⟩
    · exact CartesianMonoidalCategory.toUnit_unique (MonObj.one ≫ CartesianMonoidalCategory.toUnit A.X) (𝟙 _)
    · apply (cancel_mono (CartesianMonoidalCategory.toUnit A.X)).mp
      rw [Category.assoc,
        CartesianMonoidalCategory.toUnit_unique (MonObj.one ≫ CartesianMonoidalCategory.toUnit A.X) (𝟙 _),
        Category.comp_id, Category.id_comp]
  let d : P1 F ⊗ P1 F ⟶ A.X :=
    CartesianMonoidalCategory.toUnit (P1 F ⊗ P1 F) ≫ MonObj.one
  refine ⟨hA, P1 F, p1_smooth F, p1_isProper F, p1_geometricallyIntegral F, p1_dim_eq_one F,
    d, ?_, ?_⟩
  · dsimp [ZeroOnDiagonal, d]
    rw [← Category.assoc]
    congr 1
    exact CartesianMonoidalCategory.toUnit_unique _ _
  · intro B hB f hf
    let u : A.X ⟶ B.X := CartesianMonoidalCategory.toUnit A.X ≫ MonObj.one
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · dsimp [u]
        rw [← Category.assoc,
          CartesianMonoidalCategory.toUnit_unique (MonObj.one ≫ CartesianMonoidalCategory.toUnit A.X) (𝟙 _),
          Category.id_comp]
      · dsimp [u]
        have hcomp_one : (MonObj.one (X := B.X) ⊗ₘ MonObj.one (X := B.X)) ≫ MonObj.mul =
            (λ_ (𝟙_ (Space F))).hom ≫ MonObj.one (X := B.X) := by
          rw [MonoidalCategory.tensorHom_def', Category.assoc, MonObj.one_mul,
            ← MonoidalCategory.leftUnitor_naturality]
        have hmul_unit : MonObj.mul (X := A.X) ≫ CartesianMonoidalCategory.toUnit A.X =
            (CartesianMonoidalCategory.toUnit A.X ⊗ₘ CartesianMonoidalCategory.toUnit A.X) ≫
              (λ_ (𝟙_ (Space F))).hom :=
          CartesianMonoidalCategory.toUnit_unique _ _
        calc MonObj.mul (X := A.X) ≫ (CartesianMonoidalCategory.toUnit A.X ≫ MonObj.one (X := B.X))
            = (MonObj.mul (X := A.X) ≫ CartesianMonoidalCategory.toUnit A.X) ≫ MonObj.one (X := B.X) :=
                (Category.assoc _ _ _).symm
          _ = ((CartesianMonoidalCategory.toUnit A.X ⊗ₘ CartesianMonoidalCategory.toUnit A.X) ≫
                (λ_ (𝟙_ (Space F))).hom) ≫ MonObj.one (X := B.X) := by rw [hmul_unit]
          _ = (CartesianMonoidalCategory.toUnit A.X ⊗ₘ CartesianMonoidalCategory.toUnit A.X) ≫
                ((λ_ (𝟙_ (Space F))).hom ≫ MonObj.one (X := B.X)) := Category.assoc _ _ _
          _ = (CartesianMonoidalCategory.toUnit A.X ⊗ₘ CartesianMonoidalCategory.toUnit A.X) ≫
                ((MonObj.one (X := B.X) ⊗ₘ MonObj.one (X := B.X)) ≫ MonObj.mul (X := B.X)) := by
                rw [← hcomp_one]
          _ = ((CartesianMonoidalCategory.toUnit A.X ≫ MonObj.one (X := B.X)) ⊗ₘ
                (CartesianMonoidalCategory.toUnit A.X ≫ MonObj.one (X := B.X))) ≫ MonObj.mul (X := B.X) := by
                rw [← Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
    · dsimp [d, u]
      rw [Category.assoc, ← Category.assoc (MonObj.one (X := A.X)),
        CartesianMonoidalCategory.toUnit_unique (MonObj.one ≫ CartesianMonoidalCategory.toUnit A.X) (𝟙 _),
        Category.id_comp]
      exact (const_of_zeroOnDiagonal hB f hf).symm
    · intro u' ⟨hu'_mon, _⟩
      dsimp [u]
      rw [← cancel_epi (MonObj.one (X := A.X)), hu'_mon.one_hom,
        ← Category.assoc,
        CartesianMonoidalCategory.toUnit_unique (MonObj.one ≫ CartesianMonoidalCategory.toUnit A.X) (𝟙 _),
        Category.id_comp]
