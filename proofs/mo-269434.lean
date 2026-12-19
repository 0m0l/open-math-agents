/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Evan Smith (@evnsnclr), PR #227187 (statement commit 74804c46a86ca54e840c237029e7278a6c7077cb), based on the MathOverflow question by Lierre (https://mathoverflow.net/questions/269434).
Proof adapted from Evan Smith (@evnsnclr), lefttosolve2/open-math-agents PR #227500.
Source: https://github.com/evnsnclr/open-math-agents/blob/deea9acd854d7ea8c1af57838a1dff27d1a8a516/proofs/mo-269434.lean
Source commit: deea9acd854d7ea8c1af57838a1dff27d1a8a516
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_269434
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-
Crux. For every t : ℝ and ht : 0 < t, let f = (MvPolynomial.X (0 : Fin 1)) ^ 3
and let x be the point of RealFiber f t whose coordinate is t ^ (1 / 3 : ℝ).
If c is the singular H₀ class of the zero-simplex at x with coefficient 1,
then IsRealFundamentalClass f t c.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology OMA.S_mo_269434 Simplicial

namespace OMA.Mo269434

noncomputable section

abbrev Zmod := ModuleCat.of ℤ ℤ
abbrev H₀ := homology 0
abbrev PointModel := Fin 0 → ℝ

def pointHom (X : TopCat) (x : X) : Zmod ⟶ H₀.obj X :=
  let S := TopCat.toSSet.obj X
  let v := TopCat.toSSetObj₀Equiv.symm x
  (S.chainComplex Zmod).liftCycles (S.ιChainComplex v) 0 (by simp) (by simp) ≫
    (S.chainComplex Zmod).homologyπ 0

def pointClass (X : TopCat) (x : X) : H₀.obj X := pointHom X x 1

theorem pointHom_natural {X Y : TopCat} (g : X ⟶ Y) (x : X) :
    pointHom X x ≫ H₀.map g = pointHom Y (g x) := by
  let m := SSet.chainComplexMap (TopCat.toSSet.map g) Zmod
  change _ ≫ HomologicalComplex.homologyMap m 0 = _
  dsimp only [pointHom]
  erw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap, SSet.ι_chainComplexMap_f]
  rfl

theorem pointClass_natural {X Y : TopCat} (g : X ⟶ Y) (x : X) :
    H₀.map g (pointClass X x) = pointClass Y (g x) :=
  congrArg (fun h : Zmod ⟶ H₀.obj Y => h 1) (pointHom_natural g x)

theorem pointHom_iso (X : TopCat) [PathConnectedSpace X] (x : X) : IsIso (pointHom X x) := by
  have hAug : IsIso (X.singularHomology₀ε Zmod) := inferInstance
  let aug : H₀.obj X ⟶ Zmod := X.singularHomology₀ε Zmod
  let : IsIso aug := hAug
  have h : pointHom X x ≫ aug = 𝟙 _ := by
    dsimp only [pointHom]
    erw [Category.assoc]
    exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε _ _ _
  apply (isIso_comp_right_iff (pointHom X x) aug).mp
  rw [h]
  infer_instance

theorem pointClass_ne_of_component_ne {X : TopCat} {x y : X}
    (hxy : ZerothHomotopy.mk x ≠ ZerothHomotopy.mk y) :
    pointClass X x ≠ pointClass X y := by
  classical
  let S := TopCat.toSSet.obj X
  let a := SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x)
  let b := SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm y)
  have hab : b ≠ a := fun h => hxy (TopCat.zerothHomotopyEquiv.injective h.symm)
  let p : (∐ fun _ : S.π₀ => Zmod) ⟶ Zmod :=
    Sigma.desc (fun i => if i = a then 𝟙 Zmod else 0)
  have hx : pointHom X x ≫ (S.homology₀Iso Zmod).hom ≫ p = 𝟙 Zmod := by
    dsimp only [pointHom]
    erw [Category.assoc, SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc]
    exact (Sigma.ι_desc _ _).trans (if_pos rfl)
  have hy : pointHom X y ≫ (S.homology₀Iso Zmod).hom ≫ p = 0 := by
    dsimp only [pointHom]
    erw [Category.assoc, SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc]
    exact (Sigma.ι_desc _ _).trans (if_neg hab)
  intro h
  have h' := congrArg (fun c : H₀.obj X => p ((S.homology₀Iso Zmod).hom c)) h
  change (pointHom X x ≫ (S.homology₀Iso Zmod).hom ≫ p) 1 =
    (pointHom X y ≫ (S.homology₀Iso Zmod).hom ≫ p) 1 at h'
  rw [hx, hy] at h'
  exact one_ne_zero h'

theorem chains_empty (X : TopCat) [IsEmpty X] : IsZero (integralChains.obj X) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.hom_ext
  intro n
  change 𝟙 ((TopCat.toSSet.obj X).chainComplex Zmod |>.X n) = 0
  apply Sigma.hom_ext
  intro v
  exact isEmptyElim (TopCat.toSSetObjEquiv X _ v (stdSimplex.vertex (0 : Fin (n + 1))))

theorem localize_iso {X : Type} [TopologicalSpace X] [Subsingleton X] (x : X) :
    IsIso (localize 0 x) := by
  let : IsEmpty ({x}ᶜ : Set X) := ⟨fun y => y.property (Subsingleton.elim y.val x)⟩
  have h : integralChains.map (TopCat.ofHom (inclusion ({x}ᶜ : Set X))) = 0 :=
    (chains_empty _).eq_of_src _ _
  have hπ (f : (integralChains.obj (TopCat.of ({x}ᶜ : Set X))) ⟶
      (integralChains.obj (TopCat.of X))) (hf : f = 0) :
      IsIso ((chainHomology 0).map (cokernel.π f)) := by
    subst f
    exact Functor.map_isIso _ _
  exact hπ _ h

theorem localize_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (x : X) (y : Y) (hg : ∀ z, z ≠ x → g z ≠ y) :
    localize 0 x ≫ localMap 0 g x y hg = H₀.map (TopCat.ofHom g) ≫ localize 0 y := by
  unfold localize localMap
  change (chainHomology 0).map _ ≫ (chainHomology 0).map _ =
    (chainHomology 0).map _ ≫ (chainHomology 0).map _
  erw [← Functor.map_comp, ← Functor.map_comp, cokernel.π_desc]
  rfl

abbrev cube : MvPolynomial (Fin (0 + 1)) ℝ := MvPolynomial.X 0 ^ 3

theorem realCube (x : Fin 1 → ℝ) : realEval cube x = x 0 ^ 3 := by
  simp [realEval, cube]

theorem complexCube (z : Fin 1 → ℂ) : complexEval cube z = z 0 ^ 3 := by
  simp [complexEval, cube]

theorem finOne_funext {α : Type} {x y : Fin 1 → α} (h : x 0 = y 0) : x = y := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact h

def root (t : ℝ) : ℝ := t ^ ((1 : ℝ) / 3)

theorem root_pos {t : ℝ} (ht : 0 < t) : 0 < root t := Real.rpow_pos_of_pos ht _

theorem root_cube {t : ℝ} (ht : 0 < t) : root t ^ 3 = t := by
  unfold root
  rw [← Real.rpow_mul_natCast ht.le]
  norm_num

theorem realLevel_eq {t : ℝ} (ht : 0 < t) :
    {x | realEval cube x = t} = {fun _ : Fin 1 => root t} := by
  ext x
  change realEval cube x = t ↔ x = _
  constructor
  · intro hx
    rw [realCube, ← root_cube ht] at hx
    exact finOne_funext ((show Odd 3 by decide).pow_injective hx)
  · rintro rfl
    rw [realCube, root_cube ht]

def realPoint {t : ℝ} (ht : 0 < t) : RealFiber cube t :=
  ⟨fun _ => root t, by rw [realCube, root_cube ht]⟩

theorem realFiber_unique {t : ℝ} (ht : 0 < t) (x : RealFiber cube t) : x = realPoint ht := by
  apply Subtype.ext
  have hx := x.property
  change x.val ∈ {x | realEval cube x = t} at hx
  rwa [realLevel_eq ht] at hx

theorem realDeriv {t : ℝ} (ht : 0 < t) {x : Fin 1 → ℝ} (hx : realEval cube x = t) :
    0 < fderiv ℝ (realEval cube) x (Pi.single 0 1) := by
  have hs : x = (fun _ : Fin 1 => root t) := by
    have hx' : x ∈ {x | realEval cube x = t} := hx
    rwa [realLevel_eq ht] at hx'
  have he : realEval cube = fun x : Fin 1 → ℝ => x 0 ^ 3 := funext realCube
  rw [he, ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).pow 3).fderiv]
  have hp := root_pos ht
  simp [hs]
  positivity

theorem cubeHyp :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε,
        IsCompact {x | realEval cube x = t} ∧
        (Set.Nonempty {x | realEval cube x = t}) ∧
        ∀ x, realEval cube x = t → fderiv ℝ (realEval cube) x ≠ 0 := by
  refine ⟨1, by norm_num, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rw [realLevel_eq ht.1]
    exact isCompact_singleton
  · rw [realLevel_eq ht.1]
    exact Set.singleton_nonempty _
  · intro x hx hn
    have hh := realDeriv ht.1 hx
    simp [hn] at hh

def rot (s : unitInterval) : ℂ :=
  Complex.exp (((2 * Real.pi * (s : ℝ) / 3 : ℝ) : ℂ) * Complex.I)

theorem rot_ne (s : unitInterval) : rot s ≠ 0 := Complex.exp_ne_zero _

theorem rot_zero : rot 0 = 1 := by simp [rot]

theorem rot_cont : Continuous rot := by
  unfold rot
  fun_prop

theorem rot_cube (t : ℝ) (s : unitInterval) : rot s ^ 3 * (t : ℂ) = circleLoop t s := by
  unfold rot circleLoop circleMap
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem rot_one_ne : rot 1 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  have hangle : 0 < 2 * Real.pi / 3 ∧ 2 * Real.pi / 3 < Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have hp := Real.sin_pos_of_pos_of_lt_pi hangle.1 hangle.2
  change (Complex.exp (((2 * Real.pi * (1 : unitInterval).val / 3 : ℝ) : ℂ) * Complex.I)).im = 0 at him
  rw [Complex.exp_ofReal_mul_I_im] at him
  simp at him
  exact hp.ne' him

def cubeTransport (t : ℝ) : CircleTransport cube t where
  trivialize :=
    { toFun := fun p => ⟨(p.1, fun i => rot p.1 * p.2.val i), by
        have hp := p.2.property
        rw [complexCube] at hp ⊢
        rw [mul_pow, hp, rot_cube]⟩
      invFun := fun p => (p.val.1, ⟨fun i => (rot p.val.1)⁻¹ * p.val.2 i, by
        have hp := p.property
        rw [complexCube] at hp ⊢
        rw [mul_pow, hp, ← rot_cube, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ (rot_ne _), one_pow, one_mul]⟩)
      left_inv := by
        intro p
        refine Prod.ext ?_ ?_
        · rfl
        apply Subtype.ext
        funext i
        change (rot p.1)⁻¹ * (rot p.1 * p.2.val i) = _
        rw [← mul_assoc, inv_mul_cancel₀ (rot_ne _), one_mul]
      right_inv := by
        intro p
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rfl
        funext i
        change rot p.val.1 * ((rot p.val.1)⁻¹ * p.val.2 i) = _
        rw [← mul_assoc, mul_inv_cancel₀ (rot_ne _), one_mul]
      continuous_toFun := by
        apply Continuous.subtype_mk
        refine continuous_fst.prodMk (continuous_pi fun i => ?_)
        exact (rot_cont.comp continuous_fst).mul
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
      continuous_invFun := by
        refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
        apply Continuous.subtype_mk
        refine continuous_pi fun i => ?_
        exact ((rot_cont.comp (continuous_fst.comp continuous_subtype_val)).inv₀
          (fun _ => rot_ne _)).mul
            ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)) }
  overInterval := fun _ => rfl
  startsAtId := by
    intro z
    funext i
    change rot 0 * z.val i = _
    rw [rot_zero, one_mul]

theorem endpoint_ne {t : ℝ} (ht : 0 < t) :
    endpoint (cubeTransport t) (realInclusion cube t (realPoint ht)) ≠
      realInclusion cube t (realPoint ht) := by
  intro h
  have h' := congrArg (fun z : ComplexFiber cube t => z.val 0) h
  change rot 1 * (root t : ℂ) = (root t : ℂ) at h'
  have hn : (root t : ℂ) ≠ 0 := by exact_mod_cast (root_pos ht).ne'
  exact rot_one_ne (mul_right_cancel₀ hn (h'.trans (one_mul _).symm))

theorem complexFiber_finite (t : ℝ) : Finite (ComplexFiber cube t) := by
  let P : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C (t : ℂ)
  have hne : P ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff 3) h
    simp [P] at hc
  let roots : Set ℂ := Set.ofPred (fun z => P.IsRoot z)
  have : Finite roots := (Polynomial.finite_setOfPred_isRoot hne).to_subtype
  let F : ComplexFiber cube t → roots :=
    fun z => ⟨z.val 0, by
      have hz := z.property
      rw [complexCube] at hz
      change P.IsRoot (z.val 0)
      simp [P, Polynomial.IsRoot, hz]⟩
  apply Finite.of_injective F
  intro x y h
  exact Subtype.ext (finOne_funext (congrArg Subtype.val h))

theorem pointModelGenerator :
    ∃ generator : ℤ ≃ₗ[ℤ] localHomology 0 (0 : PointModel),
      generator 1 = localize 0 (0 : PointModel) (pointClass (TopCat.of PointModel) 0) := by
  let p := pointHom (TopCat.of PointModel) 0
  let : IsIso p := pointHom_iso _ _
  let : IsIso (localize 0 (0 : PointModel)) := localize_iso _
  exact ⟨((asIso p) ≪≫ asIso (localize 0 (0 : PointModel))).toLinearEquiv, rfl⟩

theorem cubeFundamental {t : ℝ} (ht : 0 < t) :
    IsRealFundamentalClass cube t (pointClass (TopCat.of (RealFiber cube t)) (realPoint ht)) := by
  obtain ⟨generator, hg⟩ := pointModelGenerator
  refine ⟨generator, fun x => ?_⟩
  obtain rfl := realFiber_unique ht x
  let x := realPoint ht
  let e := OpenPartialHomeomorph.const
    (a := x) (b := (0 : PointModel))
    (by rw [show ({x} : Set (RealFiber cube t)) = Set.univ from
      Set.eq_univ_of_forall (fun y => realFiber_unique ht y)]; exact isOpen_univ)
    (by rw [show ({(0 : PointModel)} : Set PointModel) = Set.univ from
      Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)]; exact isOpen_univ)
  have hx : x ∈ e.source := rfl
  let x' : e.source := ⟨x, hx⟩
  refine ⟨0, e, hx, fun _ _ => Subsingleton.elim _ _, ?_, ?_⟩
  · erw [Matrix.det_fin_one]
    exact realDeriv ht x.property
  · have hc : ∀ z : e.source, z ≠ x' → chartMap e z ≠ 0 := by
      intro z hz
      exact (hz (Subtype.ext (realFiber_unique ht z.val))).elim
    refine ⟨hc, localize 0 x' (pointClass (TopCat.of e.source) x'), ?_, ?_⟩
    · let hinc : ∀ z : e.source, z ≠ x' → inclusion e.source z ≠ x :=
        fun _ hz heq => hz (Subtype.ext heq)
      have hnat := localize_natural (inclusion e.source) x' x hinc
      have h := congrArg (fun m => m (pointClass (TopCat.of e.source) x')) hnat
      change _ = localize 0 x (H₀.map (TopCat.ofHom (inclusion e.source))
        (pointClass (TopCat.of e.source) x')) at h
      rw [pointClass_natural] at h
      exact h
    · have hnat := localize_natural (chartMap e) x' 0 hc
      have h := congrArg (fun m => m (pointClass (TopCat.of e.source) x')) hnat
      change _ = localize 0 0 (H₀.map (TopCat.ofHom (chartMap e))
        (pointClass (TopCat.of e.source) x')) at h
      rw [pointClass_natural] at h
      have he : (TopCat.ofHom (chartMap e)) x' = 0 := Subsingleton.elim _ _
      rwa [he, ← hg] at h

theorem distinctComponents {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    {x y : X} (hxy : x ≠ y) : ZerothHomotopy.mk x ≠ ZerothHomotopy.mk y := by
  intro h
  obtain ⟨p⟩ : Joined x y := Quotient.exact h
  have hp := (isPreconnected_univ.image p p.continuous.continuousOn).subsingleton
  exact hxy (hp ⟨0, Set.mem_univ _, p.source⟩ ⟨1, Set.mem_univ _, p.target⟩)

end

end OMA.Mo269434

open OMA.Mo269434

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269434.main) := by
  intro h
  obtain ⟨δ, hδ, hm⟩ := h 0 cube cubeHyp
  let t := δ / 2
  have ht : t ∈ Set.Ioo 0 δ := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  let x := realPoint ht.1
  let c := pointClass (TopCat.of (RealFiber cube t)) x
  have heq := hm t ht (cubeTransport t) c (cubeFundamental ht.1)
  change H₀.map (TopCat.ofHom (endpoint (cubeTransport t)))
    (H₀.map (TopCat.ofHom (realInclusion cube t))
      (pointClass (TopCat.of (RealFiber cube t)) x)) = _ at heq
  rw [pointClass_natural, pointClass_natural] at heq
  have : Finite (ComplexFiber cube t) := complexFiber_finite t
  exact pointClass_ne_of_component_ne (distinctComponents (endpoint_ne ht.1)) heq
